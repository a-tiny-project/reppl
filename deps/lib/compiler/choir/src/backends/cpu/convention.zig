const std = @import("std");

const low = @import("low");
const abi = low.abi;
const mcfg = @import("mcfg");
const select = @import("select");
const Builder = mcfg.Builder;
const Error = select.Error;

pub const Base = union(enum) {
    pointer: u32,
    incoming,
    outgoing,
    frame,
};

pub fn Hooks(comptime M: type) type {
    return struct {
        pub const State = struct {
            sret: ?u32 = null,
            objects: u32 = 0,
            assignment: abi.Assignment = .{},
            caller: ?low.SigId = null,
            incoming: u32 = 0,
            float_bits: u16 = 64,
        };

        pub fn begin(state: *State, f: *const low.Function) void {
            var bits: u16 = 64;
            for (f.insts.items(.ty)) |t| {
                if (t.isVector() and t.element() != .i1) bits = @max(bits, @as(u16, t.bytes()) * 8);
            }
            state.float_bits = bits;
        }

        const Placed = M.Placed;

        fn tableFor(m: *const low.Module, conv: low.module.ConvId) Error!*const abi.ConvTable {
            if (conv < M.platform.conventions.len and conv < low.module.builtin_conventions.len) {
                return M.platform.conventions[conv];
            }
            if (conv < m.conventions.items.len) {
                if (M.platform.find(m.conventions.items[conv].name)) |found| return found;
            }
            if (conv < M.platform.conventions.len) return M.platform.conventions[conv];
            return error.Unsupported;
        }

        fn assigned(b: *Builder, state: *State, m: *const low.Module, sig: low.SigId) Error!*const abi.Assignment {
            return assignedTo(b, state, m, m.sig(sig));
        }

        fn assignedTo(b: *Builder, state: *State, m: *const low.Module, s: low.module.Signature) Error!*const abi.Assignment {
            const table = try tableFor(m, s.conv);
            abi.assign(b.arena_state.allocator(), .{ .target = M.platform, .table = table, .sig = s, .layouts = m.layouts.items }, &state.assignment) catch |err| return switch (err) {
                error.OutOfMemory => error.OutOfMemory,
                else => error.Unsupported,
            };
            return &state.assignment;
        }

        fn reserveCopy(state: *State, m: *const low.Module, layout: low.module.LayoutId) u32 {
            const l = m.layouts.items[layout];
            const at = std.mem.alignForward(u32, state.objects, @max(8, @as(u32, 1) << @intCast(l.align_log2)));
            state.objects = at + std.mem.alignForward(u32, l.size, 8);
            return at;
        }

        fn fresh(b: *Builder, class: u8) Error!u32 {
            return b.vreg(class);
        }

        fn addressOf(b: *Builder, block: u32, at: Base, disp: u32) Error!u32 {
            const v = try fresh(b, M.gpr);
            try M.address(b, block, v, at, disp);
            return v;
        }

        fn chunk(left: u32) u32 {
            return if (left >= 8) 8 else if (left >= 4) 4 else if (left >= 2) 2 else 1;
        }

        fn loadBytes(b: *Builder, block: u32, at: Base, disp: u32, size: u32) Error!u32 {
            var acc: ?u32 = null;
            var done: u32 = 0;
            while (done < size) {
                const n = chunk(size - done);
                const part = try fresh(b, M.gpr);
                try M.load(b, block, part, at, disp + done, n);
                if (acc) |previous| {
                    const shifted = try fresh(b, M.gpr);
                    try M.shiftLeft(b, block, shifted, part, 8 * done);
                    const merged = try fresh(b, M.gpr);
                    try M.merge(b, block, merged, previous, shifted);
                    acc = merged;
                } else acc = part;
                done += n;
            }
            return acc.?;
        }

        fn storeBytes(b: *Builder, block: u32, value: u32, at: Base, disp: u32, size: u32) Error!void {
            var rest = value;
            var done: u32 = 0;
            while (done < size) {
                const n = chunk(size - done);
                try M.store(b, block, rest, at, disp + done, n);
                done += n;
                if (done < size) {
                    const next = try fresh(b, M.gpr);
                    try M.shiftRight(b, block, next, rest, 8 * n);
                    rest = next;
                }
            }
        }

        fn copyBytes(b: *Builder, block: u32, to: Base, to_disp: u32, from: Base, from_disp: u32, size: u32) Error!void {
            var done: u32 = 0;
            while (done < size) {
                const n = @min(size - done, 8);
                const word = try loadBytes(b, block, from, from_disp + done, n);
                try storeBytes(b, block, word, to, to_disp + done, n);
                done += n;
            }
        }

        fn toGpr(b: *Builder, block: u32, v: u32, class: u8) Error!u32 {
            if (class == M.gpr) return v;
            const t = try fresh(b, M.gpr);
            try M.toInteger(b, block, t, v);
            return t;
        }

        fn fromGpr(b: *Builder, block: u32, v: u32, class: u8, size: u32) Error!u32 {
            if (class == M.gpr) return v;
            const t = try fresh(b, class);
            if (@hasDecl(M, "toVectorSized")) {
                try M.toVectorSized(b, block, t, v, size);
            } else {
                try M.toVector(b, block, t, v);
            }
            return t;
        }

        fn toVectorFor(b: *Builder, block: u32, dst: u32, src: u32, size: u32) Error!void {
            if (@hasDecl(M, "toVectorSized")) {
                try M.toVectorSized(b, block, dst, src, size);
            } else {
                try M.toVector(b, block, dst, src);
            }
        }

        fn scalarPiece(pieces: []const abi.Piece) Error!abi.Piece {
            if (pieces.len != 1) return error.Unsupported;
            return pieces[0];
        }

        fn register(piece: abi.Piece) Error!abi.Reg {
            return switch (piece.loc) {
                .reg => |r| r,
                else => error.Unsupported,
            };
        }

        const Arrival = struct { param: u32, piece: abi.Piece, temp: u32 = 0, copied: bool = false };

        const Addressed = struct { param: u32, at: Base, disp: u32 };

        pub fn entry(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, params: []const ?select.Arg, objects: u32) Error!void {
            const a = try assigned(b, state, m, sig);
            const s = m.sig(sig);
            const table = try tableFor(m, s.conv);
            b.bare_entry = table.entry_stack;
            b.wide_entry = blk: {
                for (s.params) |sp| {
                    if (sp.ty.isVector() and sp.ty.bytes() > 16) break :blk true;
                }
                break :blk false;
            };
            var gpr_mask: u16 = 0;
            for (table.preserved[abi.int]) |r| if (r < 16) {
                gpr_mask |= @as(u16, 1) << @intCast(r);
            };
            var xmm_mask: u16 = 0;
            for (table.preserved[abi.float]) |r| if (r < 16) {
                xmm_mask |= @as(u16, 1) << @intCast(r);
            };
            b.preserved_gpr_mask = gpr_mask;
            b.preserved_xmm_mask = xmm_mask;
            b.win64_unwind = table.shadow_bytes != 0;
            b.seh_unwind = std.mem.eql(u8, M.platform.name, "x86_64-uefi");
            const arena = b.arena_state.allocator();
            state.objects = objects;
            state.caller = sig;
            state.incoming = a.stack_bytes;
            var placed: std.ArrayList(Placed) = .empty;
            var later: std.ArrayList(Arrival) = .empty;
            var addressed: std.ArrayList(Addressed) = .empty;
            if (a.result_memory) |loc| switch (loc) {
                .reg => |r| {
                    const v = try fresh(b, M.gpr);
                    state.sret = v;
                    try placed.append(arena, .{ .vreg = v, .reg = M.place(r) });
                },
                else => return error.Unsupported,
            };
            if (params.len != a.params.items.len) return error.Unsupported;
            for (params, a.params.items, s.params) |read, passing, sp| {
                const p = read orelse continue;
                const pieces = a.piecesOf(passing);
                if (sp.layout == low.module.none or passing.indirect) {
                    const piece = try scalarPiece(pieces);
                    switch (piece.loc) {
                        .reg => |r| {
                            const placed_reg = M.place(r);
                            if (placed_reg.class != p.class) {
                                const t = try fresh(b, placed_reg.class);
                                try placed.append(arena, .{ .vreg = t, .reg = placed_reg });
                                try later.append(arena, .{ .param = p.vreg, .piece = piece, .temp = t, .copied = false });
                            } else {
                                try placed.append(arena, .{ .vreg = p.vreg, .reg = placed_reg });
                            }
                        },
                        .stack => try later.append(arena, .{ .param = p.vreg, .piece = piece }),
                        .entry_stack => try addressed.append(arena, .{ .param = p.vreg, .at = .incoming, .disp = 0 }),
                    }
                    continue;
                }
                var on_stack = pieces.len > 0;
                for (pieces) |piece| if (piece.loc != .stack) {
                    on_stack = false;
                };
                if (on_stack) {
                    state.incoming = 0;
                    try addressed.append(arena, .{ .param = p.vreg, .at = .incoming, .disp = pieces[0].loc.stack - pieces[0].offset });
                    continue;
                }
                try addressed.append(arena, .{ .param = p.vreg, .at = .frame, .disp = reserveCopy(state, m, sp.layout) });
                for (pieces) |piece| switch (piece.loc) {
                    .reg => |r| {
                        const t = try fresh(b, M.place(r).class);
                        try placed.append(arena, .{ .vreg = t, .reg = M.place(r) });
                        try later.append(arena, .{ .param = p.vreg, .piece = piece, .temp = t, .copied = true });
                    },
                    .stack => try later.append(arena, .{ .param = p.vreg, .piece = piece, .copied = true }),
                    .entry_stack => return error.Unsupported,
                };
            }
            try M.argsAt(b, block, placed.items, state.objects);
            for (addressed.items) |item| try M.address(b, block, item.param, item.at, item.disp);
            for (later.items) |item| {
                if (!item.copied) {
                    const class = b.vreg_classes.items[item.param];
                    switch (item.piece.loc) {
                        .reg => |r| {
                            if (M.place(r).class == M.gpr and class != M.gpr) {
                                try toVectorFor(b, block, item.param, item.temp, item.piece.size);
                            } else if (M.place(r).class != M.gpr and class == M.gpr) {
                                try M.toInteger(b, block, item.param, item.temp);
                            } else return error.Unsupported;
                        },
                        .stack => |at| {
                            if (class != M.gpr and item.piece.size > 8) {
                                if (!@hasDecl(M, "loadVector")) return error.Unsupported;
                                const addr = try addressOf(b, block, .incoming, at);
                                try M.loadVector(b, block, item.param, addr, item.piece.size);
                            } else {
                                const raw = if (class == M.gpr) item.param else try fresh(b, M.gpr);
                                try M.load(b, block, raw, .incoming, at, item.piece.size);
                                if (class != M.gpr) try toVectorFor(b, block, item.param, raw, item.piece.size);
                            }
                        },
                        .entry_stack => unreachable,
                    }
                    continue;
                }
                switch (item.piece.loc) {
                    .reg => |r| {
                        const word = try toGpr(b, block, item.temp, M.place(r).class);
                        try storeBytes(b, block, word, .{ .pointer = item.param }, item.piece.offset, item.piece.size);
                    },
                    .stack => |at| try copyBytes(b, block, .{ .pointer = item.param }, item.piece.offset, .incoming, at, item.piece.size),
                    .entry_stack => unreachable,
                }
            }
        }

        pub fn ret(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, values: []const select.Arg) Error!void {
            const a = try assigned(b, state, m, sig);
            const s = m.sig(sig);
            const arena = b.arena_state.allocator();
            var placed: std.ArrayList(Placed) = .empty;
            if (a.result_memory != null) {
                if (values.len != 1) return error.Unsupported;
                const sret = state.sret orelse return error.Unsupported;
                try copyBytes(b, block, .{ .pointer = sret }, 0, .{ .pointer = values[0].vreg }, 0, m.layouts.items[s.results[0].layout].size);
                if (a.result_memory_returned) |r| try placed.append(arena, .{ .vreg = sret, .reg = M.place(r) });
                return M.retAt(b, block, placed.items);
            }
            if (values.len != a.results.items.len) return error.Unsupported;
            var area: ?u32 = null;
            for (values, a.results.items, s.results) |v, passing, sp| {
                const pieces = a.piecesOf(passing);
                if (sp.layout == low.module.none) {
                    const piece = try scalarPiece(pieces);
                    switch (piece.loc) {
                        .reg => |r| {
                            if (M.place(r).class != v.class) return error.Unsupported;
                            try placed.append(arena, .{ .vreg = v.vreg, .reg = M.place(r) });
                        },
                        .stack => |at| {
                            if (v.class != M.gpr and piece.size > 8) {
                                if (!@hasDecl(M, "storeVector")) return error.Unsupported;
                                const addr = try addressOf(b, block, .incoming, at);
                                try M.storeVector(b, block, v.vreg, addr, piece.size);
                            } else {
                                if (area == null) area = try addressOf(b, block, .incoming, 0);
                                try M.store(b, block, try toGpr(b, block, v.vreg, v.class), .{ .pointer = area.? }, at, piece.size);
                            }
                        },
                        .entry_stack => return error.Unsupported,
                    }
                    continue;
                }
                for (pieces) |piece| {
                    const r = try register(piece);
                    const word = try loadBytes(b, block, .{ .pointer = v.vreg }, piece.offset, piece.size);
                    try placed.append(arena, .{ .vreg = try fromGpr(b, block, word, M.place(r).class, piece.size), .reg = M.place(r) });
                }
            }
            return M.retAt(b, block, placed.items);
        }

        const Landing = struct { result: u32, copy: u32, piece: abi.Piece, temp: u32 };

        const Outgoing = struct { word: u32, at: u32, size: u32, is_vector: bool = false };

        fn resultPieces(b: *Builder, state: *State, m: *const low.Module, sig: low.SigId) Error![]const abi.Piece {
            const a = try assigned(b, state, m, sig);
            if (a.result_memory != null) return error.Unsupported;
            var out: std.ArrayList(abi.Piece) = .empty;
            for (a.results.items) |passing| try out.appendSlice(b.arena_state.allocator(), a.piecesOf(passing));
            return out.items;
        }

        fn callSignature(arena: std.mem.Allocator, m: *const low.Module, sig: low.SigId, args: []const select.Arg) Error!low.module.Signature {
            const s = m.sig(sig);
            if (!s.variadic() or args.len == s.params.len) return s;
            if (args.len < s.fixedCount()) return error.Unsupported;
            const params = try arena.alloc(low.module.Param, args.len);
            const prefix = @min(s.params.len, args.len);
            @memcpy(params[0..prefix], s.params[0..prefix]);
            for (args[prefix..], params[prefix..]) |arg, *out| {
                out.* = .scalar(arg.ty);
            }
            return .{
                .params = params,
                .results = s.results,
                .conv = s.conv,
                .fixed = s.fixed,
            };
        }

        fn simpleSig(m: *const low.Module, s: low.module.Signature) ?*const abi.ConvTable {
            if (s.variadic() or (s.conv != low.module.conv_c and s.conv != low.module.conv_choir)) return null;
            const t = tableFor(m, s.conv) catch return null;
            if (t.shadow_bytes != 0 or t.entry_stack or t.pinned.len != 0 or s.params.len > t.params[abi.int].len) return null;
            for (s.params) |p| {
                if (p.layout != low.module.none or p.sret or (!p.ty.isInt() and p.ty != .ptr)) return null;
            }
            if (s.results.len > 1) return null;
            for (s.results) |p| {
                if (p.layout != low.module.none or (p.ty != .i64 and p.ty != .ptr)) return null;
            }
            return t;
        }

        pub fn canTailCall(m: *const low.Module, caller: low.SigId, callee: low.SigId) bool {
            const x = simpleSig(m, m.sig(caller)) orelse return false;
            const y = simpleSig(m, m.sig(callee)) orelse return false;
            if (x == y) return true;
            if (x.stack_align_log2 < y.stack_align_log2 or x.return_address_bytes != y.return_address_bytes) return false;
            if (x.results[abi.int][0] != y.results[abi.int][0]) return false;
            for (x.preserved, 0..) |regs, class| {
                for (regs) |r| if (!y.preservesBits(.{ .class = @intCast(class), .index = r }, x.preserved_bits[class])) return false;
            }
            return true;
        }

        pub fn tailCall(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, callee: select.Callee, args: []const select.Arg) Error!void {
            const caller = state.caller orelse return error.Unsupported;
            const mine = try resultPieces(b, state, m, caller);
            const theirs = try resultPieces(b, state, m, sig);
            if (mine.len != theirs.len) return error.Unsupported;
            for (mine, theirs) |x, y| if (!std.meta.eql(x, y)) return error.Unsupported;
            const arena = b.arena_state.allocator();
            const s = try callSignature(arena, m, sig, args);
            const a = try assignedTo(b, state, m, s);
            if (a.stack_bytes > state.incoming) return error.Unsupported;
            var uses: std.ArrayList(Placed) = .empty;
            var outgoing: std.ArrayList(Outgoing) = .empty;
            if (args.len != a.params.items.len) return error.Unsupported;
            for (args, a.params.items, s.params) |arg, passing, sp| {
                if (passing.indirect) return error.Unsupported;
                const pieces = a.piecesOf(passing);
                if (sp.layout == low.module.none) {
                    const piece = try scalarPiece(pieces);
                    switch (piece.loc) {
                        .reg => |r| {
                            const placed_reg = M.place(r);
                            const vreg = if (placed_reg.class == arg.class)
                                arg.vreg
                            else if (placed_reg.class == M.gpr)
                                try toGpr(b, block, arg.vreg, arg.class)
                            else
                                try fromGpr(b, block, arg.vreg, placed_reg.class, piece.size);
                            try uses.append(arena, .{ .vreg = vreg, .reg = placed_reg });
                        },
                        .stack => |at| {
                            if (arg.class != M.gpr and piece.size > 8) {
                                try outgoing.append(arena, .{ .word = arg.vreg, .at = at, .size = piece.size, .is_vector = true });
                            } else {
                                try outgoing.append(arena, .{ .word = try toGpr(b, block, arg.vreg, arg.class), .at = at, .size = piece.size });
                            }
                        },
                        .entry_stack => return error.Unsupported,
                    }
                    continue;
                }
                for (pieces) |piece| {
                    const word = try loadBytes(b, block, .{ .pointer = arg.vreg }, piece.offset, piece.size);
                    switch (piece.loc) {
                        .reg => |r| try uses.append(arena, .{ .vreg = try fromGpr(b, block, word, M.place(r).class, piece.size), .reg = M.place(r) }),
                        .stack => |at| try outgoing.append(arena, .{ .word = word, .at = at, .size = piece.size }),
                        .entry_stack => return error.Unsupported,
                    }
                }
            }
            if (a.vector_count) |r| {
                const count = try fresh(b, M.gpr);
                try M.constant(b, block, count, a.vectors_used);
                try uses.append(arena, .{ .vreg = count, .reg = M.place(r) });
            }
            if (outgoing.items.len > 0) {
                var area: ?u32 = null;
                for (outgoing.items) |o| {
                    if (o.is_vector) {
                        if (!@hasDecl(M, "storeVector")) return error.Unsupported;
                        const addr = try addressOf(b, block, .incoming, o.at);
                        try M.storeVector(b, block, o.word, addr, o.size);
                    } else {
                        if (area == null) area = try addressOf(b, block, .incoming, 0);
                        try M.store(b, block, o.word, .{ .pointer = area.? }, o.at, o.size);
                    }
                }
            }
            switch (callee) {
                .symbol => |symbol| try M.tailAt(b, block, uses.items, symbol),
                .value => |target| try M.tailIndirectAt(b, block, uses.items, target.vreg),
            }
        }

        const syscall_prefix = "syscall.";

        pub fn intrinsic(b: *Builder, state: *State, block: u32, m: *const low.Module, name: []const u8, result: ?select.Arg, args: []const select.Arg) Error!void {
            if (@hasDecl(M, "stackPtrAt") and std.mem.eql(u8, name, "lean.sp")) {
                if (args.len != 0) return error.Unsupported;
                const res = result orelse return error.Unsupported;
                return M.stackPtrAt(b, block, res.vreg);
            }
            if (@hasDecl(M, "nopImm32At") and std.mem.startsWith(u8, name, "x86.nop8.")) {
                if (args.len != 0 or result != null) return error.Unsupported;
                const disp = std.fmt.parseInt(u32, name["x86.nop8.".len..], 16) catch return error.Unsupported;
                return M.nopImm32At(b, block, @bitCast(disp));
            }
            if (@hasDecl(M, "pauseAt") and std.mem.eql(u8, name, "x86.pause")) {
                if (args.len != 0 or result != null) return error.Unsupported;
                return M.pauseAt(b, block);
            }
            if (!@hasDecl(M, "syscallAt") or !std.mem.startsWith(u8, name, syscall_prefix)) return error.Unsupported;
            const count = std.fmt.parseInt(u8, name[syscall_prefix.len..], 10) catch return error.Unsupported;
            var params: [16]low.module.Param = @splat(.scalar(.i64));
            if (count >= params.len or args.len != @as(usize, count) + 1) return error.Unsupported;
            const results = [_]low.module.Param{.scalar(.i64)};
            const a = try assignedTo(b, state, m, .{ .params = params[0..args.len], .results = &results, .conv = low.module.conv_syscall });
            const arena = b.arena_state.allocator();
            var uses: std.ArrayList(Placed) = .empty;
            for (args, a.params.items) |arg, passing| {
                const r = try register(try scalarPiece(a.piecesOf(passing)));
                if (M.place(r).class != arg.class) return error.Unsupported;
                try uses.append(arena, .{ .vreg = arg.vreg, .reg = M.place(r) });
            }
            var defs: std.ArrayList(Placed) = .empty;
            if (result) |res| {
                const r = try register(try scalarPiece(a.piecesOf(a.results.items[0])));
                if (M.place(r).class != res.class) return error.Unsupported;
                try defs.append(arena, .{ .vreg = res.vreg, .reg = M.place(r) });
            }
            try M.syscallAt(b, block, defs.items, uses.items, state.float_bits);
        }

        pub fn tlsIntrinsic(b: *Builder, block: u32, is_inc: bool, result: ?select.Arg, disp: i32) Error!void {
            if (is_inc) {
                if (!@hasDecl(M, "tlsIncAt")) return error.Unsupported;
                return M.tlsIncAt(b, block, disp);
            }
            if (!@hasDecl(M, "tlsLoadAt")) return error.Unsupported;
            const res = result orelse return error.Unsupported;
            return M.tlsLoadAt(b, block, res.vreg, disp);
        }

        pub fn call(b: *Builder, state: *State, block: u32, m: *const low.Module, sig: low.SigId, callee: select.Callee, results: []const select.Arg, args: []const select.Arg) Error!void {
            const arena = b.arena_state.allocator();
            const s = try callSignature(arena, m, sig, args);
            const a = try assignedTo(b, state, m, s);
            var uses: std.ArrayList(Placed) = .empty;
            var defs: std.ArrayList(Placed) = .empty;
            var landings: std.ArrayList(Landing) = .empty;
            var arrivals: std.ArrayList(Arrival) = .empty;
            var memory_result: ?u32 = null;
            if (args.len != a.params.items.len) return error.Unsupported;
            for (args, a.params.items, s.params) |arg, passing, sp| {
                const pieces = a.piecesOf(passing);
                if (sp.layout == low.module.none or passing.indirect) {
                    const piece = try scalarPiece(pieces);
                    const value = if (passing.indirect) blk: {
                        const copy = try addressOf(b, block, .frame, reserveCopy(state, m, sp.layout));
                        try copyBytes(b, block, .{ .pointer = copy }, 0, .{ .pointer = arg.vreg }, 0, m.layouts.items[sp.layout].size);
                        break :blk copy;
                    } else arg.vreg;
                    const class = if (passing.indirect) M.gpr else arg.class;
                    switch (piece.loc) {
                        .reg => |r| {
                            const placed_reg = M.place(r);
                            const vreg = if (placed_reg.class == class)
                                value
                            else if (placed_reg.class == M.gpr)
                                try toGpr(b, block, value, class)
                            else
                                try fromGpr(b, block, value, placed_reg.class, piece.size);
                            try uses.append(arena, .{ .vreg = vreg, .reg = placed_reg });
                        },
                        .stack => |at| {
                            if (class != M.gpr and piece.size > 8) {
                                if (!@hasDecl(M, "storeVector")) return error.Unsupported;
                                const addr = try addressOf(b, block, .outgoing, at);
                                try M.storeVector(b, block, value, addr, piece.size);
                            } else {
                                try M.store(b, block, try toGpr(b, block, value, class), .outgoing, at, piece.size);
                            }
                        },
                        .entry_stack => return error.Unsupported,
                    }
                    continue;
                }
                for (pieces) |piece| switch (piece.loc) {
                    .reg => |r| {
                        const word = try loadBytes(b, block, .{ .pointer = arg.vreg }, piece.offset, piece.size);
                        try uses.append(arena, .{ .vreg = try fromGpr(b, block, word, M.place(r).class, piece.size), .reg = M.place(r) });
                    },
                    .stack => |at| try copyBytes(b, block, .outgoing, at, .{ .pointer = arg.vreg }, piece.offset, piece.size),
                    .entry_stack => return error.Unsupported,
                };
            }
            if (a.result_memory) |loc| {
                const r = switch (loc) {
                    .reg => |r| r,
                    else => return error.Unsupported,
                };
                const copy = reserveCopy(state, m, s.results[0].layout);
                memory_result = copy;
                try uses.append(arena, .{ .vreg = try addressOf(b, block, .frame, copy), .reg = M.place(r) });
            }
            if (a.vector_count) |r| {
                const count = try fresh(b, M.gpr);
                try M.constant(b, block, count, a.vectors_used);
                try uses.append(arena, .{ .vreg = count, .reg = M.place(r) });
            }
            if (memory_result == null) {
                if (results.len != a.results.items.len) return error.Unsupported;
                for (results, a.results.items, s.results) |res, passing, sp| {
                    const pieces = a.piecesOf(passing);
                    if (sp.layout == low.module.none) {
                        const piece = try scalarPiece(pieces);
                        switch (piece.loc) {
                            .reg => |r| {
                                if (M.place(r).class != res.class) return error.Unsupported;
                                try defs.append(arena, .{ .vreg = res.vreg, .reg = M.place(r) });
                            },
                            .stack => try arrivals.append(arena, .{ .param = res.vreg, .piece = piece }),
                            .entry_stack => return error.Unsupported,
                        }
                        continue;
                    }
                    const copy = reserveCopy(state, m, sp.layout);
                    for (pieces) |piece| {
                        const r = try register(piece);
                        const t = try fresh(b, M.place(r).class);
                        try defs.append(arena, .{ .vreg = t, .reg = M.place(r) });
                        try landings.append(arena, .{ .result = res.vreg, .copy = copy, .piece = piece, .temp = t });
                    }
                    if (pieces.len == 0) try M.address(b, block, res.vreg, .frame, copy);
                }
            }
            const callee_table = try tableFor(m, s.conv);
            try M.reserve(b, block, state.objects, a.stack_bytes);
            switch (callee) {
                .symbol => |symbol| if (@hasDecl(M, "callAtTable"))
                    try M.callAtTable(b, block, callee_table, defs.items, uses.items, symbol, state.float_bits)
                else
                    try M.callAt(b, block, defs.items, uses.items, symbol, state.float_bits),
                .value => |target| {
                    if (@hasDecl(M, "callIndirectAtTable")) {
                        try M.callIndirectAtTable(b, block, callee_table, defs.items, uses.items, target.vreg, state.float_bits);
                    } else if (@hasDecl(M, "callIndirectAt")) {
                        try M.callIndirectAt(b, block, defs.items, uses.items, target.vreg, state.float_bits);
                    } else return error.Unsupported;
                },
            }
            if (memory_result) |copy| {
                if (results.len != 1) return error.Unsupported;
                try M.address(b, block, results[0].vreg, .frame, copy);
            }
            if (arrivals.items.len > 0) {
                var area: ?u32 = null;
                for (arrivals.items) |item| {
                    const class = b.vreg_classes.items[item.param];
                    if (class != M.gpr and item.piece.size > 8) {
                        if (!@hasDecl(M, "loadVector")) return error.Unsupported;
                        const addr = try addressOf(b, block, .outgoing, item.piece.loc.stack);
                        try M.loadVector(b, block, item.param, addr, item.piece.size);
                    } else {
                        if (area == null) area = try addressOf(b, block, .outgoing, 0);
                        const raw = if (class == M.gpr) item.param else try fresh(b, M.gpr);
                        try M.load(b, block, raw, .{ .pointer = area.? }, item.piece.loc.stack, item.piece.size);
                        if (class != M.gpr) try toVectorFor(b, block, item.param, raw, item.piece.size);
                    }
                }
            }
            var addressed: ?u32 = null;
            for (landings.items) |l| {
                if (addressed != l.result) {
                    try M.address(b, block, l.result, .frame, l.copy);
                    addressed = l.result;
                }
                const word = try toGpr(b, block, l.temp, M.place(l.piece.loc.reg).class);
                try storeBytes(b, block, word, .{ .pointer = l.result }, l.piece.offset, l.piece.size);
            }
        }
    };
}
