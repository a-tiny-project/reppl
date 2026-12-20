const std = @import("std");
const alloc_arena = @import("alloc_arena");
const choir_load = @import("choir_load");
const isa = @import("isa");
const tldr_image = @import("tldr_image");
const ir = @import("core");
const dialects = @import("dialects");
const backends = @import("../root.zig");
const execution = @import("../execution/root.zig");
const image = @import("image.zig");
const route = @import("route.zig");

const Allocator = std.mem.Allocator;
const func = dialects.FuncDialect;
const builtin_dialect = dialects.BuiltinDialect;

pub fn On(comptime machine: image.Machine) type {
    const darwin = machine.select == image.select_x64.darwin or machine.select == image.select_a64.darwin;
    return struct {
        pub const unavailable: ?[]const u8 = null;
        pub const Load = choir_load.TargetFor(
            @field(tldr_image.Architecture, @tagName(machine.architecture)),
            darwin,
        );

        pub const Compiler = struct {
            gpa: Allocator,
            arena: alloc_arena.Arena,
            described: ?image.Described = null,
            functions: std.ArrayList(*ir.Operation) = .empty,
        };

        pub fn initCompiler(allocator: Allocator) Allocator.Error!Compiler {
            return .{ .gpa = allocator, .arena = .init(allocator) };
        }

        pub fn deinitCompiler(compiler: *Compiler) void {
            discard(compiler);
            compiler.functions.deinit(compiler.gpa);
            compiler.arena.deinit();
        }

        pub fn prepare(ctx: *ir.Context) Allocator.Error!void {
            return backends.contract.loadArithDialect(ctx);
        }

        pub fn discard(compiler: *Compiler) void {
            if (compiler.described) |*described| described.deinit();
            compiler.described = null;
            compiler.functions.clearRetainingCapacity();
            _ = compiler.arena.reset(.retain_capacity);
        }

        fn refuse(compiler: *Compiler, reported: *?execution.Reported, refusal: route.Refusal, fallback: []const u8, function: ?[]const u8) execution.ModuleError {
            const lowering = switch (refusal.stage) {
                .prepare, .lower, .verify => true,
                else => false,
            };
            const err: execution.ModuleError = switch (refusal.stage) {
                .prepare => error.VerificationFailed,
                .lower, .verify => error.UnsupportedOperation,
                else => error.JitCompileFailed,
            };
            reported.* = .{
                .stage = if (lowering) .lower else .emit,
                .err = switch (refusal.stage) {
                    .prepare => error.VerificationFailed,
                    .allocate, .check, .encode => error.CodeGenFailed,
                    else => error.UnsupportedOperation,
                },
                .operation = refusal.operation orelse fallback,
                .function = function,
                .detail = try std.fmt.allocPrint(compiler.arena.allocator(), "{f}", .{refusal}),
            };
            return err;
        }

        pub fn compileModule(compiler: *Compiler, module: *ir.Operation, reported: *?execution.Reported) execution.ModuleError!execution.Linked {
            discard(compiler);
            const gpa = compiler.gpa;
            const arena = compiler.arena.allocator();
            if (try route.prepare(gpa, arena, module)) |refusal| return refuse(compiler, reported, refusal, module.name.name, null);
            var through = route.Route(machine).ofModule(gpa, arena, module, null) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return refuse(compiler, reported, .{ .stage = .lower, .detail = @errorName(err) }, module.name.name, null),
            };
            defer through.deinit();
            if (through.whole) |refusal| return refuse(compiler, reported, refusal, module.name.name, null);

            var codes: std.ArrayList(image.Code) = .empty;
            defer {
                for (codes.items) |*code| code.deinit(gpa);
                codes.deinit(gpa);
            }
            var pieces: std.ArrayList(image.Piece) = .empty;
            defer pieces.deinit(gpa);
            var operations = (builtin_dialect.ModuleOp{ .op = module }).getBodyBlock().getOperations();
            while (operations.next()) |op| {
                if (!op.name.isNamed(func.FuncOp.operation_name)) continue;
                const function = func.FuncOp{ .op = op };
                if (!function.hasBody()) continue;
                const name = function.getName() orelse continue;
                switch (try through.compile(gpa, arena, name, null)) {
                    .refused => |refusal| return refuse(compiler, reported, refusal, op.name.name, name),
                    .compiled => |compiled| {
                        try codes.ensureUnusedCapacity(gpa, 1);
                        codes.appendAssumeCapacity(compiled.code);
                        try compiler.functions.append(gpa, op);
                    },
                }
            }
            try pieces.ensureTotalCapacity(gpa, codes.items.len);
            for (codes.items, compiler.functions.items) |*code, op| {
                const name = (func.FuncOp{ .op = op }).getName().?;
                pieces.appendAssumeCapacity(.{ .symbol = through.legal.find(name).?, .code = code });
            }

            var dropped: std.ArrayList(image.Dropped) = .empty;
            defer dropped.deinit(gpa);
            compiler.described = image.describeFor(machine.linker, gpa, &through.legal, pieces.items, &dropped) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    reported.* = .{ .stage = .link, .err = err, .operation = module.name.name };
                    return error.JitCompileFailed;
                },
            };
            if (dropped.items.len != 0) {
                reported.* = .{ .stage = .link, .err = error.ThreadLocalUnsupported, .operation = func.FuncOp.operation_name };
                return error.JitCompileFailed;
            }
            const described = &compiler.described.?;
            std.debug.assert(described.functions.len == compiler.functions.items.len);
            var count: usize = 0;
            for (codes.items) |*code| count += code.lines.items.len;
            const lines = try arena.alloc(choir_load.Line, count);
            if (count != 0) {
                const files = try arena.alloc(?[]const u8, through.legal.location_files.items.len);
                @memset(files, null);
                var next: usize = 0;
                for (codes.items, 0..) |*code, index| {
                    for (code.lines.items) |row| {
                        const entry = through.legal.locationEntry(row.loc).?;
                        if (files[entry.file] == null) {
                            files[entry.file] = try arena.dupe(u8, through.legal.location_files.items[entry.file]);
                        }
                        lines[next] = .{ .function = @intCast(index), .offset = row.offset, .file = files[entry.file].?, .line = entry.line, .column = entry.column };
                        next += 1;
                    }
                }
            }
            return .{
                .description = described.view(machine.architecture),
                .functions = compiler.functions.items,
                .lines = lines,
            };
        }
    };
}

pub const X86Profile = enum {
    v2,
    v3,
    v4,

    pub fn name(self: X86Profile) []const u8 {
        return switch (self) {
            .v2 => "x86_64_v2",
            .v3 => "x86_64_v3",
            .v4 => "x86_64_v4",
        };
    }
};

pub fn hostX86Profile() X86Profile {
    return switch (isa.x86.spec.hostProfile()) {
        .x86_64_v4 => .v4,
        .x86_64_v3 => .v3,
        .x86_64_v2 => .v2,
    };
}

pub fn HostX64(comptime darwin: bool) type {
    const v2_machine = if (darwin) image.x86_64_v2_darwin else image.x86_64_v2_linux;
    const v3_machine = if (darwin) image.x86_64_v3_darwin else image.x86_64_v3_linux;
    const v4_machine = if (darwin) image.x86_64_v4_darwin else image.x86_64_v4_linux;
    const Base = On(v2_machine);
    const V3 = On(v3_machine);
    const V4 = On(v4_machine);
    return struct {
        pub const unavailable: ?[]const u8 = Base.unavailable;
        pub const Load = Base.Load;
        pub const Compiler = Base.Compiler;
        pub const initCompiler = Base.initCompiler;
        pub const deinitCompiler = Base.deinitCompiler;
        pub const prepare = Base.prepare;
        pub const discard = Base.discard;

        pub fn activeProfile() X86Profile {
            return hostX86Profile();
        }

        pub fn compileModule(compiler: *Compiler, module: *ir.Operation, reported: *?execution.Reported) execution.ModuleError!execution.Linked {
            return switch (activeProfile()) {
                .v4 => V4.compileModule(compiler, module, reported),
                .v3 => V3.compileModule(compiler, module, reported),
                .v2 => Base.compileModule(compiler, module, reported),
            };
        }
    };
}
