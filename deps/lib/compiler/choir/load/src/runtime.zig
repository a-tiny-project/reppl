const std = @import("std");
const builtin = @import("builtin");
const tldr_image = @import("tldr_image");
const artifact = @import("artifact/root.zig");
const generated = @import("entry.zig");
const image = @import("image.zig");
const signatures_mod = @import("signature.zig");
const target = @import("target.zig");
const value = @import("value.zig");

const Allocator = std.mem.Allocator;
const Signature = artifact.Signature;
const Handle = image.Handle;
const Limits = @import("limits.zig").Limits;

pub const UnavailableError = error{ExecutionUnavailable};
pub const CapacityError = error{ImageTableFull};
pub const HandleError = tldr_image.HandleError;
pub const LookupError = HandleError || error{FunctionNotFound};
pub const CallError = LookupError || error{ SignatureMismatch, EntryUnsupported };
pub const SymbolError = error{ImageTableFull};
pub const InitError = Allocator.Error || SymbolError || UnavailableError || tldr_image.InitError;
pub const BindError = SymbolError || error{MathBoundAfterCompile};
pub const LoadError = Allocator.Error || tldr_image.LoadError;
pub const LoadArtifactError = LoadError || error{InvalidArtifact};

pub const Math = struct {
    exp: *const fn (f64) callconv(.c) f64,
    log: *const fn (f64) callconv(.c) f64,
    log1p: *const fn (f64) callconv(.c) f64,
    expm1: *const fn (f64) callconv(.c) f64,
    sin: *const fn (f64) callconv(.c) f64,
    cos: *const fn (f64) callconv(.c) f64,
};

pub const coremath_symbols = names: {
    const fields = std.meta.fieldNames(Math);
    var names: [fields.len][]const u8 = undefined;
    for (fields, 0..) |field, index| names[index] = "coremath_" ++ field;
    break :names names;
};

pub const ImageLimits = tldr_image.Limits;
pub const Limit = tldr_image.Limit;
pub const Refusal = tldr_image.Refusal;
pub const Usage = tldr_image.Usage;

fn Resolved(comptime Target: type) type {
    return struct {
        address: usize,
        signature: Signature,

        const Entry = @This();

        fn entered(self: *const Entry) error{EntryUnsupported}!void {
            if (!Target.entersSignature(&self.signature)) return error.EntryUnsupported;
        }

        pub fn call(
            self: *const Entry,
            args: []const value.Value,
            results: []value.Value,
        ) error{ SignatureMismatch, EntryUnsupported }!void {
            try value.check(&self.signature, args, results);
            try self.entered();
            Target.enter(self.address, &self.signature, args, results);
        }
    };
}

pub fn Runtime(comptime Target: type) type {
    comptime target.assertTarget(Target);
    return struct {
        allocator: Allocator,
        images: tldr_image.Table,
        metadata: []?image.Metadata,
        metadata_used: usize,
        relocations: @FieldType(Limits, "relocations"),
        refusal: ?Refusal,

        const Self = @This();

        pub const default_executable_policy: target.ExecutablePolicy = if (Target.executable_policy == .linux)
            .linux
        else
            .unverified;

        pub const available = Target.unavailable == null and default_executable_policy != .unverified;

        const Entry: type = Resolved(Target);

        pub fn init(allocator: Allocator, limits: Limits) InitError!Self {
            return initWithExecutablePolicy(allocator, limits, default_executable_policy);
        }

        pub fn initWithExecutablePolicy(
            allocator: Allocator,
            limits: Limits,
            policy: anytype,
        ) InitError!Self {
            if (Target.unavailable != null) return error.ExecutionUnavailable;
            const resolved = tldr_image.host.coerceExecutablePolicy(policy);
            if (resolved == .unverified or resolved != Target.executable_policy)
                return error.UnsupportedPublicationPolicy;
            _ = try tldr_image.host.validateExecutablePolicy(resolved);
            return initWithMapper(allocator, limits, tldr_image.host.mapper(resolved));
        }

        pub fn initWithMapper(
            allocator: Allocator,
            limits: Limits,
            mapper: tldr_image.Mapper,
        ) InitError!Self {
            if (Target.unavailable != null) return error.ExecutionUnavailable;
            if (Target.builtin_count > limits.image.external_symbols) return error.ImageTableFull;
            var self: Self = blk: {
                var images = try tldr_image.Table.init(allocator, limits.image, mapper);
                errdefer images.deinit();
                const metadata = try allocator.alloc(?image.Metadata, limits.image.images);
                errdefer allocator.free(metadata);
                @memset(metadata, null);
                break :blk .{
                    .allocator = allocator,
                    .images = images,
                    .metadata = metadata,
                    .metadata_used = 0,
                    .relocations = limits.relocations,
                    .refusal = null,
                };
            };
            errdefer self.deinit();
            for (0..Target.builtin_count) |index| {
                const builtin_symbol = Target.builtin(index);
                try self.registerExternalSymbol(builtin_symbol.name, builtin_symbol.address);
            }
            return self;
        }

        pub fn deinit(self: *Self) void {
            for (self.metadata[0..self.metadata_used]) |*entry| {
                if (entry.*) |*metadata| metadata.deinit(self.allocator);
            }
            self.images.deinit();
            self.allocator.free(self.metadata);
            self.* = undefined;
        }

        pub fn usage(self: *const Self) Usage {
            return self.images.usage();
        }

        pub fn admitImage(self: *Self) CapacityError!void {
            defer self.refusal = self.images.refusal;
            try self.images.admitImage();
        }

        pub fn admitSections(self: *Self, count: usize) CapacityError!void {
            defer self.refusal = self.images.refusal;
            try self.images.admitSections(count);
        }

        pub fn reserveImages(self: *Self, capacity: u32) (Allocator.Error || error{Overflow})!void {
            if (capacity <= self.images.limits.images) return;
            const next_metadata = try self.allocator.alloc(?image.Metadata, capacity);
            errdefer self.allocator.free(next_metadata);
            @memcpy(next_metadata[0..self.metadata.len], self.metadata);
            @memset(next_metadata[self.metadata.len..], null);
            try self.images.reserveImages(capacity);
            self.allocator.free(self.metadata);
            self.metadata = next_metadata;
        }

        pub fn loadImage(
            self: *Self,
            view: *const tldr_image.Description,
            signatures: []const ?Signature,
            lines: []const target.Line,
        ) LoadError!Handle {
            defer self.refusal = self.images.refusal;
            if (signatures.len != view.symbols.len) return error.InvalidDescription;
            const owned_signatures = try self.allocator.dupe(?Signature, signatures);
            errdefer self.allocator.free(owned_signatures);
            var kept = try image.Lines.init(self.allocator, lines);
            errdefer kept.deinit(self.allocator);
            if (self.relocations == .program) self.images.reserveRelocations(view.relocations.len) catch |err| return switch (err) {
                error.OutOfMemory => error.OutOfMemory,
                error.Overflow => error.InvalidDescription,
            };
            const handle = try self.images.load(view);
            std.debug.assert(self.metadata[handle.index] == null);
            self.metadata[handle.index] = .{
                .handle = handle,
                .signatures = owned_signatures,
                .lines = kept,
            };
            self.metadata_used = @max(self.metadata_used, @as(usize, handle.index) + 1);
            return handle;
        }

        pub fn loadArtifact(self: *Self, art: *const artifact.Artifact) LoadArtifactError!Handle {
            defer self.refusal = self.images.refusal;
            if (art.metadata.kind != .machine_code) return error.InvalidArtifact;
            if (art.metadata.target.architecture != Target.architecture) return error.ArchitectureMismatch;
            const arch = Target.image_architecture orelse return error.ArchitectureMismatch;
            const buffers = art.payload.buffers.items;
            if (buffers.len == 0 or buffers[0].format != .machine_code or buffers[0].bytes.len == 0) {
                return error.InvalidArtifact;
            }
            for (buffers[1..]) |buffer| {
                if (buffer.format != .raw) return error.InvalidArtifact;
            }

            var arena_state = std.heap.ArenaAllocator.init(self.allocator);
            defer arena_state.deinit();
            const arena = arena_state.allocator();

            const sections = try arena.alloc(tldr_image.Section, buffers.len);
            sections[0] = .{
                .access = .code,
                .bytes = buffers[0].bytes,
                .size = buffers[0].bytes.len,
                .alignment = std.math.cast(u32, @max(buffers[0].alignment, 1)) orelse return error.InvalidArtifact,
            };
            for (buffers[1..], sections[1..]) |buffer, *section| {
                section.* = .{
                    .access = .rodata,
                    .bytes = buffer.bytes,
                    .size = buffer.bytes.len,
                    .alignment = std.math.cast(u32, @max(buffer.alignment, 1)) orelse return error.InvalidArtifact,
                };
            }

            var symbols: std.ArrayList(tldr_image.Symbol) = .empty;
            var signatures: std.ArrayList(?Signature) = .empty;
            var function_count: usize = 0;
            for (art.linkage.provided_symbols.items) |provided| {
                switch (provided.kind) {
                    .function => {
                        if (!std.mem.eql(u8, provided.name, buffers[0].name)) return error.InvalidArtifact;
                        const sig = provided.signature orelse return error.InvalidArtifact;
                        if (!sig.isValid() or !Target.admitsSignature(&sig) or !Target.entersSignature(&sig)) {
                            return error.InvalidArtifact;
                        }
                        try symbols.append(arena, .{
                            .name = provided.name,
                            .section = 0,
                            .offset = 0,
                            .size = buffers[0].bytes.len,
                            .kind = .function,
                        });
                        try signatures.append(arena, sig);
                        function_count += 1;
                    },
                    .data => {
                        const sec_idx = findDataSection(buffers, provided.name) orelse return error.InvalidArtifact;
                        try symbols.append(arena, .{
                            .name = provided.name,
                            .section = sec_idx,
                            .offset = 0,
                            .size = buffers[sec_idx].bytes.len,
                            .kind = .object,
                        });
                        try signatures.append(arena, null);
                    },
                    .unknown, .runtime => return error.InvalidArtifact,
                }
            }
            if (function_count == 0) return error.InvalidArtifact;

            var imports: std.ArrayList(tldr_image.Import) = .empty;
            var relocations: std.ArrayList(tldr_image.Relocation) = .empty;
            for (art.linkage.relocations.items) |rel| {
                const rel_target: tldr_image.Target = if (findDataSection(buffers, rel.symbol)) |sec_idx|
                    .{ .local = .{ .section = sec_idx, .offset = 0 } }
                else if (std.mem.eql(u8, rel.symbol, buffers[0].name))
                    .{ .local = .{ .section = 0, .offset = 0 } }
                else blk: {
                    const import_index = try internImport(arena, &imports, rel.symbol, if (rel.kind == .call) .function else .object);
                    break :blk .{ .import = import_index };
                };
                const kind: tldr_image.Kind = switch (rel.kind) {
                    .absolute => blk: {
                        if (rel.width_bits != null and rel.width_bits.? != 64) return error.UnsupportedRelocation;
                        break :blk .abs64;
                    },
                    .call => blk: {
                        if (rel.width_bits) |bits| {
                            if (bits == 64) break :blk .abs64;
                            if (bits == 32 and arch == .x86_64) break :blk .x86_64_branch32;
                            return error.UnsupportedRelocation;
                        }
                        if (arch == .x86_64) break :blk .x86_64_branch32;
                        return error.UnsupportedRelocation;
                    },
                    .relative => blk: {
                        if ((rel.width_bits == null or rel.width_bits.? == 32) and arch == .x86_64) {
                            break :blk .x86_64_pc32;
                        }
                        return error.UnsupportedRelocation;
                    },
                    .unknown, .got, .plt => return error.UnsupportedRelocation,
                };
                try relocations.append(arena, .{
                    .section = 0,
                    .offset = rel.offset,
                    .target = rel_target,
                    .kind = kind,
                    .addend = rel.addend,
                });
            }

            const raw: tldr_image.Description = .{
                .architecture = arch,
                .sections = sections,
                .symbols = symbols.items,
                .imports = imports.items,
                .relocations = relocations.items,
            };
            const bridged = try tldr_image.bridge.bridged(arena, &raw);
            return self.loadImage(&bridged, signatures.items, &.{});
        }

        pub fn release(self: *Self, handle: Handle) HandleError!void {
            _ = try self.images.mappedBytes(handle);
            self.metadata[handle.index].?.deinit(self.allocator);
            self.metadata[handle.index] = null;
            try self.images.release(handle);
        }

        fn symbol(self: *const Self, handle: Handle, name: []const u8) LookupError!tldr_image.Resolved {
            const found = self.images.resolve(handle, name) catch |err| return switch (err) {
                error.InvalidHandle => error.InvalidHandle,
                error.SymbolNotFound => error.FunctionNotFound,
            };
            if (found.kind != .function) return error.FunctionNotFound;
            return found;
        }

        pub fn functionSize(self: *const Self, handle: Handle, name: []const u8) LookupError!u64 {
            return (try self.symbol(handle, name)).size;
        }

        fn findFunction(self: *const Self, handle: Handle, name: []const u8) LookupError!Entry {
            const found = try self.symbol(handle, name);
            const sig = self.metadata[handle.index].?.signatures[found.symbol] orelse return error.FunctionNotFound;
            return .{ .address = found.address, .signature = sig };
        }

        pub fn functionAddress(
            self: *const Self,
            handle: Handle,
            name: []const u8,
        ) LookupError!usize {
            const found = try self.symbol(handle, name);
            return found.address;
        }

        pub fn functionCode(
            self: *const Self,
            handle: Handle,
            name: []const u8,
        ) LookupError![]const u8 {
            const found = try self.symbol(handle, name);
            const start: [*]const u8 = @ptrFromInt(found.address);
            return start[0..@intCast(found.size)];
        }

        pub fn functionSignature(
            self: *const Self,
            handle: Handle,
            name: []const u8,
        ) LookupError!Signature {
            const found = try self.findFunction(handle, name);
            return found.signature;
        }

        pub fn getFunction(
            self: *const Self,
            handle: Handle,
            name: []const u8,
            comptime FunctionPointer: type,
        ) CallError!FunctionPointer {
            const expected = signatures_mod.ofZigFunction(FunctionPointer);
            const found = try self.findFunction(handle, name);
            if (!found.signature.eql(&expected)) return error.SignatureMismatch;
            try found.entered();
            generated.lending();
            return @ptrFromInt(found.address);
        }

        pub fn call(
            self: *const Self,
            handle: Handle,
            name: []const u8,
            args: []const value.Value,
            results: []value.Value,
        ) CallError!void {
            const found = try self.findFunction(handle, name);
            try found.call(args, results);
        }

        pub fn registerExternalSymbol(
            self: *Self,
            name: []const u8,
            address: usize,
        ) SymbolError!void {
            defer self.refusal = self.images.refusal;
            try self.images.bind(name, address);
        }

        pub fn bindMath(self: *Self, routines: Math) BindError!void {
            if (self.metadata_used != 0) return error.MathBoundAfterCompile;
            defer self.refusal = self.images.refusal;
            inline for (comptime std.meta.fieldNames(Math), coremath_symbols) |name, bound| {
                comptime std.debug.assert(std.mem.eql(u8, "coremath_" ++ name, bound));
                try self.images.bind(bound, @intFromPtr(@field(routines, name)));
            }
        }

        pub fn writeDebugMap(self: *Self, writer: anytype) !bool {
            var any = false;
            for (self.metadata[0..self.metadata_used]) |maybe| {
                const metadata = maybe orelse continue;
                var row: usize = 0;
                for (0..metadata.signatures.len) |index| {
                    const symbol_index: u32 = @intCast(index);
                    const found = self.images.symbol(metadata.handle, symbol_index) catch unreachable;
                    if (found.kind != .function) continue;
                    if (!any) try writer.writeAll("JIT debug map\n");
                    any = true;
                    const name = self.images.symbolName(metadata.handle, symbol_index) catch unreachable;
                    try writer.print("fn {s} 0x{x}..0x{x}\n", .{
                        name, found.address, found.address + found.size,
                    });
                    const rows = metadata.lines.rows;
                    while (row < rows.len and rows[row].function == index) : (row += 1) {
                        const at = rows[row];
                        try writer.print("  +0x{x:0>4} 0x{x} {s}:{d}:{d}\n", .{
                            at.offset, found.address + at.offset, metadata.lines.file(at), at.line, at.column,
                        });
                    }
                }
            }
            return any;
        }
    };
}

fn findDataSection(buffers: []const artifact.ArtifactBuffer, name: []const u8) ?u16 {
    for (buffers[1..], 1..) |buffer, index| {
        if (std.mem.eql(u8, buffer.name, name)) return @intCast(index);
    }
    return null;
}

fn internImport(
    arena: Allocator,
    imports: *std.ArrayList(tldr_image.Import),
    name: []const u8,
    kind: tldr_image.SymbolKind,
) Allocator.Error!u32 {
    for (imports.items, 0..) |entry, index| {
        if (std.mem.eql(u8, entry.name, name)) return @intCast(index);
    }
    const index: u32 = @intCast(imports.items.len);
    try imports.append(arena, .{ .name = name, .kind = kind });
    return index;
}

fn testRetCode() []const u8 {
    return switch (builtin.cpu.arch) {
        .x86_64 => &.{0xc3},
        .aarch64 => &.{ 0xc0, 0x03, 0x5f, 0xd6 },
        .riscv64 => &.{ 0x67, 0x80, 0x00, 0x00 },
        else => &.{},
    };
}

fn testRuntime(allocator: Allocator, limits: Limits) InitError!@import("host.zig").native.Runtime {
    const Native = @import("host.zig").native.Runtime;
    if (comptime builtin.os.tag == .macos) {
        return Native.initWithExecutablePolicy(allocator, limits, .macos_non_hardened);
    }
    return Native.init(allocator, limits);
}
