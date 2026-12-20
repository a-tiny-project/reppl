const std = @import("std");
const builtin = @import("builtin");
const isa = @import("isa");
const binary = @import("binary.zig");
const bound_symbols = @import("bound.zig");
const description_mod = @import("description.zig");
const relocation = @import("relocation.zig");

const Allocator = std.mem.Allocator;
const Architecture = description_mod.Architecture;
const Description = description_mod.Description;
const SymbolKind = description_mod.SymbolKind;
const Window = description_mod.Window;

pub const supported = switch (builtin.cpu.arch) {
    .x86_64 => builtin.os.tag == .linux or builtin.os.tag == .macos,
    .aarch64 => builtin.os.tag == .linux or builtin.os.tag == .macos,
    .riscv64 => builtin.os.tag == .linux,
    else => false,
};

pub const host_architecture: Architecture = switch (builtin.cpu.arch) {
    .aarch64 => .aarch64,
    .riscv64 => .riscv64,
    else => .x86_64,
};

pub const MapError = error{
    AccessDenied,
    OutOfMemory,
    PermissionDenied,
    UnsupportedPlatform,
    MapFailed,
};

pub const ProtectError = error{
    AccessDenied,
    InvalidMapping,
    OutOfMemory,
    PermissionDenied,
    UnsupportedPlatform,
    ProtectFailed,
};

pub const PublicationError = MapError || ProtectError || error{
    InvalidExecutableExtent,
    InvalidPublication,
    InvalidPatch,
    UnsupportedPublicationPolicy,
    PublicationFailed,
};

pub const Patch = struct {
    offset: usize,
    bytes: [8]u8,
    len: u8,
};

pub const Piece = struct {
    offset: usize,
    bytes: []const u8,
};

pub const Extent = struct {
    code_bytes: usize,
    data_bytes: usize = 0,
};

pub const MappingPhase = enum(u8) {
    building,
    callable,
    failed,
    closed,
};

pub const Mapping = struct {
    code: []align(std.heap.page_size_min) u8,
    data: []align(std.heap.page_size_min) u8,
    used: usize,
    phase: MappingPhase = .building,

    pub fn reservationAddress(self: *const Mapping) usize {
        std.debug.assert(self.phase == .building);
        return @intFromPtr(self.code.ptr);
    }

    pub fn mappedBytes(self: *const Mapping) usize {
        std.debug.assert(self.phase != .closed);
        return self.code.len + self.data.len;
    }
};

pub const ProtectHook = *const fn () void;

pub const Mapper = struct {
    context: ?*anyopaque = null,
    supported: bool = true,
    architecture: Architecture = host_architecture,
    vtable: *const VTable,

    pub const VTable = struct {
        validate: *const fn (?*anyopaque) error{UnsupportedPublicationPolicy}!void,
        pageSize: *const fn (?*anyopaque) usize,
        availableFeatures: *const fn (?*anyopaque) u32,
        map: *const fn (?*anyopaque, Extent) PublicationError!Mapping,
        protectReadOnly: *const fn (?*anyopaque, []align(std.heap.page_size_min) u8) PublicationError!void,
        publish: *const fn (?*anyopaque, *Mapping, []const Piece, []const Patch) PublicationError!void,
        unmap: *const fn (?*anyopaque, *Mapping) void,
    };

    pub fn pageAlign(self: Mapper, byte_count: usize) ?usize {
        return binary.alignForward(usize, byte_count, self.vtable.pageSize(self.context));
    }
};

pub const BufferMapper = struct {
    allocator: Allocator,
    architecture: Architecture = host_architecture,
    features: u32 = 0,
    page_size: usize = std.heap.page_size_min,
    supported: bool = true,
    policy_valid: bool = true,
    read_only_bytes: usize = 0,

    pub fn mapper(self: *BufferMapper) Mapper {
        return .{
            .context = self,
            .supported = self.supported,
            .architecture = self.architecture,
            .vtable = &vtable,
        };
    }

    const vtable: Mapper.VTable = .{
        .validate = validate,
        .pageSize = pageSize,
        .availableFeatures = availableFeatures,
        .map = map,
        .protectReadOnly = protectReadOnly,
        .publish = publish,
        .unmap = unmap,
    };

    fn selfOf(raw: ?*anyopaque) *BufferMapper {
        return @ptrCast(@alignCast(raw.?));
    }

    fn validate(raw: ?*anyopaque) error{UnsupportedPublicationPolicy}!void {
        const self = selfOf(raw);
        if (!self.policy_valid or !std.math.isPowerOfTwo(self.page_size) or self.page_size < std.heap.page_size_min) {
            return error.UnsupportedPublicationPolicy;
        }
    }

    fn pageSize(raw: ?*anyopaque) usize {
        return selfOf(raw).page_size;
    }

    fn availableFeatures(raw: ?*anyopaque) u32 {
        return selfOf(raw).features;
    }

    fn map(raw: ?*anyopaque, extent: Extent) PublicationError!Mapping {
        const self = selfOf(raw);
        try validate(raw);
        if (extent.code_bytes == 0) return error.InvalidExecutableExtent;
        const code_aligned = binary.alignForward(usize, extent.code_bytes, self.page_size) orelse
            return error.InvalidExecutableExtent;
        const data_aligned = if (extent.data_bytes == 0)
            0
        else
            binary.alignForward(usize, extent.data_bytes, self.page_size) orelse
                return error.InvalidExecutableExtent;
        const total = std.math.add(usize, code_aligned, data_aligned) catch
            return error.InvalidExecutableExtent;
        const whole = self.allocator.alignedAlloc(
            u8,
            .fromByteUnits(std.heap.page_size_min),
            total,
        ) catch return error.OutOfMemory;
        @memset(whole, 0);
        return .{
            .code = whole[0..code_aligned],
            .data = @alignCast(whole[code_aligned..]),
            .used = extent.code_bytes,
            .phase = .building,
        };
    }

    fn protectReadOnly(raw: ?*anyopaque, bytes: []align(std.heap.page_size_min) u8) PublicationError!void {
        selfOf(raw).read_only_bytes = bytes.len;
    }

    fn publish(raw: ?*anyopaque, mapping: *Mapping, pieces: []const Piece, patches: []const Patch) PublicationError!void {
        try validate(raw);
        if (mapping.phase != .building or mapping.used == 0 or mapping.used > mapping.code.len) {
            return error.InvalidPublication;
        }
        errdefer mapping.phase = .failed;
        var end: usize = 0;
        for (pieces) |piece| {
            if (piece.offset < end or piece.offset > mapping.used or piece.bytes.len > mapping.used - piece.offset) {
                return error.InvalidPublication;
            }
            end = piece.offset + piece.bytes.len;
        }
        for (patches) |entry| {
            if (entry.len == 0 or entry.len > 8 or entry.offset > mapping.used or entry.len > mapping.used - entry.offset) {
                return error.InvalidPatch;
            }
        }
        const target = mapping.code[0..mapping.used];
        end = 0;
        for (pieces) |piece| {
            @memset(target[end..piece.offset], 0);
            @memcpy(target[piece.offset..][0..piece.bytes.len], piece.bytes);
            end = piece.offset + piece.bytes.len;
        }
        @memset(target[end..], 0);
        for (patches) |entry| {
            @memcpy(target[entry.offset..][0..entry.len], entry.bytes[0..entry.len]);
        }
        mapping.phase = .callable;
    }

    fn unmap(raw: ?*anyopaque, mapping: *Mapping) void {
        std.debug.assert(mapping.phase != .closed);
        const whole: []align(std.heap.page_size_min) u8 = mapping.code.ptr[0 .. mapping.code.len + mapping.data.len];
        selfOf(raw).allocator.free(whole);
        mapping.phase = .closed;
    }
};

pub fn sysMapper(comptime sys_mod: type, policy: sys_mod.memory.ExecutablePolicy) Mapper {
    comptime {
        std.debug.assert(sys_mod.cpu.X86Profile.v2.features().bits() == isa.x86.spec.v2_features.bits());
        std.debug.assert(sys_mod.cpu.X86Profile.v3.features().bits() == isa.x86.spec.v3_features.bits());
        std.debug.assert(sys_mod.cpu.X86Profile.v4.features().bits() == isa.x86.spec.v4_features.bits());
        std.debug.assert(sys_mod.cpu.Aarch64Profile.v8_1.features().bits() == isa.aarch64.spec.v8_1_features.bits());
        std.debug.assert(@sizeOf(Piece) == @sizeOf(sys_mod.memory.ExecutablePiece));
        std.debug.assert(@alignOf(Piece) == @alignOf(sys_mod.memory.ExecutablePiece));
        std.debug.assert(@offsetOf(Piece, "offset") == @offsetOf(sys_mod.memory.ExecutablePiece, "offset"));
        std.debug.assert(@offsetOf(Piece, "bytes") == @offsetOf(sys_mod.memory.ExecutablePiece, "bytes"));
        std.debug.assert(@sizeOf(Patch) == @sizeOf(sys_mod.memory.ExecutablePatch));
        std.debug.assert(@alignOf(Patch) == @alignOf(sys_mod.memory.ExecutablePatch));
        std.debug.assert(@offsetOf(Patch, "offset") == @offsetOf(sys_mod.memory.ExecutablePatch, "offset"));
        std.debug.assert(@offsetOf(Patch, "bytes") == @offsetOf(sys_mod.memory.ExecutablePatch, "bytes"));
        std.debug.assert(@offsetOf(Patch, "len") == @offsetOf(sys_mod.memory.ExecutablePatch, "len"));
    }
    return switch (policy) {
        inline else => |tag| .{
            .supported = supported,
            .architecture = host_architecture,
            .vtable = &struct {
                const table: Mapper.VTable = .{
                    .validate = validateFn,
                    .pageSize = pageSizeFn,
                    .availableFeatures = availableFeaturesFn,
                    .map = mapFn,
                    .protectReadOnly = protectReadOnlyFn,
                    .publish = publishFn,
                    .unmap = unmapFn,
                };

                fn validateFn(_: ?*anyopaque) error{UnsupportedPublicationPolicy}!void {
                    try sys_mod.memory.validateExecutablePolicy(tag);
                }

                fn pageSizeFn(_: ?*anyopaque) usize {
                    return sys_mod.memory.pageSize();
                }

                fn availableFeaturesFn(_: ?*anyopaque) u32 {
                    return sys_mod.cpu.hostFeatureBits();
                }

                fn mapFn(_: ?*anyopaque, extent: Extent) PublicationError!Mapping {
                    const raw = try sys_mod.memory.ExecutableMapping.init(.{
                        .code_bytes = extent.code_bytes,
                        .data_bytes = extent.data_bytes,
                    }, tag);
                    return .{
                        .code = raw.mapping,
                        .data = raw.data,
                        .used = raw.used,
                        .phase = .building,
                    };
                }

                fn protectReadOnlyFn(_: ?*anyopaque, bytes: []align(std.heap.page_size_min) u8) PublicationError!void {
                    try sys_mod.memory.protect(bytes, .{ .read = true });
                }

                fn publishFn(_: ?*anyopaque, mapping: *Mapping, pieces: []const Piece, patches: []const Patch) PublicationError!void {
                    if (mapping.phase != .building) return error.InvalidPublication;
                    var raw: sys_mod.memory.ExecutableMapping = .{
                        .mapping = mapping.code,
                        .data = mapping.data,
                        .used = mapping.used,
                        .policy = tag,
                    };
                    errdefer mapping.phase = .failed;
                    const sys_pieces: [*]const sys_mod.memory.ExecutablePiece = @ptrCast(pieces.ptr);
                    const sys_patches: [*]const sys_mod.memory.ExecutablePatch = @ptrCast(patches.ptr);
                    try raw.publish(sys_pieces[0..pieces.len], sys_patches[0..patches.len]);
                    mapping.phase = .callable;
                }

                fn unmapFn(_: ?*anyopaque, mapping: *Mapping) void {
                    std.debug.assert(mapping.phase != .closed);
                    var raw: sys_mod.memory.ExecutableMapping = .{
                        .mapping = mapping.code,
                        .data = mapping.data,
                        .used = mapping.used,
                        .policy = tag,
                    };
                    raw.deinit();
                    mapping.phase = .closed;
                }
            }.table,
        },
    };
}

pub const Limits = struct {
    images: u32,
    mapped_bytes: u64,
    external_symbols: u32,
    external_name_bytes: u32,
    sections: u32,
    imports: u32,
    relocations: u32,

    pub fn storageBytes(self: Limits) error{Overflow}!u64 {
        var total: u64 = 0;
        total = try std.math.add(u64, total, try std.math.mul(u64, self.images, @sizeOf(Slot)));
        total = try std.math.add(u64, total, try std.math.mul(u64, occupancyWords(self.images), @sizeOf(u64)));
        total = try std.math.add(u64, total, try bound_symbols.Bound.storageBytes(self.external_symbols, self.external_name_bytes));
        total = try std.math.add(u64, total, try std.math.mul(u64, self.sections, @sizeOf(u64) + @sizeOf(Piece)));
        total = try std.math.add(u64, total, try std.math.mul(u64, self.imports, @sizeOf(usize)));
        total = try std.math.add(u64, total, try std.math.mul(u64, self.relocations, @sizeOf(Window) + @sizeOf(Patch)));
        return total;
    }
};

pub const Limit = enum {
    images,
    mapped_bytes,
    external_symbols,
    external_name_bytes,
    sections,
    imports,
    relocations,
};

pub const Refusal = struct {
    limit: Limit,
    bound: u64,
    in_use: u64,
    requested: u64,
};

pub const Handle = struct {
    index: u32,
    generation: u32,
};

pub const Resolved = struct {
    address: usize,
    symbol: u32,
    size: u64,
    kind: SymbolKind,
};

pub const Usage = struct {
    images: u32,
    mapped_bytes: u64,
    external_symbols: u32,
    external_name_bytes: u32,
};

pub const InitError = Allocator.Error || error{ UnsupportedArchitecture, UnsupportedPublicationPolicy, Overflow };
pub const CapacityError = error{ImageTableFull};
pub const BindError = CapacityError;
pub const LoadError = description_mod.Error || CapacityError || relocation.PatchError ||
    PublicationError || error{SymbolNotFound};
pub const HandleError = error{InvalidHandle};
pub const ResolveError = HandleError || error{SymbolNotFound};

const ImageSymbol = extern struct {
    address: u64,
    size: u64,
    name_offset: u32,
    name_len: u32,
    kind: u32,
    reserved: u32 = 0,
};

const Slot = struct {
    generation: u32 = 0,
    live: bool = false,
    mapping: ?Mapping = null,
    writable: []u8 = &.{},
    symbols: []const ImageSymbol = &.{},
    index: []const u32 = &.{},
    names: []const u8 = &.{},
};

fn occupancyWords(images: u32) u64 {
    return (@as(u64, images) + 63) / 64;
}

pub const Table = struct {
    allocator: Allocator,
    limits: Limits,
    mapper: Mapper,
    slots: []Slot,
    vacant: []u64,
    bound: bound_symbols.Bound,
    live_images: u32 = 0,
    mapped_bytes: u64 = 0,
    refusal: ?Refusal = null,
    unresolved: ?u32 = null,
    available_features: ?u32 = null,

    windows: []Window,
    section_offsets: []u64,
    pieces: []Piece,
    import_addresses: []usize,
    patches: []Patch,

    pub fn init(allocator: Allocator, limits: Limits, mapper: Mapper) InitError!Table {
        if (!mapper.supported) return error.UnsupportedArchitecture;
        try mapper.vtable.validate(mapper.context);
        _ = try limits.storageBytes();

        const slots = try allocator.alloc(Slot, limits.images);
        errdefer allocator.free(slots);
        @memset(slots, .{});
        const vacant = try allocator.alloc(u64, @intCast(occupancyWords(limits.images)));
        errdefer allocator.free(vacant);
        @memset(vacant, 0);
        for (0..limits.images) |index| vacant[index / 64] |= @as(u64, 1) << @intCast(index % 64);
        var bound = try bound_symbols.Bound.init(allocator, limits.external_symbols, limits.external_name_bytes);
        errdefer bound.deinit(allocator);
        const windows = try allocator.alloc(Window, limits.relocations);
        errdefer allocator.free(windows);
        const section_offsets = try allocator.alloc(u64, limits.sections);
        errdefer allocator.free(section_offsets);
        const pieces = try allocator.alloc(Piece, limits.sections);
        errdefer allocator.free(pieces);
        const import_addresses = try allocator.alloc(usize, limits.imports);
        errdefer allocator.free(import_addresses);
        const patches = try allocator.alloc(Patch, limits.relocations);
        return .{
            .allocator = allocator,
            .limits = limits,
            .mapper = mapper,
            .slots = slots,
            .vacant = vacant,
            .bound = bound,
            .windows = windows,
            .section_offsets = section_offsets,
            .pieces = pieces,
            .import_addresses = import_addresses,
            .patches = patches,
        };
    }

    pub fn reserveImages(self: *Table, capacity: u32) (Allocator.Error || error{Overflow})!void {
        if (capacity <= self.limits.images) return;
        var next_limits = self.limits;
        next_limits.images = capacity;
        _ = try next_limits.storageBytes();
        const slots = try self.allocator.alloc(Slot, capacity);
        errdefer self.allocator.free(slots);
        @memcpy(slots[0..self.slots.len], self.slots);
        @memset(slots[self.slots.len..], .{});
        const vacant = try self.allocator.alloc(u64, @intCast(occupancyWords(capacity)));
        errdefer self.allocator.free(vacant);
        @memset(vacant, 0);
        @memcpy(vacant[0..self.vacant.len], self.vacant);
        for (self.slots.len..capacity) |index| vacant[index / 64] |= @as(u64, 1) << @intCast(index % 64);
        self.allocator.free(self.slots);
        self.allocator.free(self.vacant);
        self.slots = slots;
        self.vacant = vacant;
        self.limits.images = capacity;
    }

    pub fn reserveRelocations(self: *Table, capacity: usize) (Allocator.Error || error{Overflow})!void {
        if (capacity <= self.limits.relocations) return;
        var next_limits = self.limits;
        next_limits.relocations = std.math.cast(u32, capacity) orelse return error.Overflow;
        _ = try next_limits.storageBytes();
        const windows = try self.allocator.alloc(Window, capacity);
        errdefer self.allocator.free(windows);
        const patches = try self.allocator.alloc(Patch, capacity);
        self.allocator.free(self.windows);
        self.allocator.free(self.patches);
        self.windows = windows;
        self.patches = patches;
        self.limits = next_limits;
    }

    pub fn deinit(self: *Table) void {
        for (self.slots) |*slot| {
            if (slot.live) {
                if (slot.mapping) |*mapping| self.mapper.vtable.unmap(self.mapper.context, mapping);
            }
        }
        const allocator = self.allocator;
        allocator.free(self.slots);
        allocator.free(self.vacant);
        self.bound.deinit(allocator);
        allocator.free(self.windows);
        allocator.free(self.section_offsets);
        allocator.free(self.pieces);
        allocator.free(self.import_addresses);
        allocator.free(self.patches);
        self.* = undefined;
    }

    pub fn usage(self: *const Table) Usage {
        return .{
            .images = self.live_images,
            .mapped_bytes = self.mapped_bytes,
            .external_symbols = self.bound.count,
            .external_name_bytes = self.bound.name_bytes,
        };
    }

    pub fn bind(self: *Table, name: []const u8, address: usize) BindError!void {
        std.debug.assert(name.len != 0);
        const refused = self.bound.put(name, address) orelse return;
        return switch (refused) {
            .entries => self.refuse(.external_symbols, self.limits.external_symbols, self.bound.count, 1),
            .name_bytes => self.refuse(.external_name_bytes, self.limits.external_name_bytes, self.bound.name_bytes, name.len),
        };
    }

    pub fn boundAddress(self: *const Table, name: []const u8) ?usize {
        const address = self.bound.get(name) orelse return null;
        return if (address == 0) null else address;
    }

    pub fn admitsImage(self: *const Table) bool {
        return self.vacantSlot() != null;
    }

    pub fn admitImage(self: *Table) CapacityError!void {
        if (self.vacantSlot() == null)
            return self.refuse(.images, self.limits.images, self.live_images, 1);
    }

    pub fn load(self: *Table, description: *const Description) LoadError!Handle {
        self.unresolved = null;
        try self.admitCounts(description);
        const available = self.available_features orelse
            self.mapper.vtable.availableFeatures(self.mapper.context);
        try description_mod.validateFor(description, self.mapper.architecture, available, self.windows);
        const slot_index = self.vacantSlot() orelse
            return self.refuse(.images, self.limits.images, self.live_images, 1);
        if (description.isEmpty()) return self.install(slot_index, null, &.{}, .{
            .symbols = &.{},
            .index = &.{},
            .names = &.{},
        });
        for (description.imports, self.import_addresses[0..description.imports.len], 0..) |import, *address, index| {
            address.* = self.boundAddress(import.name) orelse {
                self.unresolved = @intCast(index);
                return error.SymbolNotFound;
            };
        }

        const layout = try Layout.of(self.mapper, description, self.section_offsets[0..description.sections.len]);
        const charge = layout.charge(self.mapper) orelse
            return self.refuse(.mapped_bytes, self.limits.mapped_bytes, self.mapped_bytes, std.math.maxInt(u64));
        const total_mapped = std.math.add(u64, self.mapped_bytes, charge) catch
            return self.refuse(.mapped_bytes, self.limits.mapped_bytes, self.mapped_bytes, charge);
        if (total_mapped > self.limits.mapped_bytes)
            return self.refuse(.mapped_bytes, self.limits.mapped_bytes, self.mapped_bytes, charge);

        var mapping = try self.mapper.vtable.map(self.mapper.context, .{
            .code_bytes = layout.code_bytes,
            .data_bytes = layout.data_bytes,
        });
        errdefer self.mapper.vtable.unmap(self.mapper.context, &mapping);
        std.debug.assert(mapping.mappedBytes() == charge);
        const code_base: u64 = mapping.reservationAddress();
        const data_base: u64 = @intFromPtr(mapping.data.ptr);
        const offsets = self.section_offsets[0..description.sections.len];

        var piece_count: usize = 0;
        for (description.sections, offsets) |section, offset| {
            switch (section.access) {
                .code => if (section.bytes.len != 0) {
                    self.pieces[piece_count] = .{ .offset = @intCast(offset), .bytes = section.bytes };
                    piece_count += 1;
                },
                .rodata, .data => @memcpy(mapping.data[@intCast(offset)..][0..section.bytes.len], section.bytes),
            }
        }

        var patch_count: usize = 0;
        for (description.relocations) |entry| {
            const section = description.sections[entry.section];
            const place_offset = offsets[entry.section] + entry.offset;
            const place = baseOf(section.access, code_base, data_base) + place_offset;
            const target: u64 = switch (entry.target) {
                .local => |local| baseOf(description.sections[local.section].access, code_base, data_base) +
                    offsets[local.section] + local.offset,
                .import => |index| self.import_addresses[index],
            };
            const original = switch (section.access) {
                .code => section.bytes[@intCast(entry.offset)..],
                .rodata, .data => mapping.data[@intCast(place_offset)..],
            };
            const bytes = try relocation.patch(entry, original, place, target);
            const width = entry.width();
            switch (section.access) {
                .code => {
                    self.patches[patch_count] = .{ .offset = @intCast(place_offset), .bytes = bytes, .len = width };
                    patch_count += 1;
                },
                .rodata, .data => @memcpy(mapping.data[@intCast(place_offset)..][0..width], bytes[0..width]),
            }
        }

        const table = layout.writeSymbols(description, offsets, code_base, data_base, mapping.data);
        if (layout.read_only_bytes != 0) {
            const read_only: []align(std.heap.page_size_min) u8 = @alignCast(mapping.data[0..layout.read_only_pages]);
            try self.mapper.vtable.protectReadOnly(self.mapper.context, read_only);
        }
        try self.mapper.vtable.publish(
            self.mapper.context,
            &mapping,
            self.pieces[0..piece_count],
            self.patches[0..patch_count],
        );

        const writable_end = @max(layout.data_bytes, layout.read_only_pages);
        return self.install(slot_index, mapping, mapping.data[layout.read_only_pages..writable_end], table);
    }

    fn install(
        self: *Table,
        slot_index: u32,
        mapping: ?Mapping,
        writable: []u8,
        symbols: Layout.Written,
    ) Handle {
        const charge = if (mapping) |*extent| extent.mappedBytes() else 0;
        const slot = &self.slots[slot_index];
        std.debug.assert(!slot.live);
        std.debug.assert(slot.generation != std.math.maxInt(u32));
        slot.* = .{
            .generation = slot.generation + 1,
            .live = true,
            .mapping = mapping,
            .writable = writable,
            .symbols = symbols.symbols,
            .index = symbols.index,
            .names = symbols.names,
        };
        self.vacant[slot_index / 64] &= ~(@as(u64, 1) << @intCast(slot_index % 64));
        self.live_images += 1;
        self.mapped_bytes += charge;
        return .{ .index = slot_index, .generation = slot.generation };
    }

    pub fn release(self: *Table, handle: Handle) HandleError!void {
        const slot = try self.liveSlot(handle);
        const credit = if (slot.mapping) |*mapping| mapping.mappedBytes() else 0;
        if (slot.mapping) |*mapping| self.mapper.vtable.unmap(self.mapper.context, mapping);
        slot.mapping = null;
        slot.writable = &.{};
        slot.live = false;
        slot.symbols = &.{};
        slot.index = &.{};
        slot.names = &.{};
        std.debug.assert(self.live_images != 0 and self.mapped_bytes >= credit);
        self.live_images -= 1;
        self.mapped_bytes -= credit;
        if (slot.generation != std.math.maxInt(u32)) {
            self.vacant[handle.index / 64] |= @as(u64, 1) << @intCast(handle.index % 64);
        }
    }

    pub fn resolve(self: *const Table, handle: Handle, name: []const u8) ResolveError!Resolved {
        const slot = try self.liveSlotConst(handle);
        if (slot.index.len == 0) return error.SymbolNotFound;
        const mask = slot.index.len - 1;
        var probe: usize = @intCast(std.hash.Wyhash.hash(0, name) & mask);
        for (0..slot.index.len) |_| {
            const entry = slot.index[probe];
            if (entry == 0) return error.SymbolNotFound;
            const entry_symbol = slot.symbols[entry - 1];
            if (std.mem.eql(u8, slot.names[entry_symbol.name_offset..][0..entry_symbol.name_len], name))
                return resolved(entry_symbol, entry - 1);
            probe = (probe + 1) & mask;
        }
        return error.SymbolNotFound;
    }

    pub fn symbol(self: *const Table, handle: Handle, index: u32) ResolveError!Resolved {
        const slot = try self.liveSlotConst(handle);
        if (index >= slot.symbols.len) return error.SymbolNotFound;
        return resolved(slot.symbols[index], index);
    }

    pub fn symbolName(self: *const Table, handle: Handle, index: u32) ResolveError![]const u8 {
        const slot = try self.liveSlotConst(handle);
        if (index >= slot.symbols.len) return error.SymbolNotFound;
        const entry = slot.symbols[index];
        return slot.names[entry.name_offset..][0..entry.name_len];
    }

    pub fn writableData(self: *const Table, handle: Handle) HandleError![]u8 {
        return (try self.liveSlotConst(handle)).writable;
    }

    pub fn mappedBytes(self: *const Table, handle: Handle) HandleError!u64 {
        const slot = try self.liveSlotConst(handle);
        return if (slot.mapping) |*mapping| mapping.mappedBytes() else 0;
    }

    fn resolved(entry: ImageSymbol, index: u32) Resolved {
        return .{
            .address = @intCast(entry.address),
            .symbol = index,
            .size = entry.size,
            .kind = @fromBackingInt(@intCast(entry.kind)),
        };
    }

    fn liveSlot(self: *Table, handle: Handle) HandleError!*Slot {
        if (handle.index >= self.slots.len) return error.InvalidHandle;
        const slot = &self.slots[handle.index];
        if (!slot.live or slot.generation != handle.generation) return error.InvalidHandle;
        return slot;
    }

    fn liveSlotConst(self: *const Table, handle: Handle) HandleError!*const Slot {
        if (handle.index >= self.slots.len) return error.InvalidHandle;
        const slot = &self.slots[handle.index];
        if (!slot.live or slot.generation != handle.generation) return error.InvalidHandle;
        return slot;
    }

    fn vacantSlot(self: *const Table) ?u32 {
        for (self.vacant, 0..) |word, word_index| {
            if (word == 0) continue;
            return @intCast(word_index * 64 + @ctz(word));
        }
        return null;
    }

    pub fn admitSections(self: *Table, count: usize) CapacityError!void {
        if (count > self.limits.sections)
            return self.refuse(.sections, self.limits.sections, 0, count);
    }

    fn admitCounts(self: *Table, description: *const Description) CapacityError!void {
        try self.admitSections(description.sections.len);
        if (description.imports.len > self.limits.imports)
            return self.refuse(.imports, self.limits.imports, 0, description.imports.len);
        if (description.relocations.len > self.limits.relocations)
            return self.refuse(.relocations, self.limits.relocations, 0, description.relocations.len);
    }

    fn refuse(self: *Table, limit: Limit, bound: u64, in_use: u64, requested: u64) CapacityError {
        self.refusal = .{ .limit = limit, .bound = bound, .in_use = in_use, .requested = requested };
        return error.ImageTableFull;
    }
};

fn baseOf(access: description_mod.Access, code_base: u64, data_base: u64) u64 {
    return switch (access) {
        .code => code_base,
        .rodata, .data => data_base,
    };
}

const Layout = struct {
    code_bytes: usize,
    data_bytes: usize,
    read_only_bytes: usize,
    read_only_pages: usize,
    symbols_offset: usize,
    index_offset: usize,
    index_slots: usize,
    names_offset: usize,

    fn of(mapper: Mapper, description: *const Description, offsets: []u64) description_mod.Error!Layout {
        var code_end: u64 = 0;
        var rodata_end: u64 = 0;
        for (description.sections, offsets) |section, *offset| {
            switch (section.access) {
                .code => {
                    offset.* = try alignUp(code_end, section.alignment);
                    code_end = try add(offset.*, section.size);
                },
                .rodata => {
                    offset.* = try alignUp(rodata_end, section.alignment);
                    rodata_end = try add(offset.*, section.size);
                },
                .data => {},
            }
        }
        const symbol_count = description.symbols.len;
        var name_bytes: u64 = 0;
        for (description.symbols) |symbol| name_bytes = try add(name_bytes, symbol.name.len);
        if (name_bytes > std.math.maxInt(u32)) return error.InvalidDescription;
        const index_slots: u64 = if (symbol_count == 0)
            0
        else
            std.math.ceilPowerOfTwo(u64, try mul(symbol_count, 2)) catch return error.InvalidDescription;
        const symbols_offset = try alignUp(rodata_end, @alignOf(ImageSymbol));
        const index_offset = try add(symbols_offset, try mul(symbol_count, @sizeOf(ImageSymbol)));
        const names_offset = try add(index_offset, try mul(index_slots, @sizeOf(u32)));
        const read_only_end = if (symbol_count == 0) rodata_end else try add(names_offset, name_bytes);
        const read_only_pages: u64 = if (read_only_end == 0)
            0
        else
            mapper.pageAlign(try usize_of(read_only_end)) orelse return error.InvalidDescription;

        var data_end: u64 = read_only_pages;
        var any_data = false;
        for (description.sections, offsets) |section, *offset| {
            if (section.access != .data) continue;
            offset.* = try alignUp(data_end, section.alignment);
            data_end = try add(offset.*, section.size);
            any_data = true;
        }
        const data_bytes = if (any_data) data_end else read_only_end;
        return .{
            .code_bytes = try usize_of(code_end),
            .data_bytes = try usize_of(data_bytes),
            .read_only_bytes = try usize_of(read_only_end),
            .read_only_pages = try usize_of(read_only_pages),
            .symbols_offset = try usize_of(symbols_offset),
            .index_offset = try usize_of(index_offset),
            .index_slots = try usize_of(index_slots),
            .names_offset = try usize_of(names_offset),
        };
    }

    fn charge(self: Layout, mapper: Mapper) ?u64 {
        const code = mapper.pageAlign(self.code_bytes) orelse return null;
        const data = if (self.data_bytes == 0) 0 else mapper.pageAlign(self.data_bytes) orelse return null;
        return std.math.add(u64, code, data) catch null;
    }

    const Written = struct {
        symbols: []const ImageSymbol,
        index: []const u32,
        names: []const u8,
    };

    fn writeSymbols(
        self: Layout,
        description: *const Description,
        offsets: []const u64,
        code_base: u64,
        data_base: u64,
        data: []u8,
    ) Written {
        const count = description.symbols.len;
        if (count == 0) return .{ .symbols = &.{}, .index = &.{}, .names = &.{} };
        const symbols: []ImageSymbol = @alignCast(std.mem.bytesAsSlice(
            ImageSymbol,
            data[self.symbols_offset..][0 .. count * @sizeOf(ImageSymbol)],
        ));
        const index: []u32 = @alignCast(std.mem.bytesAsSlice(u32, data[self.index_offset..][0 .. self.index_slots * @sizeOf(u32)]));
        @memset(index, 0);
        var name_end: u32 = 0;
        const mask = self.index_slots - 1;
        for (description.symbols, symbols, 0..) |source, *entry, position| {
            const section = description.sections[source.section];
            @memcpy(data[self.names_offset + name_end ..][0..source.name.len], source.name);
            entry.* = .{
                .address = baseOf(section.access, code_base, data_base) + offsets[source.section] + source.offset,
                .size = source.size,
                .name_offset = name_end,
                .name_len = @intCast(source.name.len),
                .kind = @backingInt(source.kind),
            };
            name_end += @intCast(source.name.len);
            var probe: usize = @intCast(std.hash.Wyhash.hash(0, source.name) & mask);
            for (0..self.index_slots) |_| {
                if (index[probe] == 0) break;
                probe = (probe + 1) & mask;
            }
            std.debug.assert(index[probe] == 0);
            index[probe] = @intCast(position + 1);
        }
        return .{
            .symbols = symbols,
            .index = index,
            .names = data[self.names_offset..][0..name_end],
        };
    }
};

fn alignUp(value: u64, alignment: u64) description_mod.Error!u64 {
    return binary.alignForward(u64, value, alignment) orelse error.InvalidDescription;
}

fn add(a: u64, b: u64) description_mod.Error!u64 {
    return std.math.add(u64, a, b) catch error.InvalidDescription;
}

fn mul(a: u64, b: u64) description_mod.Error!u64 {
    return std.math.mul(u64, a, b) catch error.InvalidDescription;
}

fn usize_of(value: u64) description_mod.Error!usize {
    return std.math.cast(usize, value) orelse error.InvalidDescription;
}
