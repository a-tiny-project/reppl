const std = @import("std");
const alloc_arena = @import("alloc_arena");
const schema = @import("schema");
const alloc_fixed = @import("alloc_fixed");

const Alignment = std.mem.Alignment;
const Allocator = std.mem.Allocator;

pub const minimum_alignment: Alignment = .fromByteUnits(@alignOf(Memory));

pub const Limits = struct {
    resource_schemas: schema.Limits = .{ .entries = 0, .name_bytes = 0 },
    maximum_alignment: Alignment,
    configuration: Configuration,
    types: Types,
    attributes: Attributes,
    operations: Operations,
    diagnostics: Diagnostics,
    transient_bytes: usize,

    pub const Configuration = struct {
        table_bytes: usize,
        name_bytes: usize,
        interface_bytes: usize,
        transaction_bytes: usize,
    };

    pub const Types = struct {
        table_bytes: usize,
        key_bytes: usize,
        payload_bytes: usize,
    };

    pub const Attributes = struct {
        table_bytes: usize,
        payload_bytes: usize,
    };

    pub const Operations = struct {
        storage_bytes: usize,
        nested_bytes: usize,
    };

    pub const Diagnostics = struct {
        handler_bytes: usize,
        payload_bytes: usize,
    };

    pub fn at(self: Limits, selected: Segment) usize {
        var held = self;
        return held.field(selected).*;
    }

    pub fn set(self: *Limits, selected: Segment, bytes: usize) void {
        self.field(selected).* = bytes;
    }

    fn field(self: *Limits, selected: Segment) *usize {
        return switch (selected) {
            .configuration_tables => &self.configuration.table_bytes,
            .configuration_names => &self.configuration.name_bytes,
            .configuration_interfaces => &self.configuration.interface_bytes,
            .configuration_transactions => &self.configuration.transaction_bytes,
            .type_tables => &self.types.table_bytes,
            .type_keys => &self.types.key_bytes,
            .type_payloads => &self.types.payload_bytes,
            .attribute_tables => &self.attributes.table_bytes,
            .attribute_payloads => &self.attributes.payload_bytes,
            .operation_storage => &self.operations.storage_bytes,
            .operation_nested => &self.operations.nested_bytes,
            .diagnostic_handlers => &self.diagnostics.handler_bytes,
            .diagnostic_payloads => &self.diagnostics.payload_bytes,
            .transient => &self.transient_bytes,
        };
    }

    pub const testing: Limits = .{
        .resource_schemas = schema.resource.limits,
        .maximum_alignment = .@"64",
        .configuration = .{
            .table_bytes = 512 * 1024,
            .name_bytes = 128 * 1024,
            .interface_bytes = 512 * 1024,
            .transaction_bytes = 128 * 1024,
        },
        .types = .{
            .table_bytes = 512 * 1024,
            .key_bytes = 256 * 1024,
            .payload_bytes = 512 * 1024,
        },
        .attributes = .{
            .table_bytes = 1024 * 1024,
            .payload_bytes = 1024 * 1024,
        },
        .operations = .{
            .storage_bytes = 16 * 1024 * 1024,
            .nested_bytes = 16 * 1024 * 1024,
        },
        .diagnostics = .{
            .handler_bytes = 64 * 1024,
            .payload_bytes = 256 * 1024,
        },
        .transient_bytes = 2 * 1024 * 1024,
    };

    pub const standard: Limits = .{
        .resource_schemas = schema.resource.limits,
        .maximum_alignment = .@"64",
        .configuration = .{
            .table_bytes = 64 * 1024,
            .name_bytes = 32 * 1024,
            .interface_bytes = 512 * 1024,
            .transaction_bytes = 64 * 1024,
        },
        .types = .{
            .table_bytes = 128 * 1024,
            .key_bytes = 128 * 1024,
            .payload_bytes = 128 * 1024,
        },
        .attributes = .{
            .table_bytes = 1024 * 1024,
            .payload_bytes = 256 * 1024,
        },
        .operations = .{
            .storage_bytes = 8 * 1024 * 1024,
            .nested_bytes = 8 * 1024 * 1024,
        },
        .diagnostics = .{
            .handler_bytes = 16 * 1024,
            .payload_bytes = 128 * 1024,
        },
        .transient_bytes = 256 * 1024,
    };
};

pub const maximum_storage_bytes: usize = std.math.maxInt(usize) / 4;

pub const Refusal = struct {
    segment: Segment,
    stated: usize,
    largest: usize,
};

pub fn refusal(limits: Limits) ?Refusal {
    const alignment = limits.maximum_alignment.toByteUnits();
    if (alignment < @alignOf(Memory)) return null;
    var cursor: usize = @sizeOf(Memory);
    for (std.enums.values(Segment)) |selected| {
        const stated = limits.at(selected);
        const offset = alignedWithin(cursor, alignment) orelse
            return .{ .segment = selected, .stated = stated, .largest = 0 };
        const largest = maximum_storage_bytes - offset;
        if (stated > largest) return .{ .segment = selected, .stated = stated, .largest = largest };
        cursor = offset + stated;
    }
    return null;
}

fn alignedWithin(cursor: usize, alignment: usize) ?usize {
    std.debug.assert(cursor <= maximum_storage_bytes);
    std.debug.assert(alignment != 0);
    if (alignment > maximum_storage_bytes) return null;
    const mask = alignment - 1;
    if (cursor > maximum_storage_bytes - mask) return null;
    const offset = (cursor + mask) & ~mask;
    if (offset > maximum_storage_bytes) return null;
    return offset;
}

pub const Segment = enum {
    configuration_tables,
    configuration_names,
    configuration_interfaces,
    configuration_transactions,
    type_tables,
    type_keys,
    type_payloads,
    attribute_tables,
    attribute_payloads,
    operation_storage,
    operation_nested,
    diagnostic_handlers,
    diagnostic_payloads,
    transient,
};

pub const Exhausted = struct {
    segment: Segment,
    requested_bytes: usize,
    frontier_bytes: usize,
    needed_bytes: usize,
};

pub const SegmentUsage = struct {
    frontier_bytes: usize,
    peak_bytes: usize,
    reserved_bytes: usize,

    pub fn remainingBytes(self: SegmentUsage) usize {
        return self.reserved_bytes - self.frontier_bytes;
    }
};

pub const Usage = struct {
    configuration_tables: SegmentUsage,
    configuration_names: SegmentUsage,
    configuration_interfaces: SegmentUsage,
    configuration_transactions: SegmentUsage,
    type_tables: SegmentUsage,
    type_keys: SegmentUsage,
    type_payloads: SegmentUsage,
    attribute_tables: SegmentUsage,
    attribute_payloads: SegmentUsage,
    operation_storage: SegmentUsage,
    operation_nested: SegmentUsage,
    diagnostic_handlers: SegmentUsage,
    diagnostic_payloads: SegmentUsage,
    transient: SegmentUsage,

    pub fn get(self: Usage, selected: Segment) SegmentUsage {
        return switch (selected) {
            inline else => |segment_name| @field(self, @tagName(segment_name)),
        };
    }
};

const SegmentAllocator = struct {
    fixed: alloc_fixed.Tracked,
    growing: ?alloc_arena.Arena = null,
    shared: ?*alloc_fixed.Tracked = null,
    buffer: []u8,
    held: usize = 0,
    held_peak: usize = 0,
    refused_growth: ?Growth = null,
    memory: *Memory,
    segment_name: Segment,

    const Growth = struct { len: usize, end: usize };

    fn init(buffer: []u8, memory: *Memory, segment_name: Segment) SegmentAllocator {
        return .{
            .fixed = alloc_fixed.Tracked.init(buffer),
            .buffer = buffer,
            .memory = memory,
            .segment_name = segment_name,
        };
    }

    pub fn allocator(self: *SegmentAllocator) Allocator {
        return .{
            .ptr = self,
            .vtable = &.{
                .alloc = alloc,
                .resize = resize,
                .remap = remap,
                .free = free,
            },
        };
    }

    fn alloc(
        context: *anyopaque,
        len: usize,
        alignment: Alignment,
        return_address: usize,
    ) ?[*]u8 {
        const self: *SegmentAllocator = @ptrCast(@alignCast(context));
        const growth = self.refused_growth;
        self.refused_growth = null;
        const result = if (self.growing) |*arena| arena.allocator().rawAlloc(len, alignment, return_address) else self.tracked().allocator().rawAlloc(len, alignment, return_address);
        if (result == null) {
            self.memory.exhausted = self.refusal(len, alignment, growth);
            return null;
        }
        self.hold(0, len);
        return result;
    }

    fn resize(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) bool {
        const self: *SegmentAllocator = @ptrCast(@alignCast(context));
        const resized = if (self.growing) |*arena| arena.allocator().rawResize(memory, alignment, new_len, return_address) else self.tracked().allocator().rawResize(memory, alignment, new_len, return_address);
        if (resized) {
            self.hold(memory.len, new_len);
        } else if (self.growing == null) self.refuseGrowth(memory, new_len);
        return resized;
    }

    fn remap(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        new_len: usize,
        return_address: usize,
    ) ?[*]u8 {
        const self: *SegmentAllocator = @ptrCast(@alignCast(context));
        const result = if (self.growing) |*arena| arena.allocator().rawRemap(memory, alignment, new_len, return_address) else self.tracked().allocator().rawRemap(memory, alignment, new_len, return_address);
        if (result != null) {
            self.hold(memory.len, new_len);
        } else if (self.growing == null) self.refuseGrowth(memory, new_len);
        return result;
    }

    fn free(
        context: *anyopaque,
        memory: []u8,
        alignment: Alignment,
        return_address: usize,
    ) void {
        const self: *SegmentAllocator = @ptrCast(@alignCast(context));
        if (self.growing) |*arena| arena.allocator().rawFree(memory, alignment, return_address) else self.tracked().allocator().rawFree(memory, alignment, return_address);
        self.hold(memory.len, 0);
    }

    fn tracked(self: *SegmentAllocator) *alloc_fixed.Tracked {
        return self.shared orelse &self.fixed;
    }

    fn hold(self: *SegmentAllocator, released: usize, taken: usize) void {
        self.held = self.held - released + taken;
        self.held_peak = @max(self.held_peak, self.held);
    }

    fn frontier(self: *const SegmentAllocator) usize {
        if (self.growing) |arena| return arena.queryCapacity();
        const owner = self.shared orelse &self.fixed;
        return owner.status().used_bytes;
    }

    fn refuseGrowth(self: *SegmentAllocator, memory: []u8, new_len: usize) void {
        self.refused_growth = null;
        if (new_len <= memory.len) return;
        const start = std.math.sub(usize, @intFromPtr(memory.ptr), @intFromPtr(self.buffer.ptr)) catch return;
        if (start +| memory.len != self.frontier()) return;
        self.refused_growth = .{ .len = new_len, .end = start +| new_len };
    }

    fn refusal(self: *const SegmentAllocator, len: usize, alignment: Alignment, growth: ?Growth) Exhausted {
        const used = self.frontier();
        if (growth) |refused| if (refused.len == len) return .{
            .segment = self.segment_name,
            .requested_bytes = refused.end -| used,
            .frontier_bytes = used,
            .needed_bytes = refused.end,
        };
        return .{
            .segment = self.segment_name,
            .requested_bytes = len,
            .frontier_bytes = used,
            .needed_bytes = self.end(len, alignment) orelse std.math.maxInt(usize),
        };
    }

    fn end(self: *const SegmentAllocator, bytes: usize, alignment: Alignment) ?usize {
        const used = self.frontier();
        if (self.growing != null) return std.math.add(usize, used, bytes) catch null;
        const offset = std.mem.alignPointerOffset(
            self.buffer.ptr + used,
            alignment.toByteUnits(),
        ) orelse return null;
        const aligned = std.math.add(usize, used, offset) catch return null;
        return std.math.add(usize, aligned, bytes) catch null;
    }
};

pub const Capacity = struct {
    resource_schemas: schema.Limits,
    storage_bytes: usize,
    storage_alignment: Alignment,
    memory: Slice,
    configuration_tables: Slice,
    configuration_names: Slice,
    configuration_interfaces: Slice,
    configuration_transactions: Slice,
    type_tables: Slice,
    type_keys: Slice,
    type_payloads: Slice,
    attribute_tables: Slice,
    attribute_payloads: Slice,
    operation_storage: Slice,
    operation_nested: Slice,
    diagnostic_handlers: Slice,
    diagnostic_payloads: Slice,
    transient: Slice,
    pool: Slice = .{ .offset = 0, .bytes = 0 },

    pub const Slice = struct {
        offset: usize,
        bytes: usize,
    };

    pub fn asLimits(self: Capacity) Limits {
        return .{
            .resource_schemas = self.resource_schemas,
            .maximum_alignment = self.storage_alignment,
            .configuration = .{
                .table_bytes = self.configuration_tables.bytes,
                .name_bytes = self.configuration_names.bytes,
                .interface_bytes = self.configuration_interfaces.bytes,
                .transaction_bytes = self.configuration_transactions.bytes,
            },
            .types = .{
                .table_bytes = self.type_tables.bytes,
                .key_bytes = self.type_keys.bytes,
                .payload_bytes = self.type_payloads.bytes,
            },
            .attributes = .{
                .table_bytes = self.attribute_tables.bytes,
                .payload_bytes = self.attribute_payloads.bytes,
            },
            .operations = .{
                .storage_bytes = self.operation_storage.bytes,
                .nested_bytes = self.operation_nested.bytes,
            },
            .diagnostics = .{
                .handler_bytes = self.diagnostic_handlers.bytes,
                .payload_bytes = self.diagnostic_payloads.bytes,
            },
            .transient_bytes = self.transient.bytes,
        };
    }

    pub fn derive(limits: Limits) error{CapacityOverflow}!Capacity {
        const requested_alignment = limits.maximum_alignment.toByteUnits();
        if (requested_alignment < @alignOf(Memory)) return error.CapacityOverflow;
        if (refusal(limits) != null) return error.CapacityOverflow;
        var cursor: usize = 0;
        const memory = try place(@sizeOf(Memory), @alignOf(Memory), &cursor);
        const configuration_tables = try place(limits.configuration.table_bytes, requested_alignment, &cursor);
        const configuration_names = try place(limits.configuration.name_bytes, requested_alignment, &cursor);
        const configuration_interfaces = try place(limits.configuration.interface_bytes, requested_alignment, &cursor);
        const configuration_transactions = try place(limits.configuration.transaction_bytes, requested_alignment, &cursor);
        const type_tables = try place(limits.types.table_bytes, requested_alignment, &cursor);
        const type_keys = try place(limits.types.key_bytes, requested_alignment, &cursor);
        const type_payloads = try place(limits.types.payload_bytes, requested_alignment, &cursor);
        const attribute_tables = try place(limits.attributes.table_bytes, requested_alignment, &cursor);
        const attribute_payloads = try place(limits.attributes.payload_bytes, requested_alignment, &cursor);
        const operation_storage = try place(limits.operations.storage_bytes, requested_alignment, &cursor);
        const operation_nested = try place(limits.operations.nested_bytes, requested_alignment, &cursor);
        const diagnostic_handlers = try place(limits.diagnostics.handler_bytes, requested_alignment, &cursor);
        const diagnostic_payloads = try place(limits.diagnostics.payload_bytes, requested_alignment, &cursor);
        const transient = try place(limits.transient_bytes, requested_alignment, &cursor);
        return .{
            .resource_schemas = limits.resource_schemas,
            .storage_bytes = cursor,
            .storage_alignment = limits.maximum_alignment,
            .memory = memory,
            .configuration_tables = configuration_tables,
            .configuration_names = configuration_names,
            .configuration_interfaces = configuration_interfaces,
            .configuration_transactions = configuration_transactions,
            .type_tables = type_tables,
            .type_keys = type_keys,
            .type_payloads = type_payloads,
            .attribute_tables = attribute_tables,
            .attribute_payloads = attribute_payloads,
            .operation_storage = operation_storage,
            .operation_nested = operation_nested,
            .diagnostic_handlers = diagnostic_handlers,
            .diagnostic_payloads = diagnostic_payloads,
            .transient = transient,
        };
    }

    pub fn pooled(schemas: schema.Limits, pool_bytes: usize) error{CapacityOverflow}!Capacity {
        var limits = Limits.standard;
        limits.resource_schemas = schemas;
        inline for (comptime std.meta.tags(Segment)) |selected| limits.set(selected, 0);
        var capacity = try derive(limits);
        var cursor = capacity.storage_bytes;
        capacity.pool = try place(pool_bytes, limits.maximum_alignment.toByteUnits(), &cursor);
        if (cursor > maximum_storage_bytes) return error.CapacityOverflow;
        capacity.storage_bytes = cursor;
        return capacity;
    }
};

pub const Memory = struct {
    exhausted: ?Exhausted,
    pool: ?alloc_fixed.Tracked,
    configuration_tables: SegmentAllocator,
    configuration_names: SegmentAllocator,
    configuration_interfaces: SegmentAllocator,
    configuration_transactions: SegmentAllocator,
    type_tables: SegmentAllocator,
    type_keys: SegmentAllocator,
    type_payloads: SegmentAllocator,
    attribute_tables: SegmentAllocator,
    attribute_payloads: SegmentAllocator,
    operation_storage: SegmentAllocator,
    operation_nested: SegmentAllocator,
    diagnostic_handlers: SegmentAllocator,
    diagnostic_payloads: SegmentAllocator,
    transient: SegmentAllocator,

    pub fn init(storage: [*]u8, capacity: Capacity) *Memory {
        const self: *Memory = @ptrCast(@alignCast(storage + capacity.memory.offset));
        self.exhausted = null;
        self.configuration_tables = SegmentAllocator.init(segment(storage, capacity.configuration_tables), self, .configuration_tables);
        self.configuration_names = SegmentAllocator.init(segment(storage, capacity.configuration_names), self, .configuration_names);
        self.configuration_interfaces = SegmentAllocator.init(segment(storage, capacity.configuration_interfaces), self, .configuration_interfaces);
        self.configuration_transactions = SegmentAllocator.init(segment(storage, capacity.configuration_transactions), self, .configuration_transactions);
        self.type_tables = SegmentAllocator.init(segment(storage, capacity.type_tables), self, .type_tables);
        self.type_keys = SegmentAllocator.init(segment(storage, capacity.type_keys), self, .type_keys);
        self.type_payloads = SegmentAllocator.init(segment(storage, capacity.type_payloads), self, .type_payloads);
        self.attribute_tables = SegmentAllocator.init(segment(storage, capacity.attribute_tables), self, .attribute_tables);
        self.attribute_payloads = SegmentAllocator.init(segment(storage, capacity.attribute_payloads), self, .attribute_payloads);
        self.operation_storage = SegmentAllocator.init(segment(storage, capacity.operation_storage), self, .operation_storage);
        self.operation_nested = SegmentAllocator.init(segment(storage, capacity.operation_nested), self, .operation_nested);
        self.diagnostic_handlers = SegmentAllocator.init(segment(storage, capacity.diagnostic_handlers), self, .diagnostic_handlers);
        self.diagnostic_payloads = SegmentAllocator.init(segment(storage, capacity.diagnostic_payloads), self, .diagnostic_payloads);
        self.transient = SegmentAllocator.init(segment(storage, capacity.transient), self, .transient);
        self.pool = null;
        if (capacity.pool.bytes != 0) {
            const shared = segment(storage, capacity.pool);
            self.pool = alloc_fixed.Tracked.init(shared);
            inline for (comptime std.meta.tags(Segment)) |selected| {
                @field(self, @tagName(selected)).shared = &self.pool.?;
                @field(self, @tagName(selected)).buffer = shared;
            }
        }
        return self;
    }

    pub fn growFrom(self: *Memory, allocator: Allocator) void {
        inline for (comptime std.meta.tags(Segment)) |selected| {
            @field(self, @tagName(selected)).growing = alloc_arena.Arena.init(allocator);
        }
    }

    pub fn deinit(self: *Memory) void {
        inline for (comptime std.meta.tags(Segment)) |selected| {
            if (@field(self, @tagName(selected)).growing) |arena| arena.deinit();
        }
    }

    pub fn usage(self: *const Memory) Usage {
        return .{
            .configuration_tables = segmentUsage(&self.configuration_tables),
            .configuration_names = segmentUsage(&self.configuration_names),
            .configuration_interfaces = segmentUsage(&self.configuration_interfaces),
            .configuration_transactions = segmentUsage(&self.configuration_transactions),
            .type_tables = segmentUsage(&self.type_tables),
            .type_keys = segmentUsage(&self.type_keys),
            .type_payloads = segmentUsage(&self.type_payloads),
            .attribute_tables = segmentUsage(&self.attribute_tables),
            .attribute_payloads = segmentUsage(&self.attribute_payloads),
            .operation_storage = segmentUsage(&self.operation_storage),
            .operation_nested = segmentUsage(&self.operation_nested),
            .diagnostic_handlers = segmentUsage(&self.diagnostic_handlers),
            .diagnostic_payloads = segmentUsage(&self.diagnostic_payloads),
            .transient = segmentUsage(&self.transient),
        };
    }

    pub fn exhaustion(self: *const Memory) ?Exhausted {
        return self.exhausted;
    }

    pub fn poolUsage(self: *const Memory) ?SegmentUsage {
        const pool = self.pool orelse return null;
        const status = pool.status();
        return .{
            .frontier_bytes = status.used_bytes,
            .peak_bytes = status.peak_bytes,
            .reserved_bytes = self.transient.buffer.len,
        };
    }

    pub fn exhaust(self: *Memory, selected: Segment, requested_bytes: usize, alignment: Alignment) void {
        const allocator = switch (selected) {
            inline else => |segment_name| &@field(self, @tagName(segment_name)),
        };
        self.exhausted = allocator.refusal(requested_bytes, alignment, null);
    }

    pub fn clearExhaustion(self: *Memory) void {
        self.exhausted = null;
    }

    pub fn hasCapacity(
        self: *const Memory,
        selected: Segment,
        bytes: usize,
        alignment: Alignment,
    ) bool {
        const allocator = switch (selected) {
            inline else => |segment_name| &@field(self, @tagName(segment_name)),
        };
        if (allocator.growing != null) return true;
        const end = allocator.end(bytes, alignment) orelse return false;
        return end <= allocator.buffer.len;
    }
};

pub fn cast(memory_pointer: *anyopaque) *Memory {
    return @ptrCast(@alignCast(memory_pointer));
}

pub fn segmentAllocator(context: anytype, selected: Segment) Allocator {
    if (comptime @hasField(@TypeOf(context.*), "memory")) {
        const memory = cast(context.memory);
        return switch (selected) {
            inline else => |segment_name| @field(memory, @tagName(segment_name)).allocator(),
        };
    }
    return context.allocator;
}

pub fn configurationTableAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).configuration_tables.allocator();
}

pub fn configurationNameAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).configuration_names.allocator();
}

pub fn configurationInterfaceAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).configuration_interfaces.allocator();
}

pub fn configurationTransactionAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).configuration_transactions.allocator();
}

pub fn typeTableAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).type_tables.allocator();
}

pub fn typeKeyAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).type_keys.allocator();
}

pub fn typePayloadAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).type_payloads.allocator();
}

pub fn attributeTableAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).attribute_tables.allocator();
}

pub fn attributePayloadAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).attribute_payloads.allocator();
}

pub fn operationStorageAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).operation_storage.allocator();
}

pub fn operationNestedAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).operation_nested.allocator();
}

pub fn diagnosticHandlerAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).diagnostic_handlers.allocator();
}

pub fn diagnosticPayloadAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).diagnostic_payloads.allocator();
}

pub fn transientAllocator(memory_pointer: *anyopaque) Allocator {
    return cast(memory_pointer).transient.allocator();
}

fn place(bytes: usize, alignment: usize, cursor: *usize) error{CapacityOverflow}!Capacity.Slice {
    const mask = std.math.sub(usize, alignment, 1) catch return error.CapacityOverflow;
    const padded = std.math.add(usize, cursor.*, mask) catch return error.CapacityOverflow;
    const offset = padded & ~mask;
    cursor.* = std.math.add(usize, offset, bytes) catch return error.CapacityOverflow;
    return .{ .offset = offset, .bytes = bytes };
}

fn segment(storage: [*]u8, capacity: Capacity.Slice) []u8 {
    return (storage + capacity.offset)[0..capacity.bytes];
}

fn segmentUsage(allocator: *const SegmentAllocator) SegmentUsage {
    if (allocator.growing) |arena| {
        const held = arena.queryCapacity();
        return .{ .frontier_bytes = held, .peak_bytes = held, .reserved_bytes = held };
    }
    if (allocator.shared) |pool| return .{
        .frontier_bytes = allocator.held,
        .peak_bytes = allocator.held_peak,
        .reserved_bytes = allocator.held + (allocator.buffer.len - pool.status().used_bytes),
    };
    const fixed = allocator.fixed.status();
    return .{
        .frontier_bytes = fixed.used_bytes,
        .peak_bytes = fixed.peak_bytes,
        .reserved_bytes = allocator.buffer.len,
    };
}

fn flatLimits(bytes: usize) Limits {
    var limits = Limits.testing;
    for (std.enums.values(Segment)) |selected| limits.set(selected, bytes);
    return limits;
}
