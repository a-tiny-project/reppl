const alloc_arena = @import("alloc_arena");
const std = @import("std");
const source = @import("../../source/root.zig");
const product = @import("product");
const linkage = @import("root.zig");

pub const Slot = struct {
    boundary: source.BoundaryId,
    kind: enum(u8) { entry_input, entry_output, internal },
};
pub const Ports = struct {
    owner: union(enum(u8)) { partition: source.PartitionId, call: source.CallSiteId },
    inputs: []const u32,
    outputs: []const u32,
};
pub const Function = struct {
    partition: source.PartitionId,
    symbol: []const u8,
    entry: bool,
    takes_frame: bool,
    reaches_generated_call: bool,
};
pub const Symbol = struct {
    partition: source.PartitionId,
    symbol: []const u8,
    direction: enum(u8) { import, export_ },
    signature: []const u8,

    pub fn fingerprint(self: Symbol) u64 {
        return linkage.signature.fingerprint(self.signature);
    }
};
pub const Product = struct { partition: source.PartitionId, key: product.ProductKey };
pub const Forward = struct {
    entry: u32,
    result: u32,
    source: union(enum(u8)) { call_output: struct {
        call: source.CallSiteId,
        output: u32,
    }, entry_input: u32, host_defined: u32 },
};
pub const Spec = struct {
    slots: []const Slot = &.{},
    ports: []const Ports = &.{},
    functions: []const Function = &.{},
    symbols: []const Symbol = &.{},
    products: []const Product = &.{},
    forwards: []const Forward = &.{},
};
pub const Error = source.VerificationError || product.ProductMetadataError || error{
    InvalidLinkageSlot,
    DuplicateLinkageSlot,
    InvalidLinkagePorts,
    DuplicateLinkagePorts,
    InvalidLinkageFunction,
    DuplicateLinkageFunction,
    InvalidLinkageSymbol,
    DuplicateLinkageSymbol,
    InvalidLinkageProduct,
    DuplicateLinkageProduct,
    InvalidLinkageForward,
    DuplicateLinkageForward,
};

pub const Linkage = struct {
    arena: alloc_arena.Arena,
    data: Spec,

    pub fn init(allocator: std.mem.Allocator, spec: Spec) product.ProductMetadataError!Linkage {
        var arena = alloc_arena.Arena.init(allocator);
        errdefer arena.deinit();
        const a = arena.allocator();
        var data = spec;
        data.slots = try a.dupe(Slot, spec.slots);
        const ports = try a.dupe(Ports, spec.ports);
        data.ports = ports;
        for (ports) |*row| {
            row.inputs = try a.dupe(u32, row.inputs);
            row.outputs = try a.dupe(u32, row.outputs);
        }
        const functions = try a.dupe(Function, spec.functions);
        data.functions = functions;
        for (functions) |*row| row.symbol = try a.dupe(u8, row.symbol);
        const symbols = try a.dupe(Symbol, spec.symbols);
        data.symbols = symbols;
        for (symbols) |*row| {
            row.symbol = try a.dupe(u8, row.symbol);
            row.signature = try a.dupe(u8, row.signature);
        }
        data.forwards = try a.dupe(Forward, spec.forwards);
        const products = try a.dupe(Product, spec.products);
        var retained: usize = 0;
        errdefer for (products[0..retained]) |row| product.deinitProductKey(a, row.key);
        for (products) |*row| {
            row.key = try product.cloneProductKey(a, row.key);
            retained += 1;
        }
        data.products = products;
        return .{ .arena = arena, .data = data };
    }

    pub fn deinit(self: *Linkage) void {
        for (self.data.products) |row| product.deinitProductKey(self.arena.allocator(), row.key);
        self.arena.deinit();
        self.* = undefined;
    }

    pub fn verify(self: *const Linkage, module: *const source.PartitionedModule) Error!void {
        try module.verify();
        const d = self.data;
        if (d.slots.len != module.boundaries.items.len) return error.InvalidLinkageSlot;
        if (d.ports.len != module.partitions.items.len + module.call_sites.items.len) {
            return error.InvalidLinkagePorts;
        }
        if (d.products.len != module.partitions.items.len) return error.InvalidLinkageProduct;
        for (d.functions, 0..) |row, i| {
            if (module.partition(row.partition) == null or row.symbol.len == 0) {
                return error.InvalidLinkageFunction;
            }
            if (((row.entry or row.reaches_generated_call) and !row.takes_frame) or
                (row.entry and !row.reaches_generated_call))
            {
                return error.InvalidLinkageFunction;
            }
            for (d.functions[0..i]) |previous| {
                if (sameName(row, previous)) return error.DuplicateLinkageFunction;
            }
            if (row.entry) {
                const symbol = try self.entrySymbol(@intCast(i));
                var storage: linkage.signature.Storage = undefined;
                const results = linkage.signature.inspect(
                    symbol.signature,
                    .results,
                    null,
                    &storage,
                ) catch return error.InvalidLinkageSymbol;
                for (0..results.count) |position| {
                    var found = false;
                    for (d.forwards) |forward| {
                        if (forward.entry == i and forward.result == position) found = true;
                    }
                    if (!found) return error.InvalidLinkageForward;
                }
            }
        }
        for (d.symbols, 0..) |row, i| {
            if (module.partition(row.partition) == null or row.symbol.len == 0) {
                return error.InvalidLinkageSymbol;
            }
            linkage.signature.verify(row.signature) catch return error.InvalidLinkageSymbol;
            for (d.symbols[0..i]) |previous| if (row.direction == previous.direction and
                sameName(row, previous)) return error.DuplicateLinkageSymbol;
            if (row.direction == .export_) {
                var found = false;
                for (d.functions) |function| {
                    if (sameName(row, function)) found = true;
                }
                if (!found) return error.InvalidLinkageSymbol;
            }
        }
        for (d.products, 0..) |row, i| {
            const p = module.partition(row.partition) orelse return error.InvalidLinkageProduct;
            try row.key.validate();
            if (!p.product.eql(row.key.ref)) return error.InvalidLinkageProduct;
            for (d.products[0..i]) |previous| if (previous.partition.value ==
                row.partition.value) return error.DuplicateLinkageProduct;
        }
        for (d.forwards, 0..) |row, i| {
            const symbol = try self.entrySymbol(row.entry);
            var storage: linkage.signature.Storage = undefined;
            const result = (linkage.signature.inspect(
                symbol.signature,
                .results,
                row.result,
                &storage,
            ) catch return error.InvalidLinkageSymbol).port orelse
                return error.InvalidLinkageForward;
            for (d.forwards[0..i]) |previous| {
                if (previous.entry == row.entry and previous.result == row.result) {
                    return error.DuplicateLinkageForward;
                }
            }
            const boundary = module.boundary(try self.origin(module, row)).?;
            if (boundary.value != .tensor or !boundary.value.tensor.eql(result.view)) {
                return error.InvalidLinkageForward;
            }
            switch (row.source) {
                .host_defined => if (result.kind != .scalar) return error.InvalidLinkageForward,
                .entry_input, .call_output => {},
            }
        }
        for (d.slots, 0..) |slot, i| {
            _ = module.boundary(slot.boundary) orelse return error.InvalidLinkageSlot;
            var input = false;
            var output = false;
            for (d.functions) |function| if (function.entry) {
                const p =
                    module.partition(function.partition) orelse return error.InvalidLinkageFunction;
                for (p.inputs) |port| {
                    if (port.boundary.value == slot.boundary.value) input = true;
                }
            };
            for (d.forwards) |forward| {
                if ((try self.origin(module, forward)).value == slot.boundary.value) output = true;
            }
            const expected: @FieldType(Slot, "kind") = if (input)
                .entry_input
            else if (output) .entry_output else .internal;
            if (slot.kind != expected) return error.InvalidLinkageSlot;
            for (d.slots[0..i]) |previous| if (previous.boundary.value ==
                slot.boundary.value) return error.DuplicateLinkageSlot;
        }
        for (d.ports, 0..) |row, i| {
            for (d.ports[0..i]) |previous| {
                if (std.meta.eql(previous.owner, row.owner)) return error.DuplicateLinkagePorts;
            }
            const inputs, const outputs = switch (row.owner) {
                .partition => |id| blk: {
                    const p = module.partition(id) orelse return error.InvalidLinkagePorts;
                    break :blk .{ p.inputs, p.outputs };
                },
                .call => |id| blk: {
                    const c = module.callSite(id) orelse return error.InvalidLinkagePorts;
                    break :blk .{ c.inputs, c.outputs };
                },
            };
            try self.verifyPorts(inputs, row.inputs);
            try self.verifyPorts(outputs, row.outputs);
        }
    }

    fn entrySymbol(self: *const Linkage, entry: u32) Error!Symbol {
        if (entry >= self.data.functions.len or !self.data.functions[entry].entry) {
            return error.InvalidLinkageForward;
        }
        var found: ?Symbol = null;
        for (self.data.symbols) |symbol| {
            if (symbol.direction != .export_ or !sameName(symbol, self.data.functions[entry])) {
                continue;
            }
            if (found != null) return error.DuplicateLinkageSymbol;
            found = symbol;
        }
        return found orelse error.InvalidLinkageSymbol;
    }

    fn origin(
        self: *const Linkage,
        module: *const source.PartitionedModule,
        row: Forward,
    ) Error!source.BoundaryId {
        if (row.entry >= self.data.functions.len or !self.data.functions[row.entry].entry) {
            return error.InvalidLinkageForward;
        }
        const entry = self.data.functions[row.entry];
        const p = module.partition(entry.partition) orelse return error.InvalidLinkageForward;
        return switch (row.source) {
            .entry_input => |position| blk: {
                if (position >= p.inputs.len) return error.InvalidLinkageForward;
                break :blk p.inputs[position].boundary;
            },
            .call_output => |value| blk: {
                const c = module.callSite(value.call) orelse return error.InvalidLinkageForward;
                if (c.caller.value != p.id.value or value.output >= c.outputs.len) {
                    return error.InvalidLinkageForward;
                }
                break :blk c.outputs[value.output].boundary;
            },
            .host_defined => |position| blk: {
                if (position >= p.outputs.len or p.outputs[position].ownership != .produced) {
                    return error.InvalidLinkageForward;
                }
                const boundary = module.boundary(p.outputs[position].boundary).?;
                if (boundary.value != .tensor or boundary.value.tensor.dimensions.len != 0) {
                    return error.InvalidLinkageForward;
                }
                break :blk boundary.id;
            },
        };
    }

    fn verifyPorts(
        self: *const Linkage,
        ports: []const source.Port,
        slots: []const u32,
    ) Error!void {
        if (ports.len != slots.len) return error.InvalidLinkagePorts;
        for (ports, slots) |port, slot| {
            if (slot >= self.data.slots.len or
                self.data.slots[slot].boundary.value !=
                    port.boundary.value) return error.InvalidLinkagePorts;
        }
    }
};

fn sameName(a: anytype, b: anytype) bool {
    return a.partition.value == b.partition.value and std.mem.eql(u8, a.symbol, b.symbol);
}
