const ir = @import("../root.zig");

const Dialect = struct {
    pub const name = "test";
    pub const spec = ir.dialects.dialectSpec(@This(), .{
        .types = &.{ir.dialects.typeName("test.i64")},
    });
};

pub fn integerType(context: *ir.Context) !ir.Type {
    if (!context.isDialectLoaded(Dialect.name)) {
        try ir.dialects.loadDialectSpec(context, Dialect.spec);
    }
    return context.getDialectTypeFromName("test.i64");
}

pub fn module(context: *ir.Context, location: ir.Location) !*ir.Operation {
    return withBody(context, "test.module", location);
}

pub fn function(context: *ir.Context, location: ir.Location, name: []const u8) !*ir.Operation {
    const operation = try withBody(context, "test.func", location);
    try operation.setAttr("sym_name", try context.getDialectAttr("test.string", name));
    return operation;
}

pub fn body(operation: *ir.Operation) *ir.Block {
    return operation.getRegion(0).?.getEntryBlock().?;
}

fn withBody(context: *ir.Context, name: []const u8, location: ir.Location) !*ir.Operation {
    var region = ir.context.initRegion(context);
    defer region.deinit();
    _ = try region.addBlock();
    var state = ir.Operation.State.init(name, location);
    state.addRegionBodies(&.{&region});
    return context.createOperation(state);
}
