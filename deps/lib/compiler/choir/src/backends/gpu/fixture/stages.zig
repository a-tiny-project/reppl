const std = @import("std");
const choir = struct {
    pub const dialects = @import("dialects");
    pub const ir = @import("core");
};
const backends_gpu = @import("../root.zig");

const ir = choir.ir;

pub const Context = ir.Context;
pub const Limits = ir.Context.Limits;

pub const Case = struct {
    name: []const u8,
    source: []const u8,
    vertex: []const u8,
    fragment: []const u8,
};

pub const cases = [_]Case{
    .{
        .name = "textured",
        .source = @embedFile("textured.txt"),
        .vertex = "textured_vertex",
        .fragment = "textured_fragment",
    },
    .{
        .name = "indexed",
        .source = @embedFile("indexed.txt"),
        .vertex = "indexed_vertex",
        .fragment = "indexed_fragment",
    },
    .{
        .name = "pushed",
        .source = @embedFile("pushed.txt"),
        .vertex = "pushed_vertex",
        .fragment = "pushed_fragment",
    },
    .{
        .name = "element",
        .source = @embedFile("element.txt"),
        .vertex = "element_vertex",
        .fragment = "element_fragment",
    },
};

pub const alloca_case: Case = .{
    .name = "alloca",
    .source = @embedFile("alloca.txt"),
    .vertex = "alloca_vertex",
    .fragment = "alloca_fragment",
};

pub const contraction_case: Case = .{
    .name = "contraction",
    .source = @embedFile("contraction.txt"),
    .vertex = "contraction_vertex",
    .fragment = "contraction_fragment",
};

pub const gradient_case: Case = .{
    .name = "gradient",
    .source = @embedFile("gradient.txt"),
    .vertex = "gradient_vertex",
    .fragment = "gradient_fragment",
};

pub const gradient_call_case: Case = .{
    .name = "gradient-call",
    .source = gradient_case.source,
    .vertex = gradient_case.vertex,
    .fragment = "gradient_call_fragment",
};

pub const calls_case: Case = .{
    .name = "calls",
    .source = @embedFile("calls.txt"),
    .vertex = "calls_vertex",
    .fragment = "calls_fragment",
};

pub const Kernel = struct {
    name: []const u8,
    source: []const u8,
};

pub const kernels = [_]Kernel{
    .{ .name = "remainder", .source = @embedFile("remainder-qualified.txt") },
    .{ .name = "shaped", .source = @embedFile("shaped.txt") },
    .{ .name = "shapes", .source = @embedFile("shapes.txt") },
    .{ .name = "scalars", .source = @embedFile("scalars.txt") },
    .{ .name = "subgroup", .source = @embedFile("subgroup.txt") },
    .{ .name = "warp", .source = @embedFile("warp.txt") },
    .{ .name = "vectors", .source = @embedFile("vectors.txt") },
    .{ .name = "quads", .source = @embedFile("quads.txt") },
    .{ .name = "nested", .source = @embedFile("nested.txt") },
};

pub fn spirvValEnvironment(version: u32) error{UnsupportedSpirvVersion}![]const u8 {
    const Version = backends_gpu.spirv.emitter.Version;
    return switch (version) {
        Version.v10 => "vulkan1.0",
        Version.v10 + 1...Version.v13 => "vulkan1.1",
        else => error.UnsupportedSpirvVersion,
    };
}

pub fn writePushExtent(io: std.Io, dir: std.Io.Dir, case: Case, extent: u32) !void {
    var name_buffer: [64]u8 = undefined;
    var text_buffer: [16]u8 = undefined;
    try dir.writeFile(io, .{
        .sub_path = try std.fmt.bufPrint(&name_buffer, "{s}.push", .{case.name}),
        .data = try std.fmt.bufPrint(&text_buffer, "{d}\n", .{extent}),
    });
}

pub fn buildDialectModule(ctx: *ir.Context) !*ir.Operation {
    const SpirvDialect = backends_gpu.spirv.SpirvDialect;
    const ReturnOp = choir.dialects.func.FuncDialect.ReturnOp;
    try backends_gpu.registration.prepareCompilationDialects(ctx);
    const module = try SpirvDialect.ModuleOp.create(
        ctx,
        .unknown,
        .logical,
        .glsl450,
        .shader,
        "GLSL.std.450",
    );
    errdefer module.op.erase();
    const entries = [_]struct { name: []const u8, model: backends_gpu.spirv.ExecutionModel }{
        .{ .name = "dialect_vertex", .model = .vertex },
        .{ .name = "dialect_fragment", .model = .fragment },
    };
    for (entries) |entry| {
        var func = try SpirvDialect.FuncOp.create(ctx, .unknown, entry.name, &.{}, &.{});
        try func.setEntryPoint(ctx, entry.model);
        try module.getBodyBlock().addOperation(func.op);
        const ret = try ReturnOp.create(ctx, .unknown, &.{});
        try func.getEntryBlock().addOperation(ret.op);
    }
    return module.op;
}

pub const walk_capacity = 64;

pub fn walk(module: *ir.Operation) !u64 {
    var pending: [walk_capacity]*ir.Block = undefined;
    var count: usize = 0;
    var ops: u64 = 0;
    var bytes: u64 = 0;
    try pushBlocks(module, &pending, &count);
    while (count > 0) {
        count -= 1;
        var cursor = pending[count].operations.head;
        while (cursor) |op_ptr| {
            const op: *ir.Operation = @ptrCast(@alignCast(op_ptr));
            ops += 1;
            bytes += op.name.name.len + op.getNumOperands();
            try pushBlocks(op, &pending, &count);
            cursor = op.next_op;
        }
    }
    std.mem.doNotOptimizeAway(bytes);
    return ops;
}

fn pushBlocks(op: *ir.Operation, pending: *[walk_capacity]*ir.Block, count: *usize) !void {
    for (0..op.getNumRegions()) |index| {
        const region = op.getRegion(index) orelse continue;
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            if (count.* == walk_capacity) return error.WalkCapacityExceeded;
            pending[count.*] = block;
            count.* += 1;
        }
    }
}
