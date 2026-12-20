const std = @import("std");
const ir = @import("core");
const dialects = @import("../root.zig");
const tags = @import("tags.zig");

const effects = ir.interfaces.effects;
const arith = dialects.arith;

const Stage = tags.Stage;

pub const max_components = 4;
pub const max_locations = 16;
pub const stage_attr_key = "stage";
pub const max_push_constant_bytes = 128;
pub const max_uniform_bytes = 16384;

pub const Member = struct {
    offset: u32,
    width: u32,

    pub fn size(self: Member) u32 {
        return 4 * self.width;
    }

    pub fn alignment(self: Member) u32 {
        return switch (self.width) {
            1 => 4,
            2 => 8,
            else => 16,
        };
    }

    pub fn end(self: Member) u32 {
        return self.offset + self.size();
    }

    pub fn placed(self: Member, capacity: u32) bool {
        if (self.width < 1 or self.width > max_components) return false;
        if (self.offset % self.alignment() != 0) return false;
        return self.offset <= capacity and self.size() <= capacity - self.offset;
    }
};

pub const Elements = struct {
    member: Member,
    stride: u32,
    count: u32,

    pub fn end(self: Elements) u64 {
        std.debug.assert(self.count >= 1);
        return @as(u64, self.member.end()) + @as(u64, self.count - 1) * self.stride;
    }

    pub fn placed(self: Elements, capacity: u32) bool {
        if (self.count == 0 or self.stride == 0 or self.stride % 16 != 0) return false;
        if (!self.member.placed(capacity)) return false;
        return self.end() <= capacity;
    }
};

const names = struct {
    pub const name = "gpu";
};
const op_specs = ir.dialects.opSpec.dialect(names);

fn loadSpec(ctx: *ir.Context) !void {
    try ir.dialects.loadDialectSpec(ctx, @import("dialect.zig").GpuDialect.spec);
}

pub fn getStageAttr(ctx: *ir.Context, stage: Stage) !ir.Attribute {
    return ctx.getDialectAttr(tags.attr_names.stage, stage.toString());
}

pub fn setStage(func_op: *ir.Operation, ctx: *ir.Context, stage: Stage) !void {
    std.debug.assert(func_op.getAttr("kernel") == null);
    try func_op.setAttr(stage_attr_key, try getStageAttr(ctx, stage));
}

pub fn stageOf(func_op: *const ir.Operation) ?Stage {
    const attr = func_op.getAttrAs(ir.Attribute.DialectAttr, stage_attr_key) orelse return null;
    return Stage.fromString(attr.payload);
}

pub fn getSampledTextureType(ctx: *ir.Context) !ir.Type {
    try loadSpec(ctx);
    return ctx.getDialectTypeFromName(tags.type_names.sampled_texture);
}

const StageSet = packed struct {
    vertex: bool = false,
    fragment: bool = false,

    fn has(self: StageSet, stage: Stage) bool {
        return switch (stage) {
            .vertex => self.vertex,
            .fragment => self.fragment,
        };
    }
};

const both: StageSet = .{ .vertex = true, .fragment = true };
const vertex_only: StageSet = .{ .vertex = true };
const fragment_only: StageSet = .{ .fragment = true };

fn stagesFor(op_name: []const u8) ?StageSet {
    const table = .{
        .{ StageInputOp, both },
        .{ StageOutputOp, both },
        .{ SampledTextureOp, both },
        .{ SampleLodOp, both },
        .{ PushConstantOp, both },
        .{ UniformOp, both },
        .{ UniformElementOp, both },
        .{ PositionOp, vertex_only },
        .{ VertexIndexOp, vertex_only },
        .{ InstanceIndexOp, vertex_only },
        .{ FragCoordOp, fragment_only },
        .{ FrontFacingOp, fragment_only },
        .{ SampleOp, fragment_only },
        .{ DpdxOp, fragment_only },
        .{ DpdyOp, fragment_only },
        .{ FwidthOp, fragment_only },
    };
    inline for (table) |entry| {
        if (std.mem.eql(u8, op_name, entry[0].operation_name)) return entry[1];
    }
    return null;
}

pub fn admits(stage: ?Stage, op_name: []const u8) bool {
    if (stagesFor(op_name)) |stages| {
        const current = stage orelse return false;
        return stages.has(current);
    }
    if (stage == null) return true;
    return !std.mem.startsWith(u8, op_name, names.name ++ ".");
}

pub const MemoryError = error{UnsupportedStageMemory};

pub fn admitsMemory(op: *ir.Operation) bool {
    const memref = dialects.memref;
    const Memref = memref.MemrefDialect;
    const name = op.name.name;
    if (!std.mem.startsWith(u8, name, Memref.name ++ ".")) return true;
    const target = if (std.mem.eql(u8, name, Memref.AllocaOp.operation_name)) {
        const alloca = Memref.AllocaOp{ .op = op };
        if (alloca.getDynamicSize() != null) return false;
        const params = memref.paramsOf(alloca.getResult().type) orelse return false;
        const size = params.size orelse return false;
        return params.addr_space == .local and size >= 1 and size <= std.math.maxInt(u32);
    } else if (std.mem.eql(u8, name, Memref.LoadOp.operation_name))
        (Memref.LoadOp{ .op = op }).getMemref()
    else if (std.mem.eql(u8, name, Memref.StoreOp.operation_name))
        (Memref.StoreOp{ .op = op }).getMemref()
    else
        return false;
    const params = memref.paramsOf(target.type) orelse return false;
    return params.addr_space == .local;
}

pub fn pushExtent(module: *ir.Operation) ?u32 {
    var extent: u32 = 0;
    if (std.mem.eql(u8, module.name.name, PushConstantOp.operation_name)) {
        const member = (PushConstantOp{ .op = module }).member() orelse return null;
        extent = member.end();
    }
    for (0..module.getNumRegions()) |index| {
        const region = module.getRegion(index) orelse continue;
        var blocks = region.getBlocks();
        while (blocks.next()) |block| {
            var ops = block.getOperations();
            while (ops.next()) |op| extent = @max(extent, pushExtent(op) orelse return null);
        }
    }
    return extent;
}

fn stageEffects(comptime kind: effects.EventKind) ir.interfaces.InterfaceEntry {
    const Declaration = struct {
        fn enumerate(subject: effects.EffectSubject, collector: *effects.Collector) void {
            collector.append(.{ .event = .{
                .kind = kind,
                .resource = .{ .state_key = "gpu.stage" },
                .ordered = true,
            } });
            collector.append(.{ .requirement = .{
                .kind = .execution_context,
                .subject = .operation,
            } });
            if (kind == .synchronize) collector.append(.{ .event = .{ .kind = .diverge } });
            for (0..subject.resultCount()) |index| {
                collector.append(.{ .result = .{ .index = index } });
            }
        }
    };
    return effects.EffectOpInterface.entryFor(.{
        .capacity = .{ .entries = 3, .per_result = 1 },
        .enumerate = Declaration.enumerate,
    });
}

fn setIndexAttr(op: *ir.Operation, ctx: *ir.Context, key: []const u8, value: u32) !void {
    try op.setAttr(key, try ctx.getI64Attr(@intCast(value)));
}

fn getIndexAttr(op: *const ir.Operation, key: []const u8) ?u32 {
    const int_attr = op.getAttrAs(ir.Attribute.IntegerAttr, key) orelse return null;
    const raw = int_attr.getUnsignedValue();
    if (raw > std.math.maxInt(u32)) return null;
    return @intCast(raw);
}

fn createLeaf(
    ctx: *ir.Context,
    loc: ir.Location,
    comptime name: []const u8,
    operands: []const *ir.Value,
    result_types: []const ir.Type,
) !*ir.Operation {
    try loadSpec(ctx);
    var builder = ir.OperationBuilder.init(ctx);
    var state = ir.Operation.State.init(name, loc);
    state.addOperands(operands);
    state.addTypes(result_types);
    return builder.create(state);
}

pub const StageInputOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "stage_input",
        .interfaces = &.{stageEffects(.state_observe)},
        .operands = 0,
        .results = ir.dialects.shape.between(1, max_components),
        .required_attrs = &.{"location"},
    });
    pub const operation_name = operation_spec.name;

    pub fn create(
        ctx: *ir.Context,
        loc: ir.Location,
        location: u32,
        element_type: ir.Type,
        width: u32,
    ) !StageInputOp {
        std.debug.assert(location < max_locations);
        std.debug.assert(width >= 1);
        std.debug.assert(width <= max_components);
        var types: [max_components]ir.Type = undefined;
        @memset(types[0..width], element_type);
        const op = try createLeaf(ctx, loc, operation_name, &.{}, types[0..width]);
        errdefer op.erase();
        try setIndexAttr(op, ctx, "location", location);
        return .{ .op = op };
    }

    pub fn getLocation(self: StageInputOp) ?u32 {
        return getIndexAttr(self.op, "location");
    }
};

pub const StageOutputOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "stage_output",
        .interfaces = &.{stageEffects(.state_update)},
        .operands = ir.dialects.shape.between(1, max_components),
        .results = 0,
        .required_attrs = &.{"location"},
    });
    pub const operation_name = operation_spec.name;

    pub fn create(
        ctx: *ir.Context,
        loc: ir.Location,
        location: u32,
        values: []const *ir.Value,
    ) !StageOutputOp {
        std.debug.assert(location < max_locations);
        std.debug.assert(values.len >= 1);
        std.debug.assert(values.len <= max_components);
        const op = try createLeaf(ctx, loc, operation_name, values, &.{});
        errdefer op.erase();
        try setIndexAttr(op, ctx, "location", location);
        return .{ .op = op };
    }

    pub fn getLocation(self: StageOutputOp) ?u32 {
        return getIndexAttr(self.op, "location");
    }
};

pub const PositionOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "position",
        .interfaces = &.{stageEffects(.state_update)},
        .operands = .{ "x", "y", "z", "w" },
        .results = 0,
    });
    pub const operation_name = operation_spec.name;

    pub fn create(ctx: *ir.Context, loc: ir.Location, xyzw: [4]*ir.Value) !PositionOp {
        const op = try createLeaf(ctx, loc, operation_name, &xyzw, &.{});
        return .{ .op = op };
    }
};

pub const FragCoordOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "frag_coord",
        .interfaces = &.{stageEffects(.state_observe)},
        .operands = 0,
        .results = .{ "x", "y", "z", "w" },
    });
    pub const operation_name = operation_spec.name;

    pub fn create(ctx: *ir.Context, loc: ir.Location) !FragCoordOp {
        const f32_type = try arith.ArithDialect.getScalarType(ctx, .f32);
        const types = [_]ir.Type{ f32_type, f32_type, f32_type, f32_type };
        const op = try createLeaf(ctx, loc, operation_name, &.{}, &types);
        return .{ .op = op };
    }
};

fn builtinOp(comptime mnemonic: []const u8, comptime kind: arith.ScalarKind) type {
    return struct {
        op: *ir.Operation,

        pub const operation_spec = op_specs.leaf(.{
            .mnemonic = mnemonic,
            .interfaces = &.{stageEffects(.state_observe)},
            .operands = 0,
            .results = .{"result"},
        });
        pub const operation_name = operation_spec.name;

        pub fn create(ctx: *ir.Context, loc: ir.Location) !@This() {
            const result_type = try arith.ArithDialect.getScalarType(ctx, kind);
            const op = try createLeaf(ctx, loc, operation_name, &.{}, &.{result_type});
            return .{ .op = op };
        }

        pub fn getResult(self: @This()) *ir.Value {
            return self.op.getResult(0).?;
        }
    };
}

pub const VertexIndexOp = builtinOp("vertex_index", .u32);
pub const InstanceIndexOp = builtinOp("instance_index", .u32);
pub const FrontFacingOp = builtinOp("front_facing", .bool);

pub const SampledTextureOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "sampled_texture",
        .interfaces = &.{stageEffects(.state_observe)},
        .operands = 0,
        .results = .{"texture"},
        .required_attrs = &.{ "group", "binding" },
    });
    pub const operation_name = operation_spec.name;

    pub fn create(ctx: *ir.Context, loc: ir.Location, group: u32, binding: u32) !SampledTextureOp {
        const texture_type = try getSampledTextureType(ctx);
        const op = try createLeaf(ctx, loc, operation_name, &.{}, &.{texture_type});
        errdefer op.erase();
        try setIndexAttr(op, ctx, "group", group);
        try setIndexAttr(op, ctx, "binding", binding);
        return .{ .op = op };
    }

    pub fn getGroup(self: SampledTextureOp) ?u32 {
        return getIndexAttr(self.op, "group");
    }

    pub fn getBinding(self: SampledTextureOp) ?u32 {
        return getIndexAttr(self.op, "binding");
    }

    pub fn getResult(self: SampledTextureOp) *ir.Value {
        return self.op.getResult(0).?;
    }
};

fn sampleOp(
    comptime mnemonic: []const u8,
    comptime kind: effects.EventKind,
    comptime operands: anytype,
) type {
    return struct {
        op: *ir.Operation,

        pub const operation_spec = op_specs.leaf(.{
            .mnemonic = mnemonic,
            .interfaces = &.{stageEffects(kind)},
            .operands = operands,
            .results = .{ "r", "g", "b", "a" },
        });
        pub const operation_name = operation_spec.name;

        pub fn create(
            ctx: *ir.Context,
            loc: ir.Location,
            inputs: [operands.len]*ir.Value,
        ) !@This() {
            const f32_type = try arith.ArithDialect.getScalarType(ctx, .f32);
            const types = [_]ir.Type{ f32_type, f32_type, f32_type, f32_type };
            const op = try createLeaf(ctx, loc, operation_name, &inputs, &types);
            return .{ .op = op };
        }

        pub fn getTexture(self: @This()) *ir.Value {
            return self.op.operands.items[0].value;
        }
    };
}

pub const SampleOp = sampleOp("sample", .synchronize, .{ "texture", "u", "v" });
pub const SampleLodOp = sampleOp("sample_lod", .state_observe, .{ "texture", "u", "v", "lod" });

fn derivativeOp(comptime mnemonic: []const u8) type {
    return struct {
        op: *ir.Operation,

        pub const VerifyError = error{DerivativeOutsideFragmentStage};

        pub const operation_spec = op_specs.leaf(.{
            .mnemonic = mnemonic,
            .interfaces = &.{stageEffects(.synchronize)},
            .operands = .{"value"},
            .results = .{"result"},
        });
        pub const operation_name = operation_spec.name;

        pub fn verify(op_ptr: *const anyopaque) anyerror!void {
            const op: *const ir.Operation = @ptrCast(@alignCast(op_ptr));
            var parent = op.getParentOp();
            while (parent) |ancestor| : (parent = ancestor.getParentOp()) {
                if (!std.mem.eql(u8, ancestor.name.name, dialects.FuncDialect.FuncOp.operation_name)) continue;
                if (stageOf(ancestor) != .fragment) return VerifyError.DerivativeOutsideFragmentStage;
                return;
            }
            return VerifyError.DerivativeOutsideFragmentStage;
        }

        pub fn create(ctx: *ir.Context, loc: ir.Location, value: *ir.Value) !@This() {
            const op = try createLeaf(ctx, loc, operation_name, &.{value}, &.{value.type});
            return .{ .op = op };
        }

        pub fn getResult(self: @This()) *ir.Value {
            return self.op.getResult(0).?;
        }
    };
}

fn blockReadResults(ctx: *ir.Context, loc: ir.Location, comptime name: []const u8, element_type: ir.Type, width: u32) !*ir.Operation {
    std.debug.assert(width >= 1);
    std.debug.assert(width <= max_components);
    var types: [max_components]ir.Type = undefined;
    @memset(types[0..width], element_type);
    return createLeaf(ctx, loc, name, &.{}, types[0..width]);
}

pub const PushConstantOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "push_constant",
        .interfaces = &.{stageEffects(.state_observe)},
        .operands = 0,
        .results = ir.dialects.shape.between(1, max_components),
        .required_attrs = &.{"offset"},
    });
    pub const operation_name = operation_spec.name;

    pub fn create(ctx: *ir.Context, loc: ir.Location, offset: u32, element_type: ir.Type, width: u32) !PushConstantOp {
        const op = try blockReadResults(ctx, loc, operation_name, element_type, width);
        errdefer op.erase();
        try setIndexAttr(op, ctx, "offset", offset);
        return .{ .op = op };
    }

    pub fn member(self: PushConstantOp) ?Member {
        const offset = getIndexAttr(self.op, "offset") orelse return null;
        return .{ .offset = offset, .width = @intCast(self.op.getNumResults()) };
    }
};

pub const UniformOp = struct {
    op: *ir.Operation,

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "uniform",
        .interfaces = &.{stageEffects(.state_observe)},
        .operands = 0,
        .results = ir.dialects.shape.between(1, max_components),
        .required_attrs = &.{ "group", "binding", "offset" },
    });
    pub const operation_name = operation_spec.name;

    pub fn create(
        ctx: *ir.Context,
        loc: ir.Location,
        group: u32,
        binding: u32,
        offset: u32,
        element_type: ir.Type,
        width: u32,
    ) !UniformOp {
        const op = try blockReadResults(ctx, loc, operation_name, element_type, width);
        errdefer op.erase();
        try setIndexAttr(op, ctx, "group", group);
        try setIndexAttr(op, ctx, "binding", binding);
        try setIndexAttr(op, ctx, "offset", offset);
        return .{ .op = op };
    }

    pub fn getGroup(self: UniformOp) ?u32 {
        return getIndexAttr(self.op, "group");
    }

    pub fn getBinding(self: UniformOp) ?u32 {
        return getIndexAttr(self.op, "binding");
    }

    pub fn member(self: UniformOp) ?Member {
        const offset = getIndexAttr(self.op, "offset") orelse return null;
        return .{ .offset = offset, .width = @intCast(self.op.getNumResults()) };
    }
};

pub const UniformElementOp = struct {
    op: *ir.Operation,

    pub const VerifyError = error{UniformElementIndexNotU32};

    pub const operation_spec = op_specs.leaf(.{
        .mnemonic = "uniform_element",
        .interfaces = &.{stageEffects(.state_observe)},
        .operands = .{"index"},
        .results = ir.dialects.shape.between(1, max_components),
        .required_attrs = &.{ "group", "binding", "offset", "stride", "count" },
    });
    pub const operation_name = operation_spec.name;

    pub fn verify(op_ptr: *const anyopaque) anyerror!void {
        const op: *const ir.Operation = @ptrCast(@alignCast(op_ptr));
        const index = op.getOperandValues()[0];
        if (arith.scalarKindFromType(index.type) != .u32) {
            return VerifyError.UniformElementIndexNotU32;
        }
    }

    pub fn create(
        ctx: *ir.Context,
        loc: ir.Location,
        index: *ir.Value,
        group: u32,
        binding: u32,
        array: Elements,
        element_type: ir.Type,
    ) !UniformElementOp {
        const width = array.member.width;
        std.debug.assert(width >= 1);
        std.debug.assert(width <= max_components);
        var types: [max_components]ir.Type = undefined;
        @memset(types[0..width], element_type);
        const op = try createLeaf(ctx, loc, operation_name, &.{index}, types[0..width]);
        errdefer op.erase();
        try setIndexAttr(op, ctx, "group", group);
        try setIndexAttr(op, ctx, "binding", binding);
        try setIndexAttr(op, ctx, "offset", array.member.offset);
        try setIndexAttr(op, ctx, "stride", array.stride);
        try setIndexAttr(op, ctx, "count", array.count);
        return .{ .op = op };
    }

    pub fn getIndex(self: UniformElementOp) *ir.Value {
        return self.op.getOperandValues()[0];
    }

    pub fn getGroup(self: UniformElementOp) ?u32 {
        return getIndexAttr(self.op, "group");
    }

    pub fn getBinding(self: UniformElementOp) ?u32 {
        return getIndexAttr(self.op, "binding");
    }

    pub fn elements(self: UniformElementOp) ?Elements {
        const offset = getIndexAttr(self.op, "offset") orelse return null;
        return .{
            .member = .{ .offset = offset, .width = @intCast(self.op.getNumResults()) },
            .stride = getIndexAttr(self.op, "stride") orelse return null,
            .count = getIndexAttr(self.op, "count") orelse return null,
        };
    }
};

pub const DpdxOp = derivativeOp("dpdx");
pub const DpdyOp = derivativeOp("dpdy");
pub const FwidthOp = derivativeOp("fwidth");
