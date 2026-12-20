const std = @import("std");
const choir = @import("choir");
const ir = choir.ir;
const passes = choir.passes;
const work = passes.pass.work;
const Policy = ir.interfaces.effects.ArithmeticPolicy;

pub const Error = error{ WorkOverflow, StaleSourceSnapshot };
pub const analysis_name = "accy-source-ir-identity";
pub const analysis_descriptor = passes.AnalysisDescriptor{
    .id = passes.analysisId(analysis_name),
    .name = analysis_name,
    .work_contract = .{ .identity = .{ .name = analysis_name, .version = 1 }, .estimate = workBounds },
};

pub const freshGeneration = choir.backends.gpu.requirements.numeric_proof.freshGeneration;

const Data = struct {
    root: *ir.Operation,
    generation: u64,
    profile: [Policy.canonical_len]u8,

    fn init(root: *ir.Operation) Error!Data {
        return .{ .root = root, .generation = try freshGeneration(), .profile = root.context.arithmetic_policy.canonicalBytes() };
    }
};

pub const Identity = opaque {
    fn data(self: *const Identity) *const Data {
        return @ptrCast(@alignCast(self));
    }

    pub fn root(self: *const Identity) *ir.Operation {
        return self.data().root;
    }

    pub fn generation(self: *const Identity) u64 {
        return self.data().generation;
    }

    pub fn profile(self: *const Identity) [Policy.canonical_len]u8 {
        return self.data().profile;
    }

    pub fn require(self: *const Identity, expected_root: *ir.Operation, expected_generation: u64) Error!void {
        const owned = self.data();
        if (expected_generation == 0 or owned.generation != expected_generation or owned.root != expected_root) return error.StaleSourceSnapshot;
        if (!std.mem.eql(u8, &owned.profile, &expected_root.context.arithmetic_policy.canonicalBytes())) return error.StaleSourceSnapshot;
    }
};

pub fn storageBound() u64 {
    return @sizeOf(Data) + @alignOf(Data);
}

pub fn workBounds(_: work.Input) !work.Bounds {
    const bytes = storageBound();
    return .{
        .work = .{ .input_bytes = Policy.canonical_len, .output_bytes = bytes, .structural_visits = Policy.canonical_len + 1, .analysis_computations = 1, .allocation_capacity = bytes },
        .workspace = bytes,
        .retained_storage = bytes,
    };
}

pub fn getAnalysis(context: *passes.PassContext, root: *ir.Operation) !*const Identity {
    if (root.context != context.ir_ctx) return error.StaleSourceSnapshot;
    const result: *const Identity = @ptrCast(try context.getAnalysis(root, &analysis_descriptor, compute, cleanup));
    try result.require(root, result.generation());
    return result;
}

fn compute(context: *passes.PassContext, root: *ir.Operation) !*anyopaque {
    const result = try context.allocator.create(Data);
    errdefer context.allocator.destroy(result);
    result.* = try Data.init(root);
    return @ptrCast(result);
}

fn cleanup(pointer: *anyopaque, allocator: std.mem.Allocator) void {
    const owned: *Data = @ptrCast(@alignCast(pointer));
    owned.generation = 0;
    allocator.destroy(owned);
}
