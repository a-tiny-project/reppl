const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir = @import("choir");
const accy_plan = @import("accy_plan");

const ir = choir.ir;

pub const NumericalProfile = accy_plan.NumericalProfile;
pub const ReductionOrder = accy_plan.ReductionOrder;

pub const backend_kind_attr_name = "accy.backend.kind";
pub const artifact_format_attr_name = "accy.backend.artifact_format";
pub const math_tier_attr_name = "accy.backend.math_tier";
pub const numerical_profile_attr_name = "accy.backend.numerical_profile";
pub const partition_fingerprint_attr_name = "accy.backend.partition_fingerprint";
pub const dtype_bits_attr_name = "accy.backend.dtype_bits";
pub const feature_bits_attr_name = "accy.backend.feature_bits";
pub const subgroup_attr_name = "accy.backend.subgroup";
pub const threadgroup_attr_name = "accy.backend.threadgroup";
pub const cuda_sm_attr_name = "accy.backend.cuda_sm";
pub const metal_family_attr_name = "accy.backend.metal_family";
pub const generated_scan_schedule_attr_name = "accy.backend.scan_schedule";

pub const GeneratedScanSchedule = struct {
    threads: u32,
    items: u32,

    pub fn eql(self: GeneratedScanSchedule, other: GeneratedScanSchedule) bool {
        return self.threads == other.threads and self.items == other.items;
    }
};

pub const BlockProgress = enum {
    none,
    resident_ticket_order,
};

pub fn generatedScanBlockProgress(format: ?gpu_abi.ArtifactFormat) BlockProgress {
    return if (format != null and format.?.isCuda()) .resident_ticket_order else .none;
}

pub const generated_scan_block_schedules = [_]GeneratedScanSchedule{
    .{ .threads = 512, .items = 16 },
    .{ .threads = 256, .items = 16 },
};

pub const generated_scan_scratch_header_words: u64 = 1;
pub const generated_scan_scratch_block_words: u64 = 3;

pub fn generatedScanElementBytes(dtype: gpu_abi.DType) u64 {
    return switch (dtype) {
        .f64, .i64, .u64 => 8,
        else => 4,
    };
}

pub fn generatedScanScratchDType(dtype: gpu_abi.DType) gpu_abi.DType {
    return if (generatedScanElementBytes(dtype) == 8) .u64 else .u32;
}

pub fn generatedScanTile(schedule: GeneratedScanSchedule) u64 {
    return @as(u64, schedule.threads) * schedule.items;
}

pub fn generatedScanScratchWordsForBlocks(blocks: u64) u64 {
    return generated_scan_scratch_header_words + generated_scan_scratch_block_words * blocks;
}

pub fn generatedScanScratchWords(total: u64) u64 {
    var blocks: u64 = 0;
    for (generated_scan_block_schedules) |schedule| {
        blocks = @max(blocks, std.math.divCeil(u64, total, generatedScanTile(schedule)) catch
            unreachable);
    }
    if (blocks <= 1) return 0;
    return generatedScanScratchWordsForBlocks(blocks);
}

pub const GeneratedScanScheduleDecision = struct {
    total: ?u64 = null,
    schedule: GeneratedScanSchedule,
};

pub fn setGeneratedScanSchedules(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    module: *ir.Operation,
    decisions: []const GeneratedScanScheduleDecision,
) !void {
    const encoded = try encodeGeneratedScanSchedules(allocator, decisions);
    defer allocator.free(encoded);
    try module.setAttr(generated_scan_schedule_attr_name, try ctx.getStringAttr(encoded));
}

pub fn encodeGeneratedScanSchedules(
    allocator: std.mem.Allocator,
    decisions: []const GeneratedScanScheduleDecision,
) ![]u8 {
    if (decisions.len == 0) return error.InvalidArtifact;
    var text = std.ArrayListUnmanaged(u8).empty;
    errdefer text.deinit(allocator);
    for (decisions, 0..) |decision, index| {
        if (index != 0) try text.append(allocator, ',');
        var entry_buffer: [64]u8 = undefined;
        const entry = if (decision.total) |total|
            try std.fmt.bufPrint(
                &entry_buffer,
                "{d}={d}x{d}",
                .{ total, decision.schedule.threads, decision.schedule.items },
            )
        else
            try std.fmt.bufPrint(&entry_buffer, "{d}x{d}", .{
                decision.schedule.threads,
                decision.schedule.items,
            });
        try text.appendSlice(allocator, entry);
    }
    return text.toOwnedSlice(allocator);
}

pub fn readGeneratedScanSchedules(module: *const ir.Operation) ?[]const u8 {
    const attr = module.getAttrAs(
        ir.Attribute.StringAttr,
        generated_scan_schedule_attr_name,
    ) orelse return null;
    return attr.getValue();
}

pub fn resolveGeneratedScanSchedule(
    encoded: []const u8,
    total: u64,
) error{InvalidArtifact}!?GeneratedScanSchedule {
    var fallback: ?GeneratedScanSchedule = null;
    var entries = std.mem.splitScalar(u8, encoded, ',');
    while (entries.next()) |entry| {
        if (std.mem.indexOfScalar(u8, entry, '=')) |split_index| {
            const entry_total = std.fmt.parseInt(
                u64,
                entry[0..split_index],
                10,
            ) catch return error.InvalidArtifact;
            const schedule = try parseGeneratedScanSchedule(entry[split_index + 1 ..]);
            if (entry_total == total) return schedule;
        } else {
            fallback = try parseGeneratedScanSchedule(entry);
        }
    }
    return fallback;
}

fn parseGeneratedScanSchedule(text: []const u8) error{InvalidArtifact}!GeneratedScanSchedule {
    const split_index = std.mem.indexOfScalar(u8, text, 'x') orelse return error.InvalidArtifact;
    const threads = std.fmt.parseInt(
        u32,
        text[0..split_index],
        10,
    ) catch return error.InvalidArtifact;
    const items = std.fmt.parseInt(u32, text[split_index +
        1 ..], 10) catch return error.InvalidArtifact;
    if (threads == 0 or items == 0) return error.InvalidArtifact;
    return .{ .threads = threads, .items = items };
}

pub const generated_row_pipeline_schedule_attr_name = "accy.backend.row_pipeline_schedule";

pub const GeneratedRowPipelineSchedule = struct {
    threads: u32,

    pub fn eql(self: GeneratedRowPipelineSchedule, other: GeneratedRowPipelineSchedule) bool {
        return self.threads == other.threads;
    }
};

pub const GeneratedRowPipelineShape = struct {
    rows: u64,
    cols: u64,
};

pub const GeneratedRowPipelineScheduleDecision = struct {
    shape: ?GeneratedRowPipelineShape = null,
    schedule: GeneratedRowPipelineSchedule,
};

pub fn setGeneratedRowPipelineSchedules(
    allocator: std.mem.Allocator,
    ctx: *ir.Context,
    module: *ir.Operation,
    decisions: []const GeneratedRowPipelineScheduleDecision,
) !void {
    const encoded = try encodeGeneratedRowPipelineSchedules(allocator, decisions);
    defer allocator.free(encoded);
    try module.setAttr(generated_row_pipeline_schedule_attr_name, try ctx.getStringAttr(encoded));
}

pub fn encodeGeneratedRowPipelineSchedules(
    allocator: std.mem.Allocator,
    decisions: []const GeneratedRowPipelineScheduleDecision,
) ![]u8 {
    if (decisions.len == 0) return error.InvalidArtifact;
    var text = std.ArrayListUnmanaged(u8).empty;
    errdefer text.deinit(allocator);
    for (decisions, 0..) |decision, index| {
        if (index != 0) try text.append(allocator, ',');
        var entry_buffer: [96]u8 = undefined;
        const entry = if (decision.shape) |shape|
            try std.fmt.bufPrint(
                &entry_buffer,
                "{d}x{d}={d}",
                .{ shape.rows, shape.cols, decision.schedule.threads },
            )
        else
            try std.fmt.bufPrint(&entry_buffer, "{d}", .{decision.schedule.threads});
        try text.appendSlice(allocator, entry);
    }
    return text.toOwnedSlice(allocator);
}

pub fn readGeneratedRowPipelineSchedules(module: *const ir.Operation) ?[]const u8 {
    const attr = module.getAttrAs(
        ir.Attribute.StringAttr,
        generated_row_pipeline_schedule_attr_name,
    ) orelse return null;
    return attr.getValue();
}

pub fn resolveGeneratedRowPipelineSchedule(
    encoded: []const u8,
    rows: u64,
    cols: u64,
) error{InvalidArtifact}!?GeneratedRowPipelineSchedule {
    var fallback: ?GeneratedRowPipelineSchedule = null;
    var entries = std.mem.splitScalar(u8, encoded, ',');
    while (entries.next()) |entry| {
        if (std.mem.indexOfScalar(u8, entry, '=')) |split_index| {
            const shape_text = entry[0..split_index];
            const shape_split = std.mem.indexOfScalar(u8, shape_text, 'x') orelse
                return error.InvalidArtifact;
            const entry_rows = std.fmt.parseInt(
                u64,
                shape_text[0..shape_split],
                10,
            ) catch return error.InvalidArtifact;
            const entry_cols = std.fmt.parseInt(u64, shape_text[shape_split +
                1 ..], 10) catch return error.InvalidArtifact;
            const schedule = try parseGeneratedRowPipelineSchedule(entry[split_index + 1 ..]);
            if (entry_rows == rows and entry_cols == cols) return schedule;
        } else {
            fallback = try parseGeneratedRowPipelineSchedule(entry);
        }
    }
    return fallback;
}

fn parseGeneratedRowPipelineSchedule(
    text: []const u8,
) error{InvalidArtifact}!GeneratedRowPipelineSchedule {
    const threads = std.fmt.parseInt(u32, text, 10) catch return error.InvalidArtifact;
    if (threads == 0) return error.InvalidArtifact;
    return .{ .threads = threads };
}

pub const BackendTargetProfile = gpu_abi.TargetProfile;

pub fn setBackendTargetProfile(
    ctx: *ir.Context,
    module: *ir.Operation,
    profile: BackendTargetProfile,
) !void {
    try module.setAttr(
        backend_kind_attr_name,
        try ctx.getStringAttr(@tagName(profile.backend_kind)),
    );
    try module.setAttr(
        artifact_format_attr_name,
        try ctx.getStringAttr(@tagName(profile.artifact_format)),
    );
    try module.setAttr(math_tier_attr_name, try ctx.getStringAttr(@tagName(profile.math_tier)));
    try module.setAttr(
        dtype_bits_attr_name,
        try ctx.getIntegerAttr(@bitCast(profile.dtype_bits), 64, false),
    );
    try module.setAttr(
        feature_bits_attr_name,
        try ctx.getIntegerAttr(@bitCast(profile.feature_bits), 64, false),
    );
    var subgroup_buf: [64]u8 = undefined;
    const subgroup_text = formatSubgroupFacts(&subgroup_buf, profile.subgroup);
    try module.setAttr(subgroup_attr_name, try ctx.getStringAttr(subgroup_text));
    var threadgroup_buf: [160]u8 = undefined;
    const threadgroup_text = formatThreadgroupFacts(&threadgroup_buf, profile.threadgroup);
    try module.setAttr(threadgroup_attr_name, try ctx.getStringAttr(threadgroup_text));
    try module.setAttr(
        cuda_sm_attr_name,
        try ctx.getIntegerAttr(@intCast(profile.cuda_sm), 64, false),
    );
    try module.setAttr(
        metal_family_attr_name,
        try ctx.getStringAttr(@tagName(profile.metal_family)),
    );
}

pub fn readBackendTargetProfile(module: *const ir.Operation) ?BackendTargetProfile {
    const backend_kind = readEnumAttr(
        gpu_abi.BackendKind,
        module,
        backend_kind_attr_name,
    ) orelse return null;
    const artifact_format = readEnumAttr(
        gpu_abi.ArtifactFormat,
        module,
        artifact_format_attr_name,
    ) orelse return null;
    const math_tier = readEnumAttr(
        gpu_abi.MathTier,
        module,
        math_tier_attr_name,
    ) orelse return null;
    const dtype_bits = readU64Attr(module, dtype_bits_attr_name) orelse return null;
    const feature_bits = readU64Attr(module, feature_bits_attr_name) orelse return null;
    const subgroup = if (module.getAttrAs(ir.Attribute.StringAttr, subgroup_attr_name)) |attr|
        parseSubgroupFacts(attr.getValue()) orelse return null
    else
        gpu_abi.SubgroupFacts{};
    const threadgroup = if (module.getAttrAs(ir.Attribute.StringAttr, threadgroup_attr_name)) |attr|
        parseThreadgroupFacts(attr.getValue()) orelse return null
    else
        gpu_abi.ThreadgroupFacts{};
    const cuda_sm: u8 = if (readU64Attr(module, cuda_sm_attr_name)) |raw|
        std.math.cast(u8, raw) orelse return null
    else
        89;
    const metal_family: gpu_abi.MetalGpuFamily = if (module.getAttrAs(
        ir.Attribute.StringAttr,
        metal_family_attr_name,
    )) |attr|
        std.meta.stringToEnum(gpu_abi.MetalGpuFamily, attr.getValue()) orelse return null
    else
        gpu_abi.default_metal_family;
    return .{
        .backend_kind = backend_kind,
        .artifact_format = artifact_format,
        .math_tier = math_tier,
        .dtype_bits = dtype_bits,
        .feature_bits = feature_bits,
        .subgroup = subgroup,
        .threadgroup = threadgroup,
        .cuda_sm = cuda_sm,
        .metal_family = metal_family,
    };
}

pub fn setNumericalProfile(
    ctx: *ir.Context,
    module: *ir.Operation,
    profile: NumericalProfile,
) !void {
    try module.setAttr(numerical_profile_attr_name, try ctx.getStringAttr(profile.name()));
}

pub fn readNumericalProfile(module: *const ir.Operation) ?NumericalProfile {
    return readEnumAttr(NumericalProfile, module, numerical_profile_attr_name);
}

pub fn setPartitionFingerprint(
    ctx: *ir.Context,
    module: *ir.Operation,
    fingerprint: u64,
) !void {
    try module.setAttr(
        partition_fingerprint_attr_name,
        try ctx.getIntegerAttr(@bitCast(fingerprint), 64, false),
    );
}

pub fn readPartitionFingerprint(module: *const ir.Operation) ?u64 {
    return readU64Attr(module, partition_fingerprint_attr_name);
}

pub fn isStrictIeeeArithmetic(arithmetic: ir.interfaces.effects.ArithmeticPolicy) bool {
    return arithmetic.default_rounding and
        arithmetic.subnormals == .preserve and
        arithmetic.division == .correctly_rounded and
        arithmetic.square_root == .correctly_rounded and
        arithmetic.f32_basic == .strict and
        arithmetic.shader == .strict;
}

pub fn validateNumericalProfile(
    profile: ?BackendTargetProfile,
    numerical_profile: NumericalProfile,
    arithmetic: ir.interfaces.effects.ArithmeticPolicy,
) error{CapabilityMismatch}!void {
    switch (numerical_profile) {
        .reproducible => {
            if (profile) |target| {
                if (target.math_tier != .exact) return error.CapabilityMismatch;
            }
            if (!isStrictIeeeArithmetic(arithmetic)) return error.CapabilityMismatch;
        },
        .throughput => {},
    }
}

fn formatSubgroupFacts(buf: *[64]u8, facts: gpu_abi.SubgroupFacts) []const u8 {
    return std.fmt.bufPrint(buf, "{d},{d},{d},{d},{d},{d},{d},{d}", .{
        @intFromBool(facts.supported),
        facts.size_min,
        facts.size_max,
        @intFromBool(facts.shuffle),
        @intFromBool(facts.ballot),
        @intFromBool(facts.vote),
        @intFromBool(facts.arithmetic),
        @intFromBool(facts.scan),
    }) catch unreachable;
}

fn parseSubgroupFacts(text: []const u8) ?gpu_abi.SubgroupFacts {
    var parts = std.mem.splitScalar(u8, text, ',');
    const supported = parseBoolPart(&parts) orelse return null;
    const size_min = parseU32Part(&parts) orelse return null;
    const size_max = parseU32Part(&parts) orelse return null;
    const shuffle = parseBoolPart(&parts) orelse return null;
    const ballot = parseBoolPart(&parts) orelse return null;
    const vote = parseBoolPart(&parts) orelse return null;
    const arithmetic = parseBoolPart(&parts) orelse return null;
    const scan = parseBoolPart(&parts) orelse return null;
    if (parts.next() != null) return null;
    return .{
        .supported = supported,
        .size_min = size_min,
        .size_max = size_max,
        .shuffle = shuffle,
        .ballot = ballot,
        .vote = vote,
        .arithmetic = arithmetic,
        .scan = scan,
    };
}

fn formatThreadgroupFacts(buf: *[160]u8, facts: gpu_abi.ThreadgroupFacts) []const u8 {
    return std.fmt.bufPrint(buf, "{d},{d},{d},{d},{d},{d},{d},{d},{d},{d},{d}", .{
        facts.max_threads,
        facts.max_blocks[0],
        facts.max_blocks[1],
        facts.max_blocks[2],
        facts.max_threads_per_dim[0],
        facts.max_threads_per_dim[1],
        facts.max_threads_per_dim[2],
        facts.max_grid_per_dim[0],
        facts.max_grid_per_dim[1],
        facts.max_grid_per_dim[2],
        facts.shared_memory_bytes,
    }) catch unreachable;
}

fn parseThreadgroupFacts(text: []const u8) ?gpu_abi.ThreadgroupFacts {
    var parts = std.mem.splitScalar(u8, text, ',');
    const max_threads = parseU32Part(&parts) orelse return null;
    const max_blocks: [3]u32 = .{
        parseU32Part(&parts) orelse return null,
        parseU32Part(&parts) orelse return null,
        parseU32Part(&parts) orelse return null,
    };
    const max_threads_per_dim: [3]u32 = .{
        parseU32Part(&parts) orelse return null,
        parseU32Part(&parts) orelse return null,
        parseU32Part(&parts) orelse return null,
    };
    const max_grid_per_dim: [3]u32 = .{
        parseU32Part(&parts) orelse return null,
        parseU32Part(&parts) orelse return null,
        parseU32Part(&parts) orelse return null,
    };
    const shared_memory_bytes = parseU32Part(&parts) orelse return null;
    if (parts.next() != null) return null;
    return .{
        .max_threads = max_threads,
        .max_blocks = max_blocks,
        .max_threads_per_dim = max_threads_per_dim,
        .max_grid_per_dim = max_grid_per_dim,
        .shared_memory_bytes = shared_memory_bytes,
    };
}

fn parseU32Part(parts: *std.mem.SplitIterator(u8, .scalar)) ?u32 {
    const token = parts.next() orelse return null;
    return std.fmt.parseInt(u32, token, 10) catch null;
}

fn parseBoolPart(parts: *std.mem.SplitIterator(u8, .scalar)) ?bool {
    const value = parseU32Part(parts) orelse return null;
    return switch (value) {
        0 => false,
        1 => true,
        else => null,
    };
}

pub const launch_argument_resource = "gpu.launch.arguments";

pub const CapacityRefusal = struct {
    resource: []const u8,
    unit: Unit = .count,
    limit: u64,
    in_use: u64 = 0,
    request: u64,

    pub const Unit = enum { count };
};

pub fn isMetal(format: gpu_abi.ArtifactFormat) bool {
    return format == .metal_agx or format == .metal_msl;
}

pub fn supportsSharedMemoryTiling(format: ?gpu_abi.ArtifactFormat) bool {
    const value = format orelse return false;
    return value.isCuda() or isMetal(value);
}

pub fn supportsAsyncSharedCopy(format: ?gpu_abi.ArtifactFormat) bool {
    const value = format orelse return false;
    return value.isCuda();
}

pub fn supportsVector4Memory(format: ?gpu_abi.ArtifactFormat) bool {
    const value = format orelse return false;
    return value.isCuda() or value == .metal_msl;
}

pub fn supportsWarpShuffle(format: ?gpu_abi.ArtifactFormat) bool {
    const value = format orelse return false;
    return value.isCuda() or value == .metal_agx;
}

pub fn supportsWarpReduce(
    format: ?gpu_abi.ArtifactFormat,
    op_kind: choir.dialects.gpu.WarpOpKind,
    dtype: gpu_abi.DType,
) bool {
    const value = format orelse return false;
    if (dtype == .i1) return false;
    if (value.isCuda()) return true;
    return switch (value) {
        .metal_agx => dtype != .f64,
        .metal_msl => switch (dtype) {
            .f16, .f32 => true,
            .i32, .u32 => op_kind == .add,
            else => false,
        },
        else => false,
    };
}

pub fn supportsWarpReduceForProfile(
    format: ?gpu_abi.ArtifactFormat,
    op_kind: choir.dialects.gpu.WarpOpKind,
    dtype: gpu_abi.DType,
    numerical_profile: NumericalProfile,
) bool {
    if (dtype.isFloat() and !numerical_profile.permitsReductionOrder(.topology_ring_or_tree)) {
        return false;
    }
    return supportsWarpReduce(format, op_kind, dtype);
}

pub fn supportsDeviceAtomicAdd(
    format: ?gpu_abi.ArtifactFormat,
    dtype: gpu_abi.DType,
    arithmetic: ir.interfaces.effects.ArithmeticPolicy,
) bool {
    const value = format orelse return false;
    if (value.isCuda()) {
        return switch (dtype) {
            .i32, .u32 => true,
            .f32 => arithmetic.subnormals != .preserve,
            else => false,
        };
    }
    return switch (value) {
        .metal_agx => switch (dtype) {
            .i32, .u32 => true,
            .f32 => arithmetic.subnormals != .preserve and arithmetic.f32_basic == .target_native,
            else => false,
        },
        .metal_msl => dtype == .i32 or dtype == .u32,
        else => false,
    };
}

pub fn supportsDeviceAtomicAddForProfile(
    format: ?gpu_abi.ArtifactFormat,
    dtype: gpu_abi.DType,
    arithmetic: ir.interfaces.effects.ArithmeticPolicy,
    numerical_profile: NumericalProfile,
) bool {
    if (dtype.isFloat() and !numerical_profile.allowsFloatAtomics()) return false;
    return supportsDeviceAtomicAdd(format, dtype, arithmetic);
}

pub fn supportsLargeOutputFill(format: ?gpu_abi.ArtifactFormat) bool {
    const value = format orelse return false;
    return value.isCuda() or isMetal(value);
}

pub fn lowersElementaryViaBase2(format: ?gpu_abi.ArtifactFormat) bool {
    const value = format orelse return false;
    return value == .metal_agx;
}

pub fn indexBits(format: ?gpu_abi.ArtifactFormat) u7 {
    return switch (format orelse return 64) {
        .vulkan_spirv, .metal_msl, .metal_metallib, .metal_agx, .webgpu_wgsl, .webassembly_module => 32,
        .cuda_ptx, .cuda_cubin, .cpu_machine_code, .cpu_object, .external => 64,
    };
}

pub fn kernelLaunchReserve(format: ?gpu_abi.ArtifactFormat) u64 {
    const shape: u64 = if (format) |value|
        gpu_abi.launchArgumentCount(value)
    else
        gpu_abi.launch_shape_argument_count;
    return 2 + shape;
}

pub const kernel_input_budget: u64 = gpu.contract.max_launch_arguments - kernelLaunchReserve(null);

pub fn controlStoreBatchCapacity() usize {
    const maximum = @min(
        gpu.contract.max_launch_arguments,
        @import("accy_kernel_model").Builder.Limits.borrowed_standard.parameters,
    );
    return (maximum - gpu_abi.launch_shape_argument_count) / 4;
}

comptime {
    for (std.enums.values(gpu_abi.ArtifactFormat)) |format| {
        std.debug.assert(kernel_input_budget + kernelLaunchReserve(format) <=
            gpu.contract.max_launch_arguments);
    }
}

pub fn kernelLaunchRefusal(format: ?gpu_abi.ArtifactFormat, inputs: u64) ?CapacityRefusal {
    const request = inputs + kernelLaunchReserve(format);
    const limit: u64 = gpu.contract.max_launch_arguments;
    if (request <= limit) return null;
    return .{ .resource = launch_argument_resource, .limit = limit, .request = request };
}

pub const kernel_recompute_depth = 32;

fn readEnumAttr(comptime E: type, module: *const ir.Operation, attr_name: []const u8) ?E {
    const string_attr = module.getAttrAs(ir.Attribute.StringAttr, attr_name) orelse return null;
    return std.meta.stringToEnum(E, string_attr.getValue());
}

fn readU64Attr(module: *const ir.Operation, attr_name: []const u8) ?u64 {
    const int_attr = module.getAttrAs(ir.Attribute.IntegerAttr, attr_name) orelse return null;
    return int_attr.getUnsignedValue();
}

pub const iterate_max_carries = 8;
pub const iterate_max_rows = 8;
pub const iterate_type_workspace_bytes = 256;
