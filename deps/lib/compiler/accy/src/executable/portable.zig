const std = @import("std");
const gpu = @import("gpu");
const gpu_abi = @import("gpu_abi");
const choir_load = @import("choir_load");
const artifact = @import("../artifact/root.zig");
const preparation = @import("../preparation/root.zig");
const execution = @import("plan.zig");
const control = @import("control.zig");
const tuning = @import("tuning.zig");
const binary = choir_load.binary;
const LimitAllocator = @import("alloc_limit").LimitAllocator;

const direct_version: u32 = 5;
pub const version: u32 = 6;
pub const magic = "ACCP";

pub const Metadata = struct {
    source: []const u8 = &.{},
    conversion_options: []const u8 = &.{},
    execution_profile: []const u8 = &.{},
    producer_manifest: ?[]const u8 = null,
    producer_status: enum { absent, unqualified } = .absent,
};

pub const Limits = struct {
    serialized_bytes: usize = 64 * 1024 * 1024,
    allocation_bytes: usize = 256 * 1024 * 1024,
    payload_bytes: usize = 32 * 1024 * 1024,
    collection_entries: usize = 1024 * 1024,
    total_entries: usize = 4 * 1024 * 1024,
    validation_work: usize = 16 * 1024 * 1024,
    control: control.Limits = .{
        .depth = 1024,
        .carries = 1024 * 1024,
        .work = std.math.maxInt(u64),
        .arguments = 1024 * 1024,
    },
};

pub const Decoded = struct {
    fragment: ?*execution.CompiledFragment,
    metadata: Metadata,
    storage: *LimitAllocator,

    pub fn provenance(self: *const Decoded) ?execution.Provenance {
        const frag = self.fragment orelse return null;
        return frag.provenance();
    }

    pub fn takeFragment(self: *Decoded) *execution.CompiledFragment {
        const fragment = self.fragment.?;
        self.fragment = null;
        return fragment;
    }

    pub fn deinit(self: *Decoded) void {
        if (self.fragment) |fragment| fragment.deinit();
        const allocator = self.storage.backing;
        self.storage.deinit();
        allocator.destroy(self.storage);
        self.* = undefined;
    }
};

const wire_limits = binary.Limits{
    .serialized_bytes = 64 * 1024 * 1024,
    .string_bytes = 32 * 1024 * 1024,
    .blob_bytes = 32 * 1024 * 1024,
    .collection_entries = 1024 * 1024,
    .total_entries = 4 * 1024 * 1024,
};
const Writer = binary.Writer(wire_limits);
const Reader = binary.Reader(wire_limits);

const ArtifactRecord = struct {
    descriptor: gpu.KernelArtifactDesc,
    payload: union(enum) {
        none,
        bytes: []const u8,
        words_u32: []const u32,
        text: []const u8,
    },
};

const PlanRecord = struct {
    profile: preparation.BackendTargetProfile,
    slots: []artifact.PlannedSlot,
    inputs: []usize,
    outputs: []usize,
    kernels: []artifact.PlannedKernel,
    total_kernel_ops: usize,
    total_static_bytes: u64,
    tape: preparation.control.Tape,
    numerical_profile: preparation.NumericalProfile,
    partition_fingerprint: ?u64,
};

const NodeRecord = struct {
    kernel_index: usize,
    tuning: tuning.LaunchTuning,
    scalar_arguments: []const gpu_abi.ScalarArgument,
};

const GraphRecord = struct {
    nodes: []NodeRecord,
    dependencies: []execution.LaunchGraphDependency,
    tape: preparation.control.Tape,
};

const Record = struct {
    metadata: Metadata,
    artifact_fingerprint: u64,
    fragment_fingerprint: u64,
    plan: PlanRecord,
    graph: GraphRecord,
};

const Carry = preparation.control.Carry;
const DirectCarry = struct {
    initial: preparation.control.View,
    input_value: preparation.control.Value,
    output_value: preparation.control.Value,
    result_value: preparation.control.Value,
    produced: bool,
};

pub const schema_definition = result: {
    @setEvalBranchQuota(1000000);
    break :result definition(Record, version);
};
pub const schema_fingerprint = schemaHash(schema_definition);

comptime {
    @setEvalBranchQuota(1000000);
    if (schemaHash(definition(Record, direct_version)) != 0x026be3b5899ea0e7) @compileError("ACCP v5 schema changed");
    if (schema_fingerprint != 0xfb4157ad7a86c143) @compileError("Update the portable format version and pinned schema together");
}

fn definition(comptime T: type, comptime format: u32) []const u8 {
    if (T == Carry and format == direct_version) return definition(DirectCarry, format);
    if (T == gpu.KernelArtifact) return definition(ArtifactRecord, format);
    if (T == usize) return "index64";
    if (T == isize) return "signed-index64";
    return switch (@typeInfo(T)) {
        .void => "void",
        .bool => "bool8",
        .int => |info| std.fmt.comptimePrint("{s}{d}/64", .{ @tagName(info.signedness), info.bits }),
        .float => |info| std.fmt.comptimePrint("float{d}", .{info.bits}),
        .optional => |info| "optional(" ++ definition(info.child, format) ++ ")",
        .array => |info| std.fmt.comptimePrint("array{d}(", .{info.len}) ++ definition(info.child, format) ++ ")",
        .pointer => |info| if (info.size == .slice and info.sentinel_ptr == null) "slice(" ++ definition(info.child, format) ++ ")" else @compileError("Nonportable pointer"),
        .@"enum" => |info| result: {
            var text: []const u8 = "enum32{";
            for (info.field_names, info.field_values) |name, value| text = text ++ std.fmt.comptimePrint("{s}={d};", .{ name, value });
            break :result text ++ "}";
        },
        .@"struct" => |info| result: {
            var text: []const u8 = @tagName(@typeInfo(T)) ++ "{";
            for (info.field_names, info.field_types) |name, Field| text = text ++ name ++ ":" ++ definition(Field, format) ++ ";";
            break :result text ++ "}";
        },
        .@"union" => |info| result: {
            for (info.field_names, 0..) |name, index| {
                if (@backingInt(@field(info.tag_type.?, name)) != index) @compileError("Portable union tags must follow schema field order");
            }
            var text: []const u8 = "union{";
            for (info.field_names, info.field_types) |name, Field| text = text ++ name ++ ":" ++ definition(Field, format) ++ ";";
            break :result text ++ "}";
        },
        else => @compileError("Unsupported portable schema " ++ @typeName(T)),
    };
}

fn schemaHash(comptime text: []const u8) u64 {
    @setEvalBranchQuota(1000000);
    var hash: u64 = 14695981039346656037;
    for (text) |byte| hash = (hash ^ byte) *% 1099511628211;
    return hash;
}

fn needsCarryView(tape: preparation.control.Tape) bool {
    for (tape.instructions) |instruction| {
        if (instruction != .begin) continue;
        for (instruction.begin.carries) |carry| if (carry.needsView()) return true;
    }
    return false;
}

pub fn encode(
    allocator: std.mem.Allocator,
    fragment: *const execution.CompiledFragment,
    metadata: Metadata,
) ![]u8 {
    try fragment.verify();
    try validateMetadata(metadata);
    const plan = fragment.artifactPlan();
    const graph = fragment.launchPlan();
    const nodes = try allocator.alloc(NodeRecord, graph.nodes.len);
    defer allocator.free(nodes);
    for (graph.nodes, nodes) |node, *record| {
        if (node.stream != null or node.wait_events.len != 0 or node.signal_event != null) {
            return error.UnsupportedRuntimeObject;
        }
        record.* = .{
            .kernel_index = node.kernel_index,
            .tuning = node.tuning,
            .scalar_arguments = node.runtime_scalar_arguments,
        };
    }
    var writer = Writer.init(allocator);
    defer writer.deinit();
    try writer.writeRaw(magic);
    const format = if (needsCarryView(plan.control) or needsCarryView(graph.control)) version else direct_version;
    try writer.writeInt(u32, format);
    try writeValue(format, &writer, Record{
        .metadata = metadata,
        .artifact_fingerprint = fragment.artifactFingerprint(),
        .fragment_fingerprint = fragment.fingerprint(),
        .plan = .{
            .profile = plan.target_profile,
            .slots = plan.slots,
            .inputs = plan.input_slot_ids,
            .outputs = plan.output_slot_ids,
            .kernels = plan.kernels.items,
            .total_kernel_ops = plan.total_kernel_ops,
            .total_static_bytes = plan.total_static_bytes,
            .tape = plan.control,
            .numerical_profile = plan.numerical_profile,
            .partition_fingerprint = plan.partition_fingerprint,
        },
        .graph = .{
            .nodes = nodes,
            .dependencies = @constCast(graph.dependencies),
            .tape = graph.control,
        },
    });
    return writer.finish();
}

pub fn decode(allocator: std.mem.Allocator, bytes: []const u8, limits: Limits) !Decoded {
    const storage = try allocator.create(LimitAllocator);
    errdefer allocator.destroy(storage);
    storage.* = LimitAllocator.init(allocator, limits.allocation_bytes);
    errdefer storage.deinit();
    return decodeWithStorage(storage, bytes, limits) catch |err| {
        if (storage.deniedAllocations() != 0) return error.LimitExceeded;
        return err;
    };
}

fn decodeWithStorage(storage: *LimitAllocator, bytes: []const u8, limits: Limits) !Decoded {
    const allocator = storage.allocator();
    if (bytes.len > limits.serialized_bytes) return error.LimitExceeded;
    var reader = try Reader.init(bytes);
    if (!std.mem.eql(u8, try reader.readRaw(magic.len), magic)) return error.InvalidMagic;
    const format = try reader.readInt(u32);
    if (format != direct_version and format != version) return error.UnsupportedVersion;
    var arena = std.heap.ArenaAllocator.init(allocator);
    var arena_owned = true;
    errdefer if (arena_owned) arena.deinit();
    var budget = Budget{ .limits = limits, .allocator = arena.allocator(), .format = format };
    const record = try readValue(Record, &reader, &budget);
    if (!reader.atEnd()) return error.TrailingBytes;
    try validateMetadata(record.metadata);
    var staged = artifact.BackendArtifactPlan.init(arena.allocator(), record.plan.profile);
    staged.slots = record.plan.slots;
    staged.input_slot_ids = record.plan.inputs;
    staged.output_slot_ids = record.plan.outputs;
    staged.kernels = .empty;
    staged.kernels.items = record.plan.kernels;
    staged.kernels.capacity = record.plan.kernels.len;
    staged.total_kernel_ops = record.plan.total_kernel_ops;
    staged.total_static_bytes = record.plan.total_static_bytes;
    staged.control = record.plan.tape;
    staged.numerical_profile = record.plan.numerical_profile;
    staged.partition_fingerprint = record.plan.partition_fingerprint;
    var consumed: usize = 0;
    for (staged.kernels.items) |kernel| {
        const count = std.math.add(usize, kernel.input_slot_ids.len, 1) catch return error.LimitExceeded;
        consumed = std.math.add(usize, consumed, count) catch return error.LimitExceeded;
    }
    const graph_extent = std.math.add(usize, record.graph.nodes.len, record.graph.dependencies.len) catch return error.LimitExceeded;
    const closure_work = std.math.mul(usize, consumed, graph_extent) catch return error.LimitExceeded;
    const duplicate_work = std.math.mul(usize, record.graph.dependencies.len, record.graph.dependencies.len) catch return error.LimitExceeded;
    const validation_work = std.math.add(usize, closure_work, duplicate_work) catch return error.LimitExceeded;
    if (validation_work > limits.validation_work) return error.LimitExceeded;
    try validatePlan(allocator, &staged);
    const nodes = try allocator.alloc(execution.LaunchGraphNode, record.graph.nodes.len);
    var graph_owned = true;
    errdefer if (graph_owned) allocator.free(nodes);
    for (nodes, record.graph.nodes) |*node, value| node.* = .{
        .kernel_index = value.kernel_index,
        .tuning = value.tuning,
        .runtime_scalar_arguments = value.scalar_arguments,
    };
    const dependencies = try allocator.dupe(execution.LaunchGraphDependency, record.graph.dependencies);
    errdefer if (graph_owned) allocator.free(dependencies);
    const graph = execution.LaunchGraphPlan{
        .nodes = nodes,
        .dependencies = dependencies,
        .control = record.graph.tape,
    };
    try execution.validateLaunchGraph(allocator, &staged, graph, false);
    for (nodes) |node| _ = try node.tuning.selectedCandidateIndex(staged.kernels.items[node.kernel_index]);
    try validateTape(allocator, staged.control, staged.slots.len, staged.kernelCount(), limits.control);
    try validateTape(allocator, graph.control, staged.slots.len, nodes.len, limits.control);
    var job = artifact.ArtifactJob{ .allocator = arena.allocator(), .artifact_plan = staged };
    if (job.fingerprint() != record.artifact_fingerprint) return error.IdentityMismatch;
    arena_owned = false;
    graph_owned = false;
    const fragment = try execution.CompiledFragment.initWithLaunchPlan(allocator, &job, .{
        .allocator = allocator,
        .nodes = nodes,
        .dependencies = dependencies,
        .control = graph.control,
        .control_storage = arena,
    });
    errdefer fragment.deinit();
    if (fragment.fingerprint() != record.fragment_fingerprint) return error.IdentityMismatch;
    return .{ .fragment = fragment, .metadata = record.metadata, .storage = storage };
}

fn validateMetadata(value: Metadata) !void {
    if ((value.producer_manifest != null) != (value.producer_status == .unqualified)) {
        return error.InvalidValue;
    }
}

fn validateTape(allocator: std.mem.Allocator, tape: preparation.control.Tape, slots: usize, nodes: usize, limits: control.Limits) !void {
    var program = try control.Program.init(allocator, tape, slots, nodes, limits);
    defer program.deinit();
}

fn validatePlan(allocator: std.mem.Allocator, plan: *const artifact.BackendArtifactPlan) !void {
    if (plan.numerical_profile == .reproducible and plan.target_profile.math_tier != .exact) {
        return error.CapabilityMismatch;
    }
    for (plan.slots, 0..) |slot, index| {
        if (slot.slot_id != index or slot.alignment == 0 or !std.math.isPowerOfTwo(slot.alignment)) return error.InvalidArtifact;
        if (slot.minor_to_major.len != slot.dims.len) return error.InvalidArtifact;
        if (slot.element_strides) |strides| if (strides.len != slot.dims.len) return error.InvalidArtifact;
        const seen = try allocator.alloc(bool, slot.dims.len);
        defer allocator.free(seen);
        @memset(seen, false);
        for (slot.minor_to_major) |dimension| {
            if (dimension >= slot.dims.len) return error.InvalidArtifact;
            if (seen[dimension]) return error.InvalidArtifact;
            seen[dimension] = true;
        }
        if (slot.static_layout) {
            var elements: u64 = 1;
            for (slot.dims) |dimension| {
                if (dimension < 0) return error.InvalidArtifact;
                elements = std.math.mul(u64, elements, @intCast(dimension)) catch return error.InvalidArtifact;
            }
            if (slot.element_count != elements) return error.InvalidArtifact;
            if (slot.contiguous) {
                const size = std.math.mul(u64, elements, slot.dtype.sizeOf()) catch return error.InvalidArtifact;
                if (slot.byte_size != size) return error.InvalidArtifact;
            }
        }
        if (slot.constant_payload.len != 0 and (!slot.role.constant or slot.constant_payload.len != slot.byte_size)) return error.InvalidArtifact;
    }
    for (plan.input_slot_ids) |id| if (id >= plan.slots.len or !plan.slots[id].role.input) return error.InvalidArtifact;
    for (plan.output_slot_ids) |id| if (id >= plan.slots.len) return error.InvalidArtifact;
    for (plan.kernels.items) |kernel| {
        if (kernel.output_slot_id >= plan.slots.len) return error.InvalidArtifact;
        for (kernel.input_slot_ids) |id| if (id >= plan.slots.len) return error.InvalidArtifact;
        if (kernel.artifact.backend != plan.backend_kind or kernel.artifact.format != plan.format or kernel.compile.format != plan.format) return error.InvalidArtifact;
        if (kernel.compile.argument_count != kernel.artifact.argument_count or kernel.artifact.scalar_argument_count > kernel.artifact.argument_count) return error.InvalidArtifact;
        if (!std.mem.eql(u8, kernel.compile.entry_name, kernel.artifact.entry_name)) return error.InvalidArtifact;
        if (kernel.runtime_scalar_defaults.len > kernel.runtime_scalar_argument_count) return error.InvalidArtifact;
        if (kernel.launch_resources.candidate_count > kernel.launch_resources.candidates.len) return error.InvalidArtifact;
        if (kernel.launch_identity) |identity| try identity.require(kernel.kernel_id, kernel.work_item_id);
        for (kernel.control_inputs) |input| if (input.value >= plan.slots.len) return error.InvalidArtifact;
        for (kernel.control_arguments) |argument| if (argument.argument_index >= kernel.artifact.argument_count) return error.InvalidArtifact;
        if (kernel.control_arguments.len != 0) {
            var abi = try control.OwnedAbi.init(allocator, kernel.control_arguments);
            defer abi.deinit();
        }
    }
}

const Budget = struct {
    format: u32 = version,
    allocator: std.mem.Allocator,
    limits: Limits,
    allocated: usize = 0,
    payload: usize = 0,

    fn alloc(self: *Budget, comptime T: type, count: usize) ![]T {
        const size = std.math.mul(usize, @sizeOf(T), count) catch return error.LimitExceeded;
        const total = std.math.add(usize, self.allocated, size) catch return error.LimitExceeded;
        if (total > self.limits.allocation_bytes) return error.LimitExceeded;
        self.allocated = total;
        return self.allocator.alloc(T, count);
    }
};

fn writeValue(format: u32, writer: *Writer, value: anytype) anyerror!void {
    const T = @TypeOf(value);
    if (T == Carry and format == direct_version) {
        if (value.needsView()) return error.UnsupportedVersion;
        return writeValue(format, writer, DirectCarry{
            .initial = value.initial,
            .input_value = value.input_value,
            .output_value = value.output_value,
            .result_value = value.result_value,
            .produced = value.forwarded == null,
        });
    }
    if (T == gpu.KernelArtifact) {
        const payload: @FieldType(ArtifactRecord, "payload") = switch (value.payload) {
            .none => .none,
            .bytes => |data| .{ .bytes = data },
            .words_u32 => |data| .{ .words_u32 = data },
            .text => |data| .{ .text = data },
            .external => return error.UnsupportedRuntimeObject,
        };
        return writeValue(format, writer, ArtifactRecord{
            .descriptor = .{
                .backend = value.backend,
                .format = value.format,
                .entry_name = value.entry_name,
                .argument_count = value.argument_count,
                .scalar_argument_count = value.scalar_argument_count,
                .diagnostic_id = value.diagnostic_id,
                .interface = value.interface,
            },
            .payload = payload,
        });
    }
    switch (@typeInfo(T)) {
        .void => {},
        .bool => try writer.writeBool(value),
        .int => |info| if (info.signedness == .signed) {
            try writer.writeInt(i64, @intCast(value));
        } else try writer.writeInt(u64, @intCast(value)),
        .float => |info| try writer.writeInt(@Int(.unsigned, info.bits), @bitCast(value)),
        .@"enum" => try writer.writeInt(u32, @intCast(@backingInt(value))),
        .optional => {
            try writer.writeBool(value != null);
            if (value) |present| try writeValue(format, writer, present);
        },
        .array => for (value) |item| try writeValue(format, writer, item),
        .pointer => |info| {
            if (info.size != .slice or info.sentinel_ptr != null) @compileError("Nonportable pointer");
            if (info.child == u8) return writer.writeBlob(value);
            try writer.writeCount(value.len);
            for (value) |item| try writeValue(format, writer, item);
        },
        .@"struct" => |info| inline for (info.field_names) |name| try writeValue(format, writer, @field(value, name)),
        .@"union" => |info| {
            const tag = std.meta.activeTag(value);
            try writer.writeInt(u32, @intCast(@backingInt(tag)));
            inline for (info.field_names) |name| {
                if (std.mem.eql(u8, name, @tagName(tag))) try writeValue(format, writer, @field(value, name));
            }
        },
        else => @compileError("Unsupported portable field " ++ @typeName(T)),
    }
}

fn readValue(comptime T: type, reader: *Reader, budget: *Budget) anyerror!T {
    if (T == Carry and budget.format == direct_version) {
        const direct = try readValue(DirectCarry, reader, budget);
        var carry = Carry{
            .initial = direct.initial,
            .input_value = direct.input_value,
            .output_value = direct.output_value,
            .result_value = direct.result_value,
        };
        if (!direct.produced) carry.forwarded = carry.directView();
        return carry;
    }
    if (T == gpu.KernelArtifact) {
        const value = try readValue(ArtifactRecord, reader, budget);
        return .{
            .allocator = budget.allocator,
            .backend = value.descriptor.backend,
            .format = value.descriptor.format,
            .entry_name = value.descriptor.entry_name,
            .argument_count = value.descriptor.argument_count,
            .scalar_argument_count = value.descriptor.scalar_argument_count,
            .diagnostic_id = value.descriptor.diagnostic_id,
            .interface = value.descriptor.interface,
            .payload = switch (value.payload) {
                .none => .none,
                .bytes => |data| .{ .bytes = data },
                .words_u32 => |data| .{ .words_u32 = data },
                .text => |data| .{ .text = data },
            },
        };
    }
    switch (@typeInfo(T)) {
        .void => return {},
        .bool => return reader.readBool(),
        .int => |info| return std.math.cast(T, if (info.signedness == .signed) try reader.readInt(i64) else try reader.readInt(u64)) orelse error.InvalidValue,
        .float => |info| return @bitCast(try reader.readInt(@Int(.unsigned, info.bits))),
        .@"enum" => return std.enums.fromInt(T, try reader.readInt(u32)) orelse error.InvalidTag,
        .optional => |info| return if (try reader.readBool()) try readValue(info.child, reader, budget) else null,
        .array => |info| {
            var value: T = undefined;
            for (&value) |*item| item.* = try readValue(info.child, reader, budget);
            return value;
        },
        .pointer => |info| {
            if (info.size != .slice or info.sentinel_ptr != null) @compileError("Nonportable pointer");
            if (info.child == u8) {
                const bytes = try reader.readBlob();
                budget.payload = std.math.add(usize, budget.payload, bytes.len) catch return error.LimitExceeded;
                if (budget.payload > budget.limits.payload_bytes) return error.LimitExceeded;
                const value = try budget.alloc(u8, bytes.len);
                @memcpy(value, bytes);
                return value;
            }
            const count = try reader.readCount();
            if (count > budget.limits.collection_entries or reader.total_entries > budget.limits.total_entries) return error.LimitExceeded;
            if (info.child == u32) {
                const size = std.math.mul(usize, count, 4) catch return error.LimitExceeded;
                budget.payload = std.math.add(usize, budget.payload, size) catch return error.LimitExceeded;
                if (budget.payload > budget.limits.payload_bytes) return error.LimitExceeded;
            }
            const value = try budget.alloc(info.child, count);
            for (value) |*item| item.* = try readValue(info.child, reader, budget);
            return value;
        },
        .@"struct" => |info| {
            var value: T = undefined;
            inline for (info.field_names, info.field_types) |name, Field| @field(value, name) = try readValue(Field, reader, budget);
            return value;
        },
        .@"union" => |info| {
            const tag = std.enums.fromInt(info.tag_type.?, try reader.readInt(u32)) orelse return error.InvalidTag;
            inline for (info.field_names, info.field_types) |name, Field| {
                if (std.mem.eql(u8, name, @tagName(tag))) return @unionInit(T, name, try readValue(Field, reader, budget));
            }
            return error.InvalidTag;
        },
        else => @compileError("Unsupported portable field " ++ @typeName(T)),
    }
}
