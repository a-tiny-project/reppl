const std = @import("std");

const Sha256 = std.crypto.hash.sha2.Sha256;

pub const input_bound_version: u16 = 2;
pub const inputs_max_v1: usize = 16;
pub const inputs_max: usize = 48;
pub const type_selectors_max: usize = 16;
pub const nodes_max: usize = 64;
pub const assertions_max: usize = 8;
pub const field_path_depth_max: usize = 8;
pub const symbol_bytes_max: usize = 64;
pub const field_path_bytes_max: usize = 256;
pub const digest_bytes: usize = Sha256.digest_length;
pub const digest_domain = "tiny.alloc.capacity-spec/v3";

pub const Measure = enum {
    reserved,
    committed,
    live,
    retained,
};

pub const Relation = enum {
    upper_bound,
    exact,
};

pub const Scope = enum {
    closure_total,
};

pub const SemanticType = type;

pub const LeafClass = enum {
    unsigned_integer,
    signed_integer,
    collection,
    byte_collection,
};

pub const BoundedFieldOrdinalPath = struct {
    ordinals: [field_path_depth_max]u16 = @splat(0),
    len: u8,
    diagnostic: []const u8,
};

pub const FieldPath = BoundedFieldOrdinalPath;

pub const Input = struct {
    id: []const u8,
    limits_type: SemanticType,
    field_path: BoundedFieldOrdinalPath,
    leaf_class: LeafClass = .unsigned_integer,
};

pub const InputView = struct {
    id: []const u8,
    field_path: BoundedFieldOrdinalPath,
    leaf_class: LeafClass = .unsigned_integer,
};

pub const TypeSelector = struct {
    id: []const u8,
    selected_type: SemanticType,
    byte_size: u64,
    byte_alignment: u64,
};

pub const TypeSelectorView = struct {
    id: []const u8,
};

pub const Coefficient = union(enum) {
    literal: u64,
    unsigned_comptime_parameter: u16,
    size_of_type_parameter: u16,
    size_of_concrete_type: u16,
};

pub const Pair = struct {
    left: u16,
    right: u16,
};

pub const Scale = struct {
    node: u16,
    coefficient: Coefficient,
};

pub const Alignment = union(enum) {
    literal: u64,
    concrete_type: u16,
};

pub const Align = struct {
    node: u16,
    alignment: Alignment,
};

pub const Comparison = enum {
    equal,
    not_equal,
    less_than,
    less_or_equal,
    greater_than,
    greater_or_equal,
};

pub const Predicate = struct {
    comparison: Comparison,
    left: u16,
    right: u16,
};

pub const Conditional = struct {
    predicate: Predicate,
    when_true: u16,
    when_false: u16,
};

pub const ByteCount = struct {
    input: u16,
    byte: u8,
};

pub const CollectionProjection = union(enum) {
    length: u16,
    byte_count: ByteCount,
};

pub const Node = union(enum) {
    constant: u64,
    input: u16,
    add: Pair,
    maximum: Pair,
    scale: Scale,
    product: Pair,
    alignment: Align,
    ceiling_division: Pair,
    conditional: Conditional,
    next_power_of_two: u16,
    collection: CollectionProjection,
};

pub const Assertion = struct {
    scope: Scope,
    measure: Measure,
    relation: Relation,
    expression: u16,
};

pub const Spec = struct {
    inputs: []const Input,
    nodes: []const Node,
    assertions: []const Assertion,
    type_selectors: []const TypeSelector = &.{},
};

pub const View = struct {
    inputs: []const InputView,
    nodes: []const Node,
    assertions: []const Assertion,
    type_selectors: []const TypeSelectorView = &.{},
};

pub const Violation = enum {
    limits_type_mismatch,
    input_overflow,
    input_id_invalid,
    input_id_duplicate,
    input_field_path_invalid,
    type_selector_overflow,
    type_selector_id_invalid,
    type_selector_id_duplicate,
    type_selector_fact_invalid,
    nodes_missing,
    node_overflow,
    node_outside_fragment,
    assertions_missing,
    assertion_overflow,
    assertion_expression_invalid,
};

pub fn bindInput(
    comptime Limits: type,
    comptime id: []const u8,
    comptime field_path: []const u8,
) Input {
    @setEvalBranchQuota(10_000);
    if (comptime !symbolValid(id)) {
        @compileError("invalid capacity input id: " ++ id);
    }
    if (comptime !pathTextValid(field_path)) {
        @compileError("invalid Limits field path: " ++ field_path);
    }
    const resolved = resolveInput(Limits, field_path);
    return .{
        .id = id,
        .limits_type = Limits,
        .field_path = resolved.field_path,
        .leaf_class = resolved.leaf_class,
    };
}

pub fn bindType(comptime T: type, comptime id: []const u8) TypeSelector {
    if (comptime !symbolValid(id)) {
        @compileError("invalid capacity type selector id: " ++ id);
    }
    return .{
        .id = id,
        .selected_type = T,
        .byte_size = @sizeOf(T),
        .byte_alignment = @alignOf(T),
    };
}

/// Compile-time converter from a typed specification to a type-erased view:
/// `view` is public within `spec.zig` but is not re-exported from the package
/// root. It transforms a compile-time `Spec` into a `View` by constructing
/// compile-time arrays of `InputView` and `TypeSelectorView` that remain valid
/// after the function returns. The conversion preserves node and assertion
/// slices while stripping compile-time types and numeric size facts, without
/// validating the input specification.
pub fn view(comptime value: Spec) View {
    const inputs = comptime inputViews(value.inputs);
    const type_selectors = comptime typeSelectorViews(value.type_selectors);
    return .{
        .inputs = &inputs,
        .nodes = value.nodes,
        .assertions = value.assertions,
        .type_selectors = &type_selectors,
    };
}

fn inputViews(comptime inputs: []const Input) [inputs.len]InputView {
    var result: [inputs.len]InputView = undefined;
    inline for (inputs, 0..) |input, index| {
        result[index] = .{
            .id = input.id,
            .field_path = input.field_path,
            .leaf_class = input.leaf_class,
        };
    }
    return result;
}

fn typeSelectorViews(
    comptime values: []const TypeSelector,
) [values.len]TypeSelectorView {
    var result: [values.len]TypeSelectorView = undefined;
    inline for (values, 0..) |value, index| {
        result[index] = .{ .id = value.id };
    }
    return result;
}

/// Compile-time validator for typed capacity specifications: `validate` is
/// public within `spec.zig` but is not exported from the package root. It
/// accepts a compile-time `Limits` type and a `Spec`, returning the first
/// encountered `Violation` or null when valid. The function verifies that every
/// input references the exact `Limits` type and that traversing its ordinals
/// matches the declared leaf classification, then confirms that type selector
/// sizes and alignments match their respective types with non-zero power-of-two
/// alignment before delegating to `validateView`. It does not execute
/// expressions or record claim metadata.
pub fn validate(comptime Limits: type, comptime value: Spec) ?Violation {
    inline for (value.inputs) |input| {
        if (input.limits_type != Limits) return .limits_type_mismatch;
        if (fieldPathClass(Limits, input.field_path) != input.leaf_class) {
            return .input_field_path_invalid;
        }
    }
    inline for (value.type_selectors) |selector| {
        if (selector.byte_size != @sizeOf(selector.selected_type) or
            selector.byte_alignment != @alignOf(selector.selected_type) or
            selector.byte_alignment == 0 or
            !std.math.isPowerOfTwo(selector.byte_alignment))
        {
            return .type_selector_fact_invalid;
        }
    }
    return validateView(view(value));
}

pub fn validateView(value: View) ?Violation {
    if (value.inputs.len > inputs_max) return .input_overflow;
    for (value.inputs, 0..) |input, index| {
        if (!symbolValid(input.id)) return .input_id_invalid;
        if (!fieldPathShapeValid(input.field_path)) {
            return .input_field_path_invalid;
        }
        for (value.inputs[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.id, input.id)) {
                return .input_id_duplicate;
            }
        }
    }
    if (value.type_selectors.len > type_selectors_max) {
        return .type_selector_overflow;
    }
    for (value.type_selectors, 0..) |selector, index| {
        if (!symbolValid(selector.id)) return .type_selector_id_invalid;
        for (value.type_selectors[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.id, selector.id)) {
                return .type_selector_id_duplicate;
            }
        }
    }
    if (value.nodes.len == 0) return .nodes_missing;
    if (value.nodes.len > nodes_max) return .node_overflow;
    for (value.nodes, 0..) |node, index| {
        if (!nodeValid(node, index, value.inputs, value.type_selectors.len)) {
            return .node_outside_fragment;
        }
    }
    if (value.assertions.len == 0) return .assertions_missing;
    if (value.assertions.len > assertions_max) return .assertion_overflow;
    for (value.assertions) |assertion| {
        if (assertion.expression >= value.nodes.len) {
            return .assertion_expression_invalid;
        }
    }
    return null;
}

pub fn digest(value: View) [digest_bytes]u8 {
    var builder = DigestBuilder.init();
    builder.addCount("inputs", value.inputs.len);
    for (value.inputs) |input| addInput(&builder, input);
    builder.addCount("type_selectors", value.type_selectors.len);
    for (value.type_selectors) |selector| {
        builder.addBytes("type_selector", selector.id);
    }
    builder.addCount("nodes", value.nodes.len);
    for (value.nodes) |node| addNode(&builder, node);
    builder.addCount("assertions", value.assertions.len);
    for (value.assertions) |assertion| addAssertion(&builder, assertion);
    return builder.finish();
}

const ResolvedInput = struct {
    field_path: FieldPath,
    leaf_class: LeafClass,
};

fn resolveInput(
    comptime Limits: type,
    comptime field_path: []const u8,
) ResolvedInput {
    return comptime result: {
        var path = BoundedFieldOrdinalPath{
            .len = 0,
            .diagnostic = field_path,
        };
        var current = Limits;
        var components = std.mem.splitScalar(u8, field_path, '.');
        while (components.next()) |component| {
            if (path.len == field_path_depth_max) {
                @compileError(
                    "Limits field path exceeds its depth bound: " ++ field_path,
                );
            }
            const resolved = resolveField(current, component) orelse {
                @compileError("invalid Limits field path: " ++ field_path);
            };
            path.ordinals[path.len] = resolved.ordinal;
            path.len += 1;
            current = resolved.field_type;
        }
        const leaf_class = classifyLeaf(current) orelse {
            @compileError(
                "Limits field path has an unsupported leaf: " ++ field_path,
            );
        };
        break :result .{ .field_path = path, .leaf_class = leaf_class };
    };
}

const ResolvedField = struct {
    ordinal: u16,
    field_type: type,
};

fn resolveField(comptime Container: type, comptime name: []const u8) ?ResolvedField {
    const info = @typeInfo(Container);
    if (info != .@"struct") return null;
    inline for (
        info.@"struct".field_names,
        info.@"struct".field_types,
        0..,
    ) |field_name, field_type, index| {
        if (std.mem.eql(u8, field_name, name)) {
            if (index > std.math.maxInt(u16)) return null;
            return .{ .ordinal = @intCast(index), .field_type = field_type };
        }
    }
    return null;
}

fn fieldPathClass(
    comptime Limits: type,
    comptime path: BoundedFieldOrdinalPath,
) ?LeafClass {
    if (!pathTextValid(path.diagnostic)) return null;
    if (path.len == 0 or path.len > field_path_depth_max) return null;
    inline for (path.ordinals[path.len..]) |ordinal| {
        if (ordinal != 0) return null;
    }
    comptime var current = Limits;
    inline for (path.ordinals[0..path.len]) |ordinal| {
        const info = @typeInfo(current);
        if (info != .@"struct") return null;
        if (ordinal >= info.@"struct".field_types.len) return null;
        current = info.@"struct".field_types[ordinal];
    }
    return classifyLeaf(current);
}

fn fieldPathShapeValid(path: BoundedFieldOrdinalPath) bool {
    if (!pathTextValid(path.diagnostic)) return false;
    if (path.len == 0 or path.len > field_path_depth_max) return false;
    for (path.ordinals[path.len..]) |ordinal| {
        if (ordinal != 0) return false;
    }
    return true;
}

fn nodeValid(
    node: Node,
    index: usize,
    inputs: []const InputView,
    type_selector_count: usize,
) bool {
    return switch (node) {
        .constant => true,
        .input => |input| input < inputs.len and
            inputs[input].leaf_class != .collection and
            inputs[input].leaf_class != .byte_collection,
        .add => |pair| priorPair(pair, index),
        .maximum => |pair| priorPair(pair, index),
        .scale => |scale| scale.node < index and
            coefficientValid(scale.coefficient, type_selector_count),
        .product => |pair| priorPair(pair, index),
        .alignment => |aligned| aligned.node < index and
            alignmentValid(aligned.alignment, type_selector_count),
        .ceiling_division => |pair| priorPair(pair, index),
        .conditional => |conditional| conditionalValid(conditional, index),
        .next_power_of_two => |value| value < index,
        .collection => |projection| collectionValid(projection, inputs),
    };
}

fn collectionValid(
    projection: CollectionProjection,
    inputs: []const InputView,
) bool {
    return switch (projection) {
        .length => |input| input < inputs.len and switch (inputs[input].leaf_class) {
            .collection, .byte_collection => true,
            .unsigned_integer, .signed_integer => false,
        },
        .byte_count => |count| count.input < inputs.len and
            inputs[count.input].leaf_class == .byte_collection,
    };
}

fn coefficientValid(value: Coefficient, type_selector_count: usize) bool {
    return switch (value) {
        .size_of_concrete_type => |selector| selector < type_selector_count,
        else => true,
    };
}

fn alignmentValid(value: Alignment, type_selector_count: usize) bool {
    return switch (value) {
        .literal => |alignment| alignment != 0 and
            std.math.isPowerOfTwo(alignment),
        .concrete_type => |selector| selector < type_selector_count,
    };
}

fn conditionalValid(value: Conditional, index: usize) bool {
    return value.predicate.left < index and value.predicate.right < index and
        value.when_true < index and value.when_false < index;
}

fn priorPair(pair: Pair, index: usize) bool {
    return pair.left < index and pair.right < index;
}

fn classifyLeaf(comptime T: type) ?LeafClass {
    return switch (@typeInfo(T)) {
        .int => |integer| if (integer.bits > 64) null else switch (integer.signedness) {
            .unsigned => .unsigned_integer,
            .signed => .signed_integer,
        },
        .pointer => |pointer| if (pointer.size == .slice)
            if (pointer.child == u8) .byte_collection else .collection
        else
            null,
        else => null,
    };
}

fn symbolValid(value: []const u8) bool {
    if (value.len == 0 or value.len > symbol_bytes_max) return false;
    if (value[0] < 'a' or value[0] > 'z') return false;
    for (value[1..]) |byte| {
        const lower = byte >= 'a' and byte <= 'z';
        const digit = byte >= '0' and byte <= '9';
        if (!lower and !digit and byte != '_') return false;
    }
    return true;
}

fn pathTextValid(value: []const u8) bool {
    if (value.len == 0 or value.len > field_path_bytes_max) return false;
    if (value[0] == '.' or value[value.len - 1] == '.') return false;
    var component_bytes: usize = 0;
    for (value) |byte| {
        if (byte == '.') {
            if (component_bytes == 0) return false;
            component_bytes = 0;
            continue;
        }
        const alpha = std.ascii.isAlphabetic(byte);
        if (!alpha and !std.ascii.isDigit(byte) and byte != '_') return false;
        component_bytes += 1;
    }
    return component_bytes != 0;
}

const DigestBuilder = struct {
    state: Sha256,

    fn init() DigestBuilder {
        var result = DigestBuilder{ .state = Sha256.init(.{}) };
        result.addFramed(digest_domain);
        return result;
    }

    fn addBytes(self: *DigestBuilder, name: []const u8, value: []const u8) void {
        self.addFramed(name);
        self.addFramed(value);
    }

    fn addEnum(self: *DigestBuilder, name: []const u8, value: anytype) void {
        self.addBytes(name, @tagName(value));
    }

    fn addCount(self: *DigestBuilder, name: []const u8, value: usize) void {
        self.addFramed(name);
        self.addU64(value);
    }

    fn addU64(self: *DigestBuilder, value: u64) void {
        var encoded: [8]u8 = undefined;
        std.mem.writeInt(u64, &encoded, value, .little);
        self.addFramed(&encoded);
    }

    fn finish(self: *DigestBuilder) [digest_bytes]u8 {
        var result: [digest_bytes]u8 = undefined;
        self.state.final(&result);
        return result;
    }

    fn addFramed(self: *DigestBuilder, value: []const u8) void {
        var length: [8]u8 = undefined;
        std.mem.writeInt(u64, &length, value.len, .little);
        self.state.update(&length);
        self.state.update(value);
    }
};

fn addInput(builder: *DigestBuilder, input: InputView) void {
    builder.addBytes("input_id", input.id);
    builder.addEnum("input_leaf_class", input.leaf_class);
    builder.addCount("field_path", input.field_path.len);
    for (input.field_path.ordinals[0..input.field_path.len]) |ordinal| {
        builder.addU64(ordinal);
    }
}

fn addNode(builder: *DigestBuilder, node: Node) void {
    builder.addEnum("node", node);
    switch (node) {
        .constant => |value| builder.addU64(value),
        .input => |value| builder.addU64(value),
        .add => |pair| addPair(builder, pair),
        .maximum => |pair| addPair(builder, pair),
        .scale => |scale| {
            builder.addU64(scale.node);
            builder.addEnum("coefficient", scale.coefficient);
            switch (scale.coefficient) {
                inline else => |value| builder.addU64(value),
            }
        },
        .product => |pair| addPair(builder, pair),
        .alignment => |aligned| {
            builder.addU64(aligned.node);
            builder.addEnum("alignment", aligned.alignment);
            switch (aligned.alignment) {
                inline else => |value| builder.addU64(value),
            }
        },
        .ceiling_division => |pair| addPair(builder, pair),
        .conditional => |conditional| {
            builder.addEnum("comparison", conditional.predicate.comparison);
            builder.addU64(conditional.predicate.left);
            builder.addU64(conditional.predicate.right);
            builder.addU64(conditional.when_true);
            builder.addU64(conditional.when_false);
        },
        .next_power_of_two => |value| builder.addU64(value),
        .collection => |projection| {
            builder.addEnum("collection_projection", projection);
            switch (projection) {
                .length => |input| builder.addU64(input),
                .byte_count => |count| {
                    builder.addU64(count.input);
                    builder.addU64(count.byte);
                },
            }
        },
    }
}

fn addPair(builder: *DigestBuilder, pair: Pair) void {
    builder.addU64(pair.left);
    builder.addU64(pair.right);
}

fn addAssertion(builder: *DigestBuilder, assertion: Assertion) void {
    builder.addEnum("scope", assertion.scope);
    builder.addEnum("measure", assertion.measure);
    builder.addEnum("relation", assertion.relation);
    builder.addU64(assertion.expression);
}

const ViewLifetimeFixture = struct {
    const Limits = struct { count: u16, bytes: u32 };
    const value: Spec = .{
        .inputs = &.{
            bindInput(Limits, "count", "count"),
            bindInput(Limits, "bytes", "bytes"),
        },
        .type_selectors = &.{bindType(u64, "word")},
        .nodes = &.{
            .{ .input = 0 },
            .{ .input = 1 },
            .{ .add = .{ .left = 0, .right = 1 } },
            .{ .scale = .{ .node = 2, .coefficient = .{ .size_of_concrete_type = 0 } } },
        },
        .assertions = &.{.{
            .scope = .closure_total,
            .measure = .retained,
            .relation = .exact,
            .expression = 3,
        }},
    };

    noinline fn returned() View {
        return view(value);
    }

    noinline fn reuseStack() void {
        var bytes: [4096]u8 = @splat(0xa5);
        std.mem.doNotOptimizeAway(&bytes);
    }
};
