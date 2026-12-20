const std = @import("std");
const observer = @import("observer");
const owner = @import("owner.zig");
const spec = @import("spec.zig");

const OwnerShape = owner.OwnerShape;
const Sha256 = std.crypto.hash.sha2.Sha256;

pub const covered_max: usize = 16;
pub const excluded_max: usize = 16;
pub const dependencies_max: usize = 8;
pub const obligations_max: usize = 24;
pub const text_bytes_max: usize = 512;
pub const id_bytes_max: usize = 64;
pub const local_id_bytes_max: usize = 64;
pub const digest_bytes: usize = Sha256.digest_length;
pub const digest_domain = "tiny.alloc.claim-declaration/v2";

pub const Kind = enum {
    startup_static,
    phase_static,
};

pub const LimitSource = enum {
    caller,
    application_default,
};

pub const StorageLifetime = enum {
    initialization,
    steady,
    transferred,
};

pub const OverloadKind = enum {
    reject_before_seal,
    reject_before_mutation,
    replace,
    drop,
    terminal,
    not_applicable,
};

pub const RiskStatus = enum {
    witnessed,
    excluded,
    open,
};

pub const CoveredStorage = struct {
    id: []const u8,
    lifetime: StorageLifetime,
    detail: []const u8,
};

pub const Storage = struct {
    covered: []const CoveredStorage,
    excluded: []const []const u8,
};

pub const Overload = struct {
    kind: OverloadKind,
    detail: []const u8,
};

pub const Risk = struct {
    status: RiskStatus,
    detail: []const u8,
};

pub const Risks = struct {
    transitive: Risk,
    foreign: Risk,
};

pub const Work = struct {
    equation: []const u8,
};

pub const ObligationRole = enum {
    capacity_model,
    acquisition,
    initialization_failure,
    overload,
    seal,
    teardown,
    work_bound,
    transitive_risk,
    foreign_risk,
    integration,
    custom,
};

pub const Obligation = struct {
    key: []const u8,
    role: ObligationRole,
};

pub const WitnessAnnotation = struct {
    claim_id: []const u8,
    obligation_key: []const u8,
    role: ObligationRole,
};

pub const SourceEnvelope = struct {
    id: []const u8,
    kind: Kind,
    limit_source: LimitSource,
    storage: Storage,
    capacity: spec.Spec,
    overload: Overload,
    risks: Risks,
    work: ?Work = null,
    dependencies: []const []const u8 = &.{},
    obligations: []const Obligation,
    stack_budget: ?u64 = null,
    demand_budget: ?u64 = null,
};

pub const EnvelopeView = struct {
    id: []const u8,
    kind: Kind,
    limit_source: LimitSource,
    storage: Storage,
    capacity: spec.View,
    overload: Overload,
    risks: Risks,
    work: ?Work = null,
    dependencies: []const []const u8 = &.{},
    obligations: []const Obligation,
    stack_budget: ?u64 = null,
    demand_budget: ?u64 = null,
};

pub const PremiseClass = enum {
    theorem_domain,
    checked_semantic_fact,
    checked_path_fact,
    certified_summary,
    trusted_user,
    trusted_extern,
    trusted_environment,
};

pub const ObligationSelector = struct {
    key: []const u8,
};

pub const ClaimSelector = struct {
    id: []const u8,
};

pub const TrustDeclarationSelector = struct {
    id: []const u8,
};

pub const PremiseAuthority = union(enum) {
    checker,
    theorem: ObligationSelector,
    certified_claim: ClaimSelector,
    trusted: TrustDeclarationSelector,
};

pub const Premise = struct {
    class: PremiseClass,
    authority: PremiseAuthority,
};

pub const PhaseBinding = struct {
    family: ?type = null,
    premise: ?Premise = null,
};

pub const Bindings = struct {
    owner: ?type = null,
    default_limits: ?type = null,
    seal: ?PhaseBinding = null,
    teardown: ?PhaseBinding = null,
    source: ?type = null,
};

pub const Declaration = struct {
    source: SourceEnvelope,
    bindings: Bindings,
};

pub const Violation = enum {
    id_format,
    storage_covered_missing,
    storage_covered_overflow,
    storage_region_id_invalid,
    storage_region_duplicate,
    storage_detail_invalid,
    storage_excluded_missing,
    storage_excluded_overflow,
    storage_excluded_invalid,
    capacity_limits_mismatch,
    capacity_field_path_invalid,
    capacity_type_selector_invalid,
    capacity_node_outside_fragment,
    capacity_assertion_invalid,
    overload_detail_invalid,
    overload_shape_incompatible,
    risk_detail_invalid,
    risk_obligation_missing,
    work_missing,
    work_equation_invalid,
    work_obligation_missing,
    dependencies_overflow,
    dependency_format,
    dependency_duplicate,
    dependency_self,
    obligations_missing,
    obligations_overflow,
    obligation_key_invalid,
    obligation_key_duplicate,
    capacity_model_obligation_missing,
    overload_obligation_missing,
    owner_binding_missing,
    owner_binding_mismatch,
    default_limits_binding_missing,
    default_limits_binding_unexpected,
    default_limits_binding_invalid,
    seal_binding_missing,
    teardown_binding_missing,
    seam_family_missing,
    seam_family_invalid,
    premise_missing,
    premise_authority_mismatch,
    premise_selector_invalid,
    premise_obligation_unknown,
};

pub fn selector(comptime value: anytype) type {
    return struct {
        pub const declaration = value;
    };
}

/// sourceView is an internal implementation function in declaration.zig that
/// converts a compile-time SourceEnvelope into an EnvelopeView, and it is not
/// exported from root.zig. It converts the typed capacity specification into a
/// SpecView using spec.view, transforming typed inputs and type selectors into
/// stable compile-time views while omitting semantic limit types and selected
/// type facts. Other source slices and metadata fields are transferred directly
/// into the view. The function performs no validation on the converted
/// envelope.
pub fn sourceView(comptime value: SourceEnvelope) EnvelopeView {
    return .{
        .id = value.id,
        .kind = value.kind,
        .limit_source = value.limit_source,
        .storage = value.storage,
        .capacity = spec.view(value.capacity),
        .overload = value.overload,
        .risks = value.risks,
        .work = value.work,
        .dependencies = value.dependencies,
        .obligations = value.obligations,
        .stack_budget = value.stack_budget,
        .demand_budget = value.demand_budget,
    };
}

/// envelopeDigest hashes the content of an EnvelopeView using SHA-256 under the
/// domain tiny.alloc.claim-declaration/v2, and is exported from root.zig as
/// declarationSourceEnvelopeDigest. The digest builder length-frames every
/// field and ordered list element, incorporating storage details, the capacity
/// specification digest, overload policy, risks, optional work equations,
/// dependencies, and obligations. Because the view contains no bindings, all
/// typed bindings and premises are excluded from the digest. The function
/// performs no validation or formal proof, requiring callers to provide a valid
/// bounded view.
pub fn envelopeDigest(value: EnvelopeView) [digest_bytes]u8 {
    var builder = DigestBuilder.init();
    builder.addBytes("id", value.id);
    builder.addEnum("kind", value.kind);
    builder.addEnum("limit_source", value.limit_source);
    addStorage(&builder, value.storage);
    builder.addDigest("capacity", spec.digest(value.capacity));
    addOverload(&builder, value.overload);
    addRisk(&builder, "transitive", value.risks.transitive);
    addRisk(&builder, "foreign", value.risks.foreign);
    addWork(&builder, value.work);
    addTextList(&builder, "dependencies", value.dependencies);
    addObligations(&builder, value.obligations);
    if (value.stack_budget) |budget| {
        builder.addFramed("stack_budget");
        builder.addU64(budget);
    }
    if (value.demand_budget) |budget| {
        builder.addFramed("demand_budget");
        builder.addU64(budget);
    }
    return builder.finish();
}

pub fn declarationEnvelopeDigest(comptime value: Declaration) [digest_bytes]u8 {
    return envelopeDigest(sourceView(value.source));
}

/// validate evaluates a compile-time Declaration against an Owner type and an
/// OwnerShape, returning the first detected Violation or null if validation
/// passes, and is exported from root.zig as validateDeclaration. It checks
/// identifier syntax, storage limits, the typed capacity specification against
/// Owner.Limits, overload compatibility and detail text, risks, work equations,
/// dependencies, obligations, and bindings. The function does not run the owner
/// shape validator or record observer claims. Returning null
/// indicates only that the declaration metadata is valid. The Owner type must
/// define a Limits type compatible with the capacity specification, and the
/// function makes no promise of universal safety for arbitrary type
/// introspection.
pub fn validate(
    comptime Owner: type,
    comptime value: Declaration,
    comptime shape: OwnerShape,
) ?Violation {
    if (!identifierValid(value.source.id)) return .id_format;
    if (validateStorage(value.source.storage)) |violation| return violation;
    if (spec.validate(Owner.Limits, value.source.capacity)) |violation| {
        return capacityViolation(violation);
    }
    if (!textValid(value.source.overload.detail)) {
        return .overload_detail_invalid;
    }
    if (!overloadCompatible(value.source.overload.kind, shape)) {
        return .overload_shape_incompatible;
    }
    if (validateRisk(value.source.risks.transitive)) |violation| return violation;
    if (validateRisk(value.source.risks.foreign)) |violation| return violation;
    if (validateWork(value.source.work, shape)) |violation| return violation;
    if (validateDependencies(value.source)) |violation| return violation;
    if (validateObligations(value.source)) |violation| return violation;
    if (validateBindings(Owner, value)) |violation| return violation;
    return null;
}

pub fn require(
    comptime Owner: type,
    comptime value: Declaration,
    comptime shape: OwnerShape,
) void {
    @setEvalBranchQuota(1_000_000);
    if (comptime validate(Owner, value, shape)) |violation| {
        @compileError("invalid claim declaration: " ++ @tagName(violation));
    }
}

pub fn witness(
    comptime Owner: type,
    comptime obligation_key: []const u8,
) WitnessAnnotation {
    if (comptime !@hasDecl(Owner, "claim") or
        @TypeOf(Owner.claim) != Declaration)
    {
        @compileError("test obligation owner lacks a typed claim declaration");
    }
    const role = comptime obligationRole(
        Owner.claim.source.obligations,
        obligation_key,
    ) orelse @compileError("test obligation key is not declared by its owner");
    return .{
        .claim_id = Owner.claim.source.id,
        .obligation_key = obligation_key,
        .role = role,
    };
}

pub inline fn record(comptime annotation: WitnessAnnotation) void {
    comptime observer.witness(annotation);
}

pub fn validatePremise(
    comptime source: SourceEnvelope,
    comptime premise: Premise,
) ?Violation {
    if (!premiseAuthorityCompatible(premise)) {
        return .premise_authority_mismatch;
    }
    switch (premise.authority) {
        .checker => {},
        .theorem => |selected| {
            if (!localIdentifierValid(selected.key)) {
                return .premise_selector_invalid;
            }
            if (!obligationKnown(source.obligations, selected.key)) {
                return .premise_obligation_unknown;
            }
        },
        .certified_claim => |selected| {
            if (!identifierValid(selected.id)) {
                return .premise_selector_invalid;
            }
        },
        .trusted => |selected| {
            if (!identifierValid(selected.id)) {
                return .premise_selector_invalid;
            }
        },
    }
    return null;
}

pub fn declareWarmRetained(comptime id: []const u8, comptime Owner: type) void {
    requireCanonicalId(id);
    _ = Owner;
}

pub fn declareDynamicUnbounded(comptime id: []const u8, comptime Owner: type) void {
    requireCanonicalId(id);
    _ = Owner;
}

fn validateStorage(storage: Storage) ?Violation {
    if (storage.covered.len == 0) return .storage_covered_missing;
    if (storage.covered.len > covered_max) return .storage_covered_overflow;
    for (storage.covered, 0..) |region, index| {
        if (!localIdentifierValid(region.id)) return .storage_region_id_invalid;
        if (!textValid(region.detail)) return .storage_detail_invalid;
        for (storage.covered[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.id, region.id)) {
                return .storage_region_duplicate;
            }
        }
    }
    if (storage.excluded.len == 0) return .storage_excluded_missing;
    if (storage.excluded.len > excluded_max) return .storage_excluded_overflow;
    for (storage.excluded) |excluded| {
        if (!textValid(excluded)) return .storage_excluded_invalid;
    }
    return null;
}

fn obligationRole(
    comptime obligations: []const Obligation,
    comptime key: []const u8,
) ?ObligationRole {
    for (obligations) |obligation| {
        if (std.mem.eql(u8, obligation.key, key)) return obligation.role;
    }
    return null;
}

fn capacityViolation(violation: spec.Violation) Violation {
    return switch (violation) {
        .limits_type_mismatch => .capacity_limits_mismatch,
        .input_field_path_invalid => .capacity_field_path_invalid,
        .type_selector_overflow,
        .type_selector_id_invalid,
        .type_selector_id_duplicate,
        .type_selector_fact_invalid,
        => .capacity_type_selector_invalid,
        .node_outside_fragment => .capacity_node_outside_fragment,
        else => .capacity_assertion_invalid,
    };
}

fn validateRisk(risk: Risk) ?Violation {
    if (!textValid(risk.detail)) return .risk_detail_invalid;
    return null;
}

fn validateWork(work: ?Work, shape: OwnerShape) ?Violation {
    const value = work orelse {
        if (shape.storage_source == .caller_provisioned) return .work_missing;
        return null;
    };
    if (!textValid(value.equation)) return .work_equation_invalid;
    return null;
}

fn validateDependencies(source: SourceEnvelope) ?Violation {
    if (source.dependencies.len > dependencies_max) return .dependencies_overflow;
    for (source.dependencies, 0..) |dependency, index| {
        if (!identifierValid(dependency)) return .dependency_format;
        if (std.mem.eql(u8, dependency, source.id)) return .dependency_self;
        for (source.dependencies[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier, dependency)) return .dependency_duplicate;
        }
    }
    return null;
}

fn validateObligations(source: SourceEnvelope) ?Violation {
    if (source.obligations.len == 0) return .obligations_missing;
    if (source.obligations.len > obligations_max) return .obligations_overflow;
    for (source.obligations, 0..) |obligation, index| {
        if (!localIdentifierValid(obligation.key)) return .obligation_key_invalid;
        for (source.obligations[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.key, obligation.key)) {
                return .obligation_key_duplicate;
            }
        }
    }
    if (!obligationRoleKnown(source.obligations, .capacity_model)) {
        return .capacity_model_obligation_missing;
    }
    if (source.overload.kind != .not_applicable and
        !obligationRoleKnown(source.obligations, .overload))
    {
        return .overload_obligation_missing;
    }
    if (source.risks.transitive.status == .witnessed and
        !obligationRoleKnown(source.obligations, .transitive_risk))
    {
        return .risk_obligation_missing;
    }
    if (source.risks.foreign.status == .witnessed and
        !obligationRoleKnown(source.obligations, .foreign_risk))
    {
        return .risk_obligation_missing;
    }
    if (source.work != null and
        !obligationRoleKnown(source.obligations, .work_bound))
    {
        return .work_obligation_missing;
    }
    return null;
}

fn validateBindings(comptime Owner: type, comptime value: Declaration) ?Violation {
    const bindings = value.bindings;
    const bound_owner = bindings.owner orelse return .owner_binding_missing;
    if (bound_owner != Owner) return .owner_binding_mismatch;
    switch (value.source.limit_source) {
        .caller => if (bindings.default_limits != null) {
            return .default_limits_binding_unexpected;
        },
        .application_default => {
            const Selector = bindings.default_limits orelse {
                return .default_limits_binding_missing;
            };
            if (!selectorValid(Selector)) return .default_limits_binding_invalid;
        },
    }
    if (value.source.kind == .phase_static) {
        const seal = bindings.seal orelse return .seal_binding_missing;
        const teardown = bindings.teardown orelse return .teardown_binding_missing;
        if (validatePhaseBinding(value.source, seal)) |violation| return violation;
        if (validatePhaseBinding(value.source, teardown)) |violation| return violation;
    }
    return null;
}

fn validatePhaseBinding(
    comptime source: SourceEnvelope,
    comptime binding: PhaseBinding,
) ?Violation {
    const Family = binding.family orelse return .seam_family_missing;
    if (!selectorValid(Family)) return .seam_family_invalid;
    if (@typeInfo(@TypeOf(Family.declaration)) != .@"fn") {
        return .seam_family_invalid;
    }
    const premise = binding.premise orelse return .premise_missing;
    return validatePremise(source, premise);
}

fn selectorValid(comptime Selector: type) bool {
    return @typeInfo(Selector) == .@"struct" and
        @hasDecl(Selector, "declaration");
}

fn premiseAuthorityCompatible(premise: Premise) bool {
    return switch (premise.authority) {
        .checker => premise.class == .checked_semantic_fact or
            premise.class == .checked_path_fact,
        .theorem => premise.class == .theorem_domain,
        .certified_claim => premise.class == .certified_summary,
        .trusted => premise.class == .trusted_user or
            premise.class == .trusted_extern or
            premise.class == .trusted_environment,
    };
}

fn overloadCompatible(kind: OverloadKind, shape: OwnerShape) bool {
    return switch (shape.storage_source) {
        .allocator_backed => switch (shape.overload_shape) {
            .exact => kind == .reject_before_seal or kind == .not_applicable,
            .rejecting => switch (kind) {
                .reject_before_mutation, .replace, .drop, .terminal => true,
                else => false,
            },
        },
        .caller_provisioned => switch (shape.overload_shape) {
            .exact => kind == .reject_before_seal or kind == .not_applicable,
            .rejecting => kind == .reject_before_mutation,
        },
    };
}

fn obligationKnown(obligations: []const Obligation, key: []const u8) bool {
    for (obligations) |obligation| {
        if (std.mem.eql(u8, obligation.key, key)) return true;
    }
    return false;
}

fn obligationRoleKnown(
    obligations: []const Obligation,
    role: ObligationRole,
) bool {
    for (obligations) |obligation| {
        if (obligation.role == role) return true;
    }
    return false;
}

fn localIdentifierValid(value: []const u8) bool {
    if (value.len == 0 or value.len > local_id_bytes_max) return false;
    if (value[0] < 'a' or value[0] > 'z') return false;
    for (value[1..]) |byte| {
        const lower = byte >= 'a' and byte <= 'z';
        const digit = byte >= '0' and byte <= '9';
        if (!lower and !digit and byte != '_') return false;
    }
    return true;
}

pub fn identifierValid(id: []const u8) bool {
    if (id.len == 0 or id.len > id_bytes_max) return false;
    var segments: usize = 1;
    var segment_length: usize = 0;
    for (id) |byte| {
        if (byte == '.') {
            if (segment_length == 0) return false;
            segments += 1;
            segment_length = 0;
            continue;
        }
        const lower = byte >= 'a' and byte <= 'z';
        const digit = byte >= '0' and byte <= '9';
        if (!lower and !digit and byte != '_') return false;
        segment_length += 1;
    }
    return segment_length != 0 and segments >= 2;
}

fn textValid(value: []const u8) bool {
    if (value.len == 0 or value.len > text_bytes_max) return false;
    for (value) |byte| {
        if (byte == 0 or byte == '\n' or byte == '\r') return false;
    }
    return true;
}

fn requireCanonicalId(comptime id: []const u8) void {
    if (comptime !identifierValid(id)) {
        @compileError("invalid memory owner id: " ++ id);
    }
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

    fn addDigest(
        self: *DigestBuilder,
        name: []const u8,
        value: [digest_bytes]u8,
    ) void {
        self.addBytes(name, &value);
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

fn addStorage(builder: *DigestBuilder, storage: Storage) void {
    builder.addCount("covered", storage.covered.len);
    for (storage.covered) |region| {
        builder.addBytes("region_id", region.id);
        builder.addEnum("lifetime", region.lifetime);
        builder.addBytes("detail", region.detail);
    }
    addTextList(builder, "excluded", storage.excluded);
}

fn addOverload(builder: *DigestBuilder, overload: Overload) void {
    builder.addEnum("overload_kind", overload.kind);
    builder.addBytes("overload_detail", overload.detail);
}

fn addRisk(builder: *DigestBuilder, name: []const u8, risk: Risk) void {
    builder.addBytes("risk", name);
    builder.addEnum("risk_status", risk.status);
    builder.addBytes("risk_detail", risk.detail);
}

fn addWork(builder: *DigestBuilder, work: ?Work) void {
    builder.addCount("work", @intFromBool(work != null));
    if (work) |value| builder.addBytes("work_equation", value.equation);
}

fn addTextList(
    builder: *DigestBuilder,
    name: []const u8,
    values: []const []const u8,
) void {
    builder.addCount(name, values.len);
    for (values) |value| builder.addBytes("item", value);
}

fn addObligations(builder: *DigestBuilder, values: []const Obligation) void {
    builder.addCount("obligations", values.len);
    for (values) |value| {
        builder.addBytes("obligation_key", value.key);
        builder.addEnum("obligation_role", value.role);
    }
}

const PremiseTestSource = SourceEnvelope{
    .id = "test.premises",
    .kind = .phase_static,
    .limit_source = .caller,
    .storage = .{
        .covered = &.{.{
            .id = "state",
            .lifetime = .steady,
            .detail = "test state",
        }},
        .excluded = &.{"caller values"},
    },
    .capacity = .{
        .inputs = &.{},
        .nodes = &.{.{ .constant = 1 }},
        .assertions = &.{.{
            .scope = .closure_total,
            .measure = .retained,
            .relation = .exact,
            .expression = 0,
        }},
    },
    .overload = .{
        .kind = .reject_before_seal,
        .detail = "test admission rejects",
    },
    .risks = .{
        .transitive = .{ .status = .open, .detail = "test callees remain open" },
        .foreign = .{ .status = .open, .detail = "test foreign state remains open" },
    },
    .obligations = &.{
        .{ .key = "capacity", .role = .capacity_model },
        .{ .key = "overload", .role = .overload },
        .{ .key = "theorem", .role = .seal },
    },
};
