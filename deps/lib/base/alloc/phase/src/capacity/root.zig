const arithmetic = @import("arithmetic.zig");
const capability = @import("capability.zig");
const declaration = @import("declaration.zig");
const owner = @import("owner.zig");
const phase = @import("phase.zig");
const shape = @import("shape.zig");
const spec = @import("spec.zig");

pub const Declaration = declaration.Declaration;
pub const add = arithmetic.add;
pub const mul = arithmetic.mul;
pub const Placement = arithmetic.Placement;
pub const place = arithmetic.place;
pub const DeclarationViolation = declaration.Violation;
pub const SourceEnvelope = declaration.SourceEnvelope;
pub const EnvelopeView = declaration.EnvelopeView;
pub const Kind = declaration.Kind;
pub const LimitSource = declaration.LimitSource;
pub const CoveredStorage = declaration.CoveredStorage;
pub const Storage = declaration.Storage;
pub const StorageLifetime = declaration.StorageLifetime;
pub const Overload = declaration.Overload;
pub const OverloadKind = declaration.OverloadKind;
pub const Risk = declaration.Risk;
pub const Risks = declaration.Risks;
pub const RiskStatus = declaration.RiskStatus;
pub const Work = declaration.Work;
pub const Bindings = declaration.Bindings;
pub const PhaseBinding = declaration.PhaseBinding;
pub const Premise = declaration.Premise;
pub const PremiseClass = declaration.PremiseClass;
pub const PremiseAuthority = declaration.PremiseAuthority;
pub const Obligation = declaration.Obligation;
pub const ObligationRole = declaration.ObligationRole;
pub const WitnessAnnotation = declaration.WitnessAnnotation;
pub const witness = declaration.witness;
pub const record = declaration.record;
pub const ObligationSelector = declaration.ObligationSelector;
pub const ClaimSelector = declaration.ClaimSelector;
pub const TrustDeclarationSelector = declaration.TrustDeclarationSelector;
pub const Spec = spec.Spec;
pub const compose = @import("compose.zig").compose;
pub const SpecView = spec.View;
pub const Input = spec.Input;
pub const InputView = spec.InputView;
pub const LeafClass = spec.LeafClass;
pub const TypeSelector = spec.TypeSelector;
pub const TypeSelectorView = spec.TypeSelectorView;
pub const SemanticType = spec.SemanticType;
pub const BoundedFieldOrdinalPath = spec.BoundedFieldOrdinalPath;
pub const FieldPath = spec.FieldPath;
pub const SpecViolation = spec.Violation;
pub const Node = spec.Node;
pub const Pair = spec.Pair;
pub const Scale = spec.Scale;
pub const Alignment = spec.Alignment;
pub const Align = spec.Align;
pub const Comparison = spec.Comparison;
pub const Predicate = spec.Predicate;
pub const Conditional = spec.Conditional;
pub const ByteCount = spec.ByteCount;
pub const CollectionProjection = spec.CollectionProjection;
pub const Coefficient = spec.Coefficient;
pub const Assertion = spec.Assertion;
pub const Scope = spec.Scope;
pub const Measure = spec.Measure;
pub const Relation = spec.Relation;
pub const claim_id_bytes_max = declaration.id_bytes_max;
pub const declaration_envelope_digest_bytes = declaration.digest_bytes;
pub const spec_digest_bytes = spec.digest_bytes;
pub const declaration_covered_max = declaration.covered_max;
pub const declaration_excluded_max = declaration.excluded_max;
pub const declaration_dependencies_max = declaration.dependencies_max;
pub const declaration_obligations_max = declaration.obligations_max;
pub const identifierValid = declaration.identifierValid;
pub const spec_inputs_max = spec.inputs_max;
pub const spec_inputs_max_v1 = spec.inputs_max_v1;
pub const spec_input_bound_version = spec.input_bound_version;
pub const spec_type_selectors_max = spec.type_selectors_max;
pub const spec_nodes_max = spec.nodes_max;
pub const spec_assertions_max = spec.assertions_max;
pub const spec_field_path_depth_max = spec.field_path_depth_max;
pub const OwnerShape = owner.OwnerShape;
pub const OwnerShapeViolation = shape.OwnerShapeViolation;
pub const Phase = phase.Phase;
pub const WorkLimits = owner.WorkLimits;
pub const declarationEnvelopeDigest = declaration.declarationEnvelopeDigest;
/// envelopeDigest hashes the content of an EnvelopeView using SHA-256 under the
/// domain tiny.alloc.claim-declaration/v2, and is exported from root.zig as
/// declarationSourceEnvelopeDigest. The digest builder length-frames every
/// field and ordered list element, incorporating storage details, the capacity
/// specification digest, overload policy, risks, optional work equations,
/// dependencies, and obligations. Because the view contains no bindings, all
/// typed bindings and premises are excluded from the digest. The function
/// performs no validation or formal proof, requiring callers to provide a valid
/// bounded view.
pub const declarationSourceEnvelopeDigest = declaration.envelopeDigest;
pub const capacitySpecDigest = spec.digest;
pub const validateSpecView = spec.validateView;
pub const bindInput = spec.bindInput;
pub const bindType = spec.bindType;
pub const selector = declaration.selector;
pub const declareDynamicUnbounded = declaration.declareDynamicUnbounded;
pub const declareWarmRetained = declaration.declareWarmRetained;
pub const requireAllocatorExactOwnerShape = shape.requireAllocatorExactOwnerShape;
pub const requireAllocatorRejectingOwnerShape = shape.requireAllocatorRejectingOwnerShape;
pub const requireProvisionedExactOwnerShape = shape.requireProvisionedExactOwnerShape;
pub const requireProvisionedRejectingOwnerShape = shape.requireProvisionedRejectingOwnerShape;
pub const typeHasAllocatorCapability = capability.typeHasAllocatorCapability;
pub const validateAllocatorExactOwnerShape = shape.validateAllocatorExactOwnerShape;
pub const validateAllocatorRejectingOwnerShape = shape.validateAllocatorRejectingOwnerShape;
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
pub const validateDeclaration = declaration.validate;
pub const validatePremise = declaration.validatePremise;
pub const validateOwnerShape = shape.validateOwnerShape;
pub const validateProvisionedExactOwnerShape = shape.validateProvisionedExactOwnerShape;
pub const validateProvisionedRejectingOwnerShape = shape.validateProvisionedRejectingOwnerShape;

/// Demonstrates an implementation of the caller-provisioned exact owner
/// protocol, re-exported from the package root as `ProvisionedExactFixture`.
/// The owner accepts requested capacities from 1 to 64 bytes and requires
/// caller-provided storage at least as long as the requested count. It retains
/// the entire caller slice across its active lifecycle and returns that exact
/// slice upon deinitialization, even when the provided buffer exceeds the
/// requested capacity. Lifecycle transitions are guarded by debug assertions
/// across `initialization`, `steady`, and `teardown` phases without allocating
/// memory or holding an internal allocator. The instance remains caller-backed
/// throughout its existence. It represents a concrete demonstration fixture, so
/// its specific buffer retention and assertion choices should not be taken as
/// universal requirements for all provisioned owners.
pub const ProvisionedExactFixture = @import("fixture.zig").ExactOwner;
/// Demonstrates an implementation of the caller-provisioned rejecting owner
/// protocol, re-exported from the package root as
/// `ProvisionedRejectingFixture`. The owner manages a bounded number of slots,
/// up to 8, with each slot having a positive byte width, backed by
/// caller-supplied 16-byte aligned memory. Calling submit when full returns
/// Full after incrementing both submitted and rejected counts if both
/// increments fit, or returns AccountingOverflow before mutation if an
/// increment would overflow usize. The payload is preserved along either
/// rejection path. Calling cleanupOne pops and zeroes a single slot, while
/// deinit returns the entire original slice without executing a cleanup loop,
/// requiring the caller to keep borrowed bytes alive.
pub const ProvisionedRejectingFixture = @import("fixture.zig").RejectingOwner;
