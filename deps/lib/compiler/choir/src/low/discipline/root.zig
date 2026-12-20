const analysis = @import("analyze.zig");

pub const primitives = @import("primitives.zig");
pub const custody = @import("custody.zig");
pub const phase = @import("phase.zig");
pub const capacity = @import("capacity.zig");
pub const query = @import("query.zig");
pub const receipt = @import("receipt.zig");

pub const OwnerId = primitives.OwnerId;
pub const ResourceId = primitives.ResourceId;
pub const BoundaryId = primitives.BoundaryId;
pub const Phase = primitives.Phase;
pub const ResourceKind = primitives.ResourceKind;
pub const BoundaryKind = primitives.BoundaryKind;
pub const OpKind = primitives.OpKind;
pub const Emitter = primitives.Emitter;
pub const Event = primitives.Event;
pub const Restriction = primitives.Restriction;
pub const RestrictionSet = primitives.RestrictionSet;
pub const Verdict = primitives.Verdict;
pub const IncompleteReason = primitives.IncompleteReason;
pub const Site = primitives.Site;
pub const Claim = primitives.Claim;
pub const Spec = primitives.Spec;
pub const Query = query.Query;

pub const Options = analysis.Options;
pub const RestrictionResult = analysis.RestrictionResult;
pub const ClaimVerdict = analysis.ClaimVerdict;
pub const Analysis = analysis.Analysis;
pub const analyze = analysis.analyze;
pub const FunctionQuery = analysis.FunctionQuery;
pub const analyzeFunctionCustodyAndLoops = analysis.analyzeFunctionCustodyAndLoops;
pub const OptimizeOptions = analysis.OptimizeOptions;
pub const OptimizeQuery = analysis.OptimizeQuery;
pub const analyzeForOptimize = analysis.analyzeForOptimize;
