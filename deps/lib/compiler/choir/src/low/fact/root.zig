const domain = @import("domain.zig");
const checker = @import("checker.zig");
const analysis = @import("analysis.zig");
const elide = @import("elide.zig");

pub const Kind = domain.Kind;
pub const Object = domain.Object;
pub const Fact = domain.Fact;
pub const Stated = domain.Stated;
pub const Bits = domain.Bits;
pub const signedMin = domain.signedMin;
pub const signedMaxSigned = domain.signedMaxSigned;
pub const IntFact = domain.IntFact;
pub const PtrFact = domain.PtrFact;
pub const Relation = domain.Relation;
pub const evalRelations = domain.evalRelations;

pub const within = checker.within;
pub const refine = checker.refine;
pub const derive = checker.derive;
pub const dataObject = checker.dataObject;
pub const extent = checker.extent;
pub const Reason = checker.Reason;
pub const Refusal = checker.Refusal;
pub const Report = checker.Report;
pub const Checker = checker.Checker;
pub const support = checker.support;
pub const ModuleReport = checker.ModuleReport;
pub const module = checker.module;

pub const ElideReport = analysis.ElideReport;
pub const Analysis = analysis.Analysis;

pub const elideFunction = elide.elideFunction;
pub const elideModule = elide.elideModule;
