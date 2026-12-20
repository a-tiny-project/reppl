pub const ir = @import("core");

pub const passes = @import("passes");

pub const egraph = @import("egraph");

pub const eval = @import("eval");

pub const bytecode = @import("bytecode");
pub const schema = @import("schema");
pub const work = @import("work");

pub const extensions = @import("extensions");

pub const compiler = @import("compiler");

pub const dialects = @import("dialects");

pub const backends = @import("backends");
pub const target = backends.gpu.target_service;
pub const low = @import("low");
pub const lower = @import("lower");
pub const select = @import("select");

pub const product = @import("product");
pub const composition = @import("composition");

pub const Context = ir.Context;
pub const Operation = ir.Operation;
pub const OperationEquivalence = ir.OperationEquivalence;
pub const OperationPropertiesModel = ir.OperationPropertiesModel;
pub const singleAttributePropertiesModel = ir.singleAttributePropertiesModel;
pub const OperationBuilder = ir.OperationBuilder;
pub const threading = ir.threading;
pub const ThreadingOptions = ir.ThreadingOptions;
pub const ThreadingPool = ir.ThreadingPool;
pub const Block = ir.Block;
pub const Region = ir.Region;
pub const Value = ir.Value;
pub const Type = ir.Type;
pub const Attribute = ir.Attribute;
pub const Location = ir.Location;
pub const Dialect = ir.Dialect;
pub const NamedAttribute = ir.NamedAttribute;
pub const NamedAttributeList = ir.NamedAttributeList;
pub const SymbolTable = ir.SymbolTable;
pub const inspection = ir.inspection;

pub const Pass = passes.Pass;
pub const PassManager = passes.PassManager;
pub const choir_optimization_package_extension = extensions.choir_optimization_package_extension;
pub const initCompilerContext = compiler.initContext;
pub const CompilerContextOptions = compiler.ContextOptions;
pub const CompilerSession = compiler.Session;

pub const StableHasher = ir.hashing.StableHasher;
pub const StableValueNumbering = ir.hashing.StableValueNumbering;
pub const OperationFingerprintError = ir.hashing.OperationFingerprintError;
pub const operationFingerprint = ir.hashing.operationFingerprint;
pub const OperationProduct = product.OperationProduct;

pub const diagnostics = ir.diagnostics;
