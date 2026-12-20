const plan = @import("plan.zig");

pub const int = plan.int;
pub const float = plan.float;
pub const class_count = plan.class_count;
pub const Reg = plan.Reg;
pub const Loc = plan.Loc;
pub const Piece = plan.Piece;
pub const Span = plan.Span;
pub const Passing = plan.Passing;
pub const MemoryRule = plan.MemoryRule;
pub const StackPacking = plan.StackPacking;
pub const Variadic = plan.Variadic;
pub const ResultMemory = plan.ResultMemory;
pub const ConvTable = plan.ConvTable;
pub const ClassInfo = plan.ClassInfo;
pub const Target = plan.Target;
pub const Error = plan.Error;
pub const Assignment = plan.Assignment;
pub const Request = plan.Request;
pub const assign = plan.assign;
pub const TableError = plan.TableError;
pub const validate = plan.validate;

pub const x86_64 = @import("x86_64.zig");
pub const aarch64 = @import("aarch64.zig");
pub const wasm = @import("wasm.zig");
pub const riscv64 = @import("riscv64.zig");
