//! The `church` dialect's native side: the dialect Choir registers, the
//! runtime that compiles and calls programs, and the C entries Lean calls.
//!
//! The Lean side owns the lowering and the writer (`RePPL/Choir/`). This
//! package owns the same dialect stated to Choir, and the runtime that reads a
//! written module back. Bytes, words, and program handles cross, so this
//! package holds no Lean object and the Lean side holds no Choir handle.

pub const dialect = @import("dialect.zig");
pub const list = @import("list/root.zig");
pub const signature = @import("signature.zig");
pub const words = @import("words.zig");
pub const conversion = @import("conversion.zig");
pub const fixtures = @import("fixtures.zig");
pub const runtime = @import("runtime.zig");
pub const engine = @import("engine.zig");
pub const entry = @import("entry.zig");
pub const exports = @import("exports.zig");

pub const ChurchDialect = dialect.ChurchDialect;
pub const Limits = runtime.Limits;
pub const Outcome = entry.Outcome;

comptime {
    _ = exports;
}
