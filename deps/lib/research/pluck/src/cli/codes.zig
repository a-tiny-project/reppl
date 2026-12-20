const toplevel = @import("../root.zig").toplevel;
const QueryResult = toplevel.QueryResult;

pub const ExitCode = enum(u8) {
    success = 0,
    @"error" = 1,
    partial_results = 2,

    pub fn fromQueryResult(result: *const QueryResult) ExitCode {
        if (result.program_error) return .@"error";
        if (result.limit_reason != null or result.hasIncompleteLpsmc()) return .partial_results;
        if (result.outcomes.len == 0) return .@"error";
        return .success;
    }

    pub fn combine(a: ExitCode, b: ExitCode) ExitCode {
        if (a == .@"error" or b == .@"error") return .@"error";
        if (a == .partial_results or b == .partial_results) return .partial_results;
        return .success;
    }
};
