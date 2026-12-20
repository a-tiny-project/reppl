const pretty = @import("pretty");
const result_owner = @import("result.zig");
const top_types = @import("types.zig");

const QueryResult = result_owner.QueryResult;
const Span = top_types.SourceSpan;
const pretty_json = pretty.json;

pub fn writeQueryResult(result: *const QueryResult, writer: anytype) !void {
    var stream = pretty_json.Writer.init(writer, .minified);
    const object = try stream.object();
    try writeQueryResultFields(result, object);
    try object.endLine();
}

pub fn writeQueryResultFields(result: *const QueryResult, object: pretty_json.Object) !void {
    const status: []const u8 = if (result.program_error)
        "error"
    else if (result.limit_reason != null or result.hasIncompleteLpsmc())
        "partial"
    else if (result.outcomes.len == 0)
        "error"
    else
        "success";

    const outcomes = try object.array("outcomes");
    for (result.outcomes) |outcome| {
        const outcome_object = try outcomes.object();
        try outcome_object.field("value", outcome.value_str);
        try outcome_object.print("probability", "{d}", .{outcome.probability});
        try outcome_object.end();
    }
    try outcomes.end();

    const stats = try object.object("stats");
    try stats.field("time_ns", result.stats.time_ns);
    try stats.field("wmc_time_ns", result.stats.wmc_time_ns);
    try stats.field("refinement_time_ns", result.stats.refinement_time_ns);
    try stats.field("refinement_count", result.stats.refinement_count);
    if (result.stats.num_forward_calls > 0) {
        try stats.field("forward_calls", result.stats.num_forward_calls);
    }
    if (result.stats.num_recursive_calls > 0) {
        try stats.field("recursive_calls", result.stats.num_recursive_calls);
    }
    if (result.stats.variable_count > 0) {
        try stats.field("bdd_variables", result.stats.variable_count);
    }
    if (result.stats.node_count > 0) {
        try stats.field("bdd_nodes", result.stats.node_count);
    }
    const total_cache = result.stats.ite_cache_hits + result.stats.ite_cache_misses;
    if (total_cache > 0) {
        try stats.field("ite_cache_hits", result.stats.ite_cache_hits);
        try stats.field("ite_cache_misses", result.stats.ite_cache_misses);
    }
    if (result.stats.unique_table_grows > 0) {
        try stats.field("bdd_unique_table_grows", result.stats.unique_table_grows);
    }
    if (result.stats.ite_cache_grows > 0) {
        try stats.field("ite_cache_grows", result.stats.ite_cache_grows);
    }
    const total_thunks = result.stats.thunk_reuse_hits + result.stats.thunk_reuse_misses;
    if (total_thunks > 0) {
        try stats.field("thunk_reuse_hits", result.stats.thunk_reuse_hits);
        try stats.field("thunk_reuse_misses", result.stats.thunk_reuse_misses);
    }
    if (result.stats.thunk_evaluations > 0) {
        try stats.field("thunk_evaluations", result.stats.thunk_evaluations);
        try stats.field("thunk_cache_hits", result.stats.thunk_cache_hits);
    }
    if (result.stats.bdd_samples_len > 0) {
        const samples = try stats.array("bdd_samples");
        var i: usize = 0;
        while (i < @as(usize, result.stats.bdd_samples_len)) : (i += 1) {
            const sample = try samples.object();
            try sample.field("forward_calls", result.stats.bdd_samples_forward_calls[i]);
            try sample.field("bdd_variables", result.stats.bdd_samples_vars[i]);
            try sample.field("bdd_nodes", result.stats.bdd_samples_nodes[i]);
            try sample.end();
        }
        try samples.end();
    }
    try stats.end();
    if (result.lpsmc_workers.len > 0) {
        const workers = try object.array("lpsmc_workers");
        for (result.lpsmc_workers) |worker| {
            const entry = try workers.object();
            try entry.field("worker", worker.worker_index);
            try entry.field("stop", @tagName(worker.stop));
            try entry.field("work_limit", worker.limits.work_items);
            try entry.field("depth_limit", worker.limits.suspension_depth);
            try entry.field("processed", worker.processed);
            try entry.field("completed_worlds", worker.completed_worlds);
            try entry.field("residual_items", worker.residual_items);
            try entry.end();
        }
        try workers.end();
    }
    try object.field("program_error", result.program_error);
    if (result.limit_reason) |reason| {
        try object.field("limit_reason", @tagName(reason));
    }
    try object.field("status", status);
}

pub const JsonError = struct {
    type: []const u8,
    message: []const u8,
    file: ?[]const u8 = null,
    span: ?Span = null,

    pub fn write(self: JsonError, writer: anytype) !void {
        var stream = pretty_json.Writer.init(writer, .minified);
        const object = try stream.object();
        try object.field("type", self.type);
        try object.field("message", self.message);
        if (self.file) |f| {
            try object.field("file", f);
        }
        if (self.span) |s| {
            const span = try object.object("span");
            const start = try span.object("start");
            try start.field("line", s.start.line);
            try start.field("column", s.start.column);
            try start.field("offset", s.start.offset);
            try start.end();
            const end = try span.object("end");
            try end.field("line", s.end.line);
            try end.field("column", s.end.column);
            try end.field("offset", s.end.offset);
            try end.end();
            try span.end();
        }
        try object.endLine();
    }
};
