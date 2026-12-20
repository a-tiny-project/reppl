const std = @import("std");
const ir = @import("core");

pub const PassMutationScope = enum {
    read_only,
    isolated,
    whole_module,
};

pub const PassStateConcurrency = enum {
    exclusive,
    shared,
};

pub const PassRerunPolicy = enum {
    always,
    skip_if_unchanged,
};

pub const DependentDialects = []const []const u8;

pub fn dialectDependencies(comptime names: DependentDialects) DependentDialects {
    comptime {
        for (names, 0..) |name, index| {
            if (name.len == 0) @compileError("dependent dialect name cannot be empty");
            for (names[0..index]) |prior| {
                if (std.mem.eql(u8, name, prior)) @compileError("duplicate dependent dialect name");
            }
        }
    }
    return names;
}

pub const PassManagerRunOptions = ir.ThreadingOptions;

pub const PassManagerFixedPointResult = struct {
    result: RunResult = .success,
    iterations: usize = 0,
    changed: bool = false,
};

pub const AnalysisId = u64;

pub fn analysisId(comptime name: []const u8) AnalysisId {
    return ir.interfaceId(name);
}

pub const PassManagerStats = struct {
    pass_runs: u64 = 0,
    passes_skipped: u64 = 0,
    pass_failures: u64 = 0,
    verifier_failures: u64 = 0,
    passes_modified: u64 = 0,
    analysis_hits: u64 = 0,
    analysis_misses: u64 = 0,
    analyses_invalidated: u64 = 0,

    pub fn reset(self: *PassManagerStats) void {
        self.* = .{};
    }
};

pub const PassVerifierFailure = struct {
    pass_name: []const u8,
    target_op_name: []const u8,
    err: anyerror,
};

pub const PassFailureKind = enum {
    pass,
    verifier,
    target,
    exhausted,
    manager,
};

pub const PassName = struct {
    text: *const fn () []const u8,

    pub fn of(comptime value: []const u8) PassName {
        return .{ .text = struct {
            fn text() []const u8 {
                return value;
            }
        }.text };
    }

    pub fn slice(self: PassName) []const u8 {
        return self.text();
    }

    pub fn eql(self: PassName, other: []const u8) bool {
        return std.mem.eql(u8, self.slice(), other);
    }
};

pub const truncation_mark = "\u{2026}";

pub fn Text(comptime capacity: u16) type {
    return struct {
        bytes: [capacity]u8 = undefined,
        len: u16 = 0,
        truncated: bool = false,

        const Self = @This();

        pub const room = capacity;

        pub fn of(text: []const u8) Self {
            var out: Self = .{};
            if (text.len <= capacity) {
                @memcpy(out.bytes[0..text.len], text);
                out.len = @intCast(text.len);
                return out;
            }
            var cut: usize = capacity - truncation_mark.len;
            while (cut > 0 and text[cut] & 0xc0 == 0x80) cut -= 1;
            @memcpy(out.bytes[0..cut], text[0..cut]);
            @memcpy(out.bytes[cut .. cut + truncation_mark.len], truncation_mark);
            out.len = @intCast(cut + truncation_mark.len);
            out.truncated = true;
            return out;
        }

        pub fn slice(self: *const Self) []const u8 {
            return self.bytes[0..self.len];
        }
    };
}

pub const CauseName = Text(64);
pub const CauseText = Text(192);

pub const Excess = struct {
    bound: []const u8,
    limit: u64,
    in_use: u64,
    request: u64,
};

pub const CauseExcess = struct {
    bound: CauseName,
    limit: u64,
    in_use: u64,
    request: u64,

    pub fn of(excess: Excess) CauseExcess {
        return .{
            .bound = .of(excess.bound),
            .limit = excess.limit,
            .in_use = excess.in_use,
            .request = excess.request,
        };
    }
};

pub const PassFailure = struct {
    err: anyerror,
    operation: ?*ir.Operation,
    message: []const u8,
    excess: ?Excess = null,
};

pub const CauseLocation = struct {
    frames: [frame_capacity]Frame = undefined,
    count: u8 = 0,
    truncated: bool = false,

    pub const frame_capacity = 4;

    pub const visit_capacity = 64;

    pub const Relation = enum { first, fused_with, called_from, within };

    pub const Frame = struct {
        relation: Relation,
        kind: enum { file, range, name },
        label: CauseName,
        line: u32 = 0,
        column: u32 = 0,
        end_line: u32 = 0,
        end_column: u32 = 0,
        start_byte: u64 = 0,
        end_byte: u64 = 0,
    };

    pub fn of(location: ir.Location) ?CauseLocation {
        var out: CauseLocation = .{};
        var visits: u16 = visit_capacity;
        out.add(location, .first, 0, &visits);
        return if (out.count == 0 and !out.truncated) null else out;
    }

    fn push(self: *CauseLocation, frame: Frame) void {
        std.debug.assert(self.count < frame_capacity);
        self.frames[self.count] = frame;
        self.count += 1;
    }

    fn add(self: *CauseLocation, location: ir.Location, relation: Relation, depth: u8, visits: *u16) void {
        if (location == .unknown) return;
        if (depth == 2 * frame_capacity or visits.* == 0 or self.count == frame_capacity) {
            self.truncated = true;
            return;
        }
        visits.* -= 1;
        switch (location) {
            .unknown => unreachable,
            .file => |file| self.push(.{
                .relation = relation,
                .kind = .file,
                .label = .of(file.filename),
                .line = file.line,
                .column = file.column,
            }),
            .file_range => |range| self.push(.{
                .relation = relation,
                .kind = .range,
                .label = .of(range.filename),
                .line = range.start.line,
                .column = range.start.column,
                .end_line = range.end.line,
                .end_column = range.end.column,
                .start_byte = range.start.byte,
                .end_byte = range.end.byte,
            }),
            .name => |named| {
                self.push(.{ .relation = relation, .kind = .name, .label = .of(named.name) });
                if (named.child) |child| self.add(child.*, .within, depth + 1, visits);
            },
            .fused => |fused| {
                const start = self.count;
                for (fused.locations) |part| {
                    if (self.truncated) return;
                    self.add(part, if (self.count == start) relation else .fused_with, depth + 1, visits);
                }
            },
            .call_site => |call| {
                self.add(call.callee.*, relation, depth + 1, visits);
                if (!self.truncated) self.add(call.caller.*, .called_from, depth + 1, visits);
            },
        }
    }

    pub fn format(self: *const CauseLocation, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        for (self.frames[0..self.count]) |*frame| {
            try writer.writeAll(switch (frame.relation) {
                .first => "",
                .fused_with => "; ",
                .called_from => " called from ",
                .within => " at ",
            });
            switch (frame.kind) {
                .file => try writer.print("{s}:{d}:{d}", .{ frame.label.slice(), frame.line, frame.column }),
                .range => try writer.print("{s}:{d}:{d}-{d}:{d}@{d}..{d}", .{
                    frame.label.slice(), frame.line,       frame.column,   frame.end_line,
                    frame.end_column,    frame.start_byte, frame.end_byte,
                }),
                .name => try writer.print("\"{s}\"", .{frame.label.slice()}),
            }
        }
        if (self.truncated) try writer.writeAll(" " ++ truncation_mark);
    }

    pub fn render(self: *const CauseLocation) CauseText {
        var buffer: [4 * CauseText.room]u8 = undefined;
        var writer = std.Io.Writer.fixed(&buffer);
        self.format(&writer) catch {};
        var text: CauseText = .of(writer.buffered());
        text.truncated = text.truncated or self.labelsTruncated();
        return text;
    }

    pub fn labelsTruncated(self: *const CauseLocation) bool {
        if (self.truncated) return true;
        for (self.frames[0..self.count]) |*frame| if (frame.label.truncated) return true;
        return false;
    }
};

pub const PassCause = struct {
    err: anyerror,
    operation_name: ?CauseName = null,
    location: ?CauseLocation = null,
    message: CauseText,
    excess: ?CauseExcess = null,

    pub fn of(refusal: PassFailure) PassCause {
        var cause = named(refusal.err, refusal.message);
        if (refusal.operation) |op| {
            cause.operation_name = .of(op.name.name);
            cause.location = CauseLocation.of(op.getLoc());
        }
        if (refusal.excess) |excess| cause.excess = .of(excess);
        return cause;
    }

    pub fn named(err: anyerror, message: []const u8) PassCause {
        return .{ .err = err, .message = .of(message) };
    }
};

pub const PipelineFailure = struct {
    kind: PassFailureKind,
    pass_name: ?PassName = null,
    target_op_name: CauseName,
    target_symbol_name: ?CauseName = null,
    cause: ?PassCause = null,
    verifier_error: ?anyerror = null,
    worker_count: usize = 1,
};

pub const RunResult = union(enum) {
    success,
    failure: PipelineFailure,
};

pub const ReproducedCause = struct {
    error_name: []const u8,
    operation_name: ?CauseName = null,
    location: ?CauseText = null,
    message: CauseText,
    excess: ?CauseExcess = null,

    pub fn of(cause: PassCause) ReproducedCause {
        return .{
            .error_name = @errorName(cause.err),
            .operation_name = cause.operation_name,
            .location = if (cause.location) |*location| location.render() else null,
            .message = cause.message,
            .excess = cause.excess,
        };
    }
};

pub const PassFailureReproducer = struct {
    pipeline: []const u8,
    ir: []const u8,
    max_threads: usize,
    worker_count: usize,
    verifier_enabled: bool,
    failure_kind: ?PassFailureKind = null,
    pass_name: ?[]const u8 = null,
    target_op_name: ?CauseName = null,
    target_symbol_name: ?CauseName = null,
    verifier_error: ?anyerror = null,
    verifier_error_name: ?[]const u8 = null,
    cause: ?ReproducedCause = null,

    pub fn deinit(self: *PassFailureReproducer, allocator: std.mem.Allocator) void {
        allocator.free(self.pipeline);
        allocator.free(self.ir);
        if (self.pass_name) |name| allocator.free(name);
        if (self.verifier_error_name) |name| allocator.free(name);
        if (self.cause) |cause| allocator.free(cause.error_name);
        self.* = undefined;
    }
};

pub const PassResult = union(enum) {
    success,
    failure: PassFailure,
};

pub fn failure(err: anyerror, op: ?*ir.Operation, message: []const u8) PassResult {
    return .{ .failure = .{ .err = err, .operation = op, .message = message } };
}

pub fn failureExceeding(err: anyerror, op: ?*ir.Operation, message: []const u8, excess: Excess) PassResult {
    return .{ .failure = .{ .err = err, .operation = op, .message = message, .excess = excess } };
}
