const std = @import("std");
const choir = @import("choir");
const Vector = choir.work.WorkVector;

pub const Error = error{ WorkOverflow, WorkExhausted, InvalidTransactionAttempt };
pub const Refusal = struct { component: Vector.Component, limit: u64, in_use: u64, request: u64 };

pub const TransactionWork = struct {
    allowance: Vector,
    preparation: Vector = .{},
    overhead: Vector = .{},
    refusal: ?Refusal = null,
    failure: ?Error = null,
    attempts: u64 = 0,
    complete: bool = true,
    active: ?u64 = null,

    pub fn remaining(self: *const TransactionWork) Error!Vector {
        if (self.failure) |failure| return failure;
        return subtract(try subtract(self.allowance, self.preparation), self.overhead);
    }

    pub fn beginAttempt(self: *TransactionWork) Error!Attempt {
        if (self.failure) |failure| return failure;
        if (self.active != null) return error.InvalidTransactionAttempt;
        const attempts = std.math.add(u64, self.attempts, 1) catch return self.fail(error.WorkOverflow);
        const generation = @import("source_snapshot.zig").freshGeneration() catch return self.fail(error.WorkOverflow);
        self.attempts = attempts;
        self.active = generation;
        return .{ .owner = self, .generation = generation };
    }

    fn fail(self: *TransactionWork, failure: Error) Error {
        self.failure = failure;
        return failure;
    }

    fn admit(self: *TransactionWork, request: Vector) Error!void {
        const available = self.remaining() catch |err| return self.fail(err);
        if (request.exceeded(available)) |component| {
            inline for (@typeInfo(Vector).@"struct".field_names) |field| {
                if (component == @field(Vector.Component, field)) {
                    const limit = @field(self.allowance, field);
                    self.refusal = .{ .component = component, .limit = limit, .in_use = limit - @field(available, field), .request = @field(request, field) };
                }
            }
            return self.fail(error.WorkExhausted);
        }
    }

    pub fn debitOverhead(self: *TransactionWork, request: Vector) Error!void {
        try self.admit(request);
        self.overhead = self.overhead.add(request) catch |err| return self.fail(err);
    }

    pub fn total(self: *const TransactionWork) Error!Vector {
        if (!self.complete) return self.failure orelse error.WorkOverflow;
        return self.preparation.add(self.overhead);
    }
};

pub const Attempt = struct {
    owner: *TransactionWork,
    generation: u64,
    prefix: Vector = .{},
    closed: bool = false,

    pub fn require(self: *const Attempt) Error!void {
        if (self.closed or self.owner.active != self.generation) return error.InvalidTransactionAttempt;
        if (self.owner.failure) |failure| return failure;
    }

    pub fn limits(self: *const Attempt, workspace: u64, events: u32) Error!choir.work.Limits {
        try self.require();
        return .{ .allowance = try self.owner.remaining(), .workspace = workspace, .events = events };
    }

    pub fn debit(self: *Attempt, charged_prefix: Vector) Error!void {
        try self.require();
        const delta = subtract(charged_prefix, self.prefix) catch |err| {
            self.owner.complete = false;
            return self.owner.fail(err);
        };
        const before = self.owner.total() catch |err| return self.owner.fail(err);
        const preparation = self.owner.preparation.add(delta) catch |err| {
            self.owner.complete = false;
            return self.owner.fail(err);
        };
        self.owner.preparation = preparation;
        self.prefix = charged_prefix;
        const total = self.owner.total() catch |err| {
            self.owner.complete = false;
            return self.owner.fail(err);
        };
        if (total.exceeded(self.owner.allowance)) |component| {
            inline for (@typeInfo(Vector).@"struct".field_names) |field| {
                if (component == @field(Vector.Component, field)) {
                    self.owner.refusal = .{ .component = component, .limit = @field(self.owner.allowance, field), .in_use = @field(before, field), .request = @field(delta, field) };
                }
            }
            return self.owner.fail(error.WorkExhausted);
        }
    }

    pub fn recordFailure(self: *Attempt, report: anytype) void {
        const charged = report.charged() catch {
            self.owner.complete = false;
            self.owner.failure = error.WorkOverflow;
            return;
        };
        self.debit(charged) catch {};
    }

    pub fn close(self: *Attempt) Error!void {
        if (self.closed or self.owner.active != self.generation) return error.InvalidTransactionAttempt;
        self.owner.active = null;
        self.closed = true;
    }
};

fn subtract(left: Vector, right: Vector) Error!Vector {
    var result: Vector = .{};
    inline for (@typeInfo(Vector).@"struct".field_names) |field| {
        @field(result, field) = std.math.sub(u64, @field(left, field), @field(right, field)) catch return error.WorkOverflow;
    }
    return result;
}
