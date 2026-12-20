const std = @import("std");
const runtime = @import("runtime.zig");
const engine = @import("engine.zig");

pub const control_symbol = "reppl_private_word_control";
pub const draw_symbol = "reppl_private_word_draw";

pub const Adapter = enum { raw_word, uniform };
pub const Kind = enum { chain_borrow_begin, chain_borrow_end, primitive_request, primitive_read, primitive_return };

pub const Primitive = struct {
    ordinal: u64,
    cursor_before: u64,
    cursor_after: u64,
    before: [4]u64,
    word: u64,
    after: [4]u64,
};

pub const Emission = struct {
    kind: Kind,
    operation: ?u64 = null,
    chain_borrow: ?u64 = null,
    request: ?u64 = null,
    primitive_ordinal: ?u64 = null,
    returned_bits: ?u64 = null,
    adapter: ?Adapter = null,
    stage: ?u64 = null,
    activation: ?u64 = null,
    primitive: ?Primitive = null,
};

pub const TargetObservation = struct {
    operation: u64,
    occurrence: ?u64,
    adapter: Adapter,
    phase: enum { entered, returned },
    returned_bits: ?u64 = null,
};

pub const Sink = struct {
    state: *anyopaque,
    append: *const fn (*anyopaque, Emission) ?u64,
};

pub const Coverage = struct {
    state: *anyopaque,
    observe: *const fn (*anyopaque, TargetObservation) bool,
};

const Pending = struct {
    operation: u64,
    occurrence: ?u64,
    adapter: Adapter,
    request: ?u64,
    primitive_ordinal: ?u64 = null,
    bits: ?u64 = null,
};

pub const Context = struct {
    chain: *[4]u64,
    sink: Sink,
    coverage: Coverage,
    stage: ?u64,
    activation: ?u64,
    borrow: ?u64 = null,
    ordinal: ?u64,
    cursor: ?u64,
    occurrence: ?u64 = 0,
    pending: ?Pending = null,
    complete: bool = true,
    open: bool = true,

    pub fn begin(chain: *[4]u64, sink: Sink, coverage: Coverage, ordinal: u64, cursor: u64, stage: ?u64, activation: ?u64) Context {
        var context = Context{
            .chain = chain,
            .sink = sink,
            .coverage = coverage,
            .ordinal = ordinal,
            .cursor = cursor,
            .stage = stage,
            .activation = activation,
        };
        context.borrow = context.emit(.{ .kind = .chain_borrow_begin });
        return context;
    }

    fn emit(context: *Context, emission: Emission) ?u64 {
        var value = emission;
        value.stage = context.stage;
        value.activation = context.activation;
        const ref = context.sink.append(context.sink.state, value);
        if (ref == null or ref == std.math.maxInt(u64)) {
            context.complete = false;
            return null;
        }
        return ref;
    }

    fn observe(context: *Context, value: TargetObservation) void {
        if (!context.coverage.observe(context.coverage.state, value)) context.complete = false;
    }

    pub fn end(context: *Context) void {
        if (!context.open or context.pending != null) context.complete = false;
        _ = context.emit(.{ .kind = .chain_borrow_end, .chain_borrow = context.borrow });
        context.open = false;
    }
};

fn take(counter: *?u64) ?u64 {
    const value = counter.* orelse return null;
    counter.* = std.math.add(u64, value, 1) catch null;
    return value;
}

fn request(context: *Context, operation: u64, adapter: Adapter) u64 {
    if (!context.open or context.pending != null) context.complete = false;
    const occurrence = take(&context.occurrence);
    if (occurrence == null) context.complete = false;
    context.observe(.{ .operation = operation, .occurrence = occurrence, .adapter = adapter, .phase = .entered });
    const ref = context.emit(.{
        .kind = .primitive_request,
        .operation = operation,
        .chain_borrow = context.borrow,
        .adapter = adapter,
    });
    context.pending = .{ .operation = operation, .occurrence = occurrence, .adapter = adapter, .request = ref };
    return ref orelse std.math.maxInt(u64);
}

fn uniformRequest(context: *Context, operation: u64) callconv(.c) u64 {
    return request(context, operation, .uniform);
}

fn wordRequest(context: *Context, operation: u64) callconv(.c) u64 {
    return request(context, operation, .raw_word);
}

fn drawn(chain: *[4]u64, context: *Context, ref: u64, adapter: Adapter) u64 {
    const before = chain.*;
    const word = runtime.wordOn(chain);
    if (chain != context.chain or !context.open) {
        context.complete = false;
        return word;
    }
    const pending = if (context.pending) |*value| value else null;
    const linked = if (pending) |value|
        (value.request orelse std.math.maxInt(u64)) == ref and value.adapter == adapter and value.bits == null
    else
        false;
    if (!linked) context.complete = false;
    const ordinal = take(&context.ordinal);
    const cursor = context.cursor;
    context.cursor = if (cursor) |value| std.math.add(u64, value, 1) catch null else null;
    if (ordinal == null or cursor == null or context.cursor == null) {
        context.complete = false;
        return word;
    }
    const recorded = context.emit(.{
        .kind = .primitive_read,
        .chain_borrow = context.borrow,
        .request = if (linked) pending.?.request else null,
        .primitive = .{
            .ordinal = ordinal.?,
            .cursor_before = cursor.?,
            .cursor_after = context.cursor.?,
            .before = before,
            .word = word,
            .after = chain.*,
        },
    });
    if (linked and recorded != null) pending.?.primitive_ordinal = ordinal;
    return word;
}

fn uniformOn(chain: *[4]u64, context: *Context, ref: u64) callconv(.c) f64 {
    const value = runtime.uniformFromWord(drawn(chain, context, ref, .uniform));
    if (context.pending) |*pending| pending.bits = @bitCast(value);
    return value;
}

fn wordOn(chain: *[4]u64, context: *Context, ref: u64) callconv(.c) u64 {
    const value = drawn(chain, context, ref, .raw_word);
    if (context.pending) |*pending| pending.bits = value;
    return value;
}

fn returned(context: *Context, operation: u64, ref: u64, bits: u64) callconv(.c) void {
    const pending = context.pending orelse {
        context.complete = false;
        return;
    };
    context.observe(.{
        .operation = operation,
        .occurrence = pending.occurrence,
        .adapter = pending.adapter,
        .phase = .returned,
        .returned_bits = bits,
    });
    const linked = pending.operation == operation and
        (pending.request orelse std.math.maxInt(u64)) == ref and pending.bits == bits;
    if (!linked) context.complete = false;
    _ = context.emit(.{
        .kind = .primitive_return,
        .operation = operation,
        .chain_borrow = context.borrow,
        .request = if (linked) pending.request else null,
        .primitive_ordinal = if (linked) pending.primitive_ordinal else null,
        .returned_bits = bits,
        .adapter = pending.adapter,
    });
    context.pending = null;
}

fn control(context: *Context, operation: u64, ref: u64, bits: u64, action: u64) callconv(.c) u64 {
    switch (action) {
        0 => return uniformRequest(context, operation),
        1 => return wordRequest(context, operation),
        2 => returned(context, operation, ref, bits),
        else => context.complete = false,
    }
    return 0;
}

fn draw(chain: *[4]u64, context: *Context, ref: u64, adapter: u64) callconv(.c) u64 {
    return switch (adapter) {
        0 => wordOn(chain, context, ref),
        1 => @bitCast(uniformOn(chain, context, ref)),
        else => blk: {
            context.complete = false;
            break :blk runtime.wordOn(chain);
        },
    };
}

pub fn bind(machine: *engine.Engine) !void {
    try machine.bindExternal(control_symbol, @intFromPtr(&control));
    try machine.bindExternal(draw_symbol, @intFromPtr(&draw));
}
