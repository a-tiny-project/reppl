const std = @import("std");
const choir = @import("choir");
const gpu_abi = @import("gpu_abi");

pub const version: u32 = 3;
pub const Frame = u32;
pub const Value = u32;

pub const CarryRole = enum { initial, current, next };

pub const CarryReference = struct {
    frame: Frame,
    index: u32,
    role: CarryRole,
};

pub const Reference = union(enum) {
    value: Value,
    carry: CarryReference,
};

pub const RowTerm = struct {
    frame: Frame,
    stride_bytes: u64,
};

pub const Offset = struct {
    base_bytes: u64 = 0,
    terms: []const RowTerm = &.{},
};

pub const View = struct {
    source: Reference,
    offset: Offset = .{},
    logical_elements: u64,
    footprint_bytes: u64,
};

pub const Carry = struct {
    initial: View,
    input_value: Value,
    output_value: Value,
    result_value: Value,
    forwarded: ?View = null,

    pub fn takesVersions(self: Carry) bool {
        return self.forwarded == null and self.input_value != self.output_value;
    }

    pub fn outputSource(self: Carry) Reference {
        return if (self.forwarded) |view| view.source else .{ .value = self.output_value };
    }

    pub fn directView(self: Carry) View {
        return .{
            .source = .{ .value = self.output_value },
            .logical_elements = self.initial.logical_elements,
            .footprint_bytes = self.initial.footprint_bytes,
        };
    }

    pub fn needsView(self: Carry) bool {
        const view = self.forwarded orelse return false;
        return view.source != .value or view.source.value != self.output_value or
            view.offset.base_bytes != 0 or view.offset.terms.len != 0;
    }
};

pub const Loop = struct {
    frame: Frame,
    trips: u64,
    reverse: bool = false,
    carries: []const Carry = &.{},
    proceed: ?Value = null,
};

pub const BufferBinding = struct {
    index: u32,
    view: View,
};

pub const Argument = @import("accy_choir").record.kernel.ControlArgument;

pub const BufferOffset = @import("accy_choir").record.kernel.ControlBufferOffset;
pub const Store = @import("accy_choir").record.kernel.ControlStore;
pub const Input = @import("accy_choir").record.kernel.ControlInput;

pub fn inputsFingerprint(inputs: []const Input) u64 {
    var hash = choir.product.incremental.FingerprintBuilder{};
    hash.updateUsize(inputs.len);
    for (inputs) |input| {
        hash.updateU32(input.bank);
        hash.updateU32(input.value);
    }
    return hash.finish();
}

pub fn copyStores(allocator: std.mem.Allocator, stores: []const Store) ![]Store {
    const result = try allocator.dupe(Store, stores);
    var initialized: usize = 0;
    errdefer {
        for (result[0..initialized]) |store| allocator.free(store.final_scalar_banks);
        allocator.free(result);
    }
    for (result) |*store| {
        store.final_scalar_banks = try allocator.dupe(u32, store.final_scalar_banks);
        initialized += 1;
    }
    return result;
}

pub fn freeStores(allocator: std.mem.Allocator, stores: []const Store) void {
    for (stores) |store| allocator.free(store.final_scalar_banks);
    allocator.free(stores);
}

pub fn storesFingerprint(stores: []const Store) u64 {
    var hash = choir.product.incremental.FingerprintBuilder{};
    hash.updateUsize(stores.len);
    for (stores) |store| {
        hash.updateU32(store.source_store);
        hash.updateU32(store.buffer_bank);
        hash.updateEnumTag(store.mode);
        hash.updateUsize(store.final_scalar_banks.len);
        for (store.final_scalar_banks) |bank| hash.updateU32(bank);
    }
    return hash.finish();
}

pub fn abiFingerprint(arguments: []const Argument, offsets: []const BufferOffset) u64 {
    var hash = choir.product.incremental.FingerprintBuilder{};
    hash.updateBytes("accy.preparation.control.abi");
    hash.updateU32(version);
    hash.updateUsize(arguments.len);
    for (arguments) |argument| {
        hash.updateU32(argument.argument_index);
        hash.updateEnumTag(std.meta.activeTag(argument.bank));
        switch (argument.bank) {
            .buffer => |bank| hash.updateU32(bank),
            .scalar => |bank| hash.updateU32(bank),
        }
        hash.updateBool(argument.dtype != null);
        if (argument.dtype) |dtype| hash.updateEnumTag(dtype);
    }
    hash.updateUsize(offsets.len);
    for (offsets) |offset| {
        hash.updateU32(offset.buffer_bank);
        hash.updateU32(offset.scalar_bank);
        hash.updateU32(offset.element_bytes);
        hash.updateU64(offset.maximum_byte_offset);
        hash.updateU64(offset.maximum_element_end);
    }
    return hash.finish();
}

pub const ScalarExpression = union(enum) {
    literal: gpu_abi.ScalarArgument,
    ordinal: Frame,
    coordinate: Frame,
    last_iteration: Frame,
    byte_offset: Offset,
    bound_buffer_byte_offset: u32,
    runtime_argument: struct { index: u32, default_value: ?gpu_abi.ScalarArgument = null },
};

pub const ScalarEncoding = enum {
    native,
    checked_u32,
    low_u32,
    high_u32,
};

pub const ScalarBinding = struct {
    index: u32,
    expression: ScalarExpression,
    encoding: ScalarEncoding = .native,
};

pub const Launch = struct {
    node: u32,
    buffers: []const BufferBinding = &.{},
    scalars: []const ScalarBinding = &.{},
};

pub const Instruction = union(enum) {
    begin: Loop,
    launch: Launch,
    end: Frame,
};

pub const Tape = struct {
    instructions: []const Instruction = &.{},

    pub fn fingerprint(self: Tape) u64 {
        var hash = choir.product.incremental.FingerprintBuilder{};
        hash.updateBytes("accy.preparation.control");
        hash.updateU32(version);
        hash.updateUsize(self.instructions.len);
        for (self.instructions) |instruction| hashInstruction(&hash, instruction);
        return hash.finish();
    }
};

pub fn copyInto(allocator: std.mem.Allocator, tape: Tape) !Tape {
    const instructions = try allocator.dupe(Instruction, tape.instructions);
    for (instructions) |*instruction| switch (instruction.*) {
        .begin => |*loop| {
            const carries = try allocator.dupe(Carry, loop.carries);
            for (carries) |*carry| {
                carry.initial = try copyView(allocator, carry.initial);
                if (carry.forwarded) |*view| view.* = try copyView(allocator, view.*);
            }
            loop.carries = carries;
        },
        .launch => |*launch| {
            const buffers = try allocator.dupe(BufferBinding, launch.buffers);
            for (buffers) |*buffer| buffer.view = try copyView(allocator, buffer.view);
            launch.buffers = buffers;
            const scalars = try allocator.dupe(ScalarBinding, launch.scalars);
            for (scalars) |*scalar| switch (scalar.expression) {
                .byte_offset => |*offset| offset.terms = try allocator.dupe(RowTerm, offset.terms),
                else => {},
            };
            launch.scalars = scalars;
        },
        .end => {},
    };
    return .{ .instructions = instructions };
}

fn copyView(allocator: std.mem.Allocator, view: View) !View {
    var result = view;
    result.offset.terms = try allocator.dupe(RowTerm, view.offset.terms);
    return result;
}

const Hasher = choir.product.incremental.FingerprintBuilder;

fn hashInstruction(hash: *Hasher, instruction: Instruction) void {
    hash.updateEnumTag(std.meta.activeTag(instruction));
    switch (instruction) {
        .begin => |loop| {
            hash.updateU32(loop.frame);
            hash.updateU64(loop.trips);
            hash.updateU32(@intFromBool(loop.reverse));
            hash.updateUsize(loop.carries.len);
            for (loop.carries) |carry| {
                hashView(hash, carry.initial);
                hash.updateU32(carry.input_value);
                hash.updateU32(carry.output_value);
                hash.updateU32(carry.result_value);
                if (carry.needsView()) {
                    hash.updateU32(2);
                    hashView(hash, carry.forwarded.?);
                } else hash.updateU32(@intFromBool(carry.forwarded == null));
            }
            hash.updateBool(loop.proceed != null);
            if (loop.proceed) |value| hash.updateU32(value);
        },
        .launch => |launch| hashLaunch(hash, launch),
        .end => |frame| hash.updateU32(frame),
    }
}

fn hashLaunch(hash: *Hasher, launch: Launch) void {
    hash.updateU32(launch.node);
    hash.updateUsize(launch.buffers.len);
    for (launch.buffers) |binding| {
        hash.updateU32(binding.index);
        hashView(hash, binding.view);
    }
    hash.updateUsize(launch.scalars.len);
    for (launch.scalars) |binding| {
        hash.updateU32(binding.index);
        hash.updateEnumTag(binding.encoding);
        hash.updateEnumTag(std.meta.activeTag(binding.expression));
        switch (binding.expression) {
            .literal => |literal| hashLiteral(hash, literal),
            .ordinal, .coordinate, .last_iteration => |frame| hash.updateU32(frame),
            .bound_buffer_byte_offset => |index| hash.updateU32(index),
            .runtime_argument => |argument| {
                hash.updateU32(argument.index);
                hash.updateBool(argument.default_value != null);
                if (argument.default_value) |value| hashLiteral(hash, value);
            },
            .byte_offset => |offset| hashOffset(hash, offset),
        }
    }
}

fn hashView(hash: *Hasher, view: View) void {
    hash.updateEnumTag(std.meta.activeTag(view.source));
    switch (view.source) {
        .value => |value| hash.updateU32(value),
        .carry => |carry| {
            hash.updateU32(carry.frame);
            hash.updateU32(carry.index);
            hash.updateEnumTag(carry.role);
        },
    }
    hashOffset(hash, view.offset);
    hash.updateU64(view.logical_elements);
    hash.updateU64(view.footprint_bytes);
}

fn hashOffset(hash: *Hasher, offset: Offset) void {
    hash.updateU64(offset.base_bytes);
    hash.updateUsize(offset.terms.len);
    for (offset.terms) |term| {
        hash.updateU32(term.frame);
        hash.updateU64(term.stride_bytes);
    }
}

fn hashLiteral(hash: *Hasher, literal: gpu_abi.ScalarArgument) void {
    hash.updateEnumTag(std.meta.activeTag(literal));
    switch (literal) {
        .i32 => |value| hash.updateU32(@bitCast(value)),
        .u32 => |value| hash.updateU32(value),
        .i64 => |value| hash.updateU64(@bitCast(value)),
        .u64 => |value| hash.updateU64(value),
        .f32 => |value| hash.updateU32(@bitCast(value)),
        .f64 => |value| hash.updateU64(@bitCast(value)),
    }
}
