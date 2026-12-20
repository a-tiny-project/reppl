const runtime = @import("runtime.zig");
const abi = @import("operation_abi.zig");
const refusal_data = @import("refusal_data.zig");

pub const name = refusal_data.nameOf;
pub const nameOf = refusal_data.nameFromSlice;

pub fn of(record: runtime.Record, terminal: ?anyerror) abi.Refusal {
    var out: abi.Refusal = .{};
    if (terminal) |err| out.error_name = refusal_data.nameFromSlice(@errorName(err));
    if (record.exhaustion) |found| {
        out.exhausted_region = @backingInt(found.region);
        out.exhausted_limit = found.limit;
        out.exhausted_in_use = found.in_use;
        out.exhausted_request = found.request;
        out.exhausted_module = found.module_bytes;
        out.exhausted_segment = refusal_data.nameFromSlice(found.segment orelse "");
    }
    if (record.uncarried) |term| {
        out.uncarried_key_bytes = term.key_bytes;
        out.uncarried_start = term.start;
        out.uncarried_end = term.end;
        const excerpt = @min(term.key_bytes, out.uncarried_key.len);
        @memcpy(out.uncarried_key[0..excerpt], term.key[0..excerpt]);
    }
    if (record.refusal) |refusal| {
        out.stage = @backingInt(refusal.stage);
        out.accy = refusal_data.of(refusal.accy);
        out.error_name = refusal_data.nameFromSlice(@errorName(if (refusal.cause) |cause| cause.err else refusal.err));
        if (refusal.cause) |cause| {
            if (cause.operation) |operation| {
                out.operation_present = 1;
                out.operation = refusal_data.nameOf(operation);
            }
            if (cause.function) |function| {
                out.function_present = 1;
                out.function = refusal_data.nameOf(function);
            }
            if (cause.symbol) |symbol| {
                out.symbol_present = 1;
                out.symbol = refusal_data.nameOf(symbol);
            }
            if (cause.detail) |detail| {
                out.detail_present = 1;
                out.detail = refusal_data.messageOf(detail);
            }
        }
    }
    return out;
}
