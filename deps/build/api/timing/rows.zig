const std = @import("std");
const balance = @import("balance.zig");

pub const header_v1 = "tiny-timing-rows-v1";
pub const header = "tiny-timing-rows-v2";

pub const Shard = struct {
    index: usize,
    count: usize,
    selected: usize,
};

pub const Warmup = struct {
    name: []const u8,
    ns: u64,
};

pub const Record = struct {
    status: []const u8,
    test_ns: u64,
    teardown_ns: u64,
    name: []const u8,
    cpu_ns: ?u64 = null,
    off_cpu_ns: ?u64 = null,
    voluntary_csw: ?u64 = null,
    involuntary_csw: ?u64 = null,
};

pub fn writeHeader(writer: *std.Io.Writer, shard: Shard) !void {
    std.debug.assert(shard.index < shard.count);
    std.debug.assert(shard.count <= balance.max_shards);
    std.debug.assert(shard.selected <= balance.max_tests);
    try writer.print("{s}\t{d}\t{d}\t{d}\n", .{ header, shard.index, shard.count, shard.selected });
}

pub fn writeWarmup(writer: *std.Io.Writer, warmup: Warmup) !void {
    std.debug.assert(warmup.name.len > 0);
    std.debug.assert(std.mem.indexOfScalar(u8, warmup.name, '\n') == null);
    try writer.print("warmup\t{d}\t{s}\n", .{ warmup.ns, warmup.name });
}

pub fn writeRecord(writer: *std.Io.Writer, record: Record) !void {
    std.debug.assert(record.name.len > 0);
    std.debug.assert(record.status.len > 0);
    std.debug.assert(std.mem.indexOfScalar(u8, record.name, '\n') == null);
    std.debug.assert(std.mem.indexOfScalar(u8, record.status, '\t') == null);
    std.debug.assert(std.mem.indexOfScalar(u8, record.status, '\n') == null);
    try writer.print("test\t{s}\t{d}\t{d}\t", .{
        record.status,
        record.test_ns,
        record.teardown_ns,
    });
    try writeOptionalNumber(writer, record.cpu_ns);
    try writer.writeByte('\t');
    try writeOptionalNumber(writer, record.off_cpu_ns);
    try writer.writeByte('\t');
    try writeOptionalNumber(writer, record.voluntary_csw);
    try writer.writeByte('\t');
    try writeOptionalNumber(writer, record.involuntary_csw);
    try writer.print("\t{s}\n", .{record.name});
}

fn writeOptionalNumber(writer: *std.Io.Writer, value: ?u64) !void {
    if (value) |n| {
        try writer.print("{d}", .{n});
    } else {
        try writer.writeByte('-');
    }
}

pub const ParseError = error{ MissingHeader, InvalidHeader, InvalidLine, TooManyRecords };

pub const Parsed = struct {
    shard: Shard,
    warmups: []const Warmup,
    records: []const Record,
};

const Version = enum { v1, v2 };

pub fn parse(text: []const u8, warmups: []Warmup, records: []Record) ParseError!Parsed {
    std.debug.assert(warmups.len <= balance.max_tests);
    std.debug.assert(records.len <= balance.max_tests);
    var lines = std.mem.splitScalar(u8, text, '\n');
    const first = lines.next().?;
    if (first.len == 0) return error.MissingHeader;
    var fields = std.mem.splitScalar(u8, first, '\t');
    const tag = fields.next() orelse "";
    const version: Version = if (std.mem.eql(u8, tag, header))
        .v2
    else if (std.mem.eql(u8, tag, header_v1))
        .v1
    else
        return error.InvalidHeader;
    const shard = Shard{
        .index = try number(fields.next(), error.InvalidHeader),
        .count = try number(fields.next(), error.InvalidHeader),
        .selected = try number(fields.next(), error.InvalidHeader),
    };
    if (fields.next() != null or shard.count == 0 or shard.count > balance.max_shards or
        shard.index >= shard.count) return error.InvalidHeader;
    var warmup_count: usize = 0;
    var record_count: usize = 0;
    while (lines.next()) |line| {
        if (line.len == 0) {
            if (lines.peek() == null) break;
            return error.InvalidLine;
        }
        var parts = std.mem.splitScalar(u8, line, '\t');
        const kind = parts.next().?;
        if (std.mem.eql(u8, kind, "warmup")) {
            if (warmup_count == warmups.len) return error.TooManyRecords;
            const ns = try number(parts.next(), error.InvalidLine);
            warmups[warmup_count] = .{ .ns = ns, .name = parts.rest() };
            warmup_count += 1;
        } else if (std.mem.eql(u8, kind, "test")) {
            if (record_count == records.len) return error.TooManyRecords;
            const status = parts.next() orelse return error.InvalidLine;
            const test_ns = try number(parts.next(), error.InvalidLine);
            const teardown_ns = try number(parts.next(), error.InvalidLine);
            var cpu_ns: ?u64 = null;
            var off_cpu_ns: ?u64 = null;
            var voluntary_csw: ?u64 = null;
            var involuntary_csw: ?u64 = null;
            if (version == .v2) {
                cpu_ns = try optionalNumber(parts.next(), error.InvalidLine);
                off_cpu_ns = try optionalNumber(parts.next(), error.InvalidLine);
                voluntary_csw = try optionalNumber(parts.next(), error.InvalidLine);
                involuntary_csw = try optionalNumber(parts.next(), error.InvalidLine);
            }
            const name = parts.rest();
            if (status.len == 0 or name.len == 0) return error.InvalidLine;
            records[record_count] = .{
                .status = status,
                .test_ns = test_ns,
                .teardown_ns = teardown_ns,
                .name = name,
                .cpu_ns = cpu_ns,
                .off_cpu_ns = off_cpu_ns,
                .voluntary_csw = voluntary_csw,
                .involuntary_csw = involuntary_csw,
            };
            record_count += 1;
        } else return error.InvalidLine;
    }
    std.debug.assert(warmup_count <= warmups.len);
    std.debug.assert(record_count <= records.len);
    return .{
        .shard = shard,
        .warmups = warmups[0..warmup_count],
        .records = records[0..record_count],
    };
}

fn number(field: ?[]const u8, comptime failure: anytype) @TypeOf(failure)!u64 {
    const text = field orelse return failure;
    return std.fmt.parseUnsigned(u64, text, 10) catch failure;
}

fn optionalNumber(field: ?[]const u8, comptime failure: anytype) @TypeOf(failure)!?u64 {
    const text = field orelse return failure;
    if (std.mem.eql(u8, text, "-")) return null;
    return std.fmt.parseUnsigned(u64, text, 10) catch failure;
}
