const std = @import("std");
const module_mod = @import("../module.zig");
const primitives = @import("primitives.zig");
const root = @import("root.zig");

const Allocator = std.mem.Allocator;
const Module = module_mod.Module;

pub const schema = "tiny.choir.discipline.receipt/v1";

pub const SiteWire = struct {
    symbol: []const u8,
    file: ?[]const u8 = null,
    line: u32 = 0,
    column: u32 = 0,
    block: u32 = 0,
    inst: u32 = 0,
};

pub const RestrictionWire = struct {
    restriction: []const u8,
    status: []const u8,
    reason: ?[]const u8 = null,
    site: ?SiteWire = null,
    bound: ?u64 = null,
};

pub const ClaimWire = struct {
    label: []const u8,
    owner: u32,
    status: []const u8,
    peak_stack_bytes: ?u64 = null,
    verified_stack_bytes: ?u64 = null,
    trusted_stack_bytes: ?u64 = null,
    peak_demand_bytes: ?u64 = null,
    ending_demand_bytes: ?u64 = null,
    entries: []const []const u8 = &.{},
    analyzed_functions: u32 = 0,
    restrictions: []const RestrictionWire,
};

pub const FootprintWire = struct {
    peak_stack_bytes: u64,
    verified_stack_bytes: u64,
    trusted_stack_bytes: u64,
    unmeasured_functions: u32,
};

pub const SummaryCountsWire = struct {
    functions: u32,
    instructions: u32,
    loops_total: u32,
    loops_proved: u32,
    loops_incomplete: u32,
    custody_resources: u32,
    custody_certificates_verified: u32,
    custody_faults: u32,
    phase_owners: u32,
    phase_sealed_owners: u32,
    phase_certificates_verified: u32,
    phase_faults: u32,
    recursive_cycles: u32,
    open_indirect_calls: u32,
    analyzed_roots: u32 = 0,
    missing_roots: u32 = 0,
};

pub const ReceiptWire = struct {
    schema: []const u8,
    producer: []const u8,
    status: []const u8,
    counts: SummaryCountsWire,
    footprint: FootprintWire,
    analyzed_roots: []const []const u8 = &.{},
    missing_roots: []const []const u8 = &.{},
    restrictions: []const RestrictionWire,
    claims: []const ClaimWire,
};

fn writeSite(jw: *std.json.Stringify, m: *const Module, site: primitives.Site) !void {
    try jw.beginObject();
    try jw.objectField("symbol");
    const sym_name = if (site.symbol < m.symbols.items.len) m.symbols.items[site.symbol].name else "";
    try jw.write(sym_name);
    if (m.locationOf(site.loc)) |loc| {
        try jw.objectField("file");
        try jw.write(loc.file);
        try jw.objectField("line");
        try jw.write(loc.line);
        try jw.objectField("column");
        try jw.write(loc.column);
    } else {
        try jw.objectField("file");
        try jw.write(null);
        try jw.objectField("line");
        try jw.write(@as(u32, 0));
        try jw.objectField("column");
        try jw.write(@as(u32, 0));
    }
    try jw.objectField("block");
    try jw.write(site.block);
    try jw.objectField("inst");
    try jw.write(site.inst);
    try jw.endObject();
}

fn writeRestriction(jw: *std.json.Stringify, m: *const Module, r: root.RestrictionResult) !void {
    try jw.beginObject();
    try jw.objectField("restriction");
    try jw.write(@tagName(r.restriction));
    try jw.objectField("status");
    try jw.write(@tagName(r.status));
    try jw.objectField("reason");
    if (r.reason) |why| try jw.write(@tagName(why)) else try jw.write(null);
    try jw.objectField("site");
    if (r.site) |s| try writeSite(jw, m, s) else try jw.write(null);
    try jw.objectField("bound");
    try jw.write(r.bound);
    try jw.endObject();
}

pub fn writeJson(
    writer: *std.Io.Writer,
    m: *const Module,
    analysis: *const root.Analysis,
    producer: []const u8,
) !void {
    var jw: std.json.Stringify = .{ .writer = writer };
    try jw.beginObject();
    try jw.objectField("schema");
    try jw.write(schema);
    try jw.objectField("producer");
    try jw.write(producer);
    try jw.objectField("status");
    try jw.write(@tagName(analysis.overallStatus()));

    var fn_count: u32 = 0;
    var inst_count: u32 = 0;
    var unmeasured: u32 = 0;
    var peak_stack: u64 = 0;
    var peak_trusted: u64 = 0;
    for (m.symbols.items, 0..) |sym, k| {
        if (sym.kind != .function or !analysis.isChecked(k)) continue;
        if (sym.def != module_mod.none) {
            fn_count += 1;
            inst_count += m.bodies.items[sym.def].instCount();
        }
        if (k < analysis.stack.depth.len) {
            if (!analysis.stack.measured[k]) unmeasured += 1;
            if (analysis.stack.depth[k] > peak_stack) {
                peak_stack = analysis.stack.depth[k];
                peak_trusted = analysis.stack.trusted[k];
            }
        }
    }

    var loops_total: u32 = 0;
    var loops_proved: u32 = 0;
    var loops_incomplete: u32 = 0;
    for (analysis.loops, 0..) |fl, k| {
        if (!analysis.isChecked(k)) continue;
        for (fl.loops) |l| {
            loops_total += 1;
            switch (l.bound) {
                .exact => loops_proved += 1,
                .incomplete => loops_incomplete += 1,
            }
        }
    }

    var recursive_cycles: u32 = 0;
    for (analysis.graph.cycles) |cycle| {
        for (cycle.members) |member| {
            if (analysis.isChecked(member)) {
                recursive_cycles += 1;
                break;
            }
        }
    }

    var open_indirect_calls: u32 = 0;
    for (analysis.graph.open_indirect_calls) |cs| {
        if (analysis.isChecked(cs.caller)) open_indirect_calls += 1;
    }

    var custody_resources: u32 = 0;
    var custody_certs: u32 = 0;
    var custody_faults: u32 = 0;
    for (analysis.custodies) |c| {
        custody_resources += @intCast(c.resources.len);
        custody_certs += @intCast(c.certificates.len);
        custody_faults += @intCast(c.faults.len);
    }

    var phase_certs: u32 = 0;
    for (analysis.phases.functions) |pf| {
        phase_certs += @intCast(pf.certificates.len);
    }

    try jw.objectField("counts");
    try jw.beginObject();
    try jw.objectField("functions");
    try jw.write(fn_count);
    try jw.objectField("instructions");
    try jw.write(inst_count);
    try jw.objectField("loops_total");
    try jw.write(loops_total);
    try jw.objectField("loops_proved");
    try jw.write(loops_proved);
    try jw.objectField("loops_incomplete");
    try jw.write(loops_incomplete);
    try jw.objectField("custody_resources");
    try jw.write(custody_resources);
    try jw.objectField("custody_certificates_verified");
    try jw.write(custody_certs);
    try jw.objectField("custody_faults");
    try jw.write(custody_faults);
    try jw.objectField("phase_owners");
    try jw.write(@as(u32, @intCast(analysis.phases.owners.len)));
    try jw.objectField("phase_sealed_owners");
    try jw.write(@as(u32, @intCast(analysis.phases.sealed_owners.len)));
    try jw.objectField("phase_certificates_verified");
    try jw.write(phase_certs);
    try jw.objectField("phase_faults");
    try jw.write(@as(u32, @intCast(analysis.phases.faults.len)));
    try jw.objectField("recursive_cycles");
    try jw.write(recursive_cycles);
    try jw.objectField("open_indirect_calls");
    try jw.write(open_indirect_calls);
    try jw.objectField("analyzed_roots");
    try jw.write(@as(u32, @intCast(analysis.analyzed_roots.len)));
    try jw.objectField("missing_roots");
    try jw.write(@as(u32, @intCast(analysis.missing_roots.len)));
    try jw.endObject();

    try jw.objectField("footprint");
    try jw.beginObject();
    try jw.objectField("peak_stack_bytes");
    try jw.write(peak_stack);
    try jw.objectField("verified_stack_bytes");
    try jw.write(peak_stack -| peak_trusted);
    try jw.objectField("trusted_stack_bytes");
    try jw.write(peak_trusted);
    try jw.objectField("unmeasured_functions");
    try jw.write(unmeasured);
    try jw.endObject();

    try jw.objectField("analyzed_roots");
    try jw.beginArray();
    for (analysis.analyzed_roots) |name| try jw.write(name);
    try jw.endArray();

    try jw.objectField("missing_roots");
    try jw.beginArray();
    for (analysis.missing_roots) |name| try jw.write(name);
    try jw.endArray();

    try jw.objectField("restrictions");
    try jw.beginArray();
    for (analysis.baseline) |r| try writeRestriction(&jw, m, r);
    try jw.endArray();

    try jw.objectField("claims");
    try jw.beginArray();
    for (analysis.claims) |cv| {
        try jw.beginObject();
        try jw.objectField("label");
        try jw.write(cv.label);
        try jw.objectField("owner");
        try jw.write(cv.owner);
        try jw.objectField("status");
        try jw.write(@tagName(cv.status));
        try jw.objectField("peak_stack_bytes");
        try jw.write(cv.peak_stack_bytes);
        try jw.objectField("verified_stack_bytes");
        try jw.write(cv.verified_stack_bytes);
        try jw.objectField("trusted_stack_bytes");
        try jw.write(cv.trusted_stack_bytes);
        try jw.objectField("peak_demand_bytes");
        try jw.write(cv.peak_demand_bytes);
        try jw.objectField("ending_demand_bytes");
        try jw.write(cv.ending_demand_bytes);
        try jw.objectField("entries");
        try jw.beginArray();
        for (cv.entries) |sym_id| {
            const sym_name = if (sym_id < m.symbols.items.len) m.symbols.items[sym_id].name else "";
            try jw.write(sym_name);
        }
        try jw.endArray();
        try jw.objectField("analyzed_functions");
        try jw.write(cv.analyzed_functions);
        try jw.objectField("restrictions");
        try jw.beginArray();
        for (cv.restrictions) |r| try writeRestriction(&jw, m, r);
        try jw.endArray();
        try jw.endObject();
    }
    try jw.endArray();

    try jw.endObject();
}

pub fn parseJson(allocator: Allocator, bytes: []const u8) !std.json.Parsed(ReceiptWire) {
    const parsed = try std.json.parseFromSlice(ReceiptWire, allocator, bytes, .{ .ignore_unknown_fields = true });
    if (!std.mem.eql(u8, parsed.value.schema, schema)) {
        parsed.deinit();
        return error.SchemaMismatch;
    }
    return parsed;
}
