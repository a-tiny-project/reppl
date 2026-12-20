const std = @import("std");
const builtin = @import("builtin");
const sys = @import("sys");

const path_filter = @import("filter.zig");
const source_map = @import("map.zig");

const perf_context_threshold: usize = std.math.maxInt(usize) - 4095;

pub const default_source_scope = [_][]const u8{"%"};

pub const Scope = struct {
    patterns: []const []const u8 = &default_source_scope,
    allow_system_sources: bool = true,
};

pub const ResolveError = error{UnsupportedTarget} ||
    std.debug.SelfInfoError ||
    std.mem.Allocator.Error;

pub fn resolveSelfAddress(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    address: usize,
    scope: Scope,
) ResolveError!?*source_map.Line {
    if (comptime std.debug.SelfInfo == void) return error.UnsupportedTarget;
    return resolveAddress(allocator, map, try std.debug.getSelfDebugInfo(), address, scope);
}

pub fn resolveAddress(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    debug_info: *std.debug.SelfInfo,
    address: usize,
    scope: Scope,
) ResolveError!?*source_map.Line {
    if (comptime std.debug.SelfInfo == void) {
        return error.UnsupportedTarget;
    }

    if (map.findLineByAddress(address)) |line| return line;
    if (map.isUnresolved(address)) return null;

    const scratch = sys.allocator.debugInfoScratchAllocator();
    var text_arena_state = std.heap.ArenaAllocator.init(scratch);
    defer text_arena_state.deinit();

    var symbols = try std.ArrayList(std.debug.Symbol).initCapacity(scratch, 1);
    defer symbols.deinit(scratch);

    try debug_info.getSymbols(
        sys.stdio.debugIo(),
        scratch,
        text_arena_state.allocator(),
        address,
        true,
        &symbols,
    );

    const range = dwarfLineInterval(debug_info, address);
    const line = try resolveSymbolsWithRange(allocator, map, range, symbols.items, scope);
    if (line == null) map.markUnresolved(allocator, address) catch {};
    return line;
}

pub fn resolveSymbols(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    address: usize,
    symbols: []const std.debug.Symbol,
    scope: Scope,
) std.mem.Allocator.Error!?*source_map.Line {
    return resolveSymbolsWithRange(allocator, map, source_map.Interval.unit(address), symbols, scope);
}

pub fn resolveSymbolsWithRange(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    range: source_map.Interval,
    symbols: []const std.debug.Symbol,
    scope: Scope,
) std.mem.Allocator.Error!?*source_map.Line {
    for (symbols) |symbol| {
        const location = symbol.source_location orelse continue;
        if (try resolveLocationWithRange(allocator, map, range, location, scope)) |line| return line;
    }

    return null;
}

pub fn resolveLocation(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    address: usize,
    location: std.debug.SourceLocation,
    scope: Scope,
) std.mem.Allocator.Error!?*source_map.Line {
    return resolveLocationWithRange(allocator, map, source_map.Interval.unit(address), location, scope);
}

pub fn resolveLocationWithRange(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    range: source_map.Interval,
    location: std.debug.SourceLocation,
    scope: Scope,
) std.mem.Allocator.Error!?*source_map.Line {
    if (location.line == 0) return null;
    const in_scope = path_filter.fileMatchesScopeNormalized(location.file_name, scope.patterns, scope.allow_system_sources);
    if (!in_scope) return null;
    return try map.addRange(allocator, location.file_name, location.line, range);
}

pub fn resolveSample(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    sample: source_map.Sample,
    scope: Scope,
) ResolveError!void {
    if (comptime std.debug.SelfInfo == void) return error.UnsupportedTarget;
    try resolveSelfAddressBestEffort(allocator, map, sample.ip, scope);
    for (sample.callchain) |pc| {
        if (pc == 0 or pc >= perf_context_threshold) continue;
        try resolveSelfAddressBestEffort(allocator, map, pc -| 1, scope);
    }
}

fn resolveSelfAddressBestEffort(
    allocator: std.mem.Allocator,
    map: *source_map.Index,
    address: usize,
    scope: Scope,
) ResolveError!void {
    if (address == 0 or address >= perf_context_threshold) return;
    _ = resolveSelfAddress(allocator, map, address, scope) catch |err| switch (err) {
        error.OutOfMemory, error.UnsupportedTarget => return err,
        else => {
            map.markUnresolved(allocator, address) catch {};
            return;
        },
    };
}

fn orderU64(context: u64, item: u64) std.math.Order {
    return std.math.order(context, item);
}

fn dwarfLineInterval(debug_info: *std.debug.SelfInfo, address: usize) source_map.Interval {
    const fallback = source_map.Interval.unit(address);
    if (comptime builtin.os.tag != .linux) return fallback;
    if (comptime !@hasField(std.debug.SelfInfo, "modules") or
        !@hasField(std.debug.SelfInfo, "ranges") or
        !@hasField(std.debug.SelfInfo, "rwlock"))
    {
        return fallback;
    }

    const io = sys.stdio.debugIo();
    debug_info.rwlock.lockSharedUncancelable(io);
    defer debug_info.rwlock.unlockShared(io);

    const module_index = for (debug_info.ranges.items) |range| {
        if (address >= range.start and address < range.start + range.len) break range.module_index;
    } else return fallback;
    const module = &debug_info.modules.items[module_index];
    if (address < module.load_offset) return fallback;
    const vaddr: u64 = @intCast(address - module.load_offset);

    const loaded_elf_or_err = &(module.loaded_elf orelse return fallback);
    const loaded_elf = if (loaded_elf_or_err.*) |*elf| elf else |_| return fallback;
    if (loaded_elf.dwarf != .ok) return fallback;
    const dwarf = &(loaded_elf.file.dwarf orelse return fallback);

    for (dwarf.compile_unit_list.items) |*cu| {
        const slc = &(cu.src_loc_cache orelse continue);
        const keys = slc.line_table.keys();
        const values = slc.line_table.values();
        if (keys.len == 0) continue;
        if (cu.pc_range) |pc_range| {
            if (vaddr < pc_range.start or vaddr >= pc_range.end) continue;
        }
        const upper = std.sort.upperBound(u64, keys, vaddr, orderU64);
        if (upper == 0) continue;
        const entry_idx = upper - 1;
        const entry = values[entry_idx];
        if (entry.isInvalid()) continue;

        var start_idx = entry_idx;
        while (start_idx > 0) {
            const prev = values[start_idx - 1];
            if (prev.isInvalid() or prev.line != entry.line or prev.file != entry.file) break;
            start_idx -= 1;
        }
        var end_idx = entry_idx + 1;
        while (end_idx < keys.len) {
            const next = values[end_idx];
            if (next.isInvalid() or next.line != entry.line or next.file != entry.file) break;
            end_idx += 1;
        }
        if (end_idx >= keys.len) continue;
        const start_vaddr = keys[start_idx];
        const end_vaddr = keys[end_idx];
        if (end_vaddr <= start_vaddr) continue;
        const base = std.math.add(usize, module.load_offset, std.math.cast(usize, start_vaddr) orelse continue) catch continue;
        const limit = std.math.add(usize, module.load_offset, std.math.cast(usize, end_vaddr) orelse continue) catch continue;
        if (base <= address and address < limit) {
            return .{ .base = base, .limit = limit };
        }
    }
    return fallback;
}

noinline fn probeSpanAddress() usize {
    var acc: u64 = 1;
    std.mem.doNotOptimizeAway(&acc);
    acc = acc *% 6364136223846793005 +% 1442695040888963407;
    std.mem.doNotOptimizeAway(&acc);
    return @returnAddress();
}
