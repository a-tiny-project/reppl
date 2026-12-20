const std = @import("std");
const root = @import("../../../root.zig");
const addressing = @import("../address/root.zig");
const format = @import("../format.zig");
const parser = @import("../parser.zig");
const relocation = @import("../relocation/root.zig");
const context_mod = @import("context.zig");

const Allocator = std.mem.Allocator;
const incremental = root.incremental;
const model = root.model;
const ContributionRecord = incremental.ContributionRecord;
const ObjectFile = parser.ObjectFile;
const SectionHeader = format.SectionHeader;
const Rela = format.Rela;
const sectionBytes = format.sectionBytes;
const DirectRelocationContext = context_mod.DirectRelocationContext;
const DirectRelocationTarget = context_mod.DirectRelocationTarget;

pub fn relocatedPayloadAlloc(
    allocator: Allocator,
    context: *const DirectRelocationContext,
    contribution: ContributionRecord,
    object: ObjectFile,
    recorded_index: usize,
    section: SectionHeader,
    relocations: []const Rela,
) model.Error!?[]u8 {
    const bytes = try sectionBytes(object.bytes, section);
    const payload = try allocator.dupe(u8, bytes);
    var keep_payload = false;
    defer if (!keep_payload) allocator.free(payload);

    const resolver = DirectResolver{
        .context = context,
        .object = &object,
        .section_index = contribution.ordinal,
        .recorded_index = recorded_index,
    };
    for (relocations, 0..) |entry, relocation_index| {
        if (relocation.isNone(entry)) continue;
        if (relocation.isRelaxedTlsRuntimeResolver(object, relocations, relocation_index)) continue;
        const applied = relocation.applyOne(&resolver, payload, payload.len, contribution.address, 0, entry) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return null,
        };
        if (!applied) return null;
    }

    keep_payload = true;
    return payload;
}

pub const DirectResolver = struct {
    context: *const DirectRelocationContext,
    object: *const ObjectFile,
    section_index: usize,
    recorded_index: usize,

    pub fn target(self: *const DirectResolver, symbol_index: usize, entry: Rela, need: relocation.Need) model.Error!?addressing.Target {
        const object = self.object;
        switch (need) {
            .address => {
                const symbol = object.symbols[symbol_index];
                if (symbol.isSection() and entry.addend >= 0) {
                    if (symbol.definedSectionIndex(object.sections.len)) |section_index| {
                        if (self.context.mergePieceAddress(object.name, self.recorded_index, section_index, @intCast(entry.addend))) |piece_address| {
                            return .{ .address = piece_address, .addend = 0, .size = 0 };
                        }
                    }
                }
                const resolved = directRelocationTarget(self.context, object.*, self.recorded_index, symbol_index) orelse return null;
                return .{ .address = resolved.address, .addend = entry.addend, .size = 0 };
            },
            .size => {
                const resolved = directRelocationTarget(self.context, object.*, self.recorded_index, symbol_index) orelse return null;
                return .{ .address = 0, .addend = entry.addend, .size = resolved.size };
            },
            .thread_offset => {
                const offset = directThreadOffset(self.context, object.*, self.recorded_index, symbol_index) orelse return null;
                return .{ .address = offset, .addend = entry.addend, .size = 0 };
            },
        }
    }

    pub fn gotSlot(self: *const DirectResolver, symbol_index: usize) model.Error!?u64 {
        return self.context.gotSlotAddress(self.object.*, self.recorded_index, symbol_index);
    }

    pub fn canRelaxGot(_: *const DirectResolver, _: usize, _: relocation.relax.GotRewrite) bool {
        return true;
    }

    pub fn isDynamicTls(_: *const DirectResolver, _: usize) bool {
        return false;
    }

    pub fn tlsGotSlot(_: *const DirectResolver, _: usize) model.Error!?u64 {
        return null;
    }

    pub fn threadPointerOffset(self: *const DirectResolver) u64 {
        const segment = self.context.tls orelse return 0;
        return segment.threadPointerOffset();
    }

    pub fn tlsAlignment(self: *const DirectResolver) u64 {
        const segment = self.context.tls orelse return 1;
        return segment.alignment;
    }
};

fn directThreadOffset(
    context: *const DirectRelocationContext,
    object: ObjectFile,
    recorded_index: usize,
    symbol_index: usize,
) ?u64 {
    const segment = context.tls orelse return null;
    const symbol = object.symbols[symbol_index];
    if (symbol.binding() != std.elf.STB_LOCAL) {
        const external = context.externalTarget(symbol.name) orelse return if (symbol.isWeakUndefined()) 0 else null;
        return segment.offsetOf(external.address);
    }
    if (symbol.isUndefined() or symbol.isCommon() or symbol.isAbsolute()) return null;
    if (!addressing.symbolIsTls(object, symbol)) return null;
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return null;
    const contribution = context.contributionForSection(object.name, recorded_index, section_index) orelse return null;
    return segment.offsetOf(@as(i128, contribution.address) + symbol.value);
}

fn directRelocationTarget(
    context: *const DirectRelocationContext,
    object: ObjectFile,
    recorded_index: usize,
    symbol_index: usize,
) ?DirectRelocationTarget {
    if (symbol_index >= object.symbols.len) return null;
    const symbol = object.symbols[symbol_index];
    if (symbol.binding() != std.elf.STB_LOCAL) {
        return context.externalTarget(symbol.name) orelse if (symbol.isWeakUndefined()) .{
            .address = 0,
            .size = 0,
        } else null;
    }
    if (symbol.isUndefined() or symbol.isCommon()) return null;
    if (symbol.kind() == std.elf.STT_GNU_IFUNC) return null;
    if (symbol.isAbsolute()) return .{
        .address = @as(i64, @bitCast(symbol.value)),
        .size = symbol.size,
    };
    const section_index = symbol.definedSectionIndex(object.sections.len) orelse return null;
    if (context.contributionForSection(object.name, recorded_index, section_index)) |contribution| {
        return .{
            .address = @as(i128, @intCast(contribution.address)) + @as(i128, @intCast(symbol.value)),
            .size = symbol.size,
        };
    }
    const piece_address = context.mergePieceAddress(object.name, recorded_index, section_index, symbol.value) orelse return null;
    return .{
        .address = piece_address,
        .size = symbol.size,
    };
}
