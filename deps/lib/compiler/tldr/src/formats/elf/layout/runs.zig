const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const OutputSectionKind = elf.output_section.OutputSectionKind;
const SectionHeader = elf.format.SectionHeader;

const unranked: u32 = 65536;
const set_flag_mask: u64 = std.elf.SHF_WRITE | std.elf.SHF_EXECINSTR | std.elf.SHF_TLS;

pub fn grouped(kind: OutputSectionKind, name: []const u8) bool {
    return ordersByPriority(kind) or elf.addressing.isCIdentifier(name);
}

fn ordersByPriority(kind: OutputSectionKind) bool {
    return kind == .init_array or kind == .fini_array;
}

pub fn priority(name: []const u8) u32 {
    const dot = std.mem.lastIndexOfScalar(u8, name, '.') orelse return unranked;
    if (dot == 0) return unranked;
    const value = std.fmt.parseInt(u32, name[dot + 1 ..], 10) catch return unranked;
    return @min(value, unranked);
}

fn mergeSectionType(existing: u32, incoming: u32) u32 {
    if (existing == incoming) return existing;
    if (existing == std.elf.SHT_NOBITS) return incoming;
    if (incoming == std.elf.SHT_NOBITS) return existing;
    return std.elf.SHT_PROGBITS;
}

pub const Run = struct {
    name: []const u8,
    kind: OutputSectionKind,
    is_named_set: bool,
    flags: u64,
    section_type: u32,
    output_index: usize = 0,
    key: u32,

    pub fn placementAfter(self: Run) OutputSectionKind {
        if ((self.flags & std.elf.SHF_TLS) != 0) {
            return if (self.section_type == std.elf.SHT_NOBITS) .tbss else .tdata;
        }
        if (self.section_type == std.elf.SHT_NOBITS) return .bss;
        if ((self.flags & std.elf.SHF_WRITE) != 0) return .igot;
        if ((self.flags & std.elf.SHF_EXECINSTR) != 0) return .iplt;
        return .rela_iplt;
    }
};

pub const Member = struct {
    run: u32,
    object_index: u32,
    section_index: u32,
};

pub const Runs = struct {
    names: std.StringHashMapUnmanaged(u32) = .empty,
    list: std.ArrayListUnmanaged(Run) = .empty,
    members: std.ArrayListUnmanaged(Member) = .empty,
    named_set_count: usize = 0,

    pub fn deinit(self: *Runs, allocator: Allocator) void {
        self.members.deinit(allocator);
        self.list.deinit(allocator);
        self.names.deinit(allocator);
    }

    pub fn add(
        self: *Runs,
        allocator: Allocator,
        name: []const u8,
        member_kind: OutputSectionKind,
        section: SectionHeader,
        object_index: usize,
        section_index: usize,
    ) model.Error!void {
        try self.list.ensureUnusedCapacity(allocator, 1);
        const is_named_set = elf.addressing.isCIdentifier(name);
        const member_flags = std.elf.SHF_ALLOC | (section.flags & set_flag_mask);
        const entry = try self.names.getOrPut(allocator, name);
        if (!entry.found_existing) {
            const index = std.math.cast(u32, self.list.items.len) orelse return error.InvalidObject;
            entry.value_ptr.* = index;
            self.list.appendAssumeCapacity(.{
                .name = name,
                .kind = member_kind,
                .is_named_set = is_named_set,
                .flags = member_flags,
                .section_type = section.section_type,
                .key = if (ordersByPriority(member_kind)) priority(name) else unranked + 1 + index,
            });
            if (is_named_set) self.named_set_count += 1;
        } else {
            const run = &self.list.items[entry.value_ptr.*];
            if (run.is_named_set) {
                run.flags |= member_flags;
                run.section_type = mergeSectionType(run.section_type, section.section_type);
            } else {
                run.kind = run.kind.holding(member_kind) orelse return error.SetSpansOutputSections;
            }
        }
        try self.members.append(allocator, .{
            .run = entry.value_ptr.*,
            .object_index = std.math.cast(u32, object_index) orelse return error.InvalidObject,
            .section_index = std.math.cast(u32, section_index) orelse return error.InvalidObject,
        });
    }

    pub fn order(self: *Runs) void {
        std.mem.sortUnstable(Member, self.members.items, self, before);
    }

    pub fn outputIndex(self: Runs, member: Member) usize {
        return self.list.items[member.run].output_index;
    }

    fn before(self: *Runs, left: Member, right: Member) bool {
        const left_key = self.list.items[left.run].key;
        const right_key = self.list.items[right.run].key;
        if (left_key != right_key) return left_key < right_key;
        if (left.object_index != right.object_index) return left.object_index < right.object_index;
        return left.section_index < right.section_index;
    }
};
