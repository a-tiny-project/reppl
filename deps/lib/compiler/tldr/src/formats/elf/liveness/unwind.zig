const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const state = @import("state.zig");
const symbols = @import("symbols.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const GlobalSymbol = elf.layout.GlobalSymbol;
const ObjectFile = elf.parser.ObjectFile;
const Rela = elf.format.Rela;
const SectionRef = elf.parser.SectionRef;
const State = state.State;
const sectionDiscarded = elf.section_state.sectionDiscarded;

pub const Frames = struct {
    references: std.ArrayListUnmanaged(Reference) = .empty,

    const Reference = struct {
        object_index: u32,
        section_index: u32,
        symbol_index: u32,

        fn before(_: void, left: Reference, right: Reference) bool {
            if (left.object_index != right.object_index) return left.object_index < right.object_index;
            return left.section_index < right.section_index;
        }

        fn order(section_ref: SectionRef, reference: Reference) std.math.Order {
            const by_object = std.math.order(section_ref.object_index, reference.object_index);
            if (by_object != .eq) return by_object;
            return std.math.order(section_ref.section_index, reference.section_index);
        }
    };

    const Scanner = struct {
        frames: *Frames,
        allocator: Allocator,
        objects: []const ObjectFile,
        globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
        shared_symbols: *const std.StringHashMapUnmanaged(void),
        live: *State,
        options: model.LinkOptions,
        object_index: usize,

        pub fn always(self: *Scanner, relocation: Rela) model.Error!void {
            try symbols.mark(
                self.objects,
                self.globals,
                self.shared_symbols,
                self.live,
                .{ .object_index = self.object_index, .symbol_index = relocation.symbolIndex() },
                self.options,
            );
        }

        pub fn withFunction(self: *Scanner, function_section: usize, relocation: Rela) model.Error!void {
            try self.frames.references.append(self.allocator, .{
                .object_index = std.math.cast(u32, self.object_index) orelse return error.InvalidObject,
                .section_index = std.math.cast(u32, function_section) orelse return error.InvalidObject,
                .symbol_index = relocation.symbolIndex(),
            });
        }
    };

    pub fn scan(
        allocator: Allocator,
        objects: []const ObjectFile,
        globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
        shared_symbols: *const std.StringHashMapUnmanaged(void),
        live: *State,
        options: model.LinkOptions,
    ) model.Error!Frames {
        var self: Frames = .{};
        errdefer self.deinit(allocator);
        for (objects, 0..) |object, object_index| {
            var scanner: Scanner = .{
                .frames = &self,
                .allocator = allocator,
                .objects = objects,
                .globals = globals,
                .shared_symbols = shared_symbols,
                .live = live,
                .options = options,
                .object_index = object_index,
            };
            for (object.sections, 0..) |section, section_index| {
                if (!elf.ehframe.isSection(object, section_index, section)) continue;
                if (sectionDiscarded(object, section_index)) continue;
                state.keepSection(live, .{ .object_index = object_index, .section_index = section_index });
                try elf.ehframe.section.references(objects, object_index, section_index, globals, &scanner);
            }
        }
        std.mem.sortUnstable(Reference, self.references.items, {}, Reference.before);
        return self;
    }

    pub fn deinit(self: *Frames, allocator: Allocator) void {
        self.references.deinit(allocator);
    }

    pub fn mark(
        self: Frames,
        objects: []const ObjectFile,
        globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
        shared_symbols: *const std.StringHashMapUnmanaged(void),
        live: *State,
        section_ref: SectionRef,
        options: model.LinkOptions,
    ) model.Error!void {
        const start, const end = std.sort.equalRange(Reference, self.references.items, section_ref, Reference.order);
        for (self.references.items[start..end]) |reference| {
            try symbols.mark(
                objects,
                globals,
                shared_symbols,
                live,
                .{ .object_index = reference.object_index, .symbol_index = reference.symbol_index },
                options,
            );
        }
    }
};
