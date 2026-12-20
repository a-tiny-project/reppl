const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");
const groups = @import("groups.zig");
const roots = @import("roots.zig");
const state = @import("state.zig");
const symbols = @import("symbols.zig");
const unwind = @import("unwind.zig");

const Allocator = std.mem.Allocator;
const model = root.model;

const GlobalSymbol = elf.layout.GlobalSymbol;
const ObjectFile = elf.parser.ObjectFile;

pub fn discardUnreachable(
    allocator: Allocator,
    objects: []ObjectFile,
    shared_libraries: []const elf.shared.SharedLibrary,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    options: model.LinkOptions,
) model.Error!void {
    var live = try state.init(allocator, objects);
    defer state.deinit(&live, allocator);

    var shared_symbols: std.StringHashMapUnmanaged(void) = .{};
    defer shared_symbols.deinit(allocator);
    for (shared_libraries) |lib| {
        for (lib.symbols) |sym| {
            try shared_symbols.put(allocator, sym.name, {});
        }
    }

    const entry: ?GlobalSymbol = if (options.entry_symbol.len != 0)
        globals.get(options.entry_symbol) orelse if (options.output_kind != .shared_library)
            return error.MissingEntrySymbol
        else
            null
    else
        null;

    var group_memberships = try elf.group.Index.init(allocator, objects);
    defer group_memberships.deinit(allocator);

    try roots.markReserved(objects, &live);
    try roots.markRetained(objects, &live);
    var frames = try unwind.Frames.scan(allocator, objects, globals, &shared_symbols, &live, options);
    defer frames.deinit(allocator);
    if (entry) |entry_sym| {
        try symbols.mark(objects, globals, &shared_symbols, &live, entry_sym.ref, options);
    }
    if (options.export_dynamic or options.output_kind == .shared_library or shared_libraries.len != 0) {
        var it = globals.valueIterator();
        while (it.next()) |global| {
            const sym = objects[global.ref.object_index].symbols[global.ref.symbol_index];
            const visibility: std.elf.STV = @fromBackingInt(@as(u2, @truncate(sym.other)));
            if (visibility != .DEFAULT and visibility != .PROTECTED) continue;
            if (options.export_dynamic or options.output_kind == .shared_library or shared_symbols.contains(sym.name)) {
                try symbols.mark(objects, globals, &shared_symbols, &live, global.ref, options);
            }
        }
    }

    var next: usize = 0;
    while (next < live.pending.items.len) : (next += 1) {
        const section_ref = live.pending.items[next];
        try groups.mark(objects, &group_memberships, &live, section_ref);
        try symbols.markRelocationTargets(objects, globals, &shared_symbols, &live, section_ref, options);
        try frames.mark(objects, globals, &shared_symbols, &live, section_ref, options);
    }

    try state.discardUnmarked(&live, allocator, objects);
}
