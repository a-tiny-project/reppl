const std = @import("std");
const root = @import("../../root.zig");
const macho = @import("root.zig");
const Allocator = std.mem.Allocator;
const Error = root.Error;
const Policy = root.model.MachOExecutablePolicy;
const alloc_phase = @import("alloc_phase");

pub const vm_page_bytes = 16384;
pub const wrapper_bytes = 20;
pub const source_region_count = 7;
pub const descriptor_bytes = 24;
pub const thread_bootstrap = "__tlv_bootstrap";
const variables = 5;
const images = 6;
const relro_segment: u8 = 2;
const segment_read_only: u32 = 0x10;
const zeroed_images = 7;

pub const Linkedit = struct {
    rebases: u32,
    binds: u32,
    symbols: u32,
    strings: u32,
    signature: u32,

    const format = @import("macho");
    const symbol_bytes: u32 = @intCast(format.symbol_bytes);
    const dyld_bytes = 48;
    pub const command_bytes = dyld_bytes + format.symtab_command_bytes;

    pub fn place(start: u64, rebase_bytes: usize, bind_bytes: usize, symbol_count: usize, string_bytes: usize) Error!Linkedit {
        const binds = try aligned(try add(start, rebase_bytes), 8);
        const symbols = try aligned(try add(binds, bind_bytes), 8);
        const strings = try add(symbols, try multiply(symbol_count, symbol_bytes));
        const signature = try aligned(try add(strings, string_bytes), 16);
        return .{
            .rebases = try asU32(start),
            .binds = try asU32(binds),
            .symbols = try asU32(symbols),
            .strings = try asU32(strings),
            .signature = try asU32(signature),
        };
    }

    pub fn symbolOffset(self: Linkedit, index: usize) usize {
        return self.symbols + index * symbol_bytes;
    }

    pub fn writeCommands(self: Linkedit, out: []u8, at: usize) void {
        command(out, at, 0x80000022, dyld_bytes);
        put(u32, out, at + 8, if (self.binds == self.rebases) 0 else self.rebases);
        put(u32, out, at + 12, self.binds - self.rebases);
        put(u32, out, at + 16, if (self.symbols == self.binds) 0 else self.binds);
        put(u32, out, at + 20, self.symbols - self.binds);
        const table = at + dyld_bytes;
        command(out, table, 2, format.symtab_command_bytes);
        put(u32, out, table + 8, self.symbols);
        put(u32, out, table + 12, @divExact(self.strings - self.symbols, symbol_bytes));
        put(u32, out, table + 16, self.strings);
        put(u32, out, table + 20, self.signature - self.strings);
    }

    pub fn writeTables(self: Linkedit, out: []u8, rebases: []const u8, binds: []const u8, strings: []const u8) void {
        @memcpy(out[self.rebases..][0..rebases.len], rebases);
        @memcpy(out[self.binds..][0..binds.len], binds);
        @memcpy(out[self.strings..][0..strings.len], strings);
    }
};

pub const ByteCounts = struct {
    initialized_text: u64 = 0,
    readonly_data: u64 = 0,
    writable_data: u64 = 0,
    startup_wrapper: u64 = wrapper_bytes,
    import_stubs: u64 = 0,
    relocated_data: u64 = 0,
    pointer_cells: u64 = 0,
    headers_commands: u64 = 0,
    symbols_strings: u64 = 0,
    fixup_streams: u64 = 0,
    signature: u64 = 0,
    file_padding: u64 = 0,
    file: u64 = 0,
    pagezero_reservation: u64 = 0,
    mapped_vm: u64 = 0,
    bss_reservation: u64 = 0,
    thread_descriptors: u64 = 0,
    thread_data: u64 = 0,
    thread_reservation: u64 = 0,

    pub fn ownedFileBytes(self: ByteCounts) u64 {
        return self.initialized_text + self.readonly_data + self.writable_data +
            self.startup_wrapper + self.import_stubs + self.relocated_data + self.pointer_cells +
            self.thread_descriptors + self.thread_data +
            self.headers_commands + self.symbols_strings + self.fixup_streams + self.signature + self.file_padding;
    }
};

const InputObject = struct {
    input: root.Input,
    object: macho.Object,
    text_offset: u64 = 0,
    const_offset: u64 = 0,
    data_offset: u64 = 0,
    bss_offset: u64 = 0,
    relocated_offset: u64 = 0,
    variables_offset: u64 = 0,
    images_offset: u64 = 0,
    zeroed_images_offset: u64 = 0,

    fn sectionOffset(self: InputObject, ordinal: usize) u64 {
        return switch (ordinal) {
            1 => self.text_offset,
            2 => self.const_offset,
            3 => self.data_offset,
            4 => self.bss_offset,
            5 => self.relocated_offset,
            6 => self.variables_offset,
            7 => self.images_offset,
            8 => self.zeroed_images_offset,
            else => unreachable,
        };
    }

    fn size(self: InputObject, index: usize) u64 {
        return if (index < self.object.sections.len) self.object.sections[index].size else 0;
    }
};
const SymbolRef = struct { input: usize, symbol: usize };
const OutputSymbol = struct { source: SymbolRef, string_offset: u32 };
const Target = union(macho.fixup.CellKind) { rebase: SymbolRef, bind: usize };
const Reach = enum { branch, page, page_offset, cell_page, cell_page_offset, variable_page, variable_page_offset };
const Role = enum { ordinary, variable, image, bootstrap };
const Site = struct { input: usize, offset: u64, reach: Reach, target: Target, addend: i64, slot: usize };
const Pointer = struct { input: usize, ordinal: usize, offset: u64, target: Target, addend: i64 };

pub const Layout = struct {
    options: root.LinkOptions,
    policy: Policy,
    objects: std.ArrayListUnmanaged(InputObject) = .empty,
    definitions: std.StringHashMapUnmanaged(SymbolRef) = .{},
    cells: std.ArrayListUnmanaged(Target) = .empty,
    cell_index: std.AutoHashMapUnmanaged(Target, usize) = .{},
    stubs: std.ArrayListUnmanaged(usize) = .empty,
    stub_index: std.AutoHashMapUnmanaged(usize, usize) = .{},
    sites: std.ArrayListUnmanaged(Site) = .empty,
    pointers: std.ArrayListUnmanaged(Pointer) = .empty,
    stubs_offset: u64 = 0,
    symbols: std.ArrayListUnmanaged(OutputSymbol) = .empty,
    strings: std.ArrayListUnmanaged(u8) = .empty,
    rebases: std.ArrayListUnmanaged(u8) = .empty,
    binds: std.ArrayListUnmanaged(u8) = .empty,
    symbol_groups: [3]u32 = @splat(0),
    entry: SymbolRef = undefined,
    counts: ByteCounts = .{},
    commands_bytes: u32 = 0,
    text_offset: u64 = 0,
    text_bytes: u64 = wrapper_bytes,
    const_offset: u64 = 0,
    const_bytes: u64 = 0,
    text_segment_bytes: u64 = 0,
    relro_offset: u64 = 0,
    relro_bytes: u64 = 0,
    relro_alignment_shift: u32 = 3,
    relro_segment_bytes: u64 = 0,
    data_offset: u64 = 0,
    data_bytes: u64 = 0,
    bss_offset: u64 = 0,
    bss_bytes: u64 = 0,
    data_alignment_shift: u32 = 3,
    bss_alignment_shift: u32 = 0,
    variables_offset: u64 = 0,
    variables_bytes: u64 = 0,
    images_offset: u64 = 0,
    images_bytes: u64 = 0,
    images_alignment_shift: u32 = 0,
    zeroed_images_offset: u64 = 0,
    zeroed_images_bytes: u64 = 0,
    zeroed_images_alignment_shift: u32 = 0,
    template_end: u64 = 0,
    data_segment_bytes: u64 = 0,
    data_segment_vm_bytes: u64 = 0,
    linkedit_offset: u64 = 0,
    linkedit: Linkedit = undefined,
    signature_plan: macho.signature.Plan = undefined,
    uuid_offset: usize = 0,

    pub fn init(allocator: Allocator, inputs: []const root.Input, options: root.LinkOptions) Error!Layout {
        const policy = try validatePolicy(options);
        if (inputs.len == 0) return error.NoAllocSections;
        var self: Layout = .{ .options = options, .policy = policy };
        errdefer self.deinit(allocator);
        for (inputs) |input| {
            try validateContainer(input.bytes);
            var object = try macho.parseObject(allocator, input.bytes);
            errdefer object.deinit(allocator);
            try validateSections(object);
            try validateSourceExtents(input.bytes, object);
            try self.objects.append(allocator, .{
                .input = input,
                .object = object,
            });
        }
        try self.indexSymbols(allocator);
        self.entry = self.definitions.get(options.entry_symbol) orelse return error.MissingEntrySymbol;
        const entry_symbol = self.objects.items[self.entry.input].object.symbols[self.entry.symbol];
        if (entry_symbol.section_index != 1) return error.MissingEntrySymbol;
        for (self.objects.items, 0..) |object, index| try self.collectSites(allocator, object, index);
        try self.refuseOverlap();
        try self.coverDescriptors();
        try self.collectOutputSymbols(allocator);
        try self.place();
        try self.makeStreams(allocator);
        try self.placeLinkedit();
        return self;
    }

    pub fn deinit(self: *Layout, allocator: Allocator) void {
        for (self.objects.items) |*object| object.object.deinit(allocator);
        self.objects.deinit(allocator);
        self.definitions.deinit(allocator);
        self.cells.deinit(allocator);
        self.cell_index.deinit(allocator);
        self.stubs.deinit(allocator);
        self.stub_index.deinit(allocator);
        self.sites.deinit(allocator);
        self.pointers.deinit(allocator);
        self.symbols.deinit(allocator);
        self.strings.deinit(allocator);
        self.rebases.deinit(allocator);
        self.binds.deinit(allocator);
        self.* = undefined;
    }

    pub fn byteCounts(self: *const Layout) ByteCounts {
        return self.counts;
    }

    pub fn requiredBytes(self: *const Layout) usize {
        return @intCast(self.counts.file);
    }

    pub fn write(self: *const Layout, out: []u8) Error!void {
        if (out.len != self.requiredBytes()) return error.InvalidRange;
        std.debug.assert(self.counts.file == self.counts.ownedFileBytes());
        @memset(out, 0);
        try self.writeHeaders(out);
        self.writeWrapper(out);
        for (self.objects.items) |input| {
            const text = sectionBytes(input.input.bytes, input.object.sections[0]);
            const readonly = sectionBytes(input.input.bytes, input.object.sections[1]);
            const writable = sectionBytes(input.input.bytes, input.object.sections[2]);
            @memcpy(out[@intCast(input.text_offset)..][0..text.len], text);
            @memcpy(out[@intCast(input.const_offset)..][0..readonly.len], readonly);
            @memcpy(out[@intCast(input.data_offset)..][0..writable.len], writable);
            if (input.object.sections.len >= 5) {
                const relocated = sectionBytes(input.input.bytes, input.object.sections[4]);
                @memcpy(out[@intCast(input.relocated_offset)..][0..relocated.len], relocated);
            }
            if (input.object.sections.len == 8) {
                const descriptors = sectionBytes(input.input.bytes, input.object.sections[variables]);
                const initial = sectionBytes(input.input.bytes, input.object.sections[images]);
                @memcpy(out[@intCast(input.variables_offset)..][0..descriptors.len], descriptors);
                @memcpy(out[@intCast(input.images_offset)..][0..initial.len], initial);
            }
        }
        for (self.cells.items, 0..) |target, index| {
            const cell_file = self.data_offset + index * 8;
            switch (target) {
                .rebase => |reference| put(u64, out, cell_file, self.symbolAddress(reference)),
                .bind => {},
            }
        }
        for (self.stubs.items, 0..) |_, index| {
            const file: usize = @intCast(self.stubs_offset + index * macho.fixup.stub_bytes);
            for (try self.stubWords(index), 0..) |instruction, at| macho.fixup.putWord(out, file + at * 4, instruction);
        }
        for (self.sites.items) |site| {
            const file = self.objects.items[site.input].text_offset + site.offset;
            macho.fixup.putWord(out, @intCast(file), try self.patched(site));
        }
        for (self.pointers.items) |pointer| put(u64, out, self.pointerFile(pointer), try self.pointerValue(pointer));
        self.linkedit.writeTables(out, self.rebases.items, self.binds.items, self.strings.items);
        self.writeSymbols(out);
        var digest: [32]u8 = undefined;
        std.crypto.hash.sha2.Sha256.hash(out[0..self.signature_plan.code_limit], &digest, .{});
        @memcpy(out[self.uuid_offset..][0..16], digest[0..16]);
        self.signature_plan.write(out);
    }

    fn indexSymbols(self: *Layout, allocator: Allocator) Error!void {
        for (self.objects.items, 0..) |input, input_index| {
            for (input.object.symbols, 0..) |symbol, symbol_index| {
                try validateName(symbol.name);
                if (symbol.kind & ~@as(u8, 0x0f) != 0) return error.UnsupportedMachOInputProtocol;
                const kind = symbol.kind & 0x0e;
                if (kind == 0) {
                    if (!symbol.external or symbol.section_index != 0 or symbol.value != 0) {
                        return error.UnsupportedMachOInputProtocol;
                    }
                    continue;
                }
                if (kind != 0x0e or symbol.section_index == 0 or symbol.section_index > input.object.sections.len) {
                    return error.UnsupportedMachOInputProtocol;
                }
                const section = input.object.sections[symbol.section_index - 1];
                if (symbol.value < section.address or symbol.value - section.address >= section.size) {
                    return error.InvalidRange;
                }
                if (symbol.section_index == 1 and (symbol.value - section.address) % 4 != 0) return error.InvalidAlignment;
                if (symbol.external) {
                    const result = try self.definitions.getOrPut(allocator, symbol.name);
                    if (result.found_existing) return error.DuplicateSymbol;
                    result.value_ptr.* = .{ .input = input_index, .symbol = symbol_index };
                }
            }
        }
        for (self.objects.items) |input| for (input.object.symbols) |symbol| {
            if (symbol.section_index == 0 and !self.definitions.contains(symbol.name)) {
                _ = try self.importIndex(symbol.name);
            }
        };
    }

    fn resolve(self: *const Layout, input: InputObject, input_index: usize, symbol: usize) Error!Target {
        const source = input.object.symbols[symbol];
        if (source.section_index != 0) return .{ .rebase = .{ .input = input_index, .symbol = symbol } };
        if (self.definitions.get(source.name)) |definition| return .{ .rebase = definition };
        return .{ .bind = try self.importIndex(source.name) };
    }

    fn role(self: *const Layout, target: Target) Role {
        switch (target) {
            .bind => |import| return if (import == self.policy.imports.len) .bootstrap else .ordinary,
            .rebase => |reference| {
                const input = self.objects.items[reference.input];
                const symbol = input.object.symbols[reference.symbol];
                return switch (symbol.section_index) {
                    variables + 1 => .variable,
                    images + 1, zeroed_images + 1 => .image,
                    else => .ordinary,
                };
            },
        }
    }

    fn describes(self: *const Layout, target: Target) bool {
        if (self.role(target) != .variable) return false;
        const reference = target.rebase;
        const input = self.objects.items[reference.input];
        const symbol = input.object.symbols[reference.symbol];
        return (symbol.value - input.object.sections[variables].address) % descriptor_bytes == 0;
    }

    fn importName(self: *const Layout, import: usize) []const u8 {
        return if (import == self.policy.imports.len) thread_bootstrap else self.policy.imports[import].name;
    }

    fn offsetSlot(pointer: Pointer) bool {
        return pointer.ordinal == variables + 1 and pointer.offset % descriptor_bytes == 16;
    }

    fn pointerValue(self: *const Layout, pointer: Pointer) Error!u64 {
        const reference = switch (pointer.target) {
            .rebase => |reference| reference,
            .bind => return 0,
        };
        const address = try displaced(self.symbolAddress(reference), pointer.addend);
        if (!offsetSlot(pointer)) return address;
        const start = self.options.image_base + self.images_offset;
        if (address < start or address >= self.options.image_base + self.template_end) return error.RelocationOverflow;
        return address - start;
    }

    fn coverDescriptors(self: *const Layout) Error!void {
        for (self.objects.items, 0..) |input, index| {
            const size = input.size(variables);
            if (size == 0) continue;
            const bytes = sectionBytes(input.input.bytes, input.object.sections[variables]);
            var stated: u64 = 0;
            for (self.pointers.items) |pointer| {
                if (pointer.input == index and pointer.ordinal == variables + 1) stated += 1;
            }
            if (stated != size / descriptor_bytes * 2) return error.UnsupportedMachOInputProtocol;
            var at: usize = 8;
            while (at < bytes.len) : (at += descriptor_bytes) {
                if (std.mem.readInt(u64, bytes[at..][0..8], .little) != 0) return error.UnsupportedMachOInputProtocol;
            }
        }
    }

    fn collectSites(self: *Layout, allocator: Allocator, input: InputObject, input_index: usize) Error!void {
        var carried: ?struct { address: i32, addend: i64 } = null;
        for (input.object.relocations) |relocation| {
            if (relocation.kind == macho.classic.arm64_addend) {
                if (carried != null or relocation.section_index != 0 or relocation.external or
                    relocation.pc_relative or relocation.length != 2) return error.UnsupportedRelocation;
                const field: i24 = @bitCast(@as(u24, @truncate(relocation.symbol_number)));
                carried = .{ .address = relocation.address, .addend = field };
                continue;
            }
            if (!relocation.external or relocation.address < 0) return error.UnsupportedRelocation;
            const target = try self.resolve(input, input_index, relocation.symbol_number);
            if (relocation.section_index != 0) {
                if (carried != null or relocation.kind != 0 or relocation.pc_relative or relocation.length != 3) {
                    return error.UnsupportedRelocation;
                }
                const section = input.object.sections[relocation.section_index];
                const at: usize = @intCast(relocation.address);
                if (at > section.size or section.size - at < 8) return error.InvalidRange;
                const addend = std.mem.readInt(i64, sectionBytes(input.input.bytes, section)[at..][0..8], .little);
                if (target == .bind and addend != 0) return error.UnsupportedMachOAddend;
                const meant: Role = if (relocation.section_index != variables) .ordinary else switch (at % descriptor_bytes) {
                    0 => .bootstrap,
                    16 => .image,
                    else => return error.UnsupportedRelocation,
                };
                const found = self.role(target);
                if (found != meant and !(meant == .ordinary and found == .variable)) return error.UnsupportedRelocation;
                try self.pointers.append(allocator, .{
                    .input = input_index,
                    .ordinal = relocation.section_index + 1,
                    .offset = at,
                    .target = target,
                    .addend = addend,
                });
                continue;
            }
            const reach: Reach = switch (relocation.kind) {
                2 => .branch,
                3 => .page,
                4 => .page_offset,
                5 => .cell_page,
                6 => .cell_page_offset,
                8 => .variable_page,
                9 => .variable_page_offset,
                else => return error.UnsupportedRelocation,
            };
            const held = self.role(target);
            if (held == .image or held == .bootstrap) return error.UnsupportedRelocation;
            const relative = reach != .page_offset and reach != .cell_page_offset and reach != .variable_page_offset;
            if (relocation.length != 2 or relocation.pc_relative != relative or @mod(relocation.address, 4) != 0) {
                return error.UnsupportedRelocation;
            }
            var site: Site = .{ .input = input_index, .offset = @intCast(relocation.address), .reach = reach, .target = target, .addend = 0, .slot = 0 };
            if (carried) |pending| {
                if (pending.address != relocation.address) return error.UnsupportedRelocation;
                site.addend = pending.addend;
                carried = null;
            }
            switch (reach) {
                .branch => if (target == .bind) {
                    if (site.addend != 0) return error.UnsupportedMachOAddend;
                    site.slot = try self.stubFor(allocator, target);
                },
                .page, .page_offset => if (target == .bind) return error.UnsupportedRelocation,
                .cell_page, .cell_page_offset => {
                    if (site.addend != 0) return error.UnsupportedMachOAddend;
                    site.slot = try self.cellFor(allocator, target);
                },
                .variable_page, .variable_page_offset => {
                    if (site.addend != 0) return error.UnsupportedMachOAddend;
                    if (!self.describes(target)) return error.UnsupportedRelocation;
                },
            }
            try self.sites.append(allocator, site);
        }
        if (carried != null) return error.UnsupportedRelocation;
    }

    fn cellFor(self: *Layout, allocator: Allocator, target: Target) Error!usize {
        const gop = try self.cell_index.getOrPut(allocator, target);
        if (gop.found_existing) return gop.value_ptr.*;
        try self.cells.append(allocator, target);
        const index = self.cells.items.len - 1;
        gop.value_ptr.* = index;
        return index;
    }

    fn stubFor(self: *Layout, allocator: Allocator, target: Target) Error!usize {
        const cell = try self.cellFor(allocator, target);
        const gop = try self.stub_index.getOrPut(allocator, cell);
        if (gop.found_existing) return gop.value_ptr.*;
        try self.stubs.append(allocator, cell);
        const index = self.stubs.items.len - 1;
        gop.value_ptr.* = index;
        return index;
    }

    fn refuseOverlap(self: *Layout) Error!void {
        std.mem.sort(Site, self.sites.items, {}, struct {
            fn less(_: void, left: Site, right: Site) bool {
                return if (left.input != right.input) left.input < right.input else left.offset < right.offset;
            }
        }.less);
        for (self.sites.items[0..self.sites.items.len -| 1], self.sites.items[@min(1, self.sites.items.len)..]) |left, right| {
            if (left.input == right.input and left.offset == right.offset) return error.UnsupportedRelocation;
        }
        std.mem.sort(Pointer, self.pointers.items, {}, struct {
            fn less(_: void, left: Pointer, right: Pointer) bool {
                if (left.input != right.input) return left.input < right.input;
                return if (left.ordinal != right.ordinal) left.ordinal < right.ordinal else left.offset < right.offset;
            }
        }.less);
        for (self.pointers.items[0..self.pointers.items.len -| 1], self.pointers.items[@min(1, self.pointers.items.len)..]) |left, right| {
            if (left.input == right.input and left.ordinal == right.ordinal and right.offset - left.offset < 8) {
                return error.UnsupportedRelocation;
            }
        }
    }

    fn cellAddress(self: *const Layout, index: usize) u64 {
        return self.options.image_base + self.data_offset + index * 8;
    }

    fn stubWords(self: *const Layout, index: usize) Error![3]u32 {
        const from = self.options.image_base + self.stubs_offset + index * macho.fixup.stub_bytes;
        return macho.fixup.stub(from, self.cellAddress(self.stubs.items[index]));
    }

    fn patched(self: *const Layout, site: Site) Error!u32 {
        const input = self.objects.items[site.input];
        const text = sectionBytes(input.input.bytes, input.object.sections[0]);
        const original = macho.fixup.word(text, @intCast(site.offset));
        const from = self.options.image_base + input.text_offset + site.offset;
        const fixup = macho.fixup;
        return switch (site.reach) {
            .branch => fixup.branch(original, from, switch (site.target) {
                .rebase => |reference| try displaced(self.symbolAddress(reference), site.addend),
                .bind => self.options.image_base + self.stubs_offset + site.slot * fixup.stub_bytes,
            }),
            .page => fixup.page(original, from, try displaced(self.symbolAddress(site.target.rebase), site.addend)),
            .page_offset => fixup.pageOffset(original, try displaced(self.symbolAddress(site.target.rebase), site.addend)),
            .cell_page => fixup.page(original, from, self.cellAddress(site.slot)),
            .cell_page_offset => fixup.cellOffset(original, self.cellAddress(site.slot)),
            .variable_page => fixup.page(original, from, self.symbolAddress(site.target.rebase)),
            .variable_page_offset => fixup.descriptorOffset(original, self.symbolAddress(site.target.rebase)),
        };
    }

    fn pointerFile(self: *const Layout, pointer: Pointer) u64 {
        return self.objects.items[pointer.input].sectionOffset(pointer.ordinal) + pointer.offset;
    }

    fn importIndex(self: *const Layout, name: []const u8) Error!usize {
        for (self.policy.imports, 0..) |import, index| {
            if (std.mem.eql(u8, name, import.name)) return index;
        }
        if (std.mem.eql(u8, name, thread_bootstrap)) return self.policy.imports.len;
        if (self.options.diagnostics) |diagnostics| diagnostics.recordUndefinedSymbol("Mach-O arm64 product", name);
        return error.UndefinedSymbol;
    }

    fn collectOutputSymbols(self: *Layout, allocator: Allocator) Error!void {
        try self.strings.append(allocator, 0);
        for (0..3) |group| {
            for (self.objects.items, 0..) |input, input_index| {
                for (input.object.symbols, 0..) |symbol, symbol_index| {
                    const symbol_group: usize = if (!symbol.external) 0 else if (symbol.section_index != 0 or self.definitions.contains(symbol.name)) 1 else 2;
                    if (group != symbol_group) continue;
                    const string_offset = try asU32(self.strings.items.len);
                    try self.strings.appendSlice(allocator, symbol.name);
                    try self.strings.append(allocator, 0);
                    try self.symbols.append(allocator, .{
                        .source = .{ .input = input_index, .symbol = symbol_index },
                        .string_offset = string_offset,
                    });
                    self.symbol_groups[group] = std.math.add(u32, self.symbol_groups[group], 1) catch
                        return error.SectionLayoutOverflow;
                }
            }
        }
    }

    fn place(self: *Layout) Error!void {
        var sections: u64 = 3;
        for ([_]usize{ 3, variables, images, zeroed_images }) |index| {
            if (self.occupied(index)) sections += 1;
        }
        const relro: u64 = @intFromBool(self.occupied(4));
        self.commands_bytes = try asU32(72 * (4 + relro) + 80 * (sections + relro) + Linkedit.command_bytes + 80 + 24 + 24 + 24 + 16 +
            try alignedCommandBytes(12, "/usr/lib/dyld") +
            try alignedCommandBytes(24, self.policy.libSystem_install_name));
        self.counts.headers_commands = 32 + self.commands_bytes;
        self.uuid_offset = @intCast(self.counts.headers_commands - 32);
        self.text_offset = try aligned(self.counts.headers_commands, 16);
        var text_end = try add(self.text_offset, wrapper_bytes);
        for (self.objects.items) |*input| {
            text_end = try aligned(text_end, @as(u64, 1) << @intCast(input.object.sections[0].alignment_shift));
            input.text_offset = text_end;
            text_end = try add(text_end, input.object.sections[0].size);
            self.counts.initialized_text = try add(self.counts.initialized_text, input.object.sections[0].size);
        }
        self.stubs_offset = text_end;
        self.counts.import_stubs = try multiply(self.stubs.items.len, macho.fixup.stub_bytes);
        text_end = try add(text_end, self.counts.import_stubs);
        self.text_bytes = text_end - self.text_offset;
        self.const_offset = try aligned(text_end, 8);
        var const_end = self.const_offset;
        for (self.objects.items) |*input| {
            const_end = try aligned(const_end, @as(u64, 1) << @intCast(input.object.sections[1].alignment_shift));
            input.const_offset = const_end;
            const_end = try add(const_end, input.object.sections[1].size);
            self.counts.readonly_data = try add(self.counts.readonly_data, input.object.sections[1].size);
        }
        self.const_bytes = const_end - self.const_offset;
        _ = try add(self.options.image_base, const_end);
        self.text_segment_bytes = try aligned(const_end, vm_page_bytes);
        self.relro_offset = self.text_segment_bytes;
        var relro_end = self.relro_offset;
        for (self.objects.items) |*input| {
            if (input.size(4) == 0) continue;
            const source = input.object.sections[4];
            self.relro_alignment_shift = @max(self.relro_alignment_shift, source.alignment_shift);
            relro_end = try aligned(relro_end, @as(u64, 1) << @intCast(source.alignment_shift));
            input.relocated_offset = relro_end;
            relro_end = try add(relro_end, source.size);
            self.counts.relocated_data = try add(self.counts.relocated_data, source.size);
        }
        self.relro_bytes = relro_end - self.relro_offset;
        self.relro_segment_bytes = try aligned(self.relro_bytes, vm_page_bytes);
        self.data_offset = try add(self.relro_offset, self.relro_segment_bytes);
        self.counts.pointer_cells = try multiply(self.cells.items.len, 8);
        var data_end = try add(self.data_offset, self.counts.pointer_cells);
        for (self.objects.items) |*input| {
            const source = input.object.sections[2];
            if (source.size == 0) continue;
            self.data_alignment_shift = @max(self.data_alignment_shift, source.alignment_shift);
            data_end = try aligned(data_end, @as(u64, 1) << @intCast(source.alignment_shift));
            input.data_offset = data_end;
            data_end = try add(data_end, source.size);
            self.counts.writable_data = try add(self.counts.writable_data, source.size);
        }
        self.data_bytes = data_end - self.data_offset;
        var file_end = data_end;
        var vm_end = data_end;
        if (self.occupied(variables)) {
            self.variables_offset = try aligned(data_end, 8);
            var end = self.variables_offset;
            for (self.objects.items) |*input| {
                const size = input.size(variables);
                if (size == 0) continue;
                input.variables_offset = end;
                end = try add(end, size);
                self.counts.thread_descriptors = try add(self.counts.thread_descriptors, size);
            }
            self.variables_bytes = end - self.variables_offset;
            for (self.objects.items) |input| {
                if (input.size(images) != 0) self.images_alignment_shift = @max(self.images_alignment_shift, input.object.sections[images].alignment_shift);
                if (input.size(zeroed_images) != 0) self.zeroed_images_alignment_shift = @max(self.zeroed_images_alignment_shift, input.object.sections[zeroed_images].alignment_shift);
            }
            const widest = @max(self.images_alignment_shift, self.zeroed_images_alignment_shift);
            self.images_offset = try aligned(end, @as(u64, 1) << @intCast(widest));
            file_end = end;
            end = self.images_offset;
            for (self.objects.items) |*input| {
                const size = input.size(images);
                if (size == 0) continue;
                end = try aligned(end, @as(u64, 1) << @intCast(input.object.sections[images].alignment_shift));
                input.images_offset = end;
                end = try add(end, size);
                self.counts.thread_data = try add(self.counts.thread_data, size);
                file_end = end;
            }
            self.images_bytes = end - self.images_offset;
            self.zeroed_images_offset = try aligned(end, @as(u64, 1) << @intCast(self.zeroed_images_alignment_shift));
            end = self.zeroed_images_offset;
            for (self.objects.items) |*input| {
                const size = input.size(zeroed_images);
                if (size == 0) continue;
                end = try aligned(end, @as(u64, 1) << @intCast(input.object.sections[zeroed_images].alignment_shift));
                input.zeroed_images_offset = end;
                end = try add(end, size);
            }
            self.zeroed_images_bytes = end - self.zeroed_images_offset;
            self.counts.thread_reservation = self.zeroed_images_bytes;
            self.template_end = end;
            vm_end = end;
        }
        for (self.objects.items) |input| {
            const source = input.object.sections[3];
            if (source.size != 0) self.bss_alignment_shift = @max(self.bss_alignment_shift, source.alignment_shift);
        }
        self.bss_offset = try aligned(vm_end, @as(u64, 1) << @intCast(self.bss_alignment_shift));
        var bss_end = self.bss_offset;
        for (self.objects.items) |*input| {
            const source = input.object.sections[3];
            if (source.size == 0) continue;
            bss_end = try aligned(bss_end, @as(u64, 1) << @intCast(source.alignment_shift));
            input.bss_offset = bss_end;
            bss_end = try add(bss_end, source.size);
        }
        self.bss_bytes = bss_end - self.bss_offset;
        self.counts.bss_reservation = self.bss_bytes;
        self.data_segment_bytes = try aligned(file_end - self.data_offset, vm_page_bytes);
        self.data_segment_vm_bytes = try aligned(bss_end - self.data_offset, vm_page_bytes);
        self.linkedit_offset = try add(self.data_offset, self.data_segment_bytes);
        self.counts.pagezero_reservation = self.options.image_base;
        for (self.stubs.items, 0..) |_, index| _ = try self.stubWords(index);
        for (self.sites.items) |site| _ = try self.patched(site);
        for (self.pointers.items) |pointer| _ = try self.pointerValue(pointer);
        const entry = self.symbolAddress(self.entry);
        const call = try add(self.options.image_base, self.text_offset + 8);
        const displacement: i128 = @as(i128, entry) - @as(i128, call);
        if (@mod(displacement, 4) != 0 or displacement < -134217728 or displacement > 134217724) {
            return error.RelocationOverflow;
        }
    }

    fn makeStreams(self: *Layout, allocator: Allocator) Error!void {
        try self.rebases.append(allocator, 0x11);
        for (self.cells.items, 0..) |target, index| try self.fix(allocator, target, self.dataSegment(), index * 8);
        for (self.pointers.items) |pointer| {
            if (offsetSlot(pointer)) continue;
            if (pointer.ordinal == 5) {
                try self.fix(allocator, pointer.target, relro_segment, self.pointerFile(pointer) - self.relro_offset);
            } else try self.fix(allocator, pointer.target, self.dataSegment(), self.pointerFile(pointer) - self.data_offset);
        }
        try self.rebases.append(allocator, 0);
        try self.binds.append(allocator, 0);
    }

    fn dataSegment(self: *const Layout) u8 {
        return relro_segment + @intFromBool(self.relro_bytes != 0);
    }

    fn fix(self: *Layout, allocator: Allocator, target: Target, segment_index: u8, offset: u64) Error!void {
        switch (target) {
            .rebase => {
                try self.rebases.append(allocator, 0x20 | segment_index);
                try macho.fixup.appendUleb(allocator, &self.rebases, offset);
                try self.rebases.append(allocator, 0x51);
            },
            .bind => |import| {
                try self.binds.appendSlice(allocator, &.{ 0x11, 0x40 });
                try self.binds.appendSlice(allocator, self.importName(import));
                try self.binds.appendSlice(allocator, &.{ 0, 0x51, 0x70 | segment_index });
                try macho.fixup.appendUleb(allocator, &self.binds, offset);
                try self.binds.append(allocator, 0x90);
            },
        }
    }

    fn placeLinkedit(self: *Layout) Error!void {
        self.linkedit = try Linkedit.place(self.linkedit_offset, self.rebases.items.len, self.binds.items.len, self.symbols.items.len, self.strings.items.len);
        self.signature_plan = try macho.signature.Plan.init(self.policy.signature_identifier, self.linkedit.signature, self.text_segment_bytes);
        self.counts.signature = self.signature_plan.signature_bytes;
        self.counts.fixup_streams = try add(self.rebases.items.len, self.binds.items.len);
        self.counts.symbols_strings = try add(try multiply(self.symbols.items.len, Linkedit.symbol_bytes), self.strings.items.len);
        self.counts.file = try add(self.linkedit.signature, self.counts.signature);
        _ = try asU32(self.counts.file);
        const bss_pages = self.data_segment_vm_bytes - self.data_segment_bytes;
        self.counts.mapped_vm = try add(try aligned(self.counts.file, vm_page_bytes), bss_pages);
        _ = try add(self.options.image_base, self.counts.mapped_vm);
        self.counts.file_padding = 0;
        const initialized = self.counts.ownedFileBytes();
        std.debug.assert(initialized <= self.counts.file);
        self.counts.file_padding = self.counts.file - initialized;
    }

    fn occupied(self: *const Layout, index: usize) bool {
        for (self.objects.items) |input| {
            if (input.size(index) != 0) return true;
        }
        return false;
    }

    fn outputOrdinal(self: *const Layout, ordinal: u8) u8 {
        const described: u8 = @intFromBool(self.variables_bytes != 0);
        const initial: u8 = @intFromBool(self.images_bytes != 0);
        const zeroed: u8 = @intFromBool(self.zeroed_images_bytes != 0);
        const relro: u8 = @intFromBool(self.relro_bytes != 0);
        return switch (ordinal) {
            0, 1, 2 => ordinal,
            5 => 3,
            3 => 3 + relro,
            6 => 4 + relro,
            7 => 4 + relro + described,
            8 => 4 + relro + described + initial,
            4 => 4 + relro + described + initial + zeroed,
            else => unreachable,
        };
    }

    pub fn linkeditAddress(self: *const Layout) u64 {
        return self.options.image_base + self.data_offset + self.data_segment_vm_bytes;
    }

    fn symbolAddress(self: *const Layout, reference: SymbolRef) u64 {
        const input = self.objects.items[reference.input];
        const symbol = input.object.symbols[reference.symbol];
        const section = input.object.sections[symbol.section_index - 1];
        return self.options.image_base + input.sectionOffset(symbol.section_index) + (symbol.value - section.address);
    }

    fn writeSymbols(self: *const Layout, out: []u8) void {
        for (self.symbols.items, 0..) |record, index| {
            const symbol = self.objects.items[record.source.input].object.symbols[record.source.symbol];
            const offset = self.linkedit.symbolOffset(index);
            put(u32, out, offset, record.string_offset);
            out[offset + 4] = symbol.kind;
            out[offset + 5] = self.outputOrdinal(symbol.section_index);
            if (symbol.section_index == 0) {
                if (self.definitions.get(symbol.name)) |reference| {
                    const definition = self.objects.items[reference.input].object.symbols[reference.symbol];
                    out[offset + 4] = 0x0f;
                    out[offset + 5] = self.outputOrdinal(definition.section_index);
                    put(u64, out, offset + 8, self.symbolAddress(reference));
                } else put(u16, out, offset + 6, 0x0100);
            } else put(u64, out, offset + 8, self.symbolAddress(record.source));
        }
    }

    fn writeWrapper(self: *const Layout, out: []u8) void {
        const offset: usize = @intCast(self.text_offset);
        const displacement: i128 = @as(i128, self.symbolAddress(self.entry)) -
            @as(i128, self.options.image_base + self.text_offset + 8);
        const words: i26 = @intCast(@divExact(displacement, 4));
        macho.fixup.putWord(out, offset, 0xa9bf7bfd);
        macho.fixup.putWord(out, offset + 4, 0x910003fd);
        macho.fixup.putWord(out, offset + 8, 0x94000000 | @as(u32, @as(u26, @bitCast(words))));
        macho.fixup.putWord(out, offset + 12, 0xa8c17bfd);
        macho.fixup.putWord(out, offset + 16, 0xd65f03c0);
    }

    fn writeHeaders(self: *const Layout, out: []u8) Error!void {
        put(u32, out, 0, 0xfeedfacf);
        put(u32, out, 4, 0x0100000c);
        put(u32, out, 8, 0);
        put(u32, out, 12, 2);
        put(u32, out, 16, 13 + @as(u32, @intFromBool(self.relro_bytes != 0)));
        put(u32, out, 20, self.commands_bytes);
        put(u32, out, 24, if (self.variables_bytes == 0) 0x00200085 else 0x00a00085);
        var cursor: usize = 32;
        segment(out, cursor, "__PAGEZERO", 0, self.options.image_base, 0, 0, 0, 0, 0);
        cursor += 72;
        segment(out, cursor, "__TEXT", self.options.image_base, self.text_segment_bytes, 0, self.text_segment_bytes, 5, 5, 2);
        writeSection(out, cursor + 72, "__text", "__TEXT", self.options.image_base + self.text_offset, self.text_bytes, self.text_offset, 4, 0x80000400);
        writeSection(out, cursor + 152, "__const", "__TEXT", self.options.image_base + self.const_offset, self.const_bytes, self.const_offset, 3, 0);
        cursor += 232;
        const base = self.options.image_base;
        if (self.relro_bytes != 0) {
            segment(out, cursor, "__DATA_CONST", base + self.relro_offset, self.relro_segment_bytes, self.relro_offset, self.relro_segment_bytes, 3, 3, 1);
            put(u32, out, cursor + 68, segment_read_only);
            writeSection(out, cursor + 72, "__const", "__DATA_CONST", base + self.relro_offset, self.relro_bytes, self.relro_offset, self.relro_alignment_shift, 0);
            cursor += 152;
        }
        const held = [_]struct { label: []const u8, offset: u64, bytes: u64, file: bool, shift: u32, flags: u32 }{
            .{ .label = "__data", .offset = self.data_offset, .bytes = self.data_bytes, .file = true, .shift = self.data_alignment_shift, .flags = 0 },
            .{ .label = "__thread_vars", .offset = self.variables_offset, .bytes = self.variables_bytes, .file = true, .shift = 3, .flags = 0x13 },
            .{ .label = "__thread_data", .offset = self.images_offset, .bytes = self.images_bytes, .file = true, .shift = self.images_alignment_shift, .flags = 0x11 },
            .{ .label = "__thread_bss", .offset = self.zeroed_images_offset, .bytes = self.zeroed_images_bytes, .file = false, .shift = self.zeroed_images_alignment_shift, .flags = 0x12 },
            .{ .label = "__bss", .offset = self.bss_offset, .bytes = self.bss_bytes, .file = false, .shift = self.bss_alignment_shift, .flags = 1 },
        };
        var data_sections: u32 = 0;
        for (held, 0..) |section, index| {
            if (index != 0 and section.bytes == 0) continue;
            writeSection(out, cursor + 72 + 80 * data_sections, section.label, "__DATA", base + section.offset, section.bytes, if (section.file) section.offset else 0, section.shift, section.flags);
            data_sections += 1;
        }
        segment(out, cursor, "__DATA", base + self.data_offset, self.data_segment_vm_bytes, self.data_offset, self.data_segment_bytes, 3, 3, data_sections);
        cursor += 72 + 80 * data_sections;
        const linkedit_bytes = self.counts.file - self.linkedit_offset;
        segment(out, cursor, "__LINKEDIT", self.linkeditAddress(), try aligned(linkedit_bytes, vm_page_bytes), self.linkedit_offset, linkedit_bytes, 1, 1, 0);
        cursor += 72;
        self.linkedit.writeCommands(out, cursor);
        cursor += Linkedit.command_bytes;
        command(out, cursor, 0x0b, 80);
        var symbol_start: u32 = 0;
        for (self.symbol_groups, 0..) |count, group| {
            put(u32, out, cursor + 8 + group * 8, symbol_start);
            put(u32, out, cursor + 12 + group * 8, count);
            symbol_start += count;
        }
        cursor += 80;
        cursor += stringCommand(out, cursor, 0x0e, 12, "/usr/lib/dyld");
        const library_cursor = cursor;
        cursor += stringCommand(out, cursor, 0x0c, 24, self.policy.libSystem_install_name);
        put(u32, out, library_cursor + 16, 0x00010000);
        put(u32, out, library_cursor + 20, 0x00010000);
        command(out, cursor, 0x80000028, 24);
        put(u64, out, cursor + 8, self.text_offset);
        put(u64, out, cursor + 16, self.options.stack_size orelse 0);
        cursor += 24;
        command(out, cursor, 0x32, 24);
        put(u32, out, cursor + 8, 1);
        put(u32, out, cursor + 12, version(self.policy.minimum_macos));
        put(u32, out, cursor + 16, version(self.policy.sdk_version));
        cursor += 24;
        command(out, cursor, 0x1b, 24);
        std.debug.assert(self.uuid_offset == cursor + 8);
        cursor += 24;
        command(out, cursor, 0x1d, 16);
        put(u32, out, cursor + 8, self.signature_plan.code_limit);
        put(u32, out, cursor + 12, self.signature_plan.signature_bytes);
        cursor += 16;
        std.debug.assert(cursor == self.counts.headers_commands);
    }
};

pub fn validatePolicy(options: root.LinkOptions) Error!Policy {
    const policy = options.macho_executable orelse return error.MissingMachOExecutablePolicy;
    if (options.output_kind != .executable) return error.UnsupportedOutputKind;
    if (options.target.object_format != .macho or options.target.architecture != .aarch64 or
        options.target.endianness != .little or options.target.pointer_width_bits != 64)
        return error.UnsupportedArchitecture;
    if (options.incremental_mode != .off) return error.UnsupportedMachOIncremental;
    if (!options.pie or options.page_size != vm_page_bytes or options.image_base == 0 or
        options.image_base % vm_page_bytes != 0 or options.gc_sections or options.icf != .off or
        options.strip_debug or options.build_id != .none or options.soname != null or
        options.export_dynamic or options.eh_frame_header or options.mapped_output != null)
        return error.UnsupportedMachOExecutablePolicy;
    if (options.dynamic_linker) |path| if (!std.mem.eql(u8, path, "/usr/lib/dyld")) {
        return error.UnsupportedMachOExecutablePolicy;
    };
    if (!std.mem.eql(u8, policy.libSystem_install_name, "/usr/lib/libSystem.B.dylib") or
        version(policy.minimum_macos) < 0x000b0400 or version(policy.sdk_version) < version(policy.minimum_macos))
        return error.UnsupportedMachOExecutablePolicy;
    try validateName(policy.signature_identifier);
    if (policy.imports.len == 0 or policy.imports.len > macho.imports.functions.len) {
        return error.UnsupportedMachOExecutablePolicy;
    }
    for (policy.imports, 0..) |import, index| {
        if (!macho.imports.admits(import)) return error.UnsupportedMachOExecutablePolicy;
        for (policy.imports[0..index]) |earlier| {
            if (std.mem.eql(u8, earlier.name, import.name)) return error.UnsupportedMachOExecutablePolicy;
        }
    }
    return policy;
}

fn symbolCommand(bytes: []const u8) usize {
    return 104 + 80 * @as(usize, macho.fixup.word(bytes, 96));
}

fn validateContainer(bytes: []const u8) Error!void {
    if (bytes.len < 448) return error.InvalidObject;
    const sections = macho.fixup.word(bytes, 96);
    if (sections != 4 and sections != 5 and sections != 8) {
        return error.UnsupportedMachOInputProtocol;
    }
    const table = symbolCommand(bytes);
    if (bytes.len < table + 24) return error.InvalidObject;
    if (macho.fixup.word(bytes, 0) != 0xfeedfacf or macho.fixup.word(bytes, 4) != 0x0100000c or
        macho.fixup.word(bytes, 8) != 0 or macho.fixup.word(bytes, 12) != 1 or
        macho.fixup.word(bytes, 16) != 2 or macho.fixup.word(bytes, 20) != table - 8 or
        macho.fixup.word(bytes, 24) != 0 or macho.fixup.word(bytes, 28) != 0 or
        macho.fixup.word(bytes, 32) != 0x19 or macho.fixup.word(bytes, 36) != table - 32 or
        macho.fixup.word(bytes, table) != 2 or macho.fixup.word(bytes, table + 4) != 24)
        return error.UnsupportedMachOInputProtocol;
    const symbols = macho.fixup.word(bytes, table + 12);
    const offset = macho.fixup.word(bytes, table + 8);
    const table_bytes = try multiply(symbols, 16);
    if (offset > bytes.len or table_bytes > bytes.len - offset) return error.InvalidRange;
    for (0..symbols) |index| {
        if (std.mem.readInt(u16, bytes[offset + index * 16 + 6 ..][0..2], .little) != 0) {
            return error.UnsupportedMachOInputProtocol;
        }
    }
}

fn validateSections(object: macho.Object) Error!void {
    const names = [_][]const u8{ "__text", "__const", "__data", "__bss", "__const", "__thread_vars", "__thread_data", "__thread_bss" };
    const segments = [_][]const u8{ "__TEXT", "__TEXT", "__DATA", "__DATA", "__DATA_CONST", "__DATA", "__DATA", "__DATA" };
    const flags = [_]u32{ 0x400, 0, 0, 1, 0, 0x13, 0x11, 0x12 };
    for (object.sections, 0..) |source, index| {
        if (!std.mem.eql(u8, source.name, names[index]) or !std.mem.eql(u8, source.segment_name, segments[index]) or
            source.alignment_shift > 14 or source.flags != flags[index])
            return error.UnsupportedMachOInputProtocol;
        if ((index == 3 or index == zeroed_images) and source.offset != 0) return error.UnsupportedMachOInputProtocol;
        if (index >= variables and source.alignment_shift > 4) return error.InvalidAlignment;
        if (index == variables and (source.size % descriptor_bytes != 0 or (source.size != 0 and source.alignment_shift != 3))) {
            return error.UnsupportedMachOInputProtocol;
        }
        if (source.relocation_count != 0 and index != 0 and index != 2 and index != 4 and index != variables) {
            return error.UnsupportedRelocation;
        }
    }
    if (object.sections[0].size == 0 or object.sections[0].size % 4 != 0) return error.NoAllocSections;
    if (object.sections.len == 8 and object.sections[variables].size == 0 and
        (object.sections[images].size != 0 or object.sections[zeroed_images].size != 0))
        return error.UnsupportedMachOInputProtocol;
}

fn validateSourceExtents(bytes: []const u8, object: macho.Object) Error!void {
    const Region = struct { start: u64 = 0, size: u64 = 0 };
    const text = object.sections[0];
    const readonly = object.sections[1];
    const writable = object.sections[2];
    const table = symbolCommand(bytes);
    var regions: [source_region_count + 7]Region = @splat(.{});
    regions[0..source_region_count].* = .{
        .{ .start = 0, .size = table + 24 },
        .{ .start = text.offset, .size = text.size },
        .{ .start = readonly.offset, .size = readonly.size },
        .{ .start = writable.offset, .size = writable.size },
        .{ .start = text.relocation_offset, .size = try multiply(text.relocation_count, 8) },
        .{ .start = macho.fixup.word(bytes, table + 8), .size = try multiply(macho.fixup.word(bytes, table + 12), 16) },
        .{ .start = macho.fixup.word(bytes, table + 16), .size = macho.fixup.word(bytes, table + 20) },
    };
    regions[source_region_count] = .{ .start = writable.relocation_offset, .size = try multiply(writable.relocation_count, 8) };
    if (object.sections.len >= 5) {
        const relocated = object.sections[4];
        regions[source_region_count + 1] = .{ .start = relocated.offset, .size = relocated.size };
        regions[source_region_count + 2] = .{ .start = relocated.relocation_offset, .size = try multiply(relocated.relocation_count, 8) };
    }
    if (object.sections.len == 8) {
        const descriptors = object.sections[variables];
        const initial = object.sections[images];
        regions[source_region_count + 3] = .{ .start = descriptors.offset, .size = descriptors.size };
        regions[source_region_count + 4] = .{ .start = descriptors.relocation_offset, .size = try multiply(descriptors.relocation_count, 8) };
        regions[source_region_count + 5] = .{ .start = initial.offset, .size = initial.size };
        regions[source_region_count + 6] = .{ .start = initial.relocation_offset, .size = try multiply(initial.relocation_count, 8) };
    }
    for (regions, 0..) |region, index| {
        const end = try add(region.start, region.size);
        if (end > bytes.len) return error.InvalidRange;
        if (region.size == 0) continue;
        for (regions[0..index]) |previous| {
            if (previous.size != 0 and region.start < try add(previous.start, previous.size) and
                previous.start < end) return error.UnsupportedMachOInputProtocol;
        }
    }
    for (object.sections) |source| {
        const alignment = @as(u64, 1) << @intCast(source.alignment_shift);
        if (source.offset % alignment != 0 or source.address % alignment != 0) return error.InvalidAlignment;
    }
    if (text.relocation_offset % 4 != 0 or macho.fixup.word(bytes, table + 8) % 8 != 0) {
        return error.InvalidAlignment;
    }
}

fn sectionBytes(bytes: []const u8, source: macho.Section) []const u8 {
    return bytes[source.offset..][0..@intCast(source.size)];
}

fn validateName(name: []const u8) Error!void {
    if (name.len == 0 or name.len > std.math.maxInt(u32) or std.mem.indexOfScalar(u8, name, 0) != null) {
        return error.UnsupportedMachOInputProtocol;
    }
}

fn displaced(address: u64, addend: i64) Error!u64 {
    const sum = @as(i128, address) + addend;
    return std.math.cast(u64, sum) orelse error.RelocationOverflow;
}

pub fn add(left: u64, right: u64) Error!u64 {
    return std.math.add(u64, left, right) catch error.SectionLayoutOverflow;
}

pub fn multiply(left: u64, right: u64) Error!u64 {
    return std.math.mul(u64, left, right) catch error.SectionLayoutOverflow;
}

pub fn aligned(value: u64, alignment: u64) Error!u64 {
    return (try add(value, alignment - 1)) & ~(alignment - 1);
}

fn asU32(value: anytype) Error!u32 {
    return std.math.cast(u32, value) orelse error.SectionLayoutOverflow;
}

fn version(value: Policy.Version) u32 {
    return (@as(u32, value.major) << 16) | (@as(u32, value.minor) << 8) | value.patch;
}

fn alignedCommandBytes(header: u64, name: []const u8) Error!u64 {
    return aligned(try add(header, try add(name.len, 1)), 8);
}

pub fn put(comptime T: type, bytes: []u8, offset: anytype, value: T) void {
    const start: usize = @intCast(offset);
    std.mem.writeInt(T, bytes[start..][0..@sizeOf(T)], value, .little);
}

fn command(out: []u8, offset: usize, kind: u32, size: u32) void {
    put(u32, out, offset, kind);
    put(u32, out, offset + 4, size);
}

fn writeName(out: []u8, offset: usize, value: []const u8) void {
    @memcpy(out[offset..][0..value.len], value);
}

fn segment(out: []u8, offset: usize, label: []const u8, vm: u64, vm_size: u64, file: u64, file_size: u64, maximum: u32, initial: u32, sections: u32) void {
    command(out, offset, 0x19, 72 + sections * 80);
    writeName(out, offset + 8, label);
    put(u64, out, offset + 24, vm);
    put(u64, out, offset + 32, vm_size);
    put(u64, out, offset + 40, file);
    put(u64, out, offset + 48, file_size);
    put(u32, out, offset + 56, maximum);
    put(u32, out, offset + 60, initial);
    put(u32, out, offset + 64, sections);
}

fn writeSection(out: []u8, offset: usize, label: []const u8, segment_label: []const u8, address: u64, size: u64, file: u64, alignment: u32, flags: u32) void {
    writeName(out, offset, label);
    writeName(out, offset + 16, segment_label);
    put(u64, out, offset + 32, address);
    put(u64, out, offset + 40, size);
    put(u32, out, offset + 48, @intCast(file));
    put(u32, out, offset + 52, alignment);
    put(u32, out, offset + 64, flags);
}

fn stringCommand(out: []u8, offset: usize, kind: u32, header: usize, value: []const u8) usize {
    const size = std.mem.alignForward(usize, header + value.len + 1, 8);
    command(out, offset, kind, @intCast(size));
    put(u32, out, offset + 8, @intCast(header));
    writeName(out, offset + header, value);
    return size;
}

comptime {
    alloc_phase.capacity.declareDynamicUnbounded("tldr.macho_executable_layout", Layout);
}
