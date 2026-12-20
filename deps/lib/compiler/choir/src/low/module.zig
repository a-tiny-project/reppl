const std = @import("std");
const alloc_arena = @import("alloc_arena");
const op_mod = @import("op.zig");
const function_mod = @import("function.zig");

const Allocator = std.mem.Allocator;
const Type = op_mod.Type;
const Effect = op_mod.Effect;
const Op = op_mod.Op;
const Function = function_mod.Function;
pub const Loc = function_mod.Loc;

pub const none: u32 = std.math.maxInt(u32);

pub const SigId = u32;
pub const ConvId = u32;
pub const LayoutId = u32;
pub const SymbolId = u32;

pub const Field = struct {
    offset: u32,
    ty: Type,
};

pub const Layout = struct {
    size: u32,
    align_log2: u8,
    fields: []const Field,
};

pub const Extension = enum(u2) { none, zero, sign };

pub const Param = struct {
    ty: Type,
    layout: LayoutId = none,
    ext: Extension = .none,
    extent: u32 = 0,
    span: u16 = no_span,
    sret: bool = false,

    pub fn scalar(ty: Type) Param {
        return .{ .ty = ty };
    }

    pub fn memory(layout: LayoutId) Param {
        return .{ .ty = .ptr, .layout = layout };
    }
};

pub const Signature = struct {
    params: []const Param,
    results: []const Param,
    conv: ConvId = conv_choir,
    fixed: u16 = all_fixed,

    pub fn fixedCount(self: Signature) usize {
        return @min(self.fixed, self.params.len);
    }

    pub fn variadic(self: Signature) bool {
        return self.fixed != all_fixed;
    }
};

pub const all_fixed: u16 = std.math.maxInt(u16);
pub const no_span: u16 = std.math.maxInt(u16);

pub const Convention = struct {
    name: []const u8,
};

pub const conv_choir: ConvId = 0;
pub const conv_c: ConvId = 1;
pub const conv_syscall: ConvId = 2;
pub const conv_entry: ConvId = 3;
pub const conv_tail: ConvId = 4;
pub const conv_lean: ConvId = 5;
pub const builtin_conventions = [_][]const u8{ "choir", "c", "syscall", "entry", "tail", "lean" };

pub const SymbolKind = enum(u8) { function, data, tls, absolute };
pub const Linkage = enum(u8) { local, @"export", import };

pub const Symbol = struct {
    name: []const u8,
    kind: SymbolKind,
    linkage: Linkage,
    sig: SigId = none,
    def: u32 = none,
    extent: u32 = 0,
    code_align_log2: u8 = 0,
    inlinable: bool = true,
};

pub const Reloc = struct {
    offset: u32,
    symbol: SymbolId,
    addend: i64 = 0,
};

pub const Data = struct {
    size: u32,
    align_log2: u8,
    writable: bool,
    bytes: []const u8,
    relocs: []const Reloc,
    section_name: []const u8 = "",

    fn clone(object: Data, arena: Allocator) Allocator.Error!Data {
        var result = object;
        result.bytes = try arena.dupe(u8, object.bytes);
        result.relocs = try arena.dupe(Reloc, object.relocs);
        result.section_name = try arena.dupe(u8, object.section_name);
        return result;
    }
};

pub const Intrinsic = struct {
    name: []const u8,
    operands: []const Type,
    result: Type,
    effect: Effect,
};

pub const Location = struct {
    file: []const u8,
    line: u32,
    column: u32,
    frame: u32 = 0,
};

pub const InlineFrame = struct {
    name: []const u8,
    call: Loc,
};

pub const DebugUnit = struct {
    name: []const u8,
    dir: []const u8,
};

pub const SymbolDebug = struct {
    name: []const u8 = "",
    unit: u32 = 0,
};

pub const FrameEntry = struct {
    name: u32,
    call: Loc,
};

pub const LocationEntry = struct {
    file: u32,
    line: u32,
    column: u32,
    frame: u32 = 0,

    fn hashValue(entry: LocationEntry) u64 {
        const a = (@as(u64, entry.file) << 32 | entry.line) *% 0x9e3779b97f4a7c15;
        const b = (a ^ (a >> 29) ^ (@as(u64, entry.column) << 32 | entry.frame)) *% 0xbf58476d1ce4e5b9;
        return b ^ (b >> 32);
    }

    const MapContext = struct {
        items: []const LocationEntry,

        pub fn hash(ctx: MapContext, loc: Loc) u64 {
            return hashValue(ctx.items[loc - 1]);
        }

        pub fn eql(_: MapContext, a: Loc, b: Loc) bool {
            return a == b;
        }
    };

    const AdaptedContext = struct {
        items: []const LocationEntry,

        pub fn hash(_: AdaptedContext, key: LocationEntry) u64 {
            return hashValue(key);
        }

        pub fn eql(ctx: AdaptedContext, key: LocationEntry, b: Loc) bool {
            const existing = ctx.items[b - 1];
            return existing.file == key.file and existing.line == key.line and existing.column == key.column and existing.frame == key.frame;
        }
    };
};

pub const Error = error{ OutOfMemory, DuplicateSymbol, DuplicateConvention, DuplicateIntrinsic, NotAFunction, AlreadyDefined };
pub const SymbolError = error{ OutOfMemory, DuplicateSymbol };

pub const Module = struct {
    gpa: Allocator,
    arena_state: alloc_arena.Arena,
    conventions: std.ArrayList(Convention) = .empty,
    signatures: std.ArrayList(Signature) = .empty,
    signature_index: std.StringHashMapUnmanaged(SigId) = .empty,
    layouts: std.ArrayList(Layout) = .empty,
    layout_index: std.StringHashMapUnmanaged(LayoutId) = .empty,
    symbols: std.ArrayList(Symbol) = .empty,
    symbol_index: std.StringHashMapUnmanaged(SymbolId) = .empty,
    data: std.ArrayList(Data) = .empty,
    bodies: std.ArrayList(Function) = .empty,
    intrinsics: std.ArrayList(Intrinsic) = .empty,
    key: std.ArrayList(u8) = .empty,
    location_files: std.ArrayList([]const u8) = .empty,
    location_file_index: std.StringHashMapUnmanaged(u32) = .empty,
    last_location_file: u32 = 0,
    address_bytes: u8 = 8,
    locations: std.ArrayList(LocationEntry) = .empty,
    location_index: std.HashMapUnmanaged(Loc, void, LocationEntry.MapContext, std.hash_map.default_max_load_percentage) = .empty,
    debug_names: std.ArrayList([]const u8) = .empty,
    debug_name_index: std.StringHashMapUnmanaged(u32) = .empty,
    inline_frames: std.ArrayList(FrameEntry) = .empty,
    inline_frame_index: std.AutoHashMapUnmanaged(FrameEntry, u32) = .empty,
    debug_units: std.ArrayList(DebugUnit) = .empty,
    symbol_debug: std.ArrayList(SymbolDebug) = .empty,

    pub fn init(gpa: Allocator) Error!Module {
        var m: Module = .{ .gpa = gpa, .arena_state = alloc_arena.Arena.init(gpa) };
        errdefer m.deinit();
        for (builtin_conventions) |name| _ = try m.convention(name);
        return m;
    }

    pub fn deinit(self: *Module) void {
        for (self.bodies.items) |*f| f.deinit(self.gpa);
        self.bodies.deinit(self.gpa);
        self.conventions.deinit(self.gpa);
        self.signatures.deinit(self.gpa);
        self.signature_index.deinit(self.gpa);
        self.layouts.deinit(self.gpa);
        self.layout_index.deinit(self.gpa);
        self.symbols.deinit(self.gpa);
        self.symbol_index.deinit(self.gpa);
        self.data.deinit(self.gpa);
        self.intrinsics.deinit(self.gpa);
        self.key.deinit(self.gpa);
        self.location_files.deinit(self.gpa);
        self.location_file_index.deinit(self.gpa);
        self.locations.deinit(self.gpa);
        self.location_index.deinit(self.gpa);
        self.debug_names.deinit(self.gpa);
        self.debug_name_index.deinit(self.gpa);
        self.inline_frames.deinit(self.gpa);
        self.inline_frame_index.deinit(self.gpa);
        self.debug_units.deinit(self.gpa);
        self.symbol_debug.deinit(self.gpa);
        self.arena_state.deinit();
        self.* = undefined;
    }

    pub fn reset(self: *Module) Error!void {
        for (self.bodies.items) |*f| f.deinit(self.gpa);
        self.bodies.clearRetainingCapacity();
        self.conventions.clearRetainingCapacity();
        self.signatures.clearRetainingCapacity();
        self.signature_index.clearRetainingCapacity();
        self.layouts.clearRetainingCapacity();
        self.layout_index.clearRetainingCapacity();
        self.symbols.clearRetainingCapacity();
        self.symbol_index.clearRetainingCapacity();
        self.data.clearRetainingCapacity();
        self.intrinsics.clearRetainingCapacity();
        self.key.clearRetainingCapacity();
        self.location_files.clearRetainingCapacity();
        self.location_file_index.clearRetainingCapacity();
        self.locations.clearRetainingCapacity();
        self.location_index.clearRetainingCapacity();
        self.debug_names.clearRetainingCapacity();
        self.debug_name_index.clearRetainingCapacity();
        self.inline_frames.clearRetainingCapacity();
        self.inline_frame_index.clearRetainingCapacity();
        self.debug_units.clearRetainingCapacity();
        self.symbol_debug.clearRetainingCapacity();
        _ = self.arena_state.reset(.retain_capacity);
        for (builtin_conventions) |name| _ = try self.convention(name);
    }

    fn arena(self: *Module) Allocator {
        return self.arena_state.allocator();
    }

    pub fn convention(self: *Module, name: []const u8) error{ OutOfMemory, DuplicateConvention }!ConvId {
        if (self.findConvention(name) != null) return error.DuplicateConvention;
        const id: ConvId = @intCast(self.conventions.items.len);
        try self.conventions.append(self.gpa, .{ .name = try self.arena().dupe(u8, name) });
        return id;
    }

    pub fn findConvention(self: *const Module, name: []const u8) ?ConvId {
        for (self.conventions.items, 0..) |c, k| {
            if (std.mem.eql(u8, c.name, name)) return @intCast(k);
        }
        return null;
    }

    fn keyWord(self: *Module, word: u32) Allocator.Error!void {
        try self.key.appendSlice(self.gpa, std.mem.asBytes(&word));
    }

    fn keyParam(self: *Module, p: Param) Allocator.Error!void {
        try self.keyWord(@as(u32, @backingInt(p.ty)) | @as(u32, @backingInt(p.ext)) << 8 | @as(u32, @intFromBool(p.sret)) << 10);
        try self.keyWord(p.layout);
        try self.keyWord(p.extent);
        try self.keyWord(p.span);
    }

    pub fn layout(self: *Module, size: u32, align_log2: u8, fields: []const Field) Allocator.Error!LayoutId {
        self.key.clearRetainingCapacity();
        try self.keyWord(size);
        try self.keyWord(align_log2);
        for (fields) |f| {
            try self.keyWord(f.offset);
            try self.keyWord(@backingInt(f.ty));
        }
        const slot = try self.layout_index.getOrPut(self.gpa, self.key.items);
        if (slot.found_existing) return slot.value_ptr.*;
        errdefer _ = self.layout_index.remove(self.key.items);
        slot.key_ptr.* = try self.arena().dupe(u8, self.key.items);
        const id: LayoutId = @intCast(self.layouts.items.len);
        try self.layouts.append(self.gpa, .{ .size = size, .align_log2 = align_log2, .fields = try self.arena().dupe(Field, fields) });
        slot.value_ptr.* = id;
        return id;
    }

    pub fn signature(self: *Module, s: Signature) Allocator.Error!SigId {
        self.key.clearRetainingCapacity();
        try self.keyWord(s.conv);
        try self.keyWord(s.fixed);
        try self.keyWord(@intCast(s.params.len));
        for (s.params) |p| try self.keyParam(p);
        for (s.results) |p| try self.keyParam(p);
        const slot = try self.signature_index.getOrPut(self.gpa, self.key.items);
        if (slot.found_existing) return slot.value_ptr.*;
        errdefer _ = self.signature_index.remove(self.key.items);
        slot.key_ptr.* = try self.arena().dupe(u8, self.key.items);
        const id: SigId = @intCast(self.signatures.items.len);
        try self.signatures.append(self.gpa, .{
            .params = try self.arena().dupe(Param, s.params),
            .results = try self.arena().dupe(Param, s.results),
            .conv = s.conv,
            .fixed = s.fixed,
        });
        slot.value_ptr.* = id;
        return id;
    }

    pub fn scalarSignature(self: *Module, params: []const Type, results: []const Type, conv: ConvId) Allocator.Error!SigId {
        var buffer: [64]Param = undefined;
        std.debug.assert(params.len + results.len <= buffer.len);
        for (params, 0..) |t, k| buffer[k] = .scalar(t);
        for (results, params.len..) |t, k| buffer[k] = .scalar(t);
        return self.signature(.{ .params = buffer[0..params.len], .results = buffer[params.len..][0..results.len], .conv = conv });
    }

    fn addSymbol(self: *Module, entry: Symbol) SymbolError!SymbolId {
        const slot = try self.symbol_index.getOrPut(self.gpa, entry.name);
        if (slot.found_existing) return error.DuplicateSymbol;
        errdefer _ = self.symbol_index.remove(entry.name);
        var owned = entry;
        owned.name = try self.arena().dupe(u8, entry.name);
        slot.key_ptr.* = owned.name;
        const id: SymbolId = @intCast(self.symbols.items.len);
        try self.symbols.append(self.gpa, owned);
        slot.value_ptr.* = id;
        return id;
    }

    pub fn function(self: *Module, name: []const u8, signature_id: SigId, linkage: Linkage) SymbolError!SymbolId {
        return self.addSymbol(.{ .name = name, .kind = .function, .linkage = linkage, .sig = signature_id });
    }

    pub fn absolute(self: *Module, name: []const u8, signature_id: SigId) SymbolError!SymbolId {
        return self.addSymbol(.{ .name = name, .kind = .absolute, .linkage = .import, .sig = signature_id });
    }

    pub fn importData(self: *Module, name: []const u8, kind: SymbolKind) SymbolError!SymbolId {
        return self.importDataExtent(name, kind, 0);
    }

    pub fn importDataExtent(self: *Module, name: []const u8, kind: SymbolKind, extent: u32) SymbolError!SymbolId {
        std.debug.assert(kind == .data or kind == .tls);
        return self.addSymbol(.{ .name = name, .kind = kind, .linkage = .import, .extent = extent });
    }

    pub fn dataObject(self: *Module, name: []const u8, kind: SymbolKind, linkage: Linkage, object: Data) SymbolError!SymbolId {
        std.debug.assert((kind == .data or kind == .tls) and linkage != .import);
        const index: u32 = @intCast(self.data.items.len);
        try self.data.append(self.gpa, try object.clone(self.arena()));
        errdefer _ = self.data.pop();
        return self.addSymbol(.{ .name = name, .kind = kind, .linkage = linkage, .def = index });
    }

    pub fn alignCode(self: *Module, id: SymbolId, align_log2: u8) void {
        std.debug.assert(self.symbols.items[id].kind == .function);
        self.symbols.items[id].code_align_log2 = align_log2;
    }

    pub fn renameSymbol(self: *Module, id: SymbolId, new_name: []const u8) SymbolError!void {
        if (std.mem.eql(u8, self.symbols.items[id].name, new_name)) return;
        if (self.symbol_index.contains(new_name)) return error.DuplicateSymbol;
        const owned = try self.arena().dupe(u8, new_name);
        try self.symbol_index.put(self.gpa, owned, id);
        _ = self.symbol_index.remove(self.symbols.items[id].name);
        self.symbols.items[id].name = owned;
    }

    pub fn replaceData(self: *Module, id: SymbolId, object: Data) Allocator.Error!void {
        const s = self.symbols.items[id];
        std.debug.assert((s.kind == .data or s.kind == .tls) and s.def != none);
        self.data.items[s.def] = try object.clone(self.arena());
    }

    pub fn defineData(self: *Module, id: SymbolId, linkage: Linkage, object: Data) error{ OutOfMemory, AlreadyDefined }!void {
        const s = &self.symbols.items[id];
        std.debug.assert((s.kind == .data or s.kind == .tls) and linkage != .import);
        if (s.def != none) return error.AlreadyDefined;
        const index: u32 = @intCast(self.data.items.len);
        try self.data.append(self.gpa, try object.clone(self.arena()));
        s.linkage = linkage;
        s.def = index;
    }

    pub fn define(self: *Module, id: SymbolId, f: Function) error{ OutOfMemory, NotAFunction, AlreadyDefined }!void {
        const s = &self.symbols.items[id];
        if (s.kind != .function or s.linkage == .import) return error.NotAFunction;
        if (s.def != none) return error.AlreadyDefined;
        s.def = @intCast(self.bodies.items.len);
        try self.bodies.append(self.gpa, f);
    }

    pub fn replace(self: *Module, id: SymbolId, f: Function) void {
        const old = &self.bodies.items[self.symbols.items[id].def];
        old.deinit(self.gpa);
        old.* = f;
    }

    pub fn intrinsic(self: *Module, desc: Intrinsic) error{ OutOfMemory, DuplicateIntrinsic }!Op {
        if (self.findIntrinsic(desc.name) != null or Op.fromName(desc.name) != null) return error.DuplicateIntrinsic;
        const id = Op.core_count + self.intrinsics.items.len;
        try self.intrinsics.append(self.gpa, .{
            .name = try self.arena().dupe(u8, desc.name),
            .operands = try self.arena().dupe(Type, desc.operands),
            .result = desc.result,
            .effect = desc.effect,
        });
        return @fromBackingInt(@intCast(id));
    }

    pub fn findIntrinsic(self: *const Module, name: []const u8) ?Op {
        for (self.intrinsics.items, 0..) |d, k| {
            if (std.mem.eql(u8, d.name, name)) return @fromBackingInt(@intCast(Op.core_count + k));
        }
        return null;
    }

    pub fn intrinsicInfo(self: *const Module, op: Op) ?Intrinsic {
        const k = @backingInt(op);
        if (k < Op.core_count or k - Op.core_count >= self.intrinsics.items.len) return null;
        return self.intrinsics.items[k - Op.core_count];
    }

    pub fn opName(self: *const Module, op: Op) []const u8 {
        if (op.isCore()) return op.info().name;
        if (self.intrinsicInfo(op)) |d| return d.name;
        return "?";
    }

    pub fn opEffect(self: *const Module, op: Op) Effect {
        if (op.isCore()) return op.effect();
        if (self.intrinsicInfo(op)) |d| return d.effect;
        return .writes;
    }

    fn internFile(self: *Module, name: []const u8) error{OutOfMemory}!u32 {
        const last = self.last_location_file;
        if (last < self.location_files.items.len and std.mem.eql(u8, self.location_files.items[last], name)) return last;
        const found = try self.location_file_index.getOrPut(self.gpa, name);
        if (found.found_existing) {
            self.last_location_file = found.value_ptr.*;
            return found.value_ptr.*;
        }
        errdefer self.location_file_index.removeByPtr(found.key_ptr);
        const duped = try self.arena().dupe(u8, name);
        try self.location_files.append(self.gpa, duped);
        const id: u32 = @intCast(self.location_files.items.len - 1);
        found.key_ptr.* = duped;
        found.value_ptr.* = id;
        self.last_location_file = id;
        return id;
    }

    fn ensureLocationIndex(self: *Module) error{OutOfMemory}!void {
        if (self.location_file_index.count() < self.location_files.items.len) {
            try self.location_file_index.ensureTotalCapacity(self.gpa, @intCast(self.location_files.items.len));
            var i: usize = self.location_file_index.count();
            while (i < self.location_files.items.len) : (i += 1) {
                self.location_file_index.putAssumeCapacityNoClobber(self.location_files.items[i], @intCast(i));
            }
        }
        if (self.location_index.count() < self.locations.items.len) {
            const ctx: LocationEntry.MapContext = .{ .items = self.locations.items };
            try self.location_index.ensureTotalCapacityContext(self.gpa, @intCast(self.locations.items.len), ctx);
            var i: usize = self.location_index.count();
            while (i < self.locations.items.len) : (i += 1) {
                self.location_index.putAssumeCapacityNoClobberContext(@intCast(i + 1), {}, ctx);
            }
        }
    }

    pub fn internFileId(self: *Module, name: []const u8) error{OutOfMemory}!u32 {
        if (self.location_index.count() < self.locations.items.len or self.location_file_index.count() < self.location_files.items.len) {
            try self.ensureLocationIndex();
        }
        return self.internFile(name);
    }

    pub fn internDebugNameId(self: *Module, name: []const u8) error{OutOfMemory}!u32 {
        return self.internDebugName(name);
    }

    pub fn locationByFileId(self: *Module, file_id: u32, line: u32, column: u32, frame: u32) error{OutOfMemory}!Loc {
        if (self.location_index.count() < self.locations.items.len or self.location_file_index.count() < self.location_files.items.len) {
            try self.ensureLocationIndex();
        }
        const stored: LocationEntry = .{ .file = file_id, .line = line, .column = column, .frame = frame };
        const found = try self.location_index.getOrPutContextAdapted(
            self.gpa,
            stored,
            LocationEntry.AdaptedContext{ .items = self.locations.items },
            LocationEntry.MapContext{ .items = self.locations.items },
        );
        if (found.found_existing) return found.key_ptr.*;
        errdefer self.location_index.removeByPtr(found.key_ptr);
        try self.locations.append(self.gpa, stored);
        const loc: Loc = @intCast(self.locations.items.len);
        found.key_ptr.* = loc;
        return loc;
    }

    pub fn location(self: *Module, at: Location) error{OutOfMemory}!Loc {
        if (self.location_index.count() < self.locations.items.len or self.location_file_index.count() < self.location_files.items.len) {
            try self.ensureLocationIndex();
        }
        const file_id = try self.internFile(at.file);
        return self.locationByFileId(file_id, at.line, at.column, at.frame);
    }

    pub fn locationEntry(self: *const Module, loc: Loc) ?LocationEntry {
        return if (loc == 0) null else self.locations.items[loc - 1];
    }

    pub fn locationOf(self: *const Module, loc: Loc) ?Location {
        if (loc == 0) return null;
        const entry = self.locations.items[loc - 1];
        return .{
            .file = self.location_files.items[entry.file],
            .line = entry.line,
            .column = entry.column,
            .frame = entry.frame,
        };
    }

    fn internDebugName(self: *Module, name: []const u8) error{OutOfMemory}!u32 {
        const found = try self.debug_name_index.getOrPut(self.gpa, name);
        if (found.found_existing) return found.value_ptr.*;
        errdefer self.debug_name_index.removeByPtr(found.key_ptr);
        const duped = try self.arena().dupe(u8, name);
        try self.debug_names.append(self.gpa, duped);
        found.key_ptr.* = duped;
        found.value_ptr.* = @intCast(self.debug_names.items.len - 1);
        return found.value_ptr.*;
    }

    pub fn inlineFrameByNameId(self: *Module, name_id: u32, call: Loc) error{OutOfMemory}!u32 {
        const key: FrameEntry = .{ .name = name_id, .call = call };
        const found = try self.inline_frame_index.getOrPut(self.gpa, key);
        if (found.found_existing) return found.value_ptr.*;
        errdefer self.inline_frame_index.removeByPtr(found.key_ptr);
        try self.inline_frames.append(self.gpa, key);
        found.value_ptr.* = @intCast(self.inline_frames.items.len);
        return found.value_ptr.*;
    }

    pub fn inlineFrame(self: *Module, name: []const u8, call: Loc) error{OutOfMemory}!u32 {
        return self.inlineFrameByNameId(try self.internDebugName(name), call);
    }

    pub fn inlineFrameEntry(self: *const Module, frame: u32) ?FrameEntry {
        return if (frame == 0) null else self.inline_frames.items[frame - 1];
    }

    pub fn inlineFrameOf(self: *const Module, frame: u32) ?InlineFrame {
        if (frame == 0) return null;
        const entry = self.inline_frames.items[frame - 1];
        return .{ .name = self.debug_names.items[entry.name], .call = entry.call };
    }

    pub fn debugUnit(self: *Module, name: []const u8, dir: []const u8) error{OutOfMemory}!u32 {
        for (self.debug_units.items, 1..) |unit, k| {
            if (std.mem.eql(u8, unit.name, name) and std.mem.eql(u8, unit.dir, dir)) return @intCast(k);
        }
        try self.debug_units.append(self.gpa, .{ .name = try self.arena().dupe(u8, name), .dir = try self.arena().dupe(u8, dir) });
        return @intCast(self.debug_units.items.len);
    }

    pub fn debugUnitOf(self: *const Module, unit: u32) ?DebugUnit {
        return if (unit == 0) null else self.debug_units.items[unit - 1];
    }

    pub fn setSymbolDebug(self: *Module, id: SymbolId, debug: SymbolDebug) error{OutOfMemory}!void {
        if (self.symbol_debug.items.len <= id) try self.symbol_debug.appendNTimes(self.gpa, .{}, id + 1 - self.symbol_debug.items.len);
        self.symbol_debug.items[id] = .{ .name = try self.arena().dupe(u8, debug.name), .unit = debug.unit };
    }

    pub fn symbolDebug(self: *const Module, id: SymbolId) SymbolDebug {
        return if (id < self.symbol_debug.items.len) self.symbol_debug.items[id] else .{};
    }

    pub fn adoptDebug(self: *Module, from: *const Module) error{OutOfMemory}!void {
        std.debug.assert(self.locations.items.len == 0 and self.inline_frames.items.len == 0);
        try self.location_files.ensureTotalCapacityPrecise(self.gpa, from.location_files.items.len);
        for (from.location_files.items) |name| {
            self.location_files.appendAssumeCapacity(try self.arena().dupe(u8, name));
        }
        try self.locations.ensureTotalCapacityPrecise(self.gpa, from.locations.items.len);
        self.locations.appendSliceAssumeCapacity(from.locations.items);
        for (from.debug_names.items) |name| _ = try self.internDebugName(name);
        try self.inline_frames.appendSlice(self.gpa, from.inline_frames.items);
        try self.inline_frame_index.ensureTotalCapacity(self.gpa, @intCast(from.inline_frames.items.len));
        for (self.inline_frames.items, 1..) |entry, k| self.inline_frame_index.putAssumeCapacity(entry, @intCast(k));
        for (from.debug_units.items) |unit| _ = try self.debugUnit(unit.name, unit.dir);
        try self.symbol_debug.ensureTotalCapacityPrecise(self.gpa, from.symbol_debug.items.len);
        for (from.symbol_debug.items) |debug| self.symbol_debug.appendAssumeCapacity(.{ .name = try self.arena().dupe(u8, debug.name), .unit = debug.unit });
    }

    pub fn find(self: *const Module, name: []const u8) ?SymbolId {
        return self.symbol_index.get(name);
    }

    pub fn symbol(self: *const Module, id: SymbolId) Symbol {
        return self.symbols.items[id];
    }

    pub fn sig(self: *const Module, id: SigId) Signature {
        return self.signatures.items[id];
    }

    pub fn body(self: *const Module, id: SymbolId) ?*const Function {
        const s = self.symbols.items[id];
        if (s.kind != .function or s.def == none) return null;
        return &self.bodies.items[s.def];
    }

    pub fn eql(a: *const Module, b: *const Module) bool {
        if (a.conventions.items.len != b.conventions.items.len) return false;
        for (a.conventions.items, b.conventions.items) |x, y| {
            if (!std.mem.eql(u8, x.name, y.name)) return false;
        }
        if (a.intrinsics.items.len != b.intrinsics.items.len) return false;
        for (a.intrinsics.items, b.intrinsics.items) |x, y| {
            if (!std.mem.eql(u8, x.name, y.name) or x.result != y.result or x.effect != y.effect) return false;
            if (!std.mem.eql(Type, x.operands, y.operands)) return false;
        }
        if (a.symbols.items.len != b.symbols.items.len) return false;
        for (a.symbols.items, b.symbols.items) |x, y| {
            if (!std.mem.eql(u8, x.name, y.name) or x.kind != y.kind or x.linkage != y.linkage or x.extent != y.extent) return false;
            if ((x.sig == none) != (y.sig == none)) return false;
            if (x.sig != none and !sigEql(a, x.sig, b, y.sig)) return false;
            if ((x.def == none) != (y.def == none)) return false;
            if (x.def == none) continue;
            switch (x.kind) {
                .function => if (!a.bodies.items[x.def].eql(a, &b.bodies.items[y.def], b)) return false,
                .data, .tls => if (!dataEql(a.data.items[x.def], b.data.items[y.def])) return false,
                .absolute => {},
            }
        }
        return true;
    }
};

pub fn layoutEql(ma: *const Module, la: LayoutId, mb: *const Module, lb: LayoutId) bool {
    if ((la == none) != (lb == none)) return false;
    if (la == none) return true;
    const x = ma.layouts.items[la];
    const y = mb.layouts.items[lb];
    if (x.size != y.size or x.align_log2 != y.align_log2 or x.fields.len != y.fields.len) return false;
    for (x.fields, y.fields) |f, g| {
        if (f.offset != g.offset or f.ty != g.ty) return false;
    }
    return true;
}

fn paramsEql(ma: *const Module, xs: []const Param, mb: *const Module, ys: []const Param) bool {
    if (xs.len != ys.len) return false;
    for (xs, ys) |x, y| {
        if (x.ty != y.ty or x.ext != y.ext or x.extent != y.extent or x.span != y.span or x.sret != y.sret or !layoutEql(ma, x.layout, mb, y.layout)) return false;
    }
    return true;
}

pub fn sigEql(ma: *const Module, sa: SigId, mb: *const Module, sb: SigId) bool {
    if (sa >= ma.signatures.items.len or sb >= mb.signatures.items.len) return sa == sb;
    const x = ma.sig(sa);
    const y = mb.sig(sb);
    if (x.fixed != y.fixed) return false;
    if (!std.mem.eql(u8, ma.conventions.items[x.conv].name, mb.conventions.items[y.conv].name)) return false;
    return paramsEql(ma, x.params, mb, y.params) and paramsEql(ma, x.results, mb, y.results);
}

fn dataEql(x: Data, y: Data) bool {
    if (x.size != y.size or x.align_log2 != y.align_log2 or x.writable != y.writable) return false;
    if (x.relocs.len != y.relocs.len) return false;
    for (x.relocs, y.relocs) |r, s| {
        if (r.offset != s.offset or r.symbol != s.symbol or r.addend != s.addend) return false;
    }
    const n = @max(x.bytes.len, y.bytes.len);
    for (0..n) |k| {
        const p: u8 = if (k < x.bytes.len) x.bytes[k] else 0;
        const q: u8 = if (k < y.bytes.len) y.bytes[k] else 0;
        if (p != q) return false;
    }
    return true;
}
