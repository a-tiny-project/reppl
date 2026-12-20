const std = @import("std");
const builtin = @import("builtin");
const ir = @import("core");
const work = @import("work");
const obj_debug = @import("tldr_image").object.debug;

const Allocator = std.mem.Allocator;

pub const LineInfo = obj_debug.LineInfo;
pub const LineEntry = obj_debug.LineEntry;
pub const RelocatableLine = obj_debug.RelocatableLine;
pub const RelocatableFrame = obj_debug.RelocatableFrame;
pub const RelocatableUnit = obj_debug.RelocatableUnit;
pub const RelocatableFunction = obj_debug.RelocatableFunction;
pub const RelocatableEhFrame = obj_debug.RelocatableEhFrame;
pub const RelocatableDwarf = obj_debug.RelocatableDwarf;
pub const RelocatableDwarfOptions = obj_debug.RelocatableDwarfOptions;
pub const buildRelocatableEhFrame = obj_debug.buildRelocatableEhFrame;
pub const buildRelocatableEhFrameWith = obj_debug.buildRelocatableEhFrameWith;
pub const buildRelocatableDwarf = obj_debug.buildRelocatableDwarf;
pub const buildRelocatableDwarfWith = obj_debug.buildRelocatableDwarfWith;

const LocationView = struct {
    file: ?[]const u8 = null,
    line: u32 = 0,
    column: u32 = 0,
    name: ?[]const u8 = null,
};

const StringTable = struct {
    allocator: Allocator,
    items: std.ArrayListUnmanaged([]const u8),
    index: std.StringHashMapUnmanaged(usize),

    fn init(allocator: Allocator) StringTable {
        return .{
            .allocator = allocator,
            .items = .empty,
            .index = .{},
        };
    }

    fn deinit(self: *StringTable) void {
        for (self.items.items) |item| {
            self.allocator.free(item);
        }
        self.items.deinit(self.allocator);
        self.index.deinit(self.allocator);
    }

    fn reset(self: *StringTable) void {
        for (self.items.items) |item| {
            self.allocator.free(item);
        }
        self.items.clearRetainingCapacity();
        self.index.clearRetainingCapacity();
    }

    fn take(self: *StringTable) StringTable {
        const out = self.*;
        self.* = StringTable.init(self.allocator);
        return out;
    }

    fn intern(self: *StringTable, s: []const u8) Allocator.Error![]const u8 {
        if (s.len == 0) return s;
        if (self.index.get(s)) |idx| {
            return self.items.items[idx];
        }
        const owned = try self.allocator.dupe(u8, s);
        errdefer self.allocator.free(owned);
        try self.items.append(self.allocator, owned);
        errdefer _ = self.items.pop();
        try self.index.put(self.allocator, owned, self.items.items.len - 1);
        return owned;
    }
};

pub const LineTable = struct {
    allocator: Allocator,
    entries: []LineEntry,
    strings: StringTable,

    pub fn deinit(self: *LineTable) void {
        self.strings.deinit();
        if (self.entries.len != 0) {
            self.allocator.free(self.entries);
        }
        self.* = undefined;
    }

    pub fn isEmpty(self: *const LineTable) bool {
        return self.entries.len == 0;
    }

    pub fn copy(self: *const LineTable, allocator: Allocator) Allocator.Error!LineTable {
        var strings = StringTable.init(allocator);
        errdefer strings.deinit();
        const entries: []LineEntry = if (self.entries.len == 0) &.{} else try allocator.alloc(LineEntry, self.entries.len);
        errdefer if (entries.len != 0) allocator.free(entries);
        for (entries, self.entries) |*kept, entry| kept.* = .{ .offset = entry.offset, .info = .{
            .file = if (entry.info.file) |file| try strings.intern(file) else null,
            .line = entry.info.line,
            .column = entry.info.column,
            .name = if (entry.info.name) |name| try strings.intern(name) else null,
            .op_name = try strings.intern(entry.info.op_name),
        } };
        return .{ .allocator = allocator, .entries = entries, .strings = strings };
    }

    pub fn lookup(self: *const LineTable, offset: u32) ?LineInfo {
        if (self.entries.len == 0) return null;

        var lo: usize = 0;
        var hi: usize = self.entries.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.entries[mid].offset > offset) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }

        if (lo == 0) return null;
        return self.entries[lo - 1].info;
    }
};

pub const LineTableBuilder = struct {
    allocator: Allocator,
    entries: std.ArrayListUnmanaged(LineEntry),
    strings: StringTable,

    pub fn init(allocator: Allocator) LineTableBuilder {
        return .{
            .allocator = allocator,
            .entries = .empty,
            .strings = StringTable.init(allocator),
        };
    }

    pub fn deinit(self: *LineTableBuilder) void {
        self.entries.deinit(self.allocator);
        self.strings.deinit();
    }

    pub fn reset(self: *LineTableBuilder) void {
        self.entries.clearRetainingCapacity();
        self.strings.reset();
    }

    pub fn reserve(self: *LineTableBuilder, entries: usize) Allocator.Error!void {
        try self.entries.ensureTotalCapacityPrecise(self.allocator, entries);
    }

    pub fn record(self: *LineTableBuilder, offset: u32, loc: ir.Location, op_name: []const u8) Allocator.Error!void {
        const view = pickLocation(loc);

        const info = LineInfo{
            .file = if (view.file) |file| try self.strings.intern(file) else null,
            .line = view.line,
            .column = view.column,
            .name = if (view.name) |name| try self.strings.intern(name) else null,
            .op_name = try self.strings.intern(op_name),
        };

        if (self.entries.items.len > 0) {
            const last = &self.entries.items[self.entries.items.len - 1];
            if (last.offset == offset) {
                last.* = .{ .offset = offset, .info = info };
                return;
            }
            if (lineInfoEql(last.info, info)) return;
        }

        try self.entries.append(self.allocator, .{ .offset = offset, .info = info });
    }

    pub fn moveOffsets(self: *LineTableBuilder, mapping: anytype) void {
        var kept: usize = 0;
        for (self.entries.items) |entry| {
            const offset: u32 = @intCast(mapping.map(entry.offset));
            if (kept > 0 and self.entries.items[kept - 1].offset == offset) kept -= 1;
            if (kept > 0 and lineInfoEql(self.entries.items[kept - 1].info, entry.info)) continue;
            self.entries.items[kept] = .{ .offset = offset, .info = entry.info };
            kept += 1;
        }
        self.entries.shrinkRetainingCapacity(kept);
    }

    pub fn finish(self: *LineTableBuilder) Allocator.Error!LineTable {
        var entries: []LineEntry = &.{};
        if (self.entries.items.len != 0) {
            entries = try self.entries.toOwnedSlice(self.allocator);
        } else if (self.entries.capacity != 0) {
            self.entries.deinit(self.allocator);
        } else {
            self.entries.clearRetainingCapacity();
        }
        const strings = self.strings.take();
        self.entries = .empty;
        return .{
            .allocator = self.allocator,
            .entries = entries,
            .strings = strings,
        };
    }
};

fn lineInfoEql(a: LineInfo, b: LineInfo) bool {
    return optionalStrEql(a.file, b.file) and
        a.line == b.line and
        a.column == b.column and
        optionalStrEql(a.name, b.name) and
        std.mem.eql(u8, a.op_name, b.op_name);
}

fn optionalStrEql(a: ?[]const u8, b: ?[]const u8) bool {
    if (a == null and b == null) return true;
    if (a == null or b == null) return false;
    return std.mem.eql(u8, a.?, b.?);
}

fn pickLocation(loc: ir.Location) LocationView {
    return switch (loc) {
        .unknown => .{},
        .file => |f| .{
            .file = f.filename,
            .line = f.line,
            .column = f.column,
        },
        .file_range => |range| .{
            .file = range.filename,
            .line = range.start.line,
            .column = range.start.column,
        },
        .name => |n| blk: {
            var view = if (n.child) |child| pickLocation(child.*) else LocationView{};
            view.name = n.name;
            break :blk view;
        },
        .fused => |f| blk: {
            var fallback: LocationView = .{};
            for (f.locations) |item| {
                const view = pickLocation(item);
                if (view.file != null) break :blk view;
                if (fallback.name == null and view.name != null) {
                    fallback = view;
                }
            }
            break :blk fallback;
        },
        .call_site => |c| blk: {
            const caller = pickLocation(c.caller.*);
            if (caller.file != null or caller.name != null) break :blk caller;
            break :blk pickLocation(c.callee.*);
        },
    };
}

pub const JitDebugHandle = struct {
    entry: ?*JitCodeEntry,
    object: []u8,

    pub fn deinit(self: *JitDebugHandle, allocator: Allocator) void {
        if (self.entry) |entry| {
            unregisterGdbEntry(entry);
            allocator.destroy(entry);
        }
        allocator.free(self.object);
        self.* = undefined;
    }
};

pub const JitDebugSupport = struct {
    supported: bool,
    reason: ?[]const u8 = null,
    note: ?[]const u8 = null,
};

pub fn jitDebugSupportFor(os_tag: std.Target.Os.Tag, arch: std.Target.Cpu.Arch) JitDebugSupport {
    if (os_tag != .linux and os_tag != .macos) {
        return .{
            .supported = false,
            .reason = "JIT debug registration is only available on Linux/macOS",
        };
    }
    if (arch != .x86_64 and arch != .aarch64) {
        return .{
            .supported = false,
            .reason = "JIT debug registration is only available on x86_64/aarch64",
        };
    }
    const note: ?[]const u8 = if (os_tag == .macos)
        "lldb requires `settings set plugin.jit-loader.gdb.enable on` to load JIT debug objects"
    else
        null;
    return .{ .supported = true, .note = note };
}

pub fn jitDebugSupport(arch: std.Target.Cpu.Arch) JitDebugSupport {
    return jitDebugSupportFor(builtin.os.tag, arch);
}

pub fn supportsJitDebugInfo(arch: std.Target.Cpu.Arch) bool {
    return jitDebugSupport(arch).supported;
}

pub fn buildElfDebugObject(
    allocator: Allocator,
    arch: std.Target.Cpu.Arch,
    code_addr: usize,
    code: []const u8,
    table: *const LineTable,
    func_name: []const u8,
) Allocator.Error![]u8 {
    return obj_debug.buildElfDebugObject(allocator, arch, code_addr, code, table.entries, func_name);
}

pub fn registerJitDebugInfo(
    allocator: Allocator,
    arch: std.Target.Cpu.Arch,
    code_addr: usize,
    code: []const u8,
    table: *const LineTable,
    func_name: []const u8,
) Allocator.Error!?JitDebugHandle {
    if (!supportsJitDebugInfo(arch) or table.isEmpty()) return null;

    const object = try buildElfDebugObject(allocator, arch, code_addr, code, table, func_name);
    errdefer allocator.free(object);

    const entry = try allocator.create(JitCodeEntry);
    errdefer allocator.destroy(entry);

    registerGdbEntry(entry, object);

    return .{
        .entry = entry,
        .object = object,
    };
}

const JitCodeEntry = extern struct {
    next: ?*JitCodeEntry,
    prev: ?*JitCodeEntry,
    symfile_addr: [*]const u8,
    symfile_size: u64,
};

const JitDescriptor = extern struct {
    version: u32,
    action_flag: u32,
    relevant_entry: ?*JitCodeEntry,
    first_entry: ?*JitCodeEntry,
};

const JitAction = enum(u32) {
    no_action = 0,
    register_fn = 1,
    unregister_fn = 2,
};

export var __jit_debug_descriptor: JitDescriptor = .{
    .version = 1,
    .action_flag = @backingInt(JitAction.no_action),
    .relevant_entry = null,
    .first_entry = null,
};

export fn __jit_debug_register_code() callconv(.c) void {
    std.mem.doNotOptimizeAway(&__jit_debug_descriptor);
}

var registration_mutex: work.parallel.Mutex = .{};

fn registerGdbEntry(entry: *JitCodeEntry, object: []const u8) void {
    std.debug.assert(object.len != 0);
    registration_mutex.lock();
    defer registration_mutex.unlock();
    std.debug.assert(__jit_debug_descriptor.action_flag == @backingInt(JitAction.no_action));

    entry.* = .{
        .next = __jit_debug_descriptor.first_entry,
        .prev = null,
        .symfile_addr = object.ptr,
        .symfile_size = object.len,
    };
    if (__jit_debug_descriptor.first_entry) |first| {
        first.prev = entry;
    }
    __jit_debug_descriptor.first_entry = entry;
    notifyDebugger(entry, .register_fn);
}

fn unregisterGdbEntry(entry: *JitCodeEntry) void {
    registration_mutex.lock();
    defer registration_mutex.unlock();
    std.debug.assert(__jit_debug_descriptor.action_flag == @backingInt(JitAction.no_action));

    if (entry.prev) |prev| {
        prev.next = entry.next;
    } else {
        __jit_debug_descriptor.first_entry = entry.next;
    }
    if (entry.next) |next| {
        next.prev = entry.prev;
    }
    notifyDebugger(entry, .unregister_fn);
}

fn notifyDebugger(entry: *JitCodeEntry, action: JitAction) void {
    std.debug.assert(action != .no_action);
    __jit_debug_descriptor.relevant_entry = entry;
    __jit_debug_descriptor.action_flag = @backingInt(action);
    @call(.never_inline, __jit_debug_register_code, .{});
    __jit_debug_descriptor.action_flag = @backingInt(JitAction.no_action);
}
