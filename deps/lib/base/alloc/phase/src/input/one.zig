const std = @import("std");
const alloc_phase = @import("../root.zig");

pub const DeriveError = error{CapacityOverflow};

pub const Acquisition = packed struct {
    reader: bool = false,
    file: bool = false,
    preflight: bool = false,
    map_file_too_big: bool = false,
};

pub const Overload = enum {
    terminal,
    recoverable,
};

pub fn deriveCapacity(
    comptime Limits: type,
    comptime Capacity: type,
    comptime limit_field: []const u8,
    limits: Limits,
) DeriveError!Capacity {
    comptime requireCapacityTypes(Limits, Capacity, limit_field);
    const limit_bytes = @field(limits, limit_field);
    const storage_bytes = try alloc_phase.capacity.add(usize, limit_bytes, 1);
    std.debug.assert(storage_bytes > limit_bytes);
    std.debug.assert(storage_bytes != 0);
    var capacity: Capacity = undefined;
    @field(capacity, limit_field) = limit_bytes;
    capacity.storage_bytes = storage_bytes;
    return capacity;
}

pub fn OneRegion(comptime Spec: type) type {
    comptime requireSpec(Spec);
    return struct {
        phase: alloc_phase.capacity.Phase,
        capacity: Spec.Capacity,
        bytes: []u8,
        in_use: bool = false,
        terminal: bool = false,
        loaded_bytes: usize = 0,
        high_water_bytes: usize = 0,
        rejected_count: u64 = 0,

        const Self = @This();

        pub const FileWindow = struct {
            bytes: []const u8,
            complete: bool,
        };

        pub const Limits: type = Spec.Limits;
        pub const Capacity: type = Spec.Capacity;
        pub const Exhaustion: type = Spec.Exhaustion;
        pub const InitError = std.mem.Allocator.Error || Spec.DeriveError;
        pub const claim: alloc_phase.capacity.Declaration = .{
            .source = Spec.claim.source,
            .bindings = .{
                .owner = Self,
                .source = Spec,
                .seal = .{
                    .family = alloc_phase.capacity.selector(Self.activate),
                    .premise = .{
                        .class = .checked_semantic_fact,
                        .authority = .checker,
                    },
                },
                .teardown = .{
                    .family = alloc_phase.capacity.selector(Self.deinit),
                    .premise = .{
                        .class = .checked_semantic_fact,
                        .authority = .checker,
                    },
                },
            },
        };

        pub fn init(allocator: std.mem.Allocator, limits: Limits) InitError!Self {
            const capacity = try Capacity.derive(limits);
            const bytes = try allocator.alloc(u8, capacity.storage_bytes);
            const storage = Self{
                .phase = .initialization,
                .capacity = capacity,
                .bytes = bytes,
            };
            storage.assertRegion();
            return storage;
        }

        pub fn activate(self: *Self) void {
            std.debug.assert(self.phase == .initialization);
            self.assertRegion();
            self.phase = .steady;
        }

        pub fn preflight(self: *Self, input_bytes: u64) Exhaustion!void {
            comptime requireAcquisition(Spec.acquisition.preflight, "preflight");
            try self.requireAvailable();
            const bounded = std.math.cast(usize, input_bytes) orelse
                return self.reject();
            if (bounded > self.limitBytes()) return self.reject();
        }

        pub fn read(
            self: *Self,
            reader: *std.Io.Reader,
        ) (Exhaustion || std.Io.Reader.ShortError)![]const u8 {
            comptime requireAcquisition(Spec.acquisition.reader, "reader");
            try self.requireAvailable();
            const input_bytes = try reader.readSliceShort(self.bytes);
            return try self.admit(input_bytes);
        }

        pub fn readFile(
            self: *Self,
            dir: std.Io.Dir,
            io: std.Io,
            file_path: []const u8,
        ) ![]const u8 {
            comptime requireAcquisition(Spec.acquisition.file, "file");
            try self.requireAvailable();
            const file = if (comptime Spec.acquisition.map_file_too_big)
                dir.readFile(io, file_path, self.bytes) catch |err| switch (err) {
                    error.FileTooBig => return self.reject(),
                    else => return err,
                }
            else
                try dir.readFile(io, file_path, self.bytes);
            return try self.admit(file.len);
        }

        pub fn readFileWindow(
            self: *Self,
            dir: std.Io.Dir,
            io: std.Io,
            file_path: []const u8,
            offset: u64,
            window_bytes: usize,
        ) !FileWindow {
            comptime requireAcquisition(Spec.acquisition.file, "file");
            try self.requireAvailable();
            std.debug.assert(window_bytes > 0);
            std.debug.assert(window_bytes <= self.limitBytes());
            var file = try dir.openFile(io, file_path, .{});
            defer file.close(io);
            const read_bytes = try file.readPositionalAll(
                io,
                self.bytes[0 .. window_bytes + 1],
                offset,
            );
            const complete = read_bytes <= window_bytes;
            const admitted = try self.admit(@min(read_bytes, window_bytes));
            return .{ .bytes = admitted, .complete = complete };
        }

        pub fn release(self: *Self) void {
            std.debug.assert(self.phase == .steady);
            std.debug.assert(self.in_use);
            std.debug.assert(!self.terminal);
            self.in_use = false;
            self.loaded_bytes = 0;
        }

        pub fn status(self: *const Self) Spec.Status {
            var result: Spec.Status = undefined;
            result.phase = self.phase;
            result.in_use = self.in_use;
            if (comptime @hasField(Spec.Status, "terminal")) {
                result.terminal = self.terminal;
            }
            @field(result, Spec.limit_field) = self.limitBytes();
            result.storage_bytes = self.capacity.storage_bytes;
            @field(result, Spec.loaded_field) = self.loaded_bytes;
            @field(result, Spec.high_water_field) = self.high_water_bytes;
            @field(result, Spec.rejected_field) = self.rejected_count;
            return result;
        }

        pub fn deinit(self: *Self, allocator: std.mem.Allocator) void {
            std.debug.assert(self.phase != .teardown);
            std.debug.assert(!self.in_use);
            self.assertRegion();
            self.phase = .teardown;
            allocator.free(self.bytes);
            self.bytes = &.{};
            self.loaded_bytes = 0;
        }

        fn requireAvailable(self: *Self) Exhaustion!void {
            std.debug.assert(self.phase == .steady);
            self.assertRegion();
            std.debug.assert(self.loaded_bytes <= self.limitBytes());
            if (self.terminal) return Spec.capacity_error;
            if (self.in_use) return Spec.in_use_error;
            std.debug.assert(self.loaded_bytes == 0);
        }

        fn admit(self: *Self, input_bytes: usize) Exhaustion![]const u8 {
            std.debug.assert(self.phase == .steady);
            std.debug.assert(!self.in_use);
            std.debug.assert(!self.terminal);
            std.debug.assert(input_bytes <= self.capacity.storage_bytes);
            if (input_bytes > self.limitBytes()) return self.reject();
            self.in_use = true;
            self.loaded_bytes = input_bytes;
            self.high_water_bytes = @max(self.high_water_bytes, input_bytes);
            return self.bytes[0..input_bytes];
        }

        fn reject(self: *Self) Exhaustion {
            std.debug.assert(self.phase == .steady);
            std.debug.assert(!self.in_use);
            std.debug.assert(!self.terminal);
            std.debug.assert(self.loaded_bytes == 0);
            self.terminal = Spec.overload == .terminal;
            self.rejected_count +|= 1;
            return Spec.capacity_error;
        }

        fn limitBytes(self: *const Self) usize {
            return @field(self.capacity, Spec.limit_field);
        }

        fn assertRegion(self: *const Self) void {
            std.debug.assert(self.bytes.len == self.capacity.storage_bytes);
            std.debug.assert(self.capacity.storage_bytes > self.limitBytes());
        }
    };
}

fn requireCapacityTypes(
    comptime Limits: type,
    comptime Capacity: type,
    comptime limit_field: []const u8,
) void {
    if (!@hasField(Limits, limit_field)) @compileError("Limits lacks byte limit");
    if (@FieldType(Limits, limit_field) != usize) @compileError("limit must be usize");
    if (!@hasField(Capacity, limit_field)) @compileError("Capacity lacks byte limit");
    if (@FieldType(Capacity, limit_field) != usize) @compileError("limit must be usize");
    if (!@hasField(Capacity, "storage_bytes")) @compileError("Capacity lacks storage_bytes");
    if (@FieldType(Capacity, "storage_bytes") != usize) {
        @compileError("storage_bytes must be usize");
    }
}

fn requireSpec(comptime Spec: type) void {
    requireCapacityTypes(Spec.Limits, Spec.Capacity, Spec.limit_field);
    if (@TypeOf(Spec.claim) != alloc_phase.capacity.Declaration) {
        @compileError("invalid claim");
    }
    if (@TypeOf(Spec.in_use_error) != Spec.Exhaustion) @compileError("invalid in-use error");
    if (@TypeOf(Spec.capacity_error) != Spec.Exhaustion) @compileError("invalid capacity error");
    if (@typeInfo(Spec.Status) != .@"struct") @compileError("Status must be a struct");
    const field_count = @typeInfo(Spec.Status).@"struct".field_names.len;
    const expected_fields: usize = if (Spec.overload == .terminal) 8 else 7;
    if (field_count != expected_fields) @compileError("Status has unexpected fields");
    if (!@hasField(Spec.Status, "phase")) @compileError("Status lacks phase");
    if (@FieldType(Spec.Status, "phase") != alloc_phase.capacity.Phase) {
        @compileError("Status phase has invalid type");
    }
    if (!@hasField(Spec.Status, "in_use")) @compileError("Status lacks in_use");
    if (@FieldType(Spec.Status, "in_use") != bool) @compileError("Status in_use has invalid type");
    if (!@hasField(Spec.Status, Spec.limit_field)) @compileError("Status lacks byte limit");
    if (@FieldType(Spec.Status, Spec.limit_field) != usize) {
        @compileError("Status byte limit has invalid type");
    }
    if (!@hasField(Spec.Status, "storage_bytes")) @compileError("Status lacks storage_bytes");
    if (@FieldType(Spec.Status, "storage_bytes") != usize) {
        @compileError("Status storage_bytes has invalid type");
    }
    if (!@hasField(Spec.Status, Spec.loaded_field)) @compileError("Status lacks loaded bytes");
    if (@FieldType(Spec.Status, Spec.loaded_field) != usize) {
        @compileError("Status loaded bytes has invalid type");
    }
    if (!@hasField(Spec.Status, Spec.high_water_field)) @compileError("Status lacks high water");
    if (@FieldType(Spec.Status, Spec.high_water_field) != usize) {
        @compileError("Status high water has invalid type");
    }
    if (!@hasField(Spec.Status, Spec.rejected_field)) @compileError("Status lacks rejection count");
    if (@FieldType(Spec.Status, Spec.rejected_field) != u64) {
        @compileError("Status rejection count has invalid type");
    }
    if (Spec.overload == .terminal and !@hasField(Spec.Status, "terminal")) {
        @compileError("terminal Status lacks terminal field");
    }
    if (Spec.overload == .terminal and @FieldType(Spec.Status, "terminal") != bool) {
        @compileError("Status terminal has invalid type");
    }
    if (Spec.acquisition.map_file_too_big and !Spec.acquisition.file) {
        @compileError("FileTooBig mapping requires file acquisition");
    }
    if (!Spec.acquisition.reader and !Spec.acquisition.file) {
        @compileError("one-region input requires reader or file acquisition");
    }
}

fn requireAcquisition(comptime enabled: bool, comptime name: []const u8) void {
    if (!enabled) @compileError("one-region input does not support " ++ name);
}

fn testCapacity(comptime Limits: type) type {
    return struct {
        input_bytes: usize,
        storage_bytes: usize,

        pub fn derive(limits: Limits) DeriveError!@This() {
            return deriveCapacity(Limits, @This(), "input_bytes", limits);
        }
    };
}

fn testSpec(
    comptime LimitsType: type,
    comptime CapacityType: type,
    comptime StatusType: type,
    comptime overload_policy: Overload,
) type {
    return struct {
        pub const Limits = LimitsType;
        pub const Capacity = CapacityType;
        pub const Status = StatusType;
        pub const Exhaustion = error{ InputStorageInUse, InputCapacityExceeded };
        pub const DeriveError = @import("one.zig").DeriveError;
        pub const acquisition: Acquisition = .{
            .reader = true,
            .preflight = true,
        };
        pub const overload: Overload = overload_policy;
        pub const limit_field = "input_bytes";
        pub const loaded_field = "loaded_input_bytes";
        pub const high_water_field = "high_water_input_bytes";
        pub const rejected_field = "rejected_input_count";
        pub const in_use_error: Exhaustion = error.InputStorageInUse;
        pub const capacity_error: Exhaustion = error.InputCapacityExceeded;
        pub const claim: alloc_phase.capacity.Declaration = undefined;
    };
}
