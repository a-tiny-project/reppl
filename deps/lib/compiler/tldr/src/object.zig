const std = @import("std");
const incremental = @import("incremental/root.zig");
const model = @import("model.zig");

const Target = model.Target;

pub const MappedRegion = struct {
    io: std.Io,
    map: std.Io.File.MemoryMap,

    pub fn deinit(self: *MappedRegion) void {
        if (self.map.section == null) {
            self.map.write(self.io) catch {};
        }
        self.map.destroy(self.io);
    }
};

pub const LinkedImage = struct {
    bytes: []u8,
    storage: Storage = .heap,
    manifest: incremental.Manifest,

    pub const Storage = union(enum) {
        heap,
        mapped_file: MappedRegion,

        pub const Allocation = struct {
            bytes: []u8,
            storage: Storage,

            pub fn deinit(self: *Allocation, allocator: std.mem.Allocator) void {
                switch (self.storage) {
                    .heap => allocator.free(self.bytes),
                    .mapped_file => |*region| region.deinit(),
                }
                self.* = undefined;
            }

            pub fn needsZeroFill(self: Allocation) bool {
                return switch (self.storage) {
                    .heap => true,
                    .mapped_file => |region| region.map.section == null,
                };
            }
        };

        pub fn allocate(
            allocator: std.mem.Allocator,
            len: usize,
            options: model.LinkOptions,
        ) model.Error!Allocation {
            if (options.mapped_output) |target| {
                if (len >= options.mapped_output_min_size and len > 0) {
                    const file_len = std.math.cast(u64, len) orelse return error.OutputFileError;
                    target.file.setLength(target.io, 0) catch return error.OutputFileError;
                    target.file.setLength(target.io, file_len) catch return error.OutputFileError;
                    const map = target.file.createMemoryMap(target.io, .{
                        .len = len,
                        .protection = .{ .read = true, .write = true },
                        .undefined_contents = true,
                    }) catch |err| switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => return heapAllocation(allocator, len),
                    };
                    return .{
                        .bytes = map.memory[0..len],
                        .storage = .{ .mapped_file = .{ .io = target.io, .map = map } },
                    };
                }
            }
            return heapAllocation(allocator, len);
        }

        fn heapAllocation(allocator: std.mem.Allocator, len: usize) model.Error!Allocation {
            return .{
                .bytes = try allocator.alloc(u8, len),
                .storage = .heap,
            };
        }
    };

    pub fn deinit(self: *LinkedImage, allocator: std.mem.Allocator) void {
        switch (self.storage) {
            .heap => allocator.free(self.bytes),
            .mapped_file => |*region| region.deinit(),
        }
        self.manifest.deinit(allocator);
        self.* = undefined;
    }

    pub fn isMaterialized(self: LinkedImage) bool {
        return switch (self.storage) {
            .heap => false,
            .mapped_file => true,
        };
    }

    pub fn prepareIncrementalState(
        self: *LinkedImage,
        allocator: std.mem.Allocator,
    ) std.mem.Allocator.Error!incremental.PreparedState {
        return try incremental.PreparedState.fromOwnedManifest(allocator, self.manifest.take());
    }
};

pub const Object = struct {
    target: Target,
    sections: []ObjectSection,
    symbols: []ObjectSymbol,

    pub fn deinit(self: *Object, allocator: std.mem.Allocator) void {
        if (self.sections.len != 0) allocator.free(self.sections);
        if (self.symbols.len != 0) allocator.free(self.symbols);
        self.* = undefined;
    }
};

pub const ObjectSection = struct {
    segment_name: []const u8 = "",
    name: []const u8,
    address: u64 = 0,
    size: u64,
    offset: u64,
    alignment: u64,
    flags: u64,
    section_type: u32 = 0,
    relocation_count: u32,
};

pub const ObjectSymbol = struct {
    name: []const u8,
    section_index: i32,
    value: u64,
    size: u64 = 0,
    kind: u32,
    binding: u32 = 0,
    external: bool,
    undefined: bool,
};
