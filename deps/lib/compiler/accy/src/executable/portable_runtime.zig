const std = @import("std");
const gpu = @import("gpu");
const portable = @import("portable.zig");
const fragment = @import("fragment.zig");
const workspace = @import("workspace.zig");
const invocation = @import("invocation.zig");

pub const Runtime = struct {
    allocator: std.mem.Allocator,
    decoded: portable.Decoded,
    loaded: *fragment.LoadedFragment,
    work: workspace.Workspace,
    quarantined: bool = false,

    pub fn create(
        allocator: std.mem.Allocator,
        backend: gpu.BackendHandle,
        bytes: []const u8,
        limits: portable.Limits,
        options: fragment.FragmentCompilerOptions,
    ) !*Runtime {
        const self = try allocator.create(Runtime);
        errdefer allocator.destroy(self);
        self.* = .{
            .allocator = allocator,
            .decoded = try portable.decode(allocator, bytes, limits),
            .loaded = undefined,
            .work = undefined,
        };
        errdefer self.decoded.deinit();
        self.loaded = try fragment.loadFragment(allocator, backend, self.decoded.takeFragment(), options);
        errdefer self.loaded.deinit();
        self.work = try workspace.Workspace.init(self.loaded, allocator, .single, .copied);
        return self;
    }

    pub fn invoke(self: *Runtime, inputs: []const []const u8, outputs: []const []u8) !invocation.RunOutcome {
        if (self.quarantined) return error.RunQuarantined;
        return invocation.run(&self.work, inputs, outputs) catch |err| {
            self.quarantined = true;
            return err;
        };
    }

    pub fn destroy(self: *Runtime) !void {
        self.work.tryDeinit() catch |err| {
            self.quarantined = true;
            return err;
        };
        self.loaded.deinit();
        self.decoded.deinit();
        const allocator = self.allocator;
        allocator.destroy(self);
    }
};
