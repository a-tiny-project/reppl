const std = @import("std");
const capacity = @import("capacity");

const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;
const Phase = capacity.Phase;

pub const PhaseViolations = struct {
    allocations: u64 = 0,
    resizes: u64 = 0,
    remaps: u64 = 0,
    frees: u64 = 0,

    pub fn total(self: PhaseViolations) u64 {
        return self.allocations + self.resizes + self.remaps + self.frees;
    }
};

pub const violation_site_capacity = 16;

pub const ViolationSites = struct {
    addresses: [violation_site_capacity]usize = @splat(0),
    count: u8 = 0,

    pub fn slice(self: *const ViolationSites) []const usize {
        return self.addresses[0..self.count];
    }
};

const ViolationBehavior = enum {
    panic,
    record,
    observe,
};

pub const SealedPhaseAllocator = PhaseAllocator(.panic);
pub const ObservingPhaseAllocator = PhaseAllocator(.observe);

fn PhaseAllocator(comptime behavior: ViolationBehavior) type {
    return struct {
        control: *Control,

        const Self = @This();
        const SiteStorage = if (behavior == .observe)
            [violation_site_capacity]std.atomic.Value(usize)
        else
            void;
        const Control = struct {
            backing: Allocator,
            phase_state: std.atomic.Value(Phase),
            allocation_violations: std.atomic.Value(usize),
            resize_violations: std.atomic.Value(usize),
            remap_violations: std.atomic.Value(usize),
            free_violations: std.atomic.Value(usize),
            violation_sites: SiteStorage,
        };

        pub const control_footprint: struct { size: usize, alignment: usize } = .{
            .size = @sizeOf(Control),
            .alignment = @alignOf(Control),
        };

        pub fn init(backing: Allocator) Allocator.Error!Self {
            const control = try backing.create(Control);
            control.* = .{
                .backing = backing,
                .phase_state = std.atomic.Value(Phase).init(.initialization),
                .allocation_violations = std.atomic.Value(usize).init(0),
                .resize_violations = std.atomic.Value(usize).init(0),
                .remap_violations = std.atomic.Value(usize).init(0),
                .free_violations = std.atomic.Value(usize).init(0),
                .violation_sites = if (comptime behavior == .observe) @splat(.init(0)) else {},
            };
            return .{ .control = control };
        }

        pub fn deinit(self: *Self) void {
            self.requirePhase(.teardown);
            const control = self.control;
            const backing = control.backing;
            self.* = undefined;
            backing.destroy(control);
        }

        pub fn initializationAllocator(self: *Self) Allocator {
            self.requirePhase(.initialization);
            return self.allocator();
        }

        pub fn seal(self: *Self) void {
            if (comptime @hasDecl(@import("builtin"), "choir_discipline")) {
                @import("builtin").choir_discipline.phase(0, .steady);
            }
            const previous = self.control.phase_state.cmpxchgStrong(
                .initialization,
                .steady,
                .acq_rel,
                .acquire,
            );
            if (previous != null) {
                @panic("sealed phase allocator can only seal initialization");
            }
        }

        pub fn abortInitialization(self: *Self) void {
            if (comptime @hasDecl(@import("builtin"), "choir_discipline")) {
                @import("builtin").choir_discipline.phase(0, .teardown);
            }
            if (self.control.phase_state.cmpxchgStrong(.initialization, .teardown, .acq_rel, .acquire) != null) {
                @panic("sealed phase allocator can only abort initialization");
            }
        }

        pub fn beginTeardown(self: *Self) void {
            if (comptime @hasDecl(@import("builtin"), "choir_discipline")) {
                @import("builtin").choir_discipline.phase(0, .teardown);
            }
            if (self.control.phase_state.cmpxchgStrong(.steady, .teardown, .acq_rel, .acquire) != null) {
                @panic("sealed phase allocator teardown is terminal");
            }
        }

        pub fn teardownAllocator(self: *Self) Allocator {
            self.requirePhase(.teardown);
            return self.allocator();
        }

        pub fn phase(self: *const Self) Phase {
            return self.control.phase_state.load(.acquire);
        }

        pub fn violations(self: *const Self) PhaseViolations {
            return .{
                .allocations = @intCast(self.control.allocation_violations.load(.acquire)),
                .resizes = @intCast(self.control.resize_violations.load(.acquire)),
                .remaps = @intCast(self.control.remap_violations.load(.acquire)),
                .frees = @intCast(self.control.free_violations.load(.acquire)),
            };
        }

        pub fn violationSites(self: *const Self) ViolationSites {
            var sites = ViolationSites{};
            if (comptime behavior != .observe) return sites;
            for (&self.control.violation_sites) |*slot| {
                const address = slot.load(.acquire);
                if (address == 0) continue;
                sites.addresses[sites.count] = address;
                sites.count += 1;
            }
            return sites;
        }

        fn allocator(self: *Self) Allocator {
            return .{ .ptr = self.control, .vtable = &vtable };
        }

        fn requirePhase(self: *const Self, expected: Phase) void {
            if (self.phase() != expected) {
                @panic("sealed phase allocator used from the wrong phase");
            }
        }

        fn violation(self: *Self, operation: Operation, return_address: usize) void {
            switch (operation) {
                .allocation => _ = self.control.allocation_violations.fetchAdd(1, .monotonic),
                .resize => _ = self.control.resize_violations.fetchAdd(1, .monotonic),
                .remap => _ = self.control.remap_violations.fetchAdd(1, .monotonic),
                .free => _ = self.control.free_violations.fetchAdd(1, .monotonic),
            }
            self.recordViolationSite(return_address);
            if (comptime behavior == .panic) {
                switch (operation) {
                    .allocation => @panic("allocation attempted during sealed phase"),
                    .resize => @panic("resize attempted during sealed phase"),
                    .remap => @panic("remap attempted during sealed phase"),
                    .free => @panic("free attempted during sealed phase"),
                }
            }
        }

        fn recordViolationSite(self: *Self, return_address: usize) void {
            if (comptime behavior != .observe) return;
            if (return_address == 0) return;
            for (&self.control.violation_sites) |*slot| {
                const existing = slot.load(.acquire);
                if (existing == return_address) return;
                if (existing != 0) continue;
                const raced = slot.cmpxchgStrong(0, return_address, .acq_rel, .acquire) orelse return;
                if (raced == return_address) return;
            }
        }

        fn rawAlloc(
            context: *anyopaque,
            len: usize,
            alignment: Alignment,
            return_address: usize,
        ) ?[*]u8 {
            const control: *Control = @ptrCast(@alignCast(context));
            const self = Self{ .control = control };
            if (self.phase() != .initialization) {
                var mutable = self;
                mutable.violation(.allocation, return_address);
                if (comptime behavior != .observe) return null;
            }
            return control.backing.rawAlloc(len, alignment, return_address);
        }

        fn rawResize(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            new_len: usize,
            return_address: usize,
        ) bool {
            const control: *Control = @ptrCast(@alignCast(context));
            var self = Self{ .control = control };
            if (self.phase() != .initialization) {
                self.violation(.resize, return_address);
                if (comptime behavior != .observe) return false;
            }
            return control.backing.rawResize(memory, alignment, new_len, return_address);
        }

        fn rawRemap(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            new_len: usize,
            return_address: usize,
        ) ?[*]u8 {
            const control: *Control = @ptrCast(@alignCast(context));
            var self = Self{ .control = control };
            if (self.phase() != .initialization) {
                self.violation(.remap, return_address);
                if (comptime behavior != .observe) return null;
            }
            return control.backing.rawRemap(memory, alignment, new_len, return_address);
        }

        fn rawFree(
            context: *anyopaque,
            memory: []u8,
            alignment: Alignment,
            return_address: usize,
        ) void {
            const control: *Control = @ptrCast(@alignCast(context));
            var self = Self{ .control = control };
            const active_phase = self.phase();
            if (active_phase != .initialization and active_phase != .teardown) {
                self.violation(.free, return_address);
                if (comptime behavior != .observe) return;
            }
            control.backing.rawFree(memory, alignment, return_address);
        }

        const Operation = enum {
            allocation,
            resize,
            remap,
            free,
        };

        const vtable: Allocator.VTable = .{
            .alloc = rawAlloc,
            .resize = rawResize,
            .remap = rawRemap,
            .free = rawFree,
        };
    };
}
