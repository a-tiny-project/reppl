const std = @import("std");
const capacity = @import("capacity");

/// Demonstrates an implementation of the caller-provisioned exact owner
/// protocol, re-exported from the package root as `ProvisionedExactFixture`.
/// The owner accepts requested capacities from 1 to 64 bytes and requires
/// caller-provided storage at least as long as the requested count. It retains
/// the entire caller slice across its active lifecycle and returns that exact
/// slice upon deinitialization, even when the provided buffer exceeds the
/// requested capacity. Lifecycle transitions are guarded by debug assertions
/// across `initialization`, `steady`, and `teardown` phases without allocating
/// memory or holding an internal allocator. The instance remains caller-backed
/// throughout its existence. It represents a concrete demonstration fixture, so
/// its specific buffer retention and assertion choices should not be taken as
/// universal requirements for all provisioned owners.
pub const ExactOwner = struct {
    pub const storage_alignment: usize = 16;
    pub const Storage = []align(storage_alignment) u8;
    pub const Limits = struct {
        bytes: usize,
    };
    pub const Capacity = struct {
        storage_bytes: usize,

        pub const DeriveError = error{
            EmptyStorage,
            CapacityExceeded,
        };

        pub fn derive(limits: Limits) DeriveError!Capacity {
            if (limits.bytes == 0) return error.EmptyStorage;
            if (limits.bytes > storage_bytes_max) return error.CapacityExceeded;
            return .{ .storage_bytes = limits.bytes };
        }
    };
    pub const InitError = Capacity.DeriveError || error{StorageTooShort};
    pub const work_limits: capacity.WorkLimits = .{
        .transition_steps_max = 1,
        .cleanup_steps_per_call_max = 0,
        .cleanup_calls_at_capacity_max = 0,
    };
    pub const claim: capacity.Declaration = .{
        .source = .{
            .id = "alloc.provisioned_exact_fixture",
            .kind = .phase_static,
            .limit_source = .caller,
            .storage = .{
                .covered = &.{
                    .{
                        .id = "caller_byte_storage",
                        .lifetime = .transferred,
                        .detail = "caller byte storage",
                    },
                },
                .excluded = &.{
                    "caller-owned payloads",
                },
            },
            .capacity = .{
                .inputs = &.{
                    capacity.bindInput(Limits, "bytes", "bytes"),
                },
                .type_selectors = &.{},
                .nodes = &.{
                    .{ .input = 0 },
                },
                .assertions = &.{.{
                    .scope = .closure_total,
                    .measure = .retained,
                    .relation = .exact,
                    .expression = 0,
                }},
            },
            .overload = .{
                .kind = .reject_before_seal,
                .detail = "short storage rejects before owner construction",
            },
            .risks = .{
                .transitive = .{
                    .status = .open,
                    .detail = "fixture has no callees",
                },
                .foreign = .{
                    .status = .open,
                    .detail = "fixture has no foreign resources",
                },
            },
            .work = .{ .equation = "transition_steps <= transition_steps_max" },
            .obligations = &.{
                .{ .key = "alloc_provisioned_exact_capacity_capacity_model", .role = .capacity_model },
                .{ .key = "alloc_provisioned_exact_capacity_overload", .role = .overload },
                .{ .key = "alloc_provisioned_exact_capacity_work_bound", .role = .work_bound },
            },
        },
        .bindings = .{
            .owner = @This(),
            .seal = .{
                .family = capacity.selector(@This().activate),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
            .teardown = .{
                .family = capacity.selector(@This().deinit),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
        },
    };

    phase: capacity.Phase,
    capacity: Capacity,
    storage: Storage,

    const storage_bytes_max: usize = 64;

    pub fn init(storage: Storage, limits: Limits) InitError!ExactOwner {
        const derived = try Capacity.derive(limits);
        if (storage.len < derived.storage_bytes) return error.StorageTooShort;
        return .{
            .phase = .initialization,
            .capacity = derived,
            .storage = storage,
        };
    }

    pub fn activate(self: *ExactOwner) void {
        std.debug.assert(self.phase == .initialization);
        self.phase = .steady;
    }

    pub fn bytes(self: *const ExactOwner) usize {
        std.debug.assert(self.phase == .steady);
        return self.capacity.storage_bytes;
    }

    pub fn deinit(self: *ExactOwner) Storage {
        std.debug.assert(self.phase == .steady);
        self.phase = .teardown;
        const storage = self.storage;
        self.* = undefined;
        return storage;
    }
};

/// Demonstrates an implementation of the caller-provisioned rejecting owner
/// protocol, re-exported from the package root as
/// `ProvisionedRejectingFixture`. The owner manages a bounded number of slots,
/// up to 8, with each slot having a positive byte width, backed by
/// caller-supplied 16-byte aligned memory. Calling submit when full returns
/// Full after incrementing both submitted and rejected counts if both
/// increments fit, or returns AccountingOverflow before mutation if an
/// increment would overflow usize. The payload is preserved along either
/// rejection path. Calling cleanupOne pops and zeroes a single slot, while
/// deinit returns the entire original slice without executing a cleanup loop,
/// requiring the caller to keep borrowed bytes alive.
pub const RejectingOwner = struct {
    pub const slots_max: usize = 8;
    pub const storage_alignment: usize = 16;
    pub const Storage = []align(storage_alignment) u8;
    pub const Limits = struct {
        slots: usize,
        slot_bytes: usize,
    };
    pub const Capacity = struct {
        slots: usize,
        slot_bytes: usize,
        storage_bytes: usize,

        pub const DeriveError = error{
            InvalidLimit,
            CapacityOverflow,
            CapacityExceeded,
        };

        pub fn derive(limits: Limits) DeriveError!Capacity {
            if (limits.slots == 0 or limits.slot_bytes == 0) {
                return error.InvalidLimit;
            }
            const storage_bytes = try capacity.mul(
                usize,
                limits.slots,
                limits.slot_bytes,
            );
            if (limits.slots > slots_max) return error.CapacityExceeded;
            return .{
                .slots = limits.slots,
                .slot_bytes = limits.slot_bytes,
                .storage_bytes = storage_bytes,
            };
        }
    };
    pub const Exhaustion = error{
        Full,
        AccountingOverflow,
    };
    pub const InitError = Capacity.DeriveError || error{StorageTooShort};
    pub const Usage = struct {
        submitted: usize = 0,
        accepted: usize = 0,
        rejected: usize = 0,
    };
    pub const work_limits: capacity.WorkLimits = .{
        .transition_steps_max = 1,
        .cleanup_steps_per_call_max = 1,
        .cleanup_calls_at_capacity_max = slots_max,
    };
    pub const claim: capacity.Declaration = .{
        .source = .{
            .id = "alloc.provisioned_rejecting_fixture",
            .kind = .phase_static,
            .limit_source = .caller,
            .storage = .{
                .covered = &.{
                    .{
                        .id = "caller_slot_storage",
                        .lifetime = .transferred,
                        .detail = "caller slot storage",
                    },
                },
                .excluded = &.{
                    "caller-owned payloads",
                },
            },
            .capacity = .{
                .inputs = &.{
                    capacity.bindInput(Limits, "slots", "slots"),
                    capacity.bindInput(Limits, "slot_bytes", "slot_bytes"),
                },
                .type_selectors = &.{},
                .nodes = &.{
                    .{ .input = 0 },
                    .{ .input = 1 },
                    .{ .product = .{ .left = 0, .right = 1 } },
                },
                .assertions = &.{.{
                    .scope = .closure_total,
                    .measure = .retained,
                    .relation = .exact,
                    .expression = 2,
                }},
            },
            .overload = .{
                .kind = .reject_before_mutation,
                .detail = "full submission changes only submitted and rejected counters",
            },
            .risks = .{
                .transitive = .{
                    .status = .open,
                    .detail = "fixture has no callees",
                },
                .foreign = .{
                    .status = .open,
                    .detail = "fixture has no foreign resources",
                },
            },
            .work = .{ .equation = "transition <= 1 and cleanup <= slots" },
            .obligations = &.{
                .{ .key = "alloc_provisioned_rejecting_capacity_capacity_model", .role = .capacity_model },
                .{ .key = "alloc_provisioned_rejecting_capacity_overload", .role = .overload },
                .{ .key = "alloc_provisioned_rejecting_capacity_work_bound", .role = .work_bound },
            },
        },
        .bindings = .{
            .owner = @This(),
            .seal = .{
                .family = capacity.selector(@This().activate),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
            .teardown = .{
                .family = capacity.selector(@This().deinit),
                .premise = .{
                    .class = .checked_semantic_fact,
                    .authority = .checker,
                },
            },
        },
    };

    phase: capacity.Phase,
    capacity: Capacity,
    storage: Storage,
    used: usize = 0,
    usage: Usage = .{},

    pub fn init(storage: Storage, limits: Limits) InitError!RejectingOwner {
        const derived = try Capacity.derive(limits);
        if (storage.len < derived.storage_bytes) return error.StorageTooShort;
        return .{
            .phase = .initialization,
            .capacity = derived,
            .storage = storage,
        };
    }

    pub fn activate(self: *RejectingOwner) void {
        std.debug.assert(self.phase == .initialization);
        self.phase = .steady;
    }

    pub fn submit(self: *RejectingOwner, byte: u8) Exhaustion!void {
        std.debug.assert(self.phase == .steady);
        if (self.used == self.capacity.slots) {
            if (self.usage.submitted == std.math.maxInt(usize)) {
                return error.AccountingOverflow;
            }
            if (self.usage.rejected == std.math.maxInt(usize)) {
                return error.AccountingOverflow;
            }
            self.usage.submitted += 1;
            self.usage.rejected += 1;
            return error.Full;
        }
        if (self.usage.submitted == std.math.maxInt(usize)) {
            return error.AccountingOverflow;
        }
        if (self.usage.accepted == std.math.maxInt(usize)) {
            return error.AccountingOverflow;
        }
        self.usage.submitted += 1;
        const offset = self.used * self.capacity.slot_bytes;
        @memset(self.storage[offset..][0..self.capacity.slot_bytes], byte);
        self.used += 1;
        self.usage.accepted += 1;
    }

    pub fn cleanupOne(self: *RejectingOwner) bool {
        std.debug.assert(self.phase == .steady);
        if (self.used == 0) return false;
        self.used -= 1;
        const offset = self.used * self.capacity.slot_bytes;
        @memset(self.storage[offset..][0..self.capacity.slot_bytes], 0);
        return true;
    }

    pub fn deinit(self: *RejectingOwner) Storage {
        std.debug.assert(self.phase == .steady);
        self.phase = .teardown;
        const storage = self.storage;
        self.* = undefined;
        return storage;
    }
};

comptime {
    capacity.requireProvisionedExactOwnerShape(ExactOwner);
}

comptime {
    capacity.requireProvisionedRejectingOwnerShape(RejectingOwner);
}
