const builtin = @import("builtin");
const gpu_abi = @import("gpu_abi");
const contract = @import("gpu_core").contract;
const common = @import("common.zig");

pub const testing = if (builtin.is_test) struct {
    const Allocator = common.Allocator;
    const Runtime = common.Runtime;
    const runtime_mod = common.runtime_mod;

    pub const FakeSnapshot: type = runtime_mod.testing.FakeSnapshot;

    pub fn resetFakeRuntime() void {
        runtime_mod.testing.resetFake();
    }

    pub fn fakeRuntime(allocator: Allocator) Runtime {
        return runtime_mod.testing.fakeRuntime(allocator);
    }

    pub fn snapshot() FakeSnapshot {
        return runtime_mod.testing.snapshot();
    }

    pub fn setFakeEventElapsedMs(ms: f32) void {
        runtime_mod.testing.setFakeEventElapsedMs(ms);
    }

    pub fn stateWithRuntime(allocator: Allocator, runtime: *Runtime) contract.BackendError!common.State {
        return common.State.initWithRuntime(allocator, runtime);
    }

    pub fn stateWithRuntimeOptions(
        allocator: Allocator,
        runtime: *Runtime,
        options: common.Options,
    ) contract.BackendError!common.State {
        return common.State.initWithRuntimeOptions(allocator, runtime, options);
    }

    pub fn stateEmpty(allocator: Allocator) contract.BackendError!common.State {
        return common.State.initEmpty(allocator);
    }

    pub fn deviceTargetProfile(
        cuda_sm: u8,
        supports_tf32_tensor: bool,
        shared_memory_bytes: u32,
    ) gpu_abi.TargetProfile {
        return common.targetProfileForDevice(cuda_sm, supports_tf32_tensor, shared_memory_bytes);
    }
} else struct {};
