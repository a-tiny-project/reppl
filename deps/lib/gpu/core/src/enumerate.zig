const gpu_abi = @import("gpu_abi");

pub const max_enumerated_devices: usize = 64;

pub const DeviceEnumeration = struct {
    written: usize = 0,
    total: usize = 0,

    pub fn slice(self: DeviceEnumeration, storage: []gpu_abi.DeviceDescriptor) []gpu_abi.DeviceDescriptor {
        return storage[0..@min(self.written, storage.len)];
    }

    pub fn constSlice(self: DeviceEnumeration, storage: []const gpu_abi.DeviceDescriptor) []const gpu_abi.DeviceDescriptor {
        return storage[0..@min(self.written, storage.len)];
    }

    pub fn truncated(self: DeviceEnumeration) bool {
        return self.total > self.written;
    }

    pub fn append(self: *DeviceEnumeration, part: DeviceEnumeration) void {
        self.written += part.written;
        self.total += part.total;
    }
};

pub const EnumerateOptions = struct {
    include_cpu: bool = true,
    include_cuda: bool = true,
    include_metal: bool = true,
    include_vulkan: bool = true,
    allow_broker: bool = true,
};
