const cubin_format = @import("../cubin.zig");

pub const max_cubin_bytes: usize = 16 * 1024 * 1024;

const elfosabi_cuda: u8 = 0x41;

pub const Error = error{
    InvalidCubin,
    CubinTooLarge,
    ArchitectureMismatch,
};

pub fn validateCubin(image: []const u8, expected_sm: ?u32) Error!u32 {
    if (image.len == 0) return error.InvalidCubin;
    if (image.len > max_cubin_bytes) return error.CubinTooLarge;
    const sm = cubin_format.admit(image) catch return error.InvalidCubin;
    if (image[7] != elfosabi_cuda) return error.InvalidCubin;
    if (expected_sm) |wanted| {
        if (sm != wanted) return error.ArchitectureMismatch;
    }
    return sm;
}
