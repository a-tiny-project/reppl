const archive = @import("gpu_abi").agx_archive;
const abi = @import("abi.zig");

pub const Error = abi.Error;

pub const mh_magic_64 = archive.mh_magic_64;
pub const cpu_type_applegpu = archive.cpu_type_applegpu;
pub const lc_symtab = archive.lc_symtab;
pub const lc_segment_64 = archive.lc_segment_64;

pub const max_uniforms = archive.max_uniforms;
pub const max_buffers = archive.max_buffers;
pub const max_cp_buffers = archive.max_parsed_cp_buffers;
pub const max_name_bytes = archive.max_name_bytes;

pub const UniformKind = enum(u32) {
    arg_buffer = 3,
    inline_buffer = 5,
    constant_pool = 6,
    _,
};

pub const UniformBinding = struct {
    kind: UniformKind,
    buffer_index: u32,
    count: u32,
    u_start: u32,
    word_offset: u32,
};

const reader = archive.Reader(UniformBinding, abi.max_uniform_slots, Error);
pub const KernelImage = reader.KernelImage;
pub const findKernel = reader.findKernel;
pub const listKernels = reader.listKernels;
pub const BufferBinding = archive.BufferBinding;
