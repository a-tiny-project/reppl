const std = @import("std");

pub const word_count: usize = 64;
pub const byte_size: usize = word_count * @sizeOf(u32);
pub const v3_word_count: usize = 64;
pub const v3_byte_size: usize = v3_word_count * @sizeOf(u32);
pub const v4_word_count: usize = 96;
pub const v4_byte_size: usize = v4_word_count * @sizeOf(u32);
pub const max_word_count: usize = v4_word_count;
pub const max_byte_size: usize = max_word_count * @sizeOf(u32);
pub const max_constant_banks: usize = 8;
pub const qmd_align: usize = 256;
pub const param_slice_align: usize = 64;
pub const min_shared_memory_bytes: u32 = 0x400;
pub const default_shared_memory_bytes: u32 = 48 * 1024;
pub const max_ada_shared_memory_bytes: u32 = 100 * 1024;
pub const max_ampere_80_shared_memory_bytes: u32 = 164 * 1024;
pub const max_hopper_shared_memory_bytes: u32 = 228 * 1024;

pub const Version = enum {
    v3_0,
    v4_0,
    v4_1,

    pub fn major(self: Version) u32 {
        return switch (self) {
            .v3_0 => 3,
            .v4_0, .v4_1 => 4,
        };
    }

    pub fn minor(self: Version) u32 {
        return switch (self) {
            .v3_0, .v4_0 => 0,
            .v4_1 => 1,
        };
    }

    pub fn wordCount(self: Version) usize {
        return switch (self) {
            .v3_0 => v3_word_count,
            .v4_0, .v4_1 => v4_word_count,
        };
    }

    pub fn byteSize(self: Version) usize {
        return self.wordCount() * @sizeOf(u32);
    }

    pub fn slotStride(self: Version) usize {
        return std.mem.alignForward(usize, self.byteSize(), qmd_align);
    }
};

pub const Field = struct {
    word: u7,
    shift: u5,
    mask: u32,
};

pub const cwd_membar_l1_none: u32 = 0;
pub const cwd_membar_l1_sysmembar: u32 = 1;
pub const cwd_membar_l1_membar: u32 = 3;
pub const release0_membar_fe_none: u32 = 0;
pub const release0_membar_fe_sysmembar: u32 = 1;
pub const release0_structure_size_four_words: u32 = 0;
pub const release0_structure_size_one_word: u32 = 1;
pub const release0_structure_size_two_words: u32 = 2;
pub const release_trap_none: u32 = 0;
pub const release_trap_unconditional: u32 = 1;
pub const release_trap_conditional: u32 = 2;
pub const release_trap_conditional_ext: u32 = 3;
pub const release_reduction_op_add: u32 = 0;
pub const release_reduction_op_min: u32 = 1;
pub const release_reduction_op_max: u32 = 2;
pub const release_reduction_op_inc: u32 = 3;
pub const release_reduction_op_dec: u32 = 4;
pub const release_reduction_op_and: u32 = 5;
pub const release_reduction_op_or: u32 = 6;
pub const release_reduction_op_xor: u32 = 7;
pub const release_reduction_format_unsigned: u32 = 0;
pub const release_reduction_format_signed: u32 = 1;
pub const dependent_qmd_action_increment_put: u32 = 0;
pub const dependent_qmd_action_schedule: u32 = 1;
pub const dependent_qmd_action_invalidate_copy_schedule: u32 = 3;
pub const dependent_qmd_action_decrement_dependence: u32 = 4;

pub const v3 = struct {
    pub const qmd_group_id: Field = .{ .word = 4, .shift = 0, .mask = 0x3f };
    pub const sm_global_caching_enable: Field = .{ .word = 4, .shift = 6, .mask = 0x1 };
    pub const require_scheduling_pcas: Field = .{ .word = 4, .shift = 12, .mask = 0x1 };
    pub const dependence_counter: Field = .{ .word = 4, .shift = 14, .mask = 0xffff };
    pub const self_copy_on_completion: Field = .{ .word = 4, .shift = 30, .mask = 0x1 };
    pub const invalidate_texture_header_cache: Field = .{ .word = 5, .shift = 26, .mask = 0x1 };
    pub const invalidate_texture_sampler_cache: Field = .{ .word = 5, .shift = 27, .mask = 0x1 };
    pub const invalidate_texture_data_cache: Field = .{ .word = 5, .shift = 28, .mask = 0x1 };
    pub const invalidate_shader_data_cache: Field = .{ .word = 5, .shift = 29, .mask = 0x1 };
    pub const invalidate_instruction_cache: Field = .{ .word = 5, .shift = 30, .mask = 0x1 };
    pub const invalidate_shader_constant_cache: Field = .{ .word = 5, .shift = 31, .mask = 0x1 };
    pub const program_prefetch_addr_lower_shifted: Field = .{ .word = 8, .shift = 0, .mask = 0xffff_ffff };
    pub const cwd_membar_type: Field = .{ .word = 11, .shift = 16, .mask = 0x3 };
    pub const api_visible_call_limit: Field = .{ .word = 11, .shift = 26, .mask = 0x1 };
    pub const sampler_index: Field = .{ .word = 11, .shift = 30, .mask = 0x1 };
    pub const cta_raster_width: Field = .{ .word = 12, .shift = 0, .mask = 0xffff_ffff };
    pub const cta_raster_height: Field = .{ .word = 13, .shift = 0, .mask = 0xffff };
    pub const cta_raster_depth: Field = .{ .word = 14, .shift = 0, .mask = 0xffff };
    pub const dependent_qmd0_pointer: Field = .{ .word = 15, .shift = 0, .mask = 0xffff_ffff };
    pub const dependent_qmd0_enable: Field = .{ .word = 16, .shift = 0, .mask = 0x1 };
    pub const dependent_qmd0_action: Field = .{ .word = 16, .shift = 1, .mask = 0x7 };
    pub const dependent_qmd0_prefetch: Field = .{ .word = 16, .shift = 4, .mask = 0x1 };
    pub const dependent_qmd1_enable: Field = .{ .word = 16, .shift = 5, .mask = 0x1 };
    pub const dependent_qmd1_action: Field = .{ .word = 16, .shift = 6, .mask = 0x7 };
    pub const dependent_qmd1_prefetch: Field = .{ .word = 16, .shift = 9, .mask = 0x1 };
    pub const shared_memory_size: Field = .{ .word = 17, .shift = 0, .mask = 0x3_ffff };
    pub const min_sm_config_shared_mem_size: Field = .{ .word = 17, .shift = 18, .mask = 0x3f };
    pub const max_sm_config_shared_mem_size: Field = .{ .word = 17, .shift = 25, .mask = 0x3f };
    pub const qmd_version: Field = .{ .word = 18, .shift = 0, .mask = 0xf };
    pub const qmd_major_version: Field = .{ .word = 18, .shift = 4, .mask = 0xf };
    pub const cta_thread_dimension0: Field = .{ .word = 18, .shift = 16, .mask = 0xffff };
    pub const cta_thread_dimension1: Field = .{ .word = 19, .shift = 0, .mask = 0xffff };
    pub const cta_thread_dimension2: Field = .{ .word = 19, .shift = 16, .mask = 0xffff };
    pub const register_count_v: Field = .{ .word = 20, .shift = 8, .mask = 0x1ff };
    pub const target_sm_config_shared_mem_size: Field = .{ .word = 20, .shift = 17, .mask = 0x3f };
    pub const shader_local_memory_low_size: Field = .{ .word = 23, .shift = 0, .mask = 0xff_ffff };
    pub const barrier_count: Field = .{ .word = 23, .shift = 27, .mask = 0x1f };
    pub const release0_address_lower: Field = .{ .word = 24, .shift = 0, .mask = 0xffff_ffff };
    pub const release0_address_upper: Field = .{ .word = 25, .shift = 0, .mask = 0xff };
    pub const release0_membar_type: Field = .{ .word = 25, .shift = 19, .mask = 0x1 };
    pub const release0_reduction_op: Field = .{ .word = 25, .shift = 20, .mask = 0x7 };
    pub const release0_enable: Field = .{ .word = 25, .shift = 23, .mask = 0x1 };
    pub const release0_reduction_format: Field = .{ .word = 25, .shift = 24, .mask = 0x3 };
    pub const release0_reduction_enable: Field = .{ .word = 25, .shift = 26, .mask = 0x1 };
    pub const release0_trap_type: Field = .{ .word = 25, .shift = 27, .mask = 0x3 };
    pub const release0_payload64b: Field = .{ .word = 25, .shift = 29, .mask = 0x1 };
    pub const release0_structure_size: Field = .{ .word = 25, .shift = 30, .mask = 0x3 };
    pub const release0_payload_lower: Field = .{ .word = 26, .shift = 0, .mask = 0xffff_ffff };
    pub const release0_payload_upper: Field = .{ .word = 27, .shift = 0, .mask = 0xffff_ffff };
    pub const release1_address_lower: Field = .{ .word = 28, .shift = 0, .mask = 0xffff_ffff };
    pub const release1_address_upper: Field = .{ .word = 29, .shift = 0, .mask = 0xff };
    pub const release1_membar_type: Field = .{ .word = 29, .shift = 19, .mask = 0x1 };
    pub const release1_enable: Field = .{ .word = 29, .shift = 23, .mask = 0x1 };
    pub const release1_trap_type: Field = .{ .word = 29, .shift = 27, .mask = 0x3 };
    pub const release1_payload64b: Field = .{ .word = 29, .shift = 29, .mask = 0x1 };
    pub const release1_structure_size: Field = .{ .word = 29, .shift = 30, .mask = 0x3 };
    pub const release1_payload_lower: Field = .{ .word = 30, .shift = 0, .mask = 0xffff_ffff };
    pub const release1_payload_upper: Field = .{ .word = 31, .shift = 0, .mask = 0xffff_ffff };
    pub const program_address_lower: Field = .{ .word = 48, .shift = 0, .mask = 0xffff_ffff };
    pub const program_address_upper: Field = .{ .word = 49, .shift = 0, .mask = 0x1_ffff };
    pub const shader_local_memory_high_size: Field = .{ .word = 50, .shift = 0, .mask = 0xff_ffff };
    pub const program_prefetch_addr_upper_shifted: Field = .{ .word = 51, .shift = 0, .mask = 0x1ff };
    pub const program_prefetch_size: Field = .{ .word = 51, .shift = 9, .mask = 0x1ff };
    pub const sass_version: Field = .{ .word = 51, .shift = 24, .mask = 0xff };

    pub fn constantBufferValidField(bank: u3) Field {
        return .{ .word = 20, .shift = @intCast(bank), .mask = 0x1 };
    }

    pub fn constantBufferAddrLowerField(bank: u3) Field {
        return .{ .word = 32 + @as(u7, bank) * 2, .shift = 0, .mask = 0xffff_ffff };
    }

    pub fn constantBufferAddrUpperField(bank: u3) Field {
        return .{ .word = 33 + @as(u7, bank) * 2, .shift = 0, .mask = 0x1_ffff };
    }

    pub fn constantBufferInvalidateField(bank: u3) Field {
        return .{ .word = 33 + @as(u7, bank) * 2, .shift = 18, .mask = 0x1 };
    }

    pub fn constantBufferSizeShifted4Field(bank: u3) Field {
        return .{ .word = 33 + @as(u7, bank) * 2, .shift = 19, .mask = 0x1fff };
    }
};

pub const v4 = struct {
    pub const qmd_type_grid_cta: u32 = 2;

    pub const dependence_counter: Field = .{ .word = 0, .shift = 0, .mask = 0xffff };
    pub const qmd_group_id: Field = .{ .word = 0, .shift = 16, .mask = 0x3f };
    pub const qmd_type: Field = .{ .word = 0, .shift = 23, .mask = 0x7 };
    pub const require_scheduling_pcas: Field = .{ .word = 0, .shift = 30, .mask = 0x1 };
    pub const dependent_qmd0_pointer: Field = .{ .word = 14, .shift = 0, .mask = 0xffff_ffff };
    pub const dependent_qmd1_pointer: Field = .{ .word = 15, .shift = 0, .mask = 0xffff_ffff };
    pub const shader_local_memory_low_size: Field = .{ .word = 16, .shift = 0, .mask = 0xff_ffff };
    pub const sass_version: Field = .{ .word = 16, .shift = 24, .mask = 0xff };
    pub const shader_local_memory_high_size: Field = .{ .word = 17, .shift = 0, .mask = 0xff_ffff };
    pub const api_visible_call_limit: Field = .{ .word = 17, .shift = 24, .mask = 0x1 };
    pub const sampler_index: Field = .{ .word = 17, .shift = 25, .mask = 0x1 };
    pub const qmd_minor_version: Field = .{ .word = 18, .shift = 0, .mask = 0xf };
    pub const qmd_major_version: Field = .{ .word = 18, .shift = 4, .mask = 0xf };
    pub const shared_memory_size: Field = .{ .word = 18, .shift = 8, .mask = 0x3_ffff };
    pub const invalidate_texture_header_cache: Field = .{ .word = 18, .shift = 26, .mask = 0x1 };
    pub const invalidate_texture_sampler_cache: Field = .{ .word = 18, .shift = 27, .mask = 0x1 };
    pub const invalidate_texture_data_cache: Field = .{ .word = 18, .shift = 28, .mask = 0x1 };
    pub const invalidate_shader_data_cache: Field = .{ .word = 18, .shift = 29, .mask = 0x1 };
    pub const invalidate_instruction_cache: Field = .{ .word = 18, .shift = 30, .mask = 0x1 };
    pub const invalidate_shader_constant_cache: Field = .{ .word = 18, .shift = 31, .mask = 0x1 };
    pub const min_sm_config_shared_mem_size: Field = .{ .word = 19, .shift = 0, .mask = 0x3f };
    pub const max_sm_config_shared_mem_size: Field = .{ .word = 19, .shift = 6, .mask = 0x3f };
    pub const target_sm_config_shared_mem_size: Field = .{ .word = 19, .shift = 12, .mask = 0x3f };
    pub const release0_address_lower: Field = .{ .word = 20, .shift = 0, .mask = 0xffff_ffff };
    pub const release0_address_upper: Field = .{ .word = 21, .shift = 0, .mask = 0x1ff_ffff };
    pub const release0_payload_lower: Field = .{ .word = 22, .shift = 0, .mask = 0xffff_ffff };
    pub const release0_payload_upper: Field = .{ .word = 23, .shift = 0, .mask = 0xffff_ffff };
    pub const release1_address_lower: Field = .{ .word = 24, .shift = 0, .mask = 0xffff_ffff };
    pub const release1_address_upper: Field = .{ .word = 25, .shift = 0, .mask = 0x1ff_ffff };
    pub const release1_payload_lower: Field = .{ .word = 26, .shift = 0, .mask = 0xffff_ffff };
    pub const release1_payload_upper: Field = .{ .word = 27, .shift = 0, .mask = 0xffff_ffff };
    pub const grid_width: Field = .{ .word = 32, .shift = 0, .mask = 0xffff_ffff };
    pub const grid_height: Field = .{ .word = 33, .shift = 0, .mask = 0xffff };
    pub const grid_depth: Field = .{ .word = 34, .shift = 0, .mask = 0xffff };
    pub const cwd_membar_type: Field = .{ .word = 35, .shift = 16, .mask = 0x3 };
    pub const cta_thread_dimension0: Field = .{ .word = 36, .shift = 0, .mask = 0xffff };
    pub const cta_thread_dimension1: Field = .{ .word = 36, .shift = 16, .mask = 0xffff };
    pub const cta_thread_dimension2: Field = .{ .word = 37, .shift = 0, .mask = 0xffff };
    pub const cta_thread_dimension2_v4_1: Field = .{ .word = 37, .shift = 0, .mask = 0xff };
    pub const register_count: Field = .{ .word = 37, .shift = 16, .mask = 0x1ff };
    pub const barrier_count: Field = .{ .word = 37, .shift = 27, .mask = 0x1f };
    pub const program_address_lower: Field = .{ .word = 38, .shift = 0, .mask = 0xffff_ffff };
    pub const program_address_upper: Field = .{ .word = 39, .shift = 0, .mask = 0x1ff_ffff };
    pub const program_prefetch_addr_lower_shifted: Field = .{ .word = 42, .shift = 0, .mask = 0xffff_ffff };
    pub const program_prefetch_addr_upper_shifted: Field = .{ .word = 43, .shift = 0, .mask = 0x1_ffff };
    pub const program_prefetch_size: Field = .{ .word = 43, .shift = 17, .mask = 0x1ff };

    pub fn releaseEnableField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16, .mask = 0x1 };
    }

    pub fn releaseStructureSizeField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 1, .mask = 0x3 };
    }

    pub fn releaseMembarTypeField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 3, .mask = 0x1 };
    }

    pub fn releaseReductionEnableField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 4, .mask = 0x1 };
    }

    pub fn releaseReductionOpField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 5, .mask = 0x7 };
    }

    pub fn releaseReductionFormatField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 8, .mask = 0x3 };
    }

    pub fn releaseTrapTypeField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 10, .mask = 0x3 };
    }

    pub fn releasePayload64bField(index: u2) Field {
        return .{ .word = 10 + @as(u7, index >> 1), .shift = @as(u5, index & 1) * 16 + 12, .mask = 0x1 };
    }

    pub fn dependentQmdEnableField(index: u1) Field {
        return .{ .word = 11, .shift = 16 + @as(u5, index) * 5, .mask = 0x1 };
    }

    pub fn dependentQmdActionField(index: u1) Field {
        return .{ .word = 11, .shift = 17 + @as(u5, index) * 5, .mask = 0x7 };
    }

    pub fn dependentQmdPrefetchField(index: u1) Field {
        return .{ .word = 11, .shift = 20 + @as(u5, index) * 5, .mask = 0x1 };
    }

    pub fn constantBufferValidField(bank: u3) Field {
        return .{ .word = 13, .shift = @as(u5, bank) * 4, .mask = 0x1 };
    }

    pub fn constantBufferInvalidateField(bank: u3) Field {
        return .{ .word = 13, .shift = @as(u5, bank) * 4 + 3, .mask = 0x1 };
    }

    pub fn constantBufferAddrLowerShifted6Field(bank: u3) Field {
        return .{ .word = 48 + @as(u7, bank) * 2, .shift = 0, .mask = 0xffff_ffff };
    }

    pub fn constantBufferAddrUpperShifted6Field(bank: u3) Field {
        return .{ .word = 49 + @as(u7, bank) * 2, .shift = 0, .mask = 0x7_ffff };
    }

    pub fn constantBufferSizeShifted4Field(bank: u3) Field {
        return .{ .word = 49 + @as(u7, bank) * 2, .shift = 19, .mask = 0x1fff };
    }
};

pub const qmd_group_id = v3.qmd_group_id;
pub const sm_global_caching_enable = v3.sm_global_caching_enable;
pub const invalidate_texture_header_cache = v3.invalidate_texture_header_cache;
pub const invalidate_texture_sampler_cache = v3.invalidate_texture_sampler_cache;
pub const invalidate_texture_data_cache = v3.invalidate_texture_data_cache;
pub const invalidate_shader_data_cache = v3.invalidate_shader_data_cache;
pub const invalidate_instruction_cache = v3.invalidate_instruction_cache;
pub const invalidate_shader_constant_cache = v3.invalidate_shader_constant_cache;
pub const program_prefetch_addr_lower_shifted = v3.program_prefetch_addr_lower_shifted;
pub const cwd_membar_type = v3.cwd_membar_type;
pub const api_visible_call_limit = v3.api_visible_call_limit;
pub const sampler_index = v3.sampler_index;
pub const cta_raster_width = v3.cta_raster_width;
pub const cta_raster_height = v3.cta_raster_height;
pub const cta_raster_depth = v3.cta_raster_depth;
pub const shared_memory_size = v3.shared_memory_size;
pub const min_sm_config_shared_mem_size = v3.min_sm_config_shared_mem_size;
pub const max_sm_config_shared_mem_size = v3.max_sm_config_shared_mem_size;
pub const qmd_version = v3.qmd_version;
pub const qmd_major_version = v3.qmd_major_version;
pub const cta_thread_dimension0 = v3.cta_thread_dimension0;
pub const cta_thread_dimension1 = v3.cta_thread_dimension1;
pub const cta_thread_dimension2 = v3.cta_thread_dimension2;
pub const register_count_v = v3.register_count_v;
pub const target_sm_config_shared_mem_size = v3.target_sm_config_shared_mem_size;
pub const shader_local_memory_low_size = v3.shader_local_memory_low_size;
pub const barrier_count = v3.barrier_count;
pub const release0_address_lower = v3.release0_address_lower;
pub const release0_address_upper = v3.release0_address_upper;
pub const release0_membar_type = v3.release0_membar_type;
pub const release0_enable = v3.release0_enable;
pub const release0_structure_size = v3.release0_structure_size;
pub const release0_payload_lower = v3.release0_payload_lower;
pub const program_address_lower = v3.program_address_lower;
pub const program_address_upper = v3.program_address_upper;
pub const shader_local_memory_high_size = v3.shader_local_memory_high_size;
pub const program_prefetch_addr_upper_shifted = v3.program_prefetch_addr_upper_shifted;
pub const program_prefetch_size = v3.program_prefetch_size;
pub const sass_version = v3.sass_version;
pub const constantBufferValidField = v3.constantBufferValidField;
pub const constantBufferAddrLowerField = v3.constantBufferAddrLowerField;
pub const constantBufferAddrUpperField = v3.constantBufferAddrUpperField;
pub const constantBufferInvalidateField = v3.constantBufferInvalidateField;
pub const constantBufferSizeShifted4Field = v3.constantBufferSizeShifted4Field;

pub const Error = error{
    FieldOverflow,
    SharedMemoryExceeded,
    ConstantBufferSizeExceeded,
    AddressOutOfRange,
};

pub const CacheInvalidation = struct {
    instruction: bool = false,
    constant: bool = false,
    shader_data: bool = true,
    texture: bool = false,
};

pub const SharedMemoryConfig = struct {
    allocated_bytes: u32,
    min_sm_config: u32,
    target_sm_config: u32,
    max_sm_config: u32,
};

fn smConfigEncoding(bytes: u32) u32 {
    return (bytes / 4096) + 1;
}

pub fn sharedMemoryConfig(requested_bytes: u32, max_shared_bytes: u32) Error!SharedMemoryConfig {
    if (requested_bytes > max_shared_bytes) return error.SharedMemoryExceeded;
    const aligned = std.mem.alignForward(u32, @max(requested_bytes, min_shared_memory_bytes), 256);
    const tier_bytes: u32 = if (aligned <= 32 * 1024)
        32 * 1024
    else if (aligned <= 64 * 1024)
        64 * 1024
    else if (aligned <= 100 * 1024)
        100 * 1024
    else if (aligned <= 132 * 1024)
        132 * 1024
    else if (aligned <= 164 * 1024)
        164 * 1024
    else if (aligned <= 196 * 1024)
        196 * 1024
    else
        max_shared_bytes;
    const clamped_tier = @min(tier_bytes, max_shared_bytes);
    const min_config = smConfigEncoding(clamped_tier);
    const max_config = smConfigEncoding(max_shared_bytes);
    return .{
        .allocated_bytes = aligned,
        .min_sm_config = min_config,
        .target_sm_config = min_config,
        .max_sm_config = max_config,
    };
}

pub fn adaSharedMemoryConfig(requested_bytes: u32) Error!SharedMemoryConfig {
    return sharedMemoryConfig(requested_bytes, max_ada_shared_memory_bytes);
}

pub const Qmd = struct {
    version: Version = .v3_0,
    max_shared_memory_bytes: u32 = max_ada_shared_memory_bytes,
    words: [max_word_count]u32 = @splat(0),

    pub fn wordCount(self: *const Qmd) usize {
        return self.version.wordCount();
    }

    pub fn byteSize(self: *const Qmd) usize {
        return self.version.byteSize();
    }

    pub fn activeWords(self: *const Qmd) []const u32 {
        return self.words[0..self.wordCount()];
    }

    pub fn activeBytes(self: *const Qmd) []const u8 {
        return std.mem.sliceAsBytes(self.activeWords());
    }

    pub fn set(self: *Qmd, field: Field, value: u32) Error!void {
        if (field.word >= self.wordCount()) return error.FieldOverflow;
        if ((value & ~field.mask) != 0) return error.FieldOverflow;
        const shifted_mask = field.mask << field.shift;
        self.words[field.word] = (self.words[field.word] & ~shifted_mask) | (value << field.shift);
    }

    pub fn get(self: *const Qmd, field: Field) u32 {
        if (field.word >= self.wordCount()) return 0;
        return (self.words[field.word] >> field.shift) & field.mask;
    }

    pub fn initBase(
        version: Version,
        max_shared_memory_bytes: u32,
        code_addr: u64,
        code_size: usize,
        registers: u32,
        barriers: u8,
        static_shared_bytes: u32,
        completion_addr: u64,
        sass_ver: u8,
    ) Error!Qmd {
        return switch (version) {
            .v3_0 => initV3Base(
                max_shared_memory_bytes,
                code_addr,
                code_size,
                registers,
                barriers,
                static_shared_bytes,
                completion_addr,
                sass_ver,
            ),
            .v4_0, .v4_1 => initV4Base(
                version,
                max_shared_memory_bytes,
                code_addr,
                code_size,
                registers,
                barriers,
                static_shared_bytes,
                completion_addr,
                sass_ver,
            ),
        };
    }

    pub fn initAdaBase(
        code_addr: u64,
        code_size: usize,
        registers: u32,
        barriers: u8,
        static_shared_bytes: u32,
        completion_addr: u64,
        sass_ver: u8,
    ) Error!Qmd {
        return initV3Base(
            max_ada_shared_memory_bytes,
            code_addr,
            code_size,
            registers,
            barriers,
            static_shared_bytes,
            completion_addr,
            sass_ver,
        );
    }

    fn initV3Base(
        max_shared_memory_bytes: u32,
        code_addr: u64,
        code_size: usize,
        registers: u32,
        barriers: u8,
        static_shared_bytes: u32,
        completion_addr: u64,
        sass_ver: u8,
    ) Error!Qmd {
        if ((code_addr & 0xff) != 0 or (code_addr >> 49) != 0) return error.AddressOutOfRange;
        if ((completion_addr >> 40) != 0) return error.AddressOutOfRange;
        var qmd: Qmd = .{
            .version = .v3_0,
            .max_shared_memory_bytes = max_shared_memory_bytes,
        };
        try qmd.set(v3.qmd_major_version, 3);
        try qmd.set(v3.qmd_version, 0);
        try qmd.set(v3.qmd_group_id, 0x3f);
        try qmd.set(v3.sm_global_caching_enable, 1);
        try qmd.set(v3.invalidate_texture_header_cache, 0);
        try qmd.set(v3.invalidate_texture_sampler_cache, 0);
        try qmd.set(v3.invalidate_texture_data_cache, 0);
        try qmd.set(v3.invalidate_shader_data_cache, 1);
        try qmd.set(v3.invalidate_instruction_cache, 0);
        try qmd.set(v3.invalidate_shader_constant_cache, 0);
        try qmd.set(v3.api_visible_call_limit, 1);
        try qmd.set(v3.sampler_index, 1);
        try qmd.set(v3.cwd_membar_type, cwd_membar_l1_membar);
        try qmd.set(v3.cta_raster_width, 1);
        try qmd.set(v3.cta_raster_height, 1);
        try qmd.set(v3.cta_raster_depth, 1);
        try qmd.set(v3.cta_thread_dimension0, 1);
        try qmd.set(v3.cta_thread_dimension1, 1);
        try qmd.set(v3.cta_thread_dimension2, 1);
        try qmd.set(v3.register_count_v, registers);
        try qmd.set(v3.barrier_count, @max(@as(u32, 1), @as(u32, barriers)));
        try qmd.setSharedMemory(static_shared_bytes);
        try qmd.set(v3.program_address_lower, @truncate(code_addr));
        try qmd.set(v3.program_address_upper, @truncate(code_addr >> 32));
        try qmd.set(v3.program_prefetch_addr_lower_shifted, @truncate(code_addr >> 8));
        try qmd.set(v3.program_prefetch_addr_upper_shifted, @truncate(code_addr >> 40));
        const prefetch: u32 = @intCast(@min(code_size >> 8, @as(usize, 0x1ff)));
        try qmd.set(v3.program_prefetch_size, prefetch);
        try qmd.set(v3.sass_version, sass_ver);
        if (completion_addr != 0) {
            try qmd.setRelease0(completion_addr, 0, true, true, false);
        }
        return qmd;
    }

    fn initV4Base(
        version: Version,
        max_shared_memory_bytes: u32,
        code_addr: u64,
        code_size: usize,
        registers: u32,
        barriers: u8,
        static_shared_bytes: u32,
        completion_addr: u64,
        sass_ver: u8,
    ) Error!Qmd {
        if ((code_addr & 0xff) != 0 or (code_addr >> 57) != 0) return error.AddressOutOfRange;
        if ((completion_addr >> 57) != 0) return error.AddressOutOfRange;
        var qmd: Qmd = .{
            .version = version,
            .max_shared_memory_bytes = max_shared_memory_bytes,
        };
        try qmd.set(v4.qmd_group_id, 0x3f);
        try qmd.set(v4.qmd_type, v4.qmd_type_grid_cta);
        try qmd.set(v4.qmd_major_version, version.major());
        try qmd.set(v4.qmd_minor_version, version.minor());
        try qmd.set(v4.invalidate_texture_header_cache, 0);
        try qmd.set(v4.invalidate_texture_sampler_cache, 0);
        try qmd.set(v4.invalidate_texture_data_cache, 0);
        try qmd.set(v4.invalidate_shader_data_cache, 1);
        try qmd.set(v4.invalidate_instruction_cache, 0);
        try qmd.set(v4.invalidate_shader_constant_cache, 0);
        try qmd.set(v4.api_visible_call_limit, 1);
        try qmd.set(v4.sampler_index, 1);
        try qmd.set(v4.cwd_membar_type, cwd_membar_l1_membar);
        try qmd.set(v4.grid_width, 1);
        try qmd.set(v4.grid_height, 1);
        try qmd.set(v4.grid_depth, 1);
        try qmd.set(v4.cta_thread_dimension0, 1);
        try qmd.set(v4.cta_thread_dimension1, 1);
        try qmd.set(if (version == .v4_1) v4.cta_thread_dimension2_v4_1 else v4.cta_thread_dimension2, 1);
        try qmd.set(v4.register_count, registers);
        try qmd.set(v4.barrier_count, @max(@as(u32, 1), @as(u32, barriers)));
        try qmd.setSharedMemory(static_shared_bytes);
        try qmd.set(v4.program_address_lower, @truncate(code_addr));
        try qmd.set(v4.program_address_upper, @truncate(code_addr >> 32));
        try qmd.set(v4.program_prefetch_addr_lower_shifted, @truncate(code_addr >> 8));
        try qmd.set(v4.program_prefetch_addr_upper_shifted, @truncate(code_addr >> 40));
        const prefetch: u32 = @intCast(@min(code_size >> 8, @as(usize, 0x1ff)));
        try qmd.set(v4.program_prefetch_size, prefetch);
        try qmd.set(v4.sass_version, sass_ver);
        if (completion_addr != 0) {
            try qmd.setRelease0(completion_addr, 0, true, true, false);
        }
        return qmd;
    }

    pub fn setConstantBuffer(self: *Qmd, bank: u3, address: u64, size_bytes: usize, invalidate: bool) Error!void {
        if (size_bytes == 0 or size_bytes > 0x1_0000) return error.ConstantBufferSizeExceeded;
        const shifted_size: u32 = @intCast((size_bytes + 15) >> 4);
        switch (self.version) {
            .v3_0 => {
                if ((address >> 49) != 0) return error.AddressOutOfRange;
                try self.set(v3.constantBufferValidField(bank), 1);
                try self.set(v3.constantBufferInvalidateField(bank), @intFromBool(invalidate));
                try self.set(v3.constantBufferAddrLowerField(bank), @truncate(address));
                try self.set(v3.constantBufferAddrUpperField(bank), @truncate(address >> 32));
                try self.set(v3.constantBufferSizeShifted4Field(bank), shifted_size);
            },
            .v4_0, .v4_1 => {
                if ((address & 0x3f) != 0 or (address >> 57) != 0) return error.AddressOutOfRange;
                const shifted6 = address >> 6;
                try self.set(v4.constantBufferValidField(bank), 1);
                try self.set(v4.constantBufferInvalidateField(bank), @intFromBool(invalidate));
                try self.set(v4.constantBufferAddrLowerShifted6Field(bank), @truncate(shifted6));
                try self.set(v4.constantBufferAddrUpperShifted6Field(bank), @truncate(shifted6 >> 32));
                try self.set(v4.constantBufferSizeShifted4Field(bank), shifted_size);
            },
        }
    }

    pub fn setSharedMemory(self: *Qmd, total_bytes: u32) Error!void {
        const cfg = try sharedMemoryConfig(total_bytes, self.max_shared_memory_bytes);
        switch (self.version) {
            .v3_0 => {
                try self.set(v3.shared_memory_size, cfg.allocated_bytes);
                try self.set(v3.min_sm_config_shared_mem_size, cfg.min_sm_config);
                try self.set(v3.target_sm_config_shared_mem_size, cfg.target_sm_config);
                try self.set(v3.max_sm_config_shared_mem_size, cfg.max_sm_config);
            },
            .v4_0, .v4_1 => {
                try self.set(v4.shared_memory_size, cfg.allocated_bytes);
                try self.set(v4.min_sm_config_shared_mem_size, cfg.min_sm_config);
                try self.set(v4.target_sm_config_shared_mem_size, cfg.target_sm_config);
                try self.set(v4.max_sm_config_shared_mem_size, cfg.max_sm_config);
            },
        }
    }

    pub fn setLocalMemory(self: *Qmd, low_bytes: u32, high_bytes: u32) Error!void {
        switch (self.version) {
            .v3_0 => {
                try self.set(v3.shader_local_memory_low_size, low_bytes);
                try self.set(v3.shader_local_memory_high_size, high_bytes);
            },
            .v4_0, .v4_1 => {
                try self.set(v4.shader_local_memory_low_size, low_bytes);
                try self.set(v4.shader_local_memory_high_size, high_bytes);
            },
        }
    }

    pub fn setCacheInvalidation(self: *Qmd, inv: CacheInvalidation) void {
        const tex: u32 = @intFromBool(inv.texture);
        const sdata: u32 = @intFromBool(inv.shader_data);
        const icache: u32 = @intFromBool(inv.instruction);
        const scache: u32 = @intFromBool(inv.constant);
        switch (self.version) {
            .v3_0 => {
                self.set(v3.invalidate_texture_header_cache, tex) catch unreachable;
                self.set(v3.invalidate_texture_sampler_cache, tex) catch unreachable;
                self.set(v3.invalidate_texture_data_cache, tex) catch unreachable;
                self.set(v3.invalidate_shader_data_cache, sdata) catch unreachable;
                self.set(v3.invalidate_instruction_cache, icache) catch unreachable;
                self.set(v3.invalidate_shader_constant_cache, scache) catch unreachable;
            },
            .v4_0, .v4_1 => {
                self.set(v4.invalidate_texture_header_cache, tex) catch unreachable;
                self.set(v4.invalidate_texture_sampler_cache, tex) catch unreachable;
                self.set(v4.invalidate_texture_data_cache, tex) catch unreachable;
                self.set(v4.invalidate_shader_data_cache, sdata) catch unreachable;
                self.set(v4.invalidate_instruction_cache, icache) catch unreachable;
                self.set(v4.invalidate_shader_constant_cache, scache) catch unreachable;
            },
        }
    }

    pub fn setCwdMembar(self: *Qmd, sysmembar: bool) void {
        const mode: u32 = if (sysmembar) cwd_membar_l1_sysmembar else cwd_membar_l1_membar;
        switch (self.version) {
            .v3_0 => self.set(v3.cwd_membar_type, mode) catch unreachable,
            .v4_0, .v4_1 => self.set(v4.cwd_membar_type, mode) catch unreachable,
        }
    }

    pub fn setRelease0(
        self: *Qmd,
        address: u64,
        payload: u64,
        four_word: bool,
        sysmembar: bool,
        trap_unconditional: bool,
    ) Error!void {
        const struct_size: u32 = if (four_word) release0_structure_size_four_words else release0_structure_size_one_word;
        const membar: u32 = if (sysmembar) release0_membar_fe_sysmembar else release0_membar_fe_none;
        const trap: u32 = if (trap_unconditional) release_trap_unconditional else release_trap_none;
        switch (self.version) {
            .v3_0 => {
                if ((address >> 40) != 0) return error.AddressOutOfRange;
                try self.set(v3.release0_address_lower, @truncate(address));
                try self.set(v3.release0_address_upper, @truncate(address >> 32));
                try self.set(v3.release0_enable, 1);
                try self.set(v3.release0_reduction_enable, 0);
                try self.set(v3.release0_membar_type, membar);
                try self.set(v3.release0_structure_size, struct_size);
                try self.set(v3.release0_payload64b, @intFromBool(four_word));
                try self.set(v3.release0_trap_type, trap);
                try self.set(v3.release0_payload_lower, @truncate(payload));
                try self.set(v3.release0_payload_upper, @truncate(payload >> 32));
            },
            .v4_0, .v4_1 => {
                if ((address >> 57) != 0) return error.AddressOutOfRange;
                try self.set(v4.release0_address_lower, @truncate(address));
                try self.set(v4.release0_address_upper, @truncate(address >> 32));
                try self.set(v4.releaseEnableField(0), 1);
                try self.set(v4.releaseReductionEnableField(0), 0);
                try self.set(v4.releaseMembarTypeField(0), membar);
                try self.set(v4.releaseStructureSizeField(0), struct_size);
                try self.set(v4.releasePayload64bField(0), @intFromBool(four_word));
                try self.set(v4.releaseTrapTypeField(0), trap);
                try self.set(v4.release0_payload_lower, @truncate(payload));
                try self.set(v4.release0_payload_upper, @truncate(payload >> 32));
            },
        }
    }

    pub fn setRelease0ReductionAdd(
        self: *Qmd,
        address: u64,
        delta: u64,
        payload64b: bool,
        structure_size: u32,
        sysmembar: bool,
    ) Error!void {
        const membar: u32 = if (sysmembar) release0_membar_fe_sysmembar else release0_membar_fe_none;
        switch (self.version) {
            .v3_0 => {
                if ((address >> 40) != 0) return error.AddressOutOfRange;
                try self.set(v3.release0_address_lower, @truncate(address));
                try self.set(v3.release0_address_upper, @truncate(address >> 32));
                try self.set(v3.release0_enable, 1);
                try self.set(v3.release0_reduction_enable, 1);
                try self.set(v3.release0_reduction_op, release_reduction_op_add);
                try self.set(v3.release0_reduction_format, release_reduction_format_unsigned);
                try self.set(v3.release0_membar_type, membar);
                try self.set(v3.release0_structure_size, structure_size);
                try self.set(v3.release0_payload64b, @intFromBool(payload64b));
                try self.set(v3.release0_trap_type, release_trap_none);
                try self.set(v3.release0_payload_lower, @truncate(delta));
                try self.set(v3.release0_payload_upper, @truncate(delta >> 32));
            },
            .v4_0, .v4_1 => {
                if ((address >> 57) != 0) return error.AddressOutOfRange;
                try self.set(v4.release0_address_lower, @truncate(address));
                try self.set(v4.release0_address_upper, @truncate(address >> 32));
                try self.set(v4.releaseEnableField(0), 1);
                try self.set(v4.releaseReductionEnableField(0), 1);
                try self.set(v4.releaseReductionOpField(0), release_reduction_op_add);
                try self.set(v4.releaseReductionFormatField(0), release_reduction_format_unsigned);
                try self.set(v4.releaseMembarTypeField(0), membar);
                try self.set(v4.releaseStructureSizeField(0), structure_size);
                try self.set(v4.releasePayload64bField(0), @intFromBool(payload64b));
                try self.set(v4.releaseTrapTypeField(0), release_trap_none);
                try self.set(v4.release0_payload_lower, @truncate(delta));
                try self.set(v4.release0_payload_upper, @truncate(delta >> 32));
            },
        }
    }

    pub fn clearRelease0(self: *Qmd) void {
        switch (self.version) {
            .v3_0 => {
                self.set(v3.release0_enable, 0) catch unreachable;
                self.set(v3.release0_reduction_enable, 0) catch unreachable;
                self.set(v3.release0_trap_type, 0) catch unreachable;
            },
            .v4_0, .v4_1 => {
                self.set(v4.releaseEnableField(0), 0) catch unreachable;
                self.set(v4.releaseReductionEnableField(0), 0) catch unreachable;
                self.set(v4.releaseTrapTypeField(0), 0) catch unreachable;
            },
        }
    }

    pub fn setDependentQmd0(self: *Qmd, next_qmd_addr: u64, action: u32, prefetch: bool) Error!void {
        if ((next_qmd_addr & 0xff) != 0 or (next_qmd_addr >> 40) != 0) return error.AddressOutOfRange;
        const shifted8: u32 = @truncate(next_qmd_addr >> 8);
        switch (self.version) {
            .v3_0 => {
                try self.set(v3.dependent_qmd0_pointer, shifted8);
                try self.set(v3.dependent_qmd0_enable, 1);
                try self.set(v3.dependent_qmd0_action, action);
                try self.set(v3.dependent_qmd0_prefetch, @intFromBool(prefetch));
            },
            .v4_0, .v4_1 => {
                try self.set(v4.dependent_qmd0_pointer, shifted8);
                try self.set(v4.dependentQmdEnableField(0), 1);
                try self.set(v4.dependentQmdActionField(0), action);
                try self.set(v4.dependentQmdPrefetchField(0), @intFromBool(prefetch));
            },
        }
    }

    pub fn clearDependentQmd0(self: *Qmd) void {
        switch (self.version) {
            .v3_0 => {
                self.set(v3.dependent_qmd0_pointer, 0) catch unreachable;
                self.set(v3.dependent_qmd0_enable, 0) catch unreachable;
                self.set(v3.dependent_qmd0_action, 0) catch unreachable;
                self.set(v3.dependent_qmd0_prefetch, 0) catch unreachable;
            },
            .v4_0, .v4_1 => {
                self.set(v4.dependent_qmd0_pointer, 0) catch unreachable;
                self.set(v4.dependentQmdEnableField(0), 0) catch unreachable;
                self.set(v4.dependentQmdActionField(0), 0) catch unreachable;
                self.set(v4.dependentQmdPrefetchField(0), 0) catch unreachable;
            },
        }
    }

    pub fn setRelease1(
        self: *Qmd,
        address: u64,
        payload: u64,
        four_word: bool,
        sysmembar: bool,
        trap_unconditional: bool,
    ) Error!void {
        const struct_size: u32 = if (four_word) release0_structure_size_four_words else release0_structure_size_one_word;
        const membar: u32 = if (sysmembar) release0_membar_fe_sysmembar else release0_membar_fe_none;
        const trap: u32 = if (trap_unconditional) release_trap_unconditional else release_trap_none;
        switch (self.version) {
            .v3_0 => {
                if ((address >> 40) != 0) return error.AddressOutOfRange;
                try self.set(v3.release1_address_lower, @truncate(address));
                try self.set(v3.release1_address_upper, @truncate(address >> 32));
                try self.set(v3.release1_enable, 1);
                try self.set(v3.release1_membar_type, membar);
                try self.set(v3.release1_structure_size, struct_size);
                try self.set(v3.release1_payload64b, @intFromBool(four_word));
                try self.set(v3.release1_trap_type, trap);
                try self.set(v3.release1_payload_lower, @truncate(payload));
                try self.set(v3.release1_payload_upper, @truncate(payload >> 32));
            },
            .v4_0, .v4_1 => {
                if ((address >> 57) != 0) return error.AddressOutOfRange;
                try self.set(v4.release1_address_lower, @truncate(address));
                try self.set(v4.release1_address_upper, @truncate(address >> 32));
                try self.set(v4.releaseEnableField(1), 1);
                try self.set(v4.releaseMembarTypeField(1), membar);
                try self.set(v4.releaseStructureSizeField(1), struct_size);
                try self.set(v4.releasePayload64bField(1), @intFromBool(four_word));
                try self.set(v4.releaseTrapTypeField(1), trap);
                try self.set(v4.release1_payload_lower, @truncate(payload));
                try self.set(v4.release1_payload_upper, @truncate(payload >> 32));
            },
        }
    }

    pub fn clearRelease1(self: *Qmd) void {
        switch (self.version) {
            .v3_0 => {
                self.set(v3.release1_enable, 0) catch unreachable;
                self.set(v3.release1_trap_type, 0) catch unreachable;
            },
            .v4_0, .v4_1 => {
                self.set(v4.releaseEnableField(1), 0) catch unreachable;
                self.set(v4.releaseTrapTypeField(1), 0) catch unreachable;
            },
        }
    }

    pub fn setDimensions(
        self: *Qmd,
        grid: [3]u32,
        block: [3]u32,
        total_shared_bytes: u32,
    ) Error!void {
        switch (self.version) {
            .v3_0 => {
                try self.set(v3.cta_raster_width, grid[0]);
                try self.set(v3.cta_raster_height, grid[1]);
                try self.set(v3.cta_raster_depth, grid[2]);
                try self.set(v3.cta_thread_dimension0, block[0]);
                try self.set(v3.cta_thread_dimension1, block[1]);
                try self.set(v3.cta_thread_dimension2, block[2]);
                try self.setSharedMemory(total_shared_bytes);
            },
            .v4_0, .v4_1 => {
                try self.set(v4.grid_width, grid[0]);
                try self.set(v4.grid_height, grid[1]);
                try self.set(v4.grid_depth, grid[2]);
                try self.set(v4.cta_thread_dimension0, block[0]);
                try self.set(v4.cta_thread_dimension1, block[1]);
                try self.set(if (self.version == .v4_1) v4.cta_thread_dimension2_v4_1 else v4.cta_thread_dimension2, block[2]);
                try self.setSharedMemory(total_shared_bytes);
            },
        }
    }

    pub fn setLaunch(
        self: *Qmd,
        grid: [3]u32,
        block: [3]u32,
        total_shared_bytes: u32,
        payload: u64,
    ) Error!void {
        try self.setDimensions(grid, block, total_shared_bytes);
        switch (self.version) {
            .v3_0 => {
                try self.set(v3.release0_payload_lower, @truncate(payload));
                try self.set(v3.release0_payload_upper, @truncate(payload >> 32));
            },
            .v4_0, .v4_1 => {
                try self.set(v4.release0_payload_lower, @truncate(payload));
                try self.set(v4.release0_payload_upper, @truncate(payload >> 32));
            },
        }
    }
};

comptime {
    std.debug.assert(v3_word_count == 64 and v3_byte_size == 256);
    std.debug.assert(v4_word_count == 96 and v4_byte_size == 384);
    std.debug.assert(v4.constantBufferAddrLowerShifted6Field(0).word == 48);
    std.debug.assert(v4.constantBufferAddrUpperShifted6Field(7).word == 63);
    std.debug.assert(v4.constantBufferSizeShifted4Field(7).shift == 19);
    std.debug.assert(v4.releaseEnableField(0).word == 10 and v4.releaseEnableField(0).shift == 0);
    std.debug.assert(v4.releaseEnableField(1).word == 10 and v4.releaseEnableField(1).shift == 16);
    std.debug.assert(v4.releaseEnableField(2).word == 11 and v4.releaseEnableField(2).shift == 0);
    std.debug.assert(v4.releaseReductionEnableField(0).word == 10 and v4.releaseReductionEnableField(0).shift == 4);
    std.debug.assert(v4.releaseReductionOpField(0).word == 10 and v4.releaseReductionOpField(0).shift == 5);
    std.debug.assert(v4.releaseReductionFormatField(0).word == 10 and v4.releaseReductionFormatField(0).shift == 8);
    std.debug.assert(v4.dependentQmdEnableField(0).word == 11 and v4.dependentQmdEnableField(0).shift == 16);
    std.debug.assert(v4.dependentQmdActionField(0).word == 11 and v4.dependentQmdActionField(0).shift == 17);
    std.debug.assert(v4.dependentQmdPrefetchField(0).word == 11 and v4.dependentQmdPrefetchField(0).shift == 20);
    std.debug.assert(v4.dependent_qmd0_pointer.word == 14 and v4.dependent_qmd1_pointer.word == 15);
    std.debug.assert(v3.dependent_qmd0_pointer.word == 15 and v3.dependent_qmd0_enable.word == 16);
    std.debug.assert(v3.release0_reduction_op.word == 25 and v3.release0_reduction_op.shift == 20);
    std.debug.assert(v3.release0_reduction_enable.word == 25 and v3.release0_reduction_enable.shift == 26);
}
