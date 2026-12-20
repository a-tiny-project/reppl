const std = @import("std");
const linux = @import("linux.zig");
const qmd = @import("qmd.zig");

pub const NvHandle = u32;
pub const DriverBranch = linux.DriverBranch;

pub const device_ctl_path: [*:0]const u8 = "/dev/nvidiactl";
pub const device_uvm_path: [*:0]const u8 = "/dev/nvidia-uvm";
pub const device_uvm_tools_path: [*:0]const u8 = "/dev/nvidia-uvm-tools";
pub const driver_version_path: [*:0]const u8 = "/sys/module/nvidia/version";

pub const nvidia_pci_vendor_id: u16 = 0x10de;
pub const ring_entries: u32 = 1024;
pub const ring_mask: u32 = ring_entries - 1;
pub const max_in_flight_entries: u32 = ring_entries - 2;
pub const wake_headroom_entries: u32 = 16;
pub const max_user_in_flight_entries: u32 = max_in_flight_entries - wake_headroom_entries;
pub const userd_offset: usize = ring_entries * @sizeOf(u64);
pub const cmd_ring_offset: usize = 0x3000;
pub const cmd_slot_bytes: usize = 128;
pub const cmd_slot_words: usize = cmd_slot_bytes / @sizeOf(u32);
pub const cmd_ring_size: usize = ring_entries * cmd_slot_bytes;
pub const copy_queue_storage_size: usize = cmd_ring_offset + cmd_ring_size;
pub const qmd_ring_offset: usize = cmd_ring_offset + cmd_ring_size;
pub const qmd_slot_bytes: usize = 512;
pub const qmd_ring_size: usize = ring_entries * qmd_slot_bytes;
pub const param_ring_offset: usize = qmd_ring_offset + qmd_ring_size;
pub const param_slot_bytes: usize = 0x1200;
pub const param_ring_size: usize = ring_entries * param_slot_bytes;
pub const compute_queue_storage_size: usize = param_ring_offset + param_ring_size;
pub const queue_storage_size: usize = copy_queue_storage_size;
pub const semaphore_surface_size: usize = 0x1000;
pub const semaphore_slot_stride: usize = 32;
pub const max_semaphore_slots: usize = semaphore_surface_size / semaphore_slot_stride;
pub const max_dma_copy_chunk_bytes: usize = 0x1000_0000;
pub const max_dma_fill_chunk_words: usize = 0x1000_0000;
pub const default_spin_ns: u64 = 15_000;
pub const mmio_size: usize = 0x10000;
pub const notifier_size: usize = 0x1000;
pub const page_size_4k: usize = 0x1000;
pub const page_size_64k: usize = 0x1_0000;
pub const page_size_2m: usize = 0x20_0000;
pub const uvm_channel_base: u64 = 0x80_0000_0000;
pub const uvm_channel_length: u64 = 0x400_0000;
pub const local_memory_window: u64 = 0x7293_0000_0000;
pub const shared_memory_window: u64 = 0x7294_0000_0000;
pub const initial_stack_pointer: u32 = 0xfffdc0;
pub const default_call_stack_bytes: u32 = 1024;
pub const shader_local_memory_tpc_align: u64 = 0x1_0000;
pub const default_timeout_ns: u64 = 2_000_000_000;

pub const nv_esc_rm_free: u8 = 0x29;
pub const nv_esc_rm_control: u8 = 0x2a;
pub const nv_esc_rm_alloc: u8 = 0x2b;
pub const nv_esc_rm_map_memory: u8 = 0x4e;
pub const nv_esc_rm_unmap_memory: u8 = 0x4f;
pub const nv_esc_rm_get_event_data: u8 = 0x52;
pub const nv_esc_rm_map_memory_dma: u8 = 0x57;
pub const nv_esc_rm_unmap_memory_dma: u8 = 0x58;
pub const nv_esc_rm_export_object_to_fd: u8 = 0x5c;
pub const nv_esc_card_info: u8 = 0xc8;
pub const nv_esc_register_fd: u8 = 0xc9;
pub const nv_esc_alloc_os_event: u8 = 0xce;
pub const nv_esc_free_os_event: u8 = 0xcf;

pub const uvm_initialize: u32 = 0x3000_0001;
pub const uvm_register_gpu_vaspace: u32 = 0x19;
pub const uvm_unregister_gpu_vaspace: u32 = 0x1a;
pub const uvm_register_channel: u32 = 0x1b;
pub const uvm_unregister_channel: u32 = 0x1c;
pub const uvm_map_external_allocation: u32 = 0x21;
pub const uvm_free: u32 = 0x22;
pub const uvm_register_gpu: u32 = 0x25;
pub const uvm_unregister_gpu: u32 = 0x26;
pub const uvm_tools_init_event_tracker: u32 = 0x38;
pub const uvm_tools_set_notification_threshold: u32 = 0x39;
pub const uvm_tools_event_queue_enable_events: u32 = 0x3a;
pub const uvm_tools_event_queue_disable_events: u32 = 0x3b;
pub const uvm_tools_flush_events: u32 = 0x43;
pub const uvm_create_external_range: u32 = 0x49;
pub const uvm_gpu_mapping_type_read_write_atomic: u32 = 1;
pub const uvm_max_gpus: usize = 256;
pub const uvm_event_num_types_all: usize = 64;
pub const uvm_event_type_gpu_fault: u8 = 3;
pub const uvm_event_type_fatal_fault: u8 = 6;
pub const uvm_event_enable_gpu_fault: u64 = @as(u64, 1) << uvm_event_type_gpu_fault;
pub const uvm_event_enable_fatal_fault: u64 = @as(u64, 1) << uvm_event_type_fatal_fault;
pub const uvm_event_access_invalid: u8 = 0;
pub const uvm_event_access_read: u8 = 1;
pub const uvm_event_access_write: u8 = 2;
pub const uvm_event_access_atomic: u8 = 3;
pub const uvm_event_access_prefetch: u8 = 4;
pub const uvm_event_client_type_gpc: u8 = 1;
pub const uvm_event_client_type_hub: u8 = 2;
pub const uvm_tools_queue_entries: usize = 64;

pub const nv_err_state_in_use: u32 = 0x63;
pub const nv_err_invalid_limit: u32 = 0x2e;
pub const nv_err_already_signalled: u32 = 0x7b;

pub const nv01_memory_system: u32 = 0x3e;
pub const nv01_memory_user: u32 = 0x40;
pub const nv01_root_client: u32 = 0x41;
pub const nv01_memory_virtual: u32 = 0x70;
pub const nv01_event_os_event: u32 = 0x79;
pub const nv01_device_0: u32 = 0x80;
pub const nv_semaphore_surface: u32 = 0x00da;
pub const rm_user_shared_data: u32 = 0x00de;
pub const nv20_subdevice_0: u32 = 0x2080;
pub const fermi_context_share_a: u32 = 0x9067;
pub const fermi_vaspace_a: u32 = 0x90f1;
pub const kepler_channel_group_a: u32 = 0xa06c;
pub const turing_usermode_a: u32 = 0xc461;
pub const ampere_usermode_a: u32 = 0xc561;
pub const hopper_usermode_a: u32 = 0xc661;
pub const blackwell_usermode_a: u32 = 0xc761;
pub const ampere_channel_gpfifo_a: u32 = 0xc56f;
pub const hopper_channel_gpfifo_a: u32 = 0xc86f;
pub const blackwell_channel_gpfifo_a: u32 = 0xc96f;
pub const blackwell_channel_gpfifo_b: u32 = 0xca6f;
pub const ampere_dma_copy_a: u32 = 0xc6b5;
pub const ampere_dma_copy_b: u32 = 0xc7b5;
pub const hopper_dma_copy_a: u32 = 0xc8b5;
pub const blackwell_dma_copy_a: u32 = 0xc9b5;
pub const blackwell_dma_copy_b: u32 = 0xcab5;
pub const ampere_compute_a: u32 = 0xc6c0;
pub const ampere_compute_b: u32 = 0xc7c0;
pub const ada_compute_a: u32 = 0xc9c0;
pub const hopper_compute_a: u32 = 0xcbc0;
pub const blackwell_compute_a: u32 = 0xcdc0;
pub const blackwell_compute_b: u32 = 0xcec0;

pub const nv0000_ctrl_cmd_gpu_get_id_info_v2: u32 = 0x205;
pub const nv0000_ctrl_cmd_os_unix_export_object_to_fd: u32 = 0x3d05;
pub const nv0000_ctrl_os_unix_export_object_type_rm: u32 = 1;
pub const nv_semsurf_ctrl_cmd_bind_channel: u32 = 0x00da_0002;
pub const nv_semsurf_ctrl_cmd_register_waiter: u32 = 0x00da_0003;
pub const nv_semsurf_ctrl_cmd_set_value: u32 = 0x00da_0004;
pub const nv_semsurf_ctrl_cmd_unregister_waiter: u32 = 0x00da_0005;
pub const nv_semsurf_ctrl_cmd_unbind_channel: u32 = 0x00da_0006;
pub const nv00de_ctrl_cmd_request_data_poll: u32 = 0x00de_0001;
pub const nv2080_ctrl_cmd_gpu_get_name_string: u32 = 0x2080_0110;
pub const nv2080_ctrl_cmd_gpu_get_gid_info: u32 = 0x2080_014a;
pub const nv2080_ctrl_cmd_gpu_get_engines_v2: u32 = 0x2080_0170;
pub const nv2080_ctrl_cmd_thermal_system_execute_v2: u32 = 0x2080_0513;
pub const nv2080_ctrl_cmd_gr_get_info: u32 = 0x2080_1201;
pub const nv2080_ctrl_cmd_fb_get_info_v2: u32 = 0x2080_1303;
pub const nv2080_ctrl_cmd_fb_get_semaphore_surface_layout: u32 = 0x2080_1352;
pub const nv2080_ctrl_cmd_mc_get_arch_info: u32 = 0x2080_1701;
pub const nv2080_ctrl_cmd_perf_get_current_pstate: u32 = 0x2080_2068;
pub const nv906f_ctrl_cmd_get_mmu_fault_info: u32 = 0x906f_0106;
pub const nva06c_ctrl_cmd_gpfifo_schedule: u32 = 0xa06c_0101;
pub const nvc36f_ctrl_cmd_gpfifo_get_work_submit_token: u32 = 0xc36f_0108;

pub const nv2080_ctrl_gpu_get_engines_v2_max_entries: usize = 0x54;
pub const nv2080_ctrl_fb_info_max_list_size: usize = 0x80;
pub const nv2080_ctrl_fb_info_index_bar1_size: u32 = 0x05;
pub const nv2080_ctrl_fb_info_index_ram_size: u32 = 0x07;
pub const nv2080_ctrl_fb_info_index_total_ram_size: u32 = 0x08;
pub const nv2080_ctrl_fb_info_index_heap_size: u32 = 0x09;
pub const nv2080_ctrl_fb_info_index_mappable_heap_size: u32 = 0x0a;
pub const nv2080_ctrl_fb_info_index_heap_free: u32 = 0x16;
pub const nv2080_ctrl_fb_info_index_l2cache_size: u32 = 0x1b;
pub const nv2080_ctrl_fb_info_index_bar1_avail_size: u32 = 0x1d;
pub const nv2080_ctrl_fb_info_index_bar1_max_contiguous_avail_size: u32 = 0x1f;
pub const nv2080_ctrl_fb_info_index_usable_ram_size: u32 = 0x20;
pub const nv2080_ctrl_fb_semsurf_cap_monitored_fence: u32 = 1 << 0;
pub const nv2080_ctrl_fb_semsurf_cap_64bit_semaphores: u32 = 1 << 1;
pub const nv2080_ctrl_thermal_system_api_ver: u32 = 1;
pub const nv2080_ctrl_thermal_system_api_rev: u32 = 0;
pub const nv2080_ctrl_thermal_system_target_gpu: u32 = 1;
pub const nv2080_ctrl_thermal_system_execute_flags_ignore_fail: u32 = 1;
pub const nv2080_ctrl_thermal_system_instruction_max_count: usize = 0x20;
pub const nv2080_ctrl_thermal_system_opcode_get_info_target_type: u32 = 0x0101;
pub const nv2080_ctrl_thermal_system_opcode_get_info_sensors_available: u32 = 0x0500;
pub const nv2080_ctrl_thermal_system_opcode_get_info_sensor_target: u32 = 0x0520;
pub const nv2080_ctrl_thermal_system_opcode_get_status_sensor_reading: u32 = 0x1500;
pub const rusd_feature_non_polling: u32 = 0x1;
pub const rusd_feature_polling: u32 = 0x2;
pub const nv00de_rusd_poll_clock: u64 = 0x1;
pub const nv00de_rusd_poll_perf: u64 = 0x2;
pub const nv00de_rusd_poll_memory: u64 = 0x4;
pub const nv00de_rusd_poll_power: u64 = 0x8;
pub const nv00de_rusd_poll_thermal: u64 = 0x10;
pub const nv00de_rusd_poll_pci: u64 = 0x20;
pub const nv00de_rusd_poll_fan: u64 = 0x40;
pub const rusd_timestamp_invalid: u64 = 0;
pub const rusd_timestamp_write_in_progress: u64 = std.math.maxInt(u64);
pub const rusd_seq_start: u64 = 0xff00_0000_0000_0000;
pub const rusd_clk_public_domain_graphics: usize = 0;
pub const rusd_clk_public_domain_memory: usize = 1;
pub const rusd_clk_public_domain_video: usize = 2;
pub const rusd_clk_public_domain_sm: usize = 3;
pub const rusd_clk_public_domain_max_type: usize = 4;
pub const rusd_temperature_type_gpu: usize = 0;
pub const rusd_temperature_type_max: usize = 5;
pub const rusd_clk_throttle_reason_gpu_idle: u32 = 1 << 0;
pub const rusd_clk_throttle_reason_application_clock_setting: u32 = 1 << 1;
pub const rusd_clk_throttle_reason_sw_power_cap: u32 = 1 << 2;
pub const rusd_clk_throttle_reason_hw_slowdown: u32 = 1 << 3;
pub const rusd_clk_throttle_reason_sync_boost: u32 = 1 << 4;
pub const rusd_clk_throttle_reason_sw_thermal_slowdown: u32 = 1 << 5;
pub const rusd_clk_throttle_reason_hw_thermal_slowdown: u32 = 1 << 6;
pub const rusd_clk_throttle_reason_hw_power_brakes_slowdown: u32 = 1 << 7;
pub const rusd_clk_throttle_reason_display_clock_setting: u32 = 1 << 8;
pub const rusd_clk_throttle_reason_board_limit: u32 = 1 << 9;
pub const rusd_clk_throttle_reason_reliability: u32 = 1 << 10;
pub const nv906f_ctrl_mmu_fault_shader_type_compute: usize = 6;
pub const nv906f_ctrl_mmu_fault_shader_types: usize = 7;
pub const nv906f_ctrl_mmu_fault_string_len: usize = 32;

pub const nv2080_gpu_cmd_gpu_get_gid_flags_format_binary: u32 = 2;
pub const nv2080_ctrl_gpu_get_name_string_flags_type_ascii: u32 = 0;
pub const nv2080_ctrl_gr_info_index_shader_pipe_count: u32 = 0x7;
pub const nv2080_ctrl_gr_info_index_thread_stack_scaling_factor: u32 = 0x8;
pub const nv2080_ctrl_gr_info_index_shader_pipe_sub_count: u32 = 0x9;
pub const nv2080_ctrl_gr_info_index_sm_version: u32 = 0xc;
pub const nv2080_ctrl_gr_info_index_max_warps_per_sm: u32 = 0xd;
pub const nv2080_ctrl_gr_info_index_max_threads_per_warp: u32 = 0xe;
pub const nv2080_ctrl_gr_info_index_litter_num_gpcs: u32 = 0x14;
pub const nv2080_ctrl_gr_info_index_litter_num_tpc_per_gpc: u32 = 0x17;
pub const nv2080_ctrl_gr_info_index_litter_num_sm_per_tpc: u32 = 0x20;
pub const nv2080_ctrl_mc_arch_info_architecture_ga100: u32 = 0x170;
pub const nv2080_ctrl_mc_arch_info_architecture_gh100: u32 = 0x180;
pub const nv2080_ctrl_mc_arch_info_architecture_ad100: u32 = 0x190;
pub const nv2080_ctrl_mc_arch_info_architecture_gb100: u32 = 0x1a0;
pub const nv2080_ctrl_mc_arch_info_architecture_gb200: u32 = 0x1b0;
pub const nv2080_ctrl_mc_arch_info_implementation_ga100: u32 = 0x0;

pub const nv_device_allocation_vamode_optional_multiple_vaspaces: u32 = 0;
pub const nv_vaspace_allocation_flags_is_externally_owned: u32 = 0x8;
pub const nv_vaspace_allocation_flags_enable_page_faulting: u32 = 0x40;
pub const nv2080_engine_type_graphics: u32 = 1;
pub const nv2080_engine_type_copy0: u32 = 9;
pub const nv2080_engine_type_copy1: u32 = 10;
pub const nv2080_engine_type_copy2: u32 = 11;
pub const nv2080_engine_type_copy3: u32 = 12;
pub const nv2080_engine_type_copy9: u32 = 18;
pub const nv2080_notifiers_gr0: u32 = 12;
pub const nv2080_notifiers_ce0: u32 = 23;
pub const nv2080_notifiers_fifo_event_mthd: u32 = 35;
pub const nvc56f_notifiers_rc: u32 = 0;
pub const nv_ctxshare_allocation_flags_subcontext_async: u32 = 1;

pub const nvos32_type_image: u32 = 0;
pub const nvos32_type_primary: u32 = 0x8;
pub const nvos32_type_notifier: u32 = 0xd;
pub const nvos32_alloc_flags_ignore_bank_placement: u32 = 0x1;
pub const nvos32_alloc_flags_force_mem_grows_up: u32 = 0x2;
pub const nvos32_alloc_flags_alignment_force: u32 = 0x100;
pub const nvos32_alloc_flags_no_scanout: u32 = 0x1000;
pub const nvos32_alloc_flags_memory_handle_provided: u32 = 0x4000;
pub const nvos32_alloc_flags_map_not_required: u32 = 0x8000;
pub const nvos32_alloc_flags_persistent_vidmem: u32 = 0x1_0000;
pub const nvos32_attr_format_pitch: u32 = 0x0;
pub const nvos32_attr_format_block_linear: u32 = 0x2_0000;
pub const nvos32_attr_page_size_default: u32 = 0x0;
pub const nvos32_attr_page_size_4kb: u32 = 0x80_0000;
pub const nvos32_attr_page_size_big: u32 = 0x100_0000;
pub const nvos32_attr_page_size_huge: u32 = 0x180_0000;
pub const nvos32_attr_location_vidmem: u32 = 0x0;
pub const nvos32_attr_location_pci: u32 = 1;
pub const nvos32_attr_location_pci_def: u32 = 0x200_0000;
pub const nvos32_attr_physicality_default: u32 = 0x0;
pub const nvos32_attr_physicality_noncontiguous: u32 = 1;
pub const nvos32_attr_physicality_contiguous: u32 = 2;
pub const nvos32_attr_physicality_allow_noncontiguous: u32 = 3;
pub const nvos32_attr_physicality_noncontiguous_def: u32 = 0x800_0000;
pub const nvos32_attr_physicality_contiguous_def: u32 = 0x1000_0000;
pub const nvos32_attr_physicality_allow_noncontiguous_def: u32 = 0x1800_0000;
pub const nvos32_attr_coherency_uncached_def: u32 = 0x0;
pub const nvos32_attr_coherency_cached_def: u32 = 0x2000_0000;
pub const nvos32_attr_coherency_write_combine_def: u32 = 0x4000_0000;
pub const nvos32_attr2_zbc_prefer_no_zbc: u32 = 1;
pub const nvos32_attr2_gpu_cacheable_yes: u32 = 1;
pub const nvos32_attr2_gpu_cacheable_no: u32 = 2;
pub const nvos32_attr2_iso_yes_def: u32 = 0x4_0000;
pub const nvos32_attr2_page_size_huge_2mb_def: u32 = 0x10_0000;
pub const nvos33_flags_access_read_only: u32 = 1;
pub const nvos33_flags_caching_type_writecombined: u32 = 2;
pub const nvos46_flags_cache_snoop_disable: u32 = 0;
pub const nvos46_flags_cache_snoop_enable: u32 = 1;
pub const nvos46_flags_page_size_default: u32 = 0;
pub const nvos46_flags_page_size_4kb: u32 = 1;
pub const nvos46_flags_page_size_big: u32 = 2;
pub const nvos46_flags_page_size_both: u32 = 3;
pub const nvos46_flags_dma_offset_fixed_true: u32 = 1;

pub const nvc361_time_0: usize = 0x80;
pub const nvc361_time_1: usize = 0x84;
pub const nvc361_notify_channel_pending: usize = 0x90;

pub const subch_gpfifo: u3 = 0;
pub const subch_compute: u3 = 1;
pub const subch_copy: u3 = 4;

pub const nvc56f_non_stall_interrupt: u16 = 0x0020;
pub const nvc56f_sem_addr_lo: u16 = 0x005c;
pub const nvc56f_sem_addr_hi: u16 = 0x0060;
pub const nvc56f_sem_payload_lo: u16 = 0x0064;
pub const nvc56f_sem_payload_hi: u16 = 0x0068;
pub const nvc56f_sem_execute: u16 = 0x006c;
pub const nvc56f_wfi: u16 = 0x0078;
pub const nvc56f_wfi_scope_current: u32 = 0;
pub const nvc56f_wfi_scope_all: u32 = 1;

pub const nvc56f_sem_execute_op_acquire: u32 = 0x0;
pub const nvc56f_sem_execute_op_release: u32 = 0x1;
pub const nvc56f_sem_execute_op_acq_strict_geq: u32 = 0x2;
pub const nvc56f_sem_execute_acquire_switch_tsg: u32 = 1 << 12;
pub const nvc56f_sem_execute_release_wfi: u32 = 1 << 20;
pub const nvc56f_sem_execute_payload_64bit: u32 = 1 << 24;
pub const nvc56f_sem_execute_release_timestamp: u32 = 1 << 25;

pub const nvc7b5_set_object: u16 = 0x0000;
pub const nvc7b5_set_semaphore_a: u16 = 0x0240;
pub const nvc7b5_launch_dma: u16 = 0x0300;
pub const nvc7b5_offset_in_upper: u16 = 0x0400;
pub const nvc7b5_offset_out_upper: u16 = 0x0408;
pub const nvc7b5_pitch_in: u16 = 0x0410;
pub const nvc7b5_line_length_in: u16 = 0x0418;
pub const nvc7b5_set_remap_const_a: u16 = 0x0700;
pub const nvc7b5_set_remap_const_b: u16 = 0x0704;
pub const nvc7b5_set_remap_components: u16 = 0x0708;
pub const nvc7b5_set_dst_block_size: u16 = 0x070c;
pub const nvc7b5_set_src_block_size: u16 = 0x0728;

pub const nvc7b5_launch_dma_transfer_pipelined: u32 = 1;
pub const nvc7b5_launch_dma_transfer_non_pipelined: u32 = 2;
pub const nvc7b5_launch_dma_flush_enable: u32 = 1 << 2;
pub const nvc7b5_launch_dma_sem_four_word: u32 = 2 << 3;
pub const nvc7b5_launch_dma_intr_non_blocking: u32 = 2 << 5;
pub const nvc7b5_launch_dma_src_pitch: u32 = 1 << 7;
pub const nvc7b5_launch_dma_dst_pitch: u32 = 1 << 8;
pub const nvc7b5_launch_dma_multi_line_enable: u32 = 1 << 9;
pub const nvc7b5_launch_dma_remap_enable: u32 = 1 << 10;
pub const nvc7b5_launch_dma_sem_payload_two_word: u32 = 1 << 27;

pub const nvc7b5_remap_dst_x_const_b: u32 = 5;
pub const nvc7b5_remap_component_size_four: u32 = 3 << 16;
pub const nvc7b5_remap_num_dst_components_one: u32 = 0 << 24;

pub const nvc9c0_set_object: u16 = 0x0;
pub const nvc9c0_wait_for_idle: u16 = 0x110;
pub const nvc9c0_invalidate_shader_caches: u16 = 0x21c;
pub const nvc9c0_invalidate_shader_caches_instruction: u32 = 1 << 0;
pub const nvc9c0_invalidate_shader_caches_locks: u32 = 1 << 1;
pub const nvc9c0_invalidate_shader_caches_flush_data: u32 = 1 << 2;
pub const nvc9c0_invalidate_shader_caches_data: u32 = 1 << 4;
pub const nvc9c0_invalidate_shader_caches_constant: u32 = 1 << 12;
pub const nvc9c0_set_report_semaphore_address_lower: u16 = 0x160;
pub const nvc9c0_report_semaphore_execute: u16 = 0x168;
pub const nvc9c0_set_shader_shared_memory_window_a: u16 = 0x2a0;
pub const nvc9c0_send_pcas_a: u16 = 0x2b4;
pub const nvc9c0_send_signaling_pcas2_b: u16 = 0x2c0;
pub const nvc9c0_send_signaling_pcas2_b_pcas_action_prefetch_schedule: u32 = 0x9;
pub const nvc9c0_send_signaling_pcas2_b_pcas_action_invalidate_prefetch_copy_schedule: u32 = 0xa;
pub const nvc9c0_set_shader_local_memory_non_throttled_a: u16 = 0x2e4;
pub const nvc9c0_set_shader_local_memory_a: u16 = 0x790;
pub const nvc9c0_set_shader_local_memory_window_a: u16 = 0x7b0;

pub const RcErrorClass = enum(u32) {
    none = 0,
    gr_exception = 13,
    fifo_mmu_fault = 31,
    pbdma_error = 32,
    ce0_error = 39,
    ce1_error = 40,
    ce2_error = 41,
    reset_channel_verif_error = 43,
    gr_fault_during_ctxsw = 44,
    preemptive_removal = 45,
    ecc_dbe = 48,
    gr_class_error = 69,
    ce3_error = 70,
    ce4_error = 71,
    ce5_error = 72,
    ce6_error = 75,
    ce7_error = 76,
    ce8_error = 77,
    gpu_fallen_off_bus = 79,
    ce9_error = 85,
    contained_error = 94,
    _,

    pub fn fromCode(code: u32) RcErrorClass {
        return @fromBackingInt(@intCast(code));
    }
};

pub const nv_ioctl_magic: u8 = 'F';

pub const Architecture = enum {
    ampere_80,
    ampere_86,
    ada_89,
    hopper_90,
    blackwell_100,
    blackwell_120,
};

pub const ArchSpec = struct {
    arch: Architecture,
    mc_architecture: u32,
    sm_major: u8,
    sm_minor: u8,
    sm_version: u32,
    sass_version: u8,
    compute_class: u32,
    gpfifo_class: u32,
    usermode_class: u32,
    copy_class: u32,
    qmd_version: qmd.Version,
    default_shared_memory_bytes: u32,
    max_shared_memory_bytes: u32,
    live_qualified: bool,
    fallback_name: []const u8,
};

pub fn archSpecFor(arch: Architecture) ArchSpec {
    return switch (arch) {
        .ampere_80 => .{
            .arch = .ampere_80,
            .mc_architecture = nv2080_ctrl_mc_arch_info_architecture_ga100,
            .sm_major = 8,
            .sm_minor = 0,
            .sm_version = 80,
            .sass_version = 0x80,
            .compute_class = ampere_compute_a,
            .gpfifo_class = ampere_channel_gpfifo_a,
            .usermode_class = turing_usermode_a,
            .copy_class = ampere_dma_copy_a,
            .qmd_version = .v3_0,
            .default_shared_memory_bytes = qmd.default_shared_memory_bytes,
            .max_shared_memory_bytes = qmd.max_ampere_80_shared_memory_bytes,
            .live_qualified = false,
            .fallback_name = "NVIDIA Ampere GPU",
        },
        .ampere_86 => .{
            .arch = .ampere_86,
            .mc_architecture = nv2080_ctrl_mc_arch_info_architecture_ga100,
            .sm_major = 8,
            .sm_minor = 6,
            .sm_version = 86,
            .sass_version = 0x86,
            .compute_class = ampere_compute_b,
            .gpfifo_class = ampere_channel_gpfifo_a,
            .usermode_class = turing_usermode_a,
            .copy_class = ampere_dma_copy_b,
            .qmd_version = .v3_0,
            .default_shared_memory_bytes = qmd.default_shared_memory_bytes,
            .max_shared_memory_bytes = qmd.max_ada_shared_memory_bytes,
            .live_qualified = false,
            .fallback_name = "NVIDIA Ampere GPU",
        },
        .ada_89 => .{
            .arch = .ada_89,
            .mc_architecture = nv2080_ctrl_mc_arch_info_architecture_ad100,
            .sm_major = 8,
            .sm_minor = 9,
            .sm_version = 89,
            .sass_version = 0x89,
            .compute_class = ada_compute_a,
            .gpfifo_class = ampere_channel_gpfifo_a,
            .usermode_class = turing_usermode_a,
            .copy_class = ampere_dma_copy_b,
            .qmd_version = .v3_0,
            .default_shared_memory_bytes = qmd.default_shared_memory_bytes,
            .max_shared_memory_bytes = qmd.max_ada_shared_memory_bytes,
            .live_qualified = true,
            .fallback_name = "NVIDIA Ada GPU",
        },
        .hopper_90 => .{
            .arch = .hopper_90,
            .mc_architecture = nv2080_ctrl_mc_arch_info_architecture_gh100,
            .sm_major = 9,
            .sm_minor = 0,
            .sm_version = 90,
            .sass_version = 0x90,
            .compute_class = hopper_compute_a,
            .gpfifo_class = hopper_channel_gpfifo_a,
            .usermode_class = hopper_usermode_a,
            .copy_class = hopper_dma_copy_a,
            .qmd_version = .v4_0,
            .default_shared_memory_bytes = qmd.default_shared_memory_bytes,
            .max_shared_memory_bytes = qmd.max_hopper_shared_memory_bytes,
            .live_qualified = false,
            .fallback_name = "NVIDIA Hopper GPU",
        },
        .blackwell_100 => .{
            .arch = .blackwell_100,
            .mc_architecture = nv2080_ctrl_mc_arch_info_architecture_gb100,
            .sm_major = 10,
            .sm_minor = 0,
            .sm_version = 100,
            .sass_version = 0xa0,
            .compute_class = blackwell_compute_a,
            .gpfifo_class = blackwell_channel_gpfifo_a,
            .usermode_class = hopper_usermode_a,
            .copy_class = blackwell_dma_copy_a,
            .qmd_version = .v4_1,
            .default_shared_memory_bytes = qmd.default_shared_memory_bytes,
            .max_shared_memory_bytes = qmd.max_hopper_shared_memory_bytes,
            .live_qualified = false,
            .fallback_name = "NVIDIA Blackwell GPU",
        },
        .blackwell_120 => .{
            .arch = .blackwell_120,
            .mc_architecture = nv2080_ctrl_mc_arch_info_architecture_gb200,
            .sm_major = 12,
            .sm_minor = 0,
            .sm_version = 120,
            .sass_version = 0xc0,
            .compute_class = blackwell_compute_b,
            .gpfifo_class = blackwell_channel_gpfifo_b,
            .usermode_class = blackwell_usermode_a,
            .copy_class = blackwell_dma_copy_b,
            .qmd_version = .v4_1,
            .default_shared_memory_bytes = qmd.default_shared_memory_bytes,
            .max_shared_memory_bytes = qmd.max_ada_shared_memory_bytes,
            .live_qualified = false,
            .fallback_name = "NVIDIA Blackwell GPU",
        },
    };
}

pub fn archSpecFromMcInfo(mc_architecture: u32, implementation: u32) error{UnsupportedArchitecture}!ArchSpec {
    return switch (mc_architecture) {
        nv2080_ctrl_mc_arch_info_architecture_ga100 => if (implementation == nv2080_ctrl_mc_arch_info_implementation_ga100)
            archSpecFor(.ampere_80)
        else
            archSpecFor(.ampere_86),
        nv2080_ctrl_mc_arch_info_architecture_ad100 => archSpecFor(.ada_89),
        nv2080_ctrl_mc_arch_info_architecture_gh100 => archSpecFor(.hopper_90),
        nv2080_ctrl_mc_arch_info_architecture_gb100 => archSpecFor(.blackwell_100),
        nv2080_ctrl_mc_arch_info_architecture_gb200 => archSpecFor(.blackwell_120),
        else => error.UnsupportedArchitecture,
    };
}

pub fn selectArchSpec(
    mc_architecture: u32,
    implementation: u32,
    allow_unqualified_arch: bool,
) error{UnsupportedArchitecture}!ArchSpec {
    const spec = try archSpecFromMcInfo(mc_architecture, implementation);
    if (!spec.live_qualified and !allow_unqualified_arch) {
        return error.UnsupportedArchitecture;
    }
    return spec;
}

pub fn rmIoctlCode(request: u8, size: usize) u32 {
    std.debug.assert(size <= 0x3fff);
    return (3 << 30) | (@as(u32, @intCast(size)) << 16) | (@as(u32, nv_ioctl_magic) << 8) | request;
}

pub fn methodHeader(subchannel: u3, count: u13, method: u16) u32 {
    std.debug.assert(method & 3 == 0);
    return (@as(u32, 1) << 29) | (@as(u32, count) << 16) | (@as(u32, subchannel) << 13) | (@as(u32, method) >> 2);
}

pub const GpfifoError = error{
    UnalignedAddress,
    AddressOutOfRange,
    EmptyCommandStream,
};

pub fn gpfifoEntry(command_addr: u64, word_count: u21) GpfifoError!u64 {
    if (word_count == 0) return error.EmptyCommandStream;
    if ((command_addr & 3) != 0) return error.UnalignedAddress;
    if (command_addr >= (@as(u64, 1) << 40)) return error.AddressOutOfRange;
    return command_addr | (@as(u64, 1) << 41) | (@as(u64, word_count) << 42);
}

pub fn computeInitWords(
    compute_class: u32,
    copy_class: u32,
    local_window: u64,
    shared_window: u64,
) [10]u32 {
    return .{
        methodHeader(subch_compute, 1, nvc9c0_set_object),
        compute_class,
        methodHeader(subch_compute, 2, nvc9c0_set_shader_local_memory_window_a),
        @truncate(local_window >> 32),
        @truncate(local_window),
        methodHeader(subch_compute, 2, nvc9c0_set_shader_shared_memory_window_a),
        @truncate(shared_window >> 32),
        @truncate(shared_window),
        methodHeader(subch_copy, 1, nvc7b5_set_object),
        copy_class,
    };
}

pub fn copyInitWords(copy_class: u32) [2]u32 {
    return .{
        methodHeader(subch_copy, 1, nvc7b5_set_object),
        copy_class,
    };
}

pub fn shaderLocalMemoryWords(backing_va: u64, per_tpc_bytes: u64, max_sm_count: u32) [7]u32 {
    std.debug.assert((backing_va & 0xff) == 0);
    std.debug.assert((backing_va >> 49) == 0);
    std.debug.assert((per_tpc_bytes >> 40) == 0);
    return .{
        methodHeader(subch_compute, 2, nvc9c0_set_shader_local_memory_a),
        @truncate(backing_va >> 32),
        @truncate(backing_va),
        methodHeader(subch_compute, 3, nvc9c0_set_shader_local_memory_non_throttled_a),
        @truncate(per_tpc_bytes >> 32),
        @truncate(per_tpc_bytes),
        @min(max_sm_count, 511),
    };
}

pub fn shaderLocalMemoryIdleWords(backing_va: u64, per_tpc_bytes: u64, max_sm_count: u32) [9]u32 {
    const core = shaderLocalMemoryWords(backing_va, per_tpc_bytes, max_sm_count);
    return .{
        methodHeader(subch_compute, 1, nvc9c0_wait_for_idle),
        0,
        core[0],
        core[1],
        core[2],
        core[3],
        core[4],
        core[5],
        core[6],
    };
}

pub fn qmdPcasWords(qmd_addr: u64) [4]u32 {
    std.debug.assert((qmd_addr & 0xff) == 0);
    std.debug.assert((qmd_addr >> 40) == 0);
    return .{
        methodHeader(subch_compute, 1, nvc9c0_send_pcas_a),
        @truncate(qmd_addr >> 8),
        methodHeader(subch_compute, 1, nvc9c0_send_signaling_pcas2_b),
        nvc9c0_send_signaling_pcas2_b_pcas_action_invalidate_prefetch_copy_schedule,
    };
}

pub fn computeWaitForIdleWords() [2]u32 {
    return .{ methodHeader(subch_compute, 1, nvc9c0_wait_for_idle), 0 };
}

pub fn qmdLaunchWords(qmd_addr: u64) [6]u32 {
    const pcas = qmdPcasWords(qmd_addr);
    return .{
        methodHeader(subch_compute, 1, nvc9c0_wait_for_idle),
        0,
        pcas[0],
        pcas[1],
        pcas[2],
        pcas[3],
    };
}

pub fn invalidateShaderCachesWords(flags: u32) [2]u32 {
    return .{
        methodHeader(subch_compute, 1, nvc9c0_invalidate_shader_caches),
        flags,
    };
}

pub fn gpfifoAcquireEqual64Words(sem_addr: u64, value: u64) [6]u32 {
    std.debug.assert((sem_addr & 0x7) == 0);
    std.debug.assert((sem_addr >> 40) == 0);
    return .{
        methodHeader(subch_gpfifo, 5, nvc56f_sem_addr_lo),
        @truncate(sem_addr),
        @truncate(sem_addr >> 32),
        @truncate(value),
        @truncate(value >> 32),
        nvc56f_sem_execute_op_acquire |
            nvc56f_sem_execute_acquire_switch_tsg |
            nvc56f_sem_execute_payload_64bit,
    };
}

pub fn gpfifoAcquire64Words(sem_addr: u64, value: u64) [6]u32 {
    std.debug.assert((sem_addr & 0x7) == 0);
    std.debug.assert((sem_addr >> 40) == 0);
    return .{
        methodHeader(subch_gpfifo, 5, nvc56f_sem_addr_lo),
        @truncate(sem_addr),
        @truncate(sem_addr >> 32),
        @truncate(value),
        @truncate(value >> 32),
        nvc56f_sem_execute_op_acq_strict_geq |
            nvc56f_sem_execute_acquire_switch_tsg |
            nvc56f_sem_execute_payload_64bit,
    };
}

pub fn gpfifoRelease64Words(sem_addr: u64, value: u64, wait_for_idle: bool) [6]u32 {
    std.debug.assert((sem_addr & 0xf) == 0);
    std.debug.assert((sem_addr >> 40) == 0);
    var exec: u32 = nvc56f_sem_execute_op_release |
        nvc56f_sem_execute_payload_64bit |
        nvc56f_sem_execute_release_timestamp;
    if (wait_for_idle) exec |= nvc56f_sem_execute_release_wfi;
    return .{
        methodHeader(subch_gpfifo, 5, nvc56f_sem_addr_lo),
        @truncate(sem_addr),
        @truncate(sem_addr >> 32),
        @truncate(value),
        @truncate(value >> 32),
        exec,
    };
}

pub fn gpfifoWfiInterruptWords() [4]u32 {
    return .{
        methodHeader(subch_gpfifo, 1, nvc56f_wfi),
        nvc56f_wfi_scope_all,
        methodHeader(subch_gpfifo, 1, nvc56f_non_stall_interrupt),
        0,
    };
}

pub fn gpfifoNonStallInterruptWords() [2]u32 {
    return .{
        methodHeader(subch_gpfifo, 1, nvc56f_non_stall_interrupt),
        0,
    };
}

pub fn buildDmaCopy1dWords(
    out: []u32,
    dst_va: u64,
    src_va: u64,
    byte_len: u32,
    sem_addr: ?u64,
    sem_val: u64,
    interrupt: bool,
) usize {
    var n: usize = 0;
    out[n] = methodHeader(subch_copy, 4, nvc7b5_offset_in_upper);
    n += 1;
    out[n] = @truncate(src_va >> 32);
    n += 1;
    out[n] = @truncate(src_va);
    n += 1;
    out[n] = @truncate(dst_va >> 32);
    n += 1;
    out[n] = @truncate(dst_va);
    n += 1;

    out[n] = methodHeader(subch_copy, 1, nvc7b5_line_length_in);
    n += 1;
    out[n] = byte_len;
    n += 1;

    var launch: u32 = nvc7b5_launch_dma_transfer_non_pipelined |
        nvc7b5_launch_dma_flush_enable |
        nvc7b5_launch_dma_src_pitch |
        nvc7b5_launch_dma_dst_pitch;

    if (sem_addr) |sva| {
        std.debug.assert((sva & 0xf) == 0);
        out[n] = methodHeader(subch_copy, 4, nvc7b5_set_semaphore_a);
        n += 1;
        out[n] = @truncate(sva >> 32);
        n += 1;
        out[n] = @truncate(sva);
        n += 1;
        out[n] = @truncate(sem_val);
        n += 1;
        out[n] = @truncate(sem_val >> 32);
        n += 1;
        launch |= nvc7b5_launch_dma_sem_four_word | nvc7b5_launch_dma_sem_payload_two_word;
        if (interrupt) launch |= nvc7b5_launch_dma_intr_non_blocking;
    }

    out[n] = methodHeader(subch_copy, 1, nvc7b5_launch_dma);
    n += 1;
    out[n] = launch;
    n += 1;
    return n;
}

pub fn buildDmaFillU32Words(
    out: []u32,
    dst_va: u64,
    word_count: u32,
    pattern: u32,
    sem_addr: ?u64,
    sem_val: u64,
    interrupt: bool,
) usize {
    var n: usize = 0;
    out[n] = methodHeader(subch_copy, 2, nvc7b5_set_remap_const_b);
    n += 1;
    out[n] = pattern;
    n += 1;
    out[n] = nvc7b5_remap_dst_x_const_b |
        nvc7b5_remap_component_size_four |
        nvc7b5_remap_num_dst_components_one;
    n += 1;

    out[n] = methodHeader(subch_copy, 2, nvc7b5_offset_out_upper);
    n += 1;
    out[n] = @truncate(dst_va >> 32);
    n += 1;
    out[n] = @truncate(dst_va);
    n += 1;

    out[n] = methodHeader(subch_copy, 1, nvc7b5_line_length_in);
    n += 1;
    out[n] = word_count;
    n += 1;

    var launch: u32 = nvc7b5_launch_dma_transfer_non_pipelined |
        nvc7b5_launch_dma_flush_enable |
        nvc7b5_launch_dma_src_pitch |
        nvc7b5_launch_dma_dst_pitch |
        nvc7b5_launch_dma_remap_enable;

    if (sem_addr) |sva| {
        std.debug.assert((sva & 0xf) == 0);
        out[n] = methodHeader(subch_copy, 4, nvc7b5_set_semaphore_a);
        n += 1;
        out[n] = @truncate(sva >> 32);
        n += 1;
        out[n] = @truncate(sva);
        n += 1;
        out[n] = @truncate(sem_val);
        n += 1;
        out[n] = @truncate(sem_val >> 32);
        n += 1;
        launch |= nvc7b5_launch_dma_sem_four_word | nvc7b5_launch_dma_sem_payload_two_word;
        if (interrupt) launch |= nvc7b5_launch_dma_intr_non_blocking;
    }

    out[n] = methodHeader(subch_copy, 1, nvc7b5_launch_dma);
    n += 1;
    out[n] = launch;
    n += 1;
    return n;
}

pub fn buildDmaCopy2dWords(
    out: []u32,
    dst_va: u64,
    src_va: u64,
    src_pitch: u32,
    dst_pitch: u32,
    width_bytes: u32,
    height: u32,
    log2_block_height: u4,
    src_block_linear: bool,
    dst_block_linear: bool,
    sem_addr: ?u64,
    sem_val: u64,
    interrupt: bool,
) usize {
    var n: usize = 0;
    const h_aligned = std.mem.alignForward(u32, height, @as(u32, 8) << log2_block_height);
    const blk_size: u32 = (@as(u32, log2_block_height) << 4) | (1 << 12);

    out[n] = methodHeader(subch_copy, 4, nvc7b5_offset_in_upper);
    n += 1;
    out[n] = @truncate(src_va >> 32);
    n += 1;
    out[n] = @truncate(src_va);
    n += 1;
    out[n] = @truncate(dst_va >> 32);
    n += 1;
    out[n] = @truncate(dst_va);
    n += 1;

    out[n] = methodHeader(subch_copy, 4, nvc7b5_pitch_in);
    n += 1;
    out[n] = src_pitch;
    n += 1;
    out[n] = dst_pitch;
    n += 1;
    out[n] = width_bytes;
    n += 1;
    out[n] = height;
    n += 1;

    if (src_block_linear) {
        out[n] = methodHeader(subch_copy, 6, nvc7b5_set_src_block_size);
        n += 1;
        out[n] = blk_size;
        n += 1;
        out[n] = width_bytes;
        n += 1;
        out[n] = h_aligned;
        n += 1;
        out[n] = 1;
        n += 1;
        out[n] = 0;
        n += 1;
        out[n] = 0;
        n += 1;
    }

    if (dst_block_linear) {
        out[n] = methodHeader(subch_copy, 6, nvc7b5_set_dst_block_size);
        n += 1;
        out[n] = blk_size;
        n += 1;
        out[n] = width_bytes;
        n += 1;
        out[n] = h_aligned;
        n += 1;
        out[n] = 1;
        n += 1;
        out[n] = 0;
        n += 1;
        out[n] = 0;
        n += 1;
    }

    var launch: u32 = nvc7b5_launch_dma_transfer_non_pipelined |
        nvc7b5_launch_dma_flush_enable |
        nvc7b5_launch_dma_multi_line_enable;
    if (!src_block_linear) launch |= nvc7b5_launch_dma_src_pitch;
    if (!dst_block_linear) launch |= nvc7b5_launch_dma_dst_pitch;

    if (sem_addr) |sva| {
        std.debug.assert((sva & 0xf) == 0);
        out[n] = methodHeader(subch_copy, 4, nvc7b5_set_semaphore_a);
        n += 1;
        out[n] = @truncate(sva >> 32);
        n += 1;
        out[n] = @truncate(sva);
        n += 1;
        out[n] = @truncate(sem_val);
        n += 1;
        out[n] = @truncate(sem_val >> 32);
        n += 1;
        launch |= nvc7b5_launch_dma_sem_four_word | nvc7b5_launch_dma_sem_payload_two_word;
        if (interrupt) launch |= nvc7b5_launch_dma_intr_non_blocking;
    }

    out[n] = methodHeader(subch_copy, 1, nvc7b5_launch_dma);
    n += 1;
    out[n] = launch;
    n += 1;
    return n;
}

pub const RingState = struct {
    put_index: u32 = 0,
    sequence: u64 = 0,

    pub fn currentSlot(self: RingState) u32 {
        return self.put_index;
    }

    pub fn nextSequence(self: RingState) u64 {
        return self.sequence +% 1;
    }

    pub fn nextPut(self: RingState) u32 {
        return (self.put_index + 1) & ring_mask;
    }

    pub fn advancePut(self: *RingState) u32 {
        self.put_index = self.nextPut();
        return self.put_index;
    }

    pub fn advance(self: *RingState) u64 {
        self.put_index = self.nextPut();
        self.sequence = self.nextSequence();
        return self.sequence;
    }

    pub fn inFlightEntries(self: RingState, gp_get: u32) u32 {
        return (self.put_index -% (gp_get & ring_mask)) & ring_mask;
    }
};

pub const NvProcessorUuid = extern struct {
    uuid: [16]u8 = @splat(0),
};

pub const Nvos00Parameters = extern struct {
    h_root: NvHandle = 0,
    h_object_parent: NvHandle = 0,
    h_object_old: NvHandle = 0,
    status: u32 = 0,
};

pub const Nvos21Parameters = extern struct {
    h_root: NvHandle = 0,
    h_object_parent: NvHandle = 0,
    h_object_new: NvHandle = 0,
    h_class: u32 = 0,
    p_alloc_parms: u64 = 0,
    params_size: u32 = 0,
    status: u32 = 0,
};

pub const Nvos54Parameters = extern struct {
    h_client: NvHandle = 0,
    h_object: NvHandle = 0,
    cmd: u32 = 0,
    flags: u32 = 0,
    params: u64 = 0,
    params_size: u32 = 0,
    status: u32 = 0,
};

pub const NvIoctlRegisterFd = extern struct {
    ctl_fd: i32 = 0,
};

pub const NvIoctlAllocOsEvent = extern struct {
    h_client: NvHandle = 0,
    h_device: NvHandle = 0,
    fd: u32 = 0,
    status: u32 = 0,
};

pub const NvIoctlFreeOsEvent = extern struct {
    h_client: NvHandle = 0,
    h_device: NvHandle = 0,
    fd: u32 = 0,
    status: u32 = 0,
};

pub const Nv0005AllocParameters = extern struct {
    h_parent_client: NvHandle = 0,
    h_src_resource: NvHandle = 0,
    h_class: u32 = 0,
    notify_index: u32 = 0,
    data: u64 = 0,
};

pub const NvPciInfo = extern struct {
    domain: u32 = 0,
    bus: u8 = 0,
    slot: u8 = 0,
    function: u8 = 0,
    _pad0: u8 = 0,
    vendor_id: u16 = 0,
    device_id: u16 = 0,
};

pub const NvIoctlCardInfo = extern struct {
    valid: u8 = 0,
    _pad0: [3]u8 = @splat(0),
    pci_info: NvPciInfo = .{},
    gpu_id: u32 = 0,
    interrupt_line: u16 = 0,
    _pad1: u16 = 0,
    reg_address: u64 = 0,
    reg_size: u64 = 0,
    fb_address: u64 = 0,
    fb_size: u64 = 0,
    minor_number: u32 = 0,
    dev_name: [10]u8 = @splat(0),
    _pad2: [2]u8 = @splat(0),
};

pub const Nvos33Parameters = extern struct {
    h_client: NvHandle = 0,
    h_device: NvHandle = 0,
    h_memory: NvHandle = 0,
    _pad0: u32 = 0,
    offset: u64 = 0,
    length: u64 = 0,
    p_linear_address: u64 = 0,
    status: u32 = 0,
    flags: u32 = 0,
};

pub const Nvos33ParametersWithFd = extern struct {
    params: Nvos33Parameters = .{},
    fd: i32 = 0,
    _pad0: u32 = 0,
};

pub const Nvos34Parameters = extern struct {
    h_client: NvHandle = 0,
    h_device: NvHandle = 0,
    h_memory: NvHandle = 0,
    _pad0: u32 = 0,
    p_linear_address: u64 = 0,
    status: u32 = 0,
    flags: u32 = 0,
};

pub const Nvos46Parameters = extern struct {
    h_client: NvHandle = 0,
    h_device: NvHandle = 0,
    h_dma: NvHandle = 0,
    h_memory: NvHandle = 0,
    offset: u64 = 0,
    length: u64 = 0,
    flags: u32 = 0,
    flags2: u32 = 0,
    kind_override: u32 = 0,
    _pad0: u32 = 0,
    dma_offset: u64 = 0,
    status: u32 = 0,
    _pad1: u32 = 0,
};

pub const Nvos47Parameters = extern struct {
    h_client: NvHandle = 0,
    h_device: NvHandle = 0,
    h_dma: NvHandle = 0,
    h_memory: NvHandle = 0,
    flags: u32 = 0,
    _pad0: u32 = 0,
    dma_offset: u64 = 0,
    size: u64 = 0,
    status: u32 = 0,
    _pad1: u32 = 0,
};

pub const NvMemoryAllocationParams = extern struct {
    owner: u32 = 0,
    type: u32 = 0,
    flags: u32 = 0,
    width: u32 = 0,
    height: u32 = 0,
    pitch: i32 = 0,
    attr: u32 = 0,
    attr2: u32 = 0,
    format: u32 = 0,
    compr_covg: u32 = 0,
    zcull_covg: u32 = 0,
    _pad0: u32 = 0,
    range_lo: u64 = 0,
    range_hi: u64 = 0,
    size: u64 = 0,
    alignment: u64 = 0,
    offset: u64 = 0,
    limit: u64 = 0,
    address: u64 = 0,
    ctag_offset: u32 = 0,
    h_va_space: NvHandle = 0,
    internal_flags: u32 = 0,
    tag: u32 = 0,
    numa_node: i32 = 0,
    _pad1: u32 = 0,
};

pub const Nv0000CtrlGpuGetIdInfoV2Params = extern struct {
    gpu_id: u32 = 0,
    gpu_flags: u32 = 0,
    device_instance: u32 = 0,
    sub_device_instance: u32 = 0,
    _rest: [4]u32 = @splat(0),
};

pub const Nv0000CtrlOsUnixExportObjectRm = extern struct {
    h_device: NvHandle = 0,
    h_parent: NvHandle = 0,
    h_object: NvHandle = 0,
};

pub const Nv0000CtrlOsUnixExportObject = extern struct {
    type: u32 = nv0000_ctrl_os_unix_export_object_type_rm,
    rm_object: Nv0000CtrlOsUnixExportObjectRm = .{},
};

pub const Nv0000CtrlOsUnixExportObjectToFdParams = extern struct {
    object: Nv0000CtrlOsUnixExportObject = .{},
    fd: i32 = -1,
    flags: u32 = 0,
};

pub const Nv0080AllocParameters = extern struct {
    device_id: u32 = 0,
    h_client_share: NvHandle = 0,
    h_target_client: NvHandle = 0,
    h_target_device: NvHandle = 0,
    flags: u32 = 0,
    _pad0: u32 = 0,
    va_space_size: u64 = 0,
    va_start_internal: u64 = 0,
    va_limit_internal: u64 = 0,
    va_mode: u32 = 0,
    _pad1: u32 = 0,
};

pub const Nv2080AllocParameters = extern struct {
    sub_device_id: u32 = 0,
};

pub const NvMemoryVirtualAllocationParams = extern struct {
    offset: u64 = 0,
    limit: u64 = 0,
    h_va_space: NvHandle = 0,
    _pad0: u32 = 0,
};

pub const NvVaspaceAllocationParameters = extern struct {
    index: u32 = 0,
    flags: u32 = 0,
    va_size: u64 = 0,
    va_start_internal: u64 = 0,
    va_limit_internal: u64 = 0,
    big_page_size: u32 = 0,
    _pad0: u32 = 0,
    va_base: u64 = 0,
    pasid: u32 = 0,
    _pad1: u32 = 0,
};

pub const NvUnixEvent = extern struct {
    h_object: NvHandle = 0,
    notify_index: u32 = 0,
    info32: u32 = 0,
    info16: u16 = 0,
    _pad0: u16 = 0,
};

pub const Nvos41Parameters = extern struct {
    p_event: u64 = 0,
    more_events: u32 = 0,
    status: u32 = 0,
};

pub const Nv2080CtrlGpuGetEnginesV2Params = extern struct {
    engine_count: u32 = 0,
    engine_list: [nv2080_ctrl_gpu_get_engines_v2_max_entries]u32 = @splat(0),
};

pub const Nv2080CtrlFbInfo = extern struct {
    index: u32 = 0,
    data: u32 = 0,
};

pub const Nv2080CtrlFbGetInfoV2Params = extern struct {
    fb_info_list_size: u32 = 0,
    fb_info_list: [nv2080_ctrl_fb_info_max_list_size]Nv2080CtrlFbInfo = @splat(.{}),
};

pub const Nv2080CtrlPerfGetCurrentPstateParams = extern struct {
    curr_pstate: u32 = 0,
};

pub const Nv2080CtrlRusdGetSupportedFeaturesParams = extern struct {
    supported_features: u32 = 0,
};

pub const Nv2080CtrlThermalSystemInstruction = extern struct {
    result: u32 = 0,
    executed: u32 = 0,
    opcode: u32 = 0,
    operands: [8]u32 = @splat(0),
};

pub const Nv2080CtrlThermalSystemExecuteV2Params = extern struct {
    client_api_version: u32 = nv2080_ctrl_thermal_system_api_ver,
    client_api_revision: u32 = nv2080_ctrl_thermal_system_api_rev,
    client_instruction_size_of: u32 = @sizeOf(Nv2080CtrlThermalSystemInstruction),
    execute_flags: u32 = 0,
    successful_instructions: u32 = 0,
    instruction_list_size: u32 = 0,
    instruction_list: [nv2080_ctrl_thermal_system_instruction_max_count]Nv2080CtrlThermalSystemInstruction = @splat(.{}),
};

pub const Nv00deAllocParameters = extern struct {
    polled_data_mask: u64 = 0,
};

pub const Nv00deCtrlRequestDataPollParams = extern struct {
    polled_data_mask: u64 = 0,
};

pub const RusdBar1MemoryInfo = extern struct {
    last_modified_timestamp: u64 = 0,
    bar1_size_kib: u32 = 0,
    bar1_avail_size_kib: u32 = 0,
};

pub const RusdPmaMemoryInfo = extern struct {
    last_modified_timestamp: u64 = 0,
    total_pma_memory: u64 = 0,
    free_pma_memory: u64 = 0,
};

pub const RusdShadowErrCont = extern struct {
    last_modified_timestamp: u64 = 0,
    shadow_err_cont_val: u32 = 0,
    _pad0: u32 = 0,
};

pub const RusdGrInfo = extern struct {
    last_modified_timestamp: u64 = 0,
    ctxsw_logging_enabled: u8 = 0,
    _pad0: [7]u8 = @splat(0),
};

pub const RusdClkViolationStatus = extern struct {
    perf_point_mask: u32 = 0,
    _pad0: u32 = 0,
    time_ns: [6]u64 = @splat(0),
};

pub const RusdClkThrottleInfo = extern struct {
    last_modified_timestamp: u64 = 0,
    reason_mask: u32 = 0,
    _pad0: u32 = 0,
    reference_time_ns: u64 = 0,
    supported_violation_time_mask: u32 = 0,
    _pad1: u32 = 0,
    violation: [32]RusdClkViolationStatus = @splat(.{}),
    global_violation: RusdClkViolationStatus = .{},
};

pub const RusdEngUtilization = extern struct {
    clk_percent_busy: u32 = 0,
    sampling_period_us: u32 = 0,
};

pub const RusdPerfDeviceUtilization = extern struct {
    last_modified_timestamp: u64 = 0,
    gpu_percent_busy: u32 = 0,
    memory_percent_busy: u32 = 0,
    eng_util: [4]RusdEngUtilization = @splat(.{}),
};

pub const RusdMemEcc = extern struct {
    last_modified_timestamp: u64 = 0,
    _opaque: [232]u8 = @splat(0),
};

pub const RusdPerfCurrentPstate = extern struct {
    last_modified_timestamp: u64 = 0,
    current_pstate: u32 = 0,
    _pad0: u32 = 0,
};

pub const RusdPowerLimits = extern struct {
    last_modified_timestamp: u64 = 0,
    requested_mw: u32 = 0,
    enforced_mw: u32 = 0,
};

pub const RusdTemperature = extern struct {
    last_modified_timestamp: u64 = 0,
    temperature: i32 = 0,
    _pad0: u32 = 0,
};

pub const RusdAvgPowerUsage = extern struct {
    last_modified_timestamp: u64 = 0,
    average_gpu_power_mw: u32 = 0,
    average_module_power_mw: u32 = 0,
    average_memory_power_mw: u32 = 0,
    _pad0: u32 = 0,
};

pub const RusdInstPowerUsage = extern struct {
    last_modified_timestamp: u64 = 0,
    inst_gpu_power_mw: u32 = 0,
    inst_module_power_mw: u32 = 0,
    inst_cpu_power_mw: u32 = 0,
    _pad0: u32 = 0,
};

pub const RusdPowerPolicyStatus = extern struct {
    last_modified_timestamp: u64 = 0,
    tgp_mw: u32 = 0,
    _pad0: u32 = 0,
};

pub const RusdPcieData = extern struct {
    last_modified_timestamp: u64 = 0,
    data: [9]u32 = @splat(0),
    _pad0: u32 = 0,
};

pub const RusdFanCoolerStatus = extern struct {
    last_modified_timestamp: u64 = 0,
    rpm_curr: [16]u32 = @splat(0),
};

pub fn rusdSeqDataValid(seq: u64) bool {
    return (seq >= rusd_seq_start and (seq & 1) == 0) or
        (seq < rusd_seq_start and seq != rusd_timestamp_invalid and seq != rusd_timestamp_write_in_progress);
}

pub const Nv2080CtrlFbGetSemaphoreSurfaceLayoutParams = extern struct {
    max_submitted_semaphore_value_offset: u64 = 0,
    monitored_fence_threshold_offset: u64 = 0,
    size: u64 = 0,
    caps: u32 = 0,
    _pad0: u32 = 0,
};

pub const NvSemaphoreSurfaceAllocParams = extern struct {
    h_semaphore_mem: NvHandle = 0,
    h_max_submitted_mem: NvHandle = 0,
    flags: u64 = 0,
};

pub const NvSemaphoreSurfaceBindChannelParams = extern struct {
    h_channel: NvHandle = 0,
    num_notify_indices: u32 = 0,
    notify_indices: [8]u32 = @splat(0),
};

pub const NvSemaphoreSurfaceRegisterWaiterParams = extern struct {
    index: u64 = 0,
    wait_value: u64 = 0,
    new_value: u64 = 0,
    notification_handle: u64 = 0,
};

pub const NvSemaphoreSurfaceUnregisterWaiterParams = extern struct {
    index: u64 = 0,
    wait_value: u64 = 0,
    notification_handle: u64 = 0,
};

pub const NvSemaphoreSurfaceSetValueParams = extern struct {
    index: u64 = 0,
    new_value: u64 = 0,
};

pub const SemaphoreSlot = extern struct {
    value: u64 = 0,
    timestamp_ns: u64 = 0,
    monitored_fence_threshold: u64 = 0,
    max_submitted: u64 = 0,
};

pub const Nvb0b5AllocationParameters = extern struct {
    version: u32 = 1,
    engine_type: u32 = 0,
};

pub const Nv906fCtrlGetMmuFaultInfoParams = extern struct {
    addr_hi: u32 = 0,
    addr_lo: u32 = 0,
    fault_type: u32 = 0,
    fault_string: [nv906f_ctrl_mmu_fault_string_len]u8 = @splat(0),
    _pad0: u32 = 0,
    shader_program_va: [nv906f_ctrl_mmu_fault_shader_types]u64 = @splat(0),
};

pub const UvmToolsInitEventTrackerParams = extern struct {
    queue_buffer: u64 = 0,
    queue_buffer_size: u64 = 0,
    control_buffer: u64 = 0,
    processor: NvProcessorUuid = .{},
    all_processors: u32 = 0,
    uvm_fd: u32 = 0,
    rm_status: u32 = 0,
    _pad0: u32 = 0,
};

pub const UvmToolsEventQueueEnableEventsParams = extern struct {
    event_type_flags: u64 = 0,
    rm_status: u32 = 0,
    _pad0: u32 = 0,
};

pub const UvmToolsFlushEventsParams = extern struct {
    rm_status: u32 = 0,
};

pub const UvmToolsEventControlData = extern struct {
    get_ahead: u32 = 0,
    get_behind: u32 = 0,
    put_ahead: u32 = 0,
    put_behind: u32 = 0,
    dropped: [uvm_event_num_types_all]u64 = @splat(0),
};

pub const UvmEventGpuFaultInfo = extern struct {
    event_type: u8 = 0,
    fault_type: u8 = 0,
    access_type: u8 = 0,
    gpu_index: u8 = 0,
    gpc_or_channel_id: u16 = 0,
    client_id: u16 = 0,
    address: u64 = 0,
    timestamp: u64 = 0,
    timestamp_gpu: u64 = 0,
    batch_id: u32 = 0,
    client_type: u8 = 0,
    _pad0: u8 = 0,
    _pad1: u16 = 0,
};

pub const UvmEventFatalFaultInfo = extern struct {
    event_type: u8 = 0,
    fault_type: u8 = 0,
    access_type: u8 = 0,
    processor_index: u8 = 0,
    reason: u8 = 0,
    _pad0: u8 = 0,
    _pad1: u16 = 0,
    address: u64 = 0,
    timestamp: u64 = 0,
};

pub const UvmEventEntry = extern union {
    event_type: u8,
    gpu_fault: UvmEventGpuFaultInfo,
    fatal_fault: UvmEventFatalFaultInfo,
    raw: [64]u8,
};

pub const Nv2080CtrlGpuGetGidInfoParams = extern struct {
    index: u32 = 0,
    flags: u32 = 0,
    length: u32 = 0,
    data: [256]u8 = @splat(0),
};

pub const Nv2080CtrlMcGetArchInfoParams = extern struct {
    architecture: u32 = 0,
    implementation: u32 = 0,
    revision: u32 = 0,
    subrevision: u8 = 0,
    _pad0: [3]u8 = @splat(0),
};

pub const Nv2080CtrlGrInfo = extern struct {
    index: u32 = 0,
    data: u32 = 0,
};

pub const Nv2080CtrlGrGetInfoParams = extern struct {
    gr_info_list_size: u32 = 0,
    _pad0: u32 = 0,
    gr_info_list: u64 = 0,
    _rest: [16]u8 = @splat(0),
};

pub const Nva06cCtrlGpfifoScheduleParams = extern struct {
    enable: u8 = 0,
    skip_submit: u8 = 0,
    skip_enable_check_for_ctx_reload: u8 = 0,
};

pub const Nvc36fCtrlCmdGpfifoGetWorkSubmitTokenParams = extern struct {
    work_submit_token: u32 = 0,
};

pub const NvNotification = extern struct {
    timestamp_lo: u32 = 0,
    timestamp_hi: u32 = 0,
    info32: u32 = 0,
    info16: u16 = 0,
    status: u16 = 0,
};

pub const AmpereAControlGpFifo = extern struct {
    _reserved0: [34]u32 = @splat(0),
    gp_get: u32 = 0,
    gp_put: u32 = 0,
    _reserved1: [92]u32 = @splat(0),
};

pub const UvmInitializeParams = extern struct {
    flags: u64 = 0,
    rm_status: u32 = 0,
    _pad0: u32 = 0,
};

pub const UvmRegisterGpuParams = extern struct {
    gpu_uuid: NvProcessorUuid = .{},
    numa_enabled: u8 = 0,
    _pad0: [3]u8 = @splat(0),
    numa_node_id: i32 = 0,
    rm_ctrl_fd: i32 = 0,
    h_client: NvHandle = 0,
    h_smc_part_ref: NvHandle = 0,
    rm_status: u32 = 0,
};

pub const UvmUnregisterGpuParams = extern struct {
    gpu_uuid: NvProcessorUuid = .{},
    rm_status: u32 = 0,
};

pub const UvmRegisterGpuVaspaceParams = extern struct {
    gpu_uuid: NvProcessorUuid = .{},
    rm_ctrl_fd: i32 = 0,
    h_client: NvHandle = 0,
    h_va_space: NvHandle = 0,
    rm_status: u32 = 0,
};

pub const UvmUnregisterGpuVaspaceParams = extern struct {
    gpu_uuid: NvProcessorUuid = .{},
    rm_status: u32 = 0,
};

pub const UvmRegisterChannelParams = extern struct {
    gpu_uuid: NvProcessorUuid = .{},
    rm_ctrl_fd: i32 = 0,
    h_client: NvHandle = 0,
    h_channel: NvHandle = 0,
    _pad0: u32 = 0,
    base: u64 = 0,
    length: u64 = 0,
    rm_status: u32 = 0,
    _pad1: u32 = 0,
};

pub const UvmCreateExternalRangeParams = extern struct {
    base: u64 = 0,
    length: u64 = 0,
    rm_status: u32 = 0,
    _pad0: u32 = 0,
};

pub const UvmGpuMappingAttributes = extern struct {
    gpu_uuid: NvProcessorUuid = .{},
    gpu_mapping_type: u32 = 0,
    gpu_caching_type: u32 = 0,
    gpu_format_type: u32 = 0,
    gpu_element_bits: u32 = 0,
    gpu_compression_type: u32 = 0,
};

pub const UvmMapExternalAllocationParams = extern struct {
    base: u64 = 0,
    length: u64 = 0,
    offset: u64 = 0,
    per_gpu_attributes: [uvm_max_gpus]UvmGpuMappingAttributes = @splat(.{}),
    gpu_attributes_count: u64 = 0,
    rm_ctrl_fd: i32 = 0,
    h_client: NvHandle = 0,
    h_memory: NvHandle = 0,
    rm_status: u32 = 0,
};

pub const v580 = struct {
    pub const nv2080_ctrl_cmd_rusd_get_supported_features: u32 = 0x2080_81ea;

    pub const RusdClkPublicDomainInfo = extern struct {
        target_clk_mhz: u32 = 0,
    };

    pub const RusdClkPublicDomainInfos = extern struct {
        last_modified_timestamp: u64 = 0,
        info: [rusd_clk_public_domain_max_type]RusdClkPublicDomainInfo = @splat(.{}),
    };

    pub const RusdMemRowRemap = extern struct {
        last_modified_timestamp: u64 = 0,
        _opaque: [32]u8 = @splat(0),
    };

    pub const RusdMemRowRemapV2 = extern struct {
        last_modified_timestamp: u64 = 0,
        _opaque: [40]u8 = @splat(0),
    };

    pub const Nv00deSharedData = extern struct {
        bar1_memory_info: RusdBar1MemoryInfo = .{},
        pma_memory_info: RusdPmaMemoryInfo = .{},
        shadow_err_cont: RusdShadowErrCont = .{},
        gr_info: RusdGrInfo = .{},
        clk_public_domain_infos: RusdClkPublicDomainInfos = .{},
        clk_throttle_info: RusdClkThrottleInfo = .{},
        perf_dev_util: RusdPerfDeviceUtilization = .{},
        mem_ecc: RusdMemEcc = .{},
        perf_current_pstate: RusdPerfCurrentPstate = .{},
        power_limit_gpu: RusdPowerLimits = .{},
        temperatures: [rusd_temperature_type_max]RusdTemperature = @splat(.{}),
        mem_row_remap: RusdMemRowRemap = .{},
        avg_power_usage: RusdAvgPowerUsage = .{},
        inst_power_usage: RusdInstPowerUsage = .{},
        power_policy_status: RusdPowerPolicyStatus = .{},
        pci_bus_data: RusdPcieData = .{},
        fan_cooler_status: RusdFanCoolerStatus = .{},
    };

    pub const Nv00deSharedDataV2 = extern struct {
        bar1_memory_info: RusdBar1MemoryInfo = .{},
        pma_memory_info: RusdPmaMemoryInfo = .{},
        shadow_err_cont: RusdShadowErrCont = .{},
        gr_info: RusdGrInfo = .{},
        clk_public_domain_infos: RusdClkPublicDomainInfos = .{},
        clk_throttle_info: RusdClkThrottleInfo = .{},
        perf_dev_util: RusdPerfDeviceUtilization = .{},
        mem_ecc: RusdMemEcc = .{},
        perf_current_pstate: RusdPerfCurrentPstate = .{},
        power_limit_gpu: RusdPowerLimits = .{},
        temperatures: [rusd_temperature_type_max]RusdTemperature = @splat(.{}),
        mem_row_remap: RusdMemRowRemapV2 = .{},
        avg_power_usage: RusdAvgPowerUsage = .{},
        inst_power_usage: RusdInstPowerUsage = .{},
        power_policy_status: RusdPowerPolicyStatus = .{},
        pci_bus_data: RusdPcieData = .{},
        fan_cooler_status: RusdFanCoolerStatus = .{},
    };

    pub const Nv2080CtrlGpuGetNameStringParams = extern struct {
        gpu_name_string_flags: u32 = 0,
        ascii: [64]u8 = @splat(0),
        _unicode_tail: [64]u8 = @splat(0),
    };

    pub const NvChannelGroupAllocationParameters = extern struct {
        h_object_error: NvHandle = 0,
        h_object_ecc_error: NvHandle = 0,
        h_va_space: NvHandle = 0,
        engine_type: u32 = 0,
        is_calling_context_vgpu_plugin: u8 = 0,
        _pad0: [3]u8 = @splat(0),
    };

    pub const NvCtxshareAllocationParameters = extern struct {
        h_va_space: NvHandle = 0,
        flags: u32 = 0,
        subctx_id: u32 = 0,
    };

    pub const NvChannelGpfifoAllocationParameters = extern struct {
        h_object_error: NvHandle = 0,
        h_object_buffer: NvHandle = 0,
        gp_fifo_offset: u64 = 0,
        gp_fifo_entries: u32 = 0,
        flags: u32 = 0,
        h_context_share: NvHandle = 0,
        h_va_space: NvHandle = 0,
        h_userd_memory: [8]NvHandle = @splat(0),
        userd_offset: [8]u64 = @splat(0),
        engine_type: u32 = 0,
        cid: u32 = 0,
        sub_device_id: u32 = 0,
        h_object_ecc_error: NvHandle = 0,
        _rest: [224]u8 = @splat(0),
    };

    pub const UvmUnregisterChannelParams = extern struct {
        gpu_uuid: NvProcessorUuid = .{},
        h_client: NvHandle = 0,
        h_channel: NvHandle = 0,
        rm_status: u32 = 0,
    };

    pub const UvmFreeParams = extern struct {
        base: u64 = 0,
        length: u64 = 0,
        rm_status: u32 = 0,
        _pad0: u32 = 0,
    };
};

pub const v620 = struct {
    pub const nv2080_ctrl_cmd_rusd_get_supported_features: u32 = 0x2080_01ea;

    pub const RusdClkPublicDomainInfo = extern struct {
        target_clk_mhz: u32 = 0,
        actual_clk_khz: u32 = 0,
    };

    pub const RusdClkPublicDomainInfos = extern struct {
        last_modified_timestamp: u64 = 0,
        info: [rusd_clk_public_domain_max_type]RusdClkPublicDomainInfo = @splat(.{}),
    };

    pub const RusdMemRowRemap = extern struct {
        last_modified_timestamp: u64 = 0,
        _opaque: [40]u8 = @splat(0),
    };

    pub const RusdMemBankRemap = extern struct {
        last_modified_timestamp: u64 = 0,
        _opaque: [24]u8 = @splat(0),
    };

    pub const RusdProcUtil = extern struct {
        last_modified_timestamp: u64 = 0,
        _opaque: [520]u8 = @splat(0),
    };

    pub const Nv00deSharedData = extern struct {
        bar1_memory_info: RusdBar1MemoryInfo = .{},
        pma_memory_info: RusdPmaMemoryInfo = .{},
        shadow_err_cont: RusdShadowErrCont = .{},
        gr_info: RusdGrInfo = .{},
        clk_public_domain_infos: RusdClkPublicDomainInfos = .{},
        clk_throttle_info: RusdClkThrottleInfo = .{},
        perf_dev_util: RusdPerfDeviceUtilization = .{},
        mem_ecc: RusdMemEcc = .{},
        perf_current_pstate: RusdPerfCurrentPstate = .{},
        power_limit_gpu: RusdPowerLimits = .{},
        temperatures: [rusd_temperature_type_max]RusdTemperature = @splat(.{}),
        mem_row_remap: RusdMemRowRemap = .{},
        mem_bank_remap: RusdMemBankRemap = .{},
        avg_power_usage: RusdAvgPowerUsage = .{},
        inst_power_usage: RusdInstPowerUsage = .{},
        power_policy_status: RusdPowerPolicyStatus = .{},
        pci_bus_data: RusdPcieData = .{},
        fan_cooler_status: RusdFanCoolerStatus = .{},
        proc_util: RusdProcUtil = .{},
    };

    pub const Nv2080CtrlGpuGetNameStringParams = extern struct {
        gpu_name_string_flags: u32 = 0,
        ascii: [64]u8 = @splat(0),
    };

    pub const NvChannelGroupAllocationParameters = extern struct {
        h_object_error: NvHandle = 0,
        h_object_ecc_error: NvHandle = 0,
        h_va_space: NvHandle = 0,
        engine_type: u32 = 0,
        is_calling_context_vgpu_plugin: u8 = 0,
        _pad0: [3]u8 = @splat(0),
        reserved: u32 = 0,
        reserved2: NvHandle = 0,
        internal_flags: u32 = 0,
    };

    pub const NvCtxshareAllocationParameters = extern struct {
        h_va_space: NvHandle = 0,
        flags: u32 = 0,
        subctx_id: u32 = 0,
        reserved: NvHandle = 0,
    };

    pub const NvChannelGpfifoAllocationParameters = extern struct {
        h_object_error: NvHandle = 0,
        h_object_buffer: NvHandle = 0,
        gp_fifo_offset: u64 = 0,
        gp_fifo_entries: u32 = 0,
        flags: u32 = 0,
        h_context_share: NvHandle = 0,
        h_va_space: NvHandle = 0,
        h_handle_va_space: NvHandle = 0,
        h_userd_memory: [8]NvHandle = @splat(0),
        _pad_userd: u32 = 0,
        userd_offset: [8]u64 = @splat(0),
        engine_type: u32 = 0,
        cid: u32 = 0,
        sub_device_id: u32 = 0,
        h_object_ecc_error: NvHandle = 0,
        _rest: [224]u8 = @splat(0),
    };

    pub const UvmUnregisterChannelParams = extern struct {
        h_client: NvHandle = 0,
        h_channel: NvHandle = 0,
        rm_status: u32 = 0,
    };

    pub const UvmFreeParams = extern struct {
        base: u64 = 0,
        rm_status: u32 = 0,
        _pad0: u32 = 0,
    };
};

pub const Nv2080CtrlGpuGetNameStringParams = v580.Nv2080CtrlGpuGetNameStringParams;
pub const NvChannelGroupAllocationParameters = v580.NvChannelGroupAllocationParameters;
pub const NvCtxshareAllocationParameters = v580.NvCtxshareAllocationParameters;
pub const NvChannelGpfifoAllocationParameters = v580.NvChannelGpfifoAllocationParameters;
pub const UvmUnregisterChannelParams = v580.UvmUnregisterChannelParams;
pub const UvmFreeParams = v580.UvmFreeParams;

pub const BranchLayoutSummary = struct {
    branch: DriverBranch,
    name_string_params_size: usize,
    channel_group_params_size: usize,
    ctxshare_params_size: usize,
    channel_gpfifo_params_size: usize,
    channel_gpfifo_userd_memory_offset: usize,
    channel_gpfifo_userd_offset_offset: usize,
    channel_gpfifo_engine_type_offset: usize,
    uvm_unregister_channel_params_size: usize,
    uvm_free_params_size: usize,
    rusd_shared_data_size: usize,
    rusd_clk_offset: usize,
    rusd_throttle_offset: usize,
    rusd_temp_offset: usize,
    rusd_avg_power_offset: usize,
    rusd_inst_power_offset: usize,
    rusd_supported_features_cmd: u32,
};

pub fn branchLayout(branch: DriverBranch) BranchLayoutSummary {
    return switch (branch) {
        .r580 => .{
            .branch = .r580,
            .name_string_params_size = @sizeOf(v580.Nv2080CtrlGpuGetNameStringParams),
            .channel_group_params_size = @sizeOf(v580.NvChannelGroupAllocationParameters),
            .ctxshare_params_size = @sizeOf(v580.NvCtxshareAllocationParameters),
            .channel_gpfifo_params_size = @sizeOf(v580.NvChannelGpfifoAllocationParameters),
            .channel_gpfifo_userd_memory_offset = @offsetOf(v580.NvChannelGpfifoAllocationParameters, "h_userd_memory"),
            .channel_gpfifo_userd_offset_offset = @offsetOf(v580.NvChannelGpfifoAllocationParameters, "userd_offset"),
            .channel_gpfifo_engine_type_offset = @offsetOf(v580.NvChannelGpfifoAllocationParameters, "engine_type"),
            .uvm_unregister_channel_params_size = @sizeOf(v580.UvmUnregisterChannelParams),
            .uvm_free_params_size = @sizeOf(v580.UvmFreeParams),
            .rusd_shared_data_size = @sizeOf(v580.Nv00deSharedData),
            .rusd_clk_offset = @offsetOf(v580.Nv00deSharedData, "clk_public_domain_infos"),
            .rusd_throttle_offset = @offsetOf(v580.Nv00deSharedData, "clk_throttle_info"),
            .rusd_temp_offset = @offsetOf(v580.Nv00deSharedData, "temperatures"),
            .rusd_avg_power_offset = @offsetOf(v580.Nv00deSharedData, "avg_power_usage"),
            .rusd_inst_power_offset = @offsetOf(v580.Nv00deSharedData, "inst_power_usage"),
            .rusd_supported_features_cmd = v580.nv2080_ctrl_cmd_rusd_get_supported_features,
        },
        .r620 => .{
            .branch = .r620,
            .name_string_params_size = @sizeOf(v620.Nv2080CtrlGpuGetNameStringParams),
            .channel_group_params_size = @sizeOf(v620.NvChannelGroupAllocationParameters),
            .ctxshare_params_size = @sizeOf(v620.NvCtxshareAllocationParameters),
            .channel_gpfifo_params_size = @sizeOf(v620.NvChannelGpfifoAllocationParameters),
            .channel_gpfifo_userd_memory_offset = @offsetOf(v620.NvChannelGpfifoAllocationParameters, "h_userd_memory"),
            .channel_gpfifo_userd_offset_offset = @offsetOf(v620.NvChannelGpfifoAllocationParameters, "userd_offset"),
            .channel_gpfifo_engine_type_offset = @offsetOf(v620.NvChannelGpfifoAllocationParameters, "engine_type"),
            .uvm_unregister_channel_params_size = @sizeOf(v620.UvmUnregisterChannelParams),
            .uvm_free_params_size = @sizeOf(v620.UvmFreeParams),
            .rusd_shared_data_size = @sizeOf(v620.Nv00deSharedData),
            .rusd_clk_offset = @offsetOf(v620.Nv00deSharedData, "clk_public_domain_infos"),
            .rusd_throttle_offset = @offsetOf(v620.Nv00deSharedData, "clk_throttle_info"),
            .rusd_temp_offset = @offsetOf(v620.Nv00deSharedData, "temperatures"),
            .rusd_avg_power_offset = @offsetOf(v620.Nv00deSharedData, "avg_power_usage"),
            .rusd_inst_power_offset = @offsetOf(v620.Nv00deSharedData, "inst_power_usage"),
            .rusd_supported_features_cmd = v620.nv2080_ctrl_cmd_rusd_get_supported_features,
        },
    };
}

comptime {
    std.debug.assert(@sizeOf(Nvos00Parameters) == 16);
    std.debug.assert(@sizeOf(Nvos21Parameters) == 32);
    std.debug.assert(@offsetOf(Nvos21Parameters, "p_alloc_parms") == 0x10);
    std.debug.assert(@offsetOf(Nvos21Parameters, "status") == 0x1c);
    std.debug.assert(@sizeOf(Nvos54Parameters) == 32);
    std.debug.assert(@offsetOf(Nvos54Parameters, "params") == 0x10);
    std.debug.assert(@offsetOf(Nvos54Parameters, "status") == 0x1c);
    std.debug.assert(@sizeOf(NvIoctlRegisterFd) == 4);
    std.debug.assert(@sizeOf(NvIoctlAllocOsEvent) == 16);
    std.debug.assert(@offsetOf(NvIoctlAllocOsEvent, "fd") == 0x8);
    std.debug.assert(@offsetOf(NvIoctlAllocOsEvent, "status") == 0xc);
    std.debug.assert(@sizeOf(NvIoctlFreeOsEvent) == 16);
    std.debug.assert(@offsetOf(NvIoctlFreeOsEvent, "fd") == 0x8);
    std.debug.assert(@sizeOf(Nv0005AllocParameters) == 24);
    std.debug.assert(@offsetOf(Nv0005AllocParameters, "notify_index") == 0xc);
    std.debug.assert(@offsetOf(Nv0005AllocParameters, "data") == 0x10);
    std.debug.assert(@sizeOf(NvPciInfo) == 12);
    std.debug.assert(@sizeOf(NvIoctlCardInfo) == 72);
    std.debug.assert(@offsetOf(NvIoctlCardInfo, "pci_info") == 0x4);
    std.debug.assert(@offsetOf(NvIoctlCardInfo, "gpu_id") == 0x10);
    std.debug.assert(@offsetOf(NvIoctlCardInfo, "minor_number") == 0x38);
    std.debug.assert(@sizeOf(Nvos33Parameters) == 48);
    std.debug.assert(@sizeOf(Nvos33ParametersWithFd) == 56);
    std.debug.assert(@offsetOf(Nvos33ParametersWithFd, "fd") == 0x30);
    std.debug.assert(@sizeOf(Nvos34Parameters) == 32);
    std.debug.assert(@sizeOf(Nvos46Parameters) == 64);
    std.debug.assert(@offsetOf(Nvos46Parameters, "dma_offset") == 0x30);
    std.debug.assert(@offsetOf(Nvos46Parameters, "status") == 0x38);
    std.debug.assert(@sizeOf(Nvos47Parameters) == 48);
    std.debug.assert(@offsetOf(Nvos47Parameters, "dma_offset") == 0x18);
    std.debug.assert(@offsetOf(Nvos47Parameters, "status") == 0x28);
    std.debug.assert(@sizeOf(NvMemoryAllocationParams) == 128);
    std.debug.assert(@offsetOf(NvMemoryAllocationParams, "size") == 0x40);
    std.debug.assert(@offsetOf(NvMemoryAllocationParams, "limit") == 0x58);
    std.debug.assert(@offsetOf(NvMemoryAllocationParams, "h_va_space") == 0x6c);
    std.debug.assert(@sizeOf(Nv0000CtrlGpuGetIdInfoV2Params) == 32);
    std.debug.assert(@offsetOf(Nv0000CtrlGpuGetIdInfoV2Params, "device_instance") == 0x8);
    std.debug.assert(@sizeOf(Nv0000CtrlOsUnixExportObject) == 16);
    std.debug.assert(@sizeOf(Nv0000CtrlOsUnixExportObjectToFdParams) == 24);
    std.debug.assert(@offsetOf(Nv0000CtrlOsUnixExportObjectToFdParams, "fd") == 0x10);
    std.debug.assert(@offsetOf(Nv0000CtrlOsUnixExportObjectToFdParams, "flags") == 0x14);
    std.debug.assert(@sizeOf(Nv0080AllocParameters) == 56);
    std.debug.assert(@offsetOf(Nv0080AllocParameters, "va_mode") == 0x30);
    std.debug.assert(@sizeOf(Nv2080AllocParameters) == 4);
    std.debug.assert(@sizeOf(NvMemoryVirtualAllocationParams) == 24);
    std.debug.assert(@sizeOf(NvVaspaceAllocationParameters) == 56);
    std.debug.assert(@offsetOf(NvVaspaceAllocationParameters, "va_base") == 0x28);
    std.debug.assert(@sizeOf(Nv2080CtrlGpuGetGidInfoParams) == 268);
    std.debug.assert(@offsetOf(Nv2080CtrlGpuGetGidInfoParams, "data") == 0xc);
    std.debug.assert(@sizeOf(Nv2080CtrlMcGetArchInfoParams) == 16);
    std.debug.assert(@sizeOf(Nv2080CtrlGrInfo) == 8);
    std.debug.assert(@sizeOf(Nv2080CtrlGrGetInfoParams) == 32);
    std.debug.assert(@sizeOf(Nva06cCtrlGpfifoScheduleParams) == 3);
    std.debug.assert(@sizeOf(Nvc36fCtrlCmdGpfifoGetWorkSubmitTokenParams) == 4);
    std.debug.assert(@sizeOf(NvNotification) == 16);
    std.debug.assert(@offsetOf(NvNotification, "status") == 0xe);
    std.debug.assert(@sizeOf(AmpereAControlGpFifo) == 512);
    std.debug.assert(@offsetOf(AmpereAControlGpFifo, "gp_get") == 0x88);
    std.debug.assert(@offsetOf(AmpereAControlGpFifo, "gp_put") == 0x8c);
    std.debug.assert(@sizeOf(UvmInitializeParams) == 16);
    std.debug.assert(@sizeOf(UvmRegisterGpuParams) == 40);
    std.debug.assert(@offsetOf(UvmRegisterGpuParams, "rm_ctrl_fd") == 0x18);
    std.debug.assert(@offsetOf(UvmRegisterGpuParams, "rm_status") == 0x24);
    std.debug.assert(@sizeOf(UvmUnregisterGpuParams) == 20);
    std.debug.assert(@offsetOf(UvmUnregisterGpuParams, "rm_status") == 0x10);
    std.debug.assert(@sizeOf(UvmRegisterGpuVaspaceParams) == 32);
    std.debug.assert(@sizeOf(UvmUnregisterGpuVaspaceParams) == 20);
    std.debug.assert(@offsetOf(UvmUnregisterGpuVaspaceParams, "rm_status") == 0x10);
    std.debug.assert(@sizeOf(UvmRegisterChannelParams) == 56);
    std.debug.assert(@offsetOf(UvmRegisterChannelParams, "base") == 0x20);
    std.debug.assert(@offsetOf(UvmRegisterChannelParams, "rm_status") == 0x30);
    std.debug.assert(@sizeOf(UvmCreateExternalRangeParams) == 24);
    std.debug.assert(@sizeOf(UvmGpuMappingAttributes) == 36);
    std.debug.assert(@sizeOf(UvmMapExternalAllocationParams) == 9264);
    std.debug.assert(@offsetOf(UvmMapExternalAllocationParams, "gpu_attributes_count") == 0x2418);
    std.debug.assert(@offsetOf(UvmMapExternalAllocationParams, "rm_ctrl_fd") == 0x2420);
    std.debug.assert(@offsetOf(UvmMapExternalAllocationParams, "rm_status") == 0x242c);
    std.debug.assert(@sizeOf(NvUnixEvent) == 16);
    std.debug.assert(@offsetOf(NvUnixEvent, "info32") == 0x8);
    std.debug.assert(@offsetOf(NvUnixEvent, "info16") == 0xc);
    std.debug.assert(@sizeOf(Nvos41Parameters) == 16);
    std.debug.assert(@offsetOf(Nvos41Parameters, "more_events") == 0x8);
    std.debug.assert(@offsetOf(Nvos41Parameters, "status") == 0xc);
    std.debug.assert(@sizeOf(Nv2080CtrlGpuGetEnginesV2Params) == 340);
    std.debug.assert(@offsetOf(Nv2080CtrlGpuGetEnginesV2Params, "engine_list") == 0x4);
    std.debug.assert(@sizeOf(Nv2080CtrlFbGetSemaphoreSurfaceLayoutParams) == 32);
    std.debug.assert(@offsetOf(Nv2080CtrlFbGetSemaphoreSurfaceLayoutParams, "monitored_fence_threshold_offset") == 0x8);
    std.debug.assert(@offsetOf(Nv2080CtrlFbGetSemaphoreSurfaceLayoutParams, "size") == 0x10);
    std.debug.assert(@offsetOf(Nv2080CtrlFbGetSemaphoreSurfaceLayoutParams, "caps") == 0x18);
    std.debug.assert(@sizeOf(NvSemaphoreSurfaceAllocParams) == 16);
    std.debug.assert(@offsetOf(NvSemaphoreSurfaceAllocParams, "flags") == 0x8);
    std.debug.assert(@sizeOf(NvSemaphoreSurfaceBindChannelParams) == 40);
    std.debug.assert(@offsetOf(NvSemaphoreSurfaceBindChannelParams, "notify_indices") == 0x8);
    std.debug.assert(@sizeOf(NvSemaphoreSurfaceRegisterWaiterParams) == 32);
    std.debug.assert(@offsetOf(NvSemaphoreSurfaceRegisterWaiterParams, "notification_handle") == 0x18);
    std.debug.assert(@sizeOf(NvSemaphoreSurfaceUnregisterWaiterParams) == 24);
    std.debug.assert(@sizeOf(NvSemaphoreSurfaceSetValueParams) == 16);
    std.debug.assert(@sizeOf(SemaphoreSlot) == semaphore_slot_stride);
    std.debug.assert(@offsetOf(SemaphoreSlot, "timestamp_ns") == 0x8);
    std.debug.assert(@offsetOf(SemaphoreSlot, "monitored_fence_threshold") == 0x10);
    std.debug.assert(@offsetOf(SemaphoreSlot, "max_submitted") == 0x18);
    std.debug.assert(@sizeOf(Nvb0b5AllocationParameters) == 8);
    std.debug.assert(@offsetOf(Nvb0b5AllocationParameters, "engine_type") == 0x4);
    std.debug.assert(@sizeOf(Nv906fCtrlGetMmuFaultInfoParams) == 104);
    std.debug.assert(@offsetOf(Nv906fCtrlGetMmuFaultInfoParams, "fault_string") == 0xc);
    std.debug.assert(@offsetOf(Nv906fCtrlGetMmuFaultInfoParams, "shader_program_va") == 0x30);
    std.debug.assert(@sizeOf(UvmToolsInitEventTrackerParams) == 56);
    std.debug.assert(@offsetOf(UvmToolsInitEventTrackerParams, "processor") == 0x18);
    std.debug.assert(@offsetOf(UvmToolsInitEventTrackerParams, "uvm_fd") == 0x2c);
    std.debug.assert(@offsetOf(UvmToolsInitEventTrackerParams, "rm_status") == 0x30);
    std.debug.assert(@sizeOf(UvmToolsEventQueueEnableEventsParams) == 16);
    std.debug.assert(@offsetOf(UvmToolsEventQueueEnableEventsParams, "rm_status") == 0x8);
    std.debug.assert(@sizeOf(UvmToolsFlushEventsParams) == 4);
    std.debug.assert(@sizeOf(UvmToolsEventControlData) == 528);
    std.debug.assert(@offsetOf(UvmToolsEventControlData, "put_behind") == 0xc);
    std.debug.assert(@offsetOf(UvmToolsEventControlData, "dropped") == 0x10);
    std.debug.assert(@sizeOf(UvmEventGpuFaultInfo) == 40);
    std.debug.assert(@offsetOf(UvmEventGpuFaultInfo, "address") == 0x8);
    std.debug.assert(@offsetOf(UvmEventGpuFaultInfo, "timestamp_gpu") == 0x18);
    std.debug.assert(@offsetOf(UvmEventGpuFaultInfo, "client_type") == 0x24);
    std.debug.assert(@sizeOf(UvmEventFatalFaultInfo) == 24);
    std.debug.assert(@offsetOf(UvmEventFatalFaultInfo, "reason") == 0x4);
    std.debug.assert(@offsetOf(UvmEventFatalFaultInfo, "address") == 0x8);
    std.debug.assert(@sizeOf(UvmEventEntry) == 64);

    std.debug.assert(@sizeOf(v580.Nv2080CtrlGpuGetNameStringParams) == 132);
    std.debug.assert(@offsetOf(v580.Nv2080CtrlGpuGetNameStringParams, "ascii") == 0x4);
    std.debug.assert(@sizeOf(v580.NvChannelGroupAllocationParameters) == 20);
    std.debug.assert(@offsetOf(v580.NvChannelGroupAllocationParameters, "engine_type") == 0xc);
    std.debug.assert(@sizeOf(v580.NvCtxshareAllocationParameters) == 12);
    std.debug.assert(@sizeOf(v580.NvChannelGpfifoAllocationParameters) == 368);
    std.debug.assert(@offsetOf(v580.NvChannelGpfifoAllocationParameters, "h_userd_memory") == 0x20);
    std.debug.assert(@offsetOf(v580.NvChannelGpfifoAllocationParameters, "userd_offset") == 0x40);
    std.debug.assert(@offsetOf(v580.NvChannelGpfifoAllocationParameters, "engine_type") == 0x80);
    std.debug.assert(@sizeOf(v580.UvmUnregisterChannelParams) == 28);
    std.debug.assert(@offsetOf(v580.UvmUnregisterChannelParams, "rm_status") == 0x18);
    std.debug.assert(@sizeOf(v580.UvmFreeParams) == 24);
    std.debug.assert(@offsetOf(v580.UvmFreeParams, "rm_status") == 0x10);

    std.debug.assert(@sizeOf(v620.Nv2080CtrlGpuGetNameStringParams) == 68);
    std.debug.assert(@offsetOf(v620.Nv2080CtrlGpuGetNameStringParams, "ascii") == 0x4);
    std.debug.assert(@sizeOf(v620.NvChannelGroupAllocationParameters) == 32);
    std.debug.assert(@offsetOf(v620.NvChannelGroupAllocationParameters, "engine_type") == 0xc);
    std.debug.assert(@offsetOf(v620.NvChannelGroupAllocationParameters, "internal_flags") == 0x1c);
    std.debug.assert(@sizeOf(v620.NvCtxshareAllocationParameters) == 16);
    std.debug.assert(@offsetOf(v620.NvCtxshareAllocationParameters, "reserved") == 0xc);
    std.debug.assert(@sizeOf(v620.NvChannelGpfifoAllocationParameters) == 376);
    std.debug.assert(@offsetOf(v620.NvChannelGpfifoAllocationParameters, "h_handle_va_space") == 0x20);
    std.debug.assert(@offsetOf(v620.NvChannelGpfifoAllocationParameters, "h_userd_memory") == 0x24);
    std.debug.assert(@offsetOf(v620.NvChannelGpfifoAllocationParameters, "userd_offset") == 0x48);
    std.debug.assert(@offsetOf(v620.NvChannelGpfifoAllocationParameters, "engine_type") == 0x88);
    std.debug.assert(@sizeOf(v620.UvmUnregisterChannelParams) == 12);
    std.debug.assert(@offsetOf(v620.UvmUnregisterChannelParams, "rm_status") == 0x8);
    std.debug.assert(@sizeOf(v620.UvmFreeParams) == 16);
    std.debug.assert(@offsetOf(v620.UvmFreeParams, "rm_status") == 0x8);

    std.debug.assert(@sizeOf(Nv2080CtrlFbInfo) == 8);
    std.debug.assert(@sizeOf(Nv2080CtrlFbGetInfoV2Params) == 1028);
    std.debug.assert(@offsetOf(Nv2080CtrlFbGetInfoV2Params, "fb_info_list") == 4);
    std.debug.assert(@sizeOf(Nv2080CtrlPerfGetCurrentPstateParams) == 4);
    std.debug.assert(@sizeOf(Nv2080CtrlRusdGetSupportedFeaturesParams) == 4);
    std.debug.assert(@sizeOf(Nv2080CtrlThermalSystemInstruction) == 44);
    std.debug.assert(@sizeOf(Nv2080CtrlThermalSystemExecuteV2Params) == 1432);
    std.debug.assert(@sizeOf(Nv00deAllocParameters) == 8);
    std.debug.assert(@sizeOf(Nv00deCtrlRequestDataPollParams) == 8);
    std.debug.assert(@sizeOf(RusdClkViolationStatus) == 56);
    std.debug.assert(@sizeOf(RusdClkThrottleInfo) == 1880);
    std.debug.assert(@offsetOf(RusdClkThrottleInfo, "reason_mask") == 8);
    std.debug.assert(@offsetOf(RusdClkThrottleInfo, "violation") == 32);
    std.debug.assert(@offsetOf(RusdClkThrottleInfo, "global_violation") == 1824);
    std.debug.assert(@sizeOf(v580.Nv00deSharedData) == 2600);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "clk_public_domain_infos") == 72);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "clk_throttle_info") == 96);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "perf_current_pstate") == 2264);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "power_limit_gpu") == 2280);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "temperatures") == 2296);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "avg_power_usage") == 2416);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "inst_power_usage") == 2440);
    std.debug.assert(@offsetOf(v580.Nv00deSharedData, "power_policy_status") == 2464);
    std.debug.assert(@sizeOf(v580.Nv00deSharedDataV2) == 2608);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "clk_public_domain_infos") == 72);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "clk_throttle_info") == 96);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "perf_current_pstate") == 2264);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "power_limit_gpu") == 2280);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "temperatures") == 2296);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "avg_power_usage") == 2424);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "inst_power_usage") == 2448);
    std.debug.assert(@offsetOf(v580.Nv00deSharedDataV2, "power_policy_status") == 2472);
    std.debug.assert(@sizeOf(v620.Nv00deSharedData) == 3184);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "clk_public_domain_infos") == 72);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "clk_throttle_info") == 112);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "perf_current_pstate") == 2280);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "power_limit_gpu") == 2296);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "temperatures") == 2312);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "avg_power_usage") == 2472);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "inst_power_usage") == 2496);
    std.debug.assert(@offsetOf(v620.Nv00deSharedData, "power_policy_status") == 2520);
}
