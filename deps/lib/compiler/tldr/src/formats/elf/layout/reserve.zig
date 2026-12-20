const std = @import("std");

pub fn size(section_size: u64, alignment: u64, options: anytype) u64 {
    if (options.incremental_mode == .off or section_size == 0) {
        if (options.separate_code) return section_size;
        return alignForwardU64(section_size, alignment);
    }
    if (options.incremental_reserve_strategy == .bucket) {
        return bucketSize(section_size, alignment, options.incremental_reserve_quantum);
    }
    const proportional = (section_size * options.incremental_reserve_percent + 99) / 100;
    const slack = @max(alignment, proportional);
    return alignForwardU64(section_size + slack, alignment);
}

pub fn contribution(section_size: u64, alignment: u64, options: anytype) u64 {
    if (options.incremental_mode == .off) return section_size;
    return size(section_size, alignment, options);
}

pub fn bucketSize(section_size: u64, alignment: u64, quantum: u64) u64 {
    if (section_size == 0) return 0;
    const min_align = @max(alignment, 1);
    const floor = @max(section_size, @max(quantum, min_align));
    const bucket = std.math.ceilPowerOfTwo(u64, floor) catch alignForwardU64(floor, min_align);
    return alignForwardU64(bucket, min_align);
}

fn alignForwardU64(value: u64, alignment: u64) u64 {
    if (alignment == 0) return value;
    const mask = alignment - 1;
    return (value + mask) & ~mask;
}
