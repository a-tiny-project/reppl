const std = @import("std");
const cursor = @import("cursor");
const model = @import("model.zig");

const Error = model.Error;

pub const pe_absptr: u8 = 0x00;
pub const pe_uleb128: u8 = 0x01;
pub const pe_udata2: u8 = 0x02;
pub const pe_udata4: u8 = 0x03;
pub const pe_udata8: u8 = 0x04;
pub const pe_sleb128: u8 = 0x09;
pub const pe_sdata2: u8 = 0x0a;
pub const pe_sdata4: u8 = 0x0b;
pub const pe_sdata8: u8 = 0x0c;
pub const pe_pcrel: u8 = 0x10;
pub const pe_datarel: u8 = 0x30;
pub const pe_indirect: u8 = 0x80;
pub const pe_omit: u8 = 0xff;
pub const pe_pcrel_sdata4: u8 = pe_pcrel | pe_sdata4;

pub const RecordKind = enum {
    terminator,
    cie,
    fde,
};

pub const Record = struct {
    offset: usize,
    size: usize,
    kind: RecordKind,
    cie_pointer: u32 = 0,
    payload: []const u8 = &.{},

    pub const Kind: type = RecordKind;

    pub fn end(self: Record) usize {
        return self.offset + self.size;
    }

    pub fn initialLocationOffset(self: Record) usize {
        return self.offset + 8;
    }

    pub fn cieOffset(self: Record) Error!usize {
        if (self.kind != .fde) return error.BadEhFrame;
        const pointer_offset = self.offset + 4;
        if (self.cie_pointer == 0 or self.cie_pointer > pointer_offset) {
            return error.BadEhFrame;
        }
        return pointer_offset - self.cie_pointer;
    }
};

pub const Cursor = struct {
    bytes: []const u8,
    offset: usize = 0,

    pub fn init(bytes: []const u8) Cursor {
        return .{ .bytes = bytes, .offset = 0 };
    }

    pub fn next(self: *Cursor) Error!?Record {
        const record = (try readRecord(self.bytes, self.offset)) orelse return null;
        self.offset = record.end();
        return record;
    }
};

pub const Cie = struct {
    version: u8,
    augmentation: []const u8,
    code_alignment_factor: u64,
    data_alignment_factor: i64,
    return_address_register: u64,
    has_augmentation_data: bool,
    fde_pointer_encoding: u8,
    lsda_encoding: ?u8,
    personality_encoding: ?u8,
    is_signal_frame: bool,
    instructions: []const u8,
};

pub const Fde = struct {
    cie_offset: usize,
    initial_location_offset: usize,
    initial_location: u64,
    address_range: u64,
    augmentation_data: []const u8,
    instructions: []const u8,
};

pub fn readRecord(bytes: []const u8, offset: usize) Error!?Record {
    if (offset >= bytes.len) return null;
    if (bytes.len - offset < 4) return error.BadEhFrame;
    const length = std.mem.readInt(u32, bytes[offset..][0..4], .little);
    if (length == 0) {
        return .{
            .offset = offset,
            .size = 4,
            .kind = .terminator,
        };
    }
    if (length == std.math.maxInt(u32)) return error.UnsupportedEhEncoding;
    const length_usize = std.math.cast(usize, length) orelse return error.BadEhFrame;
    const size = std.math.add(usize, length_usize, 4) catch return error.BadEhFrame;
    if (size > bytes.len - offset) return error.BadEhFrame;
    if (length_usize < 4) return error.BadEhFrame;
    const id = std.mem.readInt(u32, bytes[offset + 4 ..][0..4], .little);
    return .{
        .offset = offset,
        .size = size,
        .kind = if (id == 0) .cie else .fde,
        .cie_pointer = id,
        .payload = bytes[offset + 8 .. offset + size],
    };
}

pub fn readUleb128(reader: *cursor.Read) Error!u64 {
    var result: u64 = 0;
    var shift: u6 = 0;
    var count: u8 = 0;
    while (count < 10) : (count += 1) {
        const byte = reader.byte() catch return error.BadEhFrame;
        const low: u64 = byte & 0x7f;
        if (count == 9 and (byte & 0xfe) != 0) return error.BadEhFrame;
        result |= low << shift;
        if ((byte & 0x80) == 0) return result;
        shift += 7;
    }
    return error.BadEhFrame;
}

pub fn readSleb128(reader: *cursor.Read) Error!i64 {
    var result: u64 = 0;
    var shift: u7 = 0;
    var count: u8 = 0;
    while (count < 10) : (count += 1) {
        const byte = reader.byte() catch return error.BadEhFrame;
        const low: u64 = byte & 0x7f;
        if (count == 9) {
            if ((byte & 0x80) != 0) return error.BadEhFrame;
            if (byte != 0x00 and byte != 0x7f) return error.BadEhFrame;
        }
        if (shift < 64) {
            result |= low << @intCast(shift);
        }
        shift += 7;
        if ((byte & 0x80) == 0) {
            if (shift < 64 and (byte & 0x40) != 0) {
                result |= (~@as(u64, 0)) << @intCast(shift);
            }
            return @bitCast(result);
        }
    }
    return error.BadEhFrame;
}

pub fn parseCie(record: Record) Error!Cie {
    if (record.kind != .cie) return error.BadEhFrame;
    var reader = cursor.Read.init(record.payload);
    const version = reader.byte() catch return error.BadEhFrame;
    if (version != 1 and version != 3) return error.UnsupportedEhEncoding;
    const augmentation = reader.cString() catch return error.BadEhFrame;
    const code_alignment = try readUleb128(&reader);
    const data_alignment = try readSleb128(&reader);
    const return_register = if (version == 1)
        @as(u64, reader.byte() catch return error.BadEhFrame)
    else
        try readUleb128(&reader);

    var has_aug_data = false;
    var fde_encoding: u8 = pe_absptr;
    var lsda_encoding: ?u8 = null;
    var personality_encoding: ?u8 = null;
    var is_signal_frame = false;

    if (augmentation.len > 0) {
        if (augmentation[0] != 'z') return error.UnsupportedEhEncoding;
        has_aug_data = true;
        const aug_len_u64 = try readUleb128(&reader);
        const aug_len = std.math.cast(usize, aug_len_u64) orelse return error.BadEhFrame;
        var aug_reader = reader.slice(aug_len) catch return error.BadEhFrame;
        for (augmentation[1..]) |tag| {
            switch (tag) {
                'R' => fde_encoding = aug_reader.byte() catch return error.BadEhFrame,
                'L' => lsda_encoding = aug_reader.byte() catch return error.BadEhFrame,
                'P' => {
                    const enc = aug_reader.byte() catch return error.BadEhFrame;
                    personality_encoding = enc;
                    try skipEncodedPointer(&aug_reader, enc);
                },
                'S' => is_signal_frame = true,
                else => return error.UnsupportedEhEncoding,
            }
        }
    }

    return .{
        .version = version,
        .augmentation = augmentation,
        .code_alignment_factor = code_alignment,
        .data_alignment_factor = data_alignment,
        .return_address_register = return_register,
        .has_augmentation_data = has_aug_data,
        .fde_pointer_encoding = fde_encoding,
        .lsda_encoding = lsda_encoding,
        .personality_encoding = personality_encoding,
        .is_signal_frame = is_signal_frame,
        .instructions = reader.rest(),
    };
}

pub fn parseFde(bytes: []const u8, record: Record, section_address: u64) Error!Fde {
    const cie_offset = try record.cieOffset();
    const cie_record = (try readRecord(bytes, cie_offset)) orelse return error.BadEhFrame;
    if (cie_record.kind != .cie) return error.BadEhFrame;
    const cie = try parseCie(cie_record);

    var reader = cursor.Read.init(record.payload);
    const loc_offset = record.initialLocationOffset();
    const loc_address = std.math.add(u64, section_address, loc_offset) catch {
        return error.BadEhFrame;
    };
    const initial_location = try readEncodedPointer(&reader, cie.fde_pointer_encoding, loc_address);
    const range_encoding = cie.fde_pointer_encoding & 0x0f;
    const address_range = try readEncodedRange(&reader, range_encoding);

    var augmentation_data: []const u8 = &.{};
    if (cie.has_augmentation_data) {
        const aug_len_u64 = try readUleb128(&reader);
        const aug_len = std.math.cast(usize, aug_len_u64) orelse return error.BadEhFrame;
        augmentation_data = reader.take(aug_len) catch return error.BadEhFrame;
    }

    return .{
        .cie_offset = cie_offset,
        .initial_location_offset = loc_offset,
        .initial_location = initial_location,
        .address_range = address_range,
        .augmentation_data = augmentation_data,
        .instructions = reader.rest(),
    };
}

fn skipEncodedPointer(reader: *cursor.Read, encoding: u8) Error!void {
    if (encoding == pe_omit) return;
    switch (encoding & 0x0f) {
        pe_absptr, pe_udata8, pe_sdata8 => reader.skip(8) catch return error.BadEhFrame,
        pe_udata4, pe_sdata4 => reader.skip(4) catch return error.BadEhFrame,
        pe_udata2, pe_sdata2 => reader.skip(2) catch return error.BadEhFrame,
        pe_uleb128 => _ = try readUleb128(reader),
        pe_sleb128 => _ = try readSleb128(reader),
        else => return error.UnsupportedEhEncoding,
    }
}

fn readEncodedPointer(reader: *cursor.Read, encoding: u8, pc_address: u64) Error!u64 {
    if (encoding == pe_omit or (encoding & pe_indirect) != 0) {
        return error.UnsupportedEhEncoding;
    }
    const base_kind = encoding & 0x70;
    const base: u64 = switch (base_kind) {
        0x00 => 0,
        pe_pcrel => pc_address,
        else => return error.UnsupportedEhEncoding,
    };
    return switch (encoding & 0x0f) {
        pe_absptr, pe_udata8 => addUnsigned(
            base,
            reader.intLittle(u64) catch return error.BadEhFrame,
        ),
        pe_udata4 => addUnsigned(base, reader.intLittle(u32) catch return error.BadEhFrame),
        pe_udata2 => addUnsigned(base, reader.intLittle(u16) catch return error.BadEhFrame),
        pe_sdata4 => addSigned(base, reader.intLittle(i32) catch return error.BadEhFrame),
        pe_sdata8 => addSigned(base, reader.intLittle(i64) catch return error.BadEhFrame),
        pe_sdata2 => addSigned(base, reader.intLittle(i16) catch return error.BadEhFrame),
        else => error.UnsupportedEhEncoding,
    };
}

fn readEncodedRange(reader: *cursor.Read, format: u8) Error!u64 {
    return switch (format) {
        pe_absptr, pe_udata8, pe_sdata8 => reader.intLittle(u64) catch return error.BadEhFrame,
        pe_udata4, pe_sdata4 => reader.intLittle(u32) catch return error.BadEhFrame,
        pe_udata2, pe_sdata2 => reader.intLittle(u16) catch return error.BadEhFrame,
        else => error.UnsupportedEhEncoding,
    };
}

fn addUnsigned(base: u64, delta: u64) Error!u64 {
    return std.math.add(u64, base, delta) catch error.BadEhFrame;
}

fn addSigned(base: u64, delta: i64) Error!u64 {
    if (delta >= 0) {
        return std.math.add(u64, base, @intCast(delta)) catch error.BadEhFrame;
    }
    const magnitude: u64 = @intCast(-@as(i128, delta));
    return std.math.sub(u64, base, magnitude) catch error.BadEhFrame;
}
