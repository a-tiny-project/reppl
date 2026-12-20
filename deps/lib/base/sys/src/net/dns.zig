const std = @import("std");

const assert = std.debug.assert;

pub const bytes_max: usize = 255;
pub const label_bytes_max: usize = 63;
pub const header_bytes: usize = 12;
pub const string_bytes_max: usize = 255;
pub const record_min_bytes: usize = 11;

pub const type_a: u16 = 1;
pub const type_cname: u16 = 5;
pub const type_ptr: u16 = 12;
pub const type_txt: u16 = 16;
pub const type_aaaa: u16 = 28;
pub const type_any: u16 = 255;

pub const class_in: u16 = 1;
pub const class_any: u16 = 255;
pub const class_top: u16 = 0x8000;

pub const flag_response: u16 = 0x8000;
pub const flag_authoritative: u16 = 0x0400;
pub const flag_truncated: u16 = 0x0200;
pub const flag_recursion_desired: u16 = 0x0100;
pub const flag_reserved: u16 = 0x0040;
pub const opcode_mask: u16 = 0x7800;
pub const rcode_mask: u16 = 0x000f;

pub const NameError = error{
    LabelEmpty,
    LabelTooLong,
    NameTooLong,
};

pub const ReadError = error{
    InvalidName,
    Truncated,
};

pub const DecodeError = ReadError;
pub const EncodeError = error{OutputTooSmall};
pub const TextError = error{ InvalidText, OutputTooSmall };

pub const Name = struct {
    bytes: [bytes_max]u8,
    len: u8,

    pub const root: Name = .{ .bytes = @splat(0), .len = 1 };

    pub fn fromLabels(labels: []const []const u8) NameError!Name {
        var result: Name = .{ .bytes = @splat(0), .len = 0 };
        for (labels) |label| try result.append(label);
        result.len += 1;
        return result;
    }

    pub fn wire(self: *const Name) []const u8 {
        assert(self.len > 0);
        return self.bytes[0..self.len];
    }

    pub fn eql(self: *const Name, other: *const Name) bool {
        return std.ascii.eqlIgnoreCase(self.wire(), other.wire());
    }

    pub fn eqlWire(self: *const Name, other: []const u8) bool {
        return std.ascii.eqlIgnoreCase(self.wire(), other);
    }

    pub fn formatText(self: *const Name, buffer: []u8) EncodeError![]const u8 {
        var rest = self.wire();
        var len: usize = 0;
        while (rest.len != 0 and rest[0] != 0) {
            const label = rest[1..][0..rest[0]];
            const separator: usize = @intFromBool(len != 0);
            if (len + separator + label.len > buffer.len) return error.OutputTooSmall;
            if (len != 0) buffer[len] = '.';
            @memcpy(buffer[len + separator ..][0..label.len], label);
            len += separator + label.len;
            rest = rest[1 + label.len ..];
        }
        return buffer[0..len];
    }

    pub fn append(self: *Name, label: []const u8) NameError!void {
        if (label.len == 0) return error.LabelEmpty;
        if (label.len > label_bytes_max) return error.LabelTooLong;
        const start: usize = self.len;
        if (start + 1 + label.len + 1 > bytes_max) return error.NameTooLong;
        self.bytes[start] = @intCast(label.len);
        @memcpy(self.bytes[start + 1 ..][0..label.len], label);
        self.len = @intCast(start + 1 + label.len);
    }
};

pub const Read = struct {
    name: Name,
    end: usize,
};

pub fn readName(message: []const u8, offset: usize) ReadError!Read {
    return readNameWithFloor(message, offset, 0);
}

pub fn readNameWithFloor(message: []const u8, offset: usize, min_target: usize) ReadError!Read {
    var result: Name = .{ .bytes = @splat(0), .len = 0 };
    var cursor = offset;
    var end: ?usize = null;
    var ceiling = offset;
    for (0..bytes_max) |_| {
        if (cursor >= message.len) return error.Truncated;
        const length = message[cursor];
        switch (length >> 6) {
            0 => {
                if (length == 0) {
                    result.len += 1;
                    return .{ .name = result, .end = end orelse cursor + 1 };
                }
                const label_end = cursor + 1 + length;
                if (label_end > message.len) return error.Truncated;
                result.append(message[cursor + 1 .. label_end]) catch return error.InvalidName;
                cursor = label_end;
            },
            3 => {
                if (cursor + 2 > message.len) return error.Truncated;
                const target = (@as(usize, length & 0x3f) << 8) | message[cursor + 1];
                if (target < min_target or target >= ceiling or target >= message.len) {
                    return error.InvalidName;
                }
                if (end == null) end = cursor + 2;
                ceiling = target;
                cursor = target;
            },
            else => return error.InvalidName,
        }
    }
    return error.InvalidName;
}

pub const Header = struct {
    id: u16 = 0,
    flags: u16 = 0,
    questions: u16 = 0,
    answers: u16 = 0,
    authorities: u16 = 0,
    additionals: u16 = 0,

    pub fn isResponse(self: Header) bool {
        return self.flags & flag_response != 0;
    }

    pub fn isTruncated(self: Header) bool {
        return self.flags & flag_truncated != 0;
    }

    pub fn rcode(self: Header) u4 {
        return @truncate(self.flags & rcode_mask);
    }

    pub fn standard(self: Header) bool {
        return self.flags & (opcode_mask | rcode_mask) == 0;
    }
};

pub const Question = struct {
    name: Name,
    kind: u16,
    class: u16,
    top: bool = false,

    pub fn rawClass(self: *const Question) u16 {
        return withTop(self.class, self.top);
    }

    pub fn asks(self: *const Question, name: *const Name, kind: u16) bool {
        if (self.kind != kind and self.kind != type_any) return false;
        if (self.class != class_in and self.class != class_any) return false;
        return self.name.eql(name);
    }
};

pub const Resource = struct {
    name: Name,
    kind: u16,
    class: u16,
    top: bool = false,
    ttl_s: u32,
    data: []const u8,

    pub fn rawClass(self: *const Resource) u16 {
        return withTop(self.class, self.top);
    }
};

pub const Reader = struct {
    message: []const u8,
    offset: usize = header_bytes,
    pointer_floor: usize = header_bytes,

    pub fn init(message: []const u8) DecodeError!struct { Header, Reader } {
        return initWithFloor(message, header_bytes);
    }

    pub fn initWithFloor(message: []const u8, pointer_floor: usize) DecodeError!struct { Header, Reader } {
        if (message.len < header_bytes) return error.Truncated;
        const header: Header = .{
            .id = std.mem.readInt(u16, message[0..2], .big),
            .flags = std.mem.readInt(u16, message[2..4], .big),
            .questions = std.mem.readInt(u16, message[4..6], .big),
            .answers = std.mem.readInt(u16, message[6..8], .big),
            .authorities = std.mem.readInt(u16, message[8..10], .big),
            .additionals = std.mem.readInt(u16, message[10..12], .big),
        };
        return .{ header, .{ .message = message, .pointer_floor = pointer_floor } };
    }

    pub fn question(self: *Reader) DecodeError!Question {
        const found = try readNameWithFloor(self.message, self.offset, self.pointer_floor);
        const fixed = try self.take(found.end, 4);
        const class = std.mem.readInt(u16, fixed[2..4], .big);
        return .{
            .name = found.name,
            .kind = std.mem.readInt(u16, fixed[0..2], .big),
            .class = class & ~class_top,
            .top = class & class_top != 0,
        };
    }

    pub fn resource(self: *Reader) DecodeError!Resource {
        const found = try readNameWithFloor(self.message, self.offset, self.pointer_floor);
        const fixed = try self.take(found.end, 10);
        const class = std.mem.readInt(u16, fixed[2..4], .big);
        const length = std.mem.readInt(u16, fixed[8..10], .big);
        const data = try self.take(self.offset, length);
        return .{
            .name = found.name,
            .kind = std.mem.readInt(u16, fixed[0..2], .big),
            .class = class & ~class_top,
            .top = class & class_top != 0,
            .ttl_s = std.mem.readInt(u32, fixed[4..8], .big),
            .data = data,
        };
    }

    fn take(self: *Reader, start: usize, length: usize) DecodeError![]const u8 {
        if (start > self.message.len) return error.Truncated;
        if (self.message.len - start < length) return error.Truncated;
        self.offset = start + length;
        return self.message[start..self.offset];
    }
};

pub const Owner = union(enum) {
    name: *const Name,
    pointer: u16,
};

pub const Writer = struct {
    output: []u8,
    end: usize = 0,

    pub fn header(self: *Writer, value: Header) EncodeError!void {
        const fixed = try self.reserve(header_bytes);
        std.mem.writeInt(u16, fixed[0..2], value.id, .big);
        std.mem.writeInt(u16, fixed[2..4], value.flags, .big);
        std.mem.writeInt(u16, fixed[4..6], value.questions, .big);
        std.mem.writeInt(u16, fixed[6..8], value.answers, .big);
        std.mem.writeInt(u16, fixed[8..10], value.authorities, .big);
        std.mem.writeInt(u16, fixed[10..12], value.additionals, .big);
    }

    pub fn question(self: *Writer, value: *const Question) EncodeError!void {
        const wire = value.name.wire();
        @memcpy(try self.reserve(wire.len), wire);
        const fixed = try self.reserve(4);
        std.mem.writeInt(u16, fixed[0..2], value.kind, .big);
        std.mem.writeInt(u16, fixed[2..4], withTop(value.class, value.top), .big);
    }

    pub fn text(
        self: *Writer,
        owner: Owner,
        class: u16,
        top: bool,
        ttl_s: u32,
        value: []const u8,
    ) EncodeError!void {
        switch (owner) {
            .name => |name| {
                const wire = name.wire();
                @memcpy(try self.reserve(wire.len), wire);
            },
            .pointer => |target| {
                assert(target < 0x4000);
                std.mem.writeInt(u16, (try self.reserve(2))[0..2], 0xc000 | target, .big);
            },
        }
        const data_bytes = textDataBytes(value.len);
        assert(data_bytes <= std.math.maxInt(u16));
        const fixed = try self.reserve(10);
        std.mem.writeInt(u16, fixed[0..2], type_txt, .big);
        std.mem.writeInt(u16, fixed[2..4], withTop(class, top), .big);
        std.mem.writeInt(u32, fixed[4..8], ttl_s, .big);
        std.mem.writeInt(u16, fixed[8..10], @intCast(data_bytes), .big);
        const data = try self.reserve(data_bytes);
        var written: usize = 0;
        var rest = value;
        while (true) {
            const piece = rest[0..@min(rest.len, string_bytes_max)];
            data[written] = @intCast(piece.len);
            @memcpy(data[written + 1 ..][0..piece.len], piece);
            written += 1 + piece.len;
            rest = rest[piece.len..];
            if (rest.len == 0) break;
        }
        assert(written == data_bytes);
    }

    pub fn bytes(self: *const Writer) []const u8 {
        return self.output[0..self.end];
    }

    fn reserve(self: *Writer, length: usize) EncodeError![]u8 {
        if (self.output.len - self.end < length) return error.OutputTooSmall;
        const start = self.end;
        self.end += length;
        return self.output[start..self.end];
    }
};

pub fn textDataBytes(text_bytes: usize) usize {
    const strings = @max(1, (text_bytes + string_bytes_max - 1) / string_bytes_max);
    return text_bytes + strings;
}

pub fn readText(data: []const u8, output: []u8) TextError![]const u8 {
    if (data.len == 0) return error.InvalidText;
    var offset: usize = 0;
    var written: usize = 0;
    while (offset < data.len) {
        const length: usize = data[offset];
        if (data.len - offset - 1 < length) return error.InvalidText;
        if (output.len - written < length) return error.OutputTooSmall;
        @memcpy(output[written..][0..length], data[offset + 1 ..][0..length]);
        written += length;
        offset += 1 + length;
    }
    return output[0..written];
}

pub fn textDataEql(data: []const u8, text: []const u8) bool {
    if (data.len == 0) return false;
    var offset: usize = 0;
    var matched: usize = 0;
    while (offset < data.len) {
        const length: usize = data[offset];
        if (data.len - offset - 1 < length) return false;
        if (text.len - matched < length) return false;
        if (!std.mem.eql(u8, data[offset + 1 ..][0..length], text[matched..][0..length])) {
            return false;
        }
        matched += length;
        offset += 1 + length;
    }
    return matched == text.len;
}

fn withTop(class: u16, top: bool) u16 {
    assert(class & class_top == 0);
    return if (top) class | class_top else class;
}
