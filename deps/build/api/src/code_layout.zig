const std = @import("std");

pub const option = "code-layout-pad";
pub const order_option = "code-layout-order";
pub const section = ".layout_pad";
pub const maximum_pad_bytes: u32 = 1 << 20;
pub const groups = [_][]const u8{
    "[0-2]", "[3-4]", "[5-7]", "[8-9]", "[a-e]", "[f-m]", "[n-s]", "[t-z]",
};
pub const order_count: u32 = 40320;

pub const Layout = struct {
    pad_bytes: ?u32 = null,
    order: ?u32 = null,

    pub fn controlled(self: Layout) bool {
        return self.pad_bytes != null or self.order != null;
    }
};

pub fn configured(b: *std.Build) Layout {
    return .{
        .pad_bytes = scalar(
            b,
            option,
            "Bytes of padding linked before .text in executables, to sample " ++
                "code layouts for timing experiments (default: no layout control)",
        ),
        .order = scalar(
            b,
            order_option,
            "Link the functions of executables in this numbered permutation " ++
                "of eight groups keyed by the last byte of each function's " ++
                "section name, 0-40319 (default: the linker's input order)",
        ),
    };
}

fn scalar(b: *std.Build, name: []const u8, description: []const u8) ?u32 {
    if (b.available_options_map.contains(name)) {
        const input = b.user_input_options.get(name) orelse return null;
        return switch (input) {
            .scalar => |value| std.fmt.parseInt(u32, value, 10) catch null,
            else => null,
        };
    }
    return b.option(u32, name, description);
}

pub fn apply(
    b: *std.Build,
    layout: Layout,
    compile: *std.Build.Step.Compile,
) void {
    if (!layout.controlled()) return;
    if (layout.pad_bytes) |pad_bytes| {
        if (pad_bytes > maximum_pad_bytes) {
            std.debug.panic(
                "-D{s}={d} exceeds the {d} byte bound",
                .{ option, pad_bytes, maximum_pad_bytes },
            );
        }
    }
    if (layout.order) |order| {
        if (order >= order_count) {
            std.debug.panic(
                "-D{s}={d} names no permutation: there are {d}",
                .{ order_option, order, order_count },
            );
        }
    }
    if (!controls(compile)) return;
    const files = b.addWriteFiles();
    const pad_bytes = layout.pad_bytes orelse 0;
    compile.setLinkerScript(files.add(
        if (layout.order) |order|
            b.fmt("code-layout-pad-{d}-order-{d}.ld", .{ pad_bytes, order })
        else
            b.fmt("code-layout-pad-{d}.ld", .{pad_bytes}),
        script(b.graph.arena, layout),
    ));
    if (layout.order != null) compile.link_function_sections = true;
}

pub fn controls(compile: *const std.Build.Step.Compile) bool {
    if (compile.kind != .exe and compile.kind != .@"test") return false;
    if (compile.generated_bin == .none) return false;
    if (compile.linker_script != null) return false;
    const resolved = compile.root_module.resolved_target orelse return false;
    return resolved.result.ofmt == .elf;
}

pub fn permutation(order: u32) [groups.len]u8 {
    std.debug.assert(order < order_count);
    var remaining: [groups.len]u8 = undefined;
    for (&remaining, 0..) |*slot, index| slot.* = @intCast(index);
    var result: [groups.len]u8 = undefined;
    var radix: u32 = order_count;
    var rest = order;
    for (&result, 0..) |*slot, index| {
        const left = groups.len - index;
        radix /= @intCast(left);
        const chosen = rest / radix;
        rest %= radix;
        slot.* = remaining[chosen];
        std.mem.copyForwards(
            u8,
            remaining[chosen .. left - 1],
            remaining[chosen + 1 .. left],
        );
    }
    return result;
}

pub fn script(allocator: std.mem.Allocator, layout: Layout) []const u8 {
    var out: std.Io.Writer.Allocating = .init(allocator);
    write(&out.writer, layout) catch @panic("OOM");
    return out.toOwnedSlice() catch @panic("OOM");
}

fn write(out: *std.Io.Writer, layout: Layout) !void {
    try out.print(
        "SECTIONS {{ {s} : {{ . += {d}; }} }} INSERT BEFORE .text;\n",
        .{ section, layout.pad_bytes orelse 0 },
    );
    const order = layout.order orelse return;
    try out.writeAll("SECTIONS { .text : {");
    for (permutation(order)) |group| {
        try out.print(" *(.text.*{s})", .{groups[group]});
    }
    try out.print(" *(.text .text.*) }} }} INSERT AFTER {s};\n", .{section});
}
