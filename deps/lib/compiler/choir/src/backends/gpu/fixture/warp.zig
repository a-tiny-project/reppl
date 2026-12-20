const std = @import("std");

pub fn warpKernel(comptime elem: []const u8, comptime warp: WarpOp) []const u8 {
    const memref = "!memref<?,arith." ++ elem ++ ",device>";
    return
    \\builtin.module() {
    \\  ^bb0:
    \\    func.func() {
    \\        input_count = 2:i64,
    \\        input_types = [
    ++ memref ++ ", " ++ memref ++
        \\],
        \\        input_types_text = "
    ++ memref ++ "," ++ memref ++
        \\",
        \\        kernel = #attr<func.kernel>,
        \\        sym_name = #attr<func.sym_name>("test_warp")
        \\      } {
        \\      ^bb0(%0:
    ++ " " ++ memref ++ ", %1: " ++ memref ++
        \\):
        \\        %2 = gpu.global_idx() {dim = #attr<gpu.dim>("x")} : !arith.index
        \\        %3 = memref.load(%1, %2) : !arith.
    ++ elem ++
        \\
        \\        %4 = arith.constant() properties(-1:i64) : !arith.i32
        \\        %5 =
    ++ " " ++ printed(warp, " : !arith." ++ elem) ++ " : !arith." ++ elem ++
        \\
        \\        memref.store(%5, %0, %2)
        \\        func.return()
        \\    }
        \\}
        \\
    ;
}

pub const WarpOp = struct {
    call: []const u8,
    entries: []const []const u8,
};

const line_limit = 80;

fn printed(comptime op: WarpOp, comptime suffix: []const u8) []const u8 {
    comptime var inline_text: []const u8 = op.call ++ " {";
    comptime var wrapped: []const u8 = op.call ++ " {";
    inline for (op.entries, 0..) |entry, index| {
        const last = index + 1 == op.entries.len;
        inline_text = inline_text ++ entry ++ (if (last) "}" else ", ");
        wrapped = wrapped ++ "\n            " ++ entry ++ (if (last) "\n          }" else ",");
    }
    const line = "        %5 = " ++ inline_text ++ suffix;
    return if (line.len <= line_limit) inline_text else wrapped;
}

pub fn reduceOp(comptime op: []const u8) WarpOp {
    return .{
        .call = "gpu.warp_reduce(%4, %3)",
        .entries = &.{"op = #attr<gpu.warp_op>(\"" ++ op ++ "\")"},
    };
}

pub fn scanOp(comptime op: []const u8, comptime inclusive: bool) WarpOp {
    return .{
        .call = "gpu.warp_scan(%4, %3)",
        .entries = &.{ "inclusive = " ++ (if (inclusive) "true" else "false"), "op = #attr<gpu.warp_op>(\"" ++ op ++ "\")" },
    };
}

pub fn unaryKernel(comptime elem: []const u8, comptime op: []const u8) []const u8 {
    const m = "!memref<?,arith." ++ elem ++ ",device>";
    return "builtin.module() {\n  ^bb0:\n    func.func() {\n        input_count = 2:i64,\n" ++
        "        input_types = [" ++ m ++ ", " ++ m ++ "],\n" ++
        "        input_types_text = \"" ++ m ++ "," ++ m ++ "\",\n" ++
        "        kernel = #attr<func.kernel>,\n        sym_name = #attr<func.sym_name>(\"test_warp\")\n      } {\n" ++
        "      ^bb0(%0: " ++ m ++ ", %1: " ++ m ++ "):\n" ++
        "        %2 = gpu.global_idx() {dim = #attr<gpu.dim>(\"x\")} : !arith.index\n" ++
        "        %3 = memref.load(%1, %2) : !arith." ++ elem ++ "\n" ++
        "        %4 = arith." ++ op ++ "(%3) : !arith." ++ elem ++ "\n" ++
        "        memref.store(%4, %0, %2)\n        func.return()\n    }\n}\n";
}

pub fn binaryKernel(comptime elem: []const u8, comptime op: []const u8) []const u8 {
    const m = "!memref<?,arith." ++ elem ++ ",device>";
    return "builtin.module() {\n  ^bb0:\n    func.func() {\n        input_count = 3:i64,\n" ++
        "        input_types = [" ++ m ++ ", " ++ m ++ ", " ++ m ++ "],\n" ++
        "        input_types_text = \"" ++ m ++ "," ++ m ++ "," ++ m ++ "\",\n" ++
        "        kernel = #attr<func.kernel>,\n        sym_name = " ++
        "#attr<func.sym_name>(\"test_warp\")\n      } {\n" ++
        "      ^bb0(%0: " ++ m ++ ", %1: " ++ m ++ ", %2: " ++ m ++ "):\n" ++
        "        %3 = gpu.global_idx() {dim = #attr<gpu.dim>(\"x\")} : !arith.index\n" ++
        "        %4 = memref.load(%1, %3) : !arith." ++ elem ++ "\n" ++
        "        %5 = memref.load(%2, %3) : !arith." ++ elem ++ "\n" ++
        "        %6 = arith." ++ op ++ "(%4, %5) : !arith." ++ elem ++ "\n" ++
        "        memref.store(%6, %0, %3)\n        func.return()\n    }\n}\n";
}

pub fn guardedKernel(comptime elem: []const u8, comptime op: []const u8) []const u8 {
    const m = "!memref<?,arith." ++ elem ++ ",device>";
    return "builtin.module() {\n  ^bb0:\n    func.func() {\n        input_count = 3:i64,\n" ++
        "        input_types = [" ++ m ++ ", " ++ m ++ ", " ++ m ++ "],\n" ++
        "        input_types_text = \"" ++ m ++ "," ++ m ++ "," ++ m ++ "\",\n" ++
        "        kernel = #attr<func.kernel>,\n        sym_name = " ++
        "#attr<func.sym_name>(\"test_warp\")\n      } {\n" ++
        "      ^bb0(%0: " ++ m ++ ", %1: " ++ m ++ ", %2: " ++ m ++ "):\n" ++
        "        %3 = gpu.global_idx() {dim = #attr<gpu.dim>(\"x\")} : !arith.index\n" ++
        "        %4 = memref.load(%1, %3) : !arith." ++ elem ++ "\n" ++
        "        %5 = memref.load(%2, %3) : !arith." ++ elem ++ "\n" ++
        guardedOperand(elem, op) ++
        "        %10 = arith." ++ op ++ "(%4, %9) : !arith." ++ elem ++ "\n" ++
        "        memref.store(%10, %0, %3)\n        func.return()\n    }\n}\n";
}

fn shiftWidth(comptime elem: []const u8) []const u8 {
    const widths = .{ .{ "i8", "8" }, .{ "u8", "8" }, .{ "i16", "16" }, .{ "u16", "16" }, .{ "i64", "64" }, .{ "u64", "64" } };
    inline for (widths) |entry| if (std.mem.eql(u8, elem, entry[0])) return entry[1];
    return "32";
}

fn guardedOperand(comptime elem: []const u8, comptime op: []const u8) []const u8 {
    const division = std.mem.eql(u8, op, "div") or std.mem.eql(u8, op, "rem");
    const scalar = " : !arith." ++ elem ++ "\n";
    return "        %6 = arith.constant() properties(" ++ (if (division) "0" else shiftWidth(elem)) ++ ":i64)" ++ scalar ++
        "        %7 = arith.constant() properties(" ++ (if (division) "1" else "0") ++ ":i64)" ++ scalar ++
        "        %8 = arith.cmp(%5, %6) {\n            predicate = #attr<arith.predicate>(\"" ++
        (if (division) "ne" else "ult") ++ "\")\n          } : !arith.bool\n" ++
        "        %9 = arith.select(%8, %5, %7)" ++ scalar;
}
