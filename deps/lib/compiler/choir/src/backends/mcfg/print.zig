const std = @import("std");
const function = @import("function.zig");
const alloc_mod = @import("alloc.zig");

const Function = function.Function;
const Target = function.Target;
const Location = function.Location;
const Allocation = alloc_mod.Allocation;
const Writer = std.Io.Writer;

pub fn location(w: *Writer, target: *const Target, loc: Location) Writer.Error!void {
    switch (loc) {
        .reg => |r| try w.print("{s}{d}", .{ target.classes[r.class].name[0..1], r.index }),
        .slot => |k| try w.print("s{d}", .{k}),
    }
}

fn source(w: *Writer, target: *const Target, src: alloc_mod.Source) Writer.Error!void {
    switch (src) {
        .reg => |r| try location(w, target, .{ .reg = r }),
        .slot => |k| try location(w, target, .{ .slot = k }),
        .remat => |inst| try w.print("remat(i{d})", .{inst}),
    }
}

fn moveList(w: *Writer, target: *const Target, list: []const alloc_mod.Move) Writer.Error!void {
    for (list) |move| {
        try w.writeAll("    move ");
        try location(w, target, move.dst);
        try w.writeAll(" <- ");
        try source(w, target, move.src);
        try w.writeAll("\n");
    }
}

pub fn function_(
    w: *Writer,
    f: *const Function,
    target: *const Target,
    opcode_names: []const []const u8,
    a: ?*const Allocation,
) Writer.Error!void {
    for (f.blocks, 0..) |block, b| {
        try w.print("block b{d}(", .{b});
        for (f.blockParams(@intCast(b)), 0..) |p, k| {
            if (k != 0) try w.writeAll(", ");
            try w.print("v{d}", .{p});
        }
        try w.print(") depth={d} preds=", .{f.loop_depth[b]});
        for (f.blockPreds(@intCast(b))) |p| try w.print("b{d} ", .{p});
        try w.writeAll("\n");
        if (a) |alloc| {
            for (alloc.entryFacts(@intCast(b))) |fact| {
                try w.print("  entry v{d} @ ", .{fact.vreg});
                try location(w, target, fact.loc);
                try w.writeAll("\n");
            }
        }
        for (block.insts.start..block.insts.end()) |inst| {
            if (a) |alloc| try moveList(w, target, alloc.gapMoves(@intCast(inst)));
            const data = f.insts[inst];
            const name = if (data.opcode < opcode_names.len) opcode_names[data.opcode] else "?";
            try w.print("  i{d}: {s}", .{ inst, name });
            if (data.imm != 0) try w.print(" #{d}", .{data.imm});
            for (data.operands.start..data.operands.end()) |at| {
                const operand = f.operands[at];
                try w.print(" {s}v{d}", .{ if (operand.kind == .def) "=" else "", operand.vreg });
                switch (operand.constraint) {
                    .fixed => |index| try w.print("!{d}", .{index}),
                    .tied => |index| try w.print("^{d}", .{index}),
                    .any => try w.writeAll("?"),
                    .reg => {},
                }
                if (operand.pos == .late and operand.kind == .use) try w.writeAll("'");
                if (operand.pos == .early and operand.kind == .def) try w.writeAll("'");
                if (a) |alloc| {
                    if (alloc.isElided(@intCast(inst))) {
                        try w.writeAll(" (elided)");
                    } else {
                        try w.writeAll("@");
                        try location(w, target, alloc.operand_locs[at]);
                    }
                }
            }
            if (data.clobbers.len != 0) try w.print(" clobbers={d}", .{data.clobbers.len});
            try w.writeAll("\n");
        }
        for (f.blockSuccs(@intCast(b)), block.succs.start..) |edge, edge_index| {
            try w.print("  -> b{d}(", .{edge.target});
            for (f.edgeArgs(edge), 0..) |arg, k| {
                if (k != 0) try w.writeAll(", ");
                try w.print("v{d}", .{arg});
            }
            try w.print(") e{d}\n", .{edge_index});
            if (a) |alloc| try moveList(w, target, alloc.edgeMoves(@intCast(edge_index)));
        }
    }
}
