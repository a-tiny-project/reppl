const std = @import("std");

pub const Surface = struct {
    press: bool,
    research: bool,
    stardust: bool,
    chic: bool,
    complete: bool,
};

pub fn detect(b: *std.Build, repo_relative: []const u8) Surface {
    const complete = exists(b, repo_relative, "lib/tools/release");
    return .{
        .press = exists(b, repo_relative, "press/tools"),
        .research = exists(b, repo_relative, "lib/research/reppl"),
        .stardust = exists(b, repo_relative, "lib/tools/stardust"),
        .chic = exists(b, repo_relative, "lib/syndicate/host"),
        .complete = complete,
    };
}

pub fn resolve(b: *std.Build, repo_relative: []const u8) Surface {
    const detected = detect(b, repo_relative);
    return .{
        .press = b.option(bool, "surface-press", "Enable Press-backed surfaces") orelse detected.press,
        .research = b.option(bool, "surface-research", "Enable research surfaces") orelse detected.research,
        .stardust = b.option(bool, "surface-stardust", "Enable Stardust tool surfaces") orelse detected.stardust,
        .chic = b.option(bool, "surface-chic", "Enable Chic surfaces") orelse detected.chic,
        .complete = b.option(bool, "surface-complete", "Enable complete monorepo scope") orelse detected.complete,
    };
}

pub fn moduleFrom(b: *std.Build, s: Surface) *std.Build.Module {
    const opts = b.addOptions();
    opts.addOption(bool, "press", s.press);
    opts.addOption(bool, "research", s.research);
    opts.addOption(bool, "stardust", s.stardust);
    opts.addOption(bool, "chic", s.chic);
    opts.addOption(bool, "complete", s.complete);
    return opts.createModule();
}

fn exists(b: *std.Build, repo_relative: []const u8, path: []const u8) bool {
    const sub_path = if (std.mem.eql(u8, repo_relative, "."))
        path
    else
        b.fmt("{s}/{s}", .{ repo_relative, path });
    const full = b.root.joinString(b.allocator, sub_path) catch @panic("OOM");
    std.Io.Dir.cwd().access(b.graph.io, full, .{}) catch return false;
    return true;
}
