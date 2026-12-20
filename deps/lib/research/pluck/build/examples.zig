const std = @import("std");

pub fn add(b: *std.Build, executable: *std.Build.Step.Compile) *std.Build.Step {
    const step = b.step("test-examples", "Run shipped examples through the CLI");
    for (specifications()) |specification| {
        const run = b.addRunArtifact(executable);
        run.addArg("--json");
        run.addFileArg(b.path(specification.path));
        for (specification.output_matches) |output_match| {
            run.expectStdOutMatch(output_match);
        }
        step.dependOn(&run.step);
    }
    return step;
}

const Specification = struct {
    path: []const u8,
    output_matches: []const []const u8,
};

fn specifications() []const Specification {
    return &.{
        .{
            .path = "examples/burglary.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.0029934492413055437",
            },
        },
        .{
            .path = "examples/bst.pluck",
            .output_matches = &.{
                "\"status\":\"success\"",
            },
        },
        .{
            .path = "examples/cancer.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.011629999999999998",
            },
        },
        .{
            .path = "examples/diamond.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.9950123548119842",
            },
        },
        .{
            .path = "examples/factored.pluck",
            .output_matches = &.{
                "\"status\":\"success\"",
            },
        },
        .{
            .path = "examples/fig1.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.00000000015922011260829384",
                "\"value\":\"(Cons (g_) (Cons (o_) (Cons (a_) (Cons (t_) (Nil)))))\",\"probability\":0.961549268639745",
            },
        },
        .{
            .path = "examples/fig2.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.0625",
                "\"value\":\"2\",\"probability\":0.25",
                "\"value\":\"5\",\"probability\":0.25",
            },
        },
        .{
            .path = "examples/hmm.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.5",
                "\"value\":\"True\",\"probability\":0.6338472855889682",
            },
        },
        .{
            .path = "examples/pcfg.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.00000003973642985026042",
                "\"value\":\"True\",\"probability\":0.0047638888888888896",
            },
        },
        .{
            .path = "examples/simple_example.pluck",
            .output_matches = &.{
                "\"value\":\"True\",\"probability\":0.29351380000000005",
                "\"value\":\"0\",\"probability\":0.221067757267602",
                "\"value\":\"1\",\"probability\":0.243174532994362",
                "\"value\":\"2\",\"probability\":0.214435724549574",
                "\"value\":\"3\",\"probability\":0.177517409085884",
                "\"value\":\"4\",\"probability\":0.143804576102575",
            },
        },
    };
}
