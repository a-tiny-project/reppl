//! `-Dmonte-carlo=true` runs the Monte Carlo tests: the frequency checks, which
//! compare a rate or an estimate within five standard errors, and the long
//! bit-identity loops. They are off by default, so a default test draws at
//! most a few hundred calls. Only the two test modules import the option. The
//! `church` module that `church-lib` builds does not, though the build API's
//! graph-wide input manifest, which every artifact embeds, counts it.

const std = @import("std");

pub fn monteCarlo(b: *std.Build) *std.Build.Module {
    const monte_carlo_enabled = b.option(
        bool,
        "monte-carlo",
        "Run the Monte Carlo tests: frequency checks and long bit-identity loops",
    ) orelse false;
    const options = b.addOptions();
    options.addOption(bool, "enabled", monte_carlo_enabled);
    return options.createModule();
}
