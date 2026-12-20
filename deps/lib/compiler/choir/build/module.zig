const std = @import("std");
const build_api = @import("build_api");

pub const Inputs = struct {
    wasm_node_options: *std.Build.Module,
    wasm_census: *std.Build.Module,
    wasm_node: *std.Build.Module,
    alloc_arena: *std.Build.Module,
    alloc_fixed: *std.Build.Module,
    alloc_observe: *std.Build.Module,
    alloc_phase: *std.Build.Module,
    choir_load: *std.Build.Module,
    gpu_abi: *std.Build.Module,
    image: *std.Build.Module,
    pretty: *std.Build.Module,
    isa: *std.Build.Module,
    simd: *std.Build.Module,
};

pub const Layers = struct {
    work: *std.Build.Module,
    schema: *std.Build.Module,
    mcfg: *std.Build.Module,
    low: *std.Build.Module,
    select: *std.Build.Module,
    core: *std.Build.Module,
    dialects: *std.Build.Module,
    dialects_fixture: *std.Build.Module,
    dialects_arith_fixture: *std.Build.Module,
    egraph: *std.Build.Module,
    eval: *std.Build.Module,
    passes: *std.Build.Module,
    bytecode: *std.Build.Module,
    artifact: *std.Build.Module,
    translation: *std.Build.Module,
    extensions: *std.Build.Module,
    lower: *std.Build.Module,
    backends: *std.Build.Module,
    product: *std.Build.Module,
    composition: *std.Build.Module,
    compiler: *std.Build.Module,
    choir: *std.Build.Module,
};

pub const TestSuite = struct {
    name: []const u8,
    module: *std.Build.Module,
    ir: bool = false,
};

pub const TestSuites = struct {
    work: *std.Build.Module,
    schema: *std.Build.Module,
    mcfg: *std.Build.Module,
    low: *std.Build.Module,
    select: *std.Build.Module,
    core: *std.Build.Module,
    dialects: *std.Build.Module,
    egraph: *std.Build.Module,
    eval: *std.Build.Module,
    passes: *std.Build.Module,
    bytecode: *std.Build.Module,
    artifact: *std.Build.Module,
    translation: *std.Build.Module,
    extensions: *std.Build.Module,
    lower: *std.Build.Module,
    backends: *std.Build.Module,
    product: *std.Build.Module,
    composition: *std.Build.Module,
    compiler: *std.Build.Module,
    integration: *std.Build.Module,

    pub fn all(self: TestSuites) [20]TestSuite {
        return .{
            .{ .name = "work", .module = self.work, .ir = true },
            .{ .name = "schema", .module = self.schema, .ir = true },
            .{ .name = "mcfg", .module = self.mcfg },
            .{ .name = "low", .module = self.low },
            .{ .name = "select", .module = self.select },
            .{ .name = "core", .module = self.core, .ir = true },
            .{ .name = "dialects", .module = self.dialects, .ir = true },
            .{ .name = "egraph", .module = self.egraph, .ir = true },
            .{ .name = "eval", .module = self.eval, .ir = true },
            .{ .name = "passes", .module = self.passes, .ir = true },
            .{ .name = "bytecode", .module = self.bytecode },
            .{ .name = "artifact", .module = self.artifact },
            .{ .name = "translation", .module = self.translation },
            .{ .name = "extensions", .module = self.extensions },
            .{ .name = "lower", .module = self.lower },
            .{ .name = "backends", .module = self.backends },
            .{ .name = "product", .module = self.product },
            .{ .name = "composition", .module = self.composition },
            .{ .name = "compiler", .module = self.compiler },
            .{ .name = "integration", .module = self.integration },
        };
    }
};

pub fn createModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Module {
    return createLayers(b, options, inputs).choir;
}

pub fn createWasmCheck(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Module {
    const choir = createModule(b, options, inputs);
    return b.createModule(options.createOptions(b, "src/wasm_check.zig", &.{
        .{ .name = "choir", .module = choir },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "gpu_abi", .module = inputs.gpu_abi },
    }));
}

pub fn createLayers(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) Layers {
    const work = b.createModule(options.createOptions(b, "src/work/root.zig", &.{}));
    const schema = b.createModule(options.createOptions(b, "src/schema/root.zig", &.{}));
    const mcfg = b.createModule(options.createOptions(b, "src/backends/mcfg/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
    }));
    const low = b.createModule(options.createOptions(b, "src/low/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "work", .module = work },
    }));
    const select = b.createModule(options.createOptions(b, "src/select/root.zig", &.{
        .{ .name = "low", .module = low },
        .{ .name = "mcfg", .module = mcfg },
    }));
    const core = b.createModule(options.createOptions(b, "src/core/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "simd", .module = inputs.simd },
        .{ .name = "schema", .module = schema },
        .{ .name = "work", .module = work },
    }));
    const dialects = b.createModule(options.createOptions(b, "src/dialects/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "core", .module = core },
    }));
    const dialects_fixture = b.createModule(options.createOptions(b, "src/dialects/fixture/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "core", .module = core },
    }));
    const dialects_arith_fixture = b.createModule(options.createOptions(b, "src/dialects/arith/fixture/root.zig", &.{
        .{ .name = "core", .module = core },
    }));
    const egraph = b.createModule(options.createOptions(b, "src/egraph/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
    }));
    const eval = b.createModule(options.createOptions(b, "src/eval/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
    }));
    const passes = b.createModule(options.createOptions(b, "src/passes/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "pretty", .module = inputs.pretty },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "egraph", .module = egraph },
        .{ .name = "eval", .module = eval },
        .{ .name = "work", .module = work },
    }));
    const bytecode = b.createModule(options.createOptions(b, "src/bytecode/root.zig", &.{
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "schema", .module = schema },
    }));
    const artifact = b.createModule(options.createOptions(b, "src/backends/artifact/root.zig", &.{
        .{ .name = "bytecode", .module = bytecode },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "schema", .module = schema },
    }));
    const translation = b.createModule(options.createOptions(b, "src/backends/translation.zig", &.{
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "core", .module = core },
    }));
    const extensions = b.createModule(options.createOptions(b, "src/extensions.zig", &.{
        .{ .name = "schema", .module = schema },
        .{ .name = "core", .module = core },
        .{ .name = "passes", .module = passes },
        .{ .name = "artifact", .module = artifact },
        .{ .name = "translation", .module = translation },
    }));
    const lower = b.createModule(options.createOptions(b, "src/lower/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "low", .module = low },
    }));
    const backends = b.createModule(options.createOptions(b, "src/backends/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "gpu_abi", .module = inputs.gpu_abi },
        .{ .name = "isa", .module = inputs.isa },
        .{ .name = "tldr_image", .module = inputs.image },
        .{ .name = "wasm_census", .module = inputs.wasm_census },
        .{ .name = "wasm_node", .module = inputs.wasm_node },
        .{ .name = "wasm_node_options", .module = inputs.wasm_node_options },
        .{ .name = "work", .module = work },
        .{ .name = "schema", .module = schema },
        .{ .name = "mcfg", .module = mcfg },
        .{ .name = "low", .module = low },
        .{ .name = "select", .module = select },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "passes", .module = passes },
        .{ .name = "bytecode", .module = bytecode },
        .{ .name = "artifact", .module = artifact },
        .{ .name = "translation", .module = translation },
        .{ .name = "extensions", .module = extensions },
        .{ .name = "lower", .module = lower },
    }));
    const product = b.createModule(options.createOptions(b, "src/product/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "simd", .module = inputs.simd },
        .{ .name = "bytecode", .module = bytecode },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "schema", .module = schema },
        .{ .name = "work", .module = work },
    }));
    build_api.attachCompilerManifest(b, product);
    const composition = b.createModule(options.createOptions(b, "src/composition/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "gpu_abi", .module = inputs.gpu_abi },
        .{ .name = "pretty", .module = inputs.pretty },
        .{ .name = "backends", .module = backends },
        .{ .name = "bytecode", .module = bytecode },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "eval", .module = eval },
        .{ .name = "product", .module = product },
        .{ .name = "schema", .module = schema },
        .{ .name = "work", .module = work },
    }));
    const compiler = b.createModule(options.createOptions(b, "src/compiler/root.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "backends", .module = backends },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "extensions", .module = extensions },
        .{ .name = "passes", .module = passes },
    }));
    const choir = b.createModule(options.createOptions(b, "src/root.zig", &.{
        .{ .name = "work", .module = work },
        .{ .name = "schema", .module = schema },
        .{ .name = "low", .module = low },
        .{ .name = "select", .module = select },
        .{ .name = "core", .module = core },
        .{ .name = "dialects", .module = dialects },
        .{ .name = "egraph", .module = egraph },
        .{ .name = "eval", .module = eval },
        .{ .name = "passes", .module = passes },
        .{ .name = "bytecode", .module = bytecode },
        .{ .name = "extensions", .module = extensions },
        .{ .name = "lower", .module = lower },
        .{ .name = "backends", .module = backends },
        .{ .name = "product", .module = product },
        .{ .name = "composition", .module = composition },
        .{ .name = "compiler", .module = compiler },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "tldr_image", .module = inputs.image },
        .{ .name = "gpu_abi", .module = inputs.gpu_abi },
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "isa", .module = inputs.isa },
        .{ .name = "simd", .module = inputs.simd },
        .{ .name = "pretty", .module = inputs.pretty },
        .{ .name = "wasm_node_options", .module = inputs.wasm_node_options },
        .{ .name = "wasm_census", .module = inputs.wasm_census },
        .{ .name = "wasm_node", .module = inputs.wasm_node },
    }));
    build_api.attachCompilerManifest(b, choir);
    return .{
        .work = work,
        .schema = schema,
        .mcfg = mcfg,
        .low = low,
        .select = select,
        .core = core,
        .dialects = dialects,
        .dialects_fixture = dialects_fixture,
        .dialects_arith_fixture = dialects_arith_fixture,
        .egraph = egraph,
        .eval = eval,
        .passes = passes,
        .bytecode = bytecode,
        .artifact = artifact,
        .translation = translation,
        .extensions = extensions,
        .lower = lower,
        .backends = backends,
        .product = product,
        .composition = composition,
        .compiler = compiler,
        .choir = choir,
    };
}

pub const test_root = "src/test.zig";

pub fn createBackendsTestModule(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) *std.Build.Module {
    const layers = createLayers(b, options, inputs);
    return createBackendsTest(b, options, inputs, layers);
}

fn createBackendsTest(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
    layers: Layers,
) *std.Build.Module {
    const result = b.createModule(options.createOptions(b, "src/emulated.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "gpu_abi", .module = inputs.gpu_abi },
        .{ .name = "isa", .module = inputs.isa },
        .{ .name = "tldr_image", .module = inputs.image },
        .{ .name = "wasm_census", .module = inputs.wasm_census },
        .{ .name = "wasm_node", .module = inputs.wasm_node },
        .{ .name = "wasm_node_options", .module = inputs.wasm_node_options },
        .{ .name = "work", .module = layers.work },
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "mcfg", .module = layers.mcfg },
        .{ .name = "low", .module = layers.low },
        .{ .name = "select", .module = layers.select },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
        .{ .name = "passes", .module = layers.passes },
        .{ .name = "bytecode", .module = layers.bytecode },
        .{ .name = "artifact", .module = layers.artifact },
        .{ .name = "translation", .module = layers.translation },
        .{ .name = "extensions", .module = layers.extensions },
        .{ .name = "lower", .module = layers.lower },
    }));
    const discovery = b.addOptions();
    discovery.addOption(bool, "complete", build_api.testFilters(b).len == 0);
    result.addOptions("emulated_discovery", discovery);
    result.addAnonymousImport("emulated_ledger_rows", .{
        .root_source_file = b.path("build/emulated/ledger.tsv"),
    });
    result.addAnonymousImport("emulated_ledger", .{
        .root_source_file = b.path("build/emulated/ledger.zig"),
    });
    return result;
}

pub fn createTestSuites(
    b: *std.Build,
    options: build_api.ModuleOptions,
    inputs: Inputs,
) TestSuites {
    const layers = createLayers(b, options, inputs);
    const tripwire = b.dependency("tripwire", .{
        .target = options.target,
        .optimize = options.optimize,
    }).module("tripwire");

    const work_test = b.createModule(options.createOptions(b, "src/work/test.zig", &.{}));
    const schema_test = b.createModule(options.createOptions(b, "src/schema/test.zig", &.{}));
    const mcfg_test = b.createModule(options.createOptions(b, "src/backends/mcfg/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
    }));
    const low_test = b.createModule(options.createOptions(b, "src/low/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "work", .module = layers.work },
    }));
    const select_test = b.createModule(options.createOptions(b, "src/select/root.zig", &.{
        .{ .name = "low", .module = layers.low },
        .{ .name = "mcfg", .module = layers.mcfg },
    }));
    const core_test = b.createModule(options.createOptions(b, "src/core/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "simd", .module = inputs.simd },
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "work", .module = layers.work },
        .{ .name = "tripwire", .module = tripwire },
    }));
    const dialects_test = b.createModule(options.createOptions(b, "src/dialects/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "core", .module = layers.core },
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
        .{ .name = "dialects_arith_fixture", .module = layers.dialects_arith_fixture },
        .{ .name = "tripwire", .module = tripwire },
    }));
    const egraph_test = b.createModule(options.createOptions(b, "src/egraph/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
    }));
    const eval_test = b.createModule(options.createOptions(b, "src/eval/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
    }));
    const passes_test = b.createModule(options.createOptions(b, "src/passes/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_observe", .module = inputs.alloc_observe },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "pretty", .module = inputs.pretty },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
        .{ .name = "dialects_arith_fixture", .module = layers.dialects_arith_fixture },
        .{ .name = "egraph", .module = layers.egraph },
        .{ .name = "eval", .module = layers.eval },
        .{ .name = "work", .module = layers.work },
        .{ .name = "tripwire", .module = tripwire },
    }));
    const bytecode_test = b.createModule(options.createOptions(b, "src/bytecode/test.zig", &.{
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "tripwire", .module = tripwire },
    }));
    const artifact_test = b.createModule(options.createOptions(b, "src/backends/artifact/test.zig", &.{
        .{ .name = "bytecode", .module = layers.bytecode },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "schema", .module = layers.schema },
    }));
    const translation_test = b.createModule(options.createOptions(b, "src/backends/translation.zig", &.{
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "core", .module = layers.core },
    }));
    const extensions_test = b.createModule(options.createOptions(b, "src/extensions.zig", &.{
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "core", .module = layers.core },
        .{ .name = "passes", .module = layers.passes },
        .{ .name = "artifact", .module = layers.artifact },
        .{ .name = "translation", .module = layers.translation },
    }));
    const lower_test = b.createModule(options.createOptions(b, "src/lower/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "low", .module = layers.low },
        .{ .name = "eval", .module = layers.eval },
    }));
    const backends_test = createBackendsTest(b, options, inputs, layers);
    const product_test = b.createModule(options.createOptions(b, "src/product/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "alloc_phase", .module = inputs.alloc_phase },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "simd", .module = inputs.simd },
        .{ .name = "bytecode", .module = layers.bytecode },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
        .{ .name = "passes", .module = layers.passes },
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "work", .module = layers.work },
        .{ .name = "tripwire", .module = tripwire },
    }));
    build_api.attachCompilerManifest(b, product_test);
    const composition_test = b.createModule(options.createOptions(b, "src/composition/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "alloc_fixed", .module = inputs.alloc_fixed },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "gpu_abi", .module = inputs.gpu_abi },
        .{ .name = "pretty", .module = inputs.pretty },
        .{ .name = "backends", .module = layers.backends },
        .{ .name = "bytecode", .module = layers.bytecode },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "eval", .module = layers.eval },
        .{ .name = "product", .module = layers.product },
        .{ .name = "schema", .module = layers.schema },
        .{ .name = "work", .module = layers.work },
        .{ .name = "tripwire", .module = tripwire },
    }));
    const compiler_test = b.createModule(options.createOptions(b, "src/compiler/test.zig", &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "backends", .module = layers.backends },
        .{ .name = "core", .module = layers.core },
        .{ .name = "dialects", .module = layers.dialects },
        .{ .name = "extensions", .module = layers.extensions },
        .{ .name = "passes", .module = layers.passes },
    }));
    const integration_test = b.createModule(options.createOptions(b, test_root, &.{
        .{ .name = "alloc_arena", .module = inputs.alloc_arena },
        .{ .name = "choir", .module = layers.choir },
        .{ .name = "choir_load", .module = inputs.choir_load },
        .{ .name = "dialects_fixture", .module = layers.dialects_fixture },
    }));

    return .{
        .work = work_test,
        .schema = schema_test,
        .mcfg = mcfg_test,
        .low = low_test,
        .select = select_test,
        .core = core_test,
        .dialects = dialects_test,
        .egraph = egraph_test,
        .eval = eval_test,
        .passes = passes_test,
        .bytecode = bytecode_test,
        .artifact = artifact_test,
        .translation = translation_test,
        .extensions = extensions_test,
        .lower = lower_test,
        .backends = backends_test,
        .product = product_test,
        .composition = composition_test,
        .compiler = compiler_test,
        .integration = integration_test,
    };
}
