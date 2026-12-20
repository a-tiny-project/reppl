const std = @import("std");
const allocators = @import("alloc");
const root = @import("../../root.zig");
const elf = @import("root.zig");
const archive_selection = @import("archive/root.zig");

const Allocator = std.mem.Allocator;
const archive = root.archive;
const incremental = root.incremental;
const model = root.model;
const parallel = root.parallel;
const trace = root.trace;

const addressing = elf.addressing;
const diagnostic = elf.diagnostic;
const ehframe = elf.ehframe;
const format = elf.format;
const got_table = elf.got_table;
const group = elf.group;
const icf = elf.icf;
const image = elf.image;
const layout = elf.layout;
const liveness = elf.liveness;
const note = elf.note;
const parser = elf.parser;
const program_headers = elf.program;
const relink = elf.relink;
const relocation_namespace = elf.relocation;
const section_state = elf.section_state;
const symbol_table = elf.symbol_table;

const build_id_note = note;
const collectGlobalSymbols = symbol_table.collectGlobalSymbols;
const collectGotEntries = got_table.collectEntries;
const countProgramHeaders = program_headers.countHeaders;
const finishBuildIdNote = build_id_note.finishBuildId;
const reserveBuildIdNote = build_id_note.reserveBuildId;
const sectionIsAllocated = format.sectionIsAllocated;
const ObjectFile = parser.ObjectFile;
const ObjectLayout = layout.ObjectLayout;
const OutputSection = layout.OutputSection;
const SectionContribution = layout.SectionContribution;
const SymbolAddressCache = addressing.Cache;
const SymbolRef = layout.SymbolRef;
const GlobalSymbol = layout.GlobalSymbol;
const boundarySectionNameMatches = addressing.boundarySectionNameMatches;
const contributionAt = layout.contributionAt;
const foldedSection = section_state.foldedSection;
const parseObjectWithOptions = parser.parseObjectWithOptions;
const sectionDiscarded = section_state.sectionDiscarded;
const sectionName = parser.sectionName;
const sectionNameOrEmpty = parser.sectionNameOrEmpty;
const sectionRelocationsAffectOutput = relocation_namespace.sectionRelocationsAffectOutput;
const symbolAddress = addressing.symbolAddress;
const syntheticBoundaryForSymbol = addressing.boundaryForSymbol;

pub fn linkExecutable(
    allocator: Allocator,
    inputs: []const model.Input,
    requested: model.LinkOptions,
) model.Error!root.LinkedImage {
    const link_phase = trace.scope("link.elf");
    defer link_phase.end();
    var options = requested;
    if (options.diagnostics) |diagnostics| diagnostics.clear();
    if (options.emit_relocs) {
        if (!options.isStaticExecutable() or options.strip_all) return error.UnsupportedRelocationOutput;
        options.incremental_mode = .off;
    }
    if (options.output_kind == .relocatable) return linkRelocatable(allocator, inputs, options);
    if (options.output_kind != .executable and options.output_kind != .shared_library) return error.UnsupportedOutputKind;
    if ((options.target.architecture != .x86_64 and options.target.architecture != .aarch64) or options.target.endianness != .little) {
        return error.UnsupportedArchitecture;
    }
    const expected_machine: std.elf.EM = if (options.target.architecture == .aarch64) .AARCH64 else .X86_64;
    if (inputs.len == 0) return error.NoAllocSections;

    var selection_state = std.heap.ArenaAllocator.init(allocator);
    defer selection_state.deinit();
    var selection_lock = allocators.LockedAllocator.init(selection_state.allocator());
    const selection = selection_lock.allocator();

    var scratch_state = std.heap.ArenaAllocator.init(allocator);
    defer scratch_state.deinit();
    const scratch = scratch_state.allocator();

    var manifest_builder = build_manifest: {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        var builder = try incremental.Builder.init(allocator, options);
        errdefer builder.deinit();
        for (inputs) |input| try builder.addInput(input);
        break :build_manifest builder;
    };
    errdefer manifest_builder.deinit();

    var objects = std.ArrayListUnmanaged(ObjectFile).empty;
    defer objects.deinit(scratch);
    try objects.ensureTotalCapacity(scratch, inputs.len);

    var shared_libraries = std.ArrayListUnmanaged(elf.shared.SharedLibrary).empty;
    defer shared_libraries.deinit(scratch);

    var archive_state: archive_selection.ExtractionState = .{};
    defer archive_state.deinit(scratch);

    var parse_options = options;
    if (parse_options.strip_all) {
        parse_options.strip_debug = true;
        parse_options.keep_local_symbols = false;
    }

    var prefetcher = archive_selection.Prefetcher.init(selection, inputs, parse_options);
    defer prefetcher.deinit();
    prefetcher.advance(0);

    for (inputs, 0..) |input, input_index| {
        if (archive.isArchive(input.bytes)) {
            const archive_phase = trace.product(.archive_member_selection);
            defer archive_phase.end();
            try archive_state.observeNewObjects(scratch, objects.items);
            try archive_selection.addCandidates(scratch, selection, input, input_index, &archive_state, parse_options, &prefetcher);
            prefetcher.advance(input_index + 1);
        } else if (elf.shared.isSharedObject(input.bytes)) {
            if (options.emit_relocs) return error.UnsupportedRelocationOutput;
            const lib = try elf.shared.parseSharedLibrary(scratch, input, input_index);
            if (lib.machine != expected_machine) return error.UnsupportedArchitecture;
            try shared_libraries.append(scratch, lib);
            try archive_state.observeNewObjects(scratch, objects.items);
            try archive_state.observeSharedSymbols(scratch, lib.symbols);
        } else {
            var object = try parseInputObject(scratch, input, parse_options);
            if (object.machine != expected_machine) return error.UnsupportedArchitecture;
            object.input_index = input_index;
            try objects.append(scratch, object);
        }
        if (archive_state.hasCandidates()) {
            const archive_phase = trace.product(.archive_member_selection);
            defer archive_phase.end();
            try archive_state.observeNewObjects(scratch, objects.items);
            try archive_selection.extractCandidates(
                scratch,
                selection,
                &objects,
                &archive_state,
                parse_options,
            );
        }
    }
    for (objects.items) |object| {
        if (object.machine != expected_machine) return error.UnsupportedArchitecture;
    }

    var effective_options = parse_options;
    const layout_script: ?elf.script.LayoutScript = if (options.linker_script) |script_text|
        try elf.script.parse(scratch, script_text)
    else
        null;
    if (layout_script != null or effective_options.strip_all) {
        effective_options.incremental_mode = .off;
    }
    if (options.output_kind == .shared_library) {
        effective_options.pie = true;
        effective_options.dynamic_linker = null;
        effective_options.export_dynamic = true;
    } else if (shared_libraries.items.len != 0 and effective_options.dynamic_linker == null) {
        effective_options.dynamic_linker = elf.dynamic.defaultDynamicLinker(options.target.architecture);
    }

    const has_ifuncs = elf.ifunc.hasDefinitions(objects.items);
    if (manifest_builder.recordsContributions()) {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        const has_size_relocs = effective_options.incremental_reserve_strategy == .bucket and objectsHaveSizeRelocations(objects.items);
        manifest_builder.setLinkMetadata(has_ifuncs, has_size_relocs);
        try relink.recordInputLinkEvidenceWithOptions(&manifest_builder, scratch, inputs, objects.items, &archive_state, effective_options, has_ifuncs, has_size_relocs);
    }
    var globals: std.StringHashMapUnmanaged(GlobalSymbol) = .{};
    defer globals.deinit(scratch);
    var global_symbol_refs = std.ArrayListUnmanaged(SymbolRef).empty;
    defer global_symbol_refs.deinit(scratch);
    var dynamic_state: elf.dynamic.DynamicState = .{};
    defer dynamic_state.deinit(scratch);
    {
        const symbol_phase = trace.product(.symbol_database);
        defer symbol_phase.end();
        {
            const duplicate_phase = trace.product(.duplicate_policy);
            defer duplicate_phase.end();
            try group.discardDuplicates(scratch, objects.items);
        }
        try collectGlobalSymbols(scratch, objects.items, &globals, &global_symbol_refs, options.max_link_jobs);
        if (effective_options.gc_sections) {
            try liveness.discardUnreachable(scratch, objects.items, shared_libraries.items, &globals, effective_options);
        }
        if (options.icf == .all) {
            const duplicate_phase = trace.product(.duplicate_policy);
            defer duplicate_phase.end();
            try icf.fold(scratch, objects.items, &globals);
        }
        try elf.dynamic.collect(scratch, objects.items, shared_libraries.items, &globals, global_symbol_refs.items, effective_options, &dynamic_state);
        try requireResolvedRelocationSymbols(scratch, objects.items, &globals, &dynamic_state, effective_options);
        try requireSupportedRelocations(scratch, objects.items, effective_options);
        if (options.output_kind != .shared_library) {
            try requireEntrySymbol(&globals, effective_options);
        }
    }
    if (options.commit_observer) |observer| observer.notify();

    var output_sections = std.ArrayListUnmanaged(OutputSection).empty;
    defer output_sections.deinit(scratch);
    try output_sections.appendSlice(scratch, &[_]OutputSection{
        OutputSection.initFixed(.interp, 1),
        OutputSection.initFixed(.build_id_note, 4),
        OutputSection.initFixed(.gnu_hash, 8),
        OutputSection.initFixed(.dynsym, 8),
        OutputSection.initFixed(.dynstr, 1),
        OutputSection.initFixed(.gnu_version, 2),
        OutputSection.initFixed(.gnu_version_r, 8),
        OutputSection.initFixed(.rela_dyn, 8),
        OutputSection.initFixed(.rela_plt, 8),
        OutputSection.initFixed(.init, 4),
        OutputSection.initFixed(.plt, 16),
        OutputSection.initFixed(.text, 16),
        OutputSection.initFixed(.fini, 4),
        OutputSection.initFixed(.iplt, 16),
        OutputSection.initFixed(.eh_frame_hdr, 4),
        OutputSection.initFixed(.eh_frame, 8),
        OutputSection.initFixed(.rodata, 1),
        OutputSection.initFixed(.rela_iplt, 8),
        OutputSection.initFixed(.preinit_array, 8),
        OutputSection.initFixed(.init_array, 8),
        OutputSection.initFixed(.fini_array, 8),
        OutputSection.initFixed(.dynamic, 8),
        OutputSection.initFixed(.got, 8),
        OutputSection.initFixed(.got_plt, 8),
        OutputSection.initFixed(.igot, 8),
        OutputSection.initFixed(.data, 8),
        OutputSection.initFixed(.tdata, 1),
        OutputSection.initFixed(.tbss, 1),
        OutputSection.initFixed(.bss, 1),
        OutputSection.initFixed(.debug_abbrev, 1),
        OutputSection.initFixed(.debug_addr, 1),
        OutputSection.initFixed(.debug_aranges, 1),
        OutputSection.initFixed(.debug_cu_index, 1),
        OutputSection.initFixed(.debug_frame, 1),
        OutputSection.initFixed(.debug_info, 1),
        OutputSection.initFixed(.debug_line, 1),
        OutputSection.initFixed(.debug_line_str, 1),
        OutputSection.initFixed(.debug_loc, 1),
        OutputSection.initFixed(.debug_loclists, 1),
        OutputSection.initFixed(.debug_macinfo, 1),
        OutputSection.initFixed(.debug_macro, 1),
        OutputSection.initFixed(.debug_names, 1),
        OutputSection.initFixed(.debug_pubnames, 1),
        OutputSection.initFixed(.debug_pubtypes, 1),
        OutputSection.initFixed(.debug_ranges, 1),
        OutputSection.initFixed(.debug_rnglists, 1),
        OutputSection.initFixed(.debug_str, 1),
        OutputSection.initFixed(.debug_str_offsets, 1),
        OutputSection.initFixed(.debug_tu_index, 1),
        OutputSection.initFixed(.debug_types, 1),
    });

    var layouts = try scratch.alloc(ObjectLayout, objects.items.len);
    var layout_count: usize = 0;
    var section_contributions: []SectionContribution = &.{};
    defer {
        for (layouts[0..layout_count]) |*object_layout| object_layout.deinit(scratch);
        scratch.free(section_contributions);
        scratch.free(layouts);
    }

    {
        const layout_phase = trace.product(.section_contribution_graph);
        defer layout_phase.end();
        const section_contribution_count = try layout.collect.countObjectSections(objects.items);
        section_contributions = try scratch.alloc(SectionContribution, section_contribution_count);
        try layout.collect.sections(scratch, objects.items, &output_sections, layouts, section_contributions, &layout_count, &globals, effective_options, has_ifuncs, layout_script);
        reserveBuildIdNote(output_sections.items, effective_options);
        try ehframe.reserveHeader(output_sections.items, objects.items, layouts[0..layout_count], effective_options);
    }
    var ifunc_collector: elf.ifunc.Collector = undefined;
    var got_layout: layout.GotLayout = undefined;
    var ifunc_layout: elf.ifunc.IfuncLayout = undefined;
    {
        const layout_phase = trace.product(.layout_groups);
        defer layout_phase.end();
        ifunc_collector = try elf.ifunc.Collector.init(scratch, objects.items, &globals, options.max_link_jobs);
        errdefer ifunc_collector.deinit(scratch);
        const collect_ifunc = ifunc_collector.enabled();
        got_layout = if (collect_ifunc)
            try got_table.collectEntriesWithIfunc(scratch, objects.items, output_sections.items, &globals, &dynamic_state, &ifunc_collector)
        else
            try collectGotEntries(scratch, objects.items, output_sections.items, &globals, &dynamic_state);
        errdefer got_layout.deinit(scratch);
        ifunc_layout = if (collect_ifunc)
            try ifunc_collector.finish(scratch, output_sections.items)
        else
            elf.ifunc.IfuncLayout{};
        errdefer ifunc_layout.deinit(scratch);
        try elf.dynamic.reserveSections(scratch, objects.items, output_sections.items, &globals, got_layout, &dynamic_state);
    }
    defer ifunc_collector.deinit(scratch);
    defer got_layout.deinit(scratch);
    defer ifunc_layout.deinit(scratch);

    const live_output_count = layout.output.countLive(output_sections.items);
    if (live_output_count == 0) return error.NoAllocSections;
    const program_header_count = try countProgramHeaders(output_sections.items, effective_options);

    {
        const layout_phase = trace.product(.address_assignment);
        defer layout_phase.end();
        try layout.output.assign(output_sections.items, effective_options, program_header_count);
    }
    {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        for (output_sections.items) |section| {
            if (section.logicalSize() == 0) continue;
            try manifest_builder.addSection(
                section.name(),
                section.address,
                section.file_offset,
                section.logicalSize(),
                section.reserved_size,
                section.alignment,
            );
        }
        if (manifest_builder.recordsContributions()) {
            try addContributionRecords(&manifest_builder, scratch, objects.items, layouts[0..layout_count], output_sections.items, effective_options);
        }
    }

    var symbol_addresses = try SymbolAddressCache.init(scratch, objects.items, layouts[0..layout_count], output_sections.items);
    defer symbol_addresses.deinit(scratch);

    try elf.dynamic.finalizeSymbolCache(objects.items, output_sections.items, &globals, &symbol_addresses, &dynamic_state);
    try elf.ifunc.finalize(objects.items, layouts[0..layout_count], output_sections.items, &globals, &symbol_addresses, ifunc_layout);

    const entry_address = resolve_entry: {
        if (options.output_kind == .shared_library or options.entry_symbol.len == 0) break :resolve_entry 0;
        const symbol_phase = trace.product(.symbol_database);
        defer symbol_phase.end();
        break :resolve_entry try resolveEntry(objects.items, layouts, output_sections.items, &globals, &symbol_addresses, options.entry_symbol);
    };

    var relocation_plan = try relocation_namespace.buildJobs(scratch, objects.items, layouts, output_sections.items, effective_options);
    defer relocation_plan.deinit(scratch);

    var linked_image = write_image: {
        const write_phase = trace.product(.output_writing);
        defer write_phase.end();
        break :write_image try image.write(
            scratch,
            allocator,
            objects.items,
            layouts,
            output_sections.items,
            &globals,
            global_symbol_refs.items,
            &symbol_addresses,
            got_layout,
            &dynamic_state,
            &manifest_builder,
            effective_options,
            entry_address,
            live_output_count,
            program_header_count,
            relocation_plan.jobs.items,
        );
    };
    errdefer linked_image.deinit(allocator);
    const linked_bytes = linked_image.bytes;

    try elf.ifunc.write(linked_bytes, output_sections.items, ifunc_layout, options.target.architecture);
    {
        const materialize_phase = trace.product(.payload_materialization);
        defer materialize_phase.end();
        try relocation_namespace.materialize(&relocation_plan, scratch, objects.items, layouts, output_sections.items, &globals, &symbol_addresses, got_layout, &dynamic_state, linked_bytes, effective_options);
    }
    if (@import("builtin").mode == .debug) elf.payload.verifyMergePieceBytes(linked_bytes, objects.items, layouts, output_sections.items);
    try finishBuildIdNote(linked_bytes, output_sections.items, options);

    var manifest = finish_manifest: {
        const manifest_phase = trace.product(.manifest_recording);
        defer manifest_phase.end();
        if (manifest_builder.recordsContributions()) {
            try addExternalTargetRecords(
                &manifest_builder,
                scratch,
                objects.items,
                layouts[0..layout_count],
                output_sections.items,
                &globals,
                global_symbol_refs.items,
                &symbol_addresses,
            );
            try addGotEntryRecords(&manifest_builder, objects.items, output_sections.items, &globals, got_layout);
            try addMergePieceRecords(&manifest_builder, objects.items, layouts[0..layout_count], output_sections.items);
        }
        manifest_builder.sortTablesForFastRelink();
        break :finish_manifest try manifest_builder.finish();
    };
    errdefer manifest.deinit(allocator);

    return .{
        .bytes = linked_bytes,
        .storage = linked_image.storage,
        .manifest = manifest,
    };
}

fn parseInputObject(
    scratch: Allocator,
    input: model.Input,
    options: model.LinkOptions,
) model.Error!ObjectFile {
    return parseObjectWithOptions(scratch, input, .{
        .strip_debug = options.strip_debug,
        .worker_budget = options.max_link_jobs,
    }) catch |err| switch (err) {
        error.InvalidElfHeader => {
            const input_format = root.detectObjectFormat(input.bytes) catch |detect_err| switch (detect_err) {
                error.UnsupportedFormat => return error.UnsupportedFormat,
                else => return detect_err,
            };
            if (input_format == .elf) return err;
            if (options.diagnostics) |diagnostics| {
                diagnostics.recordUnsupportedInputFormat(
                    input.name,
                    input_format,
                    options.target.object_format,
                );
            }
            return error.UnsupportedFormat;
        },
        else => return err,
    };
}

const UndefinedRelocationFailure = struct {
    found: bool = false,
    object_index: usize = 0,
    section_index: usize = 0,
    relocation_index: usize = 0,
    symbol_index: usize = 0,

    fn isFound(failure: UndefinedRelocationFailure) bool {
        return failure.found;
    }

    fn before(left: UndefinedRelocationFailure, right: UndefinedRelocationFailure) bool {
        if (left.object_index != right.object_index) return left.object_index < right.object_index;
        if (left.section_index != right.section_index) return left.section_index < right.section_index;
        return left.relocation_index < right.relocation_index;
    }
};

const UnsupportedRelocationFailure = struct {
    found: bool = false,
    object_index: usize = 0,
    section_index: usize = 0,
    relocation_index: usize = 0,

    fn isFound(failure: UnsupportedRelocationFailure) bool {
        return failure.found;
    }

    fn before(left: UnsupportedRelocationFailure, right: UnsupportedRelocationFailure) bool {
        if (left.object_index != right.object_index) return left.object_index < right.object_index;
        if (left.section_index != right.section_index) return left.section_index < right.section_index;
        return left.relocation_index < right.relocation_index;
    }
};

const UnsupportedRelocationFailures = parallel.FailureSlots(UnsupportedRelocationFailure);

const UnsupportedRelocationContext = struct {
    objects: []const ObjectFile,
    failures: *UnsupportedRelocationFailures,
};

fn requireSupportedRelocations(
    scratch: Allocator,
    objects: []const ObjectFile,
    options: model.LinkOptions,
) model.Error!void {
    var total: usize = 0;
    for (objects) |object| total += object.relocation_count;
    const workers = if (total >= format.parallel_relocation_threshold)
        parallel.chooseWorkers(
            total,
            parallel.grainWorkers(options.max_link_jobs, total, format.relocations_per_worker),
        )
    else
        1;

    if (workers <= 1) {
        for (objects, 0..) |_, object_index| {
            if (firstUnsupportedRelocation(objects, object_index)) |failure| {
                return failSupportedRelocations(objects, failure, options);
            }
        }
        return;
    }

    var failures = try UnsupportedRelocationFailures.init(scratch, workers, .{});
    defer failures.deinit(scratch);

    var context = UnsupportedRelocationContext{
        .objects = objects,
        .failures = &failures,
    };
    parallel.forItems(objects.len, workers, &context, scanSupportedRelocationObject);
    if (failures.earliest(UnsupportedRelocationFailure.isFound, UnsupportedRelocationFailure.before)) |failure| {
        return failSupportedRelocations(objects, failure, options);
    }
}

fn failSupportedRelocations(
    objects: []const ObjectFile,
    failure: UnsupportedRelocationFailure,
    options: model.LinkOptions,
) model.Error {
    const object = objects[failure.object_index];
    const relocations = object.relocationsForSection(failure.section_index);
    diagnostic.recordUnsupportedRelocation(options, object, failure.section_index, relocations[failure.relocation_index]);
    return error.UnsupportedRelocation;
}

fn scanSupportedRelocationObject(context: *UnsupportedRelocationContext, worker: usize, object_index: usize) void {
    const failure = firstUnsupportedRelocation(context.objects, object_index) orelse return;
    const current = context.failures.items[worker];
    if (!current.found or UnsupportedRelocationFailure.before(failure, current)) {
        context.failures.record(worker, failure);
    }
}

fn firstUnsupportedRelocation(objects: []const ObjectFile, object_index: usize) ?UnsupportedRelocationFailure {
    const object = objects[object_index];
    if (object.relocation_count == 0) return null;
    for (object.sections, 0..) |_, section_index| {
        if (!sectionRelocationsAffectOutput(object, section_index)) continue;
        if (sectionDiscarded(object, section_index)) continue;
        if (foldedSection(object, section_index) != null) continue;

        const relocations = object.relocationsForSection(section_index);
        for (relocations, 0..) |entry, relocation_index| {
            if (relocation_namespace.applicationSupportedForMachine(object.machine, entry.relocationType())) continue;
            return .{
                .found = true,
                .object_index = object_index,
                .section_index = section_index,
                .relocation_index = relocation_index,
            };
        }
    }
    return null;
}

fn requireEntrySymbol(
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    options: model.LinkOptions,
) model.Error!void {
    if (options.entry_symbol.len == 0) return;
    if (!globals.contains(options.entry_symbol)) return error.MissingEntrySymbol;
}

const UndefinedRelocationFailures = parallel.FailureSlots(UndefinedRelocationFailure);

const UndefinedRelocationContext = struct {
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const elf.dynamic.DynamicState,
    failures: *UndefinedRelocationFailures,
};

fn requireResolvedRelocationSymbols(
    scratch: Allocator,
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const elf.dynamic.DynamicState,
    options: model.LinkOptions,
) model.Error!void {
    const total = unresolvedRelocationScanTotal(objects);
    const workers = if (total >= format.parallel_relocation_threshold)
        parallel.chooseWorkers(
            total,
            parallel.grainWorkers(options.max_link_jobs, total, format.relocations_per_worker),
        )
    else
        1;

    if (workers <= 1) return requireResolvedRelocationSymbolsSerial(objects, globals, dynamic_state, options);

    var failures = try UndefinedRelocationFailures.init(scratch, workers, .{});
    defer failures.deinit(scratch);

    var context = UndefinedRelocationContext{
        .objects = objects,
        .globals = globals,
        .dynamic_state = dynamic_state,
        .failures = &failures,
    };
    parallel.forItems(objects.len, workers, &context, scanResolvedRelocationObject);
    if (failures.earliest(UndefinedRelocationFailure.isFound, UndefinedRelocationFailure.before) != null) {
        return requireResolvedRelocationSymbolsSerial(objects, globals, dynamic_state, options);
    }
}

fn requireResolvedRelocationSymbolsSerial(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const elf.dynamic.DynamicState,
    options: model.LinkOptions,
) model.Error!void {
    var found_undefined = false;
    for (objects) |object| {
        if (!object.has_named_strong_undefined_symbols) continue;
        if (object.relocation_count == 0) continue;
        for (object.sections, 0..) |_, section_index| {
            if (!sectionRelocationsAffectOutput(object, section_index)) continue;
            if (sectionDiscarded(object, section_index)) continue;
            if (foldedSection(object, section_index) != null) continue;

            const relocations = object.relocationsForSection(section_index);
            for (relocations, 0..) |entry, relocation_index| {
                if (relocation_namespace.isNone(entry)) continue;
                if (entry.symbolIndex() >= object.symbols.len) return error.UndefinedSymbol;

                const symbol = object.symbols[@intCast(entry.symbolIndex())];
                if (!symbol.isUndefined()) continue;
                if (globals.contains(symbol.name)) continue;
                if (dynamic_state.lookupImportIndex(symbol.name) != null) continue;
                if (symbol.isOptionalUndefined()) continue;
                if (unresolvedSymbolHasSyntheticBoundary(objects, symbol.name)) continue;
                if (relocation_namespace.isRelaxedTlsRuntimeResolver(object, relocations, relocation_index)) continue;
                diagnostic.recordUndefinedSymbol(options, object, symbol);
                found_undefined = true;
            }
        }
    }
    if (found_undefined) return error.UndefinedSymbol;
}

fn unresolvedRelocationScanTotal(objects: []const ObjectFile) usize {
    var total: usize = 0;
    for (objects) |object| {
        if (!object.has_named_strong_undefined_symbols) continue;
        total += object.relocation_count;
    }
    return total;
}

fn scanResolvedRelocationObject(context: *UndefinedRelocationContext, worker: usize, object_index: usize) void {
    const failure = firstUnresolvedRelocation(context.objects, context.globals, context.dynamic_state, object_index) orelse return;
    const current = context.failures.items[worker];
    if (!current.found or UndefinedRelocationFailure.before(failure, current)) {
        context.failures.record(worker, failure);
    }
}

fn firstUnresolvedRelocation(
    objects: []const ObjectFile,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    dynamic_state: *const elf.dynamic.DynamicState,
    object_index: usize,
) ?UndefinedRelocationFailure {
    const object = objects[object_index];
    if (!object.has_named_strong_undefined_symbols) return null;
    if (object.relocation_count == 0) return null;
    for (object.sections, 0..) |_, section_index| {
        if (!sectionRelocationsAffectOutput(object, section_index)) continue;
        if (sectionDiscarded(object, section_index)) continue;
        if (foldedSection(object, section_index) != null) continue;

        const relocations = object.relocationsForSection(section_index);
        for (relocations, 0..) |entry, relocation_index| {
            if (relocation_namespace.isNone(entry)) continue;
            if (entry.symbolIndex() >= object.symbols.len) return .{
                .found = true,
                .object_index = object_index,
                .section_index = section_index,
                .relocation_index = relocation_index,
                .symbol_index = object.symbols.len,
            };

            const symbol_index: usize = @intCast(entry.symbolIndex());
            const symbol = object.symbols[symbol_index];
            if (!symbol.isUndefined()) continue;
            if (globals.contains(symbol.name)) continue;
            if (dynamic_state.lookupImportIndex(symbol.name) != null) continue;
            if (symbol.isOptionalUndefined()) continue;
            if (unresolvedSymbolHasSyntheticBoundary(objects, symbol.name)) continue;
            if (relocation_namespace.isRelaxedTlsRuntimeResolver(object, relocations, relocation_index)) continue;
            return .{
                .found = true,
                .object_index = object_index,
                .section_index = section_index,
                .relocation_index = relocation_index,
                .symbol_index = symbol_index,
            };
        }
    }
    return null;
}

fn unresolvedSymbolHasSyntheticBoundary(objects: []const ObjectFile, symbol_name: []const u8) bool {
    const boundary = syntheticBoundaryForSymbol(symbol_name) orelse return false;
    if (boundary.optional()) return true;
    return hasSyntheticBoundarySection(objects, boundary);
}

fn hasSyntheticBoundarySection(objects: []const ObjectFile, boundary: addressing.Boundary) bool {
    for (objects) |object| {
        for (object.sections, 0..) |section, section_index| {
            if (!sectionIsAllocated(section)) continue;
            if (section.size == 0) continue;
            if (sectionDiscarded(object, section_index)) continue;
            if (foldedSection(object, section_index) != null) continue;
            if (boundarySectionNameMatches(boundary, sectionNameOrEmpty(object, section_index))) return true;
        }
    }
    return false;
}

fn objectsHaveSizeRelocations(objects: []const ObjectFile) bool {
    for (objects) |object| {
        if (object.machine != .X86_64) continue;
        for (object.section_relocations) |rels| {
            for (rels) |entry| {
                const rel_type = entry.relocationType();
                if (rel_type == @backingInt(std.elf.R_X86_64.SIZE32) or rel_type == @backingInt(std.elf.R_X86_64.SIZE64)) return true;
            }
        }
    }
    return false;
}

fn addContributionRecords(
    manifest_builder: *incremental.Builder,
    scratch: Allocator,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    options: model.LinkOptions,
) model.Error!void {
    const output_name_ids = try scratch.alloc(u32, output_sections.len);
    defer scratch.free(output_name_ids);
    @memset(output_name_ids, std.math.maxInt(u32));

    var total_contributions: usize = 0;
    var total_name_bytes: usize = 0;
    for (objects, 0..) |object, object_index| {
        const object_layout = layouts[object_index];
        for (object.sections, 0..) |_, section_index| {
            if (contributionAt(object_layout.sections, section_index) == null) continue;
            total_contributions += 1;
            total_name_bytes += sectionNameOrEmpty(object, section_index).len;
        }
        if (object_layout.common_symbols.len != 0) {
            for (object.symbols, 0..) |symbol, symbol_index| {
                if (contributionAt(object_layout.common_symbols, symbol_index) == null) continue;
                total_contributions += 1;
                total_name_bytes += symbol.name.len;
            }
        }
    }
    try manifest_builder.ensureContributionCapacity(total_contributions, total_contributions + objects.len, total_name_bytes);

    for (objects, 0..) |object, object_index| {
        try addDiscardedSectionRecords(manifest_builder, object);

        const object_layout = layouts[object_index];
        const input_name_id = try manifest_builder.internString(object.name);
        for (object.sections, 0..) |_, section_index| {
            const contribution = contributionAt(object_layout.sections, section_index) orelse continue;
            const out_idx = contribution.outputIndex();
            const output = output_sections[out_idx];
            if (output_name_ids[out_idx] == std.math.maxInt(u32)) {
                output_name_ids[out_idx] = try manifest_builder.internString(output.name());
            }
            const name = try sectionName(object, section_index);
            const recorded_reserve = if (options.incremental_reserve_strategy == .bucket and
                !output.isAllocated() and
                !output.isNoBits() and
                output.reserved_size >= contribution.offset + contribution.size and
                contribution.offset + contribution.size == output.file_size)
                output.reserved_size - contribution.offset
            else
                contribution.reserved_size;
            const content_hash = try elf.relink.sectionContentHash(object, section_index);
            try manifest_builder.addContributionWithIds(
                input_name_id,
                object.input_index,
                .section,
                name,
                @intCast(section_index),
                output_name_ids[out_idx],
                output.address + contribution.offset,
                output.file_offset + contribution.offset,
                contribution.size,
                if (output.isNoBits()) 0 else contribution.size,
                content_hash,
                recorded_reserve,
                contribution.alignment,
            );
        }
        if (object_layout.common_symbols.len != 0) {
            for (object.symbols, 0..) |symbol, symbol_index| {
                const contribution = contributionAt(object_layout.common_symbols, symbol_index) orelse continue;
                const out_idx = contribution.outputIndex();
                const output = output_sections[out_idx];
                if (output_name_ids[out_idx] == std.math.maxInt(u32)) {
                    output_name_ids[out_idx] = try manifest_builder.internString(output.name());
                }
                try manifest_builder.addContributionWithIds(
                    input_name_id,
                    object.input_index,
                    .common_symbol,
                    symbol.name,
                    @intCast(symbol_index),
                    output_name_ids[out_idx],
                    output.address + contribution.offset,
                    output.file_offset + contribution.offset,
                    contribution.size,
                    if (output.isNoBits()) 0 else contribution.size,
                    0,
                    contribution.reserved_size,
                    contribution.alignment,
                );
            }
        }
    }
}

fn addExternalTargetRecords(
    manifest_builder: *incremental.Builder,
    scratch: Allocator,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    global_symbol_refs: []const SymbolRef,
    symbol_addresses: *SymbolAddressCache,
) model.Error!void {
    for (global_symbol_refs) |current_ref| {
        const object = objects[current_ref.object_index];
        const symbol = object.symbols[current_ref.symbol_index];
        if (section_state.symbolSectionDiscarded(object, symbol)) continue;
        const resolved_address = addressing.relocationAddress(
            .serial,
            objects,
            layouts,
            output_sections,
            globals,
            symbol_addresses,
            current_ref.object_index,
            current_ref.symbol_index,
        ) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => continue,
        };
        try manifest_builder.addExternalTarget(symbol.name, resolved_address, symbol.size);
    }

    var recorded_boundaries: std.StringHashMapUnmanaged(void) = .{};
    defer recorded_boundaries.deinit(scratch);
    for (objects) |object| {
        for (object.symbols) |symbol| {
            if (!symbol.isUndefined()) continue;
            if (symbol.name.len == 0) continue;
            if (globals.contains(symbol.name)) continue;
            const symbol_boundary = addressing.boundaryForSymbol(symbol.name) orelse continue;
            const boundary_address = symbol_addresses.syntheticBoundaryAddress(symbol_boundary) orelse continue;
            const gop = try recorded_boundaries.getOrPut(scratch, symbol.name);
            if (gop.found_existing) continue;
            try manifest_builder.addExternalTarget(symbol.name, boundary_address, 0);
        }
    }
}

fn addGotEntryRecords(
    manifest_builder: *incremental.Builder,
    objects: []const ObjectFile,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    got_layout: layout.GotLayout,
) model.Error!void {
    if (got_layout.entries.len == 0) return;
    const got = layout.fixedSectionConst(output_sections, .got);
    for (got_layout.entries) |entry| {
        if (entry.ref.object_index >= objects.len) continue;
        const object = objects[entry.ref.object_index];
        if (entry.ref.symbol_index >= object.symbols.len) continue;
        const symbol = object.symbols[entry.ref.symbol_index];
        const unified_name = unified: {
            if (symbol.name.len == 0) break :unified "";
            const global = globals.get(symbol.name) orelse break :unified "";
            if (!global.ref.eql(entry.ref)) break :unified "";
            break :unified symbol.name;
        };
        const ordinal = std.math.cast(u32, entry.ref.symbol_index) orelse continue;
        try manifest_builder.addGotEntry(
            object.input_index,
            object.name,
            ordinal,
            unified_name,
            got.address + entry.offset,
        );
    }
}

fn addMergePieceRecords(
    manifest_builder: *incremental.Builder,
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
) model.Error!void {
    for (objects, 0..) |object, object_index| {
        const merge_sections = layouts[object_index].merge_sections;
        for (merge_sections, 0..) |merge_section, section_index| {
            if (!merge_section.isPresent()) continue;
            const ordinal = std.math.cast(u32, section_index) orelse continue;
            for (merge_section.pieces) |piece| {
                const output = output_sections[piece.contribution.outputIndex()];
                try manifest_builder.addMergePiece(
                    object.input_index,
                    object.name,
                    ordinal,
                    piece.input_offset,
                    piece.size,
                    output.address + piece.contribution.offset + piece.output_intra_offset,
                );
            }
        }
    }
}

fn addDiscardedSectionRecords(
    manifest_builder: *incremental.Builder,
    object: ObjectFile,
) model.Error!void {
    for (object.sections, 0..) |section, section_index| {
        if ((section.flags & std.elf.SHF_ALLOC) == 0 or section.size == 0) continue;

        const reason: incremental.DiscardReason = if (foldedSection(object, section_index) != null)
            .identical_code_folded
        else if (sectionDiscarded(object, section_index))
            .discarded
        else
            continue;

        try manifest_builder.addDiscardedContribution(
            object.name,
            object.input_index,
            try sectionName(object, section_index),
            @intCast(section_index),
            reason,
            section.size,
            @max(section.alignment, 1),
        );
    }
}

fn linkRelocatable(
    allocator: Allocator,
    inputs: []const model.Input,
    options: model.LinkOptions,
) model.Error!root.LinkedImage {
    if ((options.target.architecture != .x86_64 and options.target.architecture != .aarch64) or options.target.endianness != .little) {
        return error.UnsupportedArchitecture;
    }
    const expected_machine: std.elf.EM = if (options.target.architecture == .aarch64) .AARCH64 else .X86_64;
    if (inputs.len == 0) return error.NoAllocSections;

    var scratch_state = std.heap.ArenaAllocator.init(allocator);
    defer scratch_state.deinit();
    const scratch = scratch_state.allocator();

    var manifest_builder = try incremental.Builder.init(allocator, options);
    errdefer manifest_builder.deinit();
    for (inputs) |input| try manifest_builder.addInput(input);

    const parsed = try scratch.alloc(ObjectFile, inputs.len);
    for (inputs, parsed) |input, *dst| {
        dst.* = try parseObjectWithOptions(scratch, input, .{});
        if (dst.machine != expected_machine) return error.UnsupportedArchitecture;
    }

    const OutSec = struct {
        name: []const u8,
        section_type: u32,
        flags: u64,
        alignment: u64,
        bytes: std.ArrayListUnmanaged(u8) = .empty,
        size: u64 = 0,
        entry_size: u64 = 0,
    };
    const OutSecKey = struct {
        name: []const u8,
        section_type: u32,
        flags: u64,
    };
    const OutSecKeyContext = struct {
        pub fn hash(_: @This(), key: OutSecKey) u64 {
            var h = std.hash.Wyhash.init(0);
            h.update(key.name);
            h.update(std.mem.asBytes(&key.section_type));
            h.update(std.mem.asBytes(&key.flags));
            return h.final();
        }

        pub fn eql(_: @This(), a: OutSecKey, b: OutSecKey) bool {
            return a.section_type == b.section_type and
                a.flags == b.flags and
                std.mem.eql(u8, a.name, b.name);
        }
    };
    const SecMapEntry = struct {
        out_idx: ?u32 = null,
        base_offset: u64 = 0,
    };

    var out_secs = std.ArrayListUnmanaged(OutSec).empty;
    var out_sec_map = std.HashMapUnmanaged(OutSecKey, u32, OutSecKeyContext, std.hash_map.default_max_load_percentage).empty;
    var sec_maps = try scratch.alloc([]SecMapEntry, parsed.len);

    for (parsed, 0..) |obj, oi| {
        sec_maps[oi] = try scratch.alloc(SecMapEntry, obj.sections.len);
        @memset(sec_maps[oi], .{});
        for (obj.sections, 0..) |sec, si| {
            if (si == 0) continue;
            if (sec.section_type == std.elf.SHT_NULL or
                sec.section_type == std.elf.SHT_SYMTAB or
                sec.section_type == std.elf.SHT_STRTAB or
                sec.section_type == std.elf.SHT_RELA or
                sec.section_type == std.elf.SHT_REL or
                sec.section_type == std.elf.SHT_GROUP or
                sec.section_type == std.elf.SHT_SYMTAB_SHNDX) continue;
            const name = sectionNameOrEmpty(obj, si);
            const is_gnu_stack = std.mem.eql(u8, name, ".note.GNU-stack");
            const key = OutSecKey{
                .name = name,
                .section_type = sec.section_type,
                .flags = sec.flags,
            };
            const target_idx = out_sec_map.get(key);
            const out_idx: u32 = target_idx orelse blk: {
                const idx = std.math.cast(u32, out_secs.items.len) orelse return error.TooManySections;
                try out_secs.append(scratch, .{
                    .name = name,
                    .section_type = sec.section_type,
                    .flags = sec.flags,
                    .alignment = @max(sec.alignment, 1),
                    .entry_size = sec.entry_size,
                });
                try out_sec_map.put(scratch, key, idx);
                break :blk idx;
            };
            if (is_gnu_stack and target_idx != null) {
                sec_maps[oi][si] = .{ .out_idx = out_idx, .base_offset = 0 };
                continue;
            }
            var dst = &out_secs.items[out_idx];
            const al = @max(sec.alignment, 1);
            if (al > dst.alignment) dst.alignment = al;
            const base = std.mem.alignForward(u64, dst.size, al);
            if (sec.section_type != std.elf.SHT_NOBITS) {
                if (base > dst.bytes.items.len) {
                    const pad_byte: u8 = if ((sec.flags & std.elf.SHF_EXECINSTR) != 0) 0x90 else 0;
                    try dst.bytes.appendNTimes(scratch, pad_byte, @intCast(base - dst.bytes.items.len));
                }
                const data = try format.sectionBytes(obj.bytes, sec);
                try dst.bytes.appendSlice(scratch, data);
                dst.size = dst.bytes.items.len;
            } else {
                dst.size = base + sec.size;
            }
            sec_maps[oi][si] = .{ .out_idx = out_idx, .base_offset = base };
        }
    }

    var out_syms = std.ArrayListUnmanaged(elf.object.Symbol).empty;
    for (0..out_secs.items.len) |i| {
        try out_syms.append(scratch, elf.object.Symbol.section(@intCast(i + 1)));
    }

    var sym_maps = try scratch.alloc([]u32, parsed.len);
    var sym_sec_deltas = try scratch.alloc([]i64, parsed.len);
    for (parsed, 0..) |obj, oi| {
        sym_maps[oi] = try scratch.alloc(u32, obj.symbols.len);
        @memset(sym_maps[oi], 0);
        sym_sec_deltas[oi] = try scratch.alloc(i64, obj.symbols.len);
        @memset(sym_sec_deltas[oi], 0);
    }

    for (parsed, 0..) |obj, oi| {
        for (obj.symbols, 0..) |sym, si| {
            if (si == 0) continue;
            if (sym.binding() != std.elf.STB_LOCAL) continue;
            if (sym.kind() == std.elf.STT_SECTION) {
                if (sym.definedSectionIndex(sec_maps[oi].len)) |sec_idx| {
                    if (sec_maps[oi][sec_idx].out_idx) |out_idx| {
                        sym_maps[oi][si] = out_idx + 1;
                        sym_sec_deltas[oi][si] = @intCast(sec_maps[oi][sec_idx].base_offset);
                    }
                }
                continue;
            }
            if (sym.kind() == std.elf.STT_FILE or sym.isUndefined()) continue;
            var shndx: u32 = sym.section_index;
            var extended_section = false;
            var val: u64 = sym.value;
            if (!sym.isSpecialSection()) {
                const sec_idx = sym.definedSectionIndex(sec_maps[oi].len) orelse continue;
                const mapped = sec_maps[oi][sec_idx];
                const out_idx = mapped.out_idx orelse continue;
                shndx = out_idx + 1;
                extended_section = shndx >= std.elf.SHN_LORESERVE;
                val += mapped.base_offset;
            }
            const out_sym_idx: u32 = @intCast(out_syms.items.len + 1);
            try out_syms.append(scratch, .{
                .name = sym.name,
                .binding = std.elf.STB_LOCAL,
                .kind = sym.kind(),
                .other = sym.other,
                .section_index = shndx,
                .extended_section = extended_section,
                .value = val,
                .size = sym.size,
            });
            sym_maps[oi][si] = out_sym_idx;
        }
    }

    const GlobalEntry = struct {
        out_sym_idx: u32,
        defined: bool,
        weak: bool,
    };
    var global_map: std.StringHashMapUnmanaged(GlobalEntry) = .{};

    for (parsed, 0..) |obj, oi| {
        for (obj.symbols, 0..) |sym, si| {
            if (si == 0 or sym.binding() == std.elf.STB_LOCAL) continue;
            if (sym.name.len == 0) continue;
            const is_def = !sym.isUndefined();
            const is_weak = sym.binding() == std.elf.STB_WEAK;
            var shndx: u32 = std.elf.SHN_UNDEF;
            var extended_section = false;
            var val: u64 = 0;
            if (is_def) {
                if (sym.isAbsolute() or sym.isCommon()) {
                    shndx = sym.section_index;
                    val = sym.value;
                } else if (sym.definedSectionIndex(sec_maps[oi].len)) |sec_idx| {
                    const mapped = sec_maps[oi][sec_idx];
                    if (mapped.out_idx) |out_idx| {
                        shndx = out_idx + 1;
                        extended_section = shndx >= std.elf.SHN_LORESERVE;
                        val = sym.value + mapped.base_offset;
                    } else continue;
                } else continue;
            }
            const gop = try global_map.getOrPut(scratch, sym.name);
            if (!gop.found_existing) {
                const out_sym_idx: u32 = @intCast(out_syms.items.len + 1);
                try out_syms.append(scratch, .{
                    .name = sym.name,
                    .binding = sym.binding(),
                    .kind = sym.kind(),
                    .other = sym.other,
                    .section_index = shndx,
                    .extended_section = extended_section,
                    .value = val,
                    .size = if (is_def) sym.size else 0,
                });
                gop.value_ptr.* = .{ .out_sym_idx = out_sym_idx, .defined = is_def, .weak = is_weak };
            } else if (is_def and (!gop.value_ptr.defined or (gop.value_ptr.weak and !is_weak))) {
                out_syms.items[gop.value_ptr.out_sym_idx - 1] = .{
                    .name = sym.name,
                    .binding = sym.binding(),
                    .kind = sym.kind(),
                    .other = sym.other,
                    .section_index = shndx,
                    .extended_section = extended_section,
                    .value = val,
                    .size = sym.size,
                };
                gop.value_ptr.defined = true;
                gop.value_ptr.weak = is_weak;
            }
            sym_maps[oi][si] = gop.value_ptr.out_sym_idx;
        }
    }

    var out_relocs = std.ArrayListUnmanaged(elf.object.Relocation).empty;
    for (parsed, 0..) |obj, oi| {
        for (0..obj.sections.len) |si| {
            const mapped = sec_maps[oi][si];
            const out_idx = mapped.out_idx orelse continue;
            for (obj.relocationsForSection(si)) |rel| {
                const in_sym = rel.symbolIndex();
                if (in_sym >= sym_maps[oi].len) return error.InvalidObject;
                const out_sym = sym_maps[oi][in_sym];
                try out_relocs.append(scratch, .{
                    .section = out_idx + 1,
                    .offset = mapped.base_offset + rel.offset,
                    .symbol = out_sym,
                    .type = rel.relocationType(),
                    .addend = rel.addend + sym_sec_deltas[oi][in_sym],
                });
            }
        }
    }

    const desc_secs = try scratch.alloc(elf.object.Section, out_secs.items.len);
    for (out_secs.items, desc_secs) |s, *d| {
        d.* = .{
            .name = s.name,
            .section_type = s.section_type,
            .flags = s.flags,
            .alignment = s.alignment,
            .bytes = s.bytes.items,
            .size = s.size,
            .entry_size = s.entry_size,
        };
    }

    const bytes = elf.object.build(allocator, .{
        .header = .{ .type = .REL, .machine = expected_machine },
        .sections = desc_secs,
        .symbols = out_syms.items,
        .relocations = out_relocs.items,
    }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return error.InvalidObject,
    };
    errdefer allocator.free(bytes);

    return .{
        .bytes = bytes,
        .manifest = try manifest_builder.finish(),
    };
}

fn resolveEntry(
    objects: []const ObjectFile,
    layouts: []const ObjectLayout,
    output_sections: []const OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    symbol_addresses: *SymbolAddressCache,
    entry_symbol: []const u8,
) model.Error!u64 {
    const global = globals.get(entry_symbol) orelse return error.MissingEntrySymbol;
    return symbolAddress(.serial, objects, layouts, output_sections, globals, symbol_addresses, global.ref.object_index, global.ref.symbol_index);
}
