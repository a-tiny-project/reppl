const std = @import("std");
const root = @import("../../../root.zig");
const elf = @import("../root.zig");

const Allocator = std.mem.Allocator;
const model = root.model;
const parallel = root.parallel;
const trace = root.trace;
const ObjectFile = elf.parser.ObjectFile;
const OutputSection = elf.layout.OutputSection;
const SectionContribution = elf.layout.SectionContribution;
const ObjectLayout = elf.layout.ObjectLayout;
const SymbolRef = elf.layout.SymbolRef;
const GlobalSymbol = elf.layout.GlobalSymbol;
const OutputSectionKind = elf.output_section.OutputSectionKind;
const SectionHeader = elf.format.SectionHeader;
const Symbol = elf.format.Symbol;
const output_section_count = elf.output_section.output_section_count;
const debugOutputIndexForName = elf.output_section.debugOutputIndexForName;
const outputIndexForAlloc = elf.output_section.indexForAllocatedNamed;
const outputIndexForFixedMerge = elf.output_section.indexForAllocated;
const isAllocPayloadSection = elf.output_section.isAllocatedPayloadType;
const sectionIsAllocated = elf.format.sectionIsAllocated;
const sectionNameOrEmpty = elf.parser.sectionNameOrEmpty;
const validateAlignment = elf.format.validateAlignment;
const alignForwardU64 = elf.format.alignForwardU64;
const contributionReserveSize = elf.layout.contributionReserveSize;
const Runs = elf.layout.runs.Runs;

const parallel_section_threshold = 4096;

const Class = enum(u8) {
    none,
    empty_alloc,
    payload,
    member,
    ehframe,
    fixed_merge,
    string_merge,
};

const Classification = struct {
    classes: []Class,
    outputs: []u32,
    merge_flags: []bool,
    object_bases: []usize,
};

const WalkFailure = struct {
    object_index: usize = std.math.maxInt(usize),
    section_index: usize = 0,
    err: ?model.Error = null,

    fn found(self: WalkFailure) bool {
        return self.err != null;
    }

    fn before(self: WalkFailure, other: WalkFailure) bool {
        if (self.object_index != other.object_index) return self.object_index < other.object_index;
        return self.section_index < other.section_index;
    }
};

const WalkFailures = parallel.FailureSlots(WalkFailure);

pub fn sections(
    allocator: Allocator,
    objects: []const ObjectFile,
    output_sections: *std.ArrayListUnmanaged(OutputSection),
    layouts: []ObjectLayout,
    section_contributions: []SectionContribution,
    layout_count: *usize,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    options: model.LinkOptions,
    has_ifuncs: bool,
    layout_script: ?elf.script.LayoutScript,
) model.Error!void {
    var string_merge: elf.merge.String = .{};
    defer string_merge.deinit(allocator);
    var eh_frame_scan: elf.ehframe.Scan = .{};
    defer eh_frame_scan.deinit(allocator);

    initObjectLayouts(objects, layouts, section_contributions);
    layout_count.* += objects.len;

    const classification = Classification{
        .classes = try allocator.alloc(Class, section_contributions.len),
        .outputs = try allocator.alloc(u32, section_contributions.len),
        .merge_flags = try allocator.alloc(bool, objects.len),
        .object_bases = try allocator.alloc(usize, objects.len),
    };
    defer {
        allocator.free(classification.object_bases);
        allocator.free(classification.merge_flags);
        allocator.free(classification.outputs);
        allocator.free(classification.classes);
    }
    var object_base: usize = 0;
    for (objects, 0..) |object, object_index| {
        classification.object_bases[object_index] = object_base;
        object_base += object.sections.len;
    }

    const classify_failure = run_classify: {
        const classify_phase = trace.product(.contribution_classification);
        defer classify_phase.end();
        break :run_classify try classify(allocator, objects, layouts, classification, options.max_link_jobs, .{
            .strip_debug = options.strip_debug,
            .relocated_at_link = options.isStaticExecutable() and !has_ifuncs,
        });
    };
    var runs: Runs = .{};
    defer runs.deinit(allocator);
    const runs_failure = try collectRuns(allocator, objects, classification, &runs, output_sections, layout_script);
    {
        const scan_phase = trace.product(.contribution_ehframe_scan);
        defer scan_phase.end();
        var eh_references: std.ArrayListUnmanaged(elf.ehframe.Scan.Reference) = .empty;
        defer eh_references.deinit(allocator);
        for (objects, 0..) |object, object_index| {
            const base = classification.object_bases[object_index];
            for (0..object.sections.len) |section_index| {
                if (classification.classes[base + section_index] != .ehframe) continue;
                try eh_references.append(allocator, .{
                    .object_index = @intCast(object_index),
                    .section_index = @intCast(section_index),
                });
            }
        }
        try eh_frame_scan.prepare(allocator, objects, layouts, globals, options, eh_references.items);
    }
    const register_failure = run_register: {
        const register_phase = trace.product(.contribution_merge_registration);
        defer register_phase.end();
        try reserveCommonSymbols(allocator, objects, layouts, globals);
        try reserveMergeLayouts(allocator, objects, layouts, classification);
        break :run_register try registerStringMerges(
            allocator,
            objects,
            layouts,
            classification,
            output_sections.items,
            &string_merge,
        );
    };
    const assign_failure = run_assign: {
        const assign_phase = trace.product(.contribution_chain_assignment);
        defer assign_phase.end();
        break :run_assign try assignChains(
            allocator,
            objects,
            layouts,
            classification,
            &runs,
            eh_frame_scan.pending.items,
            output_sections.items,
            globals,
            options,
            layout_script,
        );
    };

    const placed_failure = earliestWalkFailure(register_failure, assign_failure);
    if (earliestWalkFailure(earliestWalkFailure(classify_failure, runs_failure), placed_failure)) |failure| {
        return failure.err.?;
    }
    const finish_phase = trace.product(.contribution_string_merge);
    defer finish_phase.end();
    try string_merge.finish(allocator, output_sections.items, options);
}

fn collectRuns(
    allocator: Allocator,
    objects: []const ObjectFile,
    classification: Classification,
    runs: *Runs,
    output_sections: *std.ArrayListUnmanaged(OutputSection),
    layout_script: ?elf.script.LayoutScript,
) model.Error!?WalkFailure {
    for (objects, 0..) |object, object_index| {
        const object_base = classification.object_bases[object_index];
        for (object.sections, 0..) |section, section_index| {
            const flat = object_base + section_index;
            if (classification.classes[flat] != .member) continue;
            runs.add(
                allocator,
                sectionNameOrEmpty(object, section_index),
                @fromBackingInt(@intCast(classification.outputs[flat])),
                section,
                object_index,
                section_index,
            ) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return .{ .object_index = object_index, .section_index = section_index, .err = err },
            };
        }
    }
    runs.order();
    var fixed_map: [output_section_count]u32 = undefined;
    for (0..output_section_count) |index| fixed_map[index] = @intCast(index);
    const has_script_custom = if (layout_script) |parsed| parsed.hasCustomSections() else false;
    if (runs.named_set_count != 0 or has_script_custom) {
        var ordered = std.ArrayListUnmanaged(OutputSection).empty;
        errdefer ordered.deinit(allocator);
        const script_extra = if (layout_script) |parsed| parsed.rules.len else 0;
        try ordered.ensureTotalCapacity(allocator, output_sections.items.len + runs.named_set_count + script_extra);
        for (output_sections.items) |fixed| {
            const fixed_kind = fixed.kind.?;
            ordered.appendAssumeCapacity(fixed);
            for (runs.list.items) |*run| {
                if (!run.is_named_set) continue;
                if (run.placementAfter() != fixed_kind) continue;
                ordered.appendAssumeCapacity(OutputSection.initCustom(run.name, run.flags, run.section_type));
            }
        }
        if (layout_script) |parsed| {
            for (parsed.rules) |rule| {
                if (elf.script.fixedKindByName(rule.output_name) != null) continue;
                const placement_index = try findScriptPlacementIndex(ordered.items, rule.placement);
                const anchor_alignment = ordered.items[placement_index.anchor].alignment;
                const custom = OutputSection.initSyntheticPad(rule.output_name, rule.pad_bytes, anchor_alignment);
                try ordered.insert(allocator, placement_index.insert_at, custom);
            }
        }
        for (ordered.items, 0..) |section, index| {
            if (section.kind) |fixed_kind| {
                fixed_map[@backingInt(fixed_kind)] = @intCast(index);
            }
        }
        for (runs.list.items) |*run| {
            if (!run.is_named_set) continue;
            for (ordered.items, 0..) |section, index| {
                if (section.kind == null and std.mem.eql(u8, section.custom_name, run.name)) {
                    run.output_index = index;
                    break;
                }
            }
        }
        output_sections.deinit(allocator);
        output_sections.* = ordered;
        for (classification.classes, classification.outputs) |class, *out| {
            switch (class) {
                .payload, .empty_alloc, .fixed_merge, .ehframe => out.* = fixed_map[out.*],
                .none, .member, .string_merge => {},
            }
        }
    }
    if (layout_script) |parsed| {
        for (parsed.rules) |rule| {
            if (rule.pad_bytes == 0) continue;
            const fixed_kind = elf.script.fixedKindByName(rule.output_name) orelse continue;
            const out_idx = fixed_map[@backingInt(fixed_kind)];
            var target = &output_sections.items[out_idx];
            if (target.isNoBits()) {
                target.memory_size += rule.pad_bytes;
            } else {
                target.file_size += rule.pad_bytes;
                target.memory_size = target.file_size;
            }
        }
    }
    for (runs.list.items) |*run| {
        if (!run.is_named_set) run.output_index = fixed_map[@backingInt(run.kind)];
    }
    for (runs.members.items) |member| {
        const flat = classification.object_bases[member.object_index] + member.section_index;
        classification.outputs[flat] = @intCast(runs.outputIndex(member));
    }
    return null;
}

const ScriptPlacementIndex = struct {
    insert_at: usize,
    anchor: usize,
};

fn findScriptPlacementIndex(
    sections_slice: []const OutputSection,
    placement: elf.script.Placement,
) model.Error!ScriptPlacementIndex {
    switch (placement) {
        .in_place => return error.UnsupportedLinkerScript,
        .insert_before => |anchor| {
            for (sections_slice, 0..) |section, index| {
                if (std.mem.eql(u8, section.name(), anchor)) {
                    return .{ .insert_at = index, .anchor = index };
                }
            }
            return error.UnsupportedLinkerScript;
        },
        .insert_after => |anchor| {
            for (sections_slice, 0..) |section, index| {
                if (std.mem.eql(u8, section.name(), anchor)) {
                    return .{ .insert_at = index + 1, .anchor = index };
                }
            }
            return error.UnsupportedLinkerScript;
        },
    }
}

fn earliestWalkFailure(left: ?WalkFailure, right: ?WalkFailure) ?WalkFailure {
    const first = left orelse return right;
    const second = right orelse return left;
    return if (WalkFailure.before(first, second)) first else second;
}

const SectionPolicy = struct {
    strip_debug: bool,
    relocated_at_link: bool,
};

const ClassifyContext = struct {
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    classification: Classification,
    policy: SectionPolicy,
    failures: *WalkFailures,
};

fn classify(
    allocator: Allocator,
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    classification: Classification,
    max_link_jobs: usize,
    policy: SectionPolicy,
) model.Error!?WalkFailure {
    const workers = if (classification.classes.len >= parallel_section_threshold)
        parallel.chooseWorkers(objects.len, max_link_jobs)
    else
        1;

    var failures = try WalkFailures.init(allocator, workers, .{});
    defer failures.deinit(allocator);

    var context = ClassifyContext{
        .objects = objects,
        .layouts = layouts,
        .classification = classification,
        .policy = policy,
        .failures = &failures,
    };
    if (workers <= 1) {
        for (objects, 0..) |_, object_index| classifyObject(&context, 0, object_index);
    } else {
        parallel.forItems(objects.len, workers, &context, classifyObject);
    }
    return failures.earliest(WalkFailure.found, WalkFailure.before);
}

fn classifyObject(context: *ClassifyContext, worker: usize, object_index: usize) void {
    const object = context.objects[object_index];
    const object_base = context.classification.object_bases[object_index];
    const classes = context.classification.classes[object_base..][0..object.sections.len];
    const outputs = context.classification.outputs[object_base..][0..object.sections.len];
    const contributions = context.layouts[object_index].sections;
    var has_merge = false;

    for (object.sections, 0..) |section, section_index| {
        const class = classifySection(object, section, section_index, context.policy) catch |err| {
            recordWalkFailure(context.failures, worker, object_index, section_index, err);
            classes[section_index] = .none;
            outputs[section_index] = 0;
            contributions[section_index] = .{};
            continue;
        };
        classes[section_index] = class.class;
        outputs[section_index] = class.output;
        switch (class.class) {
            .none, .fixed_merge, .string_merge => contributions[section_index] = .{},
            .empty_alloc, .payload, .member, .ehframe => {},
        }
        if (class.class == .fixed_merge or class.class == .string_merge) has_merge = true;
    }
    context.classification.merge_flags[object_index] = has_merge;
}

fn recordWalkFailure(
    failures: *WalkFailures,
    worker: usize,
    object_index: usize,
    section_index: usize,
    err: model.Error,
) void {
    const failure = WalkFailure{
        .object_index = object_index,
        .section_index = section_index,
        .err = err,
    };
    const current = failures.items[worker];
    if (!current.found() or WalkFailure.before(failure, current)) {
        failures.record(worker, failure);
    }
}

const SectionClass = struct {
    class: Class,
    output: u8 = 0,
};

fn classifySection(
    object: ObjectFile,
    section: SectionHeader,
    section_index: usize,
    policy: SectionPolicy,
) model.Error!SectionClass {
    const discarded_sections = object.discarded_sections;
    if (discarded_sections.len != 0 and discarded_sections[section_index]) return .{ .class = .none };
    const folded_sections = object.folded_sections;
    if (folded_sections.len != 0 and folded_sections[section_index] != null) return .{ .class = .none };
    if (section.size == 0) {
        if (!sectionIsAllocated(section)) return .{ .class = .none };
        if (!isAllocPayloadSection(section.section_type)) return error.UnsupportedFormat;
        try validateAlignment(section.alignment);
        return allocClass(object, section, section_index, .empty_alloc, policy);
    }
    if ((section.flags & std.elf.SHF_ALLOC) == 0) {
        if (section.section_type != std.elf.SHT_PROGBITS) return .{ .class = .none };
        const name = sectionNameOrEmpty(object, section_index);
        const output_index = debugOutputIndexForName(name) orelse return .{ .class = .none };
        if (policy.strip_debug) return .{ .class = .none };
        try validateAlignment(section.alignment);
        if (elf.merge.string(section) and object.relocationsForSection(section_index).len == 0) {
            return .{ .class = .string_merge, .output = @intCast(output_index) };
        }
        return .{ .class = .payload, .output = @intCast(output_index) };
    }
    if (elf.ehframe.isSection(object, section_index, section) and object.relocationsForSection(section_index).len != 0) {
        try validateAlignment(section.alignment);
        return .{ .class = .ehframe, .output = @backingInt(OutputSectionKind.eh_frame) };
    }
    if (elf.addressing.isCIdentifier(sectionNameOrEmpty(object, section_index))) {
        return classifyAllocPayload(object, section, section_index, policy);
    }
    if (elf.merge.fixed(section)) {
        if (object.relocationsForSection(section_index).len != 0) {
            return classifyAllocPayload(object, section, section_index, policy);
        }
        return .{ .class = .fixed_merge, .output = @intCast(outputIndexForFixedMerge(section)) };
    }
    if (elf.merge.string(section)) {
        if (object.relocationsForSection(section_index).len != 0) {
            return classifyAllocPayload(object, section, section_index, policy);
        }
        return .{ .class = .string_merge, .output = @intCast(outputIndexForFixedMerge(section)) };
    }
    return classifyAllocPayload(object, section, section_index, policy);
}

fn classifyAllocPayload(
    object: ObjectFile,
    section: SectionHeader,
    section_index: usize,
    policy: SectionPolicy,
) model.Error!SectionClass {
    if (!isAllocPayloadSection(section.section_type)) return error.UnsupportedFormat;
    try validateAlignment(section.alignment);
    return allocClass(object, section, section_index, .payload, policy);
}

fn allocClass(object: ObjectFile, section: SectionHeader, section_index: usize, ordered: Class, policy: SectionPolicy) SectionClass {
    const name = sectionNameOrEmpty(object, section_index);
    const output_index = outputIndexForAlloc(section, name, policy.relocated_at_link);
    const member = elf.layout.runs.grouped(@fromBackingInt(@intCast(output_index)), name) and !elf.ehframe.isSection(object, section_index, section);
    return .{ .class = if (member) .member else ordered, .output = @intCast(output_index) };
}

fn reserveCommonSymbols(
    allocator: Allocator,
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
) model.Error!void {
    for (objects, 0..) |object, object_index| {
        if (!object.has_common_symbols) continue;
        for (object.symbols, 0..) |symbol, symbol_index| {
            if (!commonSymbolEligible(object_index, symbol, symbol_index, globals)) continue;
            _ = try ensureCommonSymbolLayouts(allocator, object, &layouts[object_index].common_symbols);
            break;
        }
    }
}

fn commonSymbolEligible(
    object_index: usize,
    symbol: Symbol,
    symbol_index: usize,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
) bool {
    if (!symbol.isCommon()) return false;
    if (symbol.name.len == 0) return true;
    const global = globals.get(symbol.name) orelse return false;
    const current_ref = SymbolRef{ .object_index = object_index, .symbol_index = symbol_index };
    return global.ref.eql(current_ref);
}

fn reserveMergeLayouts(
    allocator: Allocator,
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    classification: Classification,
) model.Error!void {
    for (objects, 0..) |object, object_index| {
        if (!classification.merge_flags[object_index]) continue;
        _ = try elf.merge.ensure(allocator, object, &layouts[object_index].merge_sections);
    }
}

fn registerStringMerges(
    allocator: Allocator,
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    classification: Classification,
    output_sections: []OutputSection,
    string_merge: *elf.merge.String,
) model.Error!?WalkFailure {
    for (objects, 0..) |object, object_index| {
        if (!classification.merge_flags[object_index]) continue;
        const object_base = classification.object_bases[object_index];
        const merge_sections = layouts[object_index].merge_sections;
        var merge_starts: elf.merge.StartIndex = .{};
        defer merge_starts.deinit(allocator);
        var use_merge_start_index: ?bool = null;
        for (object.sections, 0..) |section, section_index| {
            if (classification.classes[object_base + section_index] != .string_merge) continue;
            registerStringMerge(
                allocator,
                object,
                section,
                section_index,
                @intCast(classification.outputs[object_base + section_index]),
                &merge_starts,
                &use_merge_start_index,
                output_sections,
                string_merge,
                merge_sections,
            ) catch |err| {
                return WalkFailure{
                    .object_index = object_index,
                    .section_index = section_index,
                    .err = err,
                };
            };
        }
    }
    return null;
}

fn registerStringMerge(
    allocator: Allocator,
    object: ObjectFile,
    section: SectionHeader,
    section_index: usize,
    output_kind_index: u8,
    merge_starts: *elf.merge.StartIndex,
    use_merge_start_index: *?bool,
    output_sections: []OutputSection,
    string_merge: *elf.merge.String,
    merge_sections: []elf.layout.MergeSectionLayout,
) model.Error!void {
    if (use_merge_start_index.* == null) use_merge_start_index.* = elf.merge.shouldIndexStarts(object);
    const external_starts = if (use_merge_start_index.*.?)
        try merge_starts.forSection(allocator, object, section_index)
    else
        try elf.merge.collectStarts(allocator, object, section_index);
    defer if (!use_merge_start_index.*.? and external_starts.len != 0) allocator.free(external_starts);
    try string_merge.register(
        allocator,
        object,
        section,
        section_index,
        output_kind_index,
        external_starts,
        output_sections,
        &merge_sections[section_index],
    );
}

const OrderedContribution = struct {
    output_index: usize,
    bucket: usize,
    object_index: usize,
    section_index: usize,
    is_empty: bool,

    fn lessThan(_: void, left: OrderedContribution, right: OrderedContribution) bool {
        if (left.output_index != right.output_index) return left.output_index < right.output_index;
        if (left.bucket != right.bucket) return left.bucket < right.bucket;
        if (left.object_index != right.object_index) return left.object_index < right.object_index;
        return left.section_index < right.section_index;
    }
};

fn assignChains(
    allocator: Allocator,
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    classification: Classification,
    runs: *const Runs,
    eh_pending: []const elf.ehframe.Scan.Pending,
    output_sections: []OutputSection,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    options: model.LinkOptions,
    layout_script: ?elf.script.LayoutScript,
) model.Error!?WalkFailure {
    var has_merge = false;
    for (classification.merge_flags) |flag| {
        if (flag) {
            has_merge = true;
            break;
        }
    }
    var fixed_merges: []elf.merge.Fixed = &.{};
    if (has_merge) {
        fixed_merges = try allocator.alloc(elf.merge.Fixed, output_sections.len);
        @memset(fixed_merges, .{});
    }
    defer {
        for (fixed_merges) |*merge| merge.deinit(allocator);
        if (fixed_merges.len != 0) allocator.free(fixed_merges);
    }

    var rule_by_output: []?elf.script.SectionRule = &.{};
    if (layout_script) |parsed| {
        if (parsed.hasOrderingRules()) {
            rule_by_output = try allocator.alloc(?elf.script.SectionRule, output_sections.len);
            @memset(rule_by_output, null);
            for (parsed.rules) |rule| {
                if (rule.input_patterns.len == 0) continue;
                for (output_sections, 0..) |output, index| {
                    if (std.mem.eql(u8, output.name(), rule.output_name)) {
                        rule_by_output[index] = rule;
                        break;
                    }
                }
            }
        }
    }
    defer if (rule_by_output.len != 0) allocator.free(rule_by_output);

    var ordered_contributions: std.ArrayListUnmanaged(OrderedContribution) = .empty;
    defer ordered_contributions.deinit(allocator);

    var eh_cursor: usize = 0;
    for (objects, 0..) |object, object_index| {
        const object_base = classification.object_bases[object_index];
        const contributions = layouts[object_index].sections;
        for (object.sections, 0..) |section, section_index| {
            const flat = object_base + section_index;
            switch (classification.classes[flat]) {
                .ehframe => {
                    const entry = eh_pending[eh_cursor];
                    std.debug.assert(entry.object_index == object_index);
                    std.debug.assert(entry.section_index == section_index);
                    eh_cursor += 1;
                    assignEhFrameSection(output_sections, entry, section, section_index, contributions, options) catch |err| {
                        return .{ .object_index = object_index, .section_index = section_index, .err = err };
                    };
                },
                .payload => {
                    const chain_index: usize = classification.outputs[flat];
                    if (rule_by_output.len != 0) {
                        if (rule_by_output[chain_index]) |rule| {
                            try ordered_contributions.append(allocator, .{
                                .output_index = chain_index,
                                .bucket = rule.matchBucket(sectionNameOrEmpty(object, section_index)),
                                .object_index = object_index,
                                .section_index = section_index,
                                .is_empty = false,
                            });
                            continue;
                        }
                    }
                    payloadSection(output_sections, contributions, section, section_index, chain_index, options) catch |err| {
                        return .{ .object_index = object_index, .section_index = section_index, .err = err };
                    };
                },
                .empty_alloc => {
                    const chain_index: usize = classification.outputs[flat];
                    if (rule_by_output.len != 0) {
                        if (rule_by_output[chain_index]) |rule| {
                            try ordered_contributions.append(allocator, .{
                                .output_index = chain_index,
                                .bucket = rule.matchBucket(sectionNameOrEmpty(object, section_index)),
                                .object_index = object_index,
                                .section_index = section_index,
                                .is_empty = true,
                            });
                            continue;
                        }
                    }
                    emptyAllocSection(output_sections, contributions, section, section_index, chain_index) catch |err| {
                        return .{ .object_index = object_index, .section_index = section_index, .err = err };
                    };
                },
                .fixed_merge => {
                    const chain_index: usize = classification.outputs[flat];
                    fixed_merges[chain_index].collect(
                        allocator,
                        object,
                        section,
                        section_index,
                        output_sections,
                        layouts[object_index].merge_sections,
                        options,
                    ) catch |err| {
                        return .{ .object_index = object_index, .section_index = section_index, .err = err };
                    };
                },
                .none, .member, .string_merge => {},
            }
        }
        if (object.has_common_symbols and layouts[object_index].common_symbols.len != 0) {
            commonSymbols(
                object,
                object_index,
                output_sections,
                layouts[object_index].common_symbols,
                globals,
                options,
            ) catch |err| {
                return .{ .object_index = object_index, .section_index = object.sections.len, .err = err };
            };
        }
    }

    if (ordered_contributions.items.len != 0) {
        std.mem.sortUnstable(OrderedContribution, ordered_contributions.items, {}, OrderedContribution.lessThan);
        for (ordered_contributions.items) |item| {
            const section = objects[item.object_index].sections[item.section_index];
            const contributions = layouts[item.object_index].sections;
            if (item.is_empty) {
                emptyAllocSection(output_sections, contributions, section, item.section_index, item.output_index) catch |err| {
                    return .{ .object_index = item.object_index, .section_index = item.section_index, .err = err };
                };
            } else {
                payloadSection(output_sections, contributions, section, item.section_index, item.output_index, options) catch |err| {
                    return .{ .object_index = item.object_index, .section_index = item.section_index, .err = err };
                };
            }
            contributions[item.section_index].in_run = true;
        }
    }

    for (runs.members.items) |member| {
        const chain_index = runs.outputIndex(member);
        const section = objects[member.object_index].sections[member.section_index];
        const contributions = layouts[member.object_index].sections;
        memberSection(output_sections, contributions, section, member.section_index, chain_index) catch |err| {
            return .{ .object_index = member.object_index, .section_index = member.section_index, .err = err };
        };
    }
    return null;
}

fn assignEhFrameSection(
    output_sections: []OutputSection,
    entry: elf.ehframe.Scan.Pending,
    section: SectionHeader,
    section_index: usize,
    contributions: []SectionContribution,
    options: model.LinkOptions,
) model.Error!void {
    try entry.failure;
    try elf.ehframe.section.assign(
        output_sections,
        contributions,
        section,
        section_index,
        entry.output_size,
        options,
    );
}

fn initObjectLayouts(
    objects: []const ObjectFile,
    layouts: []ObjectLayout,
    section_contributions: []SectionContribution,
) void {
    var section_contribution_cursor: usize = 0;
    for (objects, 0..) |object, object_index| {
        const next_cursor = section_contribution_cursor + object.sections.len;
        layouts[object_index] = .{
            .sections = section_contributions[section_contribution_cursor..next_cursor],
            .common_symbols = &.{},
            .merge_sections = &.{},
            .eh_frame_sections = &.{},
        };
        section_contribution_cursor = next_cursor;
    }
    std.debug.assert(section_contribution_cursor == section_contributions.len);
}

pub fn countObjectSections(objects: []const ObjectFile) model.Error!usize {
    var total: usize = 0;
    for (objects) |object| {
        if (object.sections.len > std.math.maxInt(usize) - total) return error.InvalidObject;
        total += object.sections.len;
    }
    return total;
}

fn emptyAllocSection(
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    section: SectionHeader,
    section_index: usize,
    output_index: usize,
) model.Error!void {
    var output = &output_sections[output_index];
    try validateAlignment(section.alignment);
    const alignment = @max(section.alignment, 1);
    output.alignment = @max(output.alignment, alignment);
    const offset = if (output.isNoBits())
        alignForwardU64(output.memory_size, alignment)
    else
        alignForwardU64(output.file_size, alignment);
    contributions[section_index] = SectionContribution.init(output_index, offset, 0, 0, alignment);
}

fn payloadSize(
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    section: SectionHeader,
    section_index: usize,
    output_index: usize,
    size: u64,
    options: model.LinkOptions,
) model.Error!void {
    try validateAlignment(section.alignment);
    const alignment = @max(section.alignment, 1);
    const reserved_size = if (output_sections[output_index].reservesAfterContributions()) contributionReserveSize(size, alignment, options) else size;
    try place(output_sections, contributions, section, section_index, output_index, size, reserved_size);
}

fn memberSection(
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    section: SectionHeader,
    section_index: usize,
    output_index: usize,
) model.Error!void {
    if (section.size == 0) {
        try emptyAllocSection(output_sections, contributions, section, section_index, output_index);
    } else {
        try validateAlignment(section.alignment);
        try place(output_sections, contributions, section, section_index, output_index, section.size, section.size);
    }
    contributions[section_index].in_run = true;
}

fn place(
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    section: SectionHeader,
    section_index: usize,
    output_index: usize,
    size: u64,
    reserved_size: u64,
) model.Error!void {
    var output = &output_sections[output_index];
    output.alignment = @max(output.alignment, @max(section.alignment, 1));
    const alignment = @max(section.alignment, 1);
    const aligned_offset = if (output.isNoBits())
        alignForwardU64(output.memory_size, alignment)
    else
        alignForwardU64(output.file_size, alignment);
    contributions[section_index] = SectionContribution.init(
        output_index,
        aligned_offset,
        size,
        reserved_size,
        alignment,
    );

    if (output.isNoBits()) {
        output.memory_size = aligned_offset + reserved_size;
    } else {
        output.file_size = aligned_offset + reserved_size;
        output.memory_size = output.file_size;
    }
}

fn payloadSection(
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    section: SectionHeader,
    section_index: usize,
    output_index: usize,
    options: model.LinkOptions,
) model.Error!void {
    try payloadSize(output_sections, contributions, section, section_index, output_index, section.size, options);
}

fn commonSymbols(
    object: ObjectFile,
    object_index: usize,
    output_sections: []OutputSection,
    contributions: []SectionContribution,
    globals: *const std.StringHashMapUnmanaged(GlobalSymbol),
    options: model.LinkOptions,
) model.Error!void {
    const output_index = elf.layout.fixedSectionIndex(output_sections, .bss);
    for (object.symbols, 0..) |symbol, symbol_index| {
        if (!commonSymbolEligible(object_index, symbol, symbol_index, globals)) continue;

        const merged = if (symbol.name.len == 0) 0 else if (globals.get(symbol.name)) |global| global.common_alignment else 0;
        const alignment = @max(symbol.value, merged, 1);
        try validateAlignment(alignment);
        var output = &output_sections[output_index];
        output.alignment = @max(output.alignment, alignment);
        const aligned_offset = alignForwardU64(output.memory_size, alignment);
        const reserved_size = contributionReserveSize(symbol.size, alignment, options);
        contributions[symbol_index] = SectionContribution.init(
            output_index,
            aligned_offset,
            symbol.size,
            reserved_size,
            alignment,
        );
        output.memory_size = aligned_offset + reserved_size;
    }
}

fn ensureCommonSymbolLayouts(
    allocator: Allocator,
    object: ObjectFile,
    common_symbols: *[]SectionContribution,
) Allocator.Error![]SectionContribution {
    if (common_symbols.*.len != 0) return common_symbols.*;
    const symbols = try allocator.alloc(SectionContribution, object.symbols.len);
    @memset(symbols, .{});
    common_symbols.* = symbols;
    return symbols;
}
