const std = @import("std");
const allocators = @import("alloc");
const root = @import("../../../root.zig");
const parser = @import("../parser.zig");
const context_mod = @import("context.zig");
const hash = @import("hash.zig");

const Allocator = std.mem.Allocator;
const archive = root.archive;
const incremental = root.incremental;
const model = root.model;
const parallel = root.parallel;
const InputChanges = incremental.InputChanges;
const Manifest = incremental.Manifest;
const ObjectFile = parser.ObjectFile;
const DirectRelocationContext = context_mod.DirectRelocationContext;

const DirectArchiveMemberRecord = struct {
    member: archive.Member,
    ambiguous: bool = false,
};

const DirectArchiveMemberMap = std.StringHashMapUnmanaged(DirectArchiveMemberRecord);

pub const DirectArchiveMemberIndex = struct {
    members: DirectArchiveMemberMap = .{},

    pub fn init(allocator: Allocator, members: []const archive.Member) Allocator.Error!DirectArchiveMemberIndex {
        var index: DirectArchiveMemberIndex = .{};
        errdefer index.deinit(allocator);
        try index.members.ensureTotalCapacity(allocator, @intCast(members.len));
        for (members) |member| {
            const gop = index.members.getOrPutAssumeCapacity(member.name);
            if (gop.found_existing) {
                gop.value_ptr.ambiguous = true;
            } else {
                gop.value_ptr.* = .{ .member = member };
            }
        }
        return index;
    }

    pub fn deinit(self: *DirectArchiveMemberIndex, allocator: Allocator) void {
        self.members.deinit(allocator);
        self.* = .{};
    }

    pub fn uniqueMember(self: DirectArchiveMemberIndex, name: []const u8) ?archive.Member {
        const indexed = self.members.get(name) orelse return null;
        if (indexed.ambiguous) return null;
        return indexed.member;
    }
};

const ProvenInputTask = struct {
    recorded_index: usize,
    current_index: usize,
    proven: bool = true,
    member_updates: std.ArrayListUnmanaged(incremental.MemberHashUpdate) = .empty,
};

const ProvenInputFanout = struct {
    context: *DirectRelocationContext,
    allocator: Allocator,
    manifest: Manifest,
    inputs: []const model.Input,
    options: model.LinkOptions,
    tasks: []ProvenInputTask,
    out_of_memory: std.atomic.Value(bool) = std.atomic.Value(bool).init(false),

    fn run(self: *ProvenInputFanout, worker: usize, item: usize) void {
        _ = worker;
        if (item == 0) {
            self.context.seedExternalTargets(self.allocator, self.manifest.external_targets) catch {
                self.out_of_memory.store(true, .monotonic);
            };
            return;
        }
        const task = &self.tasks[item - 1];
        const input = self.inputs[task.current_index];
        const result = if (archive.isArchive(input.bytes))
            addProvenArchive(self.context, self.allocator, self.manifest, input, task.recorded_index, self.options, &task.member_updates)
        else
            addProvenObjectInput(self.context, self.allocator, self.manifest, input, task.recorded_index, self.options);
        if (result) |proven| {
            task.proven = proven;
        } else |err| {
            if (err == error.OutOfMemory) self.out_of_memory.store(true, .monotonic);
            task.proven = false;
        }
    }
};

pub fn addProvenInputs(
    context: *DirectRelocationContext,
    allocator: Allocator,
    manifest: Manifest,
    inputs: []const model.Input,
    input_changes: InputChanges,
    options: model.LinkOptions,
) model.Error!bool {
    if (input_changes.summary.changed != 0) try context.ensureProvenInputObjects(allocator, manifest.inputs.len);

    var changed_inputs_proven = true;
    var proving = std.ArrayListUnmanaged(ProvenInputTask).empty;
    defer {
        for (proving.items) |*task| task.member_updates.deinit(allocator);
        proving.deinit(allocator);
    }
    for (input_changes.changes) |change| {
        if (change.kind != .changed) continue;
        const recorded_index = change.recorded_index orelse {
            changed_inputs_proven = false;
            continue;
        };
        const current_index = change.current_index orelse {
            changed_inputs_proven = false;
            continue;
        };
        if (recorded_index >= manifest.inputs.len or current_index >= inputs.len) {
            changed_inputs_proven = false;
            continue;
        }
        try proving.append(allocator, .{
            .recorded_index = recorded_index,
            .current_index = current_index,
        });
    }

    if (manifest.sorted_tables.external_targets_by_name) {
        for (proving.items) |*task| {
            const input = inputs[task.current_index];
            const result = if (archive.isArchive(input.bytes))
                addProvenArchive(context, allocator, manifest, input, task.recorded_index, options, &task.member_updates)
            else
                addProvenObjectInput(context, allocator, manifest, input, task.recorded_index, options);
            if (result) |proven| {
                task.proven = proven;
            } else |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                task.proven = false;
            }
        }
    } else if (proving.items.len <= 1 and manifest.external_targets.len < 4096) {
        try context.seedExternalTargets(allocator, manifest.external_targets);
        if (proving.items.len == 1) {
            const task = &proving.items[0];
            const input = inputs[task.current_index];
            const result = if (archive.isArchive(input.bytes))
                addProvenArchive(context, allocator, manifest, input, task.recorded_index, options, &task.member_updates)
            else
                addProvenObjectInput(context, allocator, manifest, input, task.recorded_index, options);
            if (result) |proven| {
                task.proven = proven;
            } else |err| {
                if (err == error.OutOfMemory) return error.OutOfMemory;
                task.proven = false;
            }
        }
    } else {
        var locked = allocators.LockedAllocator.init(allocator);
        var fanout = ProvenInputFanout{
            .context = context,
            .allocator = locked.allocator(),
            .manifest = manifest,
            .inputs = inputs,
            .options = options,
            .tasks = proving.items,
        };
        parallel.forItems(proving.items.len + 1, options.max_link_jobs, &fanout, ProvenInputFanout.run);
        if (fanout.out_of_memory.load(.monotonic)) return error.OutOfMemory;
    }

    for (proving.items) |*task| {
        try context.member_updates.appendSlice(allocator, task.member_updates.items);
        if (!task.proven) changed_inputs_proven = false;
    }
    return changed_inputs_proven;
}

fn addProvenObjectInput(
    context: *DirectRelocationContext,
    allocator: Allocator,
    manifest: Manifest,
    input: model.Input,
    recorded_index: usize,
    options: model.LinkOptions,
) model.Error!bool {
    var object = parser.parseObjectWithOptions(allocator, input, .{
        .strip_debug = options.strip_debug,
        .worker_budget = options.max_link_jobs,
    }) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return false,
    };
    var owns_object = true;
    defer if (owns_object) object.deinit(allocator);
    if ((try hash.inputLinkHashForObjectWithOptionsAlloc(allocator, object, options, manifest.has_ifuncs, manifest.has_size_relocations)) != manifest.inputs[recorded_index].link_hash) return false;
    if (try context.addProvenObject(allocator, recorded_index, object)) owns_object = false;
    return true;
}

fn addProvenArchive(
    context: *DirectRelocationContext,
    allocator: Allocator,
    manifest: Manifest,
    input: model.Input,
    recorded_index: usize,
    options: model.LinkOptions,
    member_updates: *std.ArrayListUnmanaged(incremental.MemberHashUpdate),
) model.Error!bool {
    var parsed = archive.parseDetailed(allocator, input) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return false,
    };
    defer parsed.deinit(allocator);
    if (manifest.inputs[recorded_index].selection_hash != hash.structuralSelectionHash(parsed)) return false;

    var member_index = try DirectArchiveMemberIndex.init(allocator, parsed.members);
    defer member_index.deinit(allocator);

    var objects = std.ArrayListUnmanaged(ObjectFile).empty;
    var transferred_objects = false;
    defer {
        if (!transferred_objects) for (objects.items) |*object| object.deinit(allocator);
        objects.deinit(allocator);
    }

    for (manifest.archive_members, 0..) |record, record_index| {
        if (record.input_index != recorded_index) continue;
        const record_name = manifest.string(record.name_id);
        const member = member_index.uniqueMember(record_name) orelse return false;
        const member_hash = incremental.hashBytes(member.bytes);
        if (!record.selected) {
            if (member_hash != record.hash) return false;
            continue;
        }
        if (member_hash == record.hash) {
            try context.addProvenUnchangedMember(allocator, recorded_index, record_name);
            continue;
        }
        var object = parser.parseObjectWithOptions(allocator, .{
            .name = member.name,
            .bytes = member.bytes,
        }, .{
            .strip_debug = options.strip_debug,
            .worker_budget = options.max_link_jobs,
        }) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return false,
        };
        errdefer object.deinit(allocator);
        const member_link_hash = hash.linkageHashWithOptionsAlloc(allocator, object, options, manifest.has_ifuncs, manifest.has_size_relocations) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => {
                object.deinit(allocator);
                return false;
            },
        };
        if (member_link_hash != record.link_hash) {
            object.deinit(allocator);
            return false;
        }
        object.input_index = recorded_index;
        try member_updates.append(allocator, .{ .member_index = record_index, .hash = member_hash });
        try objects.append(allocator, object);
    }

    if (objects.items.len == 0) return true;
    if (try context.addProvenObjects(allocator, recorded_index, objects.items)) transferred_objects = true;
    return true;
}
