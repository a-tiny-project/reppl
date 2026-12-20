const std = @import("std");
const gpu = @import("gpu");
const fragment_mod = @import("fragment.zig");
const binding_mod = @import("binding.zig");
const topology_mod = @import("topology.zig");
const workspace_mod = @import("workspace.zig");

pub const InvocationState = enum { prepared, running, submitted, completed, cancelled, failed };
pub const InvocationError = gpu.BackendError || error{ InvalidInvocationState, InvalidInvocationTicket };

pub const Invocation = struct {
    workspace: *workspace_mod.Workspace,
    index: usize,
    generation: u64,
    program_generation: u64,

    pub fn slot(self: Invocation) InvocationError!*workspace_mod.Slot {
        if (self.program_generation != self.workspace.program.generation or self.index >= self.workspace.slots.len) return error.InvalidInvocationTicket;
        const value = &self.workspace.slots[self.index];
        const word = self.workspace.leases[self.index].word.load(.monotonic);
        if (!workspace_mod.Lease.held(word) or workspace_mod.Lease.generation(word) != self.generation) return error.InvalidInvocationTicket;
        return value;
    }

    pub fn release(self: Invocation) InvocationError!void {
        try self.workspace.release(self);
    }

    pub fn deinit(self: Invocation) void {
        self.release() catch |err| switch (err) {
            error.InvalidInvocationTicket, error.InvalidInvocationState => unreachable,
            else => {},
        };
    }

    pub fn state(self: Invocation) InvocationError!InvocationState {
        return (try self.slot()).status;
    }

    pub fn failure(self: Invocation) InvocationError!?gpu.BackendError {
        return (try self.slot()).failure;
    }

    pub fn launchStatistics(self: Invocation) InvocationError!@import("plan.zig").LaunchStatistics {
        return (try self.slot()).launch_statistics;
    }

    pub fn transferStatistics(self: Invocation) InvocationError!workspace_mod.TransferStatistics {
        return (try self.slot()).transfer_statistics;
    }

    pub fn bindPersistentInput(self: Invocation, input_index: usize, bytes: []const u8) InvocationError!usize {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        if (storage.pending) try self.workspace.drain(storage);
        const uploaded = try binding_mod.bindPersistentInput(storage.bindings, input_index, bytes, null);
        if (self.workspace.program.owned_queues and uploaded != 0) {
            try self.workspace.program.fragment.backendHandle().synchronize(.{ .scope = .default_stream });
        }
        return uploaded;
    }

    pub fn rebindPersistentInput(self: Invocation, input_index: usize, bytes: []const u8) InvocationError!usize {
        return self.bindPersistentInput(input_index, bytes);
    }

    pub fn readPersistentInput(self: Invocation, input_index: usize, host_bytes: []u8) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        if (storage.pending) try self.workspace.drain(storage);
        try binding_mod.readPersistentInput(storage.bindings, input_index, host_bytes);
    }

    pub fn cancel(self: Invocation) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared) return error.InvalidInvocationState;
        storage.status = .cancelled;
    }

    fn finalizeBoundInputs(self: Invocation, storage: *workspace_mod.Slot, lane_zero: ?gpu.StreamHandle, uploaded: usize) InvocationError!void {
        const upload_event = self.workspace.program.topology.upload_event;
        if (lane_zero) |stream| {
            if (upload_event != topology_mod.none) {
                try self.workspace.program.fragment.backendHandle().recordEvent(.{
                    .stream = stream,
                    .event = storage.events[upload_event],
                });
            }
        }
        storage.status = .prepared;
        storage.failure = null;
        storage.outputs_bound = false;
        storage.state_committed = false;
        storage.launch_statistics = .{};
        storage.transfer_statistics = .{ .input_upload_bytes = uploaded };
        storage.inputs_bound = true;
    }

    pub fn bindInputs(self: Invocation, inputs: []const []const u8) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        storage.inputs_bound = false;
        if (storage.pending) try self.workspace.drain(storage);
        const lane_zero: ?gpu.StreamHandle = if (self.workspace.program.owned_queues and storage.streams.len != 0)
            storage.streams[0]
        else
            null;
        const upload_event = self.workspace.program.topology.upload_event;
        const has_bytes = for (inputs) |input| {
            if (input.len != 0) break true;
        } else false;
        if (lane_zero != null and (has_bytes or upload_event != topology_mod.none)) {
            storage.pending = true;
        }
        const uploaded = try binding_mod.updateInputsCounting(storage.bindings, inputs, lane_zero);
        try self.finalizeBoundInputs(storage, lane_zero, uploaded);
    }

    pub fn bindInputsOptional(self: Invocation, inputs: []const ?[]const u8) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        storage.inputs_bound = false;
        if (storage.pending) try self.workspace.drain(storage);
        const lane_zero: ?gpu.StreamHandle = if (self.workspace.program.owned_queues and storage.streams.len != 0)
            storage.streams[0]
        else
            null;
        const upload_event = self.workspace.program.topology.upload_event;
        const has_bytes = for (inputs) |maybe_input| {
            if (maybe_input) |input| {
                if (input.len != 0) break true;
            }
        } else false;
        if (lane_zero != null and (has_bytes or upload_event != topology_mod.none)) {
            storage.pending = true;
        }
        const uploaded = try binding_mod.updateInputsOptional(storage.bindings, inputs, lane_zero);
        try self.finalizeBoundInputs(storage, lane_zero, uploaded);
    }

    pub fn bindDynamicInputs(self: Invocation, dynamic_inputs: []const []const u8) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        storage.inputs_bound = false;
        if (storage.pending) try self.workspace.drain(storage);
        const lane_zero: ?gpu.StreamHandle = if (self.workspace.program.owned_queues and storage.streams.len != 0)
            storage.streams[0]
        else
            null;
        const upload_event = self.workspace.program.topology.upload_event;
        const has_bytes = for (dynamic_inputs) |input| {
            if (input.len != 0) break true;
        } else false;
        if (lane_zero != null and (has_bytes or upload_event != topology_mod.none)) {
            storage.pending = true;
        }
        const uploaded = try binding_mod.updateDynamicInputs(storage.bindings, dynamic_inputs, lane_zero);
        try self.finalizeBoundInputs(storage, lane_zero, uploaded);
    }

    pub fn bindScalars(self: Invocation, kernel_index: usize, values: []const @import("gpu_abi").ScalarArgument) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        if (kernel_index >= self.workspace.program.fragment.kernelCount()) return error.InvalidArtifact;
        const program = &self.workspace.program;
        const first = program.runtime_offsets[kernel_index];
        const held = storage.runtime_scalars[first..program.runtime_offsets[kernel_index + 1]];
        if (values.len != held.len) return error.LaunchArgumentMismatch;
        try program.fragment.validateRuntimeScalars(kernel_index, values);
        @memcpy(held, values);
        storage.runtime_bound[kernel_index] = true;
        storage.status = .prepared;
    }

    pub fn run(self: Invocation, inputs: []const []const u8, outputs: []const []u8) InvocationError!void {
        if (outputs.len != self.outputCount()) return error.InvalidArtifact;
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        if (self.workspace.mode == .borrowed) try binding_mod.updateOutputs(storage.bindings, inputs, outputs);
        try self.bindInputs(inputs);
        storage.outputs_bound = true;
        try self.launch();
        if (self.workspace.mode == .borrowed) {
            try self.workspace.completeBorrowed(storage, outputs);
        } else {
            try self.readOutputs(outputs);
        }
    }

    pub fn runOptional(self: Invocation, inputs: []const ?[]const u8, outputs: []const ?[]u8, commit_aliases: bool) InvocationError!void {
        if (outputs.len != self.outputCount()) return error.InvalidArtifact;
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        if (self.workspace.mode == .borrowed) try binding_mod.updateOutputsOptional(storage.bindings, inputs, outputs);
        try self.bindInputsOptional(inputs);
        storage.outputs_bound = true;
        try self.launch();
        if (self.workspace.mode == .borrowed) {
            try self.workspace.completeBorrowedOptional(storage, outputs);
        } else {
            try self.readOutputsOptional(outputs);
        }
        if (commit_aliases) try self.commitStateAliases();
    }

    pub fn runDynamic(self: Invocation, dynamic_inputs: []const []const u8, dynamic_outputs: []const []u8, commit_aliases: bool) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared and storage.status != .completed) return error.InvalidInvocationState;
        if (dynamic_outputs.len != binding_mod.dynamicOutputCount(storage.bindings)) return error.InvalidArtifact;
        if (self.workspace.mode == .borrowed) try binding_mod.updateOutputsDynamic(storage.bindings, dynamic_inputs, dynamic_outputs);
        try self.bindDynamicInputs(dynamic_inputs);
        storage.outputs_bound = true;
        try self.launch();
        if (self.workspace.mode == .borrowed) {
            try self.workspace.completeBorrowedDynamic(storage, dynamic_outputs);
        } else {
            try self.readDynamicOutputs(dynamic_outputs);
        }
        if (commit_aliases) try self.commitStateAliases();
    }

    pub fn launch(self: Invocation) InvocationError!void {
        try self.enqueue();
        try self.wait();
    }

    pub fn enqueue(self: Invocation) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .prepared or !storage.inputs_bound) return error.InvalidInvocationState;
        if (self.workspace.mode == .borrowed and !storage.outputs_bound) return error.InvalidInvocationState;
        storage.status = .running;
        storage.pending = self.workspace.program.backend_kind != .cpu;
        self.workspace.enqueue(storage) catch |err| {
            if (storage.pending) self.workspace.drain(storage) catch {};
            storage.failure = err;
            storage.status = .failed;
            return err;
        };
        if (self.workspace.program.owned_queues) {
            storage.status = .submitted;
        } else {
            storage.pending = false;
            storage.status = .completed;
        }
    }

    pub fn wait(self: Invocation) InvocationError!void {
        const storage = try self.slot();
        switch (storage.status) {
            .completed => return,
            .submitted => {},
            else => return error.InvalidInvocationState,
        }
        self.workspace.drain(storage) catch |err| {
            storage.failure = err;
            storage.status = .failed;
            return err;
        };
        storage.status = .completed;
    }

    pub fn poll(self: Invocation) InvocationError!bool {
        const storage = try self.slot();
        switch (storage.status) {
            .completed => return true,
            .submitted => {},
            else => return error.InvalidInvocationState,
        }
        if (!try self.workspace.poll(storage)) return false;
        storage.pending = false;
        storage.status = .completed;
        return true;
    }

    pub fn outputCount(self: Invocation) usize {
        return self.workspace.program.fragment.outputCount();
    }

    pub fn readOutput(self: Invocation, index: usize, host_bytes: []u8) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .completed) return error.InvalidInvocationState;
        try self.workspace.readOutput(storage, index, host_bytes);
    }

    pub fn readOutputs(self: Invocation, outputs: []const []u8) InvocationError!void {
        if (outputs.len != self.outputCount()) return error.InvalidArtifact;
        for (outputs, 0..) |host_bytes, index| try self.readOutput(index, host_bytes);
    }

    pub fn readOutputsOptional(self: Invocation, outputs: []const ?[]u8) InvocationError!void {
        if (outputs.len != self.outputCount()) return error.InvalidArtifact;
        for (outputs, 0..) |maybe_host_bytes, index| {
            const host_bytes = maybe_host_bytes orelse continue;
            try self.readOutput(index, host_bytes);
        }
    }

    pub fn readDynamicOutputs(self: Invocation, dynamic_outputs: []const []u8) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .completed) return error.InvalidInvocationState;
        const total = self.outputCount();
        if (dynamic_outputs.len != binding_mod.dynamicOutputCount(storage.bindings)) return error.InvalidArtifact;
        var dynamic_index: usize = 0;
        for (0..total) |index| {
            if (binding_mod.isOutputAliased(storage.bindings, index)) continue;
            try self.workspace.readOutput(storage, index, dynamic_outputs[dynamic_index]);
            dynamic_index += 1;
        }
    }

    pub fn commitStateAliases(self: Invocation) InvocationError!void {
        const storage = try self.slot();
        if (storage.status != .completed or storage.state_committed) return error.InvalidInvocationState;
        try self.workspace.commitStateAliases(storage);
        storage.state_committed = true;
    }

    pub fn measureLaunchCandidateRecords(
        self: Invocation,
        result_allocator: std.mem.Allocator,
        scratch: std.mem.Allocator,
        kernel_index: usize,
        options: fragment_mod.LaunchCandidateBenchmarkOptions,
    ) InvocationError![]fragment_mod.LaunchCandidateRecord {
        const storage = try self.slot();
        if (storage.status != .prepared) return error.LaunchArgumentMismatch;
        return try self.workspace.program.fragment.measureInvocationLaunchCandidates(
            result_allocator,
            scratch,
            kernel_index,
            storage.bindings,
            options,
        );
    }

    pub fn measureAndRecordLaunchCandidateRecords(
        self: Invocation,
        result_allocator: std.mem.Allocator,
        scratch: std.mem.Allocator,
        options: fragment_mod.LaunchCandidateBenchmarkOptions,
    ) InvocationError![]fragment_mod.LaunchCandidateRecord {
        const storage = try self.slot();
        if (storage.status != .prepared) return error.LaunchArgumentMismatch;
        return try self.workspace.program.fragment.measureAndRecordInvocationLaunchCandidates(
            result_allocator,
            scratch,
            storage.bindings,
            options,
        );
    }
};

pub fn prepare(workspace: *workspace_mod.Workspace, inputs: []const []const u8) InvocationError!workspace_mod.Acquisition {
    const result = workspace.acquire();
    switch (result) {
        .ready => |ticket| {
            errdefer ticket.deinit();
            try ticket.bindInputs(inputs);
        },
        .overload => {},
    }
    return result;
}

pub const RunOutcome = union(enum) { completed: @import("plan.zig").LaunchStatistics, overload: workspace_mod.Overload };

pub fn run(workspace: *workspace_mod.Workspace, inputs: []const []const u8, outputs: []const []u8) InvocationError!RunOutcome {
    switch (try workspace.submit(inputs, outputs)) {
        .overload => |limit| return .{ .overload = limit },
        .ready => |ticket| {
            const statistics = try ticket.launchStatistics();
            ticket.deinit();
            return .{ .completed = statistics };
        },
    }
}

pub fn runOptional(
    workspace: *workspace_mod.Workspace,
    inputs: []const ?[]const u8,
    outputs: []const ?[]u8,
    commit_aliases: bool,
) InvocationError!RunOutcome {
    switch (workspace.acquire()) {
        .overload => |limit| return .{ .overload = limit },
        .ready => |ticket| {
            ticket.runOptional(inputs, outputs, commit_aliases) catch |err| {
                if ((try ticket.slot()).status != .running) ticket.deinit();
                return err;
            };
            const statistics = try ticket.launchStatistics();
            ticket.deinit();
            return .{ .completed = statistics };
        },
    }
}

pub fn runDynamic(
    workspace: *workspace_mod.Workspace,
    dynamic_inputs: []const []const u8,
    dynamic_outputs: []const []u8,
    commit_aliases: bool,
) InvocationError!RunOutcome {
    switch (workspace.acquire()) {
        .overload => |limit| return .{ .overload = limit },
        .ready => |ticket| {
            ticket.runDynamic(dynamic_inputs, dynamic_outputs, commit_aliases) catch |err| {
                if ((try ticket.slot()).status != .running) ticket.deinit();
                return err;
            };
            const statistics = try ticket.launchStatistics();
            ticket.deinit();
            return .{ .completed = statistics };
        },
    }
}
