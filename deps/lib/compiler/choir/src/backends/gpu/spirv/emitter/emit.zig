const std = @import("std");
const choir = struct {
    pub const ir = @import("core");
};

const ir = choir.ir;
const Refusal = @import("gpu_abi").Refusal;
const codegen = @import("codegen.zig");

pub const Emitter = struct {
    codegen: codegen.SpirvCodegen,

    pub fn init(allocator: std.mem.Allocator) Emitter {
        return .{ .codegen = codegen.SpirvCodegen.init(allocator) };
    }

    pub fn deinit(self: *Emitter) void {
        self.codegen.deinit();
    }

    pub fn setFloatControls(self: *Emitter, controls: codegen.FloatControls) void {
        self.codegen.float_controls = controls;
    }

    pub fn emitModuleBytes(self: *Emitter, module: *ir.Operation, refusal: ?*Refusal) codegen.SpirvCodegenError![]u8 {
        if (refusal) |slot| slot.* = .{};
        self.codegen.refusal = refusal;
        return self.codegen.emitModuleBytes(module);
    }

    pub fn emitModuleWords(self: *Emitter, module: *ir.Operation, refusal: ?*Refusal) codegen.SpirvCodegenError![]u32 {
        if (refusal) |slot| slot.* = .{};
        self.codegen.refusal = refusal;
        return self.codegen.emitModuleWords(module);
    }
};
