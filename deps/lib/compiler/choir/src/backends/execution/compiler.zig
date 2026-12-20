const std = @import("std");
const choir_load = @import("choir_load");
const ir = @import("core");
const dialects = @import("dialects");
const tldr_image = @import("tldr_image");
const backends = @import("../root.zig");
const target = @import("target.zig");

const Allocator = std.mem.Allocator;
const Signature = choir_load.artifact.Signature;

pub const CompileError = Allocator.Error || tldr_image.LoadError || target.LowerError || error{JitCompileFailed};

pub fn Compiler(comptime Target: type) type {
    comptime target.assertTarget(Target);
    return struct {
        working: Allocator,
        state: ?Target.Compiler = null,
        reported: ?target.Reported = null,

        const Self = @This();

        pub fn init(working: Allocator) Self {
            return .{ .working = working };
        }

        pub fn deinit(self: *Self) void {
            self.releaseWorking();
            self.* = undefined;
        }

        pub fn releaseWorking(self: *Self) void {
            if (self.state) |*compiler| Target.deinitCompiler(compiler);
            self.state = null;
        }

        fn stateNow(self: *Self) Allocator.Error!*Target.Compiler {
            if (self.state == null) self.state = try Target.initCompiler(self.working);
            return &self.state.?;
        }

        pub fn compile(
            self: *Self,
            runtime: *choir_load.Runtime(Target.Load),
            module: *ir.Operation,
        ) CompileError!choir_load.Handle {
            self.reported = null;
            defer runtime.refusal = runtime.images.refusal;
            try Target.prepare(module.getContext());
            const state = try self.stateNow();
            defer if (self.reported == null) Target.discard(state);
            const linked = try Target.compileModule(state, module, &self.reported);
            try runtime.admitImage();

            const signatures = try self.working.alloc(?Signature, linked.functions.len);
            defer self.working.free(signatures);
            for (linked.functions, signatures) |func, *sig_out| {
                const sig = backends.signature.ofFunction(func) catch |err| return self.declined(err, func);
                if (!Target.Load.admitsSignature(&sig)) return self.declined(error.UnsupportedType, func);
                sig_out.* = sig;
            }
            try runtime.admitSections(linked.description.sections.len);
            return runtime.loadImage(&linked.description, signatures, linked.lines) catch |err| {
                if (err == error.SymbolNotFound) if (runtime.images.unresolved) |index| {
                    const name = linked.description.imports[index].name;
                    var finder = CallFinder{ .callee = name };
                    _ = module.walk(.{ .order = .pre_order }, &finder, CallFinder.visit) catch unreachable;
                    self.reported = .{
                        .stage = .link,
                        .err = error.SymbolNotFound,
                        .operation = if (finder.call) |site| site.name.name else module.name.name,
                        .symbol = name,
                    };
                };
                return err;
            };
        }

        fn declined(self: *Self, err: anyerror, func: *ir.Operation) error{JitCompileFailed} {
            self.reported = .{ .stage = .emit, .err = err, .operation = func.name.name };
            return error.JitCompileFailed;
        }
    };
}

const CallFinder = struct {
    callee: []const u8,
    call: ?*ir.Operation = null,

    fn visit(self: *CallFinder, op: *ir.Operation) ir.WalkResult {
        std.debug.assert(self.call == null);
        if (!std.mem.eql(u8, op.name.name, dialects.FuncDialect.CallOp.operation_name)) {
            return .advance;
        }
        const callee = dialects.FuncDialect.CallOp.getCallee(.{ .op = op }) orelse return .advance;
        if (!std.mem.eql(u8, callee, self.callee)) return .advance;
        self.call = op;
        return .interrupt;
    }
};
