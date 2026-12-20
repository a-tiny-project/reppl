const std = @import("std");
const choir_load = @import("choir_load");
const ir = @import("core");

const Allocator = std.mem.Allocator;

pub const LowerError = error{
    OutOfMemory,
    VerificationFailed,
    UnsupportedOperation,
    CodeGenFailed,
};

pub const Stage = enum {
    lower,
    emit,
    link,
};

pub const Reported = struct {
    stage: Stage,
    err: anyerror,
    operation: []const u8,
    function: ?[]const u8 = null,
    symbol: ?[]const u8 = null,
    detail: []const u8 = "",
};

pub const Linked = struct {
    description: @import("tldr_image").Description,
    functions: []const *ir.Operation,
    lines: []const choir_load.Line = &.{},
};

pub fn assertTarget(comptime T: type) void {
    comptime {
        expect(T, "unavailable", ?[]const u8);
        expect(T, "Load", type);
        choir_load.assertTarget(T.Load);
        if ((T.unavailable == null) != (T.Load.unavailable == null))
            @compileError(@typeName(T) ++ " and its Load target disagree on availability");
        expect(T, "Compiler", type);
        expect(T, "initCompiler", fn (Allocator) Allocator.Error!T.Compiler);
        expect(T, "deinitCompiler", fn (*T.Compiler) void);
        expect(T, "prepare", fn (*ir.Context) Allocator.Error!void);
        expect(T, "discard", fn (*T.Compiler) void);
        expect(T, "compileModule", fn (*T.Compiler, *ir.Operation, *?Reported) ModuleError!Linked);
    }
}

pub const ModuleError = Allocator.Error || LowerError || error{JitCompileFailed};

fn expect(comptime T: type, comptime name: []const u8, comptime Expected: type) void {
    if (!@hasDecl(T, name)) @compileError(@typeName(T) ++ " declares no " ++ name);
    const Actual = @TypeOf(@field(T, name));
    if (Actual != Expected)
        @compileError(@typeName(T) ++ "." ++ name ++ " is " ++ @typeName(Actual) ++ ", not " ++
            @typeName(Expected));
}

pub fn Unavailable(comptime why: []const u8) type {
    return struct {
        pub const unavailable: ?[]const u8 = why;
        pub const Load = choir_load.Unavailable(why);
        pub const Compiler = struct {};

        pub fn initCompiler(_: Allocator) Allocator.Error!Compiler {
            unreachable;
        }
        pub fn deinitCompiler(_: *Compiler) void {
            unreachable;
        }
        pub fn prepare(_: *ir.Context) Allocator.Error!void {
            unreachable;
        }
        pub fn discard(_: *Compiler) void {
            unreachable;
        }
        pub fn compileModule(_: *Compiler, _: *ir.Operation, _: *?Reported) ModuleError!Linked {
            unreachable;
        }
    };
}
