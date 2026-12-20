const std = @import("std");
const choir = @import("choir");
const ir = choir.ir;
const Arith = choir.dialects.ArithDialect;

pub const Error = error{ OutOfMemory, MalformedModule };

const Key = struct { block: *ir.Block, op: *ir.Operation };
const KeyContext = struct {
    pub fn hash(_: KeyContext, key: Key) u64 {
        return ir.OperationEquivalence.computeHash(key.op, .{}) ^ std.hash.Wyhash.hash(0, std.mem.asBytes(&key.block));
    }

    pub fn eql(_: KeyContext, left: Key, right: Key) bool {
        return left.block == right.block and ir.OperationEquivalence.isEquivalentTo(left.op, right.op, .{});
    }
};

pub const Emission = struct {
    allocator: std.mem.Allocator,
    expressions: std.HashMapUnmanaged(Key, void, KeyContext, 80) = .empty,

    pub fn deinit(self: *Emission) void {
        self.expressions.deinit(self.allocator);
    }

    pub fn place(self: *Emission, target: *ir.Block, op: *ir.Operation) Error!*ir.Value {
        errdefer op.erase();
        const repeatable = candidate(op);
        if (repeatable) if (try self.fold(target, op)) |value| {
            op.getResult(0).?.replaceAllUsesWith(value);
            op.erase();
            return value;
        };
        target.addOperation(op) catch return Error.OutOfMemory;
        if (repeatable) {
            const found = self.expressions.getOrPut(self.allocator, .{ .block = target, .op = op }) catch return Error.OutOfMemory;
            if (found.found_existing) {
                const result = found.key_ptr.op.getResult(0).?;
                op.getResult(0).?.replaceAllUsesWith(result);
                op.erase();
                return result;
            }
        }
        return op.getResult(0) orelse Error.MalformedModule;
    }

    fn fold(self: *Emission, target: *ir.Block, op: *ir.Operation) Error!?*ir.Value {
        const interface = op.interface(ir.interfaces.FoldOpInterface) orelse return null;
        var storage: [1]ir.interfaces.FoldResult = undefined;
        var results = ir.interfaces.FoldResults.init(&storage);
        interface.call(.fold, .{&results}) catch |err| return switch (err) {
            error.OutOfMemory => Error.OutOfMemory,
            else => null,
        };
        if (results.len != 1) return null;
        const typ = op.getResult(0).?.type;
        return switch (results.slice()[0]) {
            .value => |value| if (!value.type.eql(typ)) Error.MalformedModule else if (value == op.getResult(0).?) null else value,
            .attribute => |attribute| materialized: {
                if (Arith.getIntValue(attribute) == null and Arith.getFloatValue(attribute) == null and Arith.getBoolValue(attribute) == null) return null;
                var state = ir.Operation.State.init(Arith.ConstantOp.operation_name, op.location);
                state.addTypes(&.{typ});
                const properties = state.setPropertiesAttrIfRegistered(op.getContext(), attribute) catch return Error.OutOfMemory;
                const made = op.getContext().createOperation(state) catch return Error.OutOfMemory;
                if (!properties) made.setAttr("value", attribute) catch {
                    made.erase();
                    return Error.OutOfMemory;
                };
                break :materialized try self.place(target, made);
            },
        };
    }

    fn candidate(op: *ir.Operation) bool {
        if (op.getNumResults() != 1 or op.getNumRegions() != 0 or op.getNumSuccessors() != 0) return false;
        if (op.getTraits().is_terminator or op.hasInterface(ir.interfaces.SymbolOpInterface) or op.hasInterface(ir.interfaces.CallOpInterface)) return false;
        var storage: [16]ir.interfaces.effects.Fact = undefined;
        const declaration = ir.interfaces.effects.collectInto(op, &storage) catch return false;
        return ir.interfaces.effects.repeatableExpression(declaration);
    }
};
