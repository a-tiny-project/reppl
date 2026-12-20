const std = @import("std");

const Allocator = std.mem.Allocator;

pub fn typeHasAllocatorCapability(comptime T: type) bool {
    @setEvalBranchQuota(1_000_000);
    return typeHasAllocatorCapabilitySeen(T, .{});
}

pub fn typeHasImmediateAllocatorCapability(comptime T: type) bool {
    if (immediateAllocatorReference(T)) return true;
    const Base = immediateSurface(T);
    return switch (@typeInfo(Base)) {
        .pointer => immediatePointeeHasAllocatorCapability(immediatePointeeBase(Base)),
        .@"struct" => |structure| immediateContainerHasAllocatorCapability(
            Base,
            structure.field_types,
        ),
        .@"union" => |union_info| immediateContainerHasAllocatorCapability(
            Base,
            union_info.field_types,
        ),
        .@"fn" => |function| immediateFunctionHasAllocatorCapability(function),
        else => false,
    };
}

fn typeHasAllocatorCapabilitySeen(comptime T: type, comptime seen: anytype) bool {
    if (T == Allocator) return true;
    return switch (@typeInfo(T)) {
        .array => |array| typeHasAllocatorCapabilitySeen(array.child, seen),
        .error_union => |error_union| typeHasAllocatorCapabilitySeen(
            error_union.payload,
            seen,
        ),
        .optional => |optional| typeHasAllocatorCapabilitySeen(optional.child, seen),
        .pointer => |pointer| typeHasAllocatorCapabilitySeen(pointer.child, seen),
        .vector => |vector| typeHasAllocatorCapabilitySeen(vector.child, seen),
        .@"struct" => |structure| containerHasAllocatorCapability(
            T,
            structure.field_types,
            seen,
        ),
        .@"union" => |union_info| containerHasAllocatorCapability(
            T,
            union_info.field_types,
            seen,
        ),
        .@"enum", .@"opaque" => containerHasAllocatorCapability(T, &.{}, seen),
        .@"fn" => |function| functionResultHasAllocatorCapability(function, seen),
        else => false,
    };
}

fn containerHasAllocatorCapability(
    comptime Container: type,
    comptime field_types: []const type,
    comptime seen: anytype,
) bool {
    inline for (seen) |Seen| {
        if (Container == Seen) return false;
    }
    const next = seen ++ .{Container};
    if (containerDeclaresAllocatorCapability(Container, next)) return true;
    inline for (field_types) |field_type| {
        if (typeHasAllocatorCapabilitySeen(field_type, next)) return true;
    }
    return false;
}

fn containerDeclaresAllocatorCapability(
    comptime Container: type,
    comptime seen: anytype,
) bool {
    const declaration_names = switch (@typeInfo(Container)) {
        .@"struct" => |structure| blk: {
            if (structure.layout == .@"extern" and
                structure.field_types.len == 1 and
                Container == std.atomic.Value(structure.field_types[0])) return false;
            break :blk structure.decl_names;
        },
        .@"union" => |union_info| union_info.decl_names,
        .@"enum" => |enum_info| enum_info.decl_names,
        .@"opaque" => |opaque_info| opaque_info.decl_names,
        else => return false,
    };
    inline for (declaration_names) |declaration_name| {
        const declaration_type = @TypeOf(@field(Container, declaration_name));
        if (@typeInfo(declaration_type) != .@"fn") continue;
        const function = @typeInfo(declaration_type).@"fn";
        if (function.param_types.len == 0) continue;
        const receiver = function.param_types[0] orelse continue;
        if (comptime !containerReceiver(receiver, Container)) continue;
        if (comptime functionResultHasAllocatorCapability(function, seen)) {
            return true;
        }
    }
    return false;
}

fn functionResultHasAllocatorCapability(
    comptime function: std.builtin.Type.Fn,
    comptime seen: anytype,
) bool {
    if (function.return_type) |result| {
        return typeHasAllocatorCapabilitySeen(result, seen);
    }
    return false;
}

fn containerReceiver(comptime T: type, comptime Container: type) bool {
    if (T == Container) return true;
    return switch (@typeInfo(T)) {
        .pointer => |pointer| pointer.child == Container,
        else => false,
    };
}

fn immediateAllocatorReference(comptime T: type) bool {
    if (T == Allocator) return true;
    return switch (@typeInfo(T)) {
        .array => |array| immediateAllocatorReference(array.child),
        .error_union => |error_union| immediateAllocatorReference(error_union.payload),
        .optional => |optional| immediateAllocatorReference(optional.child),
        .pointer => |pointer| immediateAllocatorReference(pointer.child),
        .vector => |vector| immediateAllocatorReference(vector.child),
        else => false,
    };
}

fn immediateSurface(comptime T: type) type {
    return switch (@typeInfo(T)) {
        .array => |array| immediateSurface(array.child),
        .error_union => |error_union| immediateSurface(error_union.payload),
        .optional => |optional| immediateSurface(optional.child),
        .vector => |vector| immediateSurface(vector.child),
        else => T,
    };
}

fn immediatePointeeBase(comptime T: type) type {
    return switch (@typeInfo(T)) {
        .array => |array| immediatePointeeBase(array.child),
        .error_union => |error_union| immediatePointeeBase(error_union.payload),
        .optional => |optional| immediatePointeeBase(optional.child),
        .pointer => |pointer| immediatePointeeBase(pointer.child),
        .vector => |vector| immediatePointeeBase(vector.child),
        else => T,
    };
}

fn immediateContainerHasAllocatorCapability(
    comptime Container: type,
    comptime field_types: []const type,
) bool {
    if (immediateContainerDeclaresAllocatorFactory(Container)) return true;
    inline for (field_types) |field_type| {
        if (immediateAllocatorReference(field_type)) return true;
        const FieldSurface = immediateSurface(field_type);
        const FieldBase = switch (@typeInfo(FieldSurface)) {
            .pointer => immediatePointeeBase(FieldSurface),
            else => FieldSurface,
        };
        if (immediatePointeeHasAllocatorCapability(FieldBase)) return true;
    }
    return false;
}

fn immediatePointeeHasAllocatorCapability(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .@"fn" => |function| immediateFunctionHasAllocatorCapability(function),
        else => immediateContainerDeclaresAllocatorFactory(T),
    };
}

fn immediateContainerDeclaresAllocatorFactory(comptime Container: type) bool {
    switch (@typeInfo(Container)) {
        .@"struct", .@"union", .@"enum", .@"opaque" => {},
        else => return false,
    }
    if (!@hasDecl(Container, "allocator")) return false;
    const allocator_type = @TypeOf(@field(Container, "allocator"));
    if (@typeInfo(allocator_type) != .@"fn") return false;
    const result = @typeInfo(allocator_type).@"fn".return_type orelse return false;
    return immediateAllocatorReference(result);
}

fn immediateFunctionHasAllocatorCapability(
    comptime function: std.builtin.Type.Fn,
) bool {
    inline for (function.param_types) |parameter_type_optional| {
        if (parameter_type_optional) |parameter_type| {
            if (immediateAllocatorReference(parameter_type)) return true;
        }
    }
    if (function.return_type) |result| return immediateAllocatorReference(result);
    return false;
}
