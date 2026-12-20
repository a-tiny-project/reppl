const std = @import("std");
const lifecycle = @import("lifecycle.zig");
const memory = @import("memory.zig");
const core = @import("../root.zig");

const Context = lifecycle.Context;

pub fn configurationTableAllocator(context: *Context) std.mem.Allocator {
    return memory.configurationTableAllocator(context.memory);
}

pub fn configurationNameAllocator(context: *Context) std.mem.Allocator {
    return memory.configurationNameAllocator(context.memory);
}

pub fn configurationInterfaceAllocator(context: *Context) std.mem.Allocator {
    return memory.configurationInterfaceAllocator(context.memory);
}

pub fn configurationTransactionAllocator(context: *Context) std.mem.Allocator {
    return memory.configurationTransactionAllocator(context.memory);
}

pub fn initRegion(context: *Context) core.Region {
    return core.Region.init(memory.operationNestedAllocator(context.memory));
}

pub fn transientAllocator(context: *Context) std.mem.Allocator {
    return memory.transientAllocator(context.memory);
}

pub fn operationAllocator(context: *Context) std.mem.Allocator {
    return memory.operationNestedAllocator(context.memory);
}

pub fn fixedOperationAllocator(context: *Context) std.mem.Allocator {
    return lifecycle.operationStorageAllocator(context).allocator();
}

pub fn typeTableAllocator(context: *Context) std.mem.Allocator {
    return memory.typeTableAllocator(context.memory);
}

pub fn typeKeyAllocator(context: *Context) std.mem.Allocator {
    return memory.typeKeyAllocator(context.memory);
}

pub fn typePayloadAllocator(context: *Context) std.mem.Allocator {
    return memory.typePayloadAllocator(context.memory);
}

pub fn attributeTableAllocator(context: *Context) std.mem.Allocator {
    return memory.attributeTableAllocator(context.memory);
}

pub fn attributePayloadAllocator(context: *Context) std.mem.Allocator {
    return memory.attributePayloadAllocator(context.memory);
}

pub fn diagnosticHandlerAllocator(context: *Context) std.mem.Allocator {
    return memory.diagnosticHandlerAllocator(context.memory);
}

pub fn diagnosticPayloadAllocator(context: *Context) std.mem.Allocator {
    return memory.diagnosticPayloadAllocator(context.memory);
}
