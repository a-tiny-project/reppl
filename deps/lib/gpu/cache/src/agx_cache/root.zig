const std = @import("std");
const builtin = @import("builtin");

const cache_threads = builtin.os.tag != .freestanding and builtin.os.tag != .wasi and !builtin.single_threaded;
const CacheMutex = if (cache_threads) struct {
    raw: std.Io.Mutex = .init,

    fn lock(self: *@This()) void {
        std.Io.Threaded.mutexLockUncancelable(&self.raw);
    }

    fn unlock(self: *@This()) void {
        std.Io.Threaded.mutexUnlock(&self.raw);
    }
} else struct {
    fn lock(_: *@This()) void {}
    fn unlock(_: *@This()) void {}
};

pub const key = @import("key.zig");
pub const validate = @import("validate.zig");
pub const memory = @import("memory.zig");
pub const disk = @import("disk.zig");
const disk_mod_max_path = @import("../disk_cache.zig").max_path_bytes;
pub const compiler = @import("compiler.zig");
pub const discover = @import("../agx_compile/discover.zig");

pub const domain_tag = key.domain_tag;
pub const Digest = key.Digest;
pub const HexDigest = key.HexDigest;
pub const SourceKind = key.SourceKind;
pub const validateArchive = validate.validateArchive;
pub const max_archive_bytes = validate.max_archive_bytes;

pub const Limits = struct {
    max_memory_entries: usize = 64,
    max_memory_bytes: usize = 16 * 1024 * 1024,
};

pub const CacheDir = union(enum) {
    default,
    disabled,
    path: []const u8,
};

pub const CorruptDiskPolicy = enum {
    recompile,
    refuse,
};

pub const Config = struct {
    limits: Limits = .{},
    cache_dir: CacheDir = .default,
    corrupt_disk_policy: CorruptDiskPolicy = .recompile,
    backend: compiler.BackendPreference = .auto,
    helper_path_override: ?[]const u8 = null,
    compiler_identity_override: ?[]const u8 = null,
    custom_compiler: ?compiler.CustomCompiler = null,
    io: ?std.Io = null,
    dir: ?std.Io.Dir = null,
    environ: ?std.process.Environ = null,
};

pub const Request = struct {
    source: []const u8,
    source_kind: SourceKind = .msl,
    entry_names: []const []const u8,
    compile_flags: []const []const u8 = &.{},
};

pub const Source = enum {
    memory_cache,
    disk_cache,
    compiled,
};

pub const Outcome = struct {
    archive: []const u8,
    digest: Digest,
    source: Source,
    backend: compiler.ResolvedBackend,
};

pub const OwnedOutcome = struct {
    archive: []u8,
    digest: Digest,
    source: Source,
    backend: compiler.ResolvedBackend,

    pub fn deinit(self: *OwnedOutcome, allocator: std.mem.Allocator) void {
        allocator.free(self.archive);
        self.* = undefined;
    }
};

pub const Stats = struct {
    memory_hits: u64 = 0,
    disk_hits: u64 = 0,
    compiles: u64 = 0,
    corrupt_disk_entries: u64 = 0,
    disk_write_failures: u64 = 0,
    memory_entries: usize = 0,
    memory_live_bytes: usize = 0,
    memory_evictions: u64 = 0,
};

pub const InitError = std.mem.Allocator.Error || error{
    CompilerUnavailable,
    InvalidInput,
    PathTooLong,
};

pub const LookupError = error{
    InvalidInput,
    BufferTooSmall,
    CorruptCacheEntry,
    IoFailed,
};

pub const CompileError = LookupError || compiler.CompilerError || validate.Error || std.mem.Allocator.Error;

pub const Cache = struct {
    mutex: CacheMutex = .{},
    mem: memory.MemoryCache = .{},
    active_compiler: compiler.ActiveCompiler,
    corrupt_disk_policy: CorruptDiskPolicy,
    disk_enabled: bool = false,
    io: ?std.Io = null,
    dir: ?std.Io.Dir = null,
    environ: ?std.process.Environ = null,
    cache_dir_buf: [disk_mod_max_path]u8 = undefined,
    cache_dir_len: usize = 0,
    memory_hits: u64 = 0,
    disk_hits: u64 = 0,
    compiles: u64 = 0,
    corrupt_disk_entries: u64 = 0,
    disk_write_failures: u64 = 0,

    pub fn init(allocator: std.mem.Allocator, config: Config) InitError!Cache {
        const active = try compiler.ActiveCompiler.resolve(.{
            .preference = config.backend,
            .helper_path_override = config.helper_path_override,
            .compiler_identity_override = config.compiler_identity_override,
            .custom = config.custom_compiler,
        });
        var mem = try memory.MemoryCache.init(
            allocator,
            config.limits.max_memory_entries,
            config.limits.max_memory_bytes,
        );
        errdefer mem.deinit();

        var self = Cache{
            .mem = mem,
            .active_compiler = active,
            .corrupt_disk_policy = config.corrupt_disk_policy,
            .io = config.io,
            .dir = config.dir,
            .environ = config.environ,
        };
        try self.configureCacheDir(config.cache_dir);
        return self;
    }

    pub fn initPreallocated(
        slots: []memory.Slot,
        storage: []u8,
        config: Config,
    ) InitError!Cache {
        const active = try compiler.ActiveCompiler.resolve(.{
            .preference = config.backend,
            .helper_path_override = config.helper_path_override,
            .compiler_identity_override = config.compiler_identity_override,
            .custom = config.custom_compiler,
        });
        var self = Cache{
            .mem = memory.MemoryCache.initBorrowed(slots, storage),
            .active_compiler = active,
            .corrupt_disk_policy = config.corrupt_disk_policy,
            .io = config.io,
            .dir = config.dir,
            .environ = config.environ,
        };
        try self.configureCacheDir(config.cache_dir);
        return self;
    }

    pub fn deinit(self: *Cache) void {
        self.mem.deinit();
        self.* = undefined;
    }

    pub fn compilerIdentity(self: *const Cache) []const u8 {
        return self.active_compiler.identity();
    }

    pub fn resolvedBackend(self: *const Cache) compiler.ResolvedBackend {
        return self.active_compiler.backend;
    }

    pub fn cacheDir(self: *const Cache) ?[]const u8 {
        if (!self.disk_enabled) return null;
        return self.cache_dir_buf[0..self.cache_dir_len];
    }

    pub fn setCacheDir(self: *Cache, spec: CacheDir) error{PathTooLong}!void {
        self.mutex.lock();
        defer self.mutex.unlock();
        try self.configureCacheDir(spec);
    }

    pub fn computeKey(self: *const Cache, request: Request) error{InvalidInput}!Digest {
        if (request.source.len == 0 or request.entry_names.len == 0 or request.entry_names.len > compiler.max_entries) {
            return error.InvalidInput;
        }
        for (request.entry_names) |entry| {
            if (entry.len == 0) return error.InvalidInput;
        }
        return key.compute(.{
            .source = request.source,
            .source_kind = request.source_kind,
            .entry_names = request.entry_names,
            .compile_flags = request.compile_flags,
            .compiler_identity = self.compilerIdentity(),
        });
    }

    fn diskContext(self: *const Cache) ?disk.IoContext {
        if (self.io) |io| {
            return .{ .io = io, .dir = self.dir, .environ = self.environ };
        }
        return @import("../disk_cache.zig").defaultIoContext();
    }

    pub fn lookupInto(
        self: *Cache,
        request: Request,
        out_buf: []u8,
    ) LookupError!?Outcome {
        const digest = try self.computeKey(request);

        {
            self.mutex.lock();
            defer self.mutex.unlock();
            if (try self.mem.lookupInto(digest, out_buf)) |hit| {
                self.memory_hits += 1;
                return .{
                    .archive = hit,
                    .digest = digest,
                    .source = .memory_cache,
                    .backend = self.active_compiler.backend,
                };
            }
        }

        const dir = self.cacheDir() orelse return null;
        const ctx = self.diskContext() orelse return null;
        const disk_hit = (try disk.readEntryIntoWithIo(ctx, dir, digest, request.entry_names, out_buf)) orelse return null;

        {
            self.mutex.lock();
            defer self.mutex.unlock();
            self.mem.put(digest, disk_hit);
            self.disk_hits += 1;
        }

        return .{
            .archive = disk_hit,
            .digest = digest,
            .source = .disk_cache,
            .backend = self.active_compiler.backend,
        };
    }

    pub fn putPrebuilt(self: *Cache, request: Request, archive: []const u8) (validate.Error || error{InvalidInput})!Digest {
        const digest = try self.computeKey(request);
        _ = try validate.validateArchive(archive, request.entry_names);

        if (self.cacheDir()) |dir| {
            if (self.diskContext()) |ctx| {
                disk.writeEntryAtomicWithIo(ctx, dir, digest, request.entry_names, archive) catch {
                    self.mutex.lock();
                    self.disk_write_failures += 1;
                    self.mutex.unlock();
                };
            }
        }

        self.mutex.lock();
        defer self.mutex.unlock();
        self.mem.put(digest, archive);
        return digest;
    }

    pub fn getOrCompileInto(
        self: *Cache,
        request: Request,
        out_buf: []u8,
        error_log_buf: ?[]u8,
        error_log_len: ?*usize,
    ) CompileError!Outcome {
        if (error_log_len) |len_ptr| len_ptr.* = 0;
        const digest = try self.computeKey(request);

        {
            self.mutex.lock();
            defer self.mutex.unlock();
            if (try self.mem.lookupInto(digest, out_buf)) |hit| {
                self.memory_hits += 1;
                return .{
                    .archive = hit,
                    .digest = digest,
                    .source = .memory_cache,
                    .backend = self.active_compiler.backend,
                };
            }
        }

        if (self.cacheDir()) |dir| {
            if (self.diskContext()) |ctx| {
                const disk_result = disk.readEntryIntoWithIo(ctx, dir, digest, request.entry_names, out_buf);
                if (disk_result) |maybe_hit| {
                    if (maybe_hit) |hit| {
                        self.mutex.lock();
                        defer self.mutex.unlock();
                        self.mem.put(digest, hit);
                        self.disk_hits += 1;
                        return .{
                            .archive = hit,
                            .digest = digest,
                            .source = .disk_cache,
                            .backend = self.active_compiler.backend,
                        };
                    }
                } else |err| switch (err) {
                    error.CorruptCacheEntry => {
                        self.mutex.lock();
                        self.corrupt_disk_entries += 1;
                        self.mutex.unlock();
                        if (self.corrupt_disk_policy == .refuse) return error.CorruptCacheEntry;
                    },
                    error.BufferTooSmall => return error.BufferTooSmall,
                    error.IoFailed => {},
                }
            }
        }

        var local_err_len: usize = 0;
        const compiled = self.active_compiler.compileInto(
            .{
                .source = request.source,
                .source_kind = request.source_kind,
                .entry_names = request.entry_names,
                .compile_flags = request.compile_flags,
            },
            out_buf,
            error_log_buf,
            &local_err_len,
        ) catch |err| {
            if (error_log_len) |len_ptr| len_ptr.* = local_err_len;
            return err;
        };
        if (error_log_len) |len_ptr| len_ptr.* = local_err_len;

        _ = try validate.validateArchive(compiled, request.entry_names);

        if (self.cacheDir()) |dir| {
            if (self.diskContext()) |ctx| {
                disk.writeEntryAtomicWithIo(ctx, dir, digest, request.entry_names, compiled) catch {
                    self.mutex.lock();
                    self.disk_write_failures += 1;
                    self.mutex.unlock();
                };
            }
        }

        {
            self.mutex.lock();
            defer self.mutex.unlock();
            self.mem.put(digest, compiled);
            self.compiles += 1;
        }

        return .{
            .archive = compiled,
            .digest = digest,
            .source = .compiled,
            .backend = self.active_compiler.backend,
        };
    }

    pub fn getOrCompileAlloc(
        self: *Cache,
        allocator: std.mem.Allocator,
        request: Request,
        error_log_out: ?*?[]u8,
    ) CompileError!OwnedOutcome {
        if (error_log_out) |slot| slot.* = null;

        var err_buf: [16 * 1024]u8 = undefined;
        var err_len: usize = 0;
        var cap: usize = 256 * 1024;
        while (true) {
            const buf = try allocator.alloc(u8, cap);
            defer allocator.free(buf);

            const result = self.getOrCompileInto(
                request,
                buf,
                if (error_log_out != null) &err_buf else null,
                &err_len,
            );
            if (result) |outcome| {
                const exact = try allocator.dupe(u8, outcome.archive);
                return .{
                    .archive = exact,
                    .digest = outcome.digest,
                    .source = outcome.source,
                    .backend = outcome.backend,
                };
            } else |err| switch (err) {
                error.BufferTooSmall => {
                    if (cap >= max_archive_bytes) return error.ArchiveTooLarge;
                    cap = @min(cap * 4, max_archive_bytes);
                    continue;
                },
                else => {
                    if (error_log_out) |slot| {
                        if (err_len != 0) {
                            slot.* = allocator.dupe(u8, err_buf[0..err_len]) catch null;
                        }
                    }
                    return err;
                },
            }
        }
    }

    pub fn clearMemory(self: *Cache) void {
        self.mutex.lock();
        defer self.mutex.unlock();
        self.mem.clear();
    }

    pub fn stats(self: *Cache) Stats {
        self.mutex.lock();
        defer self.mutex.unlock();
        const mem_stats = self.mem.stats();
        return .{
            .memory_hits = self.memory_hits,
            .disk_hits = self.disk_hits,
            .compiles = self.compiles,
            .corrupt_disk_entries = self.corrupt_disk_entries,
            .disk_write_failures = self.disk_write_failures,
            .memory_entries = mem_stats.entries,
            .memory_live_bytes = mem_stats.live_bytes,
            .memory_evictions = mem_stats.evictions,
        };
    }

    fn configureCacheDir(self: *Cache, spec: CacheDir) error{PathTooLong}!void {
        switch (spec) {
            .disabled => {
                self.disk_enabled = false;
                self.cache_dir_len = 0;
            },
            .path => |custom_path| {
                if (custom_path.len == 0 or custom_path.len >= self.cache_dir_buf.len or
                    std.mem.indexOfScalar(u8, custom_path, 0) != null)
                {
                    return error.PathTooLong;
                }
                @memcpy(self.cache_dir_buf[0..custom_path.len], custom_path);
                self.cache_dir_len = custom_path.len;
                self.disk_enabled = true;
            },
            .default => {
                const resolved_opt = if (self.environ) |env|
                    disk.resolveDefaultDirWithEnviron(env, &self.cache_dir_buf)
                else
                    disk.resolveDefaultDir(&self.cache_dir_buf);
                if (resolved_opt) |resolved| {
                    self.cache_dir_len = resolved.len;
                    self.disk_enabled = true;
                } else {
                    self.disk_enabled = false;
                    self.cache_dir_len = 0;
                }
            },
        }
    }
};
