pub const libraries = [_][]const u8{ "libc.so", "libm.so", "libmvec.so", "ld-linux" };

pub const runtime_symbols = errno ++ allocation ++ loading ++ math ++
    files ++ sockets ++ memory ++ processes ++ signals ++ time ++ random;

pub const runtime_prefixes = [_][]const u8{ "__libc_", "pthread_" };

const errno = [_][]const u8{
    "__errno_location", "__errno", "___errno", "__error", "_errno", "_errnop", "errno",
};

const allocation = [_][]const u8{
    "malloc", "free", "calloc", "realloc", "aligned_alloc", "posix_memalign",
};

const loading = [_][]const u8{ "dlopen", "dlsym", "dlclose", "dlerror", "getauxval" };

const math = [_][]const u8{ "exp", "log", "pow", "sin", "cos" };

const files = [_][]const u8{
    "open",         "open64",        "openat",            "openat64",         "close",
    "close_range",  "read",          "write",             "pread",            "pread64",
    "lseek",        "lseek64",       "dup",               "dup2",             "dup3",
    "pipe",         "pipe2",         "fcntl",             "fcntl64",          "ioctl",
    "poll",         "ppoll",         "flock",             "ftruncate",        "ftruncate64",
    "fstat",        "fstat64",       "fstatat",           "fstatat64",        "statx",
    "access",       "faccessat",     "mkdirat",           "mknodat",          "unlinkat",
    "renameat2",    "readlink",      "getdents64",        "getcwd",           "chdir",
    "fchdir",       "umask",         "fdatasync",         "syncfs",           "mount",
    "memfd_create", "inotify_init1", "inotify_add_watch", "inotify_rm_watch", "tcgetattr",
    "tcsetattr",
};

const sockets = [_][]const u8{
    "socket",      "socketpair", "connect", "bind",       "listen",
    "accept",      "accept4",    "send",    "sendto",     "sendmsg",
    "recv",        "recvfrom",   "recvmsg", "getsockopt", "setsockopt",
    "getsockname", "shutdown",
};

const memory = [_][]const u8{ "mmap", "mmap64", "munmap", "mprotect", "madvise" };

const processes = [_][]const u8{
    "fork",              "clone",             "execve",    "execveat",     "exit",
    "_exit",             "_Exit",             "wait4",     "waitid",       "waitpid",
    "pidfd_open",        "pause",             "kill",      "getpid",       "getppid",
    "gettid",            "getuid",            "getgid",    "geteuid",      "getegid",
    "getpgid",           "setpgid",           "getsid",    "setsid",       "prctl",
    "personality",       "unshare",           "uname",     "getrlimit",    "getrlimit64",
    "setrlimit",         "setrlimit64",       "getrusage", "getpriority",  "setpriority",
    "sched_getaffinity", "sched_setaffinity", "getcpu",    "sched_getcpu", "syscall",
};

const signals = [_][]const u8{
    "raise",       "sigaction",  "sigaltstack", "sigprocmask",
    "sigemptyset", "sigfillset", "sigaddset",   "sigismember",
};

const time = [_][]const u8{
    "clock_gettime", "nanosleep", "timer_create", "timer_settime", "timer_delete",
};

const random = [_][]const u8{"getrandom"};
