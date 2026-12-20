pub const Error = error{
    Truncated,
    HeadersTooLarge,
    BadDosHeader,
    BadSignature,
    BadOptionalHeader,
    BadSection,
    BadDirectory,
    BadRelocation,
    UnsupportedRelocation,
    NotRelocatable,
    BadCertificate,
    BadLayout,
    MemoryTooSmall,
};

pub const Machine = enum(u16) {
    unknown = 0,
    i386 = 0x14c,
    arm = 0x1c0,
    thumb = 0x1c2,
    armnt = 0x1c4,
    ia64 = 0x200,
    ebc = 0xebc,
    riscv32 = 0x5032,
    riscv64 = 0x5064,
    riscv128 = 0x5128,
    loongarch32 = 0x6232,
    loongarch64 = 0x6264,
    amd64 = 0x8664,
    arm64 = 0xaa64,
    _,
};

pub const Format = enum(u16) {
    pe32 = 0x10b,
    pe32_plus = 0x20b,
};

pub const Subsystem = enum(u16) {
    unknown = 0,
    native = 1,
    windows_gui = 2,
    windows_cui = 3,
    os2_cui = 5,
    posix_cui = 7,
    native_windows = 8,
    windows_ce_gui = 9,
    efi_application = 10,
    efi_boot_service_driver = 11,
    efi_runtime_driver = 12,
    efi_rom = 13,
    xbox = 14,
    windows_boot_application = 16,
    _,
};

pub const Characteristics = packed struct(u16) {
    relocs_stripped: bool = false,
    executable_image: bool = false,
    line_nums_stripped: bool = false,
    local_syms_stripped: bool = false,
    aggressive_ws_trim: bool = false,
    large_address_aware: bool = false,
    reserved: bool = false,
    bytes_reversed_lo: bool = false,
    machine_32bit: bool = false,
    debug_stripped: bool = false,
    removable_run_from_swap: bool = false,
    net_run_from_swap: bool = false,
    system: bool = false,
    dll: bool = false,
    up_system_only: bool = false,
    bytes_reversed_hi: bool = false,
};

pub const DllCharacteristics = packed struct(u16) {
    reserved: u5 = 0,
    high_entropy_va: bool = false,
    dynamic_base: bool = false,
    force_integrity: bool = false,
    nx_compat: bool = false,
    no_isolation: bool = false,
    no_seh: bool = false,
    no_bind: bool = false,
    appcontainer: bool = false,
    wdm_driver: bool = false,
    guard_cf: bool = false,
    terminal_server_aware: bool = false,
};

pub const SectionFlags = packed struct(u32) {
    reserved_0: u3 = 0,
    type_no_pad: bool = false,
    reserved_4: u1 = 0,
    code: bool = false,
    initialized_data: bool = false,
    uninitialized_data: bool = false,
    link_other: bool = false,
    link_info: bool = false,
    reserved_10: u1 = 0,
    link_remove: bool = false,
    link_comdat: bool = false,
    reserved_13: u2 = 0,
    gprel: bool = false,
    reserved_16: u1 = 0,
    purgeable: bool = false,
    locked: bool = false,
    preload: bool = false,
    alignment: u4 = 0,
    link_nreloc_ovfl: bool = false,
    discardable: bool = false,
    not_cached: bool = false,
    not_paged: bool = false,
    shared: bool = false,
    execute: bool = false,
    read: bool = false,
    write: bool = false,
};

pub const Version = struct {
    major: u16,
    minor: u16,
};

pub const Header = struct {
    machine: Machine,
    number_of_sections: u16,
    time_date_stamp: u32,
    pointer_to_symbol_table: u32,
    number_of_symbols: u32,
    size_of_optional_header: u16,
    characteristics: Characteristics,
};

pub const Optional = struct {
    format: Format,
    linker_version: Version,
    size_of_code: u32,
    size_of_initialized_data: u32,
    size_of_uninitialized_data: u32,
    address_of_entry_point: u32,
    base_of_code: u32,
    base_of_data: u32,
    image_base: u64,
    section_alignment: u32,
    file_alignment: u32,
    operating_system_version: Version,
    image_version: Version,
    subsystem_version: Version,
    win32_version_value: u32,
    size_of_image: u32,
    size_of_headers: u32,
    checksum: u32,
    subsystem: Subsystem,
    dll_characteristics: DllCharacteristics,
    size_of_stack_reserve: u64,
    size_of_stack_commit: u64,
    size_of_heap_reserve: u64,
    size_of_heap_commit: u64,
    loader_flags: u32,
    number_of_rva_and_sizes: u32,
};

pub const Directory = struct {
    address: u32,
    size: u32,

    pub const Kind = enum(u4) {
        exports,
        imports,
        resources,
        exceptions,
        certificates,
        base_relocations,
        debug,
        architecture,
        global_pointer,
        thread_storage,
        load_config,
        bound_imports,
        import_addresses,
        delay_imports,
        clr_runtime,
        reserved,
    };
};

pub const Section = struct {
    index: u16,
    name: []const u8,
    virtual_size: u32,
    virtual_address: u32,
    size_of_raw_data: u32,
    pointer_to_raw_data: u32,
    pointer_to_relocations: u32,
    pointer_to_linenumbers: u32,
    number_of_relocations: u16,
    number_of_linenumbers: u16,
    characteristics: SectionFlags,

    pub fn memorySize(self: Section) u32 {
        return if (self.virtual_size == 0) self.size_of_raw_data else self.virtual_size;
    }

    pub fn fileSize(self: Section) u32 {
        return @min(self.memorySize(), self.size_of_raw_data);
    }
};

pub const Relocation = struct {
    kind: Kind,
    address: u32,
    adjust: u16 = 0,

    pub const Kind = enum(u4) {
        absolute = 0,
        high = 1,
        low = 2,
        highlow = 3,
        highadj = 4,
        dir64 = 10,
        _,
    };
};

pub const Certificate = struct {
    revision: u16,
    kind: Kind,
    bytes: []const u8,

    pub const Kind = enum(u16) {
        x509 = 1,
        pkcs_signed_data = 2,
        reserved = 3,
        ts_stack_signed = 4,
        _,
    };
};
