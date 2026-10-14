/* The one file that names Lean's C API.

   It unpacks byte arrays, strings, and scalar arguments, calls the plain C-ABI
   entries the Zig side exports, and boxes their answers. Lean allocation and
   object access stay here because the static inline helpers cannot link from
   Zig.

   A compiled program crosses as a Lean external object holding the runtime's
   64-bit handle. Its class's finalizer releases the program, so a slot is
   freed exactly when the last Lean reference to its program drops, and never
   while a call through that reference runs. No function here drops a Lean
   reference while it is inside a runtime entry. */

#include <lean/lean.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

struct reppl_church_capacity {
    uint64_t programs;
    uint64_t live;
    uint64_t context_bytes;
    uint64_t scratch_bytes;
    uint64_t engine_bytes;
    uint64_t mapped_bytes;
    uint64_t module_bytes;
    uint64_t answer_bytes;
    uint64_t lanes;
    uint64_t source_operations;
    uint64_t nesting_depth;
    uint64_t loop_lanes;
    uint64_t type_nodes;
    uint64_t type_bytes;
    uint64_t rank;
    uint64_t conversion_steps;
    uint64_t bindings;
    uint64_t prefix_sums;
    uint64_t frames;
    uint64_t atoms;
    uint64_t list_summaries;
    uint64_t list_bindings;
    uint64_t list_layouts;
    uint64_t list_paths;
    uint64_t list_work;
    uint64_t list_values;
    uint64_t list_bytes;
    uint64_t literal_lanes;
    uint64_t literal_bytes;
    uint64_t literal_nodes;
    uint64_t literal_depth;
    uint64_t literal_operations;
    uint64_t context_peak;
    uint64_t scratch_peak;
    uint64_t engine_peak;
    int32_t exhausted_region;
    uint64_t exhausted_limit;
    uint64_t exhausted_in_use;
    uint64_t exhausted_request;
    uint64_t exhausted_module;
    char exhausted_segment[32];
};

int32_t reppl_church_capacity(struct reppl_church_capacity *capacity);

int32_t reppl_church_round_trip_bytes(const uint8_t *module, size_t module_length, uint8_t *answer,
                                      size_t answer_capacity, size_t *written);

int32_t reppl_church_compile(const uint8_t *module, size_t module_length,
                             const uint8_t *argument_key, size_t argument_key_length,
                             const uint8_t *answer_key, size_t answer_key_length, uint64_t budget,
                             uint64_t *handle);

int32_t reppl_church_call(uint64_t handle, const uint64_t *arguments, size_t argument_count,
                          uint64_t *answer, size_t answer_capacity, uint64_t *workspace,
                          size_t workspace_capacity, size_t *written);

int32_t reppl_church_needs(uint64_t handle, uint64_t *answer_lanes, uint64_t *workspace_bytes,
                           uint64_t *list_capacity_present, uint64_t *list_capacity,
                           uint64_t *list_input_bound_present, uint64_t *list_input_bound);

int32_t reppl_church_release(uint64_t handle);

int32_t reppl_church_reseed(uint64_t seed);

int32_t reppl_church_check(uint8_t mode, uint8_t *previous);

/* The outcomes whose message names the region that refused: the memory
   regions, the workspace, and every count bound. */
static int church_names_region(int32_t status) {
    switch (status) {
    case 4:  /* working_memory_exhausted */
    case 21: /* source_operations_exceeded */
    case 22: /* conversion_steps_exceeded */
    case 23: /* nesting_depth_exceeded */
    case 24: /* bindings_exceeded */
    case 25: /* value_lanes_exceeded */
    case 26: /* type_key_too_long */
    case 27: /* type_nodes_exceeded */
    case 30: /* context_memory_exhausted */
    case 31: /* program_memory_exhausted */
    case 32: /* tensor_storage_exceeded */
    case 35: /* rank_exceeded */
    case 36: /* prefix_sums_exceeded */
    case 38: /* loop_lanes_exceeded */
    case 39: /* frames_exceeded */
    case 53: /* literal_lanes_exceeded */
    case 54: /* literal_bytes_exceeded */
    case 55: /* literal_nodes_exceeded */
    case 56: /* literal_depth_exceeded */
    case 57: /* literal_operations_exceeded */
    case 40: /* atoms_exceeded */
    case 59: /* target_bound_exceeded */
        return 1;
    default:
        return 0;
    }
}

/* The regions after the workspace count what they are named for, not bytes. */
enum { church_first_count_region = 4 };

/* The region of a bound Choir's target declares, which its segment names. */
enum { church_target_region = 21 };

/* Each region's name and what it counts, by `runtime.Region`'s order. */
static const char *const church_regions[][2] = {
    {"context", "bytes"},
    {"scratch", "bytes"},
    {"engine", "bytes"},
    {"workspace", "bytes"},
    {"shape", "axes"},
    {"operations", "operations"},
    {"nesting", "levels"},
    {"lanes", "lanes"},
    {"loop lanes", "lanes"},
    {"type nodes", "nodes"},
    {"type key", "bytes"},
    {"conversion steps", "steps"},
    {"bindings", "bindings"},
    {"prefix sums", "prefix sums"},
    {"frames", "frames"},
    {"atoms", "atoms"},
    {"literal lanes", "lanes"},
    {"literal bytes", "bytes"},
    {"literal nodes", "nodes"},
    {"literal depth", "levels"},
    {"literal operations", "operations"},
    {"target", ""},
};

enum { church_region_count = sizeof church_regions / sizeof church_regions[0] };
_Static_assert(church_region_count == church_target_region + 1, "the target region is the last");

/* A refusal carries the native side's code verbatim. The code names the step
   that refused rather than the symptom, so the message stays short. An
   exhausted memory region is named with its limit, the bytes in use, and the
   request that did not fit; an exceeded count bound with its limit, the count
   held when it refused, and the count that did not fit; and a target bound
   with its architecture, its limit, and what the function asked for. */
static lean_obj_res church_refusal(int32_t status, const char *step) {
    char message[256];
    struct reppl_church_capacity capacity;
    if (church_names_region(status) && reppl_church_capacity(&capacity) == 0 &&
        capacity.exhausted_region >= 0 && capacity.exhausted_region < church_region_count) {
        const char *const *region = church_regions[capacity.exhausted_region];
        if (capacity.exhausted_region == church_target_region) {
            snprintf(message, sizeof message,
                     "%s: Choir's %s bound of %llu refused a function that asked for %llu, "
                     "module of %llu bytes",
                     step, capacity.exhausted_segment, (unsigned long long)capacity.exhausted_limit,
                     (unsigned long long)(capacity.exhausted_in_use + capacity.exhausted_request),
                     (unsigned long long)capacity.exhausted_module);
        } else if (capacity.exhausted_region < church_first_count_region) {
            snprintf(message, sizeof message,
                     "%s: the %s region%s%s refused %llu bytes with %llu of %llu in use, "
                     "module of %llu bytes",
                     step, region[0], capacity.exhausted_segment[0] != 0 ? " segment " : "",
                     capacity.exhausted_segment, (unsigned long long)capacity.exhausted_request,
                     (unsigned long long)capacity.exhausted_in_use,
                     (unsigned long long)capacity.exhausted_limit,
                     (unsigned long long)capacity.exhausted_module);
        } else {
            snprintf(message, sizeof message,
                     "%s: the %s bound of %llu %s refused %llu with %llu held, module of "
                     "%llu bytes",
                     step, region[0], (unsigned long long)capacity.exhausted_limit, region[1],
                     (unsigned long long)capacity.exhausted_request,
                     (unsigned long long)capacity.exhausted_in_use,
                     (unsigned long long)capacity.exhausted_module);
        }
        step = message;
    }
    return lean_io_result_mk_error(
        lean_mk_io_error_other_error((uint32_t)status, lean_mk_string(step)));
}

static void church_program_finalize(void *program) {
    /* A program released some other way answers `no_program`, which is the
       state a finalizer wants, so the status is not read. */
    (void)reppl_church_release((uint64_t)(uintptr_t)program);
}

static void church_program_foreach(void *program, b_lean_obj_arg action) {
    (void)program;
    (void)action;
}

static lean_external_class *church_program_class;
static pthread_once_t church_once = PTHREAD_ONCE_INIT;

/* Register the program class, once. */
static void church_initialize(void) {
    church_program_class =
        lean_register_external_class(church_program_finalize, church_program_foreach);
}

/* Every byte-answering entry has the same shape: allocate the answer at the
   capacity the native side names, call, then shrink to what was written. */
LEAN_EXPORT lean_obj_res reppl_church_round_trip(b_lean_obj_arg module, lean_obj_arg world) {
    (void)world;
    struct reppl_church_capacity capacity;
    int32_t status = reppl_church_capacity(&capacity);
    if (status != 0)
        return church_refusal(status, "the church runtime refused to name its capacity");
    size_t answer_capacity = (size_t)capacity.answer_bytes;
    lean_object *answer = lean_alloc_sarray(1, answer_capacity, answer_capacity);
    size_t written = 0;
    status = reppl_church_round_trip_bytes(lean_sarray_cptr(module), lean_sarray_size(module),
                                           lean_sarray_cptr(answer), answer_capacity, &written);
    if (status != 0) {
        lean_dec_ref(answer);
        return church_refusal(status, "the church runtime refused the module");
    }
    lean_sarray_set_size(answer, written);
    return lean_io_result_mk_ok(answer);
}

LEAN_EXPORT lean_obj_res reppl_church_lean_compile(b_lean_obj_arg module, b_lean_obj_arg argument,
                                                   b_lean_obj_arg answer, uint64_t budget,
                                                   lean_obj_arg world) {
    (void)world;
    pthread_once(&church_once, church_initialize);
    uint64_t handle = 0;
    int32_t status = reppl_church_compile(
        lean_sarray_cptr(module), lean_sarray_size(module),
        (const uint8_t *)lean_string_cstr(argument), lean_string_size(argument) - 1,
        (const uint8_t *)lean_string_cstr(answer), lean_string_size(answer) - 1, budget, &handle);
    if (status != 0)
        return church_refusal(status, "the church runtime refused to compile");
    return lean_io_result_mk_ok(
        lean_alloc_external(church_program_class, (void *)(uintptr_t)handle));
}

/* Option UInt64 carries its generic payload boxed, including Some 0. */
static lean_object *church_optional(uint64_t present, uint64_t value) {
    if (!present)
        return lean_box(0);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, lean_box_uint64(value));
    return some;
}

/* Needs has two object fields followed by two unboxed UInt64 fields.
   Scalar offsets count bytes from the first object field, not its tail. */
LEAN_EXPORT lean_obj_res reppl_church_lean_needs(b_lean_obj_arg program, lean_obj_arg world) {
    (void)world;
    uint64_t lanes = 0;
    uint64_t bytes = 0;
    uint64_t policy[4] = {0};
    int32_t status =
        reppl_church_needs((uint64_t)(uintptr_t)lean_get_external_data(program), &lanes, &bytes,
                           &policy[0], &policy[1], &policy[2], &policy[3]);
    if (status != 0)
        return church_refusal(status, "the church runtime refused to name a program's needs");
    lean_object *needs = lean_alloc_ctor(0, 2, 2 * sizeof(uint64_t));
    lean_ctor_set(needs, 0, church_optional(policy[0], policy[1]));
    lean_ctor_set(needs, 1, church_optional(policy[2], policy[3]));
    lean_ctor_set_uint64(needs, 2 * sizeof(void *), lanes);
    lean_ctor_set_uint64(needs, 2 * sizeof(void *) + sizeof(uint64_t), bytes);
    return lean_io_result_mk_ok(needs);
}

/* A fresh byte array of `bytes` zero bytes, so no word a program leaves
   unwritten shows Lean what the allocator held. */
static lean_object *church_zeros(size_t bytes) {
    lean_object *array = lean_alloc_sarray(1, bytes, bytes);
    memset(lean_sarray_cptr(array), 0, bytes);
    return array;
}

/* A workspace of exactly the bytes a program needs. */
LEAN_EXPORT lean_obj_res reppl_church_lean_workspace(b_lean_obj_arg program, lean_obj_arg world) {
    (void)world;
    uint64_t lanes = 0;
    uint64_t bytes = 0;
    uint64_t policy[4] = {0};
    int32_t status =
        reppl_church_needs((uint64_t)(uintptr_t)lean_get_external_data(program), &lanes, &bytes,
                           &policy[0], &policy[1], &policy[2], &policy[3]);
    if (status == 0 && bytes > SIZE_MAX)
        status = 34;
    if (status != 0)
        return church_refusal(status, "the church runtime refused to name a program's needs");
    return lean_io_result_mk_ok(church_zeros((size_t)bytes));
}

/* Arguments, answers, and the workspace cross as byte arrays of little-endian
   64-bit words, and the runtime reads and writes the arrays' own words.

   The answer is sized from the program's own needs, and is written in place
   when the caller holds its only reference and it has room. The workspace is
   the caller's, at its size: one smaller than the program needs is refused.
   It is written in place when the caller holds its only reference, and is
   otherwise replaced by zeros of the same size, so no shared array changes.
   Both come back, so a caller in a loop allocates neither again. */
LEAN_EXPORT lean_obj_res reppl_church_lean_call(b_lean_obj_arg program, b_lean_obj_arg arguments,
                                                lean_obj_arg answer, lean_obj_arg workspace,
                                                lean_obj_arg world) {
    (void)world;
    pthread_once(&church_once, church_initialize);
    uint64_t handle = (uint64_t)(uintptr_t)lean_get_external_data(program);
    size_t bytes = lean_sarray_size(arguments);
    uint64_t lanes = 0;
    uint64_t need = 0;
    uint64_t policy[4] = {0};
    int32_t status = bytes % sizeof(uint64_t) != 0
                         ? 16
                         : reppl_church_needs(handle, &lanes, &need, &policy[0], &policy[1],
                                              &policy[2], &policy[3]);
    if (status == 0 && lanes > SIZE_MAX / sizeof(uint64_t))
        status = 34;
    if (status != 0) {
        lean_dec_ref(answer);
        lean_dec_ref(workspace);
        return church_refusal(status, "the church runtime refused the call");
    }
    size_t answer_bytes = (size_t)lanes * sizeof(uint64_t);
    if (!lean_is_exclusive(answer) || lean_sarray_capacity(answer) < answer_bytes) {
        lean_dec_ref(answer);
        answer = lean_alloc_sarray(1, 0, answer_bytes);
    }
    size_t workspace_bytes = lean_sarray_size(workspace);
    if (!lean_is_exclusive(workspace)) {
        lean_dec_ref(workspace);
        workspace = church_zeros(workspace_bytes);
    }
    size_t written = 0;
    status = reppl_church_call(
        handle, (const uint64_t *)lean_sarray_cptr(arguments), bytes / sizeof(uint64_t),
        (uint64_t *)lean_sarray_cptr(answer), answer_bytes / sizeof(uint64_t),
        (uint64_t *)lean_sarray_cptr(workspace), workspace_bytes / sizeof(uint64_t), &written);
    if (status != 0) {
        lean_dec_ref(answer);
        lean_dec_ref(workspace);
        return church_refusal(status, "the church runtime refused the call");
    }
    lean_sarray_set_size(answer, written * sizeof(uint64_t));
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, answer);
    lean_ctor_set(pair, 1, workspace);
    return lean_io_result_mk_ok(pair);
}

LEAN_EXPORT lean_obj_res reppl_church_lean_reseed(uint64_t seed, lean_obj_arg world) {
    (void)world;
    int32_t status = reppl_church_reseed(seed);
    if (status != 0)
        return church_refusal(status, "the church runtime refused the seed");
    return lean_io_result_mk_ok(lean_box(0));
}

/* The check before, as the enumeration Lean passes and boxes. */
LEAN_EXPORT lean_obj_res reppl_church_lean_check(uint8_t mode, lean_obj_arg world) {
    (void)world;
    uint8_t previous = 0;
    int32_t status = reppl_church_check(mode, &previous);
    if (status != 0)
        return church_refusal(status, "the church runtime refused the check");
    return lean_io_result_mk_ok(lean_box(previous));
}

/* The capacity as twenty-seven words, in the struct's order, and the
   exhausted segment's name. The region word is zero when nothing has refused
   and one more than the runtime's region otherwise. */
LEAN_EXPORT lean_obj_res reppl_church_lean_capacity(lean_obj_arg world) {
    (void)world;
    struct reppl_church_capacity capacity;
    int32_t status = reppl_church_capacity(&capacity);
    if (status != 0)
        return church_refusal(status, "the church runtime refused to name its capacity");
    uint64_t words[] = {
        capacity.programs,
        capacity.live,
        capacity.context_bytes,
        capacity.scratch_bytes,
        capacity.engine_bytes,
        capacity.mapped_bytes,
        capacity.module_bytes,
        capacity.answer_bytes,
        capacity.lanes,
        capacity.source_operations,
        capacity.nesting_depth,
        capacity.loop_lanes,
        capacity.type_nodes,
        capacity.type_bytes,
        capacity.rank,
        capacity.conversion_steps,
        capacity.bindings,
        capacity.prefix_sums,
        capacity.frames,
        capacity.atoms,
        capacity.list_summaries,
        capacity.list_bindings,
        capacity.list_layouts,
        capacity.list_paths,
        capacity.list_work,
        capacity.list_values,
        capacity.list_bytes,
        capacity.context_peak,
        capacity.scratch_peak,
        capacity.engine_peak,
        (uint64_t)(capacity.exhausted_region + 1),
        capacity.exhausted_limit,
        capacity.exhausted_in_use,
        capacity.exhausted_request,
        capacity.exhausted_module,
        capacity.literal_lanes,
        capacity.literal_bytes,
        capacity.literal_nodes,
        capacity.literal_depth,
        capacity.literal_operations,
    };
    size_t count = sizeof words / sizeof words[0];
    lean_object *array = lean_alloc_array(count, count);
    for (size_t index = 0; index < count; index++)
        lean_array_set_core(array, index, lean_box_uint64(words[index]));
    capacity.exhausted_segment[sizeof capacity.exhausted_segment - 1] = 0;
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, array);
    lean_ctor_set(pair, 1, lean_mk_string(capacity.exhausted_segment));
    return lean_io_result_mk_ok(pair);
}
