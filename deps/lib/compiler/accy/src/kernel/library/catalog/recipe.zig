const std = @import("std");

const kernel = @import("../../root.zig");
const library = @import("../root.zig");
const descriptor_mod = @import("descriptor.zig");

const entry = library.entry;
const compaction = library.compaction;
const factor = library.factor;
const image = library.image;
const linalg = library.linalg;
const sort = library.sort;
const sparse = library.sparse;
const spatial = library.spatial;
const histogram = library.histogram;
const indexing = library.indexing;
const loss = library.loss;
const random = library.random;
const scan = library.scan;
const segmented = library.segmented;
const stencil = library.stencil;

const Descriptor = descriptor_mod.Descriptor;
const OwnedDescriptor = descriptor_mod.OwnedDescriptor;

pub const RadixSort = struct {
    instance: sort.RadixSplit,
    structure: enum { radix_split, radix_digit },
};

pub const Recipe = union(enum) {
    prefix_sum: scan.PrefixSum,
    device_scan: scan.DeviceScan,
    filter: compaction.Filter,
    segment_sum: segmented.SegmentSum,
    stencil_window: stencil.Window,
    gather: indexing.Gather,
    scatter: indexing.Scatter,
    scatter_add: indexing.ScatterAdd,
    histogram: histogram.Histogram,
    row_sparse_cross_entropy: loss.RowSparseCrossEntropy,
    philox: random.Philox,
    threefry: random.Threefry,
    squares: random.Squares,
    grid_cells: spatial.GridCells,
    grid_count: spatial.GridCount,
    grid_neighbor_count: spatial.GridNeighborCount,
    blur_pass: image.BlurPass,
    resize: image.Resize,
    batched_cholesky: factor.BatchedCholesky,
    batched_cholesky_solve: factor.BatchedCholeskySolve,
    batched_inverse: factor.BatchedInverse,
    top_k_block: sort.TopKBlock,
    top_k_block_pairs: sort.TopKBlockPairs,
    bitonic_block: sort.BitonicBlock,
    spmv_coo: sparse.SpmvCoo,
    spmv_csr: sparse.SpmvCsr,
    spmm_csr: sparse.SpmmCsr,
    spmv_ell: sparse.SpmvEll,
    spmv_sell: sparse.SpmvSell,
    matrix_product: linalg.MatrixProduct,
    batched_matrix_product: linalg.BatchedMatrixProduct,
    matrix_vector_product: linalg.MatrixVectorProduct,
    outer_product: linalg.OuterProduct,
    radix_sort: RadixSort,

    pub fn recordsThreads(self: Recipe, launch: ?entry.Launch) bool {
        return switch (self) {
            .radix_sort => |sort_recipe| launchRecords(launch, sort_recipe.instance.threads),
            inline else => |instance| launchRecords(launch, instance.threads),
        };
    }

    pub fn describe(self: Recipe, allocator: std.mem.Allocator) !OwnedDescriptor {
        return switch (self) {
            .prefix_sum => |instance| try family(allocator, self, instance, .{
                .specialization = scan.prefixSumFamilySpecialization,
                .name = scan.prefixSumFamilyEntryName,
                .target = scan.prefixSumFamilyTarget,
                .version = scan.prefix_sum_family_version,
                .category = .scan,
            }),
            .device_scan => |instance| try family(allocator, self, instance, .{
                .specialization = scan.deviceScanFamilySpecialization,
                .name = scan.deviceScanFamilyTarget,
                .target = scan.deviceScanFamilyTarget,
                .version = scan.device_scan_family_version,
                .category = .scan,
            }),
            .filter => |instance| try family(allocator, self, instance, .{
                .specialization = compaction.filterFamilySpecialization,
                .name = compaction.filterFamilyEntryName,
                .target = compaction.filterFamilyTarget,
                .version = compaction.filter_family_version,
                .category = .compaction,
            }),
            .segment_sum => |instance| try family(allocator, self, instance, .{
                .specialization = segmented.segmentSumFamilySpecialization,
                .name = segmented.segmentSumFamilyEntryName,
                .target = segmented.segmentSumFamilyTarget,
                .version = segmented.segment_sum_family_version,
                .category = .segmented,
            }),
            .stencil_window => |instance| try family(allocator, self, instance, .{
                .specialization = stencil.windowFamilySpecialization,
                .name = stencil.windowFamilyEntryName,
                .target = stencil.windowFamilyTarget,
                .version = stencil.window_family_version,
                .category = .stencil,
            }),
            .gather => |instance| try family(allocator, self, instance, .{
                .specialization = indexing.gatherFamilySpecialization,
                .name = indexing.gatherFamilyEntryName,
                .target = indexing.gatherFamilyTarget,
                .version = indexing.gather_family_version,
                .category = .indexing,
            }),
            .scatter => |instance| try family(allocator, self, instance, .{
                .specialization = indexing.scatterFamilySpecialization,
                .name = indexing.scatterFamilyEntryName,
                .target = indexing.scatterPipelineTarget,
                .version = indexing.scatter_family_version,
                .category = .indexing,
            }),
            .scatter_add => |instance| try family(allocator, self, instance, .{
                .specialization = indexing.scatterAddFamilySpecialization,
                .name = indexing.scatterAddFamilyEntryName,
                .target = indexing.scatterAddPipelineTarget,
                .version = indexing.scatter_add_family_version,
                .category = .indexing,
            }),
            .histogram => |instance| try family(allocator, self, instance, .{
                .specialization = histogram.histogramFamilySpecialization,
                .name = histogram.histogramFamilyEntryName,
                .target = histogram.histogramFamilyTarget,
                .version = histogram.histogram_family_version,
                .category = .indexing,
            }),
            .row_sparse_cross_entropy => |instance| try family(allocator, self, instance, .{
                .specialization = loss.rowSparseCrossEntropyFamilySpecialization,
                .name = loss.rowSparseCrossEntropyFamilyEntryName,
                .target = loss.rowSparseCrossEntropyFamilyTarget,
                .version = loss.row_sparse_cross_entropy_family_version,
                .category = .loss,
            }),
            .philox => |instance| try family(allocator, self, instance, .{
                .specialization = random.philoxFamilySpecialization,
                .name = random.philoxFamilyEntryName,
                .target = random.philoxFamilyTarget,
                .version = random.philox_family_version,
                .category = .random,
            }),
            .threefry => |instance| try family(allocator, self, instance, .{
                .specialization = random.threefryFamilySpecialization,
                .name = random.threefryFamilyEntryName,
                .target = random.threefryFamilyTarget,
                .version = random.threefry_family_version,
                .category = .random,
            }),
            .squares => |instance| try family(allocator, self, instance, .{
                .specialization = random.squaresFamilySpecialization,
                .name = random.squaresFamilyEntryName,
                .target = random.squaresFamilyTarget,
                .version = random.squares_family_version,
                .category = .random,
            }),
            .grid_cells => |instance| try family(allocator, self, instance, .{
                .specialization = spatial.gridCellsFamilySpecialization,
                .name = spatial.gridCellsFamilyEntryName,
                .target = spatial.gridCellsFamilyTarget,
                .version = spatial.grid_cells_family_version,
                .category = .spatial,
            }),
            .grid_count => |instance| try family(allocator, self, instance, .{
                .specialization = spatial.gridCountFamilySpecialization,
                .name = spatial.gridCountFamilyEntryName,
                .target = spatial.gridCountFamilyTarget,
                .version = spatial.grid_count_family_version,
                .category = .spatial,
            }),
            .grid_neighbor_count => |instance| try family(allocator, self, instance, .{
                .specialization = spatial.gridNeighborCountFamilySpecialization,
                .name = spatial.gridNeighborCountFamilyEntryName,
                .target = spatial.gridNeighborCountFamilyTarget,
                .version = spatial.grid_neighbor_count_family_version,
                .category = .spatial,
            }),
            .blur_pass => |instance| try family(allocator, self, instance, .{
                .specialization = image.blurPassFamilySpecialization,
                .name = image.blurPassFamilyEntryName,
                .target = image.blurPassFamilyTarget,
                .version = image.blur_family_version,
                .category = .image,
            }),
            .resize => |instance| try family(allocator, self, instance, .{
                .specialization = image.resizeFamilySpecialization,
                .name = image.resizeFamilyEntryName,
                .target = image.resizeFamilyTarget,
                .version = image.resize_family_version,
                .category = .image,
            }),
            .batched_cholesky => |instance| try family(allocator, self, instance, .{
                .specialization = factor.batchedCholeskyFamilySpecialization,
                .name = factor.batchedCholeskyFamilyEntryName,
                .target = factor.batchedCholeskyFamilyTarget,
                .version = factor.batched_cholesky_family_version,
                .category = .linalg,
            }),
            .batched_cholesky_solve => |instance| try family(allocator, self, instance, .{
                .specialization = factor.batchedCholeskySolveFamilySpecialization,
                .name = factor.batchedCholeskySolveFamilyEntryName,
                .target = factor.batchedCholeskySolveFamilyTarget,
                .version = factor.batched_cholesky_solve_family_version,
                .category = .linalg,
            }),
            .batched_inverse => |instance| try family(allocator, self, instance, .{
                .specialization = factor.batchedInverseFamilySpecialization,
                .name = factor.batchedInverseFamilyEntryName,
                .target = factor.batchedInverseFamilyTarget,
                .version = factor.batched_inverse_family_version,
                .category = .linalg,
            }),
            .top_k_block => |instance| try family(allocator, self, instance, .{
                .specialization = sort.topKBlockFamilySpecialization,
                .name = sort.topKBlockFamilyEntryName,
                .target = sort.topKBlockFamilyTarget,
                .version = sort.top_k_block_family_version,
                .category = .sort,
            }),
            .top_k_block_pairs => |instance| try family(allocator, self, instance, .{
                .specialization = sort.topKBlockPairsFamilySpecialization,
                .name = sort.topKBlockPairsFamilyEntryName,
                .target = sort.topKBlockPairsFamilyTarget,
                .version = sort.top_k_block_pairs_family_version,
                .category = .sort,
            }),
            .bitonic_block => |instance| try family(allocator, self, instance, .{
                .specialization = sort.bitonicBlockFamilySpecialization,
                .name = sort.bitonicBlockFamilyTarget,
                .target = sort.bitonicBlockFamilyTarget,
                .version = sort.bitonic_block_family_version,
                .category = .sort,
            }),
            .spmv_coo => |instance| try family(allocator, self, instance, .{
                .specialization = sparse.spmvCooFamilySpecialization,
                .name = sparse.spmvCooFamilyEntryName,
                .target = sparse.spmvCooFamilyTarget,
                .version = sparse.spmv_coo_family_version,
                .category = .sparse,
            }),
            .spmv_csr => |instance| try family(allocator, self, instance, .{
                .specialization = sparse.spmvCsrFamilySpecialization,
                .name = sparse.spmvCsrFamilyEntryName,
                .target = sparse.spmvCsrFamilyTarget,
                .version = sparse.spmv_csr_family_version,
                .category = .sparse,
            }),
            .spmm_csr => |instance| try family(allocator, self, instance, .{
                .specialization = sparse.spmmCsrFamilySpecialization,
                .name = sparse.spmmCsrFamilyEntryName,
                .target = sparse.spmmCsrFamilyTarget,
                .version = sparse.spmm_csr_family_version,
                .category = .sparse,
            }),
            .spmv_ell => |instance| try family(allocator, self, instance, .{
                .specialization = sparse.spmvEllFamilySpecialization,
                .name = sparse.spmvEllFamilyEntryName,
                .target = sparse.spmvEllFamilyTarget,
                .version = sparse.spmv_ell_family_version,
                .category = .sparse,
            }),
            .spmv_sell => |instance| try family(allocator, self, instance, .{
                .specialization = sparse.spmvSellFamilySpecialization,
                .name = sparse.spmvSellFamilyEntryName,
                .target = sparse.spmvSellFamilyTarget,
                .version = sparse.spmv_sell_family_version,
                .category = .sparse,
            }),
            .matrix_product => |instance| try family(allocator, self, instance, .{
                .specialization = linalg.matrixProductFamilySpecialization,
                .name = linalg.matrixProductFamilyEntryName,
                .target = linalg.matrixProductFamilyTarget,
                .version = linalg.matrix_product_family_version,
                .category = .linalg,
            }),
            .batched_matrix_product => |instance| try family(allocator, self, instance, .{
                .specialization = linalg.batchedMatrixProductFamilySpecialization,
                .name = linalg.batchedMatrixProductFamilyEntryName,
                .target = linalg.batchedMatrixProductFamilyTarget,
                .version = linalg.batched_matrix_product_family_version,
                .category = .linalg,
            }),
            .matrix_vector_product => |instance| try family(allocator, self, instance, .{
                .specialization = linalg.matrixVectorProductFamilySpecialization,
                .name = linalg.matrixVectorProductFamilyEntryName,
                .target = linalg.matrixVectorProductFamilyTarget,
                .version = linalg.matrix_vector_product_family_version,
                .category = .linalg,
            }),
            .outer_product => |instance| try family(allocator, self, instance, .{
                .specialization = linalg.outerProductFamilySpecialization,
                .name = linalg.outerProductFamilyEntryName,
                .target = linalg.outerProductFamilyTarget,
                .version = linalg.outer_product_family_version,
                .category = .linalg,
            }),
            .radix_sort => |sort_recipe| try radixDescriptor(allocator, self, sort_recipe),
        };
    }

    pub fn createArtifact(
        self: Recipe,
        allocator: std.mem.Allocator,
        handle: kernel.BackendHandle,
        options: entry.ArtifactOptions,
    ) !kernel.OwnedKernelCallArtifact {
        return switch (self) {
            .prefix_sum => |instance| try scan.createPrefixSumFamilyArtifact(
                allocator,
                handle,
                instance,
                options,
            ),
            .filter => |instance| try compaction.createFilterFamilyArtifact(
                allocator,
                handle,
                instance,
                options,
            ),
            .segment_sum => |instance| try segmented.createSegmentSumFamilyArtifact(allocator, handle, instance, options),
            .stencil_window => |instance| try stencil.createWindowFamilyArtifact(allocator, handle, instance, options),
            .gather => |instance| try indexing.createGatherFamilyArtifact(allocator, handle, instance, options),
            .histogram => |instance| try histogram.createHistogramFamilyArtifact(allocator, handle, instance, options),
            .row_sparse_cross_entropy => |instance| try loss.createRowSparseCrossEntropyFamilyArtifact(allocator, handle, instance, options),
            .philox => |instance| try random.createPhiloxFamilyArtifact(allocator, handle, instance, options),
            .threefry => |instance| try random.createThreefryFamilyArtifact(allocator, handle, instance, options),
            .squares => |instance| try random.createSquaresFamilyArtifact(allocator, handle, instance, options),
            .grid_cells => |instance| try spatial.createGridCellsFamilyArtifact(allocator, handle, instance, options),
            .grid_count => |instance| try spatial.createGridCountFamilyArtifact(allocator, handle, instance, options),
            .grid_neighbor_count => |instance| try spatial.createGridNeighborCountFamilyArtifact(allocator, handle, instance, options),
            .blur_pass => |instance| try image.createBlurPassFamilyArtifact(allocator, handle, instance, options),
            .resize => |instance| try image.createResizeFamilyArtifact(allocator, handle, instance, options),
            .batched_cholesky => |instance| try factor.createBatchedCholeskyFamilyArtifact(allocator, handle, instance, options),
            .batched_cholesky_solve => |instance| try factor.createBatchedCholeskySolveFamilyArtifact(allocator, handle, instance, options),
            .batched_inverse => |instance| try factor.createBatchedInverseFamilyArtifact(allocator, handle, instance, options),
            .top_k_block => |instance| try sort.createTopKBlockFamilyArtifact(allocator, handle, instance, options),
            .top_k_block_pairs => |instance| try sort.createTopKBlockPairsFamilyArtifact(allocator, handle, instance, options),
            .bitonic_block => |instance| try sort.createBitonicBlockFamilyArtifact(allocator, handle, instance, options),
            .spmv_coo => |instance| try sparse.createSpmvCooFamilyArtifact(allocator, handle, instance, options),
            .spmv_csr => |instance| try sparse.createSpmvCsrFamilyArtifact(allocator, handle, instance, options),
            .spmm_csr => |instance| try sparse.createSpmmCsrFamilyArtifact(allocator, handle, instance, options),
            .spmv_ell => |instance| try sparse.createSpmvEllFamilyArtifact(allocator, handle, instance, options),
            .spmv_sell => |instance| try sparse.createSpmvSellFamilyArtifact(allocator, handle, instance, options),
            .matrix_product => |instance| try linalg.createMatrixProductFamilyArtifact(allocator, handle, instance, options),
            .batched_matrix_product => |instance| try linalg.createBatchedMatrixProductFamilyArtifact(allocator, handle, instance, options),
            .matrix_vector_product => |instance| try linalg.createMatrixVectorProductFamilyArtifact(allocator, handle, instance, options),
            .outer_product => |instance| try linalg.createOuterProductFamilyArtifact(allocator, handle, instance, options),
            .device_scan, .scatter, .scatter_add, .radix_sort => error.UnknownKernelLibraryEntry,
        };
    }
};

pub fn admitSchedule(selected: ?OwnedDescriptor, schedule: anytype) ?OwnedDescriptor {
    var owned = selected orelse return null;
    const requested = schedule orelse return owned;
    const launch = owned.descriptor.metadata.specialization.launch;
    const admitted = switch (requested) {
        inline else => |threads| launchRecords(launch, threads),
    };
    if (admitted) return owned;
    owned.deinit();
    return null;
}

fn launchRecords(launch: ?entry.Launch, threads: anytype) bool {
    const group = (launch orelse return false).threadgroup;
    return switch (@TypeOf(threads)) {
        u32 => group[0] == threads,
        entry.Threads2D => group[0] == threads.x and group[1] == threads.y,
        entry.Threads3D => group[0] == threads.x and group[1] == threads.y and
            group[2] == threads.z,
        else => @compileError("thread blocks must be one, two or three dimensional"),
    };
}

fn radixDescriptor(
    allocator: std.mem.Allocator,
    recipe: Recipe,
    sort_recipe: RadixSort,
) !OwnedDescriptor {
    var specialization = try sort.radixSplitFamilySpecialization(allocator, sort_recipe.instance);
    errdefer specialization.deinit();
    specialization.value.structure = @tagName(sort_recipe.structure);
    const lifetime_allocator = specialization.allocator();
    const target = switch (sort_recipe.structure) {
        .radix_split => try sort.radixSplitPipelineTarget(lifetime_allocator, sort_recipe.instance),
        .radix_digit => try sort.radixDigitPipelineTarget(lifetime_allocator, sort_recipe.instance),
    };
    return .{
        .descriptor = .{
            .name = target,
            .metadata = .{
                .target = target,
                .version = sort.radix_split_family_version,
                .layer = .logical,
                .category = .sort,
                .specialization = specialization.value,
            },
        },
        .specialization = specialization,
        .recipe = recipe,
    };
}

fn family(
    allocator: std.mem.Allocator,
    recipe: Recipe,
    instance: anytype,
    comptime parts: anytype,
) !OwnedDescriptor {
    var specialization = try parts.specialization(allocator, instance);
    errdefer specialization.deinit();
    const lifetime_allocator = specialization.allocator();
    return .{
        .descriptor = Descriptor{
            .name = try parts.name(lifetime_allocator, instance),
            .metadata = .{
                .target = try parts.target(lifetime_allocator, instance),
                .version = parts.version,
                .layer = .logical,
                .category = parts.category,
                .specialization = specialization.value,
            },
        },
        .specialization = specialization,
        .recipe = recipe,
    };
}
