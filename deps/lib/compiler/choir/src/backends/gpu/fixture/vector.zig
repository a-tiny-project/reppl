pub fn splatKernel(comptime elem: []const u8, comptime vector: []const u8) []const u8 {
    const m = "!memref<?,arith." ++ elem ++ ",device>";
    return "builtin.module() {\n  ^bb0:\n    func.func() {\n        input_count = 1:i64,\n" ++
        "        input_types = [" ++ m ++ "],\n" ++
        "        input_types_text = \"" ++ m ++ "\",\n" ++
        "        kernel = #attr<func.kernel>,\n" ++
        "        sym_name = #attr<func.sym_name>(\"test_splat\")\n      } {\n" ++
        "      ^bb0(%0: " ++ m ++ "):\n" ++
        "        %1 = gpu.global_idx() {dim = #attr<gpu.dim>(\"x\")} : !arith.index\n" ++
        "        %2 = memref.load(%0, %1) : !arith." ++ elem ++ "\n" ++
        "        %3 = arith.splat(%2) : !arith." ++ vector ++ "\n" ++
        "        %4 = arith.extract(%3) {index = 0:i64} : !arith." ++ elem ++ "\n" ++
        "        memref.store(%4, %0, %1)\n        func.return()\n    }\n}\n";
}
