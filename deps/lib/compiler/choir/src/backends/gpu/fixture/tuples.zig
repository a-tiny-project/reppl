fn carried(comptime trips: []const u8, comptime body: []const u8) []const u8 {
    const m = "!memref<?,arith.f32,device>";
    return "builtin.module() {\n  ^bb0:\n    func.func() {\n        input_count = 4:i64,\n" ++
        "        input_types = [" ++ m ++ ", " ++ m ++ ", " ++ m ++ ", " ++ m ++ "],\n" ++
        "        input_types_text = \"" ++ m ++ "," ++ m ++ "," ++ m ++ "," ++ m ++ "\",\n" ++
        "        kernel = #attr<func.kernel>,\n" ++
        "        sym_name = #attr<func.sym_name>(\"test_tuple\")\n      } {\n" ++
        "      ^bb0(%0: " ++ m ++ ", %1: " ++ m ++ ", %2: " ++ m ++ ", %3: " ++ m ++ "):\n" ++
        "        %4 = arith.constant() properties(0:i64) : !arith.index\n" ++
        "        %5 = arith.constant() properties(1:i64) : !arith.index\n" ++
        "        %6 = arith.constant() properties(2:i64) : !arith.index\n" ++
        "        %7 = memref.load(%1, %4) : !arith.f32\n" ++
        "        %8 = memref.load(%2, %4) : !arith.f32\n" ++
        "        %9 = memref.load(%3, %4) : !arith.f32\n" ++
        "        %10 = arith.constant() properties(0:i64) : !arith.i32\n" ++
        "        %11 = arith.constant() properties(1:i64) : !arith.i32\n" ++
        "        %12 = arith.constant() properties(" ++ trips ++ ":i64) : !arith.i32\n" ++
        "        %13, %14, %15, %16 = scf.while(%10, %7, %8, %9) : " ++
        "!arith.i32, !arith.f32, !arith.f32, !arith.f32 {\n" ++
        "          ^bb0(%17: !arith.i32, %18: !arith.f32, %19: !arith.f32, %20: !arith.f32):\n" ++
        "            %21 = arith.cmp(%17, %12) {\n" ++
        "                predicate = #attr<arith.predicate>(\"lt\")\n" ++
        "              } : !arith.bool\n" ++
        "            scf.condition(%21, %17, %18, %19, %20)\n" ++
        "        } {\n" ++
        "          ^bb0(%22: !arith.i32, %23: !arith.f32, %24: !arith.f32, %25: !arith.f32):\n" ++
        "            %26 = arith.add(%22, %11) : !arith.i32\n" ++
        body ++
        "        }\n" ++
        "        memref.store(%14, %0, %4)\n" ++
        "        memref.store(%15, %0, %5)\n" ++
        "        memref.store(%16, %0, %6)\n" ++
        "        func.return()\n    }\n}\n";
}

fn yielded(comptime values: []const u8) []const u8 {
    return carried("1", "            scf.yield(%26, " ++ values ++ ")\n");
}

pub const swap = yielded("%24, %23, %25");
pub const three_cycle = yielded("%24, %25, %23");
pub const repeated_source = yielded("%23, %23, %25");
pub const identity = yielded("%23, %24, %25");

fn forLoop(comptime values: []const u8) []const u8 {
    const m = "!memref<?,arith.f32,device>";
    return "builtin.module() {\n  ^bb0:\n    func.func() {\n        input_count = 4:i64,\n" ++
        "        input_types = [" ++ m ++ ", " ++ m ++ ", " ++ m ++ ", " ++ m ++ "],\n" ++
        "        input_types_text = \"" ++ m ++ "," ++ m ++ "," ++ m ++ "," ++ m ++ "\",\n" ++
        "        kernel = #attr<func.kernel>,\n" ++
        "        sym_name = #attr<func.sym_name>(\"test_tuple\")\n      } {\n" ++
        "      ^bb0(%0: " ++ m ++ ", %1: " ++ m ++ ", %2: " ++ m ++ ", %3: " ++ m ++ "):\n" ++
        "        %4 = arith.constant() properties(0:i64) : !arith.index\n" ++
        "        %5 = arith.constant() properties(1:i64) : !arith.index\n" ++
        "        %6 = arith.constant() properties(2:i64) : !arith.index\n" ++
        "        %7 = memref.load(%1, %4) : !arith.f32\n" ++
        "        %8 = memref.load(%2, %4) : !arith.f32\n" ++
        "        %9 = memref.load(%3, %4) : !arith.f32\n" ++
        "        %10, %11, %12 = scf.for(%4, %5, %5, %7, %8, %9) : " ++
        "!arith.f32, !arith.f32, !arith.f32 {\n" ++
        "          ^bb0(%13: !arith.index, %14: !arith.f32, %15: !arith.f32, %16: !arith.f32):\n" ++
        "            scf.yield(" ++ values ++ ")\n" ++
        "        }\n" ++
        "        memref.store(%10, %0, %4)\n" ++
        "        memref.store(%11, %0, %5)\n" ++
        "        memref.store(%12, %0, %6)\n" ++
        "        func.return()\n    }\n}\n";
}

pub const for_swap = forLoop("%15, %14, %16");
pub const for_three_cycle = forLoop("%15, %16, %14");
pub const for_repeated_source = forLoop("%14, %14, %16");
pub const for_identity = forLoop("%14, %15, %16");

pub const nested_conditional = carried(
    "2",
    "            %27 = arith.cmp(%22, %11) {\n" ++
        "                predicate = #attr<arith.predicate>(\"lt\")\n" ++
        "              } : !arith.bool\n" ++
        "            %28, %29 = scf.if(%27) : !arith.f32, !arith.f32 {\n" ++
        "              ^bb0:\n" ++
        "                scf.yield(%24, %23)\n" ++
        "            } {\n" ++
        "              ^bb0:\n" ++
        "                scf.yield(%23, %24)\n" ++
        "            }\n" ++
        "            scf.yield(%26, %28, %29, %25)\n",
);

pub const before_values = "builtin.module() {\n  ^bb0:\n    func.func() {\n" ++
    "        input_count = 2:i64,\n" ++
    "        input_types = [!memref<?,arith.i32,device>, !memref<?,arith.i32,device>],\n" ++
    "        input_types_text = \"!memref<?,arith.i32,device>,!memref<?,arith.i32,device>\",\n" ++
    "        kernel = #attr<func.kernel>,\n" ++
    "        sym_name = #attr<func.sym_name>(\"test_tuple\")\n      } {\n" ++
    "      ^bb0(%0: !memref<?,arith.i32,device>, %1: !memref<?,arith.i32,device>):\n" ++
    "        %2 = arith.constant() properties(0:i64) : !arith.index\n" ++
    "        %3 = arith.constant() properties(1:i64) : !arith.index\n" ++
    "        %4 = memref.load(%1, %2) : !arith.i32\n" ++
    "        %5 = arith.constant() properties(0:i64) : !arith.i32\n" ++
    "        %6 = arith.constant() properties(1:i64) : !arith.i32\n" ++
    "        %7 = arith.constant() properties(3:i64) : !arith.i32\n" ++
    "        %8, %9 = scf.while(%5, %4) : !arith.i32, !arith.i32 {\n" ++
    "          ^bb0(%10: !arith.i32, %11: !arith.i32):\n" ++
    "            %12 = arith.add(%10, %6) : !arith.i32\n" ++
    "            %13 = arith.add(%11, %12) : !arith.i32\n" ++
    "            %14 = arith.cmp(%12, %7) {\n" ++
    "                predicate = #attr<arith.predicate>(\"lt\")\n" ++
    "              } : !arith.bool\n" ++
    "            scf.condition(%14, %12, %13)\n" ++
    "        } {\n" ++
    "          ^bb0(%15: !arith.i32, %16: !arith.i32):\n" ++
    "            scf.yield(%15, %16)\n" ++
    "        }\n" ++
    "        memref.store(%8, %0, %2)\n" ++
    "        memref.store(%9, %0, %3)\n" ++
    "        func.return()\n    }\n}\n";
