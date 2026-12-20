module

public import RePPL.Inference.Circuits.Discrete
public import RePPL.Inference.Circuits.Discrete.Runtime
public import RePPL.Inference.Circuits.Extraction
public import RePPL.Inference.Circuits.IntervalWeights
public import RePPL.Inference.Circuits.Preserve
public import RePPL.Inference.Circuits.SharedRandomness
public import RePPL.Inference.Circuits.Pruning

/-! # Inference with probabilistic circuits

We can compile a probabilistic program to a circuit and compute an integral by
evaluating the circuit. The correctness proof relates the result to the
unnormalized measure of the original program. When two calls to a memoized
function use the same key, the circuit must preserve their shared randomness
(`CoincidingKeys`).

For discrete and continuous models the library provides rules for extracting
and evaluating circuits. If we keep only part of a circuit, we can evaluate
the remainder exactly, bound its contribution or estimate it with a properly
weighted sampler. -/

@[expose] public section
