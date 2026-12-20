module

public import RePPL.Inference.Circuits.Discrete
public import RePPL.Inference.Circuits.Discrete.Runtime
public import RePPL.Inference.Circuits.Extraction
public import RePPL.Inference.Circuits.IntervalWeights
public import RePPL.Inference.Circuits.Preserve
public import RePPL.Inference.Circuits.SharedRandomness
public import RePPL.Inference.Circuits.Pruning

/-! # RePPL.Circuits

Probabilistic circuit peer guarantee library: discrete and continuous circuit
compilation, exact circuit folds, compositional unnormalized preservation with
memoized shared randomness (`mem` / `CoincidingKeys`), 3-mode `retained +
residual` bounded pruning (exact backoff, deterministic bounds, properly-weighted
hybrid estimators), and circuit-backed inference witnesses. -/

@[expose] public section
