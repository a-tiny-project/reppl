module

public meta import Trust.Claim
public import RePPL.Aggregated

/-! # RePPL

With `import RePPL` we can write a probabilistic program, specify an inference
problem for it, and use tactics to construct an algorithm together with a
proof that it solves the problem.

For example, `Examples.WeightedCoin` asks for a sampler that returns a coin
flip and an importance weight. The proof relates the distribution of these
pairs to the measure defined by the model.

Lake generates `RePPL.Aggregated` from the modules in `RePPL/`. The examples
have their own import, `Examples`. To evaluate a program as Lean checks its
proof, import `RePPLRun` as well. Keeping the evaluator in a separate library
lets us check the proofs in `RePPL` independently of the code that runs the
algorithms. -/

@[expose] public section
