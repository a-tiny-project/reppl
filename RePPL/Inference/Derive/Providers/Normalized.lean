module

public import RePPL.Inference.Weighted.Unit
public import RePPL.Inference.Derive.Candidate
public meta import RePPL.Inference.Derive.Candidate
public meta import RePPL.Inference.Derive.Continuous

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Factor

private meta partial def hasProbabilityLaw (program : Lean.Expr) : Lean.MetaM Bool := do
  let callee ← Derive.Continuous.calledFunction program
  let .const head _ := callee | return false
  let facts ← Derive.Continuous.registeredSafetyFacts head
  if ← facts.anyM Derive.Continuous.isUnconditionalProbSafeFact then return true
  let some body ← Derive.Continuous.namedBody? callee | return false
  hasProbabilityLaw body

@[candidate_provider] meta def normalizedWeightedCandidates : Derive.Candidate.Provider := fun site => do
  let bridges ← Derive.Candidate.bridgesAt .template site
    #[``Exact.Blocks.ExactBlock.exactBlock, ``Unit.unitWeighted]
  bridges.filterMapM fun bridge => do
    if bridge.declaration != ``Unit.unitWeighted then return some bridge
    unless ← hasProbabilityLaw bridge.source do return none
    return some { bridge with strategy := .exploit }

meta initialize Derive.Candidate.registerProvider ``normalizedWeightedCandidates normalizedWeightedCandidates

end RePPL.Inference.Weighted.Factor
