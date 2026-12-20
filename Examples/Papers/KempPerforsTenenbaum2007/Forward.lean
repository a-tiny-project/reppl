module

public import Examples.Papers.KempPerforsTenenbaum2007.Model
meta import Examples.Papers.KempPerforsTenenbaum2007.Model

meta import RePPL.Inference.Core.Tactic.Options

/-! # A one-marble forward sample

This file takes a one-marble, two-color forward sample of the overhypothesis model in
`Model.lean` and returns concentration, the first population and category proportions, and the
number of generated observations. It calls the same `forward` source. It is a forward simulation
experiment, not a posterior sampler or a reproduction of the paper's density curves. -/

set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.KempPerforsTenenbaum2007.Forward

open RePPL.Ch

-- ANCHOR: one-marble-forward
ch def oneMarble ⊢ Prob (Option (ℝ>0 × ℝ>0 × ℝ>0 × ℕ)) := do
  let generated ← Model.forward (dimension := 1) [[()]]
  match generated.2 with
  | [] => pure (inl ())
  | bag :: _rest =>
    return inr (generated.1.1, generated.1.2[0], bag.1[0],
      foldr (fun (_draw : Fin [2]) => fun (count : ℕ) => count + 1) 0 bag.2)
-- ANCHOR_END: one-marble-forward

end Examples.Papers.KempPerforsTenenbaum2007.Forward
