module

public import Examples.Fields.Inference
public import RePPL.Distributions.Functions.List.Traverse
import RePPL.Choir.Deliver
meta import RePPL.Ch.Surface.Notation
meta import RePPL.Inference.Derive.Command
meta import RePPL.Inference.Exact.Enumerated

@[expose] public section

set_option autoImplicit false
set_option reppl.derive.production true

namespace Examples.Fields.Marking

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Distributions RePPL.Inference.Exact.Requests
open RePPL.Distributions.Prelude.Bernoulli (bernoulli)

ch def visibleDepth (parts : List (Interval × 𝔹)) ⊢ ℝ → ℕ :=
  Field.foldMap parts
    (fun (part : Interval × 𝔹) (x : ℝ) =>
      if part.2 && covers part.1 x then (1 : ℕ) else 0)
    (fun (a b : ℕ) => a + b) 0

ch def observeMarked (parts : List Interval) (sensor query : ℝ) ⊢ Measure 𝔹 := do
  let tagged ← Functions.List.traverse parts (fun (part : Interval) => thunk (do
    let live ← bernoulli (1/2)
    return (part, live)))
  let count := visibleDepth tagged
  score (if 0 < count sensor then 1 else 0)
  return 1 < count query

request hit : Mass observeMarked := derive

request jointHit : Integral observeMarked overlap := derive

#deliver hitCode : Val ObserveInputs (.real .nonneg) := hit.exhibit.value

#deliver jointHitCode : Val ObserveInputs (.real .nonneg) := jointHit.exhibit.value

end Examples.Fields.Marking
