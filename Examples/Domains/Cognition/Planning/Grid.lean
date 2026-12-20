module

public import Examples.Domains.Cognition.Planning
meta import Examples.Domains.Cognition.Planning

@[expose] public section

namespace Examples.Domains.Cognition.Planning.Grid

open RePPL.Ch

ch def samePoint (left : ℝ × ℝ) (right : ℝ × ℝ) ⊢ 𝔹 :=
  left.1 ≤ right.1 && right.1 ≤ left.1 && left.2 ≤ right.2 && right.2 ≤ left.2

ch def inRectangle (point : ℝ × ℝ)
    (rectangle : (ℝ × ℝ) × (ℝ × ℝ)) ⊢ 𝔹 :=
  rectangle.1.1 ≤ point.1 && point.1 < rectangle.1.1 + rectangle.2.1 &&
    rectangle.1.2 ≤ point.2 && point.2 < rectangle.1.2 + rectangle.2.2

ch def validCell {o : Nat} (size : ℝ × ℝ)
    (obstacles : ((ℝ × ℝ) × (ℝ × ℝ))^[o]) (point : ℝ × ℝ) ⊢ 𝔹 :=
  1 ≤ point.1 && point.1 ≤ size.1 && 1 ≤ point.2 && point.2 ≤ size.2 &&
    ∀ obstacle, !(inRectangle point obstacles[obstacle])

ch def moveWeights {s : Nat} (coordinates : (ℝ × ℝ)^[s])
    (valid : 𝔹^[s]) (finished : Fin [s]) (position : Fin [s])
    (displacement : ℝ × ℝ) (failure : 𝕀) ⊢ ℝ≥0^[s] :=
  let origin := coordinates[position]
  let target := (origin.1 + displacement.1, origin.2 + displacement.2)
  let canMove := ∃ next,
    !(next == finished) && valid[next] && samePoint coordinates[next] target
  ⟨next ↦
    if position == finished then
      if next == finished then 1 else 0
    else if valid[position] then
      if canMove then
        (if next == position then toNNReal (toReal failure) else 0) +
          (if next == finished then 0
           else if valid[next] && samePoint coordinates[next] target then
             toNNReal (1 - toReal failure) else 0)
      else if next == position then 1 else 0
    else 0⟩

end Examples.Domains.Cognition.Planning.Grid
