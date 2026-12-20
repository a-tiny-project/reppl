module

public import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

@[expose] public section

namespace Examples.Domains.Cognition.Intervals

open RePPL.Ch

ch def includes (minimum : ℝ) (size : ℝ>0) (point : ℝ) ⊢ 𝔹 :=
  if minimum ≤ point then point ≤ minimum + toReal size else false

ch def likelihood (minimum : ℝ) (size : ℝ>0)
    (observations : List ℝ) (strong : 𝔹) ⊢ ℝ≥0 :=
  foldr (fun (point : ℝ) => fun (rest : ℝ≥0) =>
    if includes minimum size point then
      (if strong then toNNReal (1 / size) else 1) * rest
    else 0) 1 observations

ch def sizePrior (size : ℝ>0) (scale : ℝ>0) (prior : ℕ) ⊢ ℝ≥0 :=
  if prior == 0 then toNNReal (toReal (exp (-(toReal size / scale)) : ℝ>0))
  else if prior == 1 then toNNReal (1 / size)
  else toNNReal (toReal size / (scale * scale) *
    toReal (exp (-(toReal size / scale)) : ℝ>0))

end Examples.Domains.Cognition.Intervals
