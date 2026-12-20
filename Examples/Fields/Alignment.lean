module

public import RePPL.Ch.Data.Field
public import RePPL.Inference.ADEV.Dual
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace Examples.Fields.Alignment

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Inference.ADEV.Dual RePPL.Inference.ADEV.Dual.Core
open RePPL.Inference.ADEV.Dual.Relation RePPL.Inference.ADEV.Requests.Directional

ch def energy (centers : List ℝ) ⊢ ℝ → ℝ :=
  Field.foldMap centers
    (fun (c x : ℝ) => (x - c) * (x - c))
    (fun (a b : ℝ) => a + b) 0

ch def loss (shift : ℝ) ⊢ ℝ :=
  let moved := Field.pullback (fun (x : ℝ) => x - shift) (energy [0, 4])
  moved 3

theorem loss_derivative (point direction : (Ty.real .all).denote base) :
    Related .two (.real .all)
      (fun step => loss.eval base rfl (Euclidean.real.line point direction step, ()))
      ((dualValue loss).eval base (dualValue_pure rfl) ((point, direction), ())) := by
  have env : EnvRelated .two [.real .all]
      (fun step => (Euclidean.real.line point direction step, ())) ((point, direction), ()) :=
    ⟨line_related .real point direction, trivial⟩
  apply dualValue_related loss rfl env
  repeat' (first | exact True.intro | refine And.intro ?_ ?_ | intro _)

end Examples.Fields.Alignment
