module

public import RePPL.Ch.Meaning.Memo.Read
public import Probability.Measure.Memo.Residual

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder.FirstOrderInterpretation

open Probability

variable {Γ : Syntax.Core.Ctx} {e : Carrier.Space.FirstOrderContext Γ}

theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_query_residual
    {key : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    {body : Syntax.Core.Code (key :: Γ) .prob .bool}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.memo keyEvidence .bool)
      (Syntax.Core.Code.mem keyEvidence body))
    (bodyMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons keyEvidence.firstOrder e) .bool body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {α : Type}
    (queries : Measure.Memo.Query α (key.denote Carrier.Base.base)) (rows : List Unit) :
    (i.kernel ρ).map queries.eval queries.eval_measurable =
      Measure.Memo.Sparse.recipe (Measure.Memo.bodyBias bodyMeaning.kernel ρ) ([], queries)
        rows := by
  apply Measure.Measure.ext
  intro event eventMeasurable
  exact (Measure.Measure.map_apply (i.kernel ρ) queries.eval queries.eval_measurable
      eventMeasurable).trans
    ((Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_mem_lazy keyEvidence i bodyMeaning ρ
        queries event).trans
      (Measure.Memo.Sparse.recipe_apply _ ([], queries) rows event).symm)

end RePPL.Ch.HigherOrder.FirstOrderInterpretation
