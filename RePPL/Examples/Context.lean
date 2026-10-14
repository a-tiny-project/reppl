import RePPL.Ag.Weighted.Compose
import RePPL.Ch.Surface
import Trust.Claim

/-! Proof plumbing for the examples' two outer contexts. Selection only chooses
a child; context retention uses the library's ordinary weighted map. -/

set_option autoImplicit false

namespace RePPL.Examples.Context

open Ch Ch.Semantics Ag.Continuous

private def closed {context : Ctx} : Renaming [] context := fun bound => nomatch bound

theorem environment : FirstOrderContext [.bool] :=
  .cons .bool (show FirstOrderContext [] from True.intro)

private theorem branches : FirstOrderContext [.bool, .bool] := .cons .bool environment

private def selector : [𝔹] ⊢ 𝔹 ⊕ 𝔹 :=
  .ite (.var .head) (.inl (.bool true)) (.inr (.bool false))

private theorem selector_pure : Pure selector := rfl

private theorem selector_measurable :
    ValueMeasurable environment (.sum .bool .bool) selector selector_pure :=
  ValueMeasurable.ite (ValueMeasurable.var _ .head)
    (ValueMeasurable.inl .bool (ValueMeasurable.bool _ true))
    (ValueMeasurable.inr .bool (ValueMeasurable.bool _ false))

def select {grade : Grade} {ty : Ty} (onTrue onFalse : Code [] grade ty) :
    Code [.bool] grade ty :=
  .sumCases selector (onTrue.rename closed) (onFalse.rename closed)

noncomputable def selectInterpretation {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    {onTrue onFalse : Code [] grade ty}
    (trueMeaning : Interpretation (show FirstOrderContext [] from True.intro) result onTrue)
    (falseMeaning : Interpretation (show FirstOrderContext [] from True.intro) result onFalse) :
    Interpretation environment result (select onTrue onFalse) :=
  Interpretation.sumCases .bool .bool selector selector_measurable
    (trueMeaning.rename branches closed) (falseMeaning.rename branches closed)

@[trust_claim] theorem select_apply {grade : Grade} {ty : Ty} (result : FirstOrder ty)
    {onTrue onFalse : Code [] grade ty}
    (trueMeaning : Interpretation (show FirstOrderContext [] from True.intro) result onTrue)
    (falseMeaning : Interpretation (show FirstOrderContext [] from True.intro) result onFalse) (context : Bool) :
    (selectInterpretation result trueMeaning falseMeaning).meaning.kernel (context, ()) =
      (if context then trueMeaning.meaning.kernel () else falseMeaning.meaning.kernel ()) := by
  change (Meaning.sumCases .bool .bool selector selector_measurable
    (trueMeaning.rename branches closed).meaning
    (falseMeaning.rename branches closed).meaning).kernel (context, ()) = _
  rw [Meaning.sumCases_apply]
  cases context <;> rfl

/-- The pure return keeps the context as the first component of the result. -/
def retain {ty : Ty} (result : FirstOrder ty) :
    ChurchValue (.cons result environment) (.product .bool result) where
  value := .pair (.var (.tail .head)) (.var .head)
  evidence := ⟨Bool.and_eq_true_iff.mpr ⟨rfl, result.total⟩,
    ValueMeasurable.pair (ValueMeasurable.var _ (.tail .head))
      (ValueMeasurable.var _ .head)⟩

end RePPL.Examples.Context
