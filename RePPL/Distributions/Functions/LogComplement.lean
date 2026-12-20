module
public import RePPL.Ch.Syntax.Binding.Substitution
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Space.ValueMeasurable
public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import Probability.Real.Arithmetic
meta import Trust.Claim

@[expose] public section

/-! The guarded complement logarithm keeps the original argument until log1p
is evaluated. Its zero branch is an off-domain representative, not log zero. -/

set_option autoImplicit false

namespace RePPL.Distributions.Functions.LogComplement

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Space.ValueMeasurable RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space
open Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Logarithm

/-- The negated point is in log1p's domain exactly when its complement is positive. -/
@[trust_claim] theorem aboveMinusOne_neg_iff (value : Carrier) :
    lt (selection.ofRat (-1)) (neg value) ↔ lt zero (sub one value) := by
  change lt (selection.ofRat (-1)) (neg value) ↔ _
  rw [ofRat_neg, ofRat_one, neg_lt_neg_iff, sub_positive_iff]

/-- Every positive gap has an above-minus-one coordinate. This exact-real
bijection is not a binary64 conversion recipe. -/
@[trust_claim] theorem aboveMinusOne_gap (gap : Carrier) (positive : lt zero gap) :
    lt (selection.ofRat (-1)) (sub gap one) := by
  change lt (selection.ofRat (-1)) (sub gap one)
  rw [ofRat_neg, ofRat_one, sub_eq_add_neg]
  simpa only [zero_add] using add_lt_add_right (neg one) positive

/-- Guard log(1-x), computing log1p(-x) where x<1 and zero elsewhere. -/
@[trust_claim] ch def logComplement over context (value : ℝ) ⊢ ℝ :=
  match toAboveMinusOne? (-value) with
  | inl outside => 0
  | inr above => log1p above

/-- The guarded value is measurable at every measurable argument. -/
@[trust_claim] theorem logComplement_measurable {context : Ctx}
    {environment : FirstOrderContext context} {value : Val context (.real .all)} {pure : Pure value}
    (measurable : ValueMeasurable environment (.real .all) value pure) :
    ∃ evidence,
      ValueMeasurable environment (.real .all)
        ((logComplement (context := context)).instantiate value) evidence :=
  ⟨_,
    ValueMeasurable.sumCases .unit (.real .aboveMinusOne)
      (ValueMeasurable.unary (.classify .aboveMinusOne) (ValueMeasurable.unary .neg measurable))
      (ValueMeasurable.literal _ (.real .all) _)
      (ValueMeasurable.unary .log1p (ValueMeasurable.var _ .head))⟩

/-- In the ideal reading this is the former guarded logarithm of the
complement, at every real input and with the same off-domain zero. -/
@[trust_claim] theorem logComplement_eval {context : Ctx} (value : Val context (.real .all))
    (pure : Pure value) (evidence : Pure ((logComplement (context := context)).instantiate value))
    (input : Env base context) :
    (((logComplement (context := context)).instantiate value).eval base evidence input).val =
      Sum.elim (fun _ => selection.ofRat 0) (fun positive => logIntegral positive.val)
        (base.classify .positive (sub one ((value.eval base pure input).val))) := by
  let point := (value.eval base pure input).val
  have bodyPure : Pure (Val.sumCases (.classify .aboveMinusOne (.neg value)) (.rat .all ⟨0, rfl⟩)
    (.log1p (.var .head))) := both pure (both rfl rfl)
  have reading : ((logComplement (context := context)).instantiate value).eval base evidence input =
      (Val.sumCases (.classify .aboveMinusOne (.neg value)) (.rat .all ⟨0, rfl⟩)
          (.log1p (.var .head))).eval
        base bodyPure input := rfl
  rw [reading, Val.eval_sumCases]
  simp only [phrase_eval, Var.get]
  change (Sum.elim (fun _ => (⟨selection.ofRat 0, True.intro⟩ : { x : Carrier // True }))
    (fun above => ⟨logIntegral (add (selection.ofRat 1) above.val), True.intro⟩)
    (classify (lt (selection.ofRat (-1))) (neg point))).val = _
  by_cases inside : lt zero (sub one point)
  · have oldRead : base.classify .positive (sub one point) = .inr ⟨sub one point, inside⟩ :=
      classify_of_holds inside
    rw [classify_of_holds ((aboveMinusOne_neg_iff point).mpr inside), oldRead]
    change logIntegral (add (selection.ofRat 1) (neg point)) = logIntegral (sub one point)
    rw [ofRat_one, sub_eq_add_neg]
  · have oldRead : base.classify .positive (sub one point) = .inl () := classify_of_not_holds inside
    rw [classify_of_not_holds (fun holds => inside ((aboveMinusOne_neg_iff point).mp holds)),
      oldRead]
    rfl

end RePPL.Distributions.Functions.LogComplement
