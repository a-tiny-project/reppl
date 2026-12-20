module

public import RePPL.Ch.Meaning.Space.Countable
public import Probability.QuasiBorel.Probability.Recursive
public import Probability.QuasiBorel.Probability.RecursiveResidual
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Space.RecursiveMemo

open Probability

/-- Convert a recursive body to the key, mask, and result's measurable carriers. -/
noncomputable def body {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result))) :
    QuasiBorel.Hom
      (QuasiBorel.Probability.RecursiveDomain keyEvidence.firstOrder.space resultEvidence.space parameter)
      (QuasiBorel.Probability.object (Types.atomic resultEvidence)) :=
  QuasiBorel.Hom.comp (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence))
    (QuasiBorel.Hom.comp source
      (QuasiBorel.Space.productMap (Comparison.ofAtomic keyEvidence.firstOrder)
        (QuasiBorel.Space.productMap
          (Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)))
          (QuasiBorel.Hom.identity _))))

/-- Draw the unique layered table and return its ordinary lookup function. -/
@[trust_claim] noncomputable def value {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result))) :
    QuasiBorel.Hom parameter (Monad.laws .prob (Types.space (.arrow key result))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence)))
    (QuasiBorel.Probability.recursiveTable order rank
      (keyEvidence.enumeration Carrier.Base.base).encode (Countable.encode_injective keyEvidence)
      keyEvidence.firstOrder.standardBorel resultEvidence.standardBorel
      (body keyEvidence resultEvidence source))

/-- Reading the resulting table back on its atomic carrier cancels the
lookup-function conversion. -/
theorem value_toAtomic {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result))) (input : parameter.Carrier) :
    QuasiBorel.Probability.map (Comparison.toAtomic (.memo keyEvidence resultEvidence))
      (value keyEvidence resultEvidence order rank source input) =
    QuasiBorel.Probability.recursiveTable order rank
      (keyEvidence.enumeration Carrier.Base.base).encode (Countable.encode_injective keyEvidence)
      keyEvidence.firstOrder.standardBorel resultEvidence.standardBorel
      (body keyEvidence resultEvidence source) input := by
  have inverse : QuasiBorel.Hom.comp (Comparison.toAtomic (.memo keyEvidence resultEvidence))
      (Comparison.ofAtomic (.memo keyEvidence resultEvidence)) = QuasiBorel.Hom.identity _ :=
    QuasiBorel.Hom.ext (Comparison.toAtomic_ofAtomic (.memo keyEvidence resultEvidence))
  change (QuasiBorel.Hom.comp (QuasiBorel.Probability.map _)
    (QuasiBorel.Probability.map _)) _ = _
  rw [← QuasiBorel.Probability.map_comp, inverse, QuasiBorel.Probability.map_id]
  rfl

/-- The RePPL lookup function has the layered law on its measurable carrier. -/
@[trust_claim] theorem value_isLayered {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result))) (input : parameter.Carrier) :
    Measure.Kernel.IsLayered order rank
      (QuasiBorel.Probability.recursiveBodyKernel
        (keyEvidence.enumeration Carrier.Base.base).encode (Countable.encode_injective keyEvidence)
        keyEvidence.firstOrder.standardBorel resultEvidence.standardBorel Measure.StandardBorel.unit
        (QuasiBorel.Hom.constant _ parameter input) (body keyEvidence resultEvidence source)) ()
      (QuasiBorel.Probability.StandardBorel.toGiry
        (Syntax.FirstOrder.memo keyEvidence resultEvidence).standardBorel
        (QuasiBorel.Probability.map (Comparison.toAtomic (.memo keyEvidence resultEvidence))
          (value keyEvidence resultEvidence order rank source input))).val := by
  rw [value_toAtomic]
  rw [QuasiBorel.Probability.toGiry_presentation
    (Syntax.FirstOrder.memo keyEvidence resultEvidence).standardBorel
    (Measure.StandardBorel.piOfNatInjection
      (keyEvidence.enumeration Carrier.Base.base).encode (Countable.encode_injective keyEvidence)
      fun _ => resultEvidence.standardBorel)]
  exact QuasiBorel.Probability.recursiveTable_isLayered order rank _
    (Countable.encode_injective keyEvidence) _ _ _ input

/-- Equal body laws at all keys and masks give equal recursive tables. -/
@[trust_claim] theorem value_congr_at {parameter other : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (left : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result)))
    (right : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) other))
      (Monad.laws .prob (Types.space result)))
    {leftInput : parameter.Carrier} {rightInput : other.Carrier}
    (equal : ∀ key lower, left (key, lower, leftInput) = right (key, lower, rightInput)) :
    value keyEvidence resultEvidence order rank left leftInput =
      value keyEvidence resultEvidence order rank right rightInput :=
  congrArg
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence))).toFun
    (QuasiBorel.Probability.recursiveTable_congr_at order rank _
      (Countable.encode_injective keyEvidence) _ _ _ _ fun key lower =>
      congrArg (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence)).toFun
        (equal (Comparison.ofAtomic keyEvidence.firstOrder key)
          (Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)) lower)))

/-- Ignoring the recursive handle recovers the ordinary memo law for any rank. -/
@[trust_claim] theorem value_eq_memValue {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result)))
    (plain : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space key) parameter)
      (Monad.laws .prob (Types.space result))) (input : parameter.Carrier)
    (ignores : ∀ key lower, source (key, lower, input) = plain (key, input)) :
    value keyEvidence resultEvidence order rank source input =
      Countable.memValue keyEvidence resultEvidence plain input :=
  congrArg
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence))).toFun
    (QuasiBorel.Probability.recursiveTable_eq_countableProduct order rank _
      (Countable.encode_injective keyEvidence) keyEvidence.firstOrder.singleton_measurable
      keyEvidence.firstOrder.standardBorel resultEvidence.standardBorel
      (body keyEvidence resultEvidence source) (Countable.memBody keyEvidence resultEvidence plain)
      input fun key lower =>
      congrArg (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence)).toFun
        (ignores (Comparison.ofAtomic keyEvidence.firstOrder key)
          (Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)) lower)))

/-- The residual table given a masked table already drawn: its shown keys are
fixed and its hidden keys drawn as the recursive body draws them. -/
noncomputable def residual {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result))) :
    QuasiBorel.Hom (QuasiBorel.Space.product parameter (Types.space (.arrow key (.sum .unit result))))
      (Monad.laws .prob (Types.space (.arrow key result))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence)))
    (QuasiBorel.Hom.comp
      (QuasiBorel.Probability.recursiveResidual order rank
        (keyEvidence.enumeration Carrier.Base.base).encode (Countable.encode_injective keyEvidence)
        keyEvidence.firstOrder.singleton_measurable
        keyEvidence.firstOrder.standardBorel resultEvidence.standardBorel
        (body keyEvidence resultEvidence source))
      (QuasiBorel.Space.productMap (QuasiBorel.Hom.identity _)
        (Comparison.toAtomic (.memo keyEvidence (.sum .unit resultEvidence)))))

/-- With nothing drawn, the residual is the recursive table. -/
theorem residual_free {parameter : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result))) (input : parameter.Carrier) :
    residual keyEvidence resultEvidence order rank source
        (input, Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)) fun _ => Sum.inl ()) =
      value keyEvidence resultEvidence order rank source input := by
  have inverse := Comparison.toAtomic_ofAtomic (.memo keyEvidence (.sum .unit resultEvidence))
    (fun _ => Sum.inl ())
  unfold residual value
  simp only [QuasiBorel.Hom.comp_apply]
  change (QuasiBorel.Probability.map _).toFun (QuasiBorel.Probability.recursiveResidual _ _ _ _ _ _ _ _
      (input, (Comparison.toAtomic (.memo keyEvidence (.sum .unit resultEvidence)))
        ((Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence))) fun _ => Sum.inl ()))) = _
  rw [inverse, QuasiBorel.Probability.recursiveResidual_free]

/-- A residual is a recursive table: that of any body returning the masked
table's shown values and drawing its hidden keys as the body does. -/
theorem residual_eq_value {parameter other : QuasiBorel.Space Types.randomSource}
    {key result : Syntax.Type.Ty} {ι : Type}
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (order : Measure.Kernel.WellOrder ι) (rank : key.denote Carrier.Base.base → ι)
    (source : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) parameter))
      (Monad.laws .prob (Types.space result)))
    (clamped : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space key)
        (QuasiBorel.Space.product (Types.space (.arrow key (.sum .unit result))) other))
      (Monad.laws .prob (Types.space result)))
    (input : parameter.Carrier) (otherInput : other.Carrier)
    (masked : (Types.space (.arrow key (.sum .unit result))).Carrier)
    (free : ∀ key lower, masked key = Sum.inl () →
      clamped (key, lower, otherInput) = source (key, lower, input))
    (fixed : ∀ key lower value, masked key = Sum.inr value →
      clamped (key, lower, otherInput) = QuasiBorel.Probability.pure (Types.space result) value) :
    residual keyEvidence resultEvidence order rank source (input, masked) =
      value keyEvidence resultEvidence order rank clamped otherInput := by
  have reads : ∀ key, Comparison.toAtomic (.memo keyEvidence (.sum .unit resultEvidence)) masked key =
      Comparison.toAtomic (.sum .unit resultEvidence)
        (masked (Comparison.ofAtomic keyEvidence.firstOrder key)) := fun _ => rfl
  refine congrArg
    (QuasiBorel.Probability.map (Comparison.ofAtomic (.memo keyEvidence resultEvidence))).toFun
    (QuasiBorel.Probability.recursiveResidual_eq_table order rank _
      (Countable.encode_injective keyEvidence) keyEvidence.firstOrder.singleton_measurable
      keyEvidence.firstOrder.standardBorel resultEvidence.standardBorel
      (body keyEvidence resultEvidence source) (body keyEvidence resultEvidence clamped)
      input otherInput (Comparison.toAtomic (.memo keyEvidence (.sum .unit resultEvidence)) masked)
      (fun key lower shown => ?_) (fun key lower value shown => ?_))
  · have read := (reads key).symm
    rw [shown] at read
    refine congrArg (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence)).toFun
      (free (Comparison.ofAtomic keyEvidence.firstOrder key)
        (Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)) lower) ?_)
    cases held : masked (Comparison.ofAtomic keyEvidence.firstOrder key) with
    | inl _ => rfl
    | inr _ => rw [held] at read; cases read
  · have read := (reads key).symm
    rw [shown] at read
    cases held : masked (Comparison.ofAtomic keyEvidence.firstOrder key) with
    | inl _ => rw [held] at read; cases read
    | inr stored =>
        rw [held] at read
        have equal : Comparison.toAtomic resultEvidence stored = value := Sum.inr.inj read
        have clamps := fixed (Comparison.ofAtomic keyEvidence.firstOrder key)
          (Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)) lower) stored held
        show (QuasiBorel.Probability.map (Comparison.toAtomic resultEvidence)).toFun
          (clamped (Comparison.ofAtomic keyEvidence.firstOrder key,
            Comparison.ofAtomic (.memo keyEvidence (.sum .unit resultEvidence)) lower, otherInput)) = _
        rw [clamps]
        exact (QuasiBorel.Probability.map_pure _ _).trans (by rw [equal])

end RePPL.Ch.Meaning.Space.RecursiveMemo
