module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Surface.Derived.BoundedAttempt
public import RePPL.Ch.Meaning.Measurable.Condition
public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Ch.Carrier.Uniform
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Retry.BoundedAttempt

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction

variable {Γ : Syntax.Core.Ctx} {τ : Syntax.Type.Ty}

@[trust_claim] theorem boundedAccept_safe (weight : Syntax.Core.Val (τ :: Γ) (.real .all))
    (bound : Syntax.Core.Val Γ (.real .all)) (weightSafe : Safe weight Set.univ)
    (boundSafe : Safe bound Set.univ) :
    Safe (Surface.Derived.BoundedAttempt.boundedAccept weight bound) Set.univ := by
  exact Safe.iteOn
    (Safe.binary _
      (Safe.binary _ (Safe.unary _ (Safe.var _))
        (Safe.rename bound (fun boundVar => .tail (.tail boundVar)) boundSafe))
      (Safe.rename weight (Syntax.Binding.Renaming.weaken (.real .unitInterval)) weightSafe))
    (Safe.inr (Safe.var _)) (Safe.inl Safe.unit)

open Classical in
@[trust_claim] theorem boundedAccept_eval {weight : Syntax.Core.Val (τ :: Γ) (.real .all)}
    (weightPure : Syntax.Core.Pure weight) {bound : Syntax.Core.Val Γ (.real .all)}
    (boundPure : Syntax.Core.Pure bound)
    (pure : Syntax.Core.Pure (Surface.Derived.BoundedAttempt.boundedAccept weight bound))
    (draw : (.real .unitInterval : Syntax.Type.Ty).denote Carrier.Base.base)
    (sampled : τ.denote Carrier.Base.base) (input : Syntax.Core.Env Carrier.Base.base Γ) :
    (Surface.Derived.BoundedAttempt.boundedAccept weight bound).eval Carrier.Base.base pure
        (draw, (sampled, input)) =
      if Dedekind.lt (Dedekind.mul draw.val (bound.eval Carrier.Base.base boundPure input).val)
          (weight.eval Carrier.Base.base weightPure (sampled, input)).val then
        Sum.inr sampled
      else Sum.inl () := by
  have weightRenamed := congrFun
    (Syntax.Core.Phrase.eval_rename Carrier.Base.base weight
      (Syntax.Binding.Renaming.weaken (.real .unitInterval))
      ((weight.admitted_rename (Syntax.Binding.Renaming.weaken (.real .unitInterval))).trans
        weightPure))
    (draw, (sampled, input))
  have boundRenamed := congrFun
    (Syntax.Core.Phrase.eval_rename Carrier.Base.base bound
      (fun boundVar => .tail (.tail boundVar) : Syntax.Binding.Renaming Γ
        (.real .unitInterval :: τ :: Γ))
      ((bound.admitted_rename _).trans boundPure))
    (draw, (sampled, input))
  simp only [Syntax.Core.JDen.comap] at weightRenamed boundRenamed
  have weakened : Syntax.Binding.Renaming.eval Carrier.Base.base
        (Syntax.Binding.Renaming.weaken (context := τ :: Γ) (.real .unitInterval))
        ((draw, (sampled, input)) : Syntax.Core.Env Carrier.Base.base
          (.real .unitInterval :: τ :: Γ)) =
      ((sampled, input) : Syntax.Core.Env Carrier.Base.base (τ :: Γ)) := by
    apply Syntax.Core.Env.ext
    intro selected boundVar
    simp [Syntax.Binding.Renaming.eval, Syntax.Binding.Renaming.weaken, Syntax.Core.Var.get]
  have shifted : Syntax.Binding.Renaming.eval Carrier.Base.base
        (fun boundVar => .tail (.tail boundVar) : Syntax.Binding.Renaming Γ
          (.real .unitInterval :: τ :: Γ))
        (draw, (sampled, input)) = input := by
    apply Syntax.Core.Env.ext
    intro selected boundVar
    simp [Syntax.Binding.Renaming.eval, Syntax.Core.Var.get]
  rw [weakened] at weightRenamed
  rw [shifted] at boundRenamed
  unfold Surface.Derived.BoundedAttempt.boundedAccept
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval, Syntax.Core.BinaryOp.eval]
  rw [weightRenamed, boundRenamed]
  split
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _)
      (Dedekind.mul draw.val (bound.eval Carrier.Base.base boundPure input).val) = true at test
    simp only [boolIndicator, decide_eq_true_eq] at test
    exact (ite_eq_left test).symm
  next test =>
    change boolIndicator (fun value => Dedekind.lt value _)
      (Dedekind.mul draw.val (bound.eval Carrier.Base.base boundPure input).val) = false at test
    simp only [boolIndicator, decide_eq_false_iff_not] at test
    exact (ite_eq_right test).symm

@[trust_claim] theorem boundedAccept_threshold {uniform weight bound : Carrier}
    (positive : Dedekind.lt Dedekind.zero bound) :
    Dedekind.lt (Dedekind.mul uniform bound) weight ↔
      Dedekind.lt uniform (Dedekind.div weight bound) := by
  constructor
  · intro below
    have scaled : Dedekind.lt (Dedekind.mul (Dedekind.mul uniform bound) (Dedekind.inverse bound))
        (Dedekind.mul weight (Dedekind.inverse bound)) :=
      Dedekind.mul_lt_mul_positive_right below (Dedekind.inverse_of_positive_positive positive)
    have cancelled : Dedekind.mul (Dedekind.mul uniform bound) (Dedekind.inverse bound) = uniform :=
      calc
        Dedekind.mul (Dedekind.mul uniform bound) (Dedekind.inverse bound) =
          Dedekind.mul uniform (Dedekind.mul bound (Dedekind.inverse bound)) :=
          Dedekind.mul_assoc uniform bound (Dedekind.inverse bound)
        _ = Dedekind.mul uniform Dedekind.one :=
          congrArg (Dedekind.mul uniform) (Dedekind.mul_inverse_cancel_of_positive positive)
        _ = uniform := Dedekind.mul_one uniform
    rw [cancelled, ← Dedekind.div_eq_mul_inverse] at scaled
    exact scaled
  · intro below
    have scaled : Dedekind.lt (Dedekind.mul uniform bound)
        (Dedekind.mul (Dedekind.div weight bound) bound) :=
      Dedekind.mul_lt_mul_positive_right below positive
    have nonzero : bound ≠ Dedekind.zero := fun vanished =>
      positive.right (vanished ▸ Dedekind.le_refl _)
    rw [Dedekind.div_mul_cancel weight nonzero] at scaled
    exact scaled

namespace FirstOrderInterpretation

variable {e : Carrier.Space.FirstOrderContext Γ} {o : Syntax.FirstOrder τ}
  {proposal : Syntax.Core.Code Γ .prob τ} {weight : Syntax.Core.Val (τ :: Γ) (.real .all)}
  {bound : Syntax.Core.Val Γ (.real .all)}

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.boundedAcceptReturn
    (weightSafe : Safe weight Set.univ) (boundSafe : Safe bound Set.univ) :
    Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons (.real .unitInterval)
        (Carrier.Space.FirstOrderContext.cons o e))
      (.sum .unit o) (.ret (Surface.Derived.BoundedAttempt.boundedAccept weight bound)) :=
  ⟨Safe.ret (boundedAccept_safe weight bound weightSafe boundSafe)⟩

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.boundedUniform
    (weightSafe : Safe weight Set.univ) (boundSafe : Safe bound Set.univ) :
    Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons o e)
      (.sum .unit o)
      (.bind Syntax.Core.Uniform
        (.ret (Surface.Derived.BoundedAttempt.boundedAccept weight bound))) :=
  (Safe.FirstOrder.FirstOrderInterpretation.uniform (e := Carrier.Space.FirstOrderContext.cons o e)
      (o := .real .unitInterval)).bind
    (Safe.FirstOrder.FirstOrderInterpretation.boundedAcceptReturn (e := e) (o := o) weightSafe
      boundSafe)

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.boundedAttempt
    (a : Safe.FirstOrder.FirstOrderInterpretation e o proposal) (weightSafe : Safe weight Set.univ)
    (boundSafe : Safe bound Set.univ) :
    Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound) :=
  a.bind
    (Safe.FirstOrder.FirstOrderInterpretation.boundedUniform (e := e) (o := o) weightSafe boundSafe)

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_boundedAttempt_accepted
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound))
    (a : Safe.FirstOrder.FirstOrderInterpretation e o proposal)
    (weightPure : Syntax.Core.Pure weight) (boundPure : Syntax.Core.Pure bound)
    (weightSafe : Safe weight Set.univ) (boundSafe : Safe bound Set.univ)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (positive : Dedekind.lt Dedekind.zero (bound.eval Carrier.Base.base boundPure ρ).val)
    (dominates : ∀ sampled,
      Dedekind.le (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
        (bound.eval Carrier.Base.base boundPure ρ).val) :
    Kernel.accepted i.kernel ρ =
      (a.kernel ρ).withDensity (fun sampled =>
        ENNReal.ofReal (Dedekind.div (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
          (bound.eval Carrier.Base.base boundPure ρ).val)) := by
  classical
  have acceptPure := Surface.Derived.BoundedAttempt.boundedAccept_pure o.total weightPure boundPure
  let returned := Safe.FirstOrder.FirstOrderInterpretation.boundedAcceptReturn (e := e) (o := o) weightSafe boundSafe
  let continuation := Safe.FirstOrder.FirstOrderInterpretation.boundedUniform (e := e) (o := o) weightSafe boundSafe
  apply Measure.ext
  intro set setMeasurable
  have imageMeasurable :=
    (MeasurableEmbedding.inr (Space.discrete Unit) o.space).image_measurable set setMeasurable
  change (i.kernel ρ).comap (MeasurableEmbedding.inr (Space.discrete Unit) o.space) set = _
  rw [show i.kernel ρ = _ from Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply o i continuation ρ,
    Measure.comap_apply _ _ setMeasurable, Measure.bind_apply _ _ imageMeasurable,
    Measure.withDensity_apply _ _ setMeasurable, ← lintegral_indicator _ set setMeasurable]
  apply lintegral_congr
  intro sampled
  rw [Kernel.precomp_apply,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (Γ := τ :: Γ) (e := Carrier.Space.FirstOrderContext.cons o e)
      (.real .unitInterval) acceptPure continuation returned (sampled, ρ)
      (MeasurableMap.comp (Measurable.Evidence.valueMeasurable
        (Carrier.Space.FirstOrderContext.cons (.real .unitInterval) (Carrier.Space.FirstOrderContext.cons o e))
        (.sum .unit o) _ acceptPure)
        (Space.pair_measurable (MeasurableMap.identity _)
          (MeasurableMap.constant _ _ (sampled, ρ)))), Safe.FirstOrder.FirstOrderInterpretation.kernel_uniform_apply]
  refine (Measure.map_apply _ _ _ imageMeasurable).trans ?_
  change uniform01 _ = _
  let threshold := Dedekind.div (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
    (bound.eval Carrier.Base.base boundPure ρ).val
  by_cases member : set sampled
  · have region : Set.preimage (fun draw => (Surface.Derived.BoundedAttempt.boundedAccept weight bound).eval
          Carrier.Base.base acceptPure (draw, (sampled, ρ)))
        (Set.image (MeasurableEmbedding.inr (Space.discrete Unit) o.space).function set) =
          fun draw : UnitInterval => Dedekind.lt draw.val threshold := by
      apply Set.ext
      intro draw
      show Set.image Sum.inr set ((Surface.Derived.BoundedAttempt.boundedAccept weight bound).eval
        Carrier.Base.base acceptPure (draw, (sampled, ρ))) ↔ _
      rw [boundedAccept_eval weightPure boundPure]
      by_cases below : Dedekind.lt (Dedekind.mul draw.val
          (bound.eval Carrier.Base.base boundPure ρ).val)
          (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
      · rw [ite_eq_left below]
        exact ⟨fun _ => (boundedAccept_threshold positive).mp below,
          fun _ => ⟨sampled, member, rfl⟩⟩
      · rw [ite_eq_right below]
        exact ⟨fun ⟨_, _, impossible⟩ => (nomatch impossible),
          fun less => (below ((boundedAccept_threshold positive).mpr less)).elim⟩
    have nonzero : (bound.eval Carrier.Base.base boundPure ρ).val ≠ Dedekind.zero := fun vanished =>
      positive.right (vanished ▸ Dedekind.le_refl _)
    have atMostOne : Dedekind.le threshold Dedekind.one := by
      have scaled := Dedekind.mul_le_mul_nonnegative_right (dominates sampled)
        (Dedekind.inverse_nonnegative positive.left)
      rwa [Dedekind.mul_inverse_cancel nonzero] at scaled
    refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
    rw [uniform01_real_initial threshold atMostOne]
    simp [ennrealIndicator, ennrealPiecewise, member, threshold]
  · have region : Set.preimage (fun draw => (Surface.Derived.BoundedAttempt.boundedAccept weight bound).eval
          Carrier.Base.base acceptPure (draw, (sampled, ρ)))
        (Set.image (MeasurableEmbedding.inr (Space.discrete Unit) o.space).function set) =
          Set.empty := by
      apply Set.ext
      intro draw
      show Set.image Sum.inr set ((Surface.Derived.BoundedAttempt.boundedAccept weight bound).eval
        Carrier.Base.base acceptPure (draw, (sampled, ρ))) ↔ _
      rw [boundedAccept_eval weightPure boundPure]
      by_cases below : Dedekind.lt (Dedekind.mul draw.val
          (bound.eval Carrier.Base.base boundPure ρ).val)
          (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
      · rw [ite_eq_left below]
        exact ⟨fun ⟨other, otherMember, equal⟩ => member (Sum.inr.inj equal ▸ otherMember),
          fun impossible => impossible.elim⟩
      · rw [ite_eq_right below]
        exact ⟨fun ⟨_, _, impossible⟩ => (nomatch impossible), fun impossible => impossible.elim⟩
    refine (congrArg uniform01.toOuterMeasure.measure region).trans ?_
    refine (Measure.empty_apply uniform01).trans ?_
    simp [ennrealIndicator, ennrealPiecewise, member]

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_boundedAttempt_accepted_condition
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound))
    (a : Safe.FirstOrder.FirstOrderInterpretation e o proposal)
    (c : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.condition proposal (.clamp weight)))
    (k : Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons o e) o
      (.bind (.score (.clamp weight)) (.ret (.var (.tail .head)))))
    (weightPure : Syntax.Core.Pure weight) (boundPure : Syntax.Core.Pure bound)
    (weightSafe : Safe weight Set.univ) (boundSafe : Safe bound Set.univ)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (positive : Dedekind.lt Dedekind.zero (bound.eval Carrier.Base.base boundPure ρ).val)
    (dominates : ∀ sampled,
      Dedekind.le (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
        (bound.eval Carrier.Base.base boundPure ρ).val) :
    Kernel.accepted i.kernel ρ =
      Measure.smul
        (ENNReal.ofReal (Dedekind.inverse (bound.eval Carrier.Base.base boundPure ρ).val))
        (c.kernel ρ) := by
  have conditioned := Safe.FirstOrder.FirstOrderInterpretation.kernel_condition_apply c a k
    (show Syntax.Core.Pure (.clamp weight) from weightPure) ρ
  simp only [phrase_eval, Syntax.Core.UnaryOp.eval] at conditioned
  change c.kernel ρ = (a.kernel ρ).withDensity
    (fun sampled => ENNReal.ofReal (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val) at conditioned
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_boundedAttempt_accepted i a weightPure
      boundPure weightSafe boundSafe ρ positive dominates,
    conditioned]
  have densityMeasurable : ENNRealMeasurable o.space (fun sampled =>
    ENNReal.ofReal (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val) := fun threshold =>
      (MeasurableMap.comp
          (Measurable.Evidence.valueMeasurable (Carrier.Space.FirstOrderContext.cons o e)
            (.real .all) weight weightPure)
          (Space.pair_measurable (MeasurableMap.identity o.space)
            (MeasurableMap.constant o.space e.space ρ)))
        ((Carrier.Scalar.real_inclusion_measurable .all) (ofReal_measurable threshold))
  refine Eq.trans ?_ (Measure.smul_withDensity _ _ densityMeasurable).symm
  apply congrArg
  funext sampled
  exact Carrier.Uniform.ofReal_div positive

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_boundedAttempt_rejection
    (i : Safe.FirstOrder.FirstOrderInterpretation e (.sum .unit o)
      (Surface.Derived.BoundedAttempt.boundedAttempt proposal weight bound))
    (a : Safe.FirstOrder.FirstOrderInterpretation e o proposal)
    (c : Safe.FirstOrder.FirstOrderInterpretation e o
      (Syntax.Core.Code.condition proposal (.clamp weight)))
    (k : Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons o e) o
      (.bind (.score (.clamp weight)) (.ret (.var (.tail .head)))))
    (weightPure : Syntax.Core.Pure weight) (boundPure : Syntax.Core.Pure bound)
    (weightSafe : Safe weight Set.univ) (boundSafe : Safe bound Set.univ)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (positive : Dedekind.lt Dedekind.zero (bound.eval Carrier.Base.base boundPure ρ).val)
    (dominates : ∀ sampled,
      Dedekind.le (weight.eval Carrier.Base.base weightPure (sampled, ρ)).val
        (bound.eval Carrier.Base.base boundPure ρ).val) :
    Kernel.rejection i.kernel ρ =
      ENNReal.sub ENNReal.one
        (ENNReal.mul
          (ENNReal.ofReal (Dedekind.inverse (bound.eval Carrier.Base.base boundPure ρ).val))
          (c.kernel ρ Set.univ)) := by
  have conservation :=
    Safe.FirstOrder.FirstOrderInterpretation.retry_conservative (e := e) (o := o) i ρ
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_boundedAttempt_accepted_condition i a c k
      weightPure boundPure weightSafe boundSafe ρ positive dominates,
    Measure.smul_apply_measurable _ _ (Space.univ _)] at conservation
  have finite : ENNReal.Finite (ENNReal.mul
    (ENNReal.ofReal (Dedekind.inverse (bound.eval Carrier.Base.base boundPure ρ).val))
    (c.kernel ρ Set.univ)) := by
    revert conservation
    generalize ENNReal.mul _ _ = accepted
    intro conservation
    cases accepted with
    | top =>
        generalize Kernel.rejection _ _ = rejected at conservation
        cases rejected <;> cases conservation
    | finite _ => exact True.intro
  rw [← conservation, ENNReal.add_sub_cancel_right finite]

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Retry.BoundedAttempt
