module
meta import Trust.Claim

public import RePPL.Distributions.Stick.Code
public import RePPL.Ch.Meaning.Safe.Values
import RePPL.Ch.Meaning.Safe.Tactic
public import Probability.Measure.Stick.Beta

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Primitive RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Fix.StateLoop RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

attribute [local instance] Classical.propDecidable

noncomputable def atStep (input : (environment [.arrow .nat (.real .positive)]).Carrier) :
    SFinite.FamilyHom (space .nat) (space (.sum .nat .nat)) :=
  Hom.comp (Laws.embed .prob _)
    (Hom.comp (meaning Code.step Code.step_safe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ input)))

@[trust_claim] theorem search_loop (input : (environment [.arrow .nat (.real .positive)]).Carrier) :
    meaning Code.search Code.search_safe input =
      SFinite.least (SFinite.stateLoop (atStep input)) (0 : Nat) := by
  rw [meaning_apply]
  have read := stateFix_get (.nat 0) Code.step Code.search_safe (Safe.nat 0)
    (Invariant.anyState .nat Measure.Set.univ) Invariant.anyState_measurable (fun _ => trivial)
    (safe_restrict Code.step (fun _ _ => trivial) Code.step_safe)
    (Invariant.anyState_stays (safe_restrict Code.step (fun _ _ => trivial) Code.step_safe))
    (fun point => atStep point.val) (by
      intro point current member
      change SFinite.ofProbability (meaning Code.step Code.step_safe (current, point.val)) =
        SFinite.ofProbability (meaningOn Code.step _ _ ⟨(current, point.val), member⟩)
      exact congrArg SFinite.ofProbability
        (meaningOn_eq_meaning Code.step Code.step_safe _ ⟨(current, point.val), member⟩).symm)
    ⟨input, trivial⟩
  refine read.trans (congrArg (SFinite.least (SFinite.stateLoop (atStep input))) ?_)
  exact natOn_apply 0 _ _

@[trust_claim] theorem outcome_read (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (i : Nat) (u : (space (.real .unitInterval)).Carrier) :
    meaning Code.outcome Code.outcome_safe (u, i, input) =
      if Probability.Real.Construction.Dedekind.lt u.val (input.1 i).val then Sum.inr i
      else Sum.inl (i + 1) := by
  simp (disch := safe) only [Code.outcome, meaning_simps]
  change (bif Measure.boolIndicator (fun value =>
    Probability.Real.Construction.Dedekind.lt value (input.1 i).val) u.val then
      Sum.inr i else Sum.inl (i + 1)) = _
  simp only [Measure.boolIndicator, Bool.cond_decide]

@[trust_claim] theorem atStep_map (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (i : Nat) :
    (atStep input i).val =
      (SFinite.ofProbability uniformLaw).val.map
        (fun u => meaning Code.outcome Code.outcome_safe (u, i, input))
        (Hom.comp (meaning Code.outcome Code.outcome_safe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (i, input)))).toMeasurable := by
  let sourceSafe : Safe (Uniform (context := [.nat, .arrow .nat (.real .positive)]))
      Measure.Set.univ := Safe.prim .uniform Safe.argsNil
  let bodySafe : Safe (Code.ret Code.outcome) Measure.Set.univ := Safe.ret Code.outcome_safe
  have kernel : SFinite.toKernel (Hom.comp (Laws.embed .prob (space (.sum .nat .nat)))
        (Hom.comp (meaning (Code.ret Code.outcome) bodySafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (i, input))))) =
      Measure.Kernel.deterministic
        (Hom.comp (meaning Code.outcome Code.outcome_safe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (i, input))))
        (Hom.comp (meaning Code.outcome Code.outcome_safe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (i, input)))).toMeasurable := by
    apply Measure.Kernel.ext
    intro u
    change (SFinite.ofProbability (meaning (Code.ret Code.outcome) bodySafe (u, i, input))).val = _
    rw [ret_everywhere_of _ bodySafe Code.outcome_safe]
    rfl
  have read := congrArg (fun law : SFinite.Law (space (.sum .nat .nat)) => law.val)
    (bind_embed_everywhere Uniform (Code.ret Code.outcome) Code.step_safe sourceSafe bodySafe
      (i, input))
  rw [SFinite.bind_val, kernel, Measure.Measure.bind_deterministic] at read
  have uniform : meaning (Uniform (context := [.nat, .arrow .nat (.real .positive)])) sourceSafe
        (i, input) = uniformLaw := prim_apply .uniform .argsNil _ Safe.argsNil _
  exact read.trans (by rw [uniform]; rfl)

@[trust_claim] theorem uniform_below (threshold : Measure.Real.Carrier)
    (bounded : Real.Construction.Dedekind.le threshold Real.Construction.Dedekind.one) :
    (SFinite.ofProbability uniformLaw).val
        (fun u => Real.Construction.Dedekind.lt u.val threshold) =
      Real.ENNReal.ofReal threshold := by
  have measurable : Measure.Real.unitBorel.Measurable
      (fun u => Real.Construction.Dedekind.lt u.val threshold) :=
    Measure.Real.unitInclusion_measurable (Measure.Real.measurable_iio threshold)
  have mapped : (SFinite.ofProbability uniformLaw).val.map
        (toAtomic (Syntax.FirstOrder.real .unitInterval))
        (toAtomic_measurable (Syntax.FirstOrder.real .unitInterval)) = Measure.Real.uniform01 :=
    uniformLaw_toGiry
  have applied := Measure.Measure.map_apply (SFinite.ofProbability uniformLaw).val
    (toAtomic (Syntax.FirstOrder.real .unitInterval))
    (toAtomic_measurable (Syntax.FirstOrder.real .unitInterval)) measurable
  rw [mapped] at applied
  exact applied.symm.trans (Measure.Real.uniform01_real_initial threshold bounded)

@[trust_claim] theorem atStep_measure
    (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (bounded : ∀ i : Nat,
      Real.Construction.Dedekind.le (input.1 i).val Real.Construction.Dedekind.one)
    (i : Nat) :
    (atStep input i).val =
      Measure.Measure.add
        (Measure.Measure.smul (Measure.Stick.unitBreak.pass (input.1 i).val)
          (Measure.Measure.dirac (space (.sum .nat .nat)).toMeasurable (Sum.inl (i + 1))))
        (Measure.Measure.smul (Measure.Stick.unitBreak.take (input.1 i).val)
          (Measure.Measure.dirac (space (.sum .nat .nat)).toMeasurable (Sum.inr i))) := by
  have clipped : Measure.Real.clampValue (input.1 i).val = (input.1 i).val :=
    Measure.Real.clampValue_of_mem ⟨(input.1 i).property.1, bounded i⟩
  have take : (SFinite.ofProbability uniformLaw).val
        (fun u => Real.Construction.Dedekind.lt u.val (input.1 i).val) =
      Measure.Stick.unitBreak.take (input.1 i).val := by
    rw [uniform_below _ (bounded i)]
    simp only [Measure.Stick.unitBreak, clipped]
  have measurable : (space (.real .unitInterval)).toMeasurable.Measurable
      (fun u => Real.Construction.Dedekind.lt u.val (input.1 i).val) :=
    (toAtomic_measurable (Syntax.FirstOrder.real .unitInterval))
      (Measure.Real.unitInclusion_measurable (Measure.Real.measurable_iio _))
  have pass : (SFinite.ofProbability uniformLaw).val
        (Measure.Set.complement (fun u => Real.Construction.Dedekind.lt u.val (input.1 i).val)) =
      Measure.Stick.unitBreak.pass (input.1 i).val := by
    have split := (SFinite.ofProbability uniformLaw).val.add_complement measurable
    rw [(SFinite.ofProbability_probability uniformLaw).univ_eq_one, take] at split
    exact Real.ENNReal.add_left_cancel_of_finite (Real.ENNReal.ofReal_finite _)
      (split.trans (Measure.Stick.unitBreak.total (input.1 i).val).symm)
  apply Measure.Measure.ext
  intro set setMeasurable
  rw [atStep_map]
  erw [Measure.Measure.map_apply _ _ _ @setMeasurable,
    Measure.Measure.add_apply_measurable _ _ @setMeasurable,
    Measure.Measure.smul_apply_measurable _ _ @setMeasurable,
    Measure.Measure.smul_apply_measurable _ _ @setMeasurable]
  by_cases left : set (Sum.inl (i + 1)) <;> by_cases right : set (Sum.inr i)
  · rw [Measure.Measure.dirac_apply_of_mem _ _ @setMeasurable left,
      Measure.Measure.dirac_apply_of_mem _ _ @setMeasurable right]
    have all : Measure.Set.preimage (fun u => meaning Code.outcome Code.outcome_safe (u, i, input))
          set = Measure.Set.univ := by
      funext u
      apply propext
      rw [Measure.Set.preimage, outcome_read]
      split <;> exact ⟨fun _ => trivial, fun _ => by assumption⟩
    rw [all, (SFinite.ofProbability_probability uniformLaw).univ_eq_one, Real.ENNReal.mul_one,
      Real.ENNReal.mul_one, Real.ENNReal.add_comm, Measure.Stick.unitBreak.total]
  · rw [Measure.Measure.dirac_apply_of_mem _ _ @setMeasurable left,
      Measure.Measure.dirac_apply_of_not_mem _ _ @setMeasurable right, Real.ENNReal.mul_one,
      Real.ENNReal.mul_zero, Real.ENNReal.add_zero]
    have same : Measure.Set.preimage (fun u => meaning Code.outcome Code.outcome_safe (u, i, input))
          set =
        Measure.Set.complement (fun u => Real.Construction.Dedekind.lt u.val (input.1 i).val) := by
      funext u
      apply propext
      rw [Measure.Set.preimage, outcome_read, Measure.Set.complement]
      split <;> simp_all
    rw [same, pass]
  · rw [Measure.Measure.dirac_apply_of_not_mem _ _ @setMeasurable left,
      Measure.Measure.dirac_apply_of_mem _ _ @setMeasurable right, Real.ENNReal.mul_zero,
      Real.ENNReal.mul_one, Real.ENNReal.zero_add]
    have same : Measure.Set.preimage (fun u => meaning Code.outcome Code.outcome_safe (u, i, input))
          set = (fun u => Real.Construction.Dedekind.lt u.val (input.1 i).val) := by
      funext u
      apply propext
      rw [Measure.Set.preimage, outcome_read]
      split <;> simp_all
    rw [same, take]
  · rw [Measure.Measure.dirac_apply_of_not_mem _ _ @setMeasurable left,
      Measure.Measure.dirac_apply_of_not_mem _ _ @setMeasurable right, Real.ENNReal.mul_zero,
      Real.ENNReal.zero_add]
    have empty : Measure.Set.preimage
          (fun u => meaning Code.outcome Code.outcome_safe (u, i, input)) set =
        Measure.Set.empty := by
      funext u
      apply propext
      rw [Measure.Set.preimage, outcome_read, Measure.Set.empty]
      split <;> simp_all
    rw [empty, Measure.Measure.empty_apply, Real.ENNReal.mul_zero]

private theorem smul_zero {α : Type} {source : Measure.Space α} (factor : Real.ENNReal) :
    Measure.Measure.smul factor (Measure.Measure.zero source) = Measure.Measure.zero source := by
  apply Measure.Measure.ext
  intro set measurable
  rw [Measure.Measure.smul_apply_measurable _ _ measurable, Measure.Measure.zero_apply,
    Real.ENNReal.mul_zero]

section Exit

variable {α : Type} {source : Measure.Space α} (breaks : Measure.Stick.Break source)
  (table : Nat → α) (kernel : SFinite.FamilyHom (space .nat) (space (.sum .nat .nat)))
  (oneStep : ∀ i : Nat,
    (kernel i).val =
      Measure.Measure.add
        (Measure.Measure.smul (breaks.pass (table i))
          (Measure.Measure.dirac (space (.sum .nat .nat)).toMeasurable (Sum.inl (i + 1))))
        (Measure.Measure.smul (breaks.take (table i))
          (Measure.Measure.dirac (space (.sum .nat .nat)).toMeasurable (Sum.inr i))))

include oneStep in
@[trust_claim] theorem firstExit_measure (n start : Nat) :
    (SFinite.firstExit kernel n start).val =
      Measure.Measure.smul (Measure.Stick.weight breaks (fun key => table (start + key)) n)
        (Measure.Measure.dirac (space .nat).toMeasurable (start + n)) := by
  induction n generalizing start with
  | zero =>
      change (SFinite.bind (kernel start)
        (Space.copair (SFinite.zeroFamily _ _) (SFinite.unit _))).val = _
      rw [SFinite.bind_val, oneStep, Measure.Measure.add_bind, Measure.Measure.smul_bind,
        Measure.Measure.smul_bind]
      erw [Measure.Measure.dirac_bind, Measure.Measure.dirac_bind]
      change Measure.Measure.add (Measure.Measure.smul _ (SFinite.zero _).val)
        (Measure.Measure.smul _ (SFinite.pure (space .nat) start).val) = _
      rw [SFinite.zero_val, smul_zero, Measure.Measure.zero_add, SFinite.pure_val]
      rfl
  | succ n ih =>
      change (SFinite.bind (kernel start)
        (Space.copair (SFinite.firstExit kernel n) (SFinite.zeroFamily _ _))).val = _
      rw [SFinite.bind_val, oneStep, Measure.Measure.add_bind, Measure.Measure.smul_bind,
        Measure.Measure.smul_bind]
      erw [Measure.Measure.dirac_bind, Measure.Measure.dirac_bind]
      change Measure.Measure.add
        (Measure.Measure.smul _ (SFinite.firstExit kernel n (start + 1)).val)
        (Measure.Measure.smul _ (SFinite.zero _).val) = _
      rw [SFinite.zero_val, smul_zero, Measure.Measure.add_zero, ih, Measure.Measure.smul_smul]
      simp only [Measure.Stick.weight, Nat.add_zero]
      have shifted : (fun key => table (start + 1 + key)) =
          Measure.Stick.tail (fun key => table (start + key)) := by
        funext key
        exact congrArg table (by omega)
      rw [shifted, show start + 1 + n = start + (n + 1) by omega]

end Exit

@[trust_claim] theorem search_measure
    (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (bounded : ∀ i : Nat,
      Real.Construction.Dedekind.le (input.1 i).val Real.Construction.Dedekind.one) :
    (meaning Code.search Code.search_safe input).val =
      Measure.Measure.sum (fun i =>
        Measure.Measure.smul
          (Measure.Stick.weight Measure.Stick.unitBreak (fun key => (input.1 key).val) i)
          (Measure.Measure.dirac (space .nat).toMeasurable i)) := by
  apply Measure.Measure.ext
  intro set measurable
  rw [search_loop, SFinite.least_stateLoop, SFinite.sum_apply_measurable _ _ @measurable,
    Measure.Measure.sum_apply _ @measurable]
  apply Real.ENNReal.tsum_congr
  intro i
  have exit := firstExit_measure Measure.Stick.unitBreak (fun key => (input.1 key).val)
    (atStep input) (atStep_measure input bounded) i 0
  simpa only [Nat.zero_add] using congrArg (fun law => law set) exit

@[trust_claim] theorem search_mass (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (bounded : ∀ i : Nat,
      Real.Construction.Dedekind.le (input.1 i).val Real.Construction.Dedekind.one) :
    SFinite.mass (space .nat) (meaning Code.search Code.search_safe input) =
      Real.ENNReal.tsum
        (Measure.Stick.weight Measure.Stick.unitBreak (fun key => (input.1 key).val)) := by
  rw [SFinite.mass_apply, search_measure input bounded,
    Measure.Measure.sum_apply _ (by exact (space .nat).toMeasurable.univ)]
  apply Real.ENNReal.tsum_congr
  intro i
  rw [Measure.Measure.smul_apply_measurable _ _
      (by exact (space .nat).toMeasurable.univ), Measure.Measure.dirac_apply_univ,
    Real.ENNReal.mul_one]

@[trust_claim] theorem search_singleton
    (input : (environment [.arrow .nat (.real .positive)]).Carrier)
    (bounded : ∀ i : Nat,
      Real.Construction.Dedekind.le (input.1 i).val Real.Construction.Dedekind.one)
    (j : Nat) :
    (meaning Code.search Code.search_safe input).val (Measure.Set.singleton j) =
      Measure.Stick.weight Measure.Stick.unitBreak (fun key => (input.1 key).val) j := by
  have singleton : (space .nat).toMeasurable.Measurable (Measure.Set.singleton j) := by
    rw [show (space .nat).toMeasurable = Measure.Space.discrete Nat
        from Space.toMeasurable_of_standardBorel_real Syntax.FirstOrder.nat.standardBorel]
    exact Measure.Space.discrete_measurable _
  rw [search_measure input bounded, Measure.Measure.sum_apply _ @singleton]
  have collapsed :=
    Real.ENNReal.tsum_eq_of_at_most_one_nonzero
      (fun i =>
        (Measure.Measure.smul
            (Measure.Stick.weight Measure.Stick.unitBreak (fun key => (input.1 key).val) i)
            (Measure.Measure.dirac (space .nat).toMeasurable i))
          (Measure.Set.singleton j))
      j (by
        intro i away
        erw [Measure.Measure.smul_apply_measurable _ _ @singleton,
          Measure.Measure.dirac_apply_of_not_mem _ _ @singleton away,
          Real.ENNReal.mul_zero])
  rw [collapsed]
  erw [Measure.Measure.smul_apply_measurable _ _ @singleton,
    Measure.Measure.dirac_apply_of_mem _ _ @singleton rfl, Real.ENNReal.mul_one]

end RePPL.Distributions.Stick.Law
