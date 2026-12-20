module
import RePPL.Ch.Meaning.Safe.Tactic

public import RePPL.Distributions.Prelude.Bernoulli
public import RePPL.Distributions.Stick.Law
public import RePPL.Ch.Meaning.Law
public import RePPL.Ch.Meaning.Fix.Generator
public import Probability.Measure.Kernel.Iteration.Finite
public import Probability.QuasiBorel.SFinite.Counting
import Probability.Real.Grind

@[expose] public section

set_option autoImplicit false

/-! # The Bernoulli draw's law

`bernoulli p` draws a uniform `u` and returns `u < p`. Its law is the counting
law on the two outcomes reweighted by the chance of each, `p` for `true` and
`1 - p` for `false` (`bernoulli_law`). The chance of heads is the uniform's mass
below `p` (`Stick.Law.uniform_below`); the chance of tails is the rest of the
law's mass one. Two laws on the Booleans that agree at both points are equal
(`bool_law_ext`), so the law is read off the two points.
-/

namespace RePPL.Distributions.Prelude.Bernoulli

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.Law
open Probability Probability.QuasiBorel

theorem bernoulli_safe : Safe bernoulli Measure.Set.univ := by
  unfold bernoulli
  safe

/-- The two outcomes, each of mass one. -/
noncomputable def outcomes : SFinite.Law (space .bool) :=
  SFinite.counting _ fun index => match index with
    | 0 => some true
    | 1 => some false
    | _ => none

/-- A weight at each outcome. -/
noncomputable def atOutcomes (heads tails : Real.ENNReal) : Hom (space .bool) SFinite.weightSpace :=
  Hom.ofMeasurable (domain := Syntax.FirstOrder.bool.space)
    (function := fun outcome : Bool => if outcome then heads else tails)
    fun _ => Measure.Space.discrete_measurable _

/-- The chance of each outcome of a coin of bias `p`. -/
noncomputable def chance (p : (space (.real .unitInterval)).Carrier) :
    Hom (space .bool) SFinite.weightSpace :=
  atOutcomes (Real.ENNReal.ofReal p.val)
    (Real.ENNReal.ofReal (Real.Construction.Dedekind.sub Real.Construction.Dedekind.one p.val))

theorem singleton_measurable (outcome : Bool) :
    (space .bool).toMeasurable.Measurable (Measure.Set.singleton outcome) := by
  rw [Fix.Generator.bool_discrete]
  exact Measure.Space.discrete_measurable _

private theorem measure_ext {S : Measure.Space Bool} (discrete : S = Measure.Space.discrete Bool)
    {first second : Measure.Measure S}
    (agree : ∀ outcome, first (Measure.Set.singleton outcome) = second (Measure.Set.singleton outcome)) :
    first = second := by
  subst discrete
  exact Measure.Kernel.finite_singletons_determine_measure [true, false]
    ⟨by decide, fun outcome => by cases outcome <;> simp⟩ first second agree

/-- Two laws on the Booleans that agree at both points are equal. -/
theorem bool_law_ext {first second : SFinite.Law (space .bool)}
    (agree : ∀ outcome, first.val (Measure.Set.singleton outcome) =
      second.val (Measure.Set.singleton outcome)) :
    first = second :=
  SFinite.Law.ext (measure_ext Fix.Generator.bool_discrete agree)

/-- The counted outcomes reweighted have the weight at each point. -/
theorem weight_outcomes_at (density : Hom (space .bool) SFinite.weightSpace) (outcome : Bool) :
    (SFinite.weight density outcomes).val (Measure.Set.singleton outcome) = density outcome := by
  rw [SFinite.weight_apply, outcomes, SFinite.bind_counting, SFinite.Law.sum_val,
    Measure.Measure.sum_apply _ (@singleton_measurable outcome)]
  have term : ∀ point : Bool,
      (Hom.comp (SFinite.weightedPoint (space .bool)) (Space.pair density (Hom.identity _)) point).val
          (Measure.Set.singleton outcome) =
        if point = outcome then density point else Real.ENNReal.zero := by
    intro point
    show (SFinite.weightedPoint (space .bool) (density point, point)).val _ = _
    rw [SFinite.weightedPoint_val, Measure.Measure.smul_apply_measurable _ _ (@singleton_measurable outcome)]
    by_cases same : point = outcome
    · subst same
      rw [Measure.Measure.dirac_apply_of_mem _ point (@singleton_measurable point) rfl, ite_eq_left rfl]
      exact Real.ENNReal.mul_one _
    · rw [Measure.Measure.dirac_apply_of_not_mem _ point (@singleton_measurable outcome)
        same, ite_eq_right same]
      exact Real.ENNReal.mul_zero _
  cases outcome with
  | true =>
    refine (Real.ENNReal.tsum_eq_of_at_most_one_nonzero _ 0 fun index away => ?_).trans ?_
    · match index, away with
      | 1, _ => exact (term false).trans (ite_eq_right (by decide))
      | _ + 2, _ => show (SFinite.zero _).val _ = _; rw [SFinite.zero_val, Measure.Measure.zero_apply]
    · exact (term true).trans (ite_eq_left rfl)
  | false =>
    refine (Real.ENNReal.tsum_eq_of_at_most_one_nonzero _ 1 fun index away => ?_).trans ?_
    · match index, away with
      | 0, _ => exact (term true).trans (ite_eq_right (by decide))
      | _ + 2, _ => show (SFinite.zero _).val _ = _; rw [SFinite.zero_val, Measure.Measure.zero_apply]
    · exact (term false).trans (ite_eq_left rfl)

/-- The draw is the uniform pushed through the test `u < p`. -/
theorem bernoulli_map (p : (space (.real .unitInterval)).Carrier) :
    law bernoulli bernoulli_safe (p, ()) =
      SFinite.map (Hom.comp (Safe.Meaning.meaning (Syntax.Core.Val.lt .unitInterval (Syntax.Core.Val.var .head)
          (Syntax.Core.Val.var (.tail .head)) : Val [.real .unitInterval, .real .unitInterval] .bool) (by safe))
        (Space.pair (Hom.identity _) (Hom.constant _ _ (p, ()))))
        (SFinite.ofProbability Space.Primitive.uniformLaw) := by
  refine (Safe.Meaning.bind_embed_everywhere _ _ bernoulli_safe (Safe.prim .uniform Safe.argsNil)
    (by safe) (p, ())).trans (SFinite.bind_congr ?_ fun u => ?_)
  · exact congrArg SFinite.ofProbability (Safe.Rules.prim_apply .uniform .argsNil _ Safe.argsNil _)
  · exact law_ret (Γ := [.real .unitInterval, .real .unitInterval])
      (Syntax.Core.Val.lt .unitInterval (Syntax.Core.Val.var .head) (Syntax.Core.Val.var (.tail .head)))
      _ (by safe) (u, (p, ()))

/-- **Heads.** A coin of bias `p` shows heads with chance `p`. -/
theorem bernoulli_heads (p : (space (.real .unitInterval)).Carrier) :
    (law bernoulli bernoulli_safe (p, ())).val (Measure.Set.singleton true) =
      Real.ENNReal.ofReal p.val := by
  rw [bernoulli_map, SFinite.map_val, Measure.Measure.map_apply _ _ _ (@singleton_measurable true)]
  refine Eq.trans ?_ (Stick.Law.uniform_below p.val p.property.2)
  congr 1
  funext u
  show (Safe.Meaning.meaning (Syntax.Core.Val.lt .unitInterval (Syntax.Core.Val.var .head)
      (Syntax.Core.Val.var (.tail .head)) : Val [.real .unitInterval, .real .unitInterval] .bool)
      (by safe) (u, (p, ())) = true) = _
  simp (disch := safe) only [meaning_simps]
  change (Measure.boolIndicator (fun value => Real.Construction.Dedekind.lt value p.val) u.val = true) = _
  simp only [Measure.boolIndicator, decide_eq_true_eq]

/-- **Tails.** A coin of bias `p` shows tails with chance `1 - p`. -/
theorem bernoulli_tails (p : (space (.real .unitInterval)).Carrier) :
    (law bernoulli bernoulli_safe (p, ())).val (Measure.Set.singleton false) =
      Real.ENNReal.ofReal (Real.Construction.Dedekind.sub Real.Construction.Dedekind.one p.val) := by
  have whole := (law bernoulli bernoulli_safe (p, ())).val.add_complement (singleton_measurable true)
  have complement : Measure.Set.complement (Measure.Set.singleton true) = Measure.Set.singleton false :=
    Measure.Set.ext fun outcome => by cases outcome <;> simp [Measure.Set.complement, Measure.Set.singleton]
  rw [complement, bernoulli_heads, ← SFinite.mass_apply, law_mass] at whole
  have split : Real.ENNReal.add (Real.ENNReal.ofReal p.val)
      (Real.ENNReal.ofReal (Real.Construction.Dedekind.sub Real.Construction.Dedekind.one p.val)) =
      Real.ENNReal.one := by
    rw [← Real.ENNReal.ofReal_add p.property.1 (by have bounded := p.property.2; real_grind), ← Real.ENNReal.ofReal_one]
    congr 1
    real_grind
  exact Real.ENNReal.add_left_cancel_of_finite (Real.ENNReal.ofReal_finite _) (whole.trans split.symm)

/-- **The Bernoulli law.** A coin of bias `p` is the counted outcomes reweighted
by `p` at heads and `1 - p` at tails. -/
theorem bernoulli_law (p : (space (.real .unitInterval)).Carrier) :
    law bernoulli bernoulli_safe (p, ()) = SFinite.weight (chance p) outcomes :=
  bool_law_ext fun outcome => by
    rw [weight_outcomes_at]
    cases outcome with
    | true => exact bernoulli_heads p
    | false => exact bernoulli_tails p

end RePPL.Distributions.Prelude.Bernoulli
