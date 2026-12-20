module

public import Probability.Measure.Exchangeable.Urn
public import Probability.Measure.Exchangeable.Family
public import Probability.Measure.Integral.Density.Algebra
public import Probability.Measure.Integral.Density.Change
public import Probability.Measure.Kernel.FoldList
public import Probability.Measure.Kernel.Score
public import Probability.Measure.Integral.Lebesgue.Extensionality
public import Probability.Measure.Integral.Lebesgue.Transport

set_option autoImplicit false

/-!
# Latent tables behind an urn

A latent presentation of an urn draws a table of values from a prior law at
each statistic, and scores each observation by a likelihood of the table
entries it reads. Its one obligation (`step`) is the urn's predictive: scoring
one observation under the prior at `s` gives the predictive's mass times the
prior at the incorporated statistic. Scoring a whole sequence then gives the
chain's mass times the prior at the final statistic (`collapse`), so the chain
does not depend on the order of the observations (`chain_perm`).
-/

namespace Probability.Measure.Exchangeable

open Probability.Real

public section

universe u v

variable {α : Type u} {Y : Space α}

/-- A Bayesian conjugate model linking a latent parameter table to its collapsed
predictive urn: drawing latent parameters from `prior` and conditioning on each
observation by `likelihood` produces the exact same marginal evidence as the
urn's `predictive` while shifting the parameter belief to the updated summary
statistic.

Certifies `step`, the one-step Bayes update identity
`(prior.kernel s).withDensity (likelihood y) = smul (U.predictive s y) (prior.kernel (U.incorporate s y))`,
which inductively yields multi-step sequence collapsing (`collapse`) and
order-invariance (`chain_perm`). -/
structure Urn.Latent (U : Urn.{u, v} Y) where
  Key : Type
  Value : Type
  valueSpace : Space Value
  Valid : U.Stat → Prop
  valid_init : Valid U.init
  valid_inc : ∀ {s} y, Valid s → Valid (U.incorporate s y)
  prior : LawFamily U.statSpace (Space.pi fun _ : Key => valueSpace)
  reads : α → List Key
  likelihood : α → List Value → ENNReal
  likelihood_measurable : ∀ y, ENNRealMeasurable (Space.pi fun _ : Key => valueSpace)
    fun table => likelihood y ((reads y).map table)
  step : ∀ {s} y, Valid s →
    (prior.kernel s).withDensity (fun table => likelihood y ((reads y).map table)) =
      Measure.smul (U.predictive s y) (prior.kernel (U.incorporate s y))

namespace Urn.Latent

variable {U : Urn.{u, v} Y} (L : U.Latent)

/-- The likelihood of a sequence of observations at a table. -/
@[expose] noncomputable def evidence : List α → (L.Key → L.Value) → ENNReal
  | [], _ => ENNReal.one
  | y :: ys, table => ENNReal.mul (L.likelihood y ((L.reads y).map table)) (evidence ys table)

theorem evidence_measurable : ∀ ys : List α,
    ENNRealMeasurable (Space.pi fun _ : L.Key => L.valueSpace) (L.evidence ys)
  | [] => ENNRealMeasurable.constant _ ENNReal.one
  | y :: ys => ENNRealMeasurable.mul (L.likelihood_measurable y) (evidence_measurable ys)

/-- The evidence does not depend on the order of the observations. -/
theorem evidence_perm {ys ys' : List α} (perm : ys.Perm ys') : L.evidence ys = L.evidence ys' := by
  induction perm with
  | nil => rfl
  | cons y _ induction =>
      funext table
      exact congrArg (ENNReal.mul _) (congrFun induction table)
  | swap y y' ys =>
      funext table
      change ENNReal.mul _ (ENNReal.mul _ _) = ENNReal.mul _ (ENNReal.mul _ _)
      rw [← ENNReal.mul_assoc, ← ENNReal.mul_assoc, ENNReal.mul_comm (L.likelihood y' _)]
  | trans _ _ first second => exact first.trans second

/-- A scaled measure weighted by a density is the weighted measure scaled. -/
theorem smul_withDensity_left {β : Type u} {space : Space β} (measure : Measure space)
    (factor : ENNReal) {density : β → ENNReal} (measurable : ENNRealMeasurable space density) :
    (Measure.smul factor measure).withDensity density =
      Measure.smul factor (measure.withDensity density) := by
  rw [← measure.withDensity_const, Measure.withDensity_withDensity _
    (ENNRealMeasurable.constant _ factor) measurable, Measure.smul_withDensity _ _ measurable]

/-- Scoring a sequence under the prior gives the chain's mass times the prior
at the final statistic. -/
theorem collapse : ∀ {q : U.Stat}, L.Valid q → ∀ ys : List α,
    (L.prior.kernel q).withDensity (L.evidence ys) =
      Measure.smul (U.chain q ys) (L.prior.kernel (U.stat q ys)) := by
  intro q valid ys
  rw [← Measure.Kernel.bind_score _ (L.evidence_measurable ys)]
  refine Measure.Kernel.bind_of_summarizes (relate := fun s => L.prior.kernel s)
    (step := fun y => Measure.Kernel.score _ (L.likelihood_measurable y))
    (run := fun ys => Measure.Kernel.score _ (L.evidence_measurable ys))
    ⟨fun _ y holds => L.valid_inc y holds, fun _ y holds => ?_⟩ ?_ (fun y ys => ?_)
    U.chain_nil U.chain_cons U.stat_nil U.stat_cons ys valid
  · rw [Measure.Kernel.bind_score]
    exact L.step y holds
  · apply Measure.Kernel.ext
    intro table
    exact Measure.one_smul _
  · exact (Measure.Kernel.score_comp_score (L.likelihood_measurable y) (L.evidence_measurable ys)).symm

/-- At a valid statistic the chain does not depend on the order of the
observations: it is the scored prior's total mass. -/
theorem chain_perm {q : U.Stat} (valid : L.Valid q) {ys ys' : List α} (perm : ys.Perm ys') :
    U.chain q ys = U.chain q ys' := by
  have total : ∀ zs, U.chain q zs = (L.prior.kernel q).withDensity (L.evidence zs) Set.univ :=
    fun zs => by
      rw [L.collapse valid zs, Measure.smul_apply_measurable _ _ (Space.univ _),
        (L.prior.markov _).univ_eq_one, ENNReal.mul_one]
  rw [total ys, total ys', L.evidence_perm perm]

end Urn.Latent

end

end Probability.Measure.Exchangeable
