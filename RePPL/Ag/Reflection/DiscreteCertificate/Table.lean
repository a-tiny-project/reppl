import RePPL.Ag.Reflection.DiscreteCertificate.Count
import RePPL.Ag.Reflection.DiscreteCertificate.Protocol
import Problib.Inference.Weighting
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Semantics

/-- Finite score leaves and finitely many flips give finite integrals for
finite payoffs, even when score parameters vary over the nonnegative reals. -/
@[trust_claim] theorem Fragment.integral_finite {context : Ctx} {grade : Grade}
    {source : Code context grade (ty% 𝔹)} (fragment : Fragment source)
    (input : Env base context) (payoff : Bool → ENNReal)
    (finite : ∀ value, ENNReal.Finite (payoff value)) :
    ENNReal.Finite (fragment.integral input payoff) := by
  induction fragment generalizing payoff with
  | ret expression => exact finite _
  | flip threshold =>
      have probability := uniform01_isProbability.map _
        (unitThreshold_measurable (threshold.value input))
      exact ENNReal.add_finite
        (ENNReal.mul_finite (probability.to_finite.apply _) (finite false))
        (ENNReal.mul_finite (probability.to_finite.apply _) (finite true))
  | bind first body firstFinite bodyFinite =>
      exact firstFinite input _ (fun value => bodyFinite (value, input) payoff finite)
  | score weight body bodyFinite =>
      exact ENNReal.mul_finite True.intro (bodyFinite ((), input) payoff finite)
  | branch condition left right leftFinite rightFinite =>
      change ENNReal.Finite (cond _ _ _)
      cases condition.eval (Valuation.of input)
      · exact rightFinite ((), input) payoff finite
      · exact leftFinite ((), input) payoff finite
  | lift body bodyFinite => exact bodyFinite input payoff finite

/-- A checked diagram for a recognized source. Its two accepting roots give
restricted counts, retaining the source and every outer environment. -/
abbrev CheckedTable {context : Ctx} {grade : Grade}
    {source : Code context grade (ty% 𝔹)} (fragment : Fragment source) :=
  Checked fragment.compile.circuit

namespace CheckedTable

variable {context : Ctx} {grade : Grade} {source : Code context grade (ty% 𝔹)}
    {fragment : Fragment source}

/-- Decode and check an untrusted producer artifact against this source. -/
def decode (fragment : Fragment source) (artifact : String) :
    Except String (CheckedTable fragment) :=
  Protocol.decode fragment.compile.circuit artifact

/-- The exact mass of one returned Boolean, read from its accepting root. -/
noncomputable def weight (table : CheckedTable fragment)
    (input : Env base context) (value : Bool) : ENNReal :=
  table.compilation.diagram.countAt ENNReal.semiring table.compilation.order
    (fragment.compile.weights input) indicator
    (table.compilation.rootAt (fragment.compile.accept value))

/-- Both restricted counts reconstruct every source payoff. -/
@[trust_claim] theorem lintegral_eq (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source)
    (input : Env base context) (payoff : Bool → ENNReal) :
    lintegral (interpretation.meaning.kernel input) payoff =
      ENNReal.add (ENNReal.mul (payoff true) (table.weight input true))
        (ENNReal.mul (payoff false) (table.weight input false)) :=
  fragment_count_eq fragment interpretation table.accepted input payoff

/-- Each restricted count is the mass of the matching source event. -/
@[trust_claim] theorem weight_eq (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source)
    (input : Env base context) (value : Bool) :
    table.weight input value = interpretation.meaning.kernel input (Set.singleton value) := by
  rw [weight, fragment.certificate_count table.accepted, fragment.count_eq,
    ← fragment.lintegral_eq interpretation.derivation]
  change @lintegral Bool (Space.discrete Bool) _ _ = _
  rw [lintegral_bool]
  cases value <;>
    simp [indicator, ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero, ENNReal.zero_add] <;> rfl

/-- The fragment grammar discharges finiteness for each table entry. -/
@[trust_claim] theorem weight_finite (table : CheckedTable fragment)
    (input : Env base context) (value : Bool) : ENNReal.Finite (table.weight input value) := by
  rw [weight, fragment.certificate_count table.accepted, fragment.count_eq]
  apply fragment.integral_finite
  intro returned
  cases returned == value <;> exact True.intro

/-- The finite carrier of a checked count. -/
noncomputable def finiteWeight (table : CheckedTable fragment)
    (input : Env base context) (value : Bool) : NNReal :=
  (ENNReal.exists_finite_of_finite (table.weight_finite input value)).choose

@[trust_claim] theorem finiteWeight_eq (table : CheckedTable fragment)
    (input : Env base context) (value : Bool) :
    ENNReal.finite (table.finiteWeight input value) = table.weight input value :=
  (ENNReal.exists_finite_of_finite (table.weight_finite input value)).choose_spec.symm

/-- Measurability follows from the source kernel, independently of the external
compiler's implementation. -/
@[trust_claim] theorem finiteWeight_measurable (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source) (value : Bool) :
    MeasurableMap (FirstOrderContext.space environment) Problib.Inference.weightSpace
      (fun input => table.finiteWeight input value) := by
  apply Problib.Inference.weight_measurable_of_finite
  have equal : (fun input => ENNReal.finite (table.finiteWeight input value)) =
      (fun input => interpretation.meaning.kernel input (Set.singleton value)) :=
    funext fun input => (table.finiteWeight_eq input value).trans
      (table.weight_eq interpretation input value)
  rw [equal]
  exact interpretation.meaning.kernel.measurable True.intro

/-- The absolute block normalizer, including the zero-mass case. -/
noncomputable def mass (table : CheckedTable fragment) (input : Env base context) : NNReal :=
  NNReal.add (table.finiteWeight input true) (table.finiteWeight input false)

@[trust_claim] theorem mass_eq (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source) (input : Env base context) :
    interpretation.meaning.kernel input Set.univ = ENNReal.finite (table.mass input) := by
  have total := table.lintegral_eq interpretation input (fun _ => ENNReal.one)
  change @lintegral Bool (Space.discrete Bool) _ (fun _ => ENNReal.one) = _ at total
  rw [lintegral_const, ENNReal.one_mul, ENNReal.one_mul, ENNReal.one_mul] at total
  refine total.trans ?_
  rw [← table.finiteWeight_eq input true, ← table.finiteWeight_eq input false]
  rfl

@[trust_claim] theorem mass_measurable (table : CheckedTable fragment)
    {environment : FirstOrderContext context}
    (interpretation : Interpretation environment FirstOrder.bool source) :
    MeasurableMap environment.space Problib.Inference.weightSpace table.mass := by
  apply Problib.Inference.weight_measurable_of_finite
  have equal : (fun input => ENNReal.finite (table.mass input)) =
      (fun input => interpretation.meaning.kernel input Set.univ) :=
    funext fun input => (table.mass_eq interpretation input).symm
  rw [equal]
  exact interpretation.meaning.kernel.measurable (FirstOrder.space .bool).univ

end CheckedTable
end RePPL.Ag.Reflection.Discrete
