module

public import RePPL.Inference.Circuits.Extraction.Compile
public import RePPL.Inference.Circuits.Producer
public import RePPL.Inference.Circuits.Discrete.Count
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits

open Probability.Inference.KnowledgeCompilation
open Probability.Discrete
open Probability.Measure Probability.Measure.Real Probability.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain
open RePPL.Ch.Syntax (FirstOrder)
open RePPL.Ch.Carrier.Base (base)
open Carrier.Threshold (thresholdMeasure)

/-- Extraction retains syntactic evidence for the exact selected Church source. -/
structure Extraction (source : ⊢ Prob 𝔹) where
  program : Extraction.Fragment.Program source

/-- Unsupported syntax produces no circuit or exact answer. -/
def Extraction.extract (source : ⊢ Prob 𝔹) : Except String (Extraction source) :=
  match Fragment.Program.recognize source with
  | some program => .ok ⟨program⟩
  | none =>
      .error
        "circuit extraction supports Boolean returns, fixed independent flip draws, Boolean lets, and pure Boolean branches"

def Extraction.compiled {source : ⊢ Prob 𝔹} (extraction : Extraction source) :=
  extraction.program.compile (Extraction.Builder.empty extraction.program.variables)
    (Compile.Bindings.empty _) 0 (by omega)

/-- The request transports exact source literals beside the emitted circuit. -/
def Extraction.request {source : ⊢ Prob 𝔹} (extraction : Extraction source) : Producer.Request :=
  let compiled := extraction.compiled
  ⟨compiled.builder.circuit compiled.root,
    fun index => extraction.program.parameters[index.val]'index.isLt⟩

/-- No certificate producer needs to repair an extracted circuit. -/
@[trust_claim] theorem Extraction.valid {source : ⊢ Prob 𝔹} (extraction : Extraction source) :
    extraction.request.source.Valid :=
  extraction.compiled.builder.circuit_valid extraction.compiled.root

/-- Gate evaluation agrees with source evaluation for every input assignment. -/
@[trust_claim] theorem Extraction.eval_correct {source : ⊢ Prob 𝔹} (extraction : Extraction source)
    (assignment : Nat → Bool) :
    extraction.request.source.eval assignment = extraction.program.run 0 () assignment := by
  rw [Extraction.request, Extraction.Builder.circuit_eval]
  exact extraction.compiled.correct assignment () (fun boundVar => nomatch boundVar)

private theorem Extraction.parameters_match {source : ⊢ Prob 𝔹} (extraction : Extraction source) :
    extraction.program.ParametersMatch extraction.request.probabilities 0 := by
  intro index
  simp only [Nat.zero_add, Producer.Request.probabilities]
  have bound : index.val < extraction.request.source.variables := index.isLt
  rw [dite_eq_left bound]
  rfl

/-- The emitted circuit has the exact finite law of the admitted source syntax. -/
@[trust_claim] theorem Extraction.law_correct {source : ⊢ Prob 𝔹} (extraction : Extraction source) :
    extraction.request.source.law extraction.request.probabilities.weights ≈ₘ
      extraction.program.measure () := by
  intro payoff
  rw [Circuit.law, FiniteMeasure.integral_map, List.range_eq_range']
  calc
    _ = (inputLaw extraction.request.probabilities.weights
          (List.range' 0 extraction.program.variables) (fun _ => false)).integral
        (fun assignment => payoff (extraction.program.run 0 () assignment)) := by
      apply FiniteMeasure.integral_congr
      intro assignment
      rw [extraction.eval_correct]
    _ = _ :=
      extraction.program.run_integral extraction.request.probabilities 0 extraction.parameters_match
        () (fun _ => false) payoff

/-! ### The source's meaning

An admitted program is a discrete fragment, whose readings' integrals the
fragment computes from its syntax (`Inference.Reflection.Discrete.Fragment.lintegral_eq`).
That integral is the program's finite law, so the emitted circuit carries the
law of the source's meaning. -/

namespace Extraction.Discrete

open Discrete.Fragment (Valuation)

/-- Admitted Boolean syntax as the discrete fragment's Boolean syntax. -/
def ofBoolean {depth : Nat} {context : Ctx} {value : context ⊢ 𝔹} :
    Fragment.Boolean value → Discrete.Fragment.Boolean depth value
  | .var bound => .var bound
  | .literal value => .literal value
  | .ite condition left right => .ite (ofBoolean condition) (ofBoolean left) (ofBoolean right)

/-- An admitted program as a discrete fragment, constructor for constructor. -/
def ofProgram {depth : Nat} {context : Ctx} {source : context ⊢ Prob 𝔹} :
    Fragment.Program source → Discrete.Fragment.Within depth source
  | .ret value => .ret (.bool (ofBoolean value))
  | .threshold literal => .flip (.literal literal)
  | .sample literal body => .bind (.flip (.literal literal)) (ofProgram body)
  | .letBool value body => .bind (.ret (.bool (ofBoolean value))) (ofProgram body)
  | .branch condition left right =>
      .branch (ofBoolean condition) (.ret (.bool (ofBoolean left))) (.ret (.bool (ofBoolean right)))

/-- The fragment reads admitted Boolean syntax as the source evaluates it. -/
theorem ofBoolean_eval {depth : Nat} {context : Ctx} {value : context ⊢ 𝔹}
    (boolean : Fragment.Boolean value) (environment : Env base context) :
    (ofBoolean (depth := depth) boolean).eval (Valuation.of environment) =
      value.eval base boolean.pure environment :=
  ((ofBoolean boolean).eval_eq boolean.pure environment).symm

/-- A literal flip weighs a payoff by the literal's two masses. -/
private theorem flip_integral {depth : Nat} {context : Ctx} (literal : (RatIn .unitInterval))
    (environment : Env base context) (payoff : Bool → NNRat) :
    (Discrete.Fragment.Within.flip (depth := depth) (context := context)
          (Discrete.Fragment.Threshold.literal literal)).integral
        environment (fun value => (payoff value).toENNReal) =
      ((thresholdMeasure literal).integral payoff).toENNReal := by
  change ENNReal.add
      (ENNReal.mul (Discrete.Run.thresholdLaw (Carrier.Uniform.intervalLiteral literal)
        (Set.singleton false)) (payoff false).toENNReal)
      (ENNReal.mul (Discrete.Run.thresholdLaw (Carrier.Uniform.intervalLiteral literal)
        (Set.singleton true)) (payoff true).toENNReal) = _
  rw [Discrete.Scan.thresholdLaw_literal, Discrete.Scan.thresholdLaw_literal,
    Fragment.threshold_integral, NNRat.toENNReal_add, NNRat.toENNReal_mul,
    NNRat.toENNReal_mul]
  rfl

/-- The fragment's integral of a payoff is the program's finite law's. -/
@[trust_claim] theorem ofProgram_integral {depth : Nat} {context : Ctx} {source : context ⊢ Prob 𝔹}
    (program : Fragment.Program source) (environment : Env base context) (payoff : Bool → NNRat) :
    (ofProgram (depth := depth) program).integral environment (fun value => (payoff value).toENNReal) =
      ((program.measure environment).integral payoff).toENNReal := by
  induction program generalizing depth payoff with
  | ret value =>
      change (payoff ((ofBoolean value).eval (Valuation.of environment))).toENNReal = _
      rw [ofBoolean_eval, Fragment.Program.measure, FiniteMeasure.integral_dirac]
  | threshold literal => exact flip_integral literal environment payoff
  | sample literal body induction =>
      change (Discrete.Fragment.Within.flip (depth := depth)
          (Discrete.Fragment.Threshold.literal literal)).integral environment
          (fun value => (ofProgram (depth := depth + 1) body).integral (value, environment)
            (fun result => (payoff result).toENNReal)) = _
      simp only [induction]
      rw [flip_integral, Fragment.Program.measure, FiniteMeasure.integral_bind]
      rfl
  | letBool value body induction =>
      change (ofProgram (depth := depth + 1) body).integral
          ((ofBoolean (depth := depth) value).eval (Valuation.of environment), environment)
          (fun result => (payoff result).toENNReal) = _
      rw [ofBoolean_eval, induction, Fragment.Program.measure, FiniteMeasure.integral_bind,
        FiniteMeasure.integral_dirac]
  | @branch _ conditionValue _ _ condition left right =>
      change cond ((ofBoolean (depth := depth) condition).eval (Valuation.of environment))
          (payoff ((ofBoolean (depth := depth + 1) left).eval
            (Valuation.of ((), environment)))).toENNReal
          (payoff ((ofBoolean (depth := depth + 1) right).eval
            (Valuation.of ((), environment)))).toENNReal = _
      rw [ofBoolean_eval, ofBoolean_eval, ofBoolean_eval, Fragment.Program.measure,
        FiniteMeasure.integral_dirac]
      cases conditionValue.eval base condition.pure environment <;> rfl

end Extraction.Discrete

/-- The emitted circuit has the law of the source's meaning: at every
first-order reading of the source, a payoff's integral is the circuit law's. -/
@[trust_claim] theorem Extraction.meaning_correct {source : ⊢ Prob 𝔹}
    (extraction : Extraction source) {result : FirstOrder (ty% 𝔹)}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := []) True.intro result source)
    (payoff : Bool → NNRat) :
    lintegral (reading.kernel ()) (fun value => (payoff value).toENNReal) =
      ((extraction.request.source.law extraction.request.probabilities.weights).integral
        payoff).toENNReal := by
  rw [(Extraction.Discrete.ofProgram (depth := 0) extraction.program).lintegral_eq reading () _
    (fun _ => True.intro)]
  exact (Extraction.Discrete.ofProgram_integral extraction.program () payoff).trans
    (congrArg NNRat.toENNReal (extraction.law_correct payoff).symm)

/-- Checked backend evidence authorizes the law of the source's meaning. -/
@[trust_claim] theorem Extraction.produced_law {source : ⊢ Prob 𝔹} (extraction : Extraction source)
    (result : Producer.Exact extraction.request) {resultType : FirstOrder (ty% 𝔹)}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := []) True.intro resultType
      source)
    (payoff : Bool → NNRat) :
    lintegral (reading.kernel ()) (fun value => (payoff value).toENNReal) =
      (result.law.integral payoff).toENNReal := by
  rw [extraction.meaning_correct reading payoff, result.law_correct payoff]

/-- The backend's exact rational is the true-event probability of the source's
meaning. -/
@[trust_claim] theorem Extraction.produced_probability {source : ⊢ Prob 𝔹}
    (extraction : Extraction source) (result : Producer.Exact extraction.request)
    {resultType : FirstOrder (ty% 𝔹)}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := []) True.intro resultType
      source) : result.probability.toENNReal = reading.kernel () (Set.singleton true) := by
  have read := extraction.meaning_correct reading (fun value => if value then 1 else 0)
  rw [lintegral_bool] at read
  simp only [Bool.false_eq_true, ↓reduceIte, NNRat.toENNReal_zero, NNRat.toENNReal_one,
    ENNReal.mul_zero, ENNReal.mul_one, ENNReal.zero_add] at read
  rw [read, result.probability_correct, FiniteMeasure.mass_eq_integral_indicator]

end RePPL.Inference.Circuits
