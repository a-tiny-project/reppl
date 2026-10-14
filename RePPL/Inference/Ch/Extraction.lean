import RePPL.Inference.Ch.Compile
import RePPL.Inference.Producer
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Inference.Ch

open Problib.Probability
open RePPL.Ch

/-- Extraction retains syntactic evidence for the exact selected Church source. -/
structure Extraction (source : ⊢ Prob 𝔹) where
  program : Program source

/-- Unsupported syntax produces no circuit or exact answer. -/
def extract (source : ⊢ Prob 𝔹) : Except String (Extraction source) :=
  match Program.recognize source with
  | some program => .ok ⟨program⟩
  | none => .error "circuit extraction supports Boolean returns, fixed independent flip draws, Boolean lets, and pure Boolean branches"

def Extraction.compiled {source : ⊢ Prob 𝔹} (extraction : Extraction source) :=
  extraction.program.compile (Builder.empty extraction.program.variables)
    (Bindings.empty _) 0 (by omega)

/-- The request transports exact source literals beside the emitted circuit. -/
def Extraction.request {source : ⊢ Prob 𝔹} (extraction : Extraction source) : Request :=
  let compiled := extraction.compiled
  ⟨compiled.builder.circuit compiled.root, fun index => extraction.program.parameters[index.val]'index.isLt⟩

/-- No certificate producer needs to repair an extracted circuit. -/
@[trust_claim] theorem Extraction.valid {source : ⊢ Prob 𝔹} (extraction : Extraction source) :
    extraction.request.source.Valid :=
  extraction.compiled.builder.circuit_valid extraction.compiled.root

/-- Gate evaluation agrees with source evaluation for every input assignment. -/
@[trust_claim] theorem Extraction.eval_correct {source : ⊢ Prob 𝔹} (extraction : Extraction source)
    (assignment : Nat → Bool) :
    extraction.request.source.eval assignment = extraction.program.run 0 () assignment := by
  rw [Extraction.request, Builder.circuit_eval]
  exact extraction.compiled.correct assignment () (fun boundVar => nomatch boundVar)

private theorem Extraction.parameters_match {source : ⊢ Prob 𝔹}
    (extraction : Extraction source) :
    extraction.program.ParametersMatch extraction.request.probabilities 0 := by
  intro index
  simp only [Nat.zero_add, Request.probabilities]
  have bound : index.val < extraction.request.source.variables := index.isLt
  rw [dite_eq_left bound]
  rfl

/-- The emitted circuit has the exact finite law of the admitted source syntax. -/
@[trust_claim] theorem Extraction.law_correct {source : ⊢ Prob 𝔹} (extraction : Extraction source) :
    extraction.request.source.law extraction.request.probabilities ≈ₘ
      extraction.program.measure () := by
  intro payoff
  rw [Circuit.law, FiniteMeasure.integral_map]
  calc
    _ = (assignmentLaw extraction.request.probabilities extraction.program.variables 0
        (fun _ => false)).integral
        (fun assignment => payoff (extraction.program.run 0 () assignment)) := by
      apply FiniteMeasure.integral_congr
      intro assignment
      rw [extraction.eval_correct]
    _ = _ := extraction.program.run_integral extraction.request.probabilities 0
      extraction.parameters_match () (fun _ => false) payoff

/-- The law theorem targets the rational table the term evaluator computes for
the original source. -/
@[trust_claim] theorem Extraction.source_correct {source : ⊢ Prob 𝔹} (extraction : Extraction source)
    {measure : FiniteMeasure Bool} (out : Finite.RationalOut source () measure) :
    extraction.request.source.law extraction.request.probabilities ≈ₘ measure := by
  have same := Finite.RationalOut.functional (extraction.program.out ()) out
  rw [← same]
  exact extraction.law_correct

/-- Checked backend evidence authorizes a law for the original Church source. -/
@[trust_claim] theorem Extraction.produced_law {source : ⊢ Prob 𝔹} (extraction : Extraction source)
    (result : Exact extraction.request) {measure : FiniteMeasure Bool}
    (out : Finite.RationalOut source () measure) : result.law ≈ₘ measure :=
  result.law_correct.trans (extraction.source_correct out)

/-- The backend's exact rational is the selected Church source's true-event probability. -/
@[trust_claim] theorem Extraction.produced_probability {source : ⊢ Prob 𝔹}
    (extraction : Extraction source) (result : Exact extraction.request)
    {measure : FiniteMeasure Bool} (out : Finite.RationalOut source () measure) :
    result.probability = measure.mass true :=
  result.probability_correct.trans ((extraction.source_correct out).mass_eq true)

end RePPL.Inference.Ch
