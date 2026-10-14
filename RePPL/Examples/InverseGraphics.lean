import RePPL.Ag.Weighted.Finite
import RePPL.Examples.Context
import RePPL.Ag.Derive
import RePPL.Ch.Surface
import Trust.Claim

/-! A finite ownership companion to the free-matter model. Geometry and owner
are Boolean alternatives, and the declared observation potentials are (1,1)
and (1,3). These potentials do not implement a first-return renderer. -/

set_option autoImplicit false

namespace RePPL.Examples.InverseGraphics

open Ch Ag Problib.Probability

def fair : IntervalLiteral := ⟨⟨1 / 2, by decide +kernel⟩, by decide +kernel⟩

def two : NNRat := ⟨2, by decide +kernel⟩

/-- Unnormalized ownership potentials at each fixed geometry. -/
def potential (geometry owner : Bool) : NNRat :=
  if geometry && owner then ⟨3, by decide +kernel⟩ else 1

/-- Literal observation scores for the supported external Boolean fragment. -/
def scoreWeight (geometry owner : Bool) : NNRat := two * potential geometry owner

/-- A fair draw: a uniform draw below one half. -/
ch def prior : Prob 𝔹 := do
  let draw ← uniform
  return draw < fair

section Ownership

variable (geometry : Bool)

/-- A fair draw followed by twice the potential gives the declared block weights. -/
ch def ownership : Measure 𝔹 := do
  let owner ← prior
  score (if owner then scoreWeight geometry true else scoreWeight geometry false)
  return owner

end Ownership

/-- Keep the outer context and the full inner latent result. -/
ch def sourceContinuation (geometry : 𝔹) ⊢ Measure (𝔹 × 𝔹) := do
  let latent ← (match (if geometry then (inl true : 𝔹 ⊕ 𝔹) else inr false) with
    | inl _true => ownership true
    | inr _false => ownership false)
  return (geometry, latent)

ch def model : Measure (𝔹 × 𝔹) := do
  let geometry ← prior
  sourceContinuation

def table (geometry : Bool) : FiniteTable (ownership geometry) := by derive

/-- The conditional's exact table, drawn by its cut decoder and weighed by its
mass. -/
def exactTable (context : Bool) : ExactTable (ownership context) :=
  (reflectExact (ownership context)).toOption.get (by cases context <;> decide +kernel)

def sampler (context : Bool) : Weighted.ExactSampler (ownership context) :=
  (Weighted.exactSampler? .bool (exactTable context)).toOption.get
    (by cases context <;> decide +kernel)

noncomputable def sourceInterpretation (context : Bool) :
    Semantics.Interpretation Semantics.FirstOrderContext.nil .bool (ownership context) := by
  cases context <;> exact Semantics.Interpretation.ofBuildable _ _ _ (by decide +kernel)

noncomputable def decoderInterpretation (context : Bool) :
    Semantics.Interpretation Semantics.FirstOrderContext.nil .bool (sampler context).code := by
  cases context <;> exact Semantics.Interpretation.ofBuildable _ _ _ (by decide +kernel)

noncomputable def innerInterpretation (context : Bool) :=
  (sampler context).interpretation .bool (decoderInterpretation context)

/-- Proper weighting follows from the original source table and shared row
producer. -/
@[trust_claim] theorem inner_properlyWeighted (context : Bool) :
    Problib.Inference.ProperlyWeighted ((sourceInterpretation context).meaning.kernel ())
      ((innerInterpretation context).meaning.kernel ()) :=
  (sampler context).properlyWeighted .bool (decoderInterpretation context)
    (Finite.sound (sourceInterpretation context) (sampler context).out)

/-- The ordinary answer retains the exact source alongside executable delivery. -/
def innerAnswer (context : Bool) :=
  Weighted.finiteAnswer (ownership context) (sampler context) .bool
    ⟨sourceInterpretation context⟩ ⟨decoderInterpretation context⟩

def innerInference (context : Bool) : ⊢ Prob (𝔹 × ℝ≥0) :=
  (innerAnswer context).exhibit

/-- Prior sampling has unit correction because the proposal equals the prior. -/
def priorSampler : Weighted.ExactSampler prior :=
  (Weighted.exactSampler? .bool ((reflectExact prior).toOption.get (by decide +kernel))).toOption.get
    (by decide +kernel)

def priorInference : ⊢ Prob (𝔹 × ℝ≥0) := priorSampler.weightedCode

noncomputable def priorDecoder :
    Semantics.Interpretation Semantics.FirstOrderContext.nil .bool priorSampler.code :=
  Semantics.Interpretation.ofBuildable _ _ _ (by decide +kernel)

/-- Keep the context and all latent values, leaving the inner weight intact. -/
def nextInference : [𝔹] ⊢ Prob ((𝔹 × 𝔹) × ℝ≥0) :=
  Weighted.weightedMap (Context.select (innerInference true) (innerInference false))
    (Context.retain .bool).value

/-- One library bind composes the prior draw and exact finite conditional. -/
def inference : ⊢ Prob ((𝔹 × 𝔹) × ℝ≥0) :=
  Weighted.weightedBind priorInference nextInference

noncomputable def priorInterpretation :
    Semantics.Interpretation Semantics.FirstOrderContext.nil .bool prior :=
  Semantics.Interpretation.ofBuildable _ _ _

noncomputable def selectedSourceInterpretation :=
  Context.selectInterpretation .bool (sourceInterpretation true) (sourceInterpretation false)

noncomputable def selectedInferenceInterpretation :=
  Context.selectInterpretation (.product .bool .nnreal)
    (innerInterpretation true) (innerInterpretation false)

noncomputable def continuationInterpretation :
    Semantics.Interpretation Context.environment (.product .bool .bool) sourceContinuation :=
  selectedSourceInterpretation.bind
    (Semantics.Interpretation.ret (Context.retain .bool).value
      (Context.retain .bool).evidence.measurable)

noncomputable def nextInterpretation :=
  Weighted.weightedMapInterpretation Context.environment .bool (.product .bool .bool)
    selectedInferenceInterpretation (Context.retain .bool)

/-- Context retention is a pure map of the properly weighted child. -/
@[trust_claim] theorem next_properlyWeighted (context : Bool) :
    Problib.Inference.ProperlyWeighted (continuationInterpretation.meaning.kernel (context, ()))
      (nextInterpretation.meaning.kernel (context, ())) := by
  apply Weighted.weightedMap_properlyWeighted Context.environment .bool (.product .bool .bool)
    selectedSourceInterpretation selectedInferenceInterpretation (Context.retain .bool)
  simp only [selectedSourceInterpretation, selectedInferenceInterpretation, Context.select_apply]
  cases context <;> exact inner_properlyWeighted _

noncomputable def modelInterpretation :
    Semantics.Interpretation Semantics.FirstOrderContext.nil (.product .bool .bool) model :=
  priorInterpretation.bind continuationInterpretation

noncomputable def inferenceInterpretation :
    Semantics.Interpretation Semantics.FirstOrderContext.nil (.product (.product .bool .bool) .nnreal) inference :=
  Weighted.weightedBindInterpretation Semantics.FirstOrderContext.nil .bool (.product .bool .bool)
    (priorSampler.interpretation .bool priorDecoder) nextInterpretation

/-- Final correctness follows by composing child guarantees for the actual code. -/
@[trust_claim] theorem inference_properlyWeighted :
    Problib.Inference.ProperlyWeighted (modelInterpretation.meaning.kernel ())
      (inferenceInterpretation.meaning.kernel ()) :=
  Weighted.weightedBind_properlyWeighted Semantics.FirstOrderContext.nil .bool (.product .bool .bool)
    priorInterpretation continuationInterpretation
    (priorSampler.interpretation .bool priorDecoder) nextInterpretation ()
    (priorSampler.properlyWeighted .bool priorDecoder
      (Finite.sound priorInterpretation priorSampler.out)) next_properlyWeighted

/-- Independent exact execution of the delivered program, used only as an oracle. -/
def output : FiniteTable inference := by derive

def sourceTable : FiniteTable model := by derive

def secondGeometry (scene : Bool × Bool) : Finite.NNTerm :=
  if scene.1 then Finite.NNTerm.one else Finite.NNTerm.zero

def evidence : Finite.NNTerm := sourceTable.val.total

def posterior : Finite.Term :=
  (Finite.NNTerm.div (sourceTable.val.integral secondGeometry) evidence).val

/-- Integrate the weights returned by the executed inference program. -/
def weightedEvidence : Finite.NNTerm := output.val.integral Prod.snd

def weightedEventMass : Finite.NNTerm :=
  output.val.integral (fun draw => Finite.NNTerm.mul draw.2 (secondGeometry draw.1))

def inferredPosterior : Finite.Term :=
  (Finite.NNTerm.div weightedEventMass weightedEvidence).val

@[trust_claim] theorem weighted_evidence : weightedEvidence = evidence := by decide +kernel

@[trust_claim] theorem weighted_event_mass : weightedEventMass = sourceTable.val.integral secondGeometry := by
  decide +kernel

@[trust_claim] theorem posterior_agrees : inferredPosterior = posterior := by decide +kernel

@[trust_claim] theorem normalizers : (table false).val.total.val = .rat 2 ∧ (table true).val.total.val = .rat 4 := by
  decide +kernel

@[trust_claim] theorem posterior_value : posterior = .rat (2 / 3) := by decide +kernel

/-- Dropping each conditional's normalizer leaves only the fair geometry prior. -/
ch def droppedNormalizer : Prob (𝔹 × 𝔹) := do
  let geometry ← prior
  let owner ← (match (if geometry then (inl true : 𝔹 ⊕ 𝔹) else inr false) with
    | inl _true => normalize (ownership true)
    | inr _false => normalize (ownership false))
  return (geometry, owner)

def droppedTable : FiniteTable droppedNormalizer := by derive

def droppedPosterior : Finite.Term := (droppedTable.val.integral secondGeometry).val

theorem dropped_value : droppedPosterior = .rat (1 / 2) := by decide +kernel

@[trust_claim] theorem dropping_normalizer_changes_target : posterior ≠ droppedPosterior := by decide +kernel

end RePPL.Examples.InverseGraphics
