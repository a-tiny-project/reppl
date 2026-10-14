import RePPL.Ag.Weighted.Finite
import RePPL.Examples.Context
import RePPL.Ag.Derive
import RePPL.Ch.Surface
import Trust.Claim

/-! Two ordered observations A,B. False denotes name A and true denotes name B.
A shared entity has one fair name prior. Separate entities have one each.
Each observation independently flips its entity's name with probability 1/4. -/

set_option autoImplicit false

namespace RePPL.Examples.Hospital

open Ch Ag Problib.Probability

def fair : IntervalLiteral := ⟨⟨1 / 2, by decide +kernel⟩, by decide +kernel⟩

def typo : NNRat := ⟨1 / 4, by decide +kernel⟩
def correct : NNRat := ⟨3 / 4, by decide +kernel⟩

def likelihood (observed name : Bool) : NNRat := if observed == name then correct else typo

/-- A fair draw: a uniform draw below one half. -/
ch def prior : Prob 𝔹 := do
  let draw ← uniform
  return draw < fair

/-- A shared name is drawn once, then scored against both observations. -/
ch def sharedNames : Measure (𝔹 × 𝔹) := do
  let name ← prior
  score (if name then likelihood false true else likelihood false false)
  score (if name then likelihood true true else likelihood true false)
  return (name, name)

/-- Distinct entities contribute distinct priors and observation likelihoods. -/
ch def separateNames : Measure (𝔹 × 𝔹) := do
  let first ← prior
  let second ← prior
  score (if first then likelihood false true else likelihood false false)
  score (if second then likelihood true true else likelihood true false)
  return (first, second)

def names (shared : Bool) : ⊢ Measure (𝔹 × 𝔹) :=
  if shared then sharedNames else separateNames

/-- Keep the outer context and the full inner latent result. -/
ch def sourceContinuation (shared : 𝔹) ⊢ Measure (𝔹 × (𝔹 × 𝔹)) := do
  let latent ← (match (if shared then (inl true : 𝔹 ⊕ 𝔹) else inr false) with
    | inl _true => names true
    | inr _false => names false)
  return (shared, latent)

ch def model : Measure (𝔹 × (𝔹 × 𝔹)) := do
  let shared ← prior
  sourceContinuation

def table (shared : Bool) : FiniteTable (names shared) := by
  cases shared <;> derive

/-- The conditional's exact table, drawn by its cut decoder and weighed by its
mass. -/
def exactTable (context : Bool) : ExactTable (names context) :=
  (reflectExact (names context)).toOption.get (by cases context <;> decide +kernel)

def sampler (context : Bool) : Weighted.ExactSampler (names context) :=
  (Weighted.exactSampler? (.product .bool .bool) (exactTable context)).toOption.get
    (by cases context <;> decide +kernel)

noncomputable def sourceInterpretation (context : Bool) :
    Semantics.Interpretation Semantics.FirstOrderContext.nil (.product .bool .bool) (names context) := by
  cases context <;> exact Semantics.Interpretation.ofBuildable _ _ _ (by decide +kernel)

noncomputable def decoderInterpretation (context : Bool) :
    Semantics.Interpretation Semantics.FirstOrderContext.nil (.product .bool .bool) (sampler context).code := by
  cases context <;> exact Semantics.Interpretation.ofBuildable _ _ _ (by decide +kernel)

noncomputable def innerInterpretation (context : Bool) :=
  (sampler context).interpretation (.product .bool .bool) (decoderInterpretation context)

/-- Proper weighting follows from the original source table and shared row
producer. -/
@[trust_claim] theorem inner_properlyWeighted (context : Bool) :
    Problib.Inference.ProperlyWeighted ((sourceInterpretation context).meaning.kernel ())
      ((innerInterpretation context).meaning.kernel ()) :=
  (sampler context).properlyWeighted (.product .bool .bool) (decoderInterpretation context)
    (Finite.sound (sourceInterpretation context) (sampler context).out)

/-- The ordinary answer retains the exact source alongside executable delivery. -/
def innerAnswer (context : Bool) :=
  Weighted.finiteAnswer (names context) (sampler context) (.product .bool .bool)
    ⟨sourceInterpretation context⟩ ⟨decoderInterpretation context⟩

def innerInference (context : Bool) : ⊢ Prob ((𝔹 × 𝔹) × ℝ≥0) :=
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
def nextInference : [𝔹] ⊢ Prob ((𝔹 × (𝔹 × 𝔹)) × ℝ≥0) :=
  Weighted.weightedMap (Context.select (innerInference true) (innerInference false))
    (Context.retain (.product .bool .bool)).value

/-- One library bind composes the prior draw and exact finite conditional. -/
def inference : ⊢ Prob ((𝔹 × (𝔹 × 𝔹)) × ℝ≥0) :=
  Weighted.weightedBind priorInference nextInference

noncomputable def priorInterpretation :
    Semantics.Interpretation Semantics.FirstOrderContext.nil .bool prior :=
  Semantics.Interpretation.ofBuildable _ _ _

noncomputable def selectedSourceInterpretation :=
  Context.selectInterpretation (.product .bool .bool) (sourceInterpretation true) (sourceInterpretation false)

noncomputable def selectedInferenceInterpretation :=
  Context.selectInterpretation (.product (.product .bool .bool) .nnreal)
    (innerInterpretation true) (innerInterpretation false)

noncomputable def continuationInterpretation :
    Semantics.Interpretation Context.environment (.product .bool (.product .bool .bool)) sourceContinuation :=
  selectedSourceInterpretation.bind
    (Semantics.Interpretation.ret (Context.retain (.product .bool .bool)).value
      (Context.retain (.product .bool .bool)).evidence.measurable)

noncomputable def nextInterpretation :=
  Weighted.weightedMapInterpretation Context.environment (.product .bool .bool) (.product .bool (.product .bool .bool))
    selectedInferenceInterpretation (Context.retain (.product .bool .bool))

/-- Context retention is a pure map of the properly weighted child. -/
@[trust_claim] theorem next_properlyWeighted (context : Bool) :
    Problib.Inference.ProperlyWeighted (continuationInterpretation.meaning.kernel (context, ()))
      (nextInterpretation.meaning.kernel (context, ())) := by
  apply Weighted.weightedMap_properlyWeighted Context.environment (.product .bool .bool) (.product .bool (.product .bool .bool))
    selectedSourceInterpretation selectedInferenceInterpretation (Context.retain (.product .bool .bool))
  simp only [selectedSourceInterpretation, selectedInferenceInterpretation, Context.select_apply]
  cases context <;> exact inner_properlyWeighted _

noncomputable def modelInterpretation :
    Semantics.Interpretation Semantics.FirstOrderContext.nil (.product .bool (.product .bool .bool)) model :=
  priorInterpretation.bind continuationInterpretation

noncomputable def inferenceInterpretation :
    Semantics.Interpretation Semantics.FirstOrderContext.nil (.product (.product .bool (.product .bool .bool)) .nnreal) inference :=
  Weighted.weightedBindInterpretation Semantics.FirstOrderContext.nil .bool (.product .bool (.product .bool .bool))
    (priorSampler.interpretation .bool priorDecoder) nextInterpretation

/-- Final correctness follows by composing child guarantees for the actual code. -/
@[trust_claim] theorem inference_properlyWeighted :
    Problib.Inference.ProperlyWeighted (modelInterpretation.meaning.kernel ())
      (inferenceInterpretation.meaning.kernel ()) :=
  Weighted.weightedBind_properlyWeighted Semantics.FirstOrderContext.nil .bool (.product .bool (.product .bool .bool))
    priorInterpretation continuationInterpretation
    (priorSampler.interpretation .bool priorDecoder) nextInterpretation ()
    (priorSampler.properlyWeighted .bool priorDecoder
      (Finite.sound priorInterpretation priorSampler.out)) next_properlyWeighted

/-- Independent exact execution of the delivered program, used only as an oracle. -/
def output : FiniteTable inference := by derive

def sourceTable : FiniteTable model := by derive

def isShared (database : Bool × (Bool × Bool)) : Finite.NNTerm :=
  if database.1 then Finite.NNTerm.one else Finite.NNTerm.zero

def evidence : Finite.NNTerm := sourceTable.val.total

def posterior : Finite.Term := (Finite.NNTerm.div (sourceTable.val.integral isShared) evidence).val

/-- Integrate the weights returned by the executed inference program. -/
def weightedEvidence : Finite.NNTerm := output.val.integral Prod.snd

def weightedEventMass : Finite.NNTerm :=
  output.val.integral (fun draw => Finite.NNTerm.mul draw.2 (isShared draw.1))

def inferredPosterior : Finite.Term :=
  (Finite.NNTerm.div weightedEventMass weightedEvidence).val

@[trust_claim] theorem weighted_evidence : weightedEvidence = evidence := by decide +kernel

@[trust_claim] theorem weighted_event_mass : weightedEventMass = sourceTable.val.integral isShared := by
  decide +kernel

@[trust_claim] theorem posterior_agrees : inferredPosterior = posterior := by decide +kernel

@[trust_claim] theorem likelihoods : (table true).val.total.val = .rat (3 / 16) ∧
    (table false).val.total.val = .rat (1 / 4) := by decide +kernel

@[trust_claim] theorem evidence_value : evidence.val = .rat (7 / 32) := by decide +kernel

@[trust_claim] theorem posterior_value : posterior = .rat (3 / 7) := by decide +kernel

/-- Redrawing the entity name per row erases the sharing distinction. -/
ch def redrawnNames : Measure (𝔹 × (𝔹 × 𝔹)) := do
  let shared ← prior
  let cleanNames ← separateNames
  return (shared, cleanNames)

def redrawnTable : FiniteTable redrawnNames := by derive

def redrawnPosterior : Finite.Term :=
  (Finite.NNTerm.div (redrawnTable.val.integral isShared) redrawnTable.val.total).val

theorem redrawn_value : redrawnPosterior = .rat (1 / 2) := by decide +kernel

@[trust_claim] theorem redrawing_changes_target : posterior ≠ redrawnPosterior := by decide +kernel

end RePPL.Examples.Hospital
