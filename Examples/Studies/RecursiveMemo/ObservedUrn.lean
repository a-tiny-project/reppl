module

public import Examples.Studies.RecursiveMemo.UrnPriorLaw
public import Examples.Studies.RecursiveMemo.UrnFactor
public import Examples.Studies.RecursiveMemo.UrnAnswers
public import Examples.Studies.RecursiveMemo.UrnEvidence

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.ObservedUrn

open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Exact.Requests RePPL.Inference.Weighted.Request
open Probability

def sourceDraw : Code UrnCollapse.ModelCtx .prob (.list (.real .all)) :=
  UrnPath.orderedPath.rename UrnCollapse.priorScope

def priorDraw : Code UrnCollapse.ModelCtx .prob (.list (.real .all)) :=
  UrnCollapse.prior.rename UrnCollapse.priorScope

def model : Code UrnCollapse.ModelCtx .sfin (.list (.real .all)) :=
  ch% do
    let values ← sourceDraw
    UrnCollapse.observationContinuation

theorem sourceDraw_safe : Safe sourceDraw Measure.Set.univ :=
  Safe.rename UrnPath.orderedPath UrnCollapse.priorScope UrnPath.orderedMeaning.safe

theorem priorDraw_safe : Safe priorDraw Measure.Set.univ :=
  Safe.rename UrnCollapse.prior UrnCollapse.priorScope UrnCollapse.priorMeaning.safe

theorem draw_meaning : Safe.Meaning.meaning priorDraw priorDraw_safe =
    Safe.Meaning.meaning sourceDraw sourceDraw_safe := by
  erw [Safe.Meaning.rename UrnCollapse.prior UrnCollapse.priorMeaning.safe UrnCollapse.priorScope,
    Safe.Meaning.rename UrnPath.orderedPath UrnPath.orderedMeaning.safe UrnCollapse.priorScope,
    UrnCollapse.ordered_meaning]

theorem source_factored : LawRefines model UrnCollapse.factored :=
  bind_source_lawRefines UrnCollapse.observationContinuation
    (LawRefines.of_meaning_eq sourceDraw_safe priorDraw_safe draw_meaning)

theorem factored_source : LawRefines UrnCollapse.factored model :=
  bind_source_lawRefines UrnCollapse.observationContinuation
    (LawRefines.of_meaning_eq priorDraw_safe sourceDraw_safe draw_meaning.symm)

theorem model_refines : LawRefines model UrnCollapse.model :=
  source_factored.trans UrnCollapse.model_refines

theorem target_refines : LawRefines UrnCollapse.model model :=
  UrnCollapse.factored_refines.trans factored_source

theorem model_safe : Safe model Measure.Set.univ :=
  (target_refines Measure.Set.univ UrnCollapse.collapsed.sourceSafe).choose

def collapsed : Collapsed model :=
  Inference.Core.Answer.ofLawRefines model_refines model_safe UrnCollapse.collapsed

theorem model_law (input : (environment _).Carrier) :
    RePPL.Inference.Marginal.law model collapsed.sourceSafe input =
      RePPL.Inference.Marginal.law collapsed.program collapsed.programSafe input :=
  collapsed.law input

def evidence : Mass model :=
  Inference.Core.Answer.ofLawRefines model_refines model_safe UrnCollapse.evidence

def sampler : WeightedSampler model :=
  Inference.Core.Answer.ofLawRefines model_refines model_safe UrnCollapse.sampler

end Examples.Studies.RecursiveMemo.ObservedUrn
