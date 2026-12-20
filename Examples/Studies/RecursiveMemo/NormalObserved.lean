module

public import Examples.Studies.RecursiveMemo.Normal
public import Examples.Studies.RecursiveMemo.NormalCollapse
meta import RePPL.Meta.Kernel

@[expose] public noncomputable section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.NormalObserved

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Exact.Requests RePPL.Inference.Weighted.Request
open RePPL.Inference.Marginal.Distributions.GaussianVector
open RePPL.Distributions.GaussianVector.Update (ObservationTy)
open Probability

abbrev Context : Ctx := [Ty.list ObservationTy, Ty.list .unit, Normal.Parameter]

def sourceDraw : Code Context .prob (.list Normal.RealTy) :=
  Normal.orderedPath.weaken (.list ObservationTy)

def networkDraw : Code Context .prob (.list Normal.RealTy) :=
  Normal.networkPath.weaken (.list ObservationTy)

ch def continuation (parameters : ℝ × ℝ>0) (shape : List Unit)
    (observations : List ObservationTy) (nodes : List ℝ) ⊢ Measure (List ℝ) := do
  for seen in observations do
    score (rowLikelihood seen nodes)
  return nodes

ch def model (parameters : ℝ × ℝ>0) (shape : List Unit)
    (observations : List ObservationTy) ⊢ Measure (List ℝ) := do
  let nodes ← Normal.orderedPath parameters shape
  for seen in observations do
    score (rowLikelihood seen nodes)
  return nodes

theorem model_eq : model = .bind sourceDraw continuation := by kernel_rfl

theorem network_eq : NormalCollapse.model = .bind networkDraw continuation := by kernel_rfl

theorem sourceDraw_safe : Safe sourceDraw Measure.Set.univ :=
  Safe.rename Normal.orderedPath (Renaming.weaken (.list ObservationTy)) Normal.orderedMeaning.safe

theorem networkDraw_safe : Safe networkDraw Measure.Set.univ :=
  Safe.rename Normal.networkPath (Renaming.weaken (.list ObservationTy)) Normal.networkMeaning.safe

theorem draw_meaning : Safe.Meaning.meaning networkDraw networkDraw_safe =
    Safe.Meaning.meaning sourceDraw sourceDraw_safe := by
  erw [Safe.Meaning.rename Normal.networkPath Normal.networkMeaning.safe
    (Renaming.weaken (.list ObservationTy)),
    Safe.Meaning.rename Normal.orderedPath Normal.orderedMeaning.safe
      (Renaming.weaken (.list ObservationTy)), Normal.ordered_meaning]

theorem model_refines : LawRefines model NormalCollapse.model := by
  rw [model_eq, network_eq]
  exact bind_source_lawRefines continuation
    (LawRefines.of_meaning_eq sourceDraw_safe networkDraw_safe draw_meaning)

theorem network_refines : LawRefines NormalCollapse.model model := by
  rw [model_eq, network_eq]
  exact bind_source_lawRefines continuation
    (LawRefines.of_meaning_eq networkDraw_safe sourceDraw_safe draw_meaning.symm)

theorem model_safe : Safe model Measure.Set.univ :=
  (network_refines Measure.Set.univ NormalCollapse.collapsed.sourceSafe).choose

def collapsed : Collapsed model :=
  Inference.Core.Answer.ofLawRefines model_refines model_safe NormalCollapse.collapsed

theorem one_cell : collapsed.after.latents = [.list (.real .all)] := rfl

theorem cell_family : (collapsed.after.cells.get .head).family = networkCell.toDrawFamily := rfl

theorem model_law (input : (environment _).Carrier) :
    RePPL.Inference.Marginal.law model collapsed.sourceSafe input =
      RePPL.Inference.Marginal.law collapsed.program collapsed.programSafe input :=
  collapsed.law input

def evidence : Mass model :=
  Inference.Core.Answer.ofLawRefines model_refines model_safe NormalCollapse.evidence

def sampler : WeightedSampler model :=
  Inference.Core.Answer.ofLawRefines model_refines model_safe NormalCollapse.sampler

end Examples.Studies.RecursiveMemo.NormalObserved
