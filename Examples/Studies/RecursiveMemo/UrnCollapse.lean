module

public import RePPL.Inference.Marginal.Normal
public import RePPL.Inference.Marginal.Frame.Table.Script
public import RePPL.Inference.Marginal.Frame.State
public import RePPL.Inference.Marginal.Collapsed
public import RePPL.Distributions.Functions.List
public import Examples.Studies.RecursiveMemo.UrnPrior

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.RecursiveMemo.UrnCollapse

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Rewrite
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.Leaves RePPL.Inference.Marginal.Frame.Absorb
open RePPL.Inference.Marginal.Frame.CallFacts RePPL.Inference.Marginal.Frame.Loop
open RePPL.Inference.Marginal.Frame.Table RePPL.Inference.Marginal.Frame.State
open RePPL.Inference.Marginal.Distributions.Normal
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)
open RePPL.Inference.Marginal.Normal (itemWeight_scores)
open RePPL.Inference.Marginal.Linear (LinearAt)
open RePPL.Distributions.PitmanYor
open RePPL.Inference.Marginal.Distributions.Normal.Weight (itemWeight)
open RePPL.Distributions.Functions.List (zipAlongFn)

local instance : DecidableEq (space .nat).Carrier := inferInstanceAs (DecidableEq Nat)

ch def observe (variance : ℝ>0) (observations : List ℝ) (values : List ℝ) ⊢ Measure (List ℝ) := do
  for seen in zipAlongFn values observations do
    score (itemWeight seen.2 seen.1 variance)
  return values

abbrev ModelCtx : Ctx := [.list (.real .all), .real .positive, .real .positive]
abbrev TailCtx : Ctx := .list .nat :: MeanTy :: ModelCtx
abbrev PairReal : Ty := .product (.real .all) (.real .all)
abbrev PairLabel : Ty := .product .nat (.real .all)

def priorScope : Renaming PriorCtx ModelCtx
  | _, .head => .head
  | _, .tail .head => .tail (.tail .head)

def tailScope : Renaming (.list .nat :: MeanTy :: PriorCtx) TailCtx :=
  Renaming.lift (Renaming.lift priorScope)

def labelRows : Val TailCtx (.list PairLabel) :=
  ch% observations, _, labels ⊢ zipAlongFn labels observations

def labelStep : Code (PairLabel :: .unit :: TailCtx) .sfin .unit :=
  ch% α, variance, observations, means, labels, state, seen ⊢ do
    score (itemWeight seen.2 (means seen.1) variance)
    lift (pure ())

def start : Code TailCtx .sfin .unit := ch% lift (pure ())
def tailPath : Val TailCtx (.list (.real .all)) := pathValue.rename tailScope

def labelTail : Code TailCtx .sfin (.list (.real .all)) :=
  ch% variance, _, means, _ ⊢ do
    for seen in labelRows do
      score (itemWeight seen.2 (means seen.1) variance)
    return tailPath

def model : Code ModelCtx .sfin (.list (.real .all)) :=
  ch% do
    let means ← meansDraw.rename priorScope
    let labels ← seatingDraw.rename (Renaming.lift priorScope)
    labelTail

def modelMeans : Code ModelCtx .prob MeanTy :=
  ch% α, variance, observations ⊢ mem (label : ℕ) ↦ gaussian (0, 1)

theorem modelMeans_eq : meansDraw.rename priorScope = modelMeans := by
  unfold meansDraw modelMeans
  simp only [phrase_walk, Phrase.call_eq_subst, Phrase.rename_subst]
  apply congrArg (Code.mem .nat)
  apply congrArg (fun σ : Substitution [Distributions.Normal.Polar.Proposal.parameterType]
    (.nat :: ModelCtx) => gaussian.subst σ)
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact nomatch boundVar

def modelSeating : Code (MeanTy :: ModelCtx) .prob (.list .nat) :=
  ch% α, variance, observations, means ⊢ seating α observations

theorem modelSeating_eq : seatingDraw.rename (Renaming.lift priorScope) = modelSeating := by
  unfold seatingDraw modelSeating Phrase.weaken
  rw [Phrase.rename_comp, ← Phrase.subst_ofRenaming]
  apply congrArg (fun σ : Substitution PriorCtx (MeanTy :: ModelCtx) => seating.subst σ)
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar => exact nomatch boundVar

noncomputable def collapsed : Collapsed model := by
  apply Collapsed.presented (presentation := .bind modelMeans (.bind modelSeating labelTail))
  · exact ⟨by unfold model; rw [modelMeans_eq, modelSeating_eq]⟩
  unfold modelMeans modelSeating labelTail labelRows tailPath
  apply Collapsed.mk
  defer_mem varianceCell
  pass
  fold_state by
    absorb_entry varianceCell using varianceCell_absorbs
      scoring itemWeight_scores rfl rfl LinearAt.one
  readback

theorem model_law (input : (environment _).Carrier) :
    RePPL.Inference.Marginal.law model collapsed.sourceSafe input =
      RePPL.Inference.Marginal.law collapsed.program collapsed.programSafe input :=
  collapsed.law input

end Examples.Studies.RecursiveMemo.UrnCollapse
