module

public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Inference.Marginal.Frame.Table
public import RePPL.Inference.Marginal.Distributions.DirichletCategorical

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.DirichletCategorical.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability
open RePPL.Inference.Marginal RePPL.Inference.Marginal.Frame
open RePPL.Inference.Marginal.Frame.CallFacts
open RePPL.Distributions.Dirichlet
open RePPL.Distributions.Dirichlet.Code (Weights)

variable {Γ Δ : Ctx} {dimension : Nat}

/-- Delay a Dirichlet draw by storing its concentration vector in a cell.
The frame must translate the vector into the residual context, and the vector
must be safe in both contexts. -/
theorem weightsDraw_draws {b : Frame Δ Γ} {prior : Val Γ (Weights dimension)} {prior' : Val Δ (Weights dimension)}
    (reads : b.translate prior = some prior')
    (priorSafe : Safe prior Measure.Set.univ := by safe)
    (priorSafe' : Safe prior' Measure.Set.univ := by safe) :
    DrawsAs b (weightsDraw.subst (Call.call₁ prior)) (weightsCell dimension).toDrawFamily prior' (.var .head) :=
  draws_call₁ (D := (weightsCell dimension).toDrawFamily) reads priorSafe priorSafe'

/-- Recognize a score at the observed category as the corresponding component
of the weight vector. This likelihood uses the component directly, even when
the weights do not sum to one. -/
theorem categoryLikelihood_scores {b : Frame Δ Γ} {category : Val Γ (Category dimension)}
    {weights : Val Γ (Weights dimension)} {category' : Val Δ (Category dimension)}
    (reads : b.translate category = some category')
    (weightsSafe : Safe weights Measure.Set.univ := by safe)
    (categorySafe : Safe category Measure.Set.univ := by safe)
    (categorySafe' : Safe category' Measure.Set.univ := by safe) :
    ScoresAt b (categoryLikelihood.subst (Call.call₂ category weights)) (weights.subst b.reads.subst)
      (weightsCell dimension).likelihood (category'.rename (Append.inBack b.latents)) :=
  scores_call₂ (weightsCell dimension) reads weightsSafe categorySafe categorySafe'

/-- The sampler at a phrase is the family's draw called at that phrase. -/
theorem weightsDraw_call (alpha : Val Γ (Weights dimension)) :
    (weightsDraw (dimension := dimension)).subst (Call.call₁ alpha) = RePPL.Distributions.Dirichlet.Code.code dimension alpha :=
  Law.code_subst _ _

/-- A renaming that reads the concentration reads the sampler there. -/
theorem code_reads {reading : PartialRenaming Γ Δ} {alpha : Val Γ (Weights dimension)}
    {alpha' : Val Δ (Weights dimension)}
    (reads : PartialRenaming.renameOption alpha reading = some alpha') :
    PartialRenaming.renameOption (RePPL.Distributions.Dirichlet.Code.code dimension alpha) reading =
      some (RePPL.Distributions.Dirichlet.Code.code dimension alpha') := by
  rw [← weightsDraw_call, ← weightsDraw_call]
  exact Call.ignores_args _ (.cons reads .nil)

/-- A Dirichlet draw at a concentration the frame reads draws the family's cell
at that reading. -/
theorem weightsDraws {b : Frame Δ Γ} {alpha : Val Γ (Weights dimension)}
    {alpha' : Val Δ (Weights dimension)} (reads : b.translate alpha = some alpha')
    (safe : Safe alpha Measure.Set.univ := by safe)
    (safe' : Safe alpha' Measure.Set.univ := by safe) :
    DrawsAs b (RePPL.Distributions.Dirichlet.Code.code dimension alpha) (weightsCell dimension).toDrawFamily alpha' (.var .head) :=
  weightsDraw_call alpha ▸ weightsDraw_draws reads safe safe'

section Tables

open RePPL.Ch.Syntax.Binding.Append
open RePPL.Inference.Marginal.Frame.Table

variable {key : Ty}

/-- A `mem` of Dirichlet draws at a concentration that ignores the key defers
as the table of the Dirichlet-categorical family. -/
theorem weightsTable (keyType : Key key)
    [DecidableEq (space key).Carrier] {b : Frame Δ Γ}
    {alpha : Val (key :: Γ) (Weights dimension)} {inner : Val Γ (Weights dimension)}
    {alpha' : Val Δ (Weights dimension)}
    (ignoresKey : PartialRenaming.renameOption alpha (dropFront (Δ := Γ) [key]) = some inner)
    (reads : b.translate inner = some alpha')
    (alphaSafe : Safe alpha Measure.Set.univ := by safe)
    (innerSafe : Safe inner Measure.Set.univ := by safe)
    (safe' : Safe alpha' Measure.Set.univ := by safe) :
    DrawsAs b (Code.mem keyType (RePPL.Distributions.Dirichlet.Code.code dimension alpha))
      ((weightsCell dimension).table keyType (tensors dimension)).toDrawFamily
      (emptyTable alpha') (.var .head) :=
  draws_table keyType (tensors dimension) (weightsCell dimension) (code_reads ignoresKey)
    (weightsDraws reads innerSafe safe')
    (weightsDraw_call alpha ▸ Safe.subst _ _ (fun | .head => alphaSafe) weightsDraw_safe)

/-- The same table, read through `pickCell`: its entries are drawn from, not
scored. -/
theorem pickTable (keyType : Key key)
    [DecidableEq (space key).Carrier] {b : Frame Δ Γ}
    {alpha : Val (key :: Γ) (Weights dimension)} {inner : Val Γ (Weights dimension)}
    {alpha' : Val Δ (Weights dimension)}
    (ignoresKey : PartialRenaming.renameOption alpha (dropFront (Δ := Γ) [key]) = some inner)
    (reads : b.translate inner = some alpha')
    (alphaSafe : Safe alpha Measure.Set.univ := by safe)
    (innerSafe : Safe inner Measure.Set.univ := by safe)
    (safe' : Safe alpha' Measure.Set.univ := by safe) :
    DrawsAs b (Code.mem keyType (RePPL.Distributions.Dirichlet.Code.code dimension alpha))
      ((pickCell dimension).table keyType (tensors dimension)).toDrawFamily
      (emptyTable alpha') (.var .head) :=
  draws_table keyType (tensors dimension) (pickCell dimension) (code_reads ignoresKey)
    (weightsDraws reads innerSafe safe')
    (weightsDraw_call alpha ▸ Safe.subst _ _ (fun | .head => alphaSafe) weightsDraw_safe)

end Tables

end RePPL.Inference.Marginal.Distributions.DirichletCategorical.Frame
