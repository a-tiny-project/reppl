module

public import RePPL.Inference.Marginal.Frame.Return
public import RePPL.Inference.Marginal.Frame.Pack
public import RePPL.Ch.Meaning.Safe.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Tactic

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Probability
open RePPL.Inference.Marginal.Frame.Close

variable {Γ Δ L : Ctx} {A V : Ty}

theorem Cells.Defined.cons {cell : Cell Δ L V} {rest : Cells Δ L}
    (place : Safe cell.place Measure.Set.univ) (statistic : Safe cell.statistic Measure.Set.univ)
    (others : rest.Defined) : (Cells.cons cell rest).Defined := ⟨place, statistic, others⟩

theorem Reads.Defined.cons {value : Val (L ++ Δ) A} {rest : Reads Δ L Γ}
    (safe : Safe value Measure.Set.univ) (others : rest.Defined) : (Reads.cons value rest).Defined :=
  ⟨safe, others⟩

theorem twoImage {S T ty : Ty} {first : Val Δ S} {second : Val Δ T} (boundVar : Var [S, T] ty)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe (Frame.two first second boundVar) Measure.Set.univ := by
  cases boundVar with
  | head => exact firstSafe
  | tail inner =>
      cases inner with
      | head => exact secondSafe
      | tail empty => cases empty

theorem cellFamily_weight_subst_safe {stat value obs : Ty}
    (F : RePPL.Inference.Marginal.CellFamily stat value obs) {σ : Substitution [stat, obs] Δ}
    (images : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty), Safe (σ boundVar) Measure.Set.univ) :
    Safe (F.weight.subst σ) Measure.Set.univ :=
  Safe.subst F.weight σ images F.weightSafe

theorem cellFamily_move_subst_safe {stat value obs : Ty}
    (F : RePPL.Inference.Marginal.CellFamily stat value obs) {σ : Substitution [stat, obs] Δ}
    (images : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty), Safe (σ boundVar) Measure.Set.univ) :
    Safe (F.move.subst σ) Measure.Set.univ :=
  Safe.subst F.move σ images F.moveSafe

theorem cellFamily_likelihood_subst_safe {stat value obs : Ty}
    (F : RePPL.Inference.Marginal.CellFamily stat value obs) {σ : Substitution [value, obs] Δ}
    (images : ∀ {ty : Ty} (boundVar : Var [value, obs] ty), Safe (σ boundVar) Measure.Set.univ) :
    Safe (F.likelihood.subst σ) Measure.Set.univ :=
  Safe.subst F.likelihood σ images F.likelihoodSafe

theorem drawFamily_draw_subst_safe {stat value : Ty}
    (D : RePPL.Inference.Marginal.DrawFamily stat value) {σ : Substitution [stat] Δ}
    (images : ∀ {ty : Ty} (boundVar : Var [stat] ty), Safe (σ boundVar) Measure.Set.univ) :
    Safe (D.draw.subst σ) Measure.Set.univ :=
  Safe.subst D.draw σ images D.drawSafe

theorem cellFamily_weight_call_safe {stat value obs : Ty}
    (F : RePPL.Inference.Marginal.CellFamily stat value obs) {args : Assignment Δ [stat, obs]}
    (images : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (args.substitution boundVar) Measure.Set.univ) :
    Safe (Phrase.call F.weight args) Measure.Set.univ :=
  Safe.phraseCall F.weight args F.weightSafe images

theorem cellFamily_move_call_safe {stat value obs : Ty}
    (F : RePPL.Inference.Marginal.CellFamily stat value obs) {args : Assignment Δ [stat, obs]}
    (images : ∀ {ty : Ty} (boundVar : Var [stat, obs] ty),
      Safe (args.substitution boundVar) Measure.Set.univ) :
    Safe (Phrase.call F.move args) Measure.Set.univ :=
  Safe.phraseCall F.move args F.moveSafe images

theorem cellFamily_likelihood_call_safe {stat value obs : Ty}
    (F : RePPL.Inference.Marginal.CellFamily stat value obs) {args : Assignment Δ [value, obs]}
    (images : ∀ {ty : Ty} (boundVar : Var [value, obs] ty),
      Safe (args.substitution boundVar) Measure.Set.univ) :
    Safe (Phrase.call F.likelihood args) Measure.Set.univ :=
  Safe.phraseCall F.likelihood args F.likelihoodSafe images

theorem drawFamily_draw_call_safe {stat value : Ty}
    (D : RePPL.Inference.Marginal.DrawFamily stat value) {args : Assignment Δ [stat]}
    (images : ∀ {ty : Ty} (boundVar : Var [stat] ty),
      Safe (args.substitution boundVar) Measure.Set.univ) :
    Safe (Phrase.call D.draw args) Measure.Set.univ :=
  Safe.phraseCall D.draw args D.drawSafe images

attribute [safe_rule] twoImage Pack.residualOf_safe
  cellFamily_weight_subst_safe cellFamily_move_subst_safe
  cellFamily_likelihood_subst_safe drawFamily_draw_subst_safe
  cellFamily_weight_call_safe cellFamily_move_call_safe
  cellFamily_likelihood_call_safe drawFamily_draw_call_safe

syntax "suffix_search" : tactic

macro_rules
  | `(tactic| suffix_search) =>
      `(tactic| first | exact Suffix.refl | (apply Suffix.cons; suffix_search))

syntax "cells_through_search" : tactic

macro_rules
  | `(tactic| cells_through_search) =>
      `(tactic| first
        | (refine Cells.Through.cons (Through.reduce rfl) ?_; cells_through_search)
        | exact Cells.Through.nil)

syntax "reads_through_search" : tactic

macro_rules
  | `(tactic| reads_through_search) =>
      `(tactic| first
        | (refine Through.each_cons (Through.reduce rfl) ?_; reads_through_search)
        | exact Through.each_nil)

syntax "through_search" : tactic

macro_rules
  | `(tactic| through_search) =>
      `(tactic| first
        | reads_through_search
        | cells_through_search
        | exact Through.reduce rfl)

macro "value_safe" : tactic =>
  `(tactic| first | safe | exact Safe.of_pure rfl _)

macro "frame_defined" : tactic =>
  `(tactic| (refine Frame.Defined.mk ?_ ?_ <;>
      repeat (first
        | exact trivial
        | (refine Cells.Defined.cons ?_ ?_ ?_)
        | (refine Reads.Defined.cons ?_ ?_)
        | value_safe)))

syntax "selection_search" : tactic

macro_rules
  | `(tactic| selection_search) =>
      `(tactic| first
        | exact Cells.selected_id _
        | exact Cells.Selected.nil
        | (apply Cells.Selected.drop; selection_search)
        | (refine Cells.Selected.keep ?_ rfl; selection_search))

macro "return_into " pack:term " keeping " kept:term : tactic => `(tactic| (
  apply J.returnInto ?pack
  case' kept => exact $kept
  case' pack => exact $pack
  case' valueSafe => value_safe
  case' packSafe => value_safe
  case' selects => selection_search
  case' cellsThrough => cells_through_search
  case' readsThrough => reads_through_search
  case' afterSafe => frame_defined))

end RePPL.Inference.Marginal.Frame.Tactic
