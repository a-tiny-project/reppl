module
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Linear
public import RePPL.Ch.Syntax.FirstOrderDecision

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize.Linear

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append (inFront)
open RePPL.Ch.Meaning.Space.Append (lookup_inFront frontOf joinOf frontOf_joinOf backOf
  backOf_joinOf)
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Affine.Marginal
open RePPL.Inference.Marginal.Affine.Emit (affine?)
open RePPL.Distributions.Functions.List (headOf)

open RePPL.Inference.Marginal.Linear

variable {Γ Δ W : Ctx}

def firstVar : (L : Ctx) → (Var L (.real .all) → Bool) → Option (Var L (.real .all))
  | [], _ => none
  | .real .all :: L, holds =>
      match holds .head with
      | true => some .head
      | false => (firstVar L fun index => holds (.tail index)).map .tail
  | _ :: L, holds => (firstVar L fun index => holds (.tail index)).map .tail

def cell? (b : Frame Δ Γ) (mean : Val Γ (.real .all)) : Option (Var b.latents (.real .all)) :=
  firstVar b.latents fun index => (PartialRenaming.dropHead? (body b mean index)).isNone

theorem LinearAt.affine {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {index : Var b.latents (.real .all)}
    {answer : Val (b.latents ++ Δ) (.product (.real .all) (.list (.real .all)))}
    {slope : Val Δ (.real .all)}
    (_found : cell? b mean = some index)
    (firstOrder : Ch.Carrier.Space.FirstOrderContext (b.latents ++ Δ))
    (bodyPure : Pure (body b mean index))
    (held : affine? ((body b mean index).subst nodeImages) = .ok answer) (answerPure : Pure answer)
    (offsetZero : ∀ rest,
      ((offsetOf answer).eval Ch.Carrier.Base.base (offsetOf_pure answerPure) rest).val =
        Probability.Real.Construction.Dedekind.zero)
    (readsSlope : PartialRenaming.renameOption (slopeOf answer) (dropFront b.latents) = some slope)
    (meanSafe : Safe mean Measure.Set.univ := by safe)
    (slopeSafe : Safe slope Measure.Set.univ := by safe) :
    LinearAt b mean (.var (inFront (Δ := Δ) index)) slope :=
  RePPL.Inference.Marginal.Linear.LinearAt.affineAt firstOrder bodyPure held answerPure offsetZero readsSlope
    meanSafe slopeSafe

syntax "offset_zero" : tactic

macro_rules
  | `(tactic| offset_zero) => `(tactic| (
      simp only [offsetOf, phrase_eval, LiteralForm.denote]
      exact RePPL.Distributions.Functions.List.rat_zero))

macro "linear_affine" : term =>
  `(LinearAt.affine rfl (by first_order_context) rfl rfl rfl (fun _ => by offset_zero) rfl)

syntax "linear_fact " ident (ppSpace colGt term:max)* : tactic

macro_rules
  | `(tactic| linear_fact $fact $premises*) => `(tactic| first
      | exact $fact (linear := LinearAt.cell (LinearAt.mul rfl) rfl) $premises*
      | exact $fact (linear := LinearAt.cell LinearAt.one rfl) $premises*
      | exact $fact (linear := linear_affine) $premises*
      | exact $fact (linear := LinearAt.mul rfl) $premises*
      | exact $fact (linear := LinearAt.one) $premises*)

end RePPL.Inference.Marginal.Marginalize.Linear
