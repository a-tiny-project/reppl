module
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Reading

public import RePPL.Inference.Marginal.Frame.CallFacts
public import RePPL.Inference.Marginal.Distributions.Categorical

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Categorical.Frame

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Binding.Append (inFront)
open RePPL.Inference.Marginal.Distributions.Categorical (choice choiceLikelihood choiceLikelihood_safe Table choice_absorbs)
open RePPL.Inference.Marginal.Frame.CallFacts (draws_call₁)
open RePPL.Distributions.Categorical.Runtime.Code (pick Weights)

variable {Γ Δ : Ctx} {V : Ty}

def shiftUnder {C : Ctx} {W ty : Ty} : Var (V :: C) ty → Var (V :: W :: C) ty
  | .head => .head
  | .tail inner => .tail (.tail inner)

def abstractAt : (C : Ctx) → Var C V → Renaming C (V :: C)
  | _ :: _, .head, _, .head => .head
  | _ :: _, .head, _, .tail boundVar => .tail (.tail boundVar)
  | _ :: _, .tail _, _, .head => .tail .head
  | _ :: C, .tail index, _, .tail boundVar => shiftUnder (abstractAt C index boundVar)

theorem lookup_shiftUnder {C : Ctx} {W ty : Ty} (image : Var (V :: C) ty) (value : (space V).Carrier)
    (behind : (space W).Carrier) (env : (environment C).Carrier) :
    Space.Types.lookup (shiftUnder (W := W) image) (value, behind, env) =
      Space.Types.lookup image (value, env) := by
  cases image <;> rfl

theorem lookup_abstractAt : (C : Ctx) → (index : Var C V) → (env : (environment C).Carrier) →
    ∀ {ty : Ty} (boundVar : Var C ty),
      Space.Types.lookup (abstractAt C index boundVar) (Space.Types.lookup index env, env) =
        Space.Types.lookup boundVar env
  | _ :: _, .head, _, _, .head => rfl
  | _ :: _, .head, _, _, .tail _ => rfl
  | _ :: _, .tail _, _, _, .head => rfl
  | _ :: C, .tail index, env, _, .tail boundVar =>
      (lookup_shiftUnder (abstractAt C index boundVar) _ env.1 env.2).trans
        (lookup_abstractAt C index env.2 boundVar)

theorem likelihood_meaning (position : (space .nat).Carrier) (table : (space Table).Carrier) :
    Safe.Meaning.meaning choice.likelihood choice.likelihoodSafe (position, table, ()) = table position := by
  show Safe.Meaning.meaning choiceLikelihood choiceLikelihood_safe (position, table, ()) = _
  read_meaning

def tableOf (b : Frame Δ Γ) (weight : Val Γ (.real .nonneg)) (index : Var b.latents .nat) :
    Val (b.latents ++ Δ) Table :=
  .lam ((weight.subst b.reads.subst).rename (abstractAt _ (inFront (Δ := Δ) index)))

/-- Recognizes an arbitrary nonnegative likelihood weight depending on a
deferred discrete categorical latent so the marginalizer can absorb it by exact
summation over every category.

Abstracts the weight over the deferred latent index `index` into a lookup table
matching `choice.likelihood`. -/
theorem scores_choice {b : Frame Δ Γ} (weight : Val Γ (.real .nonneg)) (index : Var b.latents .nat)
    (weightSafe : Safe weight Measure.Set.univ := by safe) :
    ScoresAt b weight (.var (inFront (Δ := Δ) index)) choice.likelihood (tableOf b weight index) where
  weightSafe := weightSafe
  readingSafe := fun _ => Safe.var _
  likelihoodSafe := choice.likelihoodSafe
  observationSafe := fun safe =>
    Safe.lam (Safe.rename _ _ (Safe.subst _ _ (b.reads.allSafe safe.reads) weightSafe))
  scores := fun safe residual latent => by
    have readSafe := Safe.subst _ _ (b.reads.allSafe safe.reads) weightSafe
    have renamedSafe := Safe.rename _ (abstractAt _ (inFront (Δ := Δ) index)) readSafe
    rw [likelihood_meaning, Safe.Values.var_apply]
    refine (b.meaning_reads weight weightSafe readSafe safe latent residual).trans ?_
    refine Eq.trans ?_ (Safe.Values.lam_apply _ _ renamedSafe _ _).symm
    exact (Safe.Meaning.rename_at _ readSafe _ renamedSafe _ _
      (lookup_abstractAt _ (inFront (Δ := Δ) index) _)).symm


end RePPL.Inference.Marginal.Distributions.Categorical.Frame
