module

public import RePPL.Inference.Marginal.Frame

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame.Pack

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Δ L : Ctx} {Q T : Ty}

def under (pick : Val (Q :: L) T) : Substitution (T :: L) (Q :: L) := fun
  | .head => pick
  | .tail boundVar => .var (.tail boundVar)

theorem under_safe {pick : Val (Q :: L) T} (pickSafe : Safe pick Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (T :: L) ty), Safe (under pick boundVar) Measure.Set.univ := fun
  | .head => pickSafe
  | .tail _ => Safe.var _

theorem meaning_under {ty : Ty} (phrase : Val (T :: L) ty) (phraseSafe : Safe phrase Measure.Set.univ)
    (pick : Val (Q :: L) T) (pickSafe : Safe pick Measure.Set.univ)
    (substituted : Safe (phrase.subst (under pick)) Measure.Set.univ)
    (head : (space Q).Carrier) (latent : (environment L).Carrier) :
    Safe.Meaning.meaning (phrase.subst (under pick)) substituted (head, latent) =
      Safe.Meaning.meaning phrase phraseSafe (Safe.Meaning.meaning pick pickSafe (head, latent), latent) :=
  Safe.Meaning.subst_at phrase phraseSafe _ (under_safe pickSafe) substituted _ _ fun
    | .head => rfl
    | .tail _ => Safe.Values.var_apply _ _ _

def residualTy : Ctx → Ty
  | [] => .unit
  | T :: Δ => .product T (residualTy Δ)

def residualOf : (Δ : Ctx) → Val Δ (residualTy Δ)
  | [] => .unit
  | _ :: Δ => .pair (.var .head) ((residualOf Δ).weaken _)

def residualAt {C : Ctx} : {Δ : Ctx} → Val C (residualTy Δ) → Var Δ T → Val C T
  | _ :: _, whole, .head => .projectFirst whole
  | _ :: _, whole, .tail boundVar => residualAt (.projectSecond whole) boundVar

def lookupTuple : {Δ : Ctx} → Var Δ T → (space (residualTy Δ)).Carrier → (space T).Carrier
  | _ :: _, .head, whole => whole.1
  | _ :: _, .tail boundVar, whole => lookupTuple boundVar whole.2

theorem residualOf_safe : (Δ : Ctx) → Safe (residualOf Δ) Measure.Set.univ
  | [] => Safe.unit
  | _ :: Δ => Safe.pair (Safe.var _) (Safe.rename _ _ (residualOf_safe Δ))

theorem residualAt_safe {C : Ctx} : {Δ : Ctx} → {whole : Val C (residualTy Δ)} →
    Safe whole Measure.Set.univ → (boundVar : Var Δ T) → Safe (residualAt whole boundVar) Measure.Set.univ
  | _ :: _, _, wholeSafe, .head => Safe.projectFirst wholeSafe
  | _ :: _, _, wholeSafe, .tail boundVar => residualAt_safe (Safe.projectSecond wholeSafe) boundVar

theorem meaning_residualAt {C : Ctx} : {Δ : Ctx} → (whole : Val C (residualTy Δ)) →
    (wholeSafe : Safe whole Measure.Set.univ) → (boundVar : Var Δ T) →
    (safe : Safe (residualAt whole boundVar) Measure.Set.univ) → (input : (environment C).Carrier) →
    Safe.Meaning.meaning (residualAt whole boundVar) safe input =
      lookupTuple boundVar (Safe.Meaning.meaning whole wholeSafe input)
  | _ :: _, whole, wholeSafe, .head, safe, input =>
      Safe.Rules.projectFirst_apply whole safe wholeSafe input
  | _ :: _, whole, wholeSafe, .tail boundVar, safe, input =>
      (meaning_residualAt (.projectSecond whole) (Safe.projectSecond wholeSafe) boundVar safe input).trans
        (congrArg (lookupTuple boundVar)
          (Safe.Rules.projectSecond_apply whole (Safe.projectSecond wholeSafe) wholeSafe input))

theorem lookupTuple_residualOf : (Δ : Ctx) → (point : (environment Δ).Carrier) →
    ∀ {T : Ty} (boundVar : Var Δ T),
      lookupTuple boundVar (Safe.Meaning.meaning (residualOf Δ) (residualOf_safe Δ) point) =
        Space.Types.lookup boundVar point
  | _ :: Δ, point, _, .head =>
      (congrArg Prod.fst (Safe.Rules.pair_apply _ _ (residualOf_safe (_ :: Δ)) (Safe.var _)
        (Safe.rename _ _ (residualOf_safe Δ)) point)).trans (Safe.Values.var_apply _ _ _)
  | _ :: Δ, point, _, .tail boundVar =>
      (congrArg (lookupTuple boundVar)
        ((congrArg Prod.snd (Safe.Rules.pair_apply _ _ (residualOf_safe (_ :: Δ)) (Safe.var _)
          (Safe.rename _ _ (residualOf_safe Δ)) point)).trans
          (Safe.Meaning.weaken (residualOf Δ) (residualOf_safe Δ) _ point.1 point.2))).trans
        (lookupTuple_residualOf Δ point.2 boundVar)

def splitImages : (L : Ctx) → Substitution (L ++ Δ) (residualTy Δ :: L)
  | [], _, boundVar => residualAt (.var .head) boundVar
  | _ :: _, _, .head => .var (.tail .head)
  | W :: L, _, .tail boundVar => (splitImages L boundVar).rename (insertSecond W)

theorem splitImages_safe : (L : Ctx) → ∀ {T : Ty} (boundVar : Var (L ++ Δ) T),
    Safe (splitImages (Δ := Δ) L boundVar) Measure.Set.univ
  | [], _, boundVar => residualAt_safe (Safe.var _) boundVar
  | _ :: _, _, .head => Safe.var _
  | _ :: L, _, .tail boundVar => Safe.rename _ _ (splitImages_safe L boundVar)

theorem meaning_splitImages (point : (environment Δ).Carrier) : (L : Ctx) →
    (latent : (environment L).Carrier) → ∀ {T : Ty} (boundVar : Var (L ++ Δ) T),
      Safe.Meaning.meaning (splitImages L boundVar) (splitImages_safe L boundVar)
          (Safe.Meaning.meaning (residualOf Δ) (residualOf_safe Δ) point, latent) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (latent, point))
  | [], _, _, boundVar =>
      (meaning_residualAt (.var .head) (Safe.var _) boundVar _ _).trans
        ((congrArg (lookupTuple boundVar) (Safe.Values.var_apply _ _ _)).trans
          (lookupTuple_residualOf Δ point boundVar))
  | _ :: _, _, _, .head => Safe.Values.var_apply _ _ _
  | W :: L, latent, _, .tail boundVar =>
      (Safe.Meaning.rename_at (splitImages L boundVar) (splitImages_safe L boundVar) (insertSecond W) _ _
        (Safe.Meaning.meaning (residualOf Δ) (residualOf_safe Δ) point, latent.2)
        fun | .head => rfl | .tail _ => rfl).trans
        (meaning_splitImages point L latent.2 boundVar)

end RePPL.Inference.Marginal.Frame.Pack
