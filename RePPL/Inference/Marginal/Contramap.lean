module

public import RePPL.Inference.Marginal.Family

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.CellFamily

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

variable {stat value obs input a b : Ty}

def observationSubst (f : Val [input] obs) : Substitution [a, obs] [a, input]
  | _, .head => .var .head
  | _, .tail .head => f.weaken a

theorem observationSubst_safe {f : Val [input] obs} (hf : Safe f Measure.Set.univ)
    {ty : Ty} (v : Var [a, obs] ty) : Safe (observationSubst f v) Measure.Set.univ := by
  cases v with
  | head => exact Safe.var _
  | tail v =>
    cases v with
    | head => exact Safe.rename f _ hf
    | tail v => exact nomatch v

abbrev contramap (F : CellFamily stat value obs) (f : Val [input] obs)
    (hf : Safe f Measure.Set.univ) : CellFamily stat value input where
  toDrawFamily := F.toDrawFamily
  likelihood := F.likelihood.subst (observationSubst f)
  weight := F.weight.subst (observationSubst f)
  move := F.move.subst (observationSubst f)
  likelihoodSafe := Safe.subst _ _ (observationSubst_safe hf) F.likelihoodSafe
  weightSafe := Safe.subst _ _ (observationSubst_safe hf) F.weightSafe
  moveSafe := Safe.subst _ _ (observationSubst_safe hf) F.moveSafe

theorem observationSubst_meaning {f : Val [input] obs} (hf : Safe f Measure.Set.univ)
    (term : Val [a, obs] b) (ht : Safe term Measure.Set.univ)
    (hs : Safe (term.subst (observationSubst f)) Measure.Set.univ)
    (x : (space a).Carrier) (y : (space input).Carrier) :
    Safe.Meaning.meaning (term.subst (observationSubst f)) hs (x, y, ()) =
      Safe.Meaning.meaning term ht (x, Safe.Meaning.meaning f hf (y, ()), ()) := by
  apply Safe.Meaning.subst_at term ht _ (observationSubst_safe hf)
  intro ty v
  cases v with
  | head => exact Safe.Values.var_apply (.head : Var [a, input] a) (Safe.var _) (x, y, ())
  | tail v =>
    cases v with
    | head => exact Safe.Meaning.weaken f hf _ x (y, ())
    | tail v => exact nomatch v

theorem Absorbs.contramap {F : CellFamily stat value obs} (h : F.Absorbs)
    (f : Val [input] obs) (hf : Safe f Measure.Set.univ) : (F.contramap f hf).Absorbs := by
  intro statistic observed
  let reading := Safe.Meaning.meaning f hf (observed, ())
  have hl : (F.contramap f hf).likelihoodAt observed = F.likelihoodAt reading := by
    apply Hom.ext
    intro x
    exact congrArg Real.ENNReal.finite (observationSubst_meaning hf _ F.likelihoodSafe _ x observed)
  have hw : (F.contramap f hf).weightAt observed statistic = F.weightAt reading statistic :=
    congrArg Real.ENNReal.finite (observationSubst_meaning hf _ F.weightSafe _ statistic observed)
  have hm : (F.contramap f hf).moveAt observed statistic = F.moveAt reading statistic :=
    observationSubst_meaning hf _ F.moveSafe _ statistic observed
  rw [hl, hw, hm]
  exact h statistic reading

end RePPL.Inference.Marginal.CellFamily
