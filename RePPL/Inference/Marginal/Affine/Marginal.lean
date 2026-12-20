module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Affine.Emit
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Measurable.Substitution

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Affine.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Carrier.Base
open Probability.Measure.Real (Carrier)
open Probability.Real.Construction.Dedekind (add mul zero)
open Probability.Analysis.Gaussian (dot dot_nil_left dot_nil_right dot_cons_left entry)
open RePPL.Distributions.Functions.List (headOf headOf_eval realList reals reals_realList)

variable {context : Ctx}

@[reducible] def nodeImages : Substitution (.real .all :: context) (.list (.real .all) :: context) := fun
  | .head => headOf (.var .head)
  | .tail boundVar => .var (.tail boundVar)

theorem nodeImages_pure (environment : Ch.Carrier.Space.FirstOrderContext context) :
    ∀ {ty : Ty} (boundVar : Var (.real .all :: context) ty), Pure (nodeImages boundVar)
  | _, .head => rfl
  | _, .tail boundVar => (environment.lookup boundVar).total

open RePPL.Inference.Marginal.Affine.Emit (affine? affine_eval)

theorem nodeImages_agrees (x : (Ty.real .all).denote base) (rest : Env base context) :
    nodeImages.Agrees base (show Env base (.real .all :: context) from (x, rest))
      (show Env base (.list (.real .all) :: context) from (realList [x.val], rest)) := by
  intro ty boundVar pure
  cases boundVar with
  | head =>
    apply Subtype.ext
    show (Phrase.eval base (headOf (.var .head)) pure (realList [x.val], rest)).val = x.val
    rw [headOf_eval]
    simp only [phrase_eval, Var.get]
    show (reals (realList [x.val])).headD zero = x.val
    rw [reals_realList]
    rfl
  | tail boundVar =>
    show Phrase.eval base (Val.var boundVar.tail) pure (realList [x.val], rest) = _
    simp only [phrase_eval]
    rfl

theorem eval_affine (environment : Ch.Carrier.Space.FirstOrderContext context) (value : Val (.real .all :: context) (.real .all)) (pure : Pure value)
    (answer : Val context (.product (.real .all) (.list (.real .all))))
    (held : affine? (value.subst nodeImages) = .ok answer) (answerPure : Pure answer)
    (x : (Ty.real .all).denote base) (rest : Env base context) :
    (value.eval base pure (x, rest)).val =
      add (answer.eval base answerPure rest).1.val
        (mul ((reals (answer.eval base answerPure rest).2).headD zero) x.val) := by
  have substPure : Pure (value.subst nodeImages) :=
    RePPL.Ch.Meaning.Measurable.Substitution.subst_pure pure _ (nodeImages_pure environment)
  have carried := Phrase.eval_subst base value nodeImages _ _ (nodeImages_agrees x rest) pure substPure
  have read := affine_eval rest [x.val] (value.subst nodeImages) answer held substPure answerPure
  simp only [JDen.Agree] at carried
  rw [← carried, read]
  congr 1
  cases reals (answer.eval base answerPure rest).2 with
  | nil => rw [dot_nil_left]; exact (Probability.Real.Construction.Dedekind.zero_mul _).symm
  | cons head tail =>
    rw [dot_cons_left]
    show add (mul head x.val) (dot tail []) = mul head x.val
    rw [dot_nil_right, Probability.Real.Construction.Dedekind.add_zero]

@[reducible] def offsetOf (answer : Val context (.product (.real .all) (.list (.real .all)))) :
    Val context (.real .all) := ch% answer.1

@[reducible] def slopeOf (answer : Val context (.product (.real .all) (.list (.real .all)))) :
    Val context (.real .all) := ch% headOf answer.2

theorem weaken_eval {ty binder : Ty} (value : Val context ty) (pure : Pure (value.weaken binder))
    (valuePure : Pure value) (rest : Env base context) (latent : binder.denote base) :
    (value.weaken binder).eval base pure (latent, rest) = value.eval base valuePure rest := by
  have renamed := Phrase.eval_rename base value (Renaming.weaken binder) pure
  exact (congrFun renamed (latent, rest)).trans (by simp only [JDen.comap, Renaming.eval_weaken])

theorem offsetOf_pure {answer : Val context (.product (.real .all) (.list (.real .all)))}
    (answerPure : Pure answer) : Pure (offsetOf answer) := answerPure

theorem slopeOf_pure {answer : Val context (.product (.real .all) (.list (.real .all)))}
    (answerPure : Pure answer) : Pure (slopeOf answer) := answerPure

end RePPL.Inference.Marginal.Affine.Marginal
