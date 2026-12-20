module

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Binding.Substitution
public import RePPL.Ch.Syntax.Walk.AdmittedTotal
meta import Trust.Claim

@[expose] public section

/-! Pure identity-meaning activation checkpointing combinators.

`recompute value` evaluates identically to `value` under every base and
environment, with no new primitive phrase constructor. Reverse-mode `Unzip`
recognizes its syntactic boundary so interior intermediates stay off the
forward primal tape and are locally re-evaluated inside the backward pass. -/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Recompute

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding

/-- Pure identity-meaning activation checkpointing boundary.
Evaluates identically to `value` at every base and environment while marking
the subexpression for local recomputation in reverse-mode `Unzip`. -/
def recompute {context : Ctx} {ty : Ty} (value : Val context ty) : Val context ty :=
  Phrase.projectFirst (Phrase.pair value Phrase.unit)

/-- Bind a checkpointed pure subexpression for a body. -/
def letRecompute {context : Ctx} {bound result : Ty} (value : Val context bound)
    (body : Val (bound :: context) result) : Val context result :=
  Phrase.app (Phrase.lam body) (recompute value)

/-- `recompute` preserves purity whenever the wrapped value is pure. -/
@[trust_claim] theorem recompute_pure {context : Ctx} {ty : Ty} {value : Val context ty}
    (pure : Pure value) : Pure (recompute value) := by
  have total : ty.total = true := Phrase.admitted_total value pure
  simp only [recompute, Syntax.Core.Pure, Phrase.admitted, Ty.total, total, pure, Bool.and_true]

/-- Purity of `recompute value` implies purity of `value`. -/
@[trust_claim] theorem pure_of_recompute {context : Ctx} {ty : Ty} {value : Val context ty}
    (pure : Pure (recompute value)) : Pure value := by
  simp only [recompute, Syntax.Core.Pure, Phrase.admitted, Ty.total, Bool.and_true,
    Bool.and_eq_true] at pure
  exact pure.2.2

/-- `recompute` is the identity under `Phrase.evalV` at every base. -/
@[trust_claim] theorem recompute_evalV (base : Base) {context : Ctx} {ty : Ty}
    (value : Val context ty) (environment : Env base context) :
    (recompute value).evalV base environment = value.evalV base environment := by
  simp only [recompute, phrase_eval]

/-- `recompute` is the identity under pure `Phrase.eval` at every base. -/
@[trust_claim] theorem recompute_eval (base : Base) {context : Ctx} {ty : Ty}
    (value : Val context ty) (pure : Pure (recompute value))
    (environment : Env base context) :
    (recompute value).eval base pure environment =
      value.eval base (pure_of_recompute pure) environment := by
  rw [Phrase.eval_eq_evalV, Phrase.eval_eq_evalV]
  exact recompute_evalV base value environment

/-- Renaming distributes over `recompute`. -/
@[trust_claim] theorem recompute_rename {source target : Ctx} {ty : Ty}
    (value : Val source ty) (rename : Renaming source target) :
    (recompute value).rename rename = recompute (value.rename rename) :=
  rfl

/-- Substitution distributes over `recompute`. -/
@[trust_claim] theorem recompute_subst {source target : Ctx} {ty : Ty}
    (value : Val source ty) (subst : Substitution source target) :
    (recompute value).subst subst = recompute (value.subst subst) :=
  rfl

/-- `letRecompute` is pure whenever both the checkpointed value and body are pure. -/
@[trust_claim] theorem letRecompute_pure {context : Ctx} {bound result : Ty}
    {value : Val context bound} {body : Val (bound :: context) result}
    (valuePure : Pure value) (bodyPure : Pure body) :
    Pure (letRecompute value body) := by
  have boundTotal : bound.total = true := Phrase.admitted_total value valuePure
  have resultTotal : result.total = true := Phrase.admitted_total body bodyPure
  have recPure : Pure (recompute value) := recompute_pure valuePure
  simp only [letRecompute, Syntax.Core.Pure, Phrase.admitted, boundTotal, resultTotal, bodyPure,
    recPure, Bool.and_true]

/-- `letRecompute` evaluates identically to an ordinary `let` binding. -/
@[trust_claim] theorem letRecompute_evalV (base : Base) {context : Ctx} {bound result : Ty}
    (value : Val context bound) (body : Val (bound :: context) result)
    (environment : Env base context) :
    (letRecompute value body).evalV base environment =
      body.evalV base (value.evalV base environment, environment) := by
  simp only [letRecompute, recompute, phrase_eval]

end RePPL.Ch.Surface.Derived.Recompute
