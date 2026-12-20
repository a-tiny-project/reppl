module

public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Certificate
public import RePPL.Ch.Meaning.Safe.Accept
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Generative code is safe everywhere

`Generative certificates` is the loop-free generative fragment: admitted values
(`Pure`), and a return, a primitive, a sequence, a case, a lift, a map and a
fold over them, with a promote only where a certificate covers it. It holds no
other `promote`, and no `fix`, `fail`, `score`, memo table or normalization, so
its safety needs no termination argument beyond the certificates': it is safe
on every region (`generative_safe`). With no certificates it holds no promote.

`Accept.generative certificates` is the acceptance that answers by it. It is
the one acceptance of safety: a backend that admits less (only what it can
lower) states its test as this one and its own.
-/

namespace RePPL.Ch.Meaning.Safe

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning

/-- Loop-free generative code over admitted values, with promotes the
certificates cover. -/
def Generative (certificates : List Certificate) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .ret value => value.admitted
  | _, _, .prim _ arguments => arguments.admitted
  | _, _, .bind source body => Generative certificates source && Generative certificates body
  | _, _, .sumCases scrutinee first second =>
      scrutinee.admitted && (Generative certificates first && Generative certificates second)
  | _, _, .lift body => Generative certificates body
  | _, _, .vmap values body => values.admitted && Generative certificates body
  | _, _, .foldM initial step rows =>
      Generative certificates initial && (Generative certificates step && rows.admitted)
  | _, _, .promote body => Covered certificates (.promote body)
  | _, .val _, value => value.admitted
  | _, .args _, values => values.admitted
  | _, _, _ => false

@[trust_claim] theorem generative_safe {certificates : List Certificate} {context : Ctx}
    {judgment : Judgment} (phrase : Phrase context judgment)
    (generative : Generative certificates phrase = true) :
    ∀ region : Region context, Safe phrase region := by
  revert generative
  induction phrase <;> intro generative region <;>
    simp only [Generative, Bool.and_eq_true, Bool.false_eq_true] at generative
  all_goals try exact Safe.of_pure generative region
  case ret value _ =>
    exact Safe.ret (Safe.of_pure (phrase := value) generative region)
  case prim primitive arguments _ =>
    exact Safe.prim primitive (Safe.of_pure (phrase := arguments) generative region)
  case bind source body sourceIH bodyIH =>
    exact Safe.Meaning.bind_safe source body (sourceIH generative.1 region) (bodyIH generative.2 _)
  case sumCases scrutinee first second _ firstIH secondIH =>
    exact Safe.sumCases (Safe.of_pure (phrase := scrutinee) generative.1 region)
      (firstIH generative.2.1 _) (secondIH generative.2.2 _)
  case lift body bodyIH =>
    exact Safe.lift (bodyIH generative region)
  case vmap values body _ bodyIH =>
    exact Safe.vmap (Safe.of_pure (phrase := values) generative.1 region) (bodyIH generative.2 _)
  case foldM initial step rows initialIH stepIH _ =>
    exact Safe.foldM (initialIH generative.1 region) (stepIH generative.2.1 _)
      (Safe.of_pure (phrase := rows) generative.2.2 region)
  case promote body _ =>
    exact Safe.safe_restrict _ (fun _ _ => trivial) (covered_safe generative)

/-- The acceptance of generative code and admitted values. -/
def Accept.generative (certificates : List Certificate := []) : Accept where
  val value := value.admitted
  code code := Generative certificates code
  val_safe value admitted := Safe.of_pure (phrase := value) admitted _
  code_safe code generative := generative_safe code generative _

end RePPL.Ch.Meaning.Safe
