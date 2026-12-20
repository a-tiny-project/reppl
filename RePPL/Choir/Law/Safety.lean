module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower.Fragment
public import RePPL.Ch.Meaning.Safe.Generative
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Safety

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Meaning

/-- The loop-free lowering fragment is generative: what Choir lowers without
a loop is code Ch accepts as safe with no certificate. -/
theorem generative_of_lowered {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    Safe.Generative [] phrase = true := by
  revert lowered
  induction phrase <;> intro lowered <;> simp only [Safe.Generative, Bool.and_eq_true]
  all_goals try exact Lower.Fragment.Native.pure lowered
  all_goals try (simp only [phrase_walk, Bool.false_eq_true] at lowered)
  case bind source body sourceIH bodyIH =>
    have both := (Bool.and_eq_true _ _).mp lowered
    exact ⟨sourceIH both.1, bodyIH both.2⟩
  case sumCases scrutinee first second _ firstIH secondIH =>
    have parts := (Bool.and_eq_true _ _).mp lowered
    have branches := (Bool.and_eq_true _ _).mp parts.2
    exact ⟨Lower.Fragment.Native.pure (phrase := scrutinee) parts.1, firstIH branches.1,
      secondIH branches.2⟩
  case vmap values body _ bodyIH =>
    have both := (Bool.and_eq_true _ _).mp lowered
    exact ⟨Lower.Fragment.Native.pure (phrase := values) both.1, bodyIH both.2⟩

/-- The loop-free lowering fragment is safe on every region, as generative
code. Law proofs read child safety from the lowering's syntax check, with no
evaluator bridge or global-safety assumption for a selected branch. -/
@[trust_claim] theorem lowered_safe {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (lowered : phrase.lowered = true) :
    ∀ scope : Safe.Region context, Safe phrase scope :=
  Safe.generative_safe phrase (generative_of_lowered phrase lowered)

end RePPL.Choir.Law.Safety
