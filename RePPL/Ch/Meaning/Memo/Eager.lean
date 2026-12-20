module

import RePPL.Ch.Meaning.Memo.Finite
public import RePPL.Ch.Meaning.Rewrite.Closure
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Eager

open Ch.Syntax.Core Ch.Syntax.Type

@[trust_claim] theorem mem_lawRefines {context : Ctx} {key result : Ty}
    (finite : Ch.Surface.Derived.Memo.FiniteKey key)
    (body rewritten : Code (key :: context) .prob result)
    (bodySafe : Safe body Probability.Measure.Set.univ)
    (sound : Rewrite.LawRefines body rewritten) :
    Rewrite.LawRefines (.mem finite.key body) (finite.memo rewritten) := by
  obtain ⟨rewrittenSafe, same⟩ := sound.meaning bodySafe
  apply Rewrite.LawRefines.of_everywhere (Safe.mem_finite finite bodySafe)
    (Safe.finiteMemo finite rewrittenSafe)
  rw [← Ch.Meaning.Memo.Finite.mem_finite_memo finite rewritten rewrittenSafe,
    Safe.Values.mem_finite finite rewritten rewrittenSafe,
    Safe.Values.mem_finite finite body bodySafe, same]

/-- A memo at a finite key tabulated, its body rewritten. -/
inductive Rule : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment → Phrase context judgment → Prop where
  | tabulate {context : Ctx} {key result : Ty}
      (finite : Ch.Surface.Derived.Memo.FiniteKey key)
      (body : Code (key :: context) .prob result)
      {rewritten : Code (key :: context) .prob result}
      (safe : Safe body Probability.Measure.Set.univ)
      (sound : Rewrite.LawRefines body rewritten) :
      Rule (.mem finite.key body) (finite.memo rewritten)

/-- A program with its memos at finite keys tabulated. -/
abbrev Compiled {context : Ctx} {judgment : Judgment} (program rewritten : Phrase context judgment) :
    Prop :=
  Rewrite.Closure Rule program rewritten

theorem Compiled.lawRefines {context : Ctx} {judgment : Judgment}
    {program rewritten : Phrase context judgment} (compiled : Compiled program rewritten) :
    Rewrite.LawRefines program rewritten :=
  Rewrite.Closure.lawRefines (fun step => by
    cases step with
    | tabulate finite body safe sound => exact mem_lawRefines finite body _ safe sound) compiled

/-- A memo at a finite key tabulated, its body compiled. -/
theorem Compiled.tabulate {context : Ctx} {key result : Ty}
    (finite : Ch.Surface.Derived.Memo.FiniteKey key) (body : Code (key :: context) .prob result)
    {rewritten : Code (key :: context) .prob result} (compiled : Compiled body rewritten)
    (safe : Safe body Probability.Measure.Set.univ) :
    Compiled (.mem finite.key body) (finite.memo rewritten) :=
  .rule (.tabulate finite body safe compiled.lawRefines)

end RePPL.Ch.Meaning.Memo.Eager
