import RePPL.Ch.HigherOrder.FirstOrder
import Trust.Claim

/-! Rewrites between programs, stated on their laws.

A rewrite replaces a program by another with the same meaning. `LawRefines`
says so on laws: the rewrite is interpretable wherever the program is, with
the same law. It names no carriers, so it holds beneath a bind whose bound type
is not first-order, a thunk for example, and bind congruence asks nothing of the
bound type. Two programs join when both rewrite to one program (`LawJoins`),
and then they have one law wherever both are interpretable. At first-order
carriers a rewrite gives the rewritten program a reading with the program's
kernel (`LawRefines.kernel`), and joined programs read there have one kernel
(`LawJoins.kernel_eq`).
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib
open RePPL.Ch

/-- A program refines to a rewritten one on laws when the rewrite is
interpretable wherever the program is, with the same law. Values and argument
tuples carry no law, so the relation holds trivially at their judgments, and at
code it holds vacuously for a program that is not interpretable. Neither case
certifies that two values are congruent. -/
@[trust_claim] def LawRefines {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Phrase context judgment → Prop
  | .code _ _, program, rewritten =>
      ∀ interpretable : Interpretable program,
        ∃ rewrittenInterpretable : Interpretable rewritten,
          interpret rewritten rewrittenInterpretable = interpret program interpretable
  | _, _, _ => True

/-- A refinement read at first-order carriers: the rewrite has a reading there
with the program's kernel. -/
@[trust_claim] theorem LawRefines.kernel {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : Semantics.FirstOrderContext context} {result : Semantics.FirstOrder ty}
    {program rewritten : Code context grade ty} (refines : LawRefines program rewritten)
    (reading : FirstOrderInterpretation environment result program) :
    ∃ rewrittenReading : FirstOrderInterpretation environment result rewritten,
      ∀ input, rewrittenReading.kernel input = reading.kernel input := by
  obtain ⟨rewrittenInterpretable, same⟩ := refines reading.interpretable
  refine ⟨⟨rewrittenInterpretable⟩, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
  exact congrArg (lawMeasure grade result) (congrFun (congrArg QuasiBorel.Hom.toFun same) _)

@[trust_claim] theorem LawRefines.refl {context : Ctx} {grade : Grade} {ty : Ty}
    (program : Code context grade ty) : LawRefines program program :=
  fun interpretable => ⟨interpretable, rfl⟩

@[trust_claim] theorem LawRefines.of_eq {context : Ctx} {grade : Grade} {ty : Ty}
    {program rewritten : Code context grade ty} (same : program = rewritten) :
    LawRefines program rewritten :=
  same ▸ LawRefines.refl program

@[trust_claim] theorem LawRefines.trans {context : Ctx} {grade : Grade} {ty : Ty}
    {program middle rewritten : Code context grade ty}
    (first : LawRefines program middle) (second : LawRefines middle rewritten) :
    LawRefines program rewritten := by
  intro interpretable
  obtain ⟨middleInterpretable, middleSame⟩ := first interpretable
  obtain ⟨rewrittenInterpretable, same⟩ := second middleInterpretable
  exact ⟨rewrittenInterpretable, same.trans middleSame⟩

/-- A bind whose continuation rewrites, with its source kept, rewrites. The
bound type is arbitrary. -/
@[trust_claim] theorem bind_congr_lawRefines {context : Ctx} {first ty : Ty}
    {left right : Grade} (program : Code context left first)
    {body rewritten : Code (first :: context) right ty}
    (bodySound : LawRefines body rewritten) :
    LawRefines (Phrase.bind program body) (Phrase.bind program rewritten) := by
  intro interpretable
  obtain ⟨rewrittenInterpretable, same⟩ := bodySound interpretable.2
  exact ⟨⟨interpretable.1, rewrittenInterpretable⟩,
    congrArg (Laws.sequence left right (interpret program interpretable.1)) same⟩

/-- A bind whose source rewrites, with its continuation kept, rewrites. -/
@[trust_claim] theorem bind_source_lawRefines {context : Ctx} {first ty : Ty}
    {left right : Grade} {program rewritten : Code context left first}
    (body : Code (first :: context) right ty) (sourceSound : LawRefines program rewritten) :
    LawRefines (Phrase.bind program body) (Phrase.bind rewritten body) := by
  intro interpretable
  obtain ⟨rewrittenInterpretable, same⟩ := sourceSound interpretable.1
  exact ⟨⟨rewrittenInterpretable, interpretable.2⟩,
    congrArg (fun source => Laws.sequence left right source (interpret body interpretable.2))
      same⟩

/-- Two programs join on laws when both rewrite to one program. -/
@[trust_claim] def LawJoins {context : Ctx} {grade : Grade} {ty : Ty}
    (program other : Code context grade ty) : Prop :=
  ∃ common : Code context grade ty, LawRefines program common ∧ LawRefines other common

/-- Programs that join have one law where both are interpretable. -/
@[trust_claim] theorem LawJoins.interpret_eq {context : Ctx} {grade : Grade} {ty : Ty}
    {program other : Code context grade ty} (joins : LawJoins program other)
    (interpretable : Interpretable program) (otherInterpretable : Interpretable other) :
    interpret other otherInterpretable = interpret program interpretable := by
  obtain ⟨_, programRefines, otherRefines⟩ := joins
  obtain ⟨_, programSame⟩ := programRefines interpretable
  obtain ⟨_, otherSame⟩ := otherRefines otherInterpretable
  exact otherSame.symm.trans programSame

/-- Programs that join have one kernel at any first-order carriers where both
are read. Both readings are asked for: joining gives neither. -/
@[trust_claim] theorem LawJoins.kernel_eq {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : Semantics.FirstOrderContext context} {result : Semantics.FirstOrder ty}
    {program other : Code context grade ty} (joins : LawJoins program other)
    (reading : FirstOrderInterpretation environment result program)
    (otherReading : FirstOrderInterpretation environment result other) :
    otherReading.kernel = reading.kernel := by
  refine Measure.Kernel.ext fun input => ?_
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply]
  exact congrArg (lawMeasure grade result) (congrFun (congrArg QuasiBorel.Hom.toFun
    (joins.interpret_eq reading.interpretable otherReading.interpretable)) _)

end RePPL.Ch.HigherOrder
