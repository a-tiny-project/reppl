module

public import RePPL.Ch.Meaning.Rewrite.Global
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A rewrite's closure along a program's spine

A compiler that rewrites some nodes of a program and keeps the rest rewrites
by a relation of its own, `Rule`, and carries it through the nodes it keeps:
a bind's two sides, a case split's branches, a lift's, a promotion's and a
`vmap`'s body, a loop's initial code and step, and a memo's or recursive memo's
body. `Closure Rule`
is that relation. Each node it keeps refines by its congruence, so a rule whose
steps refine gives a closure that refines (`Closure.lawRefines`).
-/

namespace RePPL.Ch.Meaning.Rewrite

open Ch.Syntax.Core Ch.Syntax.Type

@[trust_claim] theorem mem_congr_lawRefines {context : Ctx} {key result : Ty}
    (evidence : Key key) {body rewritten : Code (key :: context) .prob result}
    (sound : LawRefines body rewritten) :
    LawRefines (.mem evidence body) (.mem evidence rewritten) := by
  intro region safe
  obtain ⟨bodySafe, same⟩ := sound (region.extend key) safe.mem_body
  refine ⟨Safe.memOn evidence bodySafe safe.mem_evidence,
    Probability.QuasiBorel.Hom.ext fun point => ?_⟩
  rw [Safe.memOn_apply, Safe.memOn_apply, same]

/-- A recursive memo table refines with its body, at the same key, order and
rank: the body is refined on the region beside the masked handle and the key
that the table's own derivation gives it, and the layered table is built from
the body's meaning there. -/
@[trust_claim] theorem memRec_congr_lawRefines {context : Ctx} {key result rankTy : Ty}
    (keyEvidence : Key key) (order : RankType rankTy) (rank : Val [key] rankTy)
    {body rewritten : Code (key :: .arrow key (.sum .unit result) :: context) .prob result}
    (sound : LawRefines body rewritten) :
    LawRefines (.memRec keyEvidence order rank body) (.memRec keyEvidence order rank rewritten) := by
  intro region safe
  obtain ⟨bodySafe, same⟩ := sound _ safe.memRec_body
  refine ⟨Safe.memRecOn keyEvidence order safe.memRec_rank safe.memRec_evidence bodySafe,
    Probability.QuasiBorel.Hom.ext fun point => ?_⟩
  rw [Safe.memRecOn_apply, Safe.memRecOn_apply, same]

/-- A ranked recursion refines with its body, at the same order, rank and
initial state. -/
@[trust_claim] theorem rankFix_congr_lawRefines {context : Ctx} {state result rankTy : Ty}
    {grade : Grade} (order : RankType rankTy) (rank : Val [state] rankTy)
    (init : Val context state)
    {body rewritten :
      Code (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result}
    (sound : LawRefines body rewritten) :
    LawRefines (.rankFix order rank init body) (.rankFix order rank init rewritten) := by
  intro region safe
  obtain ⟨bodySafe, same⟩ := sound _ safe.rankFix_body
  refine ⟨Safe.rankFixOn order safe.rankFix_rank safe.rankFix_init bodySafe,
    Probability.QuasiBorel.Hom.ext fun point => ?_⟩
  rw [Safe.rankFixOn_apply, Safe.rankFixOn_apply, same]

/-- `Rule`'s rewrites at any node of a program's spine, the nodes between kept. -/
inductive Closure (Rule : {context : Ctx} → {judgment : Judgment} →
      Phrase context judgment → Phrase context judgment → Prop) :
    {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Phrase context judgment → Prop
  | same {context : Ctx} {judgment : Judgment} (program : Phrase context judgment) :
      Closure Rule program program
  | rule {context : Ctx} {judgment : Judgment} {program rewritten : Phrase context judgment} :
      Rule program rewritten → Closure Rule program rewritten
  | bind {context : Ctx} {first result : Ty} {left right : Grade}
      {source rewritten : Code context left first}
      {body next : Code (first :: context) right result} :
      Closure Rule source rewritten → Closure Rule body next →
      Closure Rule (.bind source body) (.bind rewritten next)
  | sumCases {context : Ctx} {left right result : Ty} {grade : Grade}
      (scrutinee : Val context (.sum left right))
      {first nextFirst : Code (left :: context) grade result}
      {second nextSecond : Code (right :: context) grade result} :
      Closure Rule first nextFirst → Closure Rule second nextSecond →
      Closure Rule (.sumCases scrutinee first second) (.sumCases scrutinee nextFirst nextSecond)
  | lift {context : Ctx} {result : Ty} {body rewritten : Code context .prob result} :
      Closure Rule body rewritten → Closure Rule (.lift body) (.lift rewritten)
  | promote {context : Ctx} {result : Ty} {body rewritten : Code context .sfin result} :
      Closure Rule body rewritten → Closure Rule (.promote body) (.promote rewritten)
  | vmap {context : Ctx} {input result : Ty} {shape : Shape} {grade : Grade}
      (values : Val context (.tensor shape input))
      {body rewritten : Code (input :: context) grade result} :
      Closure Rule body rewritten → Closure Rule (.vmap values body) (.vmap values rewritten)
  | foldM {context : Ctx} {state input : Ty} {grade : Grade}
      (rows : Val context (.list input))
      {initial nextInitial : Code context grade state}
      {step nextStep : Code (input :: state :: context) grade state} :
      Closure Rule initial nextInitial → Closure Rule step nextStep →
      Closure Rule (.foldM initial step rows) (.foldM nextInitial nextStep rows)
  | mem {context : Ctx} {key result : Ty} (evidence : Key key)
      {body rewritten : Code (key :: context) .prob result} :
      Closure Rule body rewritten → Closure Rule (.mem evidence body) (.mem evidence rewritten)
  | memRec {context : Ctx} {key result rankTy : Ty} (keyEvidence : Key key)
      (order : RankType rankTy) (rank : Val [key] rankTy)
      {body rewritten : Code (key :: .arrow key (.sum .unit result) :: context) .prob result} :
      Closure Rule body rewritten →
      Closure Rule (.memRec keyEvidence order rank body) (.memRec keyEvidence order rank rewritten)
  | rankFix {context : Ctx} {state result rankTy : Ty} {grade : Grade}
      (order : RankType rankTy) (rank : Val [state] rankTy) (init : Val context state)
      {body rewritten :
        Code (state :: .arrow state (.thunk grade (.sum .unit result)) :: context) grade result} :
      Closure Rule body rewritten →
      Closure Rule (.rankFix order rank init body) (.rankFix order rank init rewritten)

/-- A closure of a rule whose rewrites refine refines. -/
theorem Closure.lawRefines {Rule : {context : Ctx} → {judgment : Judgment} →
      Phrase context judgment → Phrase context judgment → Prop}
    (sound : ∀ {context : Ctx} {judgment : Judgment} {program rewritten : Phrase context judgment},
      Rule program rewritten → LawRefines program rewritten)
    {context : Ctx} {judgment : Judgment} {program rewritten : Phrase context judgment}
    (closure : Closure Rule program rewritten) : LawRefines program rewritten := by
  induction closure with
  | same program => exact LawRefines.refl program
  | rule step => exact sound step
  | bind _ _ sourceSound bodySound =>
      exact (bind_source_lawRefines _ sourceSound).trans (bind_congr_lawRefines _ bodySound)
  | sumCases scrutinee _ _ firstSound secondSound =>
      exact sumCases_congr_lawRefines scrutinee firstSound secondSound
  | lift _ bodySound => exact lift_congr_lawRefines bodySound
  | promote _ bodySound => exact promote_congr_lawRefines bodySound
  | vmap values _ bodySound => exact vmap_congr_lawRefines values bodySound
  | foldM rows _ _ initialSound stepSound => exact foldM_congr_lawRefines rows initialSound stepSound
  | mem evidence _ bodySound => exact mem_congr_lawRefines evidence bodySound
  | memRec keyEvidence order rank _ bodySound =>
      exact memRec_congr_lawRefines keyEvidence order rank bodySound
  | rankFix order rank init _ bodySound =>
      exact rankFix_congr_lawRefines order rank init bodySound

/-- The closure's rule that keeps a node, by the node's head constructor. -/
meta def Closure.congruences : List (Lean.Name × Lean.Name) :=
  [(``Syntax.Core.Phrase.bind, ``Closure.bind), (``Syntax.Core.Phrase.sumCases, ``Closure.sumCases),
    (``Syntax.Core.Phrase.lift, ``Closure.lift), (``Syntax.Core.Phrase.promote, ``Closure.promote),
    (``Syntax.Core.Phrase.vmap, ``Closure.vmap), (``Syntax.Core.Phrase.foldM, ``Closure.foldM),
    (``Syntax.Core.Phrase.mem, ``Closure.mem), (``Syntax.Core.Phrase.memRec, ``Closure.memRec),
    (``Syntax.Core.Phrase.rankFix, ``Closure.rankFix)]

end RePPL.Ch.Meaning.Rewrite
