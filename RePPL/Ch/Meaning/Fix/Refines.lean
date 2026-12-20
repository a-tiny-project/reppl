module

public import RePPL.Ch.Meaning.Fix.Induction
public import RePPL.Ch.Meaning.Rewrite
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A `fix` refines with its body's reading

A `fix` means the least law of its body's positive reading (`fixRead`), so a
rewrite of the body carries to the `fix` when it keeps that reading: on every
invariant and region where the original child reads, the rewritten child reads
with the same operator (`ReadRefines`). The `fix` then refines on every region
where it is safe, at the invariant its derivation chose
(`fix_congr_readRefines`).

The reading is built from four cases, and `ReadRefines` follows them: a child
that never names `again` reads its own law, so a law refinement keeps its
reading (`ReadRefines.own`); a bind and a case split that name `again` keep
their reading when their children do (`ReadRefines.bind`,
`ReadRefines.sumCases`); a call of `again` is left as it is
(`ReadRefines.refl`). A rewrite anywhere in the body under binds and case
splits, of a code that never names `again`, therefore reaches the `fix`.

`Fix.Congr.fix_congr_lawRefines` asks instead that both bodies read on the
invariant of every state, decided syntactically, and have one meaning.
-/

namespace RePPL.Ch.Meaning.Fix.Refines

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe (FixScope Invariant Region fixChild fixRead denoteOn)

variable {state result : Ty} {context current : Ctx}

/-- A rewrite of a child of a `fix` body that keeps its positive reading: on every
invariant and region where the child reads, the rewritten child reads with the
same operator on approximant families. -/
@[trust_claim] def ReadRefines (scope : FixScope state result context current) {grade : Grade} {ty : Ty}
    (phrase rewritten : Code current grade ty) : Prop :=
  ∀ (invariant : Invariant state context) (region : Region current)
    (reads : (fixChild scope phrase (denoteOn phrase region)
      (fixRead phrase scope invariant region)).Dom),
    ∃ rewrittenReads : (fixChild scope rewritten (denoteOn rewritten region)
        (fixRead rewritten scope invariant region)).Dom,
      ((fixChild scope rewritten (denoteOn rewritten region)
          (fixRead rewritten scope invariant region)).get rewrittenReads).operator =
        ((fixChild scope phrase (denoteOn phrase region)
          (fixRead phrase scope invariant region)).get reads).operator

/-- Every child reads as itself. -/
@[trust_claim] theorem ReadRefines.refl (scope : FixScope state result context current) {grade : Grade} {ty : Ty}
    (phrase : Code current grade ty) : ReadRefines scope phrase phrase :=
  fun _ _ reads => ⟨reads, rfl⟩

/-- A child that never names `again`, before and after, reads its own law, so a
law refinement of it keeps its reading. -/
@[trust_claim] theorem ReadRefines.own (scope : FixScope state result context current) {grade : Grade} {ty : Ty}
    {phrase rewritten : Code current grade ty} (omitted : scope.omits phrase = true)
    (rewrittenOmitted : scope.omits rewritten = true) (refines : Rewrite.LawRefines phrase rewritten) :
    ReadRefines scope phrase rewritten := by
  intro invariant region reads
  have safe : Safe phrase region := Fix.StateLoop.fixChild_own_dom scope phrase omitted reads
  obtain ⟨rewrittenSafe, same⟩ := refines region safe
  obtain ⟨rewrittenReads, rewrittenRead⟩ :=
    Fix.Induction.fixChild_own_operator scope invariant rewritten rewrittenOmitted rewrittenSafe
  obtain ⟨_, read⟩ := Fix.Induction.fixChild_own_operator scope invariant phrase omitted safe
  refine ⟨rewrittenReads, funext fun family => Hom.ext fun point => ?_⟩
  rw [rewrittenRead family point, read family point, same]

/-- A bind that names `again` keeps its reading when its source and its
continuation do: the rewritten source puts its mass where the original did, so
the continuation region the original reading chose serves the rewritten one. -/
@[trust_claim] theorem ReadRefines.bind (scope : FixScope state result context current) {left right : Grade}
    {first ty : Ty} {source source' : Code current left first}
    {body body' : Code (first :: current) right ty}
    (named : scope.omits (Phrase.bind source body) = false)
    (rewrittenNamed : scope.omits (Phrase.bind source' body') = false)
    (sources : ReadRefines scope source source') (bodies : ReadRefines (scope.cons first) body body') :
    ReadRefines scope (Phrase.bind source body) (Phrase.bind source' body') := by
  intro invariant region reads
  have opened := Fix.StateLoop.fixChild_opened_dom scope _ named reads
  obtain ⟨continuation, measurable, bodyReads, mass⟩ := Safe.fixRead_bind_rest opened
  obtain ⟨sourceReads, sourceSame⟩ := sources invariant region (Safe.fixRead_bind_source opened)
  obtain ⟨bodyReads', bodySame⟩ := bodies invariant continuation bodyReads
  have mass' : ∀ family point,
      SFinite.safe (((fixChild scope source' (denoteOn source' region)
          (fixRead source' scope invariant region)).get sourceReads).operator family)
        (region.bindRegion continuation) point := by
    intro family point
    rw [sourceSame]
    exact mass family point
  have opened' : (fixRead (Phrase.bind source' body') scope invariant region).Dom :=
    Safe.fixRead_bind sourceReads continuation measurable bodyReads' mass'
  refine ⟨Fix.StateLoop.fixChild_opened_dom_of scope _ rewrittenNamed opened', ?_⟩
  rw [Fix.StateLoop.fixChild_opened_get scope _ rewrittenNamed,
    Fix.StateLoop.fixChild_opened_get scope _ named]
  funext family
  rw [Fix.Induction.fixRead_bind_operator opened' continuation measurable bodyReads' mass' family,
    Fix.Induction.fixRead_bind_operator opened continuation measurable bodyReads mass family,
    SFinite.PositiveMap.bindContext_extendZero_operator,
    SFinite.PositiveMap.bindContext_extendZero_operator, sourceSame]
  show _ = SFinite.glue _ _ (Hom.comp (((fixChild (scope.cons first) body (denoteOn body continuation)
      (fixRead body (scope.cons first) invariant continuation)).get bodyReads).operator family)
      (region.bindMap continuation))
  rw [← bodySame]
  rfl

/-- A case split that names `again` keeps its reading when its branches do, on
the regions its scrutinee selects. -/
@[trust_claim] theorem ReadRefines.sumCases (scope : FixScope state result context current) {left right ty : Ty}
    {grade : Grade} (scrutinee : Val current (.sum left right))
    {first first' : Code (left :: current) grade ty} {second second' : Code (right :: current) grade ty}
    (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
    (rewrittenNamed : scope.omits (Phrase.sumCases scrutinee first' second') = false)
    (firsts : ReadRefines (scope.cons left) first first')
    (seconds : ReadRefines (scope.cons right) second second') :
    ReadRefines scope (Phrase.sumCases scrutinee first second)
      (Phrase.sumCases scrutinee first' second') := by
  intro invariant region reads
  have opened := Fix.StateLoop.fixChild_opened_dom scope _ named reads
  obtain ⟨firstReads, firstSame⟩ := firsts invariant _ (Safe.fixRead_sumCases_first opened)
  obtain ⟨secondReads, secondSame⟩ := seconds invariant _ (Safe.fixRead_sumCases_second opened)
  have opened' : (fixRead (Phrase.sumCases scrutinee first' second') scope invariant region).Dom := by
    clear firstSame secondSame
    revert firstReads secondReads
    rw [Safe.meaningOn_eq_get scrutinee region (Safe.fixRead_sumCases_scrutinee opened)]
    exact Safe.fixRead_sumCases (Safe.fixRead_sumCases_omits opened) (Safe.fixRead_sumCases_scrutinee opened)
  refine ⟨Fix.StateLoop.fixChild_opened_dom_of scope _ rewrittenNamed opened', ?_⟩
  rw [Fix.StateLoop.fixChild_opened_get scope _ rewrittenNamed,
    Fix.StateLoop.fixChild_opened_get scope _ named, Safe.fixRead_sumCases_get,
    Safe.fixRead_sumCases_get]
  unfold SFinite.PositiveMap.cases SFinite.PositiveMap.precomp
  dsimp only
  rw [firstSame, secondSame]

/-- A `fix` refines with a body rewrite that keeps the body's reading: on the
invariant a derivation of the original chose, the two bodies have one operator,
so one least law. -/
@[trust_claim] theorem fix_congr_readRefines {init : Val context state}
    {body rewritten : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    (refines : ReadRefines (FixScope.root state result context) body rewritten) :
    Rewrite.LawRefines (Phrase.fix init body) (Phrase.fix init rewritten) := by
  intro region safe
  obtain ⟨invariant, measurable, root, reads⟩ := Safe.fix_held safe
  obtain ⟨rewrittenReads, same⟩ := refines invariant invariant.body reads
  have rewrittenSafe := Fix.Law.fix_safe (Safe.fix_init safe) invariant measurable root rewrittenReads
  refine ⟨rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Fix.Law.fix_get rewrittenSafe invariant (Safe.fix_init safe) root rewrittenReads point,
    Fix.Law.fix_get safe invariant (Safe.fix_init safe) root reads point]
  refine congrFun (congrArg Hom.toFun (SFinite.least_congr_operator _ _ ?_)) _
  funext family
  show Hom.comp _ invariant.entry = Hom.comp _ invariant.entry
  rw [same]

end RePPL.Ch.Meaning.Fix.Refines
