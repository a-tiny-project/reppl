module

public import RePPL.Ch.Meaning.Fix.Induction
public import Probability.QuasiBorel.SFinite.Iteration.Strata
meta import Trust.Claim

/-!
# The strata of a `fix`

A run of a `fix` activates its body some number of times. This module reads a
body's positive reading on counted approximants (`countedRead`), so the least
law on counted families sorts each run by its activations. The root activation
counts, so a run with no recursive call has count one and `fixStratum 0` is
empty.

`fixRead` stays the one reading. `countedRead` takes its existence and returns
`SFinite.Counted` of it, which carries forgetting the counts as a field.

The strata sum to the least law (`fixStratum_sum`), a `fix` means that sum at
its initial point (`fix_eq_sum_strata`), and each first-`N` sum rises to the
meaning on a measurable set (`fix_apply_strata`) and under a nonnegative test
(`fix_lintegral_strata`).

A body's counted reading at a point is, case by case, the child's own law at
count zero (`countedChild_own_operator`), the approximant at the state's
invariant point (`countedChild_call_operator`), the counted bind that adds its
two counts (`countedChild_bind_operator`), or the selected branch's reading
(`countedChild_cases_operator`). Which invariant and which continuation regions
the derivation chose do not matter (`countedRead_coherent`,
`fixStratum_coherent`).

A specific table's agreement with the first `N` strata is the table owner's
theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Strata

open Probability Probability.QuasiBorel
open SFinite (Counted)

/-- What counting adds to a `fix` body's reading of a phrase: evidence at code,
nothing at a value or argument list. -/
@[reducible] def CountedReading {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    (invariant : Safe.Invariant state context) (region : Safe.Region current) :
    (judgment : Syntax.Core.Judgment) →
      Safe.FixReading (result := result) invariant region judgment →
      Type
  | .code _ _, reading => Counted reading
  | .val _, _ => PUnit
  | .args _, _ => PUnit

section Child

variable {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
  {invariant : Safe.Invariant state context} {region : Safe.Region current}
  {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
  {own : Space.Values.Denotation (Hom region.space (Space.Monad.laws grade (Space.Types.space ty)))}
  {opened : Space.Values.Denotation
    (Safe.FixReading (result := result) invariant region (.code grade ty))}

/-- A code child's counted reading: its own law at count zero when it never
names `again`, and its open counted reading otherwise. -/
@[trust_claim] noncomputable def countedChild (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    (openedCounted : ∀ exists_ : opened.Dom, Counted (opened.get exists_))
    (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    Counted ((Safe.fixChild scope phrase own opened).get exists_) :=
  if omitted : scope.omits phrase = true then
    (Counted.constant (X := invariant.space) (Y := Space.Types.space result)
        (Hom.comp (Space.Monad.Laws.embed grade _)
          (own.get (StateLoop.fixChild_own_dom scope phrase omitted exists_)))).congr
      fun _ => by rw [StateLoop.fixChild_own_get scope phrase omitted exists_]
  else
    (openedCounted
        (StateLoop.fixChild_opened_dom scope phrase (Bool.eq_false_iff.mpr omitted) exists_)).congr
      fun _ => by
        rw [StateLoop.fixChild_opened_get scope phrase (Bool.eq_false_iff.mpr omitted) exists_]

/-- A child that never names `again` reads its own law at count zero. -/
@[trust_claim] theorem countedChild_own_lift (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    (openedCounted : ∀ exists_ : opened.Dom, Counted (opened.get exists_))
    (omitted : scope.omits phrase = true) (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    (countedChild scope phrase openedCounted exists_).lift =
      SFinite.PositiveMap.constant _ _
        (Hom.comp (SFinite.map (SFinite.tag _ 0))
          (Hom.comp (Space.Monad.Laws.embed grade _)
            (own.get (StateLoop.fixChild_own_dom scope phrase omitted exists_)))) := by
  unfold countedChild
  rw [dite_eq_left omitted]
  rfl

/-- A child that names `again` reads its open counted reading. -/
@[trust_claim] theorem countedChild_opened_lift (scope : Safe.FixScope state result context current)
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    (openedCounted : ∀ exists_ : opened.Dom, Counted (opened.get exists_))
    (named : scope.omits phrase = false) (exists_ : (Safe.fixChild scope phrase own opened).Dom) :
    (countedChild scope phrase openedCounted exists_).lift =
      (openedCounted (StateLoop.fixChild_opened_dom scope phrase named exists_)).lift := by
  unfold countedChild
  rw [dite_eq_right (by rw [named]; exact Bool.false_ne_true)]
  rfl

end Child

/-- A force's counted reading: the approximant at the invariant point its
suspension names, with the approximant's count. -/
@[trust_claim] noncomputable def countedForce {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {invariant : Safe.Invariant state context}
    {region : Safe.Region current} {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (child : Syntax.Core.Phrase current (.val (.thunk grade ty)))
    (scope : Safe.FixScope state result context current)
    (exists_ : (Safe.fixRead (Syntax.Core.Phrase.force child) scope invariant region).Dom) :
    Counted
      ((Safe.fixRead (Syntax.Core.Phrase.force child) scope invariant region).get exists_) := by
  have same := Safe.fixRead_force_same exists_
  subst same
  exact (Counted.call
      ((Safe.fixRead child scope invariant region).get (Safe.fixRead_force_child exists_))).congr
    fun _ => by rw [Safe.fixRead_force_get exists_]

/-- A `fix` body's counted reading of a phrase, wherever its reading exists.
There is one reading, with evidence over it, so its existence and its forgetting
the counts are not separate theorems. -/
@[trust_claim] noncomputable def countedRead {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase current judgment) :
    (scope : Safe.FixScope state result context current) →
      (invariant : Safe.Invariant state context) →
      (region : Safe.Region current) →
      (exists_ : (Safe.fixRead phrase scope invariant region).Dom) →
      CountedReading invariant region judgment
        ((Safe.fixRead phrase scope invariant region).get exists_) := by
  induction phrase with
  | app _ _ _ _ => exact fun _ _ _ _ => PUnit.unit
  | force child _ => exact fun scope _ _ exists_ => countedForce child scope exists_
  | bind source body sourceRead bodyRead =>
      intro scope invariant region exists_
      have chosen := Classical.choose_spec (Safe.fixRead_bind_rest exists_)
      exact (Counted.bindContext
          (countedChild scope source (sourceRead scope invariant region)
            (Safe.fixRead_bind_source exists_))
          (Counted.extendZero chosen.1
            ((countedChild (scope.cons _) body
                (bodyRead (scope.cons _) invariant
                  (Classical.choose (Safe.fixRead_bind_rest exists_)))
                chosen.2.1).precomp
              (region.bindMap (Classical.choose (Safe.fixRead_bind_rest exists_)))))).congr
        (Induction.fixRead_bind_operator exists_ _ chosen.1 chosen.2.1 chosen.2.2)
  | sumCases scrutinee first second _ firstRead secondRead =>
      intro scope invariant region exists_
      exact (Counted.cases
          (Hom.leftRegion_measurable
            (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_)))
          ((countedChild (scope.cons _) first (firstRead (scope.cons _) invariant _)
              (Safe.fixRead_sumCases_first exists_)).precomp
            (region.leftCasesMap _))
          ((countedChild (scope.cons _) second (secondRead (scope.cons _) invariant _)
              (Safe.fixRead_sumCases_second exists_)).precomp
            (region.rightCasesMap _))).congr
        fun _ => by rw [Safe.fixRead_sumCases_get]; rfl
  | _ =>
      first
        | exact fun _ _ _ _ => PUnit.unit
        | exact fun _ _ _ exists_ => False.elim (Safe.fixRead_shape exists_)

/-- What two counted readings of one phrase agree on: at code, equal counted
laws at points that hold the same environment, whenever their counted
approximants give equal laws at points that hold the same invariant point. -/
@[reducible] def CountedAgree {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    {firstInvariant secondInvariant : Safe.Invariant state context}
    {first second : Safe.Region current} :
    (judgment : Syntax.Core.Judgment) →
      {firstReading : Safe.FixReading (result := result) firstInvariant first judgment} →
      {secondReading : Safe.FixReading (result := result) secondInvariant second judgment} →
      CountedReading firstInvariant first judgment firstReading →
      CountedReading secondInvariant second judgment secondReading →
      Prop
  | .code _ _, _, _, firstCounted, secondCounted =>
      ∀ (firstFamily : SFinite.FamilyHom firstInvariant.space
        (Space.product (Space.Types.space result) SFinite.count))
        (secondFamily : SFinite.FamilyHom secondInvariant.space
          (Space.product (Space.Types.space result) SFinite.count)),
        (∀ firstState secondState,
            Subtype.val firstState = Subtype.val secondState →
              firstFamily firstState = secondFamily secondState) →
          ∀ (firstPoint : first.space.Carrier) (secondPoint : second.space.Carrier),
            firstPoint.val = secondPoint.val →
              firstCounted.lift.operator firstFamily firstPoint =
                secondCounted.lift.operator secondFamily secondPoint
  | .val _, _, _, _, _ => True
  | .args _, _, _, _, _ => True

/-- A code child's counted reading agrees across two derivations when its own
laws and its open counted readings do. Both derivations take the same branch,
because whether the child names `again` is syntax. -/
@[trust_claim] theorem countedChild_coherent {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx}
    {firstInvariant secondInvariant : Safe.Invariant state context}
    {first second : Safe.Region current} (scope : Safe.FixScope state result context current)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    {firstOpened : Space.Values.Denotation
      (Safe.FixReading (result := result) firstInvariant first (.code grade ty))}
    {secondOpened : Space.Values.Denotation
      (Safe.FixReading (result := result) secondInvariant second (.code grade ty))}
    (firstCounted : ∀ exists_ : firstOpened.Dom, Counted (firstOpened.get exists_))
    (secondCounted : ∀ exists_ : secondOpened.Dom, Counted (secondOpened.get exists_))
    (opens : ∀ firstExists secondExists,
      CountedAgree (.code grade ty) (firstCounted firstExists) (secondCounted secondExists))
    (firstExists : (Safe.fixChild scope phrase (Safe.denoteOn phrase first) firstOpened).Dom)
    (secondExists : (Safe.fixChild scope phrase (Safe.denoteOn phrase second) secondOpened).Dom) :
    CountedAgree (.code grade ty) (countedChild scope phrase firstCounted firstExists)
      (countedChild scope phrase secondCounted secondExists) := by
  intro firstFamily secondFamily families firstPoint secondPoint same
  cases omitted : scope.omits phrase with
  | true =>
      rw [countedChild_own_lift scope phrase firstCounted omitted,
        countedChild_own_lift scope phrase secondCounted omitted]
      have own := Safe.denoteOn_coherent phrase first second
        (StateLoop.fixChild_own_dom scope phrase omitted firstExists)
        (StateLoop.fixChild_own_dom scope phrase omitted secondExists) firstPoint secondPoint same
      rw [Safe.meaningOn_eq_get, Safe.meaningOn_eq_get] at own
      exact congrArg
        (fun law =>
          SFinite.map (SFinite.tag (Space.Types.space ty) 0)
            ((Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun law))
        own
  | false =>
      rw [countedChild_opened_lift scope phrase firstCounted omitted,
        countedChild_opened_lift scope phrase secondCounted omitted]
      exact opens _ _ firstFamily secondFamily families firstPoint secondPoint same

/-- Two derivations for the same body can use different regions and
invariants. Their counted interpretations agree at points with the same
environment, provided the counted approximations agree at points representing
the same invariant state. -/
@[trust_claim] theorem countedRead_coherent {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase current judgment) :
    (scope : Safe.FixScope state result context current) →
      (firstInvariant secondInvariant : Safe.Invariant state context) →
      (first second : Safe.Region current) →
      (firstExists : (Safe.fixRead phrase scope firstInvariant first).Dom) →
      (secondExists : (Safe.fixRead phrase scope secondInvariant second).Dom) →
      CountedAgree judgment (countedRead phrase scope firstInvariant first firstExists)
        (countedRead phrase scope secondInvariant second secondExists) := by
  induction phrase with
  | app _ _ _ _ => exact fun _ _ _ _ _ _ _ => True.intro
  | force child _ =>
      intro scope firstInvariant secondInvariant first second firstExists secondExists
      have same := Safe.fixRead_force_same firstExists
      subst same
      intro firstFamily secondFamily families firstPoint secondPoint equal
      exact families _ _
        (Safe.fixRead_coherent child scope firstInvariant secondInvariant first second
          (Safe.fixRead_force_child firstExists) (Safe.fixRead_force_child secondExists) firstPoint
          secondPoint equal)
  | bind source body sourceAgree bodyAgree =>
      intro scope firstInvariant secondInvariant first second firstExists secondExists
      intro firstFamily secondFamily families firstPoint secondPoint equal
      have firstChosen := Classical.choose_spec (Safe.fixRead_bind_rest firstExists)
      have secondChosen := Classical.choose_spec (Safe.fixRead_bind_rest secondExists)
      exact Counted.bindContext_extendZero_congr_at _ _ firstChosen.1 secondChosen.1 _ _ firstFamily
        secondFamily
        (countedChild_coherent scope source _ _
          (sourceAgree scope firstInvariant secondInvariant first second) _ _ firstFamily
          secondFamily families _ _ equal)
        (firstChosen.2.2 _ firstPoint) (secondChosen.2.2 _ secondPoint) fun value _ _ =>
          countedChild_coherent (scope.cons _) body _ _
            (bodyAgree (scope.cons _) firstInvariant secondInvariant _ _) _ _ firstFamily
            secondFamily families _ _ (congrArg (Prod.mk value) equal)
  | sumCases scrutinee onLeft onRight _ leftAgree rightAgree =>
      intro scope firstInvariant secondInvariant first second firstExists secondExists
      intro firstFamily secondFamily families firstPoint secondPoint equal
      have firstScrutinee := Safe.fixRead_sumCases_scrutinee firstExists
      have secondScrutinee := Safe.fixRead_sumCases_scrutinee secondExists
      exact Safe.Region.cases_coherent equal
        (Safe.denoteOn_coherent scrutinee first second firstScrutinee secondScrutinee _ _ equal)
        (fun _ _ same =>
          countedChild_coherent (scope.cons _) onLeft _ _
            (leftAgree (scope.cons _) firstInvariant secondInvariant _ _) _ _ firstFamily
            secondFamily families _ _ same)
        (fun _ _ same =>
          countedChild_coherent (scope.cons _) onRight _ _
            (rightAgree (scope.cons _) firstInvariant secondInvariant _ _) _ _ firstFamily
            secondFamily families _ _ same)
  | _ =>
      first
        | exact fun _ _ _ _ _ _ _ => True.intro
        | exact fun _ _ _ _ _ exists_ _ => False.elim (Safe.fixRead_shape exists_)

/-- A code child's counted reading on a region. -/
@[reducible] noncomputable def readCounted {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} (scope : Safe.FixScope state result context current)
    (invariant : Safe.Invariant state context) {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty)) (region : Safe.Region current)
    (reads : (Safe.fixChild scope phrase (Safe.denoteOn phrase region)
      (Safe.fixRead phrase scope invariant region)).Dom) :
    Counted
      ((Safe.fixChild scope phrase (Safe.denoteOn phrase region)
          (Safe.fixRead phrase scope invariant region)).get
        reads) :=
  countedChild scope phrase (countedRead phrase scope invariant region) reads

section Rows

variable {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
  (scope : Safe.FixScope state result context current) (invariant : Safe.Invariant state context)

/-- A child that never names `again`, safe on a region, reads its own law there
at count zero at every counted approximant. -/
@[trust_claim] theorem countedChild_own_operator {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty)) (omitted : scope.omits phrase = true)
    {region : Safe.Region current} (safe : Safe phrase region)
    (reads : (Safe.fixChild scope phrase (Safe.denoteOn phrase region)
      (Safe.fixRead phrase scope invariant region)).Dom)
    (family : SFinite.FamilyHom invariant.space
      (Space.product (Space.Types.space result) SFinite.count))
    (point : region.space.Carrier) :
    (readCounted scope invariant phrase region reads).lift.operator family point =
      SFinite.map (SFinite.tag (Space.Types.space ty) 0)
        (Space.Monad.Laws.embed grade (Space.Types.space ty)
          (Safe.meaningOn phrase region safe point)) := by
  rw [readCounted, countedChild_own_lift scope phrase _ omitted]
  exact congrArg
    (fun reading : Hom region.space (Space.Monad.laws grade (Space.Types.space ty)) =>
      SFinite.map (SFinite.tag (Space.Types.space ty) 0)
        (Space.Monad.Laws.embed grade (Space.Types.space ty) (reading point)))
    (Safe.meaningOn_eq_get phrase region safe).symm

/-- A call of `again` reads the counted approximant at the state it names, with
the approximant's count. -/
@[trust_claim] theorem countedChild_call_operator
    (argument : Syntax.Core.Phrase current (.val state)) {region : Safe.Region current}
    (safe : Safe argument region)
    (holds : ∀ point, invariant (Safe.meaningOn argument region safe point, scope.outer point.val))
    (reads : (Safe.fixChild scope (.force (.app (.var scope.again) argument))
      (Safe.denoteOn (.force (.app (.var scope.again) argument)) region)
      (Safe.fixRead (.force (.app (.var scope.again) argument)) scope invariant region)).Dom)
    (family : SFinite.FamilyHom invariant.space
      (Space.product (Space.Types.space result) SFinite.count))
    (point : region.space.Carrier) :
    (readCounted scope invariant (.force (.app (.var scope.again) argument)) region
          reads).lift.operator
        family point =
      family ⟨(Safe.meaningOn argument region safe point, scope.outer point.val), holds point⟩ := by
  have opened := StateLoop.fixChild_opened_dom scope _ (scope.omits_call argument) reads
  rw [readCounted, countedChild_opened_lift scope _ _ (scope.omits_call argument)]
  exact congrArg family
    (Subtype.ext (Induction.fixRead_app_val (Safe.fixRead_force_child opened) safe point))

/-- A bind that names `again` reads as the counted bind of its source and its
continuation on the whole extension, so the two counts add. Which continuation
region the derivation chose does not matter. -/
@[trust_claim] theorem countedChild_bind_operator {left right : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    {region : Safe.Region current}
    (reads : (Safe.fixChild scope (.bind source body) (Safe.denoteOn (.bind source body) region)
      (Safe.fixRead (.bind source body) scope invariant region)).Dom)
    (sourceReads : (Safe.fixChild scope source (Safe.denoteOn source region)
      (Safe.fixRead source scope invariant region)).Dom)
    (bodyReads : (Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
      (Safe.fixRead body (scope.cons first) invariant (region.extend first))).Dom)
    (family : SFinite.FamilyHom invariant.space
      (Space.product (Space.Types.space result) SFinite.count))
    (point : region.space.Carrier) :
    (readCounted scope invariant (.bind source body) region reads).lift.operator family point =
      SFinite.bindCounted
        ((readCounted scope invariant source region sourceReads).lift.operator family)
        (Hom.comp
          ((readCounted (scope.cons first) invariant body (region.extend first)
              bodyReads).lift.operator
            family)
          (Hom.comp (region.extendMap first) (Space.swap _ _)))
        point := by
  have opened := StateLoop.fixChild_opened_dom scope _ named reads
  have chosen := Classical.choose_spec (Safe.fixRead_bind_rest opened)
  rw [readCounted, countedChild_opened_lift scope _ _ named]
  have unfolded : (countedRead (.bind source body) scope invariant region opened).lift =
      (Counted.bindContext
        (countedChild scope source (countedRead source scope invariant region)
          (Safe.fixRead_bind_source opened))
        (Counted.extendZero chosen.1
          ((countedChild (scope.cons first) body
              (countedRead body (scope.cons first) invariant
                (Classical.choose (Safe.fixRead_bind_rest opened)))
              chosen.2.1).precomp
            (region.bindMap (Classical.choose (Safe.fixRead_bind_rest opened)))))).lift := rfl
  refine (congrArg (fun reading => reading.operator family point) unfolded).trans ?_
  refine (congrArg (fun laws : SFinite.FamilyHom _ _ => laws point)
      (Counted.bindContext_lift_operator _ _ family)).trans
    ?_
  refine SFinite.bindCounted_congr_at _ _ _ _ rfl ?_
  refine ((countedChild scope source (countedRead source scope invariant region)
        (Safe.fixRead_bind_source opened)).null_off_region
      family chosen.1 (chosen.2.2 _ point)).mono
    ?_
  rintro ⟨value, _⟩ differ member
  apply differ
  refine (SFinite.PositiveMap.extendZero_inside chosen.1 _ family (point, value) member).trans ?_
  exact countedChild_coherent (scope.cons first) body _ _
    (countedRead_coherent body (scope.cons first) invariant invariant _ _) _ _ family family
    (fun _ _ same => congrArg family (Subtype.ext same)) _ _ rfl

/-- A case split that names `again` reads as the branch its scrutinee selects, at
the selected value beside the point, with that branch's count. -/
@[trust_claim] theorem countedChild_cases_operator {left right ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty))
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    {region : Safe.Region current} (safe : Safe scrutinee region)
    (reads : (Safe.fixChild scope (.sumCases scrutinee first second)
      (Safe.denoteOn (.sumCases scrutinee first second) region)
      (Safe.fixRead (.sumCases scrutinee first second) scope invariant region)).Dom)
    (firstReads : (Safe.fixChild (scope.cons left) first
      (Safe.denoteOn first (region.leftCases (Safe.meaningOn scrutinee region safe)))
      (Safe.fixRead first (scope.cons left) invariant
        (region.leftCases (Safe.meaningOn scrutinee region safe)))).Dom)
    (secondReads : (Safe.fixChild (scope.cons right) second
      (Safe.denoteOn second (region.rightCases (Safe.meaningOn scrutinee region safe)))
      (Safe.fixRead second (scope.cons right) invariant
        (region.rightCases (Safe.meaningOn scrutinee region safe)))).Dom)
    (family : SFinite.FamilyHom invariant.space
      (Space.product (Space.Types.space result) SFinite.count))
    (point : region.space.Carrier) :
    (∀ value (selected : Safe.meaningOn scrutinee region safe point = .inl value),
        (readCounted scope invariant (.sumCases scrutinee first second) region reads).lift.operator
            family point =
          (readCounted (scope.cons left) invariant first _ firstReads).lift.operator family
            ⟨(value, point.val), point.property, selected⟩) ∧
      (∀ value (selected : Safe.meaningOn scrutinee region safe point = .inr value),
        (readCounted scope invariant (.sumCases scrutinee first second) region reads).lift.operator
            family point =
          (readCounted (scope.cons right) invariant second _ secondReads).lift.operator family
            ⟨(value, point.val), point.property, selected⟩) := by
  have opened := StateLoop.fixChild_opened_dom scope _ named reads
  rw [readCounted, countedChild_opened_lift scope _ _ named]
  constructor
  · intro value selected
    have member : Hom.leftRegion (Safe.meaningOn scrutinee region safe) point := by
      show (Safe.meaningOn scrutinee region safe point).isLeft = true
      rw [show Safe.meaningOn scrutinee region safe point = .inl value from selected]
      rfl
    refine (SFinite.PositiveMap.cases_inside (Hom.leftRegion_measurable _) _ _ family point
        member).trans
      ?_
    exact countedChild_coherent (scope.cons left) first _ _
      (countedRead_coherent first (scope.cons left) invariant invariant _ _) _ _ family family
      (fun _ _ same => congrArg family (Subtype.ext same)) _ _
      (Prod.ext (Sum.inl.inj ((Hom.leftPayload_spec _ ⟨point, member⟩).symm.trans selected)) rfl)
  · intro value selected
    have outside : ¬Hom.leftRegion (Safe.meaningOn scrutinee region safe) point := by
      show ¬(Safe.meaningOn scrutinee region safe point).isLeft = true
      rw [show Safe.meaningOn scrutinee region safe point = .inr value from selected]
      exact Bool.false_ne_true
    refine (SFinite.PositiveMap.cases_outside (Hom.leftRegion_measurable _) _ _ family point
        outside).trans
      ?_
    exact countedChild_coherent (scope.cons right) second _ _
      (countedRead_coherent second (scope.cons right) invariant invariant _ _) _ _ family family
      (fun _ _ same => congrArg family (Subtype.ext same)) _ _
      (Prod.ext (Sum.inr.inj ((Hom.rightPayload_spec _ ⟨point, outside⟩).symm.trans selected)) rfl)

end Rows

section Fix

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}

/-- A `fix` body's reading on counted approximants over an invariant's points,
with the root activation counted. -/
@[trust_claim] noncomputable def fixCounted
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    (invariant : Safe.Invariant state context) (reads : Law.FixReads body invariant) :
    Counted (Law.fixOperator body invariant reads) :=
  ((countedChild (Safe.FixScope.root state result context) body
      (countedRead body (Safe.FixScope.root state result context) invariant invariant.body)
      reads).precomp
    invariant.entry).activated

/-- The law of a `fix`'s runs with exactly `n` activations, over an invariant's
points. -/
@[trust_claim] noncomputable def fixStratum
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    (invariant : Safe.Invariant state context) (reads : Law.FixReads body invariant) (n : Nat) :
    SFinite.FamilyHom invariant.space (Space.Types.space result) :=
  SFinite.stratum (fixCounted body invariant reads).least n

variable
  (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
    (.code .sfin result))
  (invariant : Safe.Invariant state context) (reads : Law.FixReads body invariant)

/-- No run has zero activations: the root counts. -/
@[trust_claim] theorem fixStratum_zero :
    fixStratum body invariant reads 0 = SFinite.zeroFamily _ _ :=
  Counted.stratum_activated_zero _

/-- The runs with `n + 1` activations are one read of the body, at the counted
least family, whose calls count `n`. -/
@[trust_claim] theorem fixStratum_unfold (n : Nat) :
    fixStratum body invariant reads (n + 1) =
      SFinite.stratum
        ((((countedChild (Safe.FixScope.root state result context) body
              (countedRead body (Safe.FixScope.root state result context) invariant invariant.body)
              reads).precomp
            invariant.entry).lift).operator
          (fixCounted body invariant reads).least)
        n :=
  Counted.stratum_activated_succ _ n

/-- The strata sum to the least law. -/
@[trust_claim] theorem fixStratum_sum :
    SFinite.least (Law.fixOperator body invariant reads) =
      SFinite.sum (fixStratum body invariant reads) :=
  (fixCounted body invariant reads).least_eq_sum_strata

/-- Two invariants of a body give the same strata at points that hold the same
state and environment. -/
@[trust_claim] theorem fixStratum_coherent (other : Safe.Invariant state context)
    (otherReads : Law.FixReads body other) (n : Nat) (first : invariant.space.Carrier)
    (second : other.space.Carrier) (same : first.val = second.val) :
    fixStratum body invariant reads n first = fixStratum body other otherReads n second := by
  refine congrArg (SFinite.stratumLaw _ n)
    (SFinite.least_congr_related _ _
      (fun (firstState : invariant.space.Carrier) (secondState : other.space.Carrier) =>
        firstState.val = secondState.val)
      ?_ _ _ same)
  intro firstFamily secondFamily families firstState secondState sameState
  refine congrArg (SFinite.map (SFinite.shift _ 1)) ?_
  exact countedChild_coherent (Safe.FixScope.root state result context) body _ _
    (countedRead_coherent body (Safe.FixScope.root state result context) _ _ _ _) _ _ firstFamily
    secondFamily families _ _
    (by rw [Safe.Invariant.entry_val, Safe.Invariant.entry_val, sameState])

variable {body invariant} {init : Syntax.Core.Phrase context (.val state)}
  {region : Safe.Region context}

/-- A `fix` means the sum of its strata at the initial point. -/
@[trust_claim] theorem fix_eq_sum_strata (safe : Safe (.fix init body) region)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : Law.FixReads body invariant) (point : region.space.Carrier) :
    Safe.meaningOn (.fix init body) region safe point =
      SFinite.sum (fixStratum body invariant reads) (Law.fixStart initSafe root point) := by
  rw [Law.fix_get safe invariant initSafe root reads point, fixStratum_sum]

/-- On a measurable set, a `fix` means the supremum over `N` of its first `N`
strata: the laws of its runs with fewer than `N` activations rise to it. -/
@[trust_claim] theorem fix_apply_strata (safe : Safe (.fix init body) region)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : Law.FixReads body invariant) (point : region.space.Carrier)
    {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set) :
    (Safe.meaningOn (.fix init body) region safe point).val set =
      Real.ENNReal.iSup (fun N =>
        Real.ENNReal.partialSum
          (fun n => (fixStratum body invariant reads n (Law.fixStart initSafe root point)).val set)
          N) := by
  rw [Law.fix_get safe invariant initSafe root reads point]
  exact (fixCounted body invariant reads).least_apply_strata _ measurable

/-- The same under a nonnegative test. -/
@[trust_claim] theorem fix_lintegral_strata (safe : Safe (.fix init body) region)
    (initSafe : Safe init region)
    (root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val))
    (reads : Law.FixReads body invariant) (point : region.space.Carrier)
    (test : (Space.Types.space result).Carrier → Real.ENNReal) :
    Measure.lintegral (Safe.meaningOn (.fix init body) region safe point).val test =
      Real.ENNReal.iSup (fun N =>
        Real.ENNReal.partialSum
          (fun n =>
            Measure.lintegral
              (fixStratum body invariant reads n (Law.fixStart initSafe root point)).val test)
          N) := by
  rw [Law.fix_get safe invariant initSafe root reads point]
  exact (fixCounted body invariant reads).least_lintegral_strata _ test

end Fix

end RePPL.Ch.Meaning.Fix.Strata
