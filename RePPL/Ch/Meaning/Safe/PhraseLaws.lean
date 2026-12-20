module

public import RePPL.Ch.Meaning.Safe.RegionReadings
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

namespace Region

variable {context : Syntax.Core.Ctx} {codomain : Space Space.Types.randomSource}

/-- A Boolean case split on two regions agrees at two points that hold the
same environment, when the conditions and the branches agree there. -/
@[trust_claim] theorem holds_coherent {first second : Region context}
    {firstTag : Hom first.space (Space.Types.space .bool)}
    {secondTag : Hom second.space (Space.Types.space .bool)}
    {firstThen : Hom (first.restrict (first.holds firstTag)).space codomain}
    {secondThen : Hom (second.restrict (second.holds secondTag)).space codomain}
    {firstElse : Hom (first.restrict (Measure.Set.complement (first.holds firstTag))).space
      codomain}
    {secondElse : Hom (second.restrict (Measure.Set.complement (second.holds secondTag))).space
      codomain}
    {firstPoint : first.space.Carrier} {secondPoint : second.space.Carrier}
    (same : firstPoint.val = secondPoint.val) (tags : firstTag firstPoint = secondTag secondPoint)
    (thens : ∀ firstInner secondInner,
      Subtype.val firstInner = Subtype.val secondInner →
        firstThen firstInner = secondThen secondInner)
    (elses : ∀ firstInner secondInner,
      Subtype.val firstInner = Subtype.val secondInner →
        firstElse firstInner = secondElse secondInner) :
    Hom.cases (first.holds_measurable firstTag) (Hom.comp firstThen (first.restrictMap _))
        (Hom.comp firstElse (first.restrictMap _)) firstPoint =
      Hom.cases (second.holds_measurable secondTag) (Hom.comp secondThen (second.restrictMap _))
        (Hom.comp secondElse (second.restrictMap _)) secondPoint := by
  by_cases member : firstTag firstPoint = true
  · have secondMember : secondTag secondPoint = true := tags ▸ member
    rw [Hom.cases_inside (first.holds_measurable firstTag) _ _ firstPoint member,
      Hom.cases_inside (second.holds_measurable secondTag) _ _ secondPoint secondMember]
    exact thens _ _ same
  · have secondMember : ¬secondTag secondPoint = true := tags ▸ member
    rw [Hom.cases_outside (first.holds_measurable firstTag) _ _ firstPoint member,
      Hom.cases_outside (second.holds_measurable secondTag) _ _ secondPoint secondMember]
    exact elses _ _ same

/-- A sum case split on two regions agrees at two points that hold the same
environment, when the scrutinees and the branches agree there. -/
@[trust_claim] theorem cases_coherent {left right : Syntax.Type.Ty} {first second : Region context}
    {firstTag : Hom first.space (Space.Types.space (.sum left right))}
    {secondTag : Hom second.space (Space.Types.space (.sum left right))}
    {firstLeft : Hom (first.leftCases firstTag).space codomain}
    {secondLeft : Hom (second.leftCases secondTag).space codomain}
    {firstRight : Hom (first.rightCases firstTag).space codomain}
    {secondRight : Hom (second.rightCases secondTag).space codomain}
    {firstPoint : first.space.Carrier} {secondPoint : second.space.Carrier}
    (same : firstPoint.val = secondPoint.val) (tags : firstTag firstPoint = secondTag secondPoint)
    (lefts : ∀ firstInner secondInner,
      Subtype.val firstInner = Subtype.val secondInner →
        firstLeft firstInner = secondLeft secondInner)
    (rights : ∀ firstInner secondInner,
      Subtype.val firstInner = Subtype.val secondInner →
        firstRight firstInner = secondRight secondInner) :
    Hom.cases (Hom.leftRegion_measurable firstTag)
        (Hom.comp firstLeft (first.leftCasesMap firstTag))
        (Hom.comp firstRight (first.rightCasesMap firstTag)) firstPoint =
      Hom.cases (Hom.leftRegion_measurable secondTag)
        (Hom.comp secondLeft (second.leftCasesMap secondTag))
        (Hom.comp secondRight (second.rightCasesMap secondTag)) secondPoint := by
  by_cases member : Hom.leftRegion firstTag firstPoint
  · have secondMember : Hom.leftRegion secondTag secondPoint := by
      show (secondTag secondPoint).isLeft = true
      rw [← tags]
      exact member
    rw [Hom.cases_inside (Hom.leftRegion_measurable firstTag) _ _ firstPoint member,
      Hom.cases_inside (Hom.leftRegion_measurable secondTag) _ _ secondPoint secondMember]
    apply lefts
    refine Prod.ext ?_ same
    exact Sum.inl.inj ((Hom.leftPayload_spec firstTag ⟨firstPoint, member⟩).symm.trans
      (tags.trans (Hom.leftPayload_spec secondTag ⟨secondPoint, secondMember⟩)))
  · have secondMember : ¬Hom.leftRegion secondTag secondPoint := by
      show ¬(secondTag secondPoint).isLeft = true
      rw [← tags]
      exact member
    rw [Hom.cases_outside (Hom.leftRegion_measurable firstTag) _ _ firstPoint member,
      Hom.cases_outside (Hom.leftRegion_measurable secondTag) _ _ secondPoint secondMember]
    apply rights
    refine Prod.ext ?_ same
    exact Sum.inr.inj ((Hom.rightPayload_spec firstTag ⟨firstPoint, member⟩).symm.trans
      (tags.trans (Hom.rightPayload_spec secondTag ⟨secondPoint, secondMember⟩)))

end Region

/-- What two `fix` readings of one phrase agree on, by judgment. Code readings
give equal laws at points that hold the same environment, whenever their
approximants give equal laws at points that hold the same invariant point. Call
targets name the same invariant point. -/
@[reducible, expose] def FixAgree {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    {firstInvariant secondInvariant : Invariant state context} {first second : Region current} :
    (judgment : Syntax.Core.Judgment) →
      FixReading (result := result) firstInvariant first judgment →
      FixReading (result := result) secondInvariant second judgment →
      Prop
  | .code _ _, firstReading, secondReading =>
      ∀ (firstFamily : SFinite.FamilyHom firstInvariant.space (Space.Types.space result))
        (secondFamily : SFinite.FamilyHom secondInvariant.space (Space.Types.space result)),
        (∀ firstState secondState,
            Subtype.val firstState = Subtype.val secondState →
              firstFamily firstState = secondFamily secondState) →
          ∀ (firstPoint : first.space.Carrier) (secondPoint : second.space.Carrier),
            firstPoint.val = secondPoint.val →
              firstReading.operator firstFamily firstPoint =
                secondReading.operator secondFamily secondPoint
  | .val _, firstTarget, secondTarget =>
      ∀ (firstPoint : first.space.Carrier) (secondPoint : second.space.Carrier),
        firstPoint.val = secondPoint.val →
          (firstTarget firstPoint).val = (secondTarget secondPoint).val
  | .args _, _, _ => True

/-- A `fix` body's code child agrees across two derivations when its own laws
and its open readings do. Both derivations take the same branch, because
whether the child names `again` is syntax. -/
@[trust_claim] theorem fixChild_coherent {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {firstInvariant secondInvariant : Invariant state context}
    {first second : Region current} (scope : FixScope state result context current)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    {firstOpened : Space.Values.Denotation
      (FixReading (result := result) firstInvariant first (.code grade ty))}
    {secondOpened : Space.Values.Denotation
      (FixReading (result := result) secondInvariant second (.code grade ty))}
    (owns : ∀ firstSafe secondSafe (firstPoint : first.space.Carrier)
      (secondPoint : second.space.Carrier),
      firstPoint.val = secondPoint.val →
        meaningOn phrase first firstSafe firstPoint =
          meaningOn phrase second secondSafe secondPoint)
    (opens : ∀ firstExists secondExists,
      FixAgree (result := result) (.code grade ty) (firstOpened.get firstExists)
        (secondOpened.get secondExists))
    (firstExists : (fixChild scope phrase (denoteOn phrase first) firstOpened).Dom)
    (secondExists : (fixChild scope phrase (denoteOn phrase second) secondOpened).Dom) :
    FixAgree (result := result) (.code grade ty)
      ((fixChild scope phrase (denoteOn phrase first) firstOpened).get firstExists)
      ((fixChild scope phrase (denoteOn phrase second) secondOpened).get secondExists) := by
  revert firstExists secondExists
  unfold fixChild
  split
  · intro firstExists secondExists _ _ _ firstPoint secondPoint same
    exact congrArg (Space.Monad.Laws.embed grade _).toFun
      (owns firstExists secondExists firstPoint secondPoint same)
  · exact opens

namespace Region

variable {context : Syntax.Core.Ctx}

/-- A restricted region shrinks with its region and its part. -/
@[trust_claim] theorem restrict_mono {larger smaller : Region context}
    (included : ∀ point, smaller point → larger point)
    {largerPart : Measure.Set larger.space.Carrier}
    {smallerPart : Measure.Set smaller.space.Carrier}
    (parts : ∀ (smallerPoint : smaller.space.Carrier) (largerPoint : larger.space.Carrier),
      smallerPoint.val = largerPoint.val → smallerPart smallerPoint → largerPart largerPoint) :
    ∀ point, smaller.restrict smallerPart point → larger.restrict largerPart point :=
  fun point ⟨member, inPart⟩ =>
    ⟨included point member, parts ⟨point, member⟩ ⟨point, included point member⟩ rfl inPart⟩

/-- The left payloads shrink with the region when the scrutinees agree. -/
@[trust_claim] theorem leftCases_mono {left right : Syntax.Type.Ty}
    {larger smaller : Region context} (included : ∀ point, smaller point → larger point)
    {largerTag : Hom larger.space (Space.Types.space (.sum left right))}
    {smallerTag : Hom smaller.space (Space.Types.space (.sum left right))}
    (tags : ∀ (smallerPoint : smaller.space.Carrier) (largerPoint : larger.space.Carrier),
      smallerPoint.val = largerPoint.val → smallerTag smallerPoint = largerTag largerPoint) :
    ∀ point, smaller.leftCases smallerTag point → larger.leftCases largerTag point :=
  fun _ ⟨member, payload⟩ =>
    ⟨included _ member, (tags ⟨_, member⟩ ⟨_, included _ member⟩ rfl).symm.trans payload⟩

/-- The right payloads shrink with the region when the scrutinees agree. -/
@[trust_claim] theorem rightCases_mono {left right : Syntax.Type.Ty}
    {larger smaller : Region context} (included : ∀ point, smaller point → larger point)
    {largerTag : Hom larger.space (Space.Types.space (.sum left right))}
    {smallerTag : Hom smaller.space (Space.Types.space (.sum left right))}
    (tags : ∀ (smallerPoint : smaller.space.Carrier) (largerPoint : larger.space.Carrier),
      smallerPoint.val = largerPoint.val → smallerTag smallerPoint = largerTag largerPoint) :
    ∀ point, smaller.rightCases smallerTag point → larger.rightCases largerTag point :=
  fun _ ⟨member, payload⟩ =>
    ⟨included _ member, (tags ⟨_, member⟩ ⟨_, included _ member⟩ rfl).symm.trans payload⟩

/-- The lanes shrink with the region when the tensors agree. -/
@[trust_claim] theorem lanes_mono {shape : Syntax.Type.Shape} {argument : Syntax.Type.Ty}
    {larger smaller : Region context} (included : ∀ point, smaller point → larger point)
    {largerValues : Hom larger.space (Space.Types.space (.tensor shape argument))}
    {smallerValues : Hom smaller.space (Space.Types.space (.tensor shape argument))}
    (tensors : ∀ (smallerPoint : smaller.space.Carrier) (largerPoint : larger.space.Carrier),
      smallerPoint.val = largerPoint.val → smallerValues smallerPoint = largerValues largerPoint) :
    ∀ point, smaller.lanes smallerValues point → larger.lanes largerValues point :=
  fun _ ⟨member, index, entry⟩ =>
    ⟨included _ member, index, by
      rw [← tensors ⟨_, member⟩ ⟨_, included _ member⟩ rfl]
      exact entry⟩

end Region

/-- A `fix` body's code child restricts when its own law and its open reading
do. -/
@[trust_claim] theorem fixChild_restrict {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {invariant : Invariant state context}
    {larger smaller : Region current} (scope : FixScope state result context current)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    {largerOwn : Space.Values.Denotation
      (Hom larger.space (Space.Monad.laws grade (Space.Types.space ty)))}
    {smallerOwn : Space.Values.Denotation
      (Hom smaller.space (Space.Monad.laws grade (Space.Types.space ty)))}
    {largerOpened : Space.Values.Denotation
      (FixReading (result := result) invariant larger (.code grade ty))}
    {smallerOpened : Space.Values.Denotation
      (FixReading (result := result) invariant smaller (.code grade ty))}
    (owns : largerOwn.Dom → smallerOwn.Dom) (opens : largerOpened.Dom → smallerOpened.Dom) :
    (fixChild scope phrase largerOwn largerOpened).Dom →
      (fixChild scope phrase smallerOwn smallerOpened).Dom := by
  unfold fixChild
  split
  · exact owns
  · exact opens

/-- The structural premise of a `fix` body's code child: its own premises when
it never names `again`, and its reading's otherwise. -/
@[reducible, expose] def fixChildStructural {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} (scope : FixScope state result context current)
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase current judgment)
    (own opened : Prop) : Prop :=
  if scope.omits phrase then own else opened

/-- The structural premise of a call `app again state`: the function is
`again`, and the state never names it and has its structural premises. -/
@[reducible, expose] def fixCallStructural {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} (scope : FixScope state result context current)
    {argument ty : Syntax.Type.Ty}
    (function : Syntax.Core.Phrase current (.val (.arrow argument ty))) (own : Prop)
    (omitted : Bool) : Prop :=
  match function with
  | .var boundVar =>
      (⟨_, boundVar⟩ : Σ other, Syntax.Core.Var current other) = ⟨_, scope.again⟩ ∧
        omitted = true ∧
        argument = state ∧
        own
  | _ => False

mutual

/-- The premises of the judgment that are not about any region: a fixed
`MemoResult` for each memo and a positive reading of each `fix` body. -/
@[trust_claim, expose] def Structural :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase context judgment →
      Prop
  | _, _, .var _ => True
  | _, _, .unit => True
  | _, _, .atomEq left right => Structural left ∧ Structural right
  | _, _, .indexEq left right => Structural left ∧ Structural right
  | _, _, .indexArith _ left right => Structural left ∧ Structural right
  | _, _, .literal _ _ => True
  | _, _, .nullary _ => True
  | _, _, .unary _ child => Structural child
  | _, _, .binary _ left right => Structural left ∧ Structural right
  | _, _, .pair left right => Structural left ∧ Structural right
  | _, _, .projectFirst child => Structural child
  | _, _, .projectSecond child => Structural child
  | _, _, .inl child => Structural child
  | _, _, .inr child => Structural child
  | _, _, .valueSumCases scrutinee left right =>
      Structural scrutinee ∧ Structural left ∧ Structural right
  | _, _, .lam body => Structural body
  | _, _, .app function argument => Structural function ∧ Structural argument
  | _, _, .ite condition left right => Structural condition ∧ Structural left ∧ Structural right
  | _, _, .reduce _ _ child => Structural child
  | _, _, .tabulate body => Structural body
  | _, _, .tensorIndex tensor index => Structural tensor ∧ Structural index
  | _, _, .dotGeneral _ _ _ lhs rhs => Structural lhs ∧ Structural rhs
  | _, _, .scatterAdd _ baseTensor indices updates =>
      Structural baseTensor ∧ Structural indices ∧ Structural updates
  | _, _, .roll child => Structural child
  | _, _, .unroll child _ => Structural child
  | _, _, .fold algebra tree _ => Structural tree ∧ Structural algebra
  | _, _, .argsNil => True
  | _, _, .argsCons head rest => Structural head ∧ Structural rest
  | _, _, .thunk body => Structural body
  | _, _, .ret value => Structural value
  | _, _, .prim _ arguments => Structural arguments
  | _, _, .lift body => Structural body
  | _, _, .bind source body => Structural source ∧ Structural body
  | _, _, .score weight => Structural weight
  | _, _, .sumCases scrutinee left right =>
      Structural scrutinee ∧ Structural left ∧ Structural right
  | _, _, .superpose _ body => Structural body
  | _, _, .mem (result := result) key body => Structural body ∧ Space.Memo.MemoResult key result
  | _, _, .memRec (result := result) _ _ rank body =>
      Syntax.Core.Pure rank ∧ Syntax.FirstOrder result ∧ Structural body
  | _, _, .vmap values body => Structural values ∧ Structural body
  | _, _, .force child => Structural child
  | _, _, .promote body => Structural body
  | _, _, .fail => True
  | context, _, .fix (state := state) (result := result) init body =>
      Structural init ∧
        fixChildStructural (FixScope.root state result context) body (Structural body)
          (FixStructural body (FixScope.root state result context))
  | _, _, .rankFix _ rank init body =>
      Safe rank Measure.Set.univ ∧ Structural init ∧ Structural body
  | _, _, .foldM initial step rows => Structural initial ∧ Structural step ∧ Structural rows
  | _, _, .normalizeTotal body => Structural body
termination_by structural _ _ phrase => phrase

/-- The premises of a `fix` body's reading that are not about any region. -/
@[trust_claim, expose] def FixStructural :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      Syntax.Core.Phrase current judgment →
      FixScope state result context current →
      Prop
  | _, _, _, _, _, .app function argument =>
      fun scope => fixCallStructural scope function (Structural argument) (scope.omits argument)
  | _, result, _, _, _, .force (result := ty) child =>
      fun scope => ty = result ∧ FixStructural child scope
  | _, _, _, _, _, .bind (first := first) source body =>
      fun scope =>
        fixChildStructural scope source (Structural source) (FixStructural source scope) ∧
          fixChildStructural (scope.cons first) body (Structural body)
            (FixStructural body (scope.cons first))
  | _, _, _, _, _, .sumCases (left := left) (right := right) scrutinee onLeft onRight =>
      fun scope =>
        scope.omits scrutinee = true ∧
          Structural scrutinee ∧
          fixChildStructural (scope.cons left) onLeft (Structural onLeft)
            (FixStructural onLeft (scope.cons left)) ∧
          fixChildStructural (scope.cons right) onRight (Structural onRight)
            (FixStructural onRight (scope.cons right))
  | _, _, _, _, _, _ => fun _ => False
termination_by structural _ _ _ _ _ phrase => phrase

end

/-- A `fix` body's code child on the empty region has its structural premises
when its own law and its reading there do. -/
@[trust_claim] theorem fixChild_structural {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {invariant : Invariant state context}
    {region : Region current} (scope : FixScope state result context current)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    {own : Space.Values.Denotation
      (Hom region.space (Space.Monad.laws grade (Space.Types.space ty)))}
    {opened : Space.Values.Denotation
      (FixReading (result := result) invariant region (.code grade ty))}
    {ownStructural openedStructural : Prop} (owns : own.Dom → ownStructural)
    (opens : opened.Dom → openedStructural) :
    (fixChild scope phrase own opened).Dom →
      fixChildStructural scope phrase ownStructural openedStructural := by
  unfold fixChild fixChildStructural
  split
  · exact owns
  · exact opens

/-- The converse: structural premises give the child's reading. -/
@[trust_claim] theorem fixChild_of_structural {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {invariant : Invariant state context}
    {region : Region current} (scope : FixScope state result context current)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    {own : Space.Values.Denotation
      (Hom region.space (Space.Monad.laws grade (Space.Types.space ty)))}
    {opened : Space.Values.Denotation
      (FixReading (result := result) invariant region (.code grade ty))}
    {ownStructural openedStructural : Prop} (owns : ownStructural → own.Dom)
    (opens : openedStructural → opened.Dom) :
    fixChildStructural scope phrase ownStructural openedStructural →
      (fixChild scope phrase own opened).Dom := by
  unfold fixChild fixChildStructural
  split
  · exact owns
  · exact opens

/-- The laws of a family of meanings over regions, given the premises `S` that
are not about any region. Two derivations give the same meaning at any two
points that hold the same environment; a meaning that exists on a region exists
on every subset of it; and it exists on the empty region exactly when `S` holds.
-/
@[trust_claim] structure RegionLaws {context : Syntax.Core.Ctx} {space : Space Space.Types.randomSource}
    (meaning : (region : Region context) → Space.Values.Denotation (Hom region.space space)) (S : Prop) :
    Prop where
  coherent : ∀ (first second : Region context) (firstSafe : (meaning first).Dom)
    (secondSafe : (meaning second).Dom) (firstPoint : first.space.Carrier)
    (secondPoint : second.space.Carrier), firstPoint.val = secondPoint.val →
      (meaning first).get firstSafe firstPoint = (meaning second).get secondSafe secondPoint
  restrict : ∀ {larger smaller : Region context}, (∀ point, smaller point → larger point) →
    (meaning larger).Dom → (meaning smaller).Dom
  empty : (meaning (Measure.Set.empty : Region context)).Dom ↔ S

/-- A phrase's laws: coherence, restriction and the empty domain of its meaning
on regions. -/
abbrev PhraseLaws {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) : Prop :=
  RegionLaws (denoteOn phrase) (Structural phrase)

/-- A phrase's laws from the four statements about its meaning. -/
@[trust_claim] theorem PhraseLaws.of {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment}
    (coherent : ∀ (first second : Region context) (firstSafe : Safe phrase first)
      (secondSafe : Safe phrase second) (firstPoint : first.space.Carrier)
      (secondPoint : second.space.Carrier),
      firstPoint.val = secondPoint.val →
        meaningOn phrase first firstSafe firstPoint =
          meaningOn phrase second secondSafe secondPoint)
    (restrict : ∀ {larger smaller : Region context},
      (∀ point, smaller point → larger point) → Safe phrase larger → Safe phrase smaller)
    (ofEmpty : Safe phrase (Measure.Set.empty : Region context) → Structural phrase)
    (toEmpty : Structural phrase → Safe phrase (Measure.Set.empty : Region context)) :
    PhraseLaws phrase :=
  ⟨coherent, restrict, ⟨ofEmpty, toEmpty⟩⟩

/-- Coherence read off a phrase's laws, at its meanings. -/
@[trust_claim] theorem PhraseLaws.coh {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase context judgment} (laws : PhraseLaws phrase)
    (first second : Region context) (firstSafe : Safe phrase first)
    (secondSafe : Safe phrase second) (firstPoint : first.space.Carrier)
    (secondPoint : second.space.Carrier) (same : firstPoint.val = secondPoint.val) :
    meaningOn phrase first firstSafe firstPoint = meaningOn phrase second secondSafe secondPoint :=
  laws.coherent first second firstSafe secondSafe firstPoint secondPoint same

/-- The laws of a `fix` body's reading: coherence across two invariants and two
regions, restriction at a fixed invariant, and the empty domain. -/
@[trust_claim] structure FixLaws {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase current judgment)
    (scope : FixScope state result context current) : Prop where
  coherent : ∀ (firstInvariant secondInvariant : Invariant state context)
    (first second : Region current) (firstExists : (fixRead phrase scope firstInvariant first).Dom)
    (secondExists : (fixRead phrase scope secondInvariant second).Dom),
    FixAgree (result := result) judgment
      ((fixRead phrase scope firstInvariant first).get firstExists)
      ((fixRead phrase scope secondInvariant second).get secondExists)
  restrict : ∀ (invariant : Invariant state context) {larger smaller : Region current},
    (∀ point, smaller point → larger point) →
      (fixRead phrase scope invariant larger).Dom → (fixRead phrase scope invariant smaller).Dom
  empty : ∀ invariant : Invariant state context,
    (fixRead phrase scope invariant (Measure.Set.empty : Region current)).Dom ↔
      FixStructural phrase scope

/-- A `fix` body's reading's laws at every scope, from the four statements. -/
@[trust_claim] theorem FixLaws.of {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase current judgment}
    (coherent : ∀ (scope : FixScope state result context current)
      (firstInvariant secondInvariant : Invariant state context) (first second : Region current)
      (firstExists : (fixRead phrase scope firstInvariant first).Dom)
      (secondExists : (fixRead phrase scope secondInvariant second).Dom),
      FixAgree (result := result) judgment
        ((fixRead phrase scope firstInvariant first).get firstExists)
        ((fixRead phrase scope secondInvariant second).get secondExists))
    (restrict : ∀ (scope : FixScope state result context current)
      (invariant : Invariant state context) {larger smaller : Region current},
      (∀ point, smaller point → larger point) →
        (fixRead phrase scope invariant larger).Dom →
        (fixRead phrase scope invariant smaller).Dom)
    (ofEmpty : ∀ (scope : FixScope state result context current)
      (invariant : Invariant state context),
      (fixRead phrase scope invariant (Measure.Set.empty : Region current)).Dom →
        FixStructural phrase scope)
    (toEmpty : ∀ (scope : FixScope state result context current)
      (invariant : Invariant state context),
      FixStructural phrase scope →
        (fixRead phrase scope invariant (Measure.Set.empty : Region current)).Dom)
    (scope : FixScope state result context current) : FixLaws phrase scope :=
  ⟨coherent scope, restrict scope,
    fun invariant => ⟨ofEmpty scope invariant, toEmpty scope invariant⟩⟩

/-- A meaning that exists everywhere, read pointwise in the environment. -/
@[trust_claim] theorem RegionLaws.total {context : Syntax.Core.Ctx}
    {space : Space Space.Types.randomSource}
    (value : (region : Region context) → Hom region.space space)
    (agree : ∀ (first second : Region context) (firstPoint : first.space.Carrier)
      (secondPoint : second.space.Carrier),
      firstPoint.val = secondPoint.val → value first firstPoint = value second secondPoint) :
    RegionLaws (fun region => .total (value region)) True :=
  ⟨fun first second _ _ firstPoint secondPoint same =>
      agree first second firstPoint secondPoint same,
    fun _ _ => trivial, ⟨fun _ => trivial, fun _ => trivial⟩⟩

/-- A child's meaning followed by a morphism. -/
@[trust_claim] theorem RegionLaws.map {context : Syntax.Core.Ctx}
    {source target : Space Space.Types.randomSource}
    {meaning : (region : Region context) → Space.Values.Denotation (Hom region.space source)}
    {S : Prop} (function : Hom source target) (laws : RegionLaws meaning S) :
    RegionLaws (fun region => (meaning region).map fun child => Hom.comp function child) S :=
  ⟨fun first second firstSafe secondSafe firstPoint secondPoint same =>
      congrArg function
        (laws.coherent first second firstSafe secondSafe firstPoint secondPoint same),
    laws.restrict, laws.empty⟩

/-- A child's meaning followed by two morphisms. -/
@[trust_claim] theorem RegionLaws.mapComp {context : Syntax.Core.Ctx}
    {source middle target : Space Space.Types.randomSource}
    {meaning : (region : Region context) → Space.Values.Denotation (Hom region.space source)}
    {S : Prop} (outer : Hom middle target) (inner : Hom source middle)
    (laws : RegionLaws meaning S) :
    RegionLaws
      (fun region => (meaning region).map fun child => Hom.comp outer (Hom.comp inner child)) S :=
  ⟨fun first second firstSafe secondSafe firstPoint secondPoint same =>
      congrArg (fun value => outer (inner value))
        (laws.coherent first second firstSafe secondSafe firstPoint secondPoint same),
    laws.restrict, laws.empty⟩

/-- Two children's meanings, paired. -/
@[trust_claim] theorem RegionLaws.pair {context : Syntax.Core.Ctx}
    {leftSpace rightSpace : Space Space.Types.randomSource}
    {left : (region : Region context) → Space.Values.Denotation (Hom region.space leftSpace)}
    {right : (region : Region context) → Space.Values.Denotation (Hom region.space rightSpace)}
    {leftPremises rightPremises : Prop} (leftLaws : RegionLaws left leftPremises)
    (rightLaws : RegionLaws right rightPremises) :
    RegionLaws
      (fun region =>
        Space.Values.Denotation.map2 (left region) (right region) fun left right =>
          Space.pair left right)
      (leftPremises ∧ rightPremises) :=
  ⟨fun first second firstSafe secondSafe firstPoint secondPoint same =>
      congr
        (congrArg Prod.mk
          (leftLaws.coherent first second firstSafe.1 secondSafe.1 firstPoint secondPoint same))
        (rightLaws.coherent first second firstSafe.2 secondSafe.2 firstPoint secondPoint same),
    fun included safe => ⟨leftLaws.restrict included safe.1, rightLaws.restrict included safe.2⟩,
    and_congr leftLaws.empty rightLaws.empty⟩

/-- Two children's meanings, paired and followed by a morphism. -/
@[trust_claim] theorem RegionLaws.map2 {context : Syntax.Core.Ctx}
    {leftSpace rightSpace target : Space Space.Types.randomSource}
    {left : (region : Region context) → Space.Values.Denotation (Hom region.space leftSpace)}
    {right : (region : Region context) → Space.Values.Denotation (Hom region.space rightSpace)}
    {leftPremises rightPremises : Prop} (function : Hom (Space.product leftSpace rightSpace) target)
    (leftLaws : RegionLaws left leftPremises) (rightLaws : RegionLaws right rightPremises) :
    RegionLaws
      (fun region =>
        Space.Values.Denotation.map2 (left region) (right region) fun left right =>
          Hom.comp function (Space.pair left right))
      (leftPremises ∧ rightPremises) :=
  RegionLaws.map
    (meaning := fun region =>
      Space.Values.Denotation.map2 (left region) (right region) fun left right =>
        Space.pair left right)
    function (RegionLaws.pair leftLaws rightLaws)

mutual

/-- Prove coherence, restriction and the characterization of safety on the
empty region together by structural recursion. For each constructor we use the
three results for its children. -/
@[trust_claim] theorem phrase_laws :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      PhraseLaws phrase
  | _, _, .var boundVar =>
      RegionLaws.total _ fun _ _ _ _ same => congrArg (Space.Types.lookup boundVar) same
  | _, _, .unit => RegionLaws.total _ fun _ _ _ _ _ => rfl
  | _, _, .atomEq left right => RegionLaws.map2 _ (phrase_laws left) (phrase_laws right)
  | _, _, .indexEq left right => RegionLaws.map2 _ (phrase_laws left) (phrase_laws right)
  | _, _, .indexArith _ left right => RegionLaws.map2 _ (phrase_laws left) (phrase_laws right)
  | _, _, .literal _ _ => RegionLaws.total _ fun _ _ _ _ _ => rfl
  | _, _, .nullary _ => RegionLaws.total _ fun _ _ _ _ _ => rfl
  | _, _, .unary _ child => RegionLaws.map _ (phrase_laws child)
  | _, _, .binary _ left right => RegionLaws.map2 _ (phrase_laws left) (phrase_laws right)
  | _, _, .pair left right => RegionLaws.pair (phrase_laws left) (phrase_laws right)
  | _, _, .projectFirst child => RegionLaws.map _ (phrase_laws child)
  | _, _, .projectSecond child => RegionLaws.map _ (phrase_laws child)
  | _, _, .inl child => RegionLaws.map _ (phrase_laws child)
  | _, _, .inr child => RegionLaws.map _ (phrase_laws child)
  | _, _, .valueSumCases scrutinee left right =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (valueSumCasesOn_apply scrutinee left right firstSafe firstSafe.valueSumCases_scrutinee
              firstSafe.valueSumCases_first firstSafe.valueSumCases_second firstPoint).trans <|
            (Region.cases_coherent same
                ((phrase_laws scrutinee).coh first second firstSafe.valueSumCases_scrutinee
                  secondSafe.valueSumCases_scrutinee _ _ same)
                (fun _ _ equal =>
                  (phrase_laws left).coh _ _ firstSafe.valueSumCases_first
                    secondSafe.valueSumCases_first _ _ equal)
                (fun _ _ equal =>
                  (phrase_laws right).coh _ _ firstSafe.valueSumCases_second
                    secondSafe.valueSumCases_second _ _ equal)).trans
              (valueSumCasesOn_apply scrutinee left right secondSafe
                secondSafe.valueSumCases_scrutinee secondSafe.valueSumCases_first
                secondSafe.valueSumCases_second secondPoint).symm)
        (@fun larger smaller => fun included safe =>
          let tag := (phrase_laws scrutinee).restrict included safe.valueSumCases_scrutinee
          let tags := fun smallerPoint largerPoint same =>
            (phrase_laws scrutinee).coh smaller larger tag safe.valueSumCases_scrutinee smallerPoint
              largerPoint same
          Safe.valueSumCasesOn tag
            ((phrase_laws left).restrict (Region.leftCases_mono included tags) safe.valueSumCases_first)
            ((phrase_laws right).restrict (Region.rightCases_mono included tags) safe.valueSumCases_second))
        (fun given =>
          ⟨(phrase_laws scrutinee).empty.mp given.valueSumCases_scrutinee,
            (phrase_laws left).empty.mp ((phrase_laws left).restrict
              (fun _ member => False.elim member) given.valueSumCases_first),
            (phrase_laws right).empty.mp ((phrase_laws right).restrict
              (fun _ member => False.elim member) given.valueSumCases_second)⟩)
        (fun given =>
          have first := (phrase_laws scrutinee).empty.mpr given.1
          Safe.valueSumCasesOn first
            ((phrase_laws left).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws left).empty.mpr given.2.1))
            ((phrase_laws right).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws right).empty.mpr given.2.2)))
  | _, _, .lam (argument := argument) body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          Hom.ext fun value =>
            (lamOn_apply body firstSafe firstSafe.lam_body firstPoint value).trans <|
              ((phrase_laws body).coh (first.extend argument) (second.extend argument)
                  firstSafe.lam_body secondSafe.lam_body _ _ (congrArg (Prod.mk value) same)).trans
                (lamOn_apply body secondSafe secondSafe.lam_body secondPoint value).symm)
        (@fun _ _ => fun included safe =>
          Safe.lamOn ((phrase_laws body).restrict (fun point member => included point.2 member) safe.lam_body))
        (fun given =>
          (phrase_laws body).empty.mp
            ((phrase_laws body).restrict (fun _ member => False.elim member) given.lam_body))
        (fun given =>
          Safe.lamOn ((phrase_laws body).restrict (fun _ member => False.elim member)
            ((phrase_laws body).empty.mpr given)))
  | _, _, .app function argument => RegionLaws.map2 _ (phrase_laws function) (phrase_laws argument)
  | _, _, .ite condition left right =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (iteOn_apply condition left right firstSafe firstSafe.ite_condition firstSafe.ite_first
              firstSafe.ite_second firstPoint).trans <|
            (Region.holds_coherent same
                ((phrase_laws condition).coh first second firstSafe.ite_condition
                  secondSafe.ite_condition _ _ same)
                (fun _ _ equal =>
                  (phrase_laws left).coh _ _ firstSafe.ite_first secondSafe.ite_first _ _ equal)
                (fun _ _ equal =>
                  (phrase_laws right).coh _ _ firstSafe.ite_second secondSafe.ite_second _ _
                    equal)).trans
              (iteOn_apply condition left right secondSafe secondSafe.ite_condition
                secondSafe.ite_first secondSafe.ite_second secondPoint).symm)
        (@fun larger smaller => fun included safe =>
          let tag := (phrase_laws condition).restrict included safe.ite_condition
          let tags := fun smallerPoint largerPoint same =>
            (phrase_laws condition).coh smaller larger tag safe.ite_condition smallerPoint largerPoint
              same
          Safe.iteOn tag
            ((phrase_laws left).restrict (Region.restrict_mono included
              fun smallerPoint largerPoint same holds =>
                (tags smallerPoint largerPoint same).symm.trans holds) safe.ite_first)
            ((phrase_laws right).restrict (Region.restrict_mono included
              fun smallerPoint largerPoint same holds =>
                fun largerHolds => holds ((tags smallerPoint largerPoint same).trans largerHolds))
              safe.ite_second))
        (fun given =>
          ⟨(phrase_laws condition).empty.mp given.ite_condition,
            (phrase_laws left).empty.mp
              ((phrase_laws left).restrict (fun _ member => False.elim member) given.ite_first),
            (phrase_laws right).empty.mp
              ((phrase_laws right).restrict (fun _ member => False.elim member) given.ite_second)⟩)
        (fun given =>
          have first := (phrase_laws condition).empty.mpr given.1
          Safe.iteOn first
            ((phrase_laws left).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws left).empty.mpr given.2.1))
            ((phrase_laws right).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws right).empty.mpr given.2.2)))
  | _, _, .reduce _ _ child => RegionLaws.map _ (phrase_laws child)
  | _, _, .tabulate (shape := shape) body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          Hom.ext fun value =>
            (tabulateOn_apply body firstSafe firstSafe.tabulate_body firstPoint value).trans <|
              ((phrase_laws body).coh (first.extend (.index shape)) (second.extend (.index shape))
                  firstSafe.tabulate_body secondSafe.tabulate_body _ _
                  (congrArg (Prod.mk value) same)).trans
                (tabulateOn_apply body secondSafe secondSafe.tabulate_body secondPoint value).symm)
        (@fun _ _ => fun included safe =>
          Safe.tabulateOn
            ((phrase_laws body).restrict (fun point member => included point.2 member) safe.tabulate_body))
        (fun given =>
          (phrase_laws body).empty.mp
            ((phrase_laws body).restrict (fun _ member => False.elim member) given.tabulate_body))
        (fun given =>
          Safe.tabulateOn ((phrase_laws body).restrict (fun _ member => False.elim member)
            ((phrase_laws body).empty.mpr given)))
  | _, _, .tensorIndex tensor index => RegionLaws.map2 _ (phrase_laws tensor) (phrase_laws index)
  | _, _, .dotGeneral _ _ _ lhs rhs => RegionLaws.map2 _ (phrase_laws lhs) (phrase_laws rhs)
  | _, _, .scatterAdd _ baseTensor indices updates =>
      RegionLaws.map2 _ (phrase_laws baseTensor)
        (RegionLaws.pair (phrase_laws indices) (phrase_laws updates))
  | _, _, .roll child => RegionLaws.map _ (phrase_laws child)
  | _, _, .unroll child ⟨rfl⟩ => RegionLaws.map _ (phrase_laws child)
  | _, _, .fold algebra tree ⟨rfl⟩ => RegionLaws.map2 _ (phrase_laws tree) (phrase_laws algebra)
  | _, _, .argsNil => RegionLaws.total _ fun _ _ _ _ _ => rfl
  | _, _, .argsCons head rest => RegionLaws.pair (phrase_laws head) (phrase_laws rest)
  | _, _, .thunk body => phrase_laws body
  | _, _, .ret value => RegionLaws.map _ (phrase_laws value)
  | _, _, .prim _ arguments => RegionLaws.map _ (phrase_laws arguments)
  | _, _, .lift body => RegionLaws.map _ (phrase_laws body)
  | _, _, .bind (left := left) (right := right) source body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (bindOn_apply source body firstSafe firstPoint).trans <|
            (glueSequence_congr_at left right _ _
                (Classical.choose_spec (bind_safe_witness firstSafe).2).1
                (Classical.choose_spec (bind_safe_witness secondSafe).2).1 _ _
                (Classical.choose_spec (bind_safe_witness firstSafe).2).2.2
                (Classical.choose_spec (bind_safe_witness secondSafe).2).2.2
                ((phrase_laws source).coh first second firstSafe.bind_source secondSafe.bind_source
                  _ _ same)
                fun value firstMember secondMember =>
                  (phrase_laws body).coh _ _ _ _ _ _ (congrArg (Prod.mk value) same)).trans
              (bindOn_apply source body secondSafe secondPoint).symm)
        (@fun larger smaller => fun included safe => by
          obtain ⟨sourceSafe, continuation, measurable, bodySafe, massInside⟩ :=
            bind_safe_witness safe
          refine bind_safe_on source body ((phrase_laws source).restrict included sourceSafe) continuation
            (Region.bindRegion_restrict included measurable) bodySafe ?_
          intro point
          have same := (phrase_laws source).coh smaller larger
            ((phrase_laws source).restrict included sourceSafe) sourceSafe point
            ⟨point.val, included _ point.property⟩ rfl
          have outside := massInside ⟨point.val, included _ point.property⟩
          unfold SFinite.safe at outside ⊢
          exact (congrArg (fun law => ((Space.Monad.Laws.embed _ _).toFun law).val
            (Measure.Set.complement (SFinite.regionSection (larger.bindRegion continuation)
              ⟨point.val, included _ point.property⟩))) same).trans outside)
        (fun given =>
          ⟨(phrase_laws source).empty.mp given.bind_source,
            (phrase_laws body).empty.mp ((phrase_laws body).restrict
              (fun _ member => False.elim member)
              (Classical.choose_spec (bind_safe_witness given).2).2.1)⟩)
        (fun given =>
          have first := (phrase_laws source).empty.mpr given.1
          bind_safe_on source body first Measure.Set.empty
            (Region.bindRegion_measurable _ (Space.Types.environment _).toMeasurable.empty)
            ((phrase_laws body).empty.mpr given.2) fun point => False.elim point.property)
  | _, _, .score weight => RegionLaws.map _ (phrase_laws weight)
  | _, _, .sumCases scrutinee left right =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (sumCasesOn_apply scrutinee left right firstSafe firstSafe.sumCases_scrutinee
              firstSafe.sumCases_first firstSafe.sumCases_second firstPoint).trans <|
            (Region.cases_coherent same
                ((phrase_laws scrutinee).coh first second firstSafe.sumCases_scrutinee
                  secondSafe.sumCases_scrutinee _ _ same)
                (fun _ _ equal =>
                  (phrase_laws left).coh _ _ firstSafe.sumCases_first secondSafe.sumCases_first _ _
                    equal)
                (fun _ _ equal =>
                  (phrase_laws right).coh _ _ firstSafe.sumCases_second secondSafe.sumCases_second _
                    _ equal)).trans
              (sumCasesOn_apply scrutinee left right secondSafe secondSafe.sumCases_scrutinee
                secondSafe.sumCases_first secondSafe.sumCases_second secondPoint).symm)
        (@fun larger smaller => fun included safe =>
          let tag := (phrase_laws scrutinee).restrict included safe.sumCases_scrutinee
          let tags := fun smallerPoint largerPoint same =>
            (phrase_laws scrutinee).coh smaller larger tag safe.sumCases_scrutinee smallerPoint
              largerPoint same
          Safe.sumCases tag
            ((phrase_laws left).restrict (Region.leftCases_mono included tags) safe.sumCases_first)
            ((phrase_laws right).restrict (Region.rightCases_mono included tags) safe.sumCases_second))
        (fun given =>
          ⟨(phrase_laws scrutinee).empty.mp given.sumCases_scrutinee,
            (phrase_laws left).empty.mp ((phrase_laws left).restrict
              (fun _ member => False.elim member) given.sumCases_first),
            (phrase_laws right).empty.mp ((phrase_laws right).restrict
              (fun _ member => False.elim member) given.sumCases_second)⟩)
        (fun given =>
          have first := (phrase_laws scrutinee).empty.mpr given.1
          Safe.sumCases first
            ((phrase_laws left).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws left).empty.mpr given.2.1))
            ((phrase_laws right).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws right).empty.mpr given.2.2)))
  | _, _, .superpose (index := index) countable body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (superposeOn_apply countable body firstSafe firstPoint).trans <|
            (Space.Countable.superposeValue_congr_at countable _ _ fun value =>
                (phrase_laws body).coh (first.extend index) (second.extend index)
                  firstSafe.superpose_body secondSafe.superpose_body _ _
                  (congrArg (Prod.mk value) same)).trans
              (superposeOn_apply countable body secondSafe secondPoint).symm)
        (@fun _ _ => fun included safe =>
          Safe.superpose _
            ((phrase_laws body).restrict (fun point member => included point.2 member) safe.superpose_body))
        (fun given =>
          (phrase_laws body).empty.mp
            ((phrase_laws body).restrict (fun _ member => False.elim member) given.superpose_body))
        (fun given =>
          Safe.superpose _
            ((phrase_laws body).restrict (fun _ member => False.elim member)
              ((phrase_laws body).empty.mpr given)))
  | _, _, .mem (key := key) keyEvidence body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (memOn_apply keyEvidence body firstSafe firstPoint).trans <|
            (Space.Memo.selectedMemValue_congr_at keyEvidence firstSafe.mem_evidence _ _
                fun value =>
                  (phrase_laws body).coh (first.extend key) (second.extend key) firstSafe.mem_body
                    secondSafe.mem_body _ _ (congrArg (Prod.mk value) same)).trans
              (memOn_apply keyEvidence body secondSafe secondPoint).symm)
        (@fun _ _ => fun included safe =>
          Safe.memOn _ ((phrase_laws body).restrict (fun point member => included point.2 member) safe.mem_body)
            safe.mem_evidence)
        (fun given =>
          ⟨(phrase_laws body).empty.mp
              ((phrase_laws body).restrict (fun _ member => False.elim member) given.mem_body),
            given.mem_evidence⟩)
        (fun given =>
          Safe.memOn _
            ((phrase_laws body).restrict (fun _ member => False.elim member)
              ((phrase_laws body).empty.mpr given.1))
            given.2)
  | _, _, .memRec (key := key) (result := result) keyEvidence order rank body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (memRecOn_apply keyEvidence order rank body firstSafe firstPoint).trans <|
            (Space.RecursiveMemo.value_congr_at keyEvidence firstSafe.memRec_evidence
              (order.order Carrier.Base.base) (fun key => rank.evalV Carrier.Base.base (key, ())) _ _
              fun value lower =>
                (phrase_laws body).coh _ _ firstSafe.memRec_body secondSafe.memRec_body _ _
                  (congrArg (fun environment => (value, lower, environment)) same)).trans
              (memRecOn_apply keyEvidence order rank body secondSafe secondPoint).symm)
        (@fun _ _ => fun included safe =>
          Safe.memRecOn _ _ safe.memRec_rank safe.memRec_evidence
            ((phrase_laws body).restrict (fun point member => included point.2.2 member)
              safe.memRec_body))
        (fun given =>
          ⟨given.memRec_rank, given.memRec_evidence,
            (phrase_laws body).empty.mp
              ((phrase_laws body).restrict (fun _ member => False.elim member) given.memRec_body)⟩)
        (fun given =>
          Safe.memRecOn _ _ given.1 given.2.1
            ((phrase_laws body).restrict (fun _ member => False.elim member)
              ((phrase_laws body).empty.mpr given.2.2)))
  | _, _, .vmap (shape := shape) (argument := argument) (result := result) (grade := grade) values body =>
      PhraseLaws.of (fun first second firstSafe secondSafe firstPoint secondPoint same => by
          have tensors := (phrase_laws values).coh first second firstSafe.vmap_values
            secondSafe.vmap_values _ _ same
          refine (vmapOn_apply values body firstSafe firstPoint).trans
            (Eq.trans ?_ (vmapOn_apply values body secondSafe secondPoint).symm)
          exact congrArg (Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)).toFun
            (Space.Tensor.Laws.product_congr_at grade shape _ _ fun index =>
              (phrase_laws body).coh _ _ firstSafe.vmap_body secondSafe.vmap_body _ _
                (Prod.ext
                  (congrArg
                    (fun tensor : (Space.Types.space (.tensor shape argument)).Carrier =>
                      Space.evaluate _ _ (tensor, index))
                    tensors)
                  same))) (@fun larger smaller => fun included safe =>
                    let tensor := (phrase_laws values).restrict included safe.vmap_values
                    Safe.vmap tensor ((phrase_laws body).restrict (Region.lanes_mono included
                      fun smallerPoint largerPoint same =>
                        (phrase_laws values).coh smaller larger tensor safe.vmap_values smallerPoint
                          largerPoint same)
                      safe.vmap_body))
        (fun given =>
          ⟨(phrase_laws values).empty.mp given.vmap_values,
            (phrase_laws body).empty.mp
              ((phrase_laws body).restrict (fun _ member => False.elim member) given.vmap_body)⟩)
        (fun given =>
          have first := (phrase_laws values).empty.mpr given.1
          Safe.vmap first
            ((phrase_laws body).restrict (fun _ ⟨member, _⟩ => False.elim member)
              ((phrase_laws body).empty.mpr given.2)))
  | _, _, .force child => phrase_laws child
  | _, _, .rankFix (state := state) (result := result) (grade := grade) order rank init body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (rankFixOn_apply order rank init body firstSafe firstPoint).trans <|
            (Space.Ranking.rankFixValue_congr_at order grade
                (fun current =>
                  (phrase_laws rank).coh _ _ firstSafe.rankFix_rank secondSafe.rankFix_rank _ _
                    rfl)
                ((phrase_laws init).coh first second firstSafe.rankFix_init
                  secondSafe.rankFix_init _ _ same)
                (fun current handle =>
                  (phrase_laws body).coh _ _ firstSafe.rankFix_body secondSafe.rankFix_body _ _
                    (congrArg (Prod.mk current) (congrArg (Prod.mk handle) same)))).trans
              (rankFixOn_apply order rank init body secondSafe secondPoint).symm)
        (@fun _ _ => fun included safe =>
          Safe.rankFixOn order safe.rankFix_rank
            ((phrase_laws init).restrict included safe.rankFix_init)
            ((phrase_laws body).restrict (fun point member => included point.2.2 member)
              safe.rankFix_body))
        (fun given =>
          ⟨given.rankFix_rank, (phrase_laws init).empty.mp given.rankFix_init,
            (phrase_laws body).empty.mp
              ((phrase_laws body).restrict (fun _ member => False.elim member)
                given.rankFix_body)⟩)
        (fun given =>
          Safe.rankFixOn order given.1 ((phrase_laws init).empty.mpr given.2.1)
            ((phrase_laws body).restrict (fun _ member => False.elim member)
              ((phrase_laws body).empty.mpr given.2.2)))
  | _, _, .foldM (element := element) (state := state) (grade := grade) initial step rows =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          (foldMOn_apply initial step rows firstSafe firstPoint).trans <|
            (Space.Fold.foldM_congr_at grade
                ((phrase_laws initial).coh first second firstSafe.foldM_initial
                  secondSafe.foldM_initial _ _ same)
                ((phrase_laws rows).coh first second firstSafe.foldM_rows secondSafe.foldM_rows
                  _ _ same)
                (fun head current =>
                  (phrase_laws step).coh _ _ firstSafe.foldM_step secondSafe.foldM_step _ _
                    (congrArg (Prod.mk head) (congrArg (Prod.mk current) same)))).trans
              (foldMOn_apply initial step rows secondSafe secondPoint).symm)
        (@fun _ _ => fun included safe =>
          Safe.foldM ((phrase_laws initial).restrict included safe.foldM_initial)
            ((phrase_laws step).restrict (fun point member => included point.2.2 member)
              safe.foldM_step)
            ((phrase_laws rows).restrict included safe.foldM_rows))
        (fun given =>
          ⟨(phrase_laws initial).empty.mp given.foldM_initial,
            (phrase_laws step).empty.mp
              ((phrase_laws step).restrict (fun _ member => False.elim member) given.foldM_step),
            (phrase_laws rows).empty.mp given.foldM_rows⟩)
        (fun given =>
          Safe.foldM ((phrase_laws initial).empty.mpr given.1)
            ((phrase_laws step).restrict (fun _ member => False.elim member)
              ((phrase_laws step).empty.mpr given.2.1))
            ((phrase_laws rows).empty.mpr given.2.2))
  | _, _, .promote body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          SFinite.ofProbability_injective <|
            (promoteOn_apply body firstSafe firstSafe.promote_body firstPoint).trans <|
            ((phrase_laws body).coh first second firstSafe.promote_body secondSafe.promote_body _ _
                same).trans
              (promoteOn_apply body secondSafe secondSafe.promote_body secondPoint).symm)
        (@fun larger smaller => fun included safe =>
          have restricted := (phrase_laws body).restrict included safe.promote_body
          Safe.promoteOn restricted fun point => by
            rw [(phrase_laws body).coh smaller larger restricted safe.promote_body point
              ⟨point.val, included _ point.property⟩ rfl]
            exact safe.promote_probability _)
        (fun given => (phrase_laws body).empty.mp given.promote_body) (fun given =>
          Safe.promoteOn ((phrase_laws body).empty.mpr given) fun point =>
            False.elim point.property)
  | _, _, .fail => RegionLaws.total _ fun _ _ _ _ _ => rfl
  | context, _, .fix (state := state) (result := result) init body =>
      PhraseLaws.of (fun first second firstSafe secondSafe firstPoint secondPoint same => by
          refine (fixOn_apply init body firstSafe firstPoint).trans
            (Eq.trans ?_ (fixOn_apply init body secondSafe secondPoint).symm)
          refine SFinite.least_congr_related _ _
            (fun (firstState : (Classical.choose firstSafe.fix_held).space.Carrier) (secondState :
              (Classical.choose secondSafe.fix_held).space.Carrier) =>
                firstState.val = secondState.val)
            ?_ _ _
            (Prod.ext
              ((phrase_laws init).coh first second firstSafe.fix_init secondSafe.fix_init _ _ same)
              same)
          intro firstFamily secondFamily families firstState secondState sameState
          exact fixChild_coherent (FixScope.root state result context) body
            ((phrase_laws body).coh _ _)
            ((fixRead_laws body (FixScope.root state result context)).coherent _ _ _ _) _ _
            firstFamily secondFamily families _ _
            (by rw [Invariant.entry_val, Invariant.entry_val, sameState]))
        (@fun larger smaller => fun included safe =>
          have restricted := (phrase_laws init).restrict included safe.fix_init
          Safe.fixOn restricted (by
            obtain ⟨invariant, measurable, root, reading⟩ := safe.fix_held
            refine ⟨invariant, measurable.restrict included, fun point => ?_, reading⟩
            simp only [← Hom.apply.eq_def]
            rw [← meaningOn_eq_get, (phrase_laws init).coh smaller larger restricted safe.fix_init
              point ⟨point.val, included _ point.property⟩ rfl]
            exact root _)) (fun given => by
              obtain ⟨invariant, _, _, reading⟩ := given.fix_held
              refine ⟨(phrase_laws init).empty.mp given.fix_init, ?_⟩
              exact fixChild_structural (FixScope.root state result context) body
                (fun own =>
                  (phrase_laws body).empty.mp
                    ((phrase_laws body).restrict (fun _ member => False.elim member) own))
                (fun opened =>
                  ((fixRead_laws body (FixScope.root state result context)).empty invariant).mp
                    ((fixRead_laws body _).restrict invariant (fun _ member => False.elim member)
                      opened))
                (fixChild_restrict (FixScope.root state result context) body
                  ((phrase_laws body).restrict (fun _ member => False.elim member))
                  ((fixRead_laws body _).restrict invariant (fun _ member => False.elim member))
                  reading)) (fun given =>
                    have first := (phrase_laws init).empty.mpr given.1
                    Safe.fixOn first
                      ⟨Measure.Set.empty, Invariant.measurableOver_empty _,
                        fun point => False.elim point.property,
                        fixChild_restrict (FixScope.root state result context) body
                          ((phrase_laws body).restrict (fun _ member => False.elim member))
                          ((fixRead_laws body _).restrict _ (fun _ member => False.elim member))
                          (fixChild_of_structural (FixScope.root state result context) body
                            ((phrase_laws body).empty.mpr)
                            (((fixRead_laws body (FixScope.root state result context)).empty
                              Measure.Set.empty).mpr)
                            given.2)⟩)
  | _, _, .normalizeTotal body =>
      PhraseLaws.of
        (fun first second firstSafe secondSafe firstPoint secondPoint same =>
          congrArg (fun answer => Space.Monad.Laws.unit .prob _ (normalizedValue _ answer))
            (SFinite.normalizeTotal_congr_at _ _
              ((phrase_laws body).coh first second firstSafe secondSafe _ _ same)))
        (@fun _ _ => fun included safe =>
          Safe.normalizeTotal ((phrase_laws body).restrict included safe.normalizeTotal_body))
        (fun given => (phrase_laws body).empty.mp given.normalizeTotal_body)
        (fun given => Safe.normalizeTotal ((phrase_laws body).empty.mpr given))
termination_by structural _ _ phrase => phrase

/-- The same recursion proves the three properties for readings of a `fix`
body. -/
@[trust_claim] theorem fixRead_laws :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : FixScope state result context current) →
      FixLaws phrase scope
  | _, _, _, _, _, .app function argument =>
      FixLaws.of (fun scope _ _ first second firstExists secondExists => by
          cases function with
          | var boundVar =>
              obtain ⟨_, _, sameState, firstValue, _⟩ := firstExists
              obtain ⟨_, _, _, secondValue, _⟩ := secondExists
              subst sameState
              intro firstPoint secondPoint same
              exact Prod.ext
                ((phrase_laws argument).coh first second firstValue secondValue _ _ same)
                (congrArg scope.outer.toFun same)
          | _ => exact False.elim firstExists)
        (@fun scope invariant larger smaller included exists_ => by
          cases function with
          | var boundVar =>
              obtain ⟨sameVar, omitted, sameState, value, root⟩ := exists_
              subst sameState
              have restricted := (phrase_laws argument).restrict included value
              refine ⟨sameVar, omitted, rfl, restricted, fun point => ?_⟩
              have same := (phrase_laws argument).coh smaller larger restricted value point
                ⟨point.val, included _ point.property⟩ rfl
              exact (congrArg (fun value => invariant (value, scope.outer point.val)) same).mpr
                (root ⟨point.val, included _ point.property⟩)
          | _ => exact False.elim exists_) (fun _ _ given => by
            cases function with
            | var _ =>
                obtain ⟨sameVar, omitted, sameState, value, _⟩ := given
                exact ⟨sameVar, omitted, sameState, (phrase_laws argument).empty.mp value⟩
            | _ => exact False.elim given) (fun _ _ given => by
              cases function with
              | var _ =>
                  obtain ⟨sameVar, omitted, sameState, own⟩ := given
                  exact ⟨sameVar, omitted, sameState, (phrase_laws argument).empty.mpr own,
                    fun point => False.elim point.property⟩
              | _ => exact False.elim given)
  | _, _, _, _, _, .force child =>
      FixLaws.of
        (fun scope firstInvariant secondInvariant first second firstExists secondExists => by
          obtain ⟨sameResult, firstChild⟩ := firstExists
          obtain ⟨_, secondChild⟩ := secondExists
          subst sameResult
          intro firstFamily secondFamily families firstPoint secondPoint same
          exact families _ _
            ((fixRead_laws child scope).coherent firstInvariant secondInvariant first second
              firstChild secondChild firstPoint secondPoint same))
        (@fun scope invariant _ _ included exists_ =>
          ⟨exists_.1, (fixRead_laws child scope).restrict invariant included exists_.2⟩)
        (fun scope invariant given =>
          ⟨given.1, ((fixRead_laws child scope).empty invariant).mp given.2⟩)
        (fun scope invariant given =>
          ⟨given.1, ((fixRead_laws child scope).empty invariant).mpr given.2⟩)
  | _, _, _, _, _, .bind (first := firstTy) source body =>
      FixLaws.of
        (fun scope firstInvariant secondInvariant first second firstExists secondExists =>
          fun firstFamily secondFamily families firstPoint secondPoint same =>
            SFinite.PositiveMap.bindContext_extendZero_congr_at _ _
              (Classical.choose_spec firstExists.2).1 (Classical.choose_spec secondExists.2).1 _ _
              firstFamily secondFamily
              (fixChild_coherent scope source ((phrase_laws source).coh first second)
                ((fixRead_laws source scope).coherent firstInvariant secondInvariant first second)
                firstExists.1 secondExists.1 firstFamily secondFamily families _ _ same)
              ((Classical.choose_spec firstExists.2).2.2 firstFamily firstPoint)
              ((Classical.choose_spec secondExists.2).2.2 secondFamily secondPoint) fun value _ _ =>
                fixChild_coherent (scope.cons firstTy) body ((phrase_laws body).coh _ _)
                  ((fixRead_laws body (scope.cons firstTy)).coherent firstInvariant secondInvariant
                    _ _)
                  _ _ firstFamily secondFamily families _ _ (congrArg (Prod.mk value) same))
        (@fun scope invariant larger smaller included exists_ => by
          have sourceRestricted := fixChild_restrict scope source ((phrase_laws source).restrict included)
            ((fixRead_laws source scope).restrict invariant included) exists_.1
          obtain ⟨continuation, measurable, bodyExists, massInside⟩ := exists_.2
          refine ⟨sourceRestricted, continuation, Region.bindRegion_restrict included measurable,
            bodyExists, fun family point => ?_⟩
          have same := fixChild_coherent scope source ((phrase_laws source).coh smaller larger)
            ((fixRead_laws source scope).coherent invariant invariant smaller larger) sourceRestricted
            exists_.1 family family
            (fun firstState secondState equal => congrArg family.toFun (Subtype.ext equal))
            point ⟨point.val, included _ point.property⟩ rfl
          have outside := massInside family ⟨point.val, included _ point.property⟩
          unfold SFinite.safe at outside ⊢
          exact (congrArg (fun law => law.val
            (Measure.Set.complement (SFinite.regionSection (larger.bindRegion continuation)
              ⟨point.val, included _ point.property⟩))) same).trans outside)
        (fun scope invariant given => by
          obtain ⟨sourceExists, continuation, _, bodyExists, _⟩ := given
          exact ⟨fixChild_structural scope source ((phrase_laws source).empty.mp)
              (((fixRead_laws source scope).empty invariant).mp) sourceExists,
            fixChild_structural (scope.cons firstTy) body
              (fun own =>
                (phrase_laws body).empty.mp
                  ((phrase_laws body).restrict (fun _ member => False.elim member) own))
              (fun opened =>
                ((fixRead_laws body (scope.cons firstTy)).empty invariant).mp
                  ((fixRead_laws body _).restrict invariant (fun _ member => False.elim member)
                    opened))
              (fixChild_restrict (scope.cons firstTy) body
                ((phrase_laws body).restrict (fun _ member => False.elim member))
                ((fixRead_laws body _).restrict invariant (fun _ member => False.elim member))
                bodyExists)⟩) (fun scope invariant given =>
                  have first := fixChild_of_structural scope source ((phrase_laws source).empty.mpr)
                    (((fixRead_laws source scope).empty invariant).mpr) given.1
                  ⟨first, Measure.Set.empty,
                    Region.bindRegion_measurable _ (Space.Types.environment _).toMeasurable.empty,
                    fixChild_of_structural (scope.cons firstTy) body ((phrase_laws body).empty.mpr)
                      (((fixRead_laws body (scope.cons firstTy)).empty invariant).mpr) given.2,
                    fun _ point => False.elim point.property⟩)
  | _, _, _, _, _, .sumCases (left := left) (right := right) scrutinee onLeft onRight =>
      FixLaws.of
        (fun scope firstInvariant secondInvariant first second firstExists secondExists =>
          fun firstFamily secondFamily families firstPoint secondPoint same =>
            Region.cases_coherent same
              ((phrase_laws scrutinee).coh first second firstExists.2.1 secondExists.2.1 _ _ same)
              (fun _ _ equal =>
                fixChild_coherent (scope.cons left) onLeft ((phrase_laws onLeft).coh _ _)
                  ((fixRead_laws onLeft (scope.cons left)).coherent firstInvariant secondInvariant _
                    _)
                  firstExists.2.2.1 secondExists.2.2.1 firstFamily secondFamily families _ _ equal)
              (fun _ _ equal =>
                fixChild_coherent (scope.cons right) onRight ((phrase_laws onRight).coh _ _)
                  ((fixRead_laws onRight (scope.cons right)).coherent firstInvariant secondInvariant
                    _ _)
                  firstExists.2.2.2 secondExists.2.2.2 firstFamily secondFamily families _ _ equal))
        (@fun scope invariant larger smaller included exists_ =>
          let tag := (phrase_laws scrutinee).restrict included exists_.2.1
          let tags := fun smallerPoint largerPoint same =>
            (phrase_laws scrutinee).coh smaller larger tag exists_.2.1 smallerPoint largerPoint same
          ⟨exists_.1, tag,
            fixChild_restrict (scope.cons left) onLeft
              ((phrase_laws onLeft).restrict (Region.leftCases_mono included tags))
              ((fixRead_laws onLeft (scope.cons left)).restrict invariant
                (Region.leftCases_mono included tags)) exists_.2.2.1,
            fixChild_restrict (scope.cons right) onRight
              ((phrase_laws onRight).restrict (Region.rightCases_mono included tags))
              ((fixRead_laws onRight (scope.cons right)).restrict invariant
                (Region.rightCases_mono included tags)) exists_.2.2.2⟩)
        (fun scope invariant given =>
          ⟨given.1, (phrase_laws scrutinee).empty.mp given.2.1,
            fixChild_structural (scope.cons left) onLeft
              (fun own =>
                (phrase_laws onLeft).empty.mp
                  ((phrase_laws onLeft).restrict (fun _ member => False.elim member) own))
              (fun opened =>
                ((fixRead_laws onLeft (scope.cons left)).empty invariant).mp
                  ((fixRead_laws onLeft _).restrict invariant (fun _ member => False.elim member)
                    opened))
              (fixChild_restrict (scope.cons left) onLeft
                ((phrase_laws onLeft).restrict (fun _ member => False.elim member))
                ((fixRead_laws onLeft _).restrict invariant (fun _ member => False.elim member))
                given.2.2.1),
            fixChild_structural (scope.cons right) onRight
              (fun own =>
                (phrase_laws onRight).empty.mp
                  ((phrase_laws onRight).restrict (fun _ member => False.elim member) own))
              (fun opened =>
                ((fixRead_laws onRight (scope.cons right)).empty invariant).mp
                  ((fixRead_laws onRight _).restrict invariant (fun _ member => False.elim member)
                    opened))
              (fixChild_restrict (scope.cons right) onRight
                ((phrase_laws onRight).restrict (fun _ member => False.elim member))
                ((fixRead_laws onRight _).restrict invariant (fun _ member => False.elim member))
                given.2.2.2)⟩)
        (fun scope invariant given =>
          have first := (phrase_laws scrutinee).empty.mpr given.2.1
          ⟨given.1, first,
            fixChild_restrict (scope.cons left) onLeft
              ((phrase_laws onLeft).restrict (fun _ ⟨member, _⟩ => False.elim member))
              ((fixRead_laws onLeft _).restrict invariant (fun _ ⟨member, _⟩ => False.elim member))
              (fixChild_of_structural (scope.cons left) onLeft ((phrase_laws onLeft).empty.mpr)
                (((fixRead_laws onLeft (scope.cons left)).empty invariant).mpr) given.2.2.1),
            fixChild_restrict (scope.cons right) onRight
              ((phrase_laws onRight).restrict (fun _ ⟨member, _⟩ => False.elim member))
              ((fixRead_laws onRight _).restrict invariant (fun _ ⟨member, _⟩ => False.elim member))
              (fixChild_of_structural (scope.cons right) onRight ((phrase_laws onRight).empty.mpr)
                (((fixRead_laws onRight (scope.cons right)).empty invariant).mpr) given.2.2.2)⟩)
  | _, _, _, _, _, .var _
  | _, _, _, _, _, .unit
  | _, _, _, _, _, .atomEq _ _
  | _, _, _, _, _, .indexEq _ _
  | _, _, _, _, _, .indexArith _ _ _
  | _, _, _, _, _, .literal _ _
  | _, _, _, _, _, .pair _ _
  | _, _, _, _, _, .projectFirst _
  | _, _, _, _, _, .projectSecond _
  | _, _, _, _, _, .inl _
  | _, _, _, _, _, .inr _
  | _, _, _, _, _, .valueSumCases _ _ _
  | _, _, _, _, _, .lam _
  | _, _, _, _, _, .ite _ _ _
  | _, _, _, _, _, .nullary _
  | _, _, _, _, _, .unary _ _
  | _, _, _, _, _, .binary _ _ _
  | _, _, _, _, _, .reduce _ _ _
  | _, _, _, _, _, .tabulate _
  | _, _, _, _, _, .tensorIndex _ _
  | _, _, _, _, _, .dotGeneral _ _ _ _ _
  | _, _, _, _, _, .scatterAdd _ _ _ _
  | _, _, _, _, _, .roll _
  | _, _, _, _, _, .unroll _ _
  | _, _, _, _, _, .fold _ _ _
  | _, _, _, _, _, .argsNil
  | _, _, _, _, _, .argsCons _ _
  | _, _, _, _, _, .ret _
  | _, _, _, _, _, .prim _ _
  | _, _, _, _, _, .lift _
  | _, _, _, _, _, .score _
  | _, _, _, _, _, .superpose _ _
  | _, _, _, _, _, .mem _ _
  | _, _, _, _, _, .memRec _ _ _ _
  | _, _, _, _, _, .vmap _ _
  | _, _, _, _, _, .thunk _
  | _, _, _, _, _, .promote _
  | _, _, _, _, _, .fail
  | _, _, _, _, _, .fix _ _
  | _, _, _, _, _, .rankFix _ _ _ _
  | _, _, _, _, _, .foldM _ _ _
  | _, _, _, _, _, .normalizeTotal _ =>
      fun _ =>
        ⟨fun _ _ _ _ firstExists _ => False.elim firstExists,
          fun _ _ _ _ exists_ => False.elim exists_,
          fun _ => ⟨fun given => False.elim given, fun given => False.elim given⟩⟩
termination_by structural _ _ _ _ _ phrase => phrase

end

end RePPL.Ch.Meaning.Safe
