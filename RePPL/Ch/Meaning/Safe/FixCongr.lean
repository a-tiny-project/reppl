module

public import RePPL.Ch.Meaning.Safe.PhraseLaws
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

/-- Two proofs of safety can apply on different regions. At points with the
same underlying environment the two interpretations of a phrase agree. The
choice of safety proof affects where we can interpret the phrase and leaves
its meaning there unchanged. -/
@[trust_claim] theorem denoteOn_coherent :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      (first second : Region context) →
      (firstSafe : Safe phrase first) →
      (secondSafe : Safe phrase second) →
      (firstPoint : first.space.Carrier) →
      (secondPoint : second.space.Carrier) →
      firstPoint.val = secondPoint.val →
      meaningOn phrase first firstSafe firstPoint =
        meaningOn phrase second secondSafe secondPoint :=
  fun phrase => (phrase_laws phrase).coh

/-- Two readings of a `fix` body may use different regions and invariants.
`firstExists` and `secondExists` justify the readings. `FixAgree` compares
them at points with the same environment. For code, the approximations to the
recursive call must also agree at common pairs of states and environments. -/
@[trust_claim] theorem fixRead_coherent :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : FixScope state result context current) →
      (firstInvariant secondInvariant : Invariant state context) →
      (first second : Region current) →
      (firstExists : (fixRead phrase scope firstInvariant first).Dom) →
      (secondExists : (fixRead phrase scope secondInvariant second).Dom) →
      FixAgree (result := result) judgment
        ((fixRead phrase scope firstInvariant first).get firstExists)
        ((fixRead phrase scope secondInvariant second).get secondExists) :=
  fun phrase scope => (fixRead_laws phrase scope).coherent

/-- At points with the same environment, `meaningOn` gives the same result for
either derivation of safety. -/
@[trust_claim] theorem meaningOn_coherent {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    {first second : Region context} (firstSafe : Safe phrase first)
    (secondSafe : Safe phrase second) {point : (Space.Types.environment context).Carrier}
    (firstMember : first point) (secondMember : second point) :
    meaningOn phrase first firstSafe ⟨point, firstMember⟩ =
      meaningOn phrase second secondSafe ⟨point, secondMember⟩ :=
  denoteOn_coherent phrase first second firstSafe secondSafe _ _ rfl

/-- A `fix` means the least law of its body's reading on any invariant the rule
accepts, read at the initial point. Which invariant the derivation holds does
not matter.

`safe` gives the recursive program a meaning on `region`. The supplied
`invariant` is a set of state/environment pairs, `root` places each initial
pair there, and `reading` gives the body a positive operator on families of
s-finite laws over that set. `SFinite.least` takes the least fixed family of
that operator, starting from the zero family. The equality reads this family
at the initial state's value and outer environment `point`. -/
@[trust_claim] theorem fix_get_eq_with {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    (init : Syntax.Core.Phrase context (.val state))
    (body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result))
    {region : Region context} (safe : Safe (.fix init body) region)
    (invariant : Invariant state context) (initSafe : Safe init region)
    (root : ∀ point, invariant ((denoteOn init region).get initSafe point, point.val))
    (reading : (fixChild (FixScope.root state result context) body (denoteOn body invariant.body)
      (fixRead body (FixScope.root state result context) invariant invariant.body)).Dom)
    (point : region.space.Carrier) :
    (denoteOn (.fix init body) region).get safe point =
      SFinite.least
        (((fixChild (FixScope.root state result context) body (denoteOn body invariant.body)
              (fixRead body (FixScope.root state result context) invariant invariant.body)).get
            reading).precomp
          invariant.entry)
        ⟨((denoteOn init region).get initSafe point, point.val), root point⟩ := by
  refine SFinite.least_congr_related _ _
    (fun (firstState : (Classical.choose safe.2).space.Carrier) (secondState :
      invariant.space.Carrier) =>
        firstState.val = secondState.val)
    ?_ _ _ rfl
  intro firstFamily secondFamily families firstState secondState sameState
  exact fixChild_coherent (FixScope.root state result context) body (denoteOn_coherent body _ _)
    (fixRead_coherent body (FixScope.root state result context) _ _ _ _) _ _ firstFamily
    secondFamily families _ _ (by rw [Invariant.entry_val, Invariant.entry_val, sameState])

/-- Two `fix` programs with the same initial state have the same law at a
common environment if their bodies satisfy `FixAgree` for every pair of
admissible invariants. This allows us to change the body as long as its
readings agree whenever the recursive approximations agree on common states.
-/
@[trust_claim] theorem fix_congr_body {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
    {firstInit secondInit : Syntax.Core.Phrase context (.val state)}
    {firstBody secondBody : Syntax.Core.Phrase
      (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    {first second : Region context} (firstSafe : Safe (.fix firstInit firstBody) first)
    (secondSafe : Safe (.fix secondInit secondBody) second)
    (inits : ∀ (firstPoint : first.space.Carrier) (secondPoint : second.space.Carrier),
      firstPoint.val = secondPoint.val →
        (denoteOn firstInit first).get firstSafe.fix_init firstPoint =
          (denoteOn secondInit second).get secondSafe.fix_init secondPoint)
    (bodies : ∀ (firstInvariant secondInvariant : Invariant state context) firstReading
      secondReading,
      FixAgree (result := result) (.code .sfin result)
        ((fixChild (FixScope.root state result context) firstBody
            (denoteOn firstBody firstInvariant.body)
            (fixRead firstBody (FixScope.root state result context) firstInvariant
              firstInvariant.body)).get
          firstReading)
        ((fixChild (FixScope.root state result context) secondBody
            (denoteOn secondBody secondInvariant.body)
            (fixRead secondBody (FixScope.root state result context) secondInvariant
              secondInvariant.body)).get
          secondReading))
    (firstPoint : first.space.Carrier) (secondPoint : second.space.Carrier)
    (same : firstPoint.val = secondPoint.val) :
    (denoteOn (.fix firstInit firstBody) first).get firstSafe firstPoint =
      (denoteOn (.fix secondInit secondBody) second).get secondSafe secondPoint := by
  refine SFinite.least_congr_related _ _
    (fun (firstState : (Classical.choose firstSafe.2).space.Carrier) (secondState :
      (Classical.choose secondSafe.2).space.Carrier) =>
        firstState.val = secondState.val)
    ?_ _ _ (Prod.ext (inits firstPoint secondPoint same) same)
  intro firstFamily secondFamily families firstState secondState sameState
  exact bodies _ _ _ _ firstFamily secondFamily families _ _
    (by rw [Invariant.entry_val, Invariant.entry_val, sameState])

/-- Use agreement of the bodies to equate the two `meaningOn` interpretations
on a single region. -/
@[trust_claim] theorem meaningOn_fix_congr_body {context : Syntax.Core.Ctx}
    {state result : Syntax.Type.Ty} {firstInit secondInit : Syntax.Core.Phrase context (.val state)}
    {firstBody secondBody : Syntax.Core.Phrase
      (state :: .arrow state (.thunk .sfin result) :: context) (.code .sfin result)}
    {region : Region context} (firstSafe : Safe (.fix firstInit firstBody) region)
    (secondSafe : Safe (.fix secondInit secondBody) region)
    (inits : ∀ point,
      (denoteOn firstInit region).get firstSafe.fix_init point =
        (denoteOn secondInit region).get secondSafe.fix_init point)
    (bodies : ∀ (firstInvariant secondInvariant : Invariant state context) firstReading
      secondReading,
      FixAgree (result := result) (.code .sfin result)
        ((fixChild (FixScope.root state result context) firstBody
            (denoteOn firstBody firstInvariant.body)
            (fixRead firstBody (FixScope.root state result context) firstInvariant
              firstInvariant.body)).get
          firstReading)
        ((fixChild (FixScope.root state result context) secondBody
            (denoteOn secondBody secondInvariant.body)
            (fixRead secondBody (FixScope.root state result context) secondInvariant
              secondInvariant.body)).get
          secondReading)) :
    meaningOn (.fix firstInit firstBody) region firstSafe =
      meaningOn (.fix secondInit secondBody) region secondSafe :=
  Hom.ext fun point =>
    fix_congr_body firstSafe secondSafe (fun firstPoint secondPoint same => by
        rw [show firstPoint = secondPoint from Subtype.ext same]
        exact inits secondPoint) bodies point point rfl

/-- A phrase safe on `larger` is safe on any subset `smaller`. Every premise
is pointwise in the environment. In particular, we can keep the continuation
region of a bind, so we need no measurability assumption on the two outer
regions. -/
@[trust_claim] theorem safe_restrict :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      {larger smaller : Region context} →
      (∀ point, smaller point → larger point) →
      Safe phrase larger →
      Safe phrase smaller :=
  fun phrase => (phrase_laws phrase).restrict

/-- Restrict a reading of a `fix` body to a smaller region while keeping the
invariant fixed. -/
@[trust_claim] theorem fixRead_restrict :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : FixScope state result context current) →
      (invariant : Invariant state context) →
      {larger smaller : Region current} →
      (∀ point, smaller point → larger point) →
      (fixRead phrase scope invariant larger).Dom →
      (fixRead phrase scope invariant smaller).Dom :=
  fun phrase scope => (fixRead_laws phrase scope).restrict

/-- `safe_restrict` gives a proof of safety on `smaller`. Interpreting the
phrase there gives the same value or law as first embedding the environment
into `larger` with `included`. -/
@[trust_claim] theorem meaningOn_restrict {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    {larger smaller : Region context} (included : ∀ point, smaller point → larger point)
    (safe : Safe phrase larger) (point : smaller.space.Carrier) :
    meaningOn phrase smaller (safe_restrict phrase included safe) point =
      meaningOn phrase larger safe ⟨point.val, included _ point.property⟩ :=
  denoteOn_coherent phrase smaller larger _ safe _ _ rfl

/-- Even on the empty region, safety implies all the structural premises of
the phrase. -/
@[trust_claim] theorem structural_of_safe_empty :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      Safe phrase (Measure.Set.empty : Region context) →
      Structural phrase :=
  fun phrase => (phrase_laws phrase).empty.mp

/-- A reading of a `fix` body on the empty region implies its structural
premises. -/
@[trust_claim] theorem fixStructural_of_read_empty :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : FixScope state result context current) →
      (invariant : Invariant state context) →
      (fixRead phrase scope invariant (Measure.Set.empty : Region current)).Dom →
      FixStructural phrase scope :=
  fun phrase scope invariant => ((fixRead_laws phrase scope).empty invariant).mp

/-- The structural premises suffice for safety on the empty region. The
meaning is the unique morphism from the empty subspace. -/
@[trust_claim] theorem safe_empty_of_structural :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      Structural phrase →
      Safe phrase (Measure.Set.empty : Region context) :=
  fun phrase => (phrase_laws phrase).empty.mpr

/-- The structural premises of a `fix` body suffice to give it a reading on
the empty region. -/
@[trust_claim] theorem fixRead_empty_of_structural :
    {state result : Syntax.Type.Ty} →
      {context current : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase current judgment) →
      (scope : FixScope state result context current) →
      (invariant : Invariant state context) →
      FixStructural phrase scope →
      (fixRead phrase scope invariant (Measure.Set.empty : Region current)).Dom :=
  fun phrase scope invariant => ((fixRead_laws phrase scope).empty invariant).mpr

/-- A phrase is safe on the empty region exactly when its structural premises
hold. -/
@[trust_claim] theorem safe_empty_iff {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    Safe phrase (Measure.Set.empty : Region context) ↔ Structural phrase :=
  ⟨structural_of_safe_empty phrase, safe_empty_of_structural phrase⟩

end RePPL.Ch.Meaning.Safe
