module

public import RePPL.Ch.Meaning.Safe.PhraseLaws
import all RePPL.Ch.Meaning.Safe.Core
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe

open Probability Probability.QuasiBorel

/-- COHERENCE. Two derivations of a phrase give the same meaning at any two
points that hold the same environment. Safety evidence restricts where a
meaning is claimed; it never changes the meaning.

`firstSafe` and `secondSafe` may justify the same phrase on different sets
of environments. A point in either region carries an underlying environment
as `.val`. Equality of those environments suffices for equality of the
interpreted values or laws, independently of the chosen safety evidence. -/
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

/-- COHERENCE for a `fix` body's reading: two derivations, on two invariants
and two regions, agree wherever their points hold the same environment, at
approximants that agree wherever their points hold the same invariant point.

`firstExists` and `secondExists` establish the conditions of the positive
readings. `FixAgree` compares them at common underlying environments and, for
code, families of recursive-call laws that agree at common state/environment
pairs. Thus choosing different invariant sets does not change a reading
where the compared inputs and approximants agree. -/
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

/-- COHERENCE, read through `meaningOn`. -/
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

/-- BODY-EQ: two `fix` programs whose initial states agree and whose bodies'
readings agree, on every pair of invariants the rule could choose, mean the
same law at points that hold the same environment. The bodies may differ as
syntax. Agreement of readings is `FixAgree`: equal laws at points with the same
environment, at approximants equal at points with the same invariant state. -/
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

/-- BODY-EQ, read through `meaningOn` on one region. -/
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

/-- RESTRICTION. A phrase safe on a region is safe on every subset of it. The
regions need not be measurable: every premise is pointwise in the
environment, and a bind keeps its continuation region.

The inclusion premise says every environment in `smaller` belongs to
`larger`. The conclusion constructs the semantic definedness evidence on
`smaller` from that on `larger`, for value, tuple, and computation judgments. -/
@[trust_claim] theorem safe_restrict :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      {larger smaller : Region context} →
      (∀ point, smaller point → larger point) →
      Safe phrase larger →
      Safe phrase smaller :=
  fun phrase => (phrase_laws phrase).restrict

/-- RESTRICTION for a `fix` body's reading, at a fixed invariant. -/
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

/-- RESTRICTION, for meanings: on a subset, the meaning is the restriction.

`included` embeds each environment of `smaller` into `larger`, and `safe`
gives the phrase a mathematical meaning on `larger`. `safe_restrict`
constructs its safety on the subset. At the same underlying environment, the
two interpretations return the same value or law. -/
@[trust_claim] theorem meaningOn_restrict {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase context judgment)
    {larger smaller : Region context} (included : ∀ point, smaller point → larger point)
    (safe : Safe phrase larger) (point : smaller.space.Carrier) :
    meaningOn phrase smaller (safe_restrict phrase included safe) point =
      meaningOn phrase larger safe ⟨point.val, included _ point.property⟩ :=
  denoteOn_coherent phrase smaller larger _ safe _ _ rfl

/-- THE EMPTY DOMAIN, first half: safety on the empty region needs every
structural premise. -/
@[trust_claim] theorem structural_of_safe_empty :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      Safe phrase (Measure.Set.empty : Region context) →
      Structural phrase :=
  fun phrase => (phrase_laws phrase).empty.mp

/-- THE EMPTY DOMAIN for a `fix` body's reading, first half. -/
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

/-- THE EMPTY DOMAIN, second half: a phrase whose structural premises hold is
safe on the empty region, where its meaning is the unique morphism out of the
empty subspace. -/
@[trust_claim] theorem safe_empty_of_structural :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      (phrase : Syntax.Core.Phrase context judgment) →
      Structural phrase →
      Safe phrase (Measure.Set.empty : Region context) :=
  fun phrase => (phrase_laws phrase).empty.mpr

/-- THE EMPTY DOMAIN for a `fix` body's reading, second half. -/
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

/-- THE EMPTY DOMAIN. A phrase is safe on the empty region exactly when its
structural premises hold. -/
@[trust_claim] theorem safe_empty_iff {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) :
    Safe phrase (Measure.Set.empty : Region context) ↔ Structural phrase :=
  ⟨structural_of_safe_empty phrase, safe_empty_of_structural phrase⟩

end RePPL.Ch.Meaning.Safe
