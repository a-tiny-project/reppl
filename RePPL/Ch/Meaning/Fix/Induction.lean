module

public import RePPL.Ch.Meaning.Fix.Law
public import RePPL.Ch.Meaning.Fix.StateLoop
public import Probability.QuasiBorel.SFinite.Iteration.Induction
meta import Trust.Claim

/-!
# Fixpoint induction for `fix`

Two `fix` phrases are compared through their bodies' operators on their
invariants (`fixOperator`), by Probability's fixpoint induction
(`SFinite.least_agree`). When one step of each operator keeps paired tests
equal at related invariant points, the two meanings integrate the tests
equally at related initial points (`fix_agree`). Decoded tests give equality
of laws (`fix_eq`), a bound on them a lower bound (`fix_le`), and a class that
holds the mass pair equal mass (`fix_mass`). The unweighted pair `(1, 1)`
carries mass one from a promoted `fix` to a related one
(`promote_fix_of_agree`).

The step is a statement about readings at every pair of s-finite families,
never about ordinary meanings. It is built from Probability's rule per constructor
(`SFinite.Keeps`), stated here for the four cases of a body's reading
(`fixRead`) with decoded tests:
- a child that never names `again` reads its own law (`keeps_own`), and one
  that does reads its reading (`keeps_opened`);
- `force (app again state)` reads the approximant at the state's invariant
  point (`keeps_force`, with the point read by `fixRead_app_val`);
- a bind reads its continuation on a region its source puts all its mass on.
  The rule names a pair of such regions that hold the same decoded values at
  related environments (`keeps_bind`); the whole extension of each region is
  one (`keeps_bind_extend`);
- a case split whose scrutinees agree at related environments selects
  related branches (`keeps_cases`).

A body's operator starts each invariant point at its entry environment
(`keeps_operator`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Induction

open Probability Probability.QuasiBorel
open SFinite (Agree Bounds Keeps decoded)

/-! ### Fixpoint induction -/

section Induction

variable {context context' : Syntax.Core.Ctx} {state state' result result' : Syntax.Type.Ty}
  {init : Syntax.Core.Phrase context (.val state)}
  {init' : Syntax.Core.Phrase context' (.val state')}
  {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
    (.code .sfin result)}
  {body' : Syntax.Core.Phrase (state' :: .arrow state' (.thunk .sfin result') :: context')
    (.code .sfin result')}
  {region : Safe.Region context} {region' : Safe.Region context'}
  (safe : Safe (.fix init body) region) (safe' : Safe (.fix init' body') region')
  {invariant : Safe.Invariant state context} {invariant' : Safe.Invariant state' context'}
  {initSafe : Safe init region} {initSafe' : Safe init' region'}
  {root : ∀ point, invariant ((Safe.denoteOn init region).get initSafe point, point.val)}
  {root' : ∀ point, invariant' ((Safe.denoteOn init' region').get initSafe' point, point.val)}
  (reads : Law.FixReads body invariant) (reads' : Law.FixReads body' invariant')
  {related : invariant.space.Carrier → invariant'.space.Carrier → Prop}
  {point : region.space.Carrier} {point' : region'.space.Carrier}

/-- A body's operator keeps what its reading keeps at the entry environments
of related invariant points. -/
@[trust_claim] theorem keeps_operator
    {tests : SFinite.Tests (Space.Types.space result) (Space.Types.space result')}
    {inner : (invariant.body (result := result)).space.Carrier →
      (invariant'.body (result := result')).space.Carrier →
      Prop}
    (keeps : Keeps related tests inner tests
      ((Safe.fixChild (Safe.FixScope.root state result context) body
          (Safe.denoteOn body invariant.body)
          (Safe.fixRead body (Safe.FixScope.root state result context) invariant
            invariant.body)).get
        reads)
      ((Safe.fixChild (Safe.FixScope.root state' result' context') body'
          (Safe.denoteOn body' invariant'.body)
          (Safe.fixRead body' (Safe.FixScope.root state' result' context') invariant'
            invariant'.body)).get
        reads'))
    (enters : ∀ x x', related x x' → inner (invariant.entry x) (invariant'.entry x')) :
    Keeps related tests related tests (Law.fixOperator body invariant reads)
      (Law.fixOperator body' invariant' reads') :=
  SFinite.Keeps.precomp keeps _ _ enters

/-- Fixpoint induction for two `fix` phrases: what one step of each body's
operator keeps, at every pair of families, their meanings have at related
initial points. -/
@[trust_claim] theorem fix_agree
    {tests : SFinite.Tests (Space.Types.space result) (Space.Types.space result')}
    (step : Keeps related tests related tests (Law.fixOperator body invariant reads)
      (Law.fixOperator body' invariant' reads'))
    (r : related (Law.fixStart initSafe root point) (Law.fixStart initSafe' root' point')) {t t'}
    (paired : tests t t') :
    Measure.lintegral (Safe.meaningOn (.fix init body) region safe point).val t =
      Measure.lintegral (Safe.meaningOn (.fix init' body') region' safe' point').val t' := by
  rw [Law.fix_get safe invariant initSafe root reads point,
    Law.fix_get safe' invariant' initSafe' root' reads' point']
  exact SFinite.least_agree _ _ related tests step _ _ r t t' paired

/-- Equality of laws through a measurable decoding of the second `fix`'s
results. -/
@[trust_claim] theorem fix_eq (decode : Hom (Space.Types.space result') (Space.Types.space result))
    (step : Keeps related (decoded decode) related (decoded decode)
      (Law.fixOperator body invariant reads) (Law.fixOperator body' invariant' reads'))
    (r : related (Law.fixStart initSafe root point) (Law.fixStart initSafe' root' point')) :
    Safe.meaningOn (.fix init body) region safe point =
      SFinite.map decode (Safe.meaningOn (.fix init' body') region' safe' point') := by
  rw [Law.fix_get safe invariant initSafe root reads point,
    Law.fix_get safe' invariant' initSafe' root' reads' point']
  exact SFinite.eq_of_agree_decoded decode (SFinite.least_agree _ _ related _ step) r

/-- A lower bound on the second `fix`'s law, through a decoding. -/
@[trust_claim] theorem fix_le (decode : Hom (Space.Types.space result') (Space.Types.space result))
    (step : ∀ f f',
      Bounds related (decoded decode) f f' →
        Bounds related (decoded decode) ((Law.fixOperator body invariant reads).operator f)
          ((Law.fixOperator body' invariant' reads').operator f'))
    (r : related (Law.fixStart initSafe root point) (Law.fixStart initSafe' root' point'))
    {set : Measure.Set (Space.Types.space result).Carrier}
    (measurable : (Space.Types.space result).toMeasurable.Measurable set) :
    Real.ENNReal.le ((Safe.meaningOn (.fix init body) region safe point).val set)
      ((SFinite.map decode (Safe.meaningOn (.fix init' body') region' safe' point')).val set) := by
  rw [Law.fix_get safe invariant initSafe root reads point,
    Law.fix_get safe' invariant' initSafe' root' reads' point']
  exact SFinite.le_of_bounds_decoded decode (SFinite.least_bounds _ _ related _ step) r @measurable

/-- Equal mass, read off agreement on a class that holds the mass pair. -/
@[trust_claim] theorem fix_mass
    {tests : SFinite.Tests (Space.Types.space result) (Space.Types.space result')}
    (unit : tests (fun _ => Real.ENNReal.one) (fun _ => Real.ENNReal.one))
    (step : Keeps related tests related tests (Law.fixOperator body invariant reads)
      (Law.fixOperator body' invariant' reads'))
    (r : related (Law.fixStart initSafe root point) (Law.fixStart initSafe' root' point')) :
    SFinite.mass _ (Safe.meaningOn (.fix init body) region safe point) =
      SFinite.mass _ (Safe.meaningOn (.fix init' body') region' safe' point') := by
  rw [Law.fix_get safe invariant initSafe root reads point,
    Law.fix_get safe' invariant' initSafe' root' reads' point']
  exact SFinite.mass_eq_of_agree unit (SFinite.least_agree _ _ related tests step) r

/-- A `fix` related to a promoted one promotes, when its tests hold the
unweighted pair `(1, 1)` and each of its initial points is related to one of
the source's. Mass one carries over at those initial points only, which is all
a `fix` law reads. A weighted sampler keeps its own premise: its pair `(1, w)`
equates mass with expected weight. -/
@[trust_claim] theorem promote_fix_of_agree
    (promoted : Safe (Syntax.Core.Code.promote (.fix init body)) region)
    (fixSafe' : Safe (.fix init' body') region')
    {tests : SFinite.Tests (Space.Types.space result) (Space.Types.space result')}
    (unit : tests (fun _ => Real.ENNReal.one) (fun _ => Real.ENNReal.one))
    (step : Keeps related tests related tests (Law.fixOperator body invariant reads)
      (Law.fixOperator body' invariant' reads'))
    (start : ∀ point',
      ∃ point, related (Law.fixStart initSafe root point) (Law.fixStart initSafe' root' point')) :
    Safe (Syntax.Core.Code.promote (.fix init' body')) region' :=
  Safe.promoteOn fixSafe' fun point' => by
    obtain ⟨point, r⟩ := start point'
    have source : Measure.Measure.IsProbability (SFinite.least
      (Law.fixOperator body invariant reads) (Law.fixStart initSafe root point)).val := by
      rw [← Law.fix_get (Safe.promote_body promoted) invariant initSafe root reads point]
      exact Safe.promote_probability promoted point
    rw [Law.fix_get fixSafe' invariant' initSafe' root' reads' point']
    exact SFinite.probability_of_agree _ _ unit step r source

end Induction

/-! ### The reading's cases, with decoded tests -/

section Cases

variable {context context' current current' : Syntax.Core.Ctx}
  {state state' result result' : Syntax.Type.Ty}
  {scope : Safe.FixScope state result context current}
  {scope' : Safe.FixScope state' result' context' current'}
  {invariant : Safe.Invariant state context} {invariant' : Safe.Invariant state' context'}
  {region : Safe.Region current} {region' : Safe.Region current'}
  {outer : invariant.space.Carrier → invariant'.space.Carrier → Prop}
  {decodeRoot : Hom (Space.Types.space result') (Space.Types.space result)}
  {inner : region.space.Carrier → region'.space.Carrier → Prop}

/-- Related environments under one more binder, on two regions of binder
environments: their bound values decode to each other, and their outer
environments are related. -/
@[trust_claim] def Under {first first' : Syntax.Type.Ty}
    (decode : Hom (Space.Types.space first') (Space.Types.space first))
    (inner : region.space.Carrier → region'.space.Carrier → Prop)
    (continuation : Safe.Region (first :: current))
    (continuation' : Safe.Region (first' :: current')) :
    continuation.space.Carrier → continuation'.space.Carrier → Prop :=
  fun p p' =>
    p.val.1 = decode p'.val.1 ∧ ∃ member member', inner ⟨p.val.2, member⟩ ⟨p'.val.2, member'⟩

/-- Children that never name `again`, whose laws agree after the decoding at
related environments. -/
@[trust_claim] theorem keeps_own {grade grade' : Syntax.Type.Grade} {ty ty' : Syntax.Type.Ty}
    {phrase : Syntax.Core.Phrase current (.code grade ty)}
    {phrase' : Syntax.Core.Phrase current' (.code grade' ty')}
    {opened : Space.Values.Denotation
      (Safe.FixReading (result := result) invariant region (.code grade ty))}
    {opened' : Space.Values.Denotation
      (Safe.FixReading (result := result') invariant' region' (.code grade' ty'))}
    {decode : Hom (Space.Types.space ty') (Space.Types.space ty)}
    (omitted : scope.omits phrase = true) (omitted' : scope'.omits phrase' = true)
    (exists_ : (Safe.fixChild scope phrase (Safe.denoteOn phrase region) opened).Dom)
    (exists' : (Safe.fixChild scope' phrase' (Safe.denoteOn phrase' region') opened').Dom)
    (equal : ∀ (safe : Safe phrase region) (safe' : Safe phrase' region') q q',
      inner q q' →
        Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.meaningOn phrase region safe q) =
          SFinite.map decode
            (Space.Monad.Laws.embed grade' (Space.Types.space ty')
              (Safe.meaningOn phrase' region' safe' q'))) :
    Keeps outer (decoded decodeRoot) inner (decoded decode)
      ((Safe.fixChild scope phrase (Safe.denoteOn phrase region) opened).get exists_)
      ((Safe.fixChild scope' phrase' (Safe.denoteOn phrase' region') opened').get exists') := by
  rw [StateLoop.fixChild_own_get scope phrase omitted exists_,
    StateLoop.fixChild_own_get scope' phrase' omitted' exists']
  exact SFinite.Keeps.constant (SFinite.agree_decoded_of_eq decode fun q q' r => by
    rw [← Safe.meaningOn_eq_get, ← Safe.meaningOn_eq_get]
    exact equal _ _ q q' r)

/-- Children that name `again` keep what their readings keep. -/
@[trust_claim] theorem keeps_opened {grade grade' : Syntax.Type.Grade} {ty ty' : Syntax.Type.Ty}
    {phrase : Syntax.Core.Phrase current (.code grade ty)}
    {phrase' : Syntax.Core.Phrase current' (.code grade' ty')}
    {tests : SFinite.Tests (Space.Types.space ty) (Space.Types.space ty')}
    (omitted : scope.omits phrase = false) (omitted' : scope'.omits phrase' = false)
    (exists_ : (Safe.fixChild scope phrase (Safe.denoteOn phrase region)
      (Safe.fixRead phrase scope invariant region)).Dom)
    (exists' : (Safe.fixChild scope' phrase' (Safe.denoteOn phrase' region')
      (Safe.fixRead phrase' scope' invariant' region')).Dom)
    (keeps : ∀ reads reads',
      Keeps outer (decoded decodeRoot) inner tests
        ((Safe.fixRead phrase scope invariant region).get reads)
        ((Safe.fixRead phrase' scope' invariant' region').get reads')) :
    Keeps outer (decoded decodeRoot) inner tests
      ((Safe.fixChild scope phrase (Safe.denoteOn phrase region)
          (Safe.fixRead phrase scope invariant region)).get
        exists_)
      ((Safe.fixChild scope' phrase' (Safe.denoteOn phrase' region')
          (Safe.fixRead phrase' scope' invariant' region')).get
        exists') := by
  rw [StateLoop.fixChild_opened_get scope phrase omitted exists_,
    StateLoop.fixChild_opened_get scope' phrase' omitted' exists']
  exact keeps _ _

/-- The invariant point `app again state` reads the approximant at holds the
state's value and the outer environment. -/
@[trust_claim] theorem fixRead_app_val {ty : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase current (.val (.arrow state ty))}
    {argument : Syntax.Core.Phrase current (.val state)}
    (exists_ : (Safe.fixRead (.app function argument) scope invariant region).Dom)
    (safe : Safe argument region) (q : region.space.Carrier) :
    ((Safe.fixRead (.app function argument) scope invariant region).get exists_ q).val =
      (Safe.meaningOn argument region safe q, scope.outer q.val) := by
  cases function with
  | var boundVar =>
      exact (congrArg (fun reading : Hom region.space invariant.space => (reading q).val)
          (Safe.fixRead_app_get exists_)).trans
        (Prod.ext
          (congrArg (fun reading => reading q) (Safe.meaningOn_eq_get argument region safe)).symm
          rfl)
  | _ => exact False.elim (Safe.fixRead_app_call exists_)

/-- Calls at related invariant points. -/
@[trust_claim] theorem keeps_force {grade grade' : Syntax.Type.Grade}
    {child : Syntax.Core.Phrase current (.val (.thunk grade result))}
    {child' : Syntax.Core.Phrase current' (.val (.thunk grade' result'))}
    (exists_ : (Safe.fixRead (.force child) scope invariant region).Dom)
    (exists' : (Safe.fixRead (.force child') scope' invariant' region').Dom)
    (captured : ∀ q q',
      inner q q' →
        outer ((Safe.fixRead child scope invariant region).get (Safe.fixRead_force_child exists_) q)
          ((Safe.fixRead child' scope' invariant' region').get (Safe.fixRead_force_child exists')
            q')) :
    Keeps outer (decoded decodeRoot) inner (decoded decodeRoot)
      ((Safe.fixRead (.force child) scope invariant region).get exists_)
      ((Safe.fixRead (.force child') scope' invariant' region').get exists') := by
  rw [Safe.fixRead_force_get exists_, Safe.fixRead_force_get exists']
  exact SFinite.Keeps.call _ _ captured

section Bind

variable {left right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
  {source : Syntax.Core.Phrase current (.code left first)}
  {body : Syntax.Core.Phrase (first :: current) (.code right ty)}

/-- A bind's reading at each approximant is its source's reading bound into its
continuation's reading on any region of binder environments on which the
continuation reads and the source puts all its mass at every approximant: the
reading on the chosen region agrees with it wherever both regions hold, by
COHERENCE. -/
@[trust_claim] theorem fixRead_bind_operator
    (exists_ : (Safe.fixRead (.bind source body) scope invariant region).Dom)
    (continuation : Safe.Region (first :: current))
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (reads : (Safe.fixChild (scope.cons first) body (Safe.denoteOn body continuation)
      (Safe.fixRead body (scope.cons first) invariant continuation)).Dom)
    (safe : ∀ family point,
      SFinite.safe
        (((Safe.fixChild scope source (Safe.denoteOn source region)
              (Safe.fixRead source scope invariant region)).get
            (Safe.fixRead_bind_source exists_)).operator
          family)
        (region.bindRegion continuation) point)
    (family : SFinite.FamilyHom invariant.space (Space.Types.space result)) :
    ((Safe.fixRead (.bind source body) scope invariant region).get exists_).operator family =
      (((Safe.fixChild scope source (Safe.denoteOn source region)
              (Safe.fixRead source scope invariant region)).get
            (Safe.fixRead_bind_source exists_)).bindContext
          (SFinite.PositiveMap.extendZero measurable
            (((Safe.fixChild (scope.cons first) body (Safe.denoteOn body continuation)
                  (Safe.fixRead body (scope.cons first) invariant continuation)).get
                reads).precomp
              (region.bindMap continuation)))).operator
        family := by
  apply Hom.ext
  intro point
  refine (Safe.fixRead_bind_apply source body scope invariant region exists_ family point).trans ?_
  refine (congrArg (fun law : SFinite.FamilyHom region.space (Space.Types.space ty) => law point)
      (SFinite.PositiveMap.bindContext_extendZero_operator _ _ _ family)).symm.trans
    ?_
  exact SFinite.PositiveMap.bindContext_extendZero_congr_at _ _
    (Classical.choose_spec (Safe.fixRead_bind_rest exists_)).1 measurable _ _ family family rfl
    ((Classical.choose_spec (Safe.fixRead_bind_rest exists_)).2.2 family point) (safe family point)
    fun value _ _ =>
      Safe.fixChild_coherent (scope.cons first) body (Safe.denoteOn_coherent body _ _)
        (fun firstExists secondExists =>
          Safe.fixRead_coherent body (scope.cons first) invariant invariant _ _ firstExists
            secondExists)
        _ _ family family (fun _ _ same => congrArg family (Subtype.ext same)) _ _ rfl

variable {left' right' : Syntax.Type.Grade} {first' ty' : Syntax.Type.Ty}
  {source' : Syntax.Core.Phrase current' (.code left' first')}
  {body' : Syntax.Core.Phrase (first' :: current') (.code right' ty')}

/-- Binds whose sources keep the decoded tests, read through a pair of
continuation regions that hold the same decoded values at related
environments, on which the continuations keep them. -/
@[trust_claim] theorem keeps_bind
    {decode : Hom (Space.Types.space first') (Space.Types.space first)}
    {decodeOut : Hom (Space.Types.space ty') (Space.Types.space ty)}
    (exists_ : (Safe.fixRead (.bind source body) scope invariant region).Dom)
    (exists' : (Safe.fixRead (.bind source' body') scope' invariant' region').Dom)
    (continuation : Safe.Region (first :: current))
    (continuation' : Safe.Region (first' :: current'))
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (measurable' : (Space.product region'.space (Space.Types.space first')).toMeasurable.Measurable
      (region'.bindRegion continuation'))
    (reads : (Safe.fixChild (scope.cons first) body (Safe.denoteOn body continuation)
      (Safe.fixRead body (scope.cons first) invariant continuation)).Dom)
    (reads' : (Safe.fixChild (scope'.cons first') body' (Safe.denoteOn body' continuation')
      (Safe.fixRead body' (scope'.cons first') invariant' continuation')).Dom)
    (safe : ∀ family point,
      SFinite.safe
        (((Safe.fixChild scope source (Safe.denoteOn source region)
              (Safe.fixRead source scope invariant region)).get
            (Safe.fixRead_bind_source exists_)).operator
          family)
        (region.bindRegion continuation) point)
    (safe' : ∀ family point,
      SFinite.safe
        (((Safe.fixChild scope' source' (Safe.denoteOn source' region')
              (Safe.fixRead source' scope' invariant' region')).get
            (Safe.fixRead_bind_source exists')).operator
          family)
        (region'.bindRegion continuation') point)
    (members : ∀ q q',
      inner q q' → ∀ value', continuation (decode value', q.val) ↔ continuation' (value', q'.val))
    (sources : Keeps outer (decoded decodeRoot) inner (decoded decode)
      ((Safe.fixChild scope source (Safe.denoteOn source region)
          (Safe.fixRead source scope invariant region)).get
        (Safe.fixRead_bind_source exists_))
      ((Safe.fixChild scope' source' (Safe.denoteOn source' region')
          (Safe.fixRead source' scope' invariant' region')).get
        (Safe.fixRead_bind_source exists')))
    (bodies : Keeps outer (decoded decodeRoot) (Under decode inner continuation continuation')
      (decoded decodeOut)
      ((Safe.fixChild (scope.cons first) body (Safe.denoteOn body continuation)
          (Safe.fixRead body (scope.cons first) invariant continuation)).get
        reads)
      ((Safe.fixChild (scope'.cons first') body' (Safe.denoteOn body' continuation')
          (Safe.fixRead body' (scope'.cons first') invariant' continuation')).get
        reads')) :
    Keeps outer (decoded decodeRoot) inner (decoded decodeOut)
      ((Safe.fixRead (.bind source body) scope invariant region).get exists_)
      ((Safe.fixRead (.bind source' body') scope' invariant' region').get exists') := by
  have kept :=
    SFinite.Keeps.bindContext sources
      (fun _ _ paired => SFinite.decoded_measurable decodeOut paired)
      (K := SFinite.PositiveMap.extendZero measurable
        ((((Safe.fixChild (scope.cons first) body (Safe.denoteOn body continuation)
              (Safe.fixRead body (scope.cons first) invariant continuation)).get
            reads).precomp
          (region.bindMap continuation))))
      (K' := SFinite.PositiveMap.extendZero measurable'
        ((((Safe.fixChild (scope'.cons first') body' (Safe.denoteOn body' continuation')
              (Safe.fixRead body' (scope'.cons first') invariant' continuation')).get
            reads').precomp
          (region'.bindMap continuation'))))
      (by
        intro f g agree q q' r t t' paired
        refine ⟨Measure.Kernel.lintegral_measurable
            (SFinite.toKernel
              (Space.curry (SFinite.PositiveMap.extendZero measurable _ |>.operator f) q))
            paired.1,
          ?_⟩
        funext value'
        dsimp only
        by_cases member : continuation (decode value', q.val)
        · have member' := (members q q' r value').1 member
          rw [SFinite.PositiveMap.extendZero_inside measurable _ f (q, decode value') member,
            SFinite.PositiveMap.extendZero_inside measurable' _ g (q', value') member']
          exact (bodies f g agree (region.bindMap continuation ⟨(q, decode value'), member⟩)
            (region'.bindMap continuation' ⟨(q', value'), member'⟩)
            ⟨rfl, q.property, q'.property, r⟩ t t' paired).symm
        · have nonmember' : ¬continuation' (value', q'.val) := fun member' =>
            member ((members q q' r value').2 member')
          rw [SFinite.PositiveMap.extendZero_outside measurable _ f (q, decode value') member,
            SFinite.PositiveMap.extendZero_outside measurable' _ g (q', value') nonmember']
          exact (Measure.lintegral_zero_measure _).trans (Measure.lintegral_zero_measure _).symm)
  intro f g agree
  rw [fixRead_bind_operator exists_ continuation measurable reads safe f,
    fixRead_bind_operator exists' continuation' measurable' reads' safe' g]
  exact kept f g agree

/-- Binds whose continuations read at every value over their regions. -/
@[trust_claim] theorem keeps_bind_extend
    {decode : Hom (Space.Types.space first') (Space.Types.space first)}
    {decodeOut : Hom (Space.Types.space ty') (Space.Types.space ty)}
    (exists_ : (Safe.fixRead (.bind source body) scope invariant region).Dom)
    (exists' : (Safe.fixRead (.bind source' body') scope' invariant' region').Dom)
    (reads : (Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
      (Safe.fixRead body (scope.cons first) invariant (region.extend first))).Dom)
    (reads' : (Safe.fixChild (scope'.cons first') body'
      (Safe.denoteOn body' (region'.extend first'))
      (Safe.fixRead body' (scope'.cons first') invariant' (region'.extend first'))).Dom)
    (sources : Keeps outer (decoded decodeRoot) inner (decoded decode)
      ((Safe.fixChild scope source (Safe.denoteOn source region)
          (Safe.fixRead source scope invariant region)).get
        (Safe.fixRead_bind_source exists_))
      ((Safe.fixChild scope' source' (Safe.denoteOn source' region')
          (Safe.fixRead source' scope' invariant' region')).get
        (Safe.fixRead_bind_source exists')))
    (bodies : Keeps outer (decoded decodeRoot)
      (Under decode inner (region.extend first) (region'.extend first')) (decoded decodeOut)
      ((Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
          (Safe.fixRead body (scope.cons first) invariant (region.extend first))).get
        reads)
      ((Safe.fixChild (scope'.cons first') body' (Safe.denoteOn body' (region'.extend first'))
          (Safe.fixRead body' (scope'.cons first') invariant' (region'.extend first'))).get
        reads')) :
    Keeps outer (decoded decodeRoot) inner (decoded decodeOut)
      ((Safe.fixRead (.bind source body) scope invariant region).get exists_)
      ((Safe.fixRead (.bind source' body') scope' invariant' region').get exists') :=
  keeps_bind exists_ exists' (region.extend first) (region'.extend first')
    (Safe.measurable_of_forall (set := region.bindRegion (region.extend first)) fun point =>
      point.1.property)
    (Safe.measurable_of_forall (set := region'.bindRegion (region'.extend first')) fun point =>
      point.1.property)
    reads reads' (fun _ point => Safe.safe_of_forall _ point fun _ => point.property)
    (fun _ point => Safe.safe_of_forall _ point fun _ => point.property)
    (fun q q' _ _ => iff_of_true q.property q'.property) sources bodies

end Bind

/-- Case splits whose scrutinees never name `again` and select the same branch
with the same payload at related environments. -/
@[trust_claim] theorem keeps_cases {grade grade' : Syntax.Type.Grade}
    {left right ty ty' : Syntax.Type.Ty}
    {decodeOut : Hom (Space.Types.space ty') (Space.Types.space ty)}
    {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {scrutinee' : Syntax.Core.Phrase current' (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {first' : Syntax.Core.Phrase (left :: current') (.code grade' ty')}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    {second' : Syntax.Core.Phrase (right :: current') (.code grade' ty')}
    (exists_ : (Safe.fixRead (.sumCases scrutinee first second) scope invariant region).Dom)
    (exists' : (Safe.fixRead (.sumCases scrutinee' first' second') scope' invariant' region').Dom)
    (same : ∀ q q',
      inner q q' →
        Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_) q =
          Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists') q')
    (firsts : Keeps outer (decoded decodeRoot)
      (Under (Hom.identity _) inner
        (region.leftCases
          (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_)))
        (region'.leftCases
          (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists'))))
      (decoded decodeOut)
      ((Safe.fixChild (scope.cons left) first
          (Safe.denoteOn first
            (region.leftCases
              (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_))))
          (Safe.fixRead first (scope.cons left) invariant
            (region.leftCases
              (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_))))).get
        (Safe.fixRead_sumCases_first exists_))
      ((Safe.fixChild (scope'.cons left) first'
          (Safe.denoteOn first'
            (region'.leftCases
              (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists'))))
          (Safe.fixRead first' (scope'.cons left) invariant'
            (region'.leftCases
              (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists'))))).get
        (Safe.fixRead_sumCases_first exists')))
    (seconds : Keeps outer (decoded decodeRoot)
      (Under (Hom.identity _) inner
        (region.rightCases
          (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_)))
        (region'.rightCases
          (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists'))))
      (decoded decodeOut)
      ((Safe.fixChild (scope.cons right) second
          (Safe.denoteOn second
            (region.rightCases
              (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_))))
          (Safe.fixRead second (scope.cons right) invariant
            (region.rightCases
              (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_))))).get
        (Safe.fixRead_sumCases_second exists_))
      ((Safe.fixChild (scope'.cons right) second'
          (Safe.denoteOn second'
            (region'.rightCases
              (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists'))))
          (Safe.fixRead second' (scope'.cons right) invariant'
            (region'.rightCases
              (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists'))))).get
        (Safe.fixRead_sumCases_second exists'))) :
    Keeps outer (decoded decodeRoot) inner (decoded decodeOut)
      ((Safe.fixRead (.sumCases scrutinee first second) scope invariant region).get exists_)
      ((Safe.fixRead (.sumCases scrutinee' first' second') scope' invariant' region').get
        exists') := by
  rw [Safe.fixRead_sumCases_get, Safe.fixRead_sumCases_get]
  intro f g agree q q' r
  have tags : Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_) q =
      Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists') q' := same q q' r
  by_cases member : Hom.leftRegion (Safe.meaningOn scrutinee region (Safe.fixRead_sumCases_scrutinee exists_)) q
  · have member' : Hom.leftRegion
        (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists')) q' := by
      show (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists') q').isLeft =
        true
      rw [← tags]
      exact member
    rw [SFinite.PositiveMap.cases_inside _ _ _ f q member,
      SFinite.PositiveMap.cases_inside _ _ _ g q' member']
    refine firsts f g agree _ _ ⟨?_, q.property, q'.property, r⟩
    exact Sum.inl.inj ((Hom.leftPayload_spec _ ⟨q, member⟩).symm.trans
      (tags.trans (Hom.leftPayload_spec _ ⟨q', member'⟩)))
  · have nonmember' :
        ¬Hom.leftRegion (Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists')) q' := by
      show ¬(Safe.meaningOn scrutinee' region' (Safe.fixRead_sumCases_scrutinee exists') q').isLeft = true
      rw [← tags]
      exact member
    rw [SFinite.PositiveMap.cases_outside _ _ _ f q member,
      SFinite.PositiveMap.cases_outside _ _ _ g q' nonmember']
    refine seconds f g agree _ _ ⟨?_, q.property, q'.property, r⟩
    exact Sum.inr.inj ((Hom.rightPayload_spec _ ⟨q, member⟩).symm.trans
      (tags.trans (Hom.rightPayload_spec _ ⟨q', nonmember'⟩)))

end Cases

/-! ### Operator values

A body's reading at an approximant and a point, case by case: a child that
never names `again` reads its own law (`fixChild_own_operator`), a call reads
the approximant at the state's invariant point (`fixChild_call_operator`), a
bind read on the whole extension of its region binds its source's reading into
its continuation's at the drawn value beside the point
(`fixChild_bind_operator`), and a case split reads the branch its scrutinee
selects (`fixChild_cases_operator`). Each also gives the reading's existence. -/

/-- A call `force (app again state)` names `again`. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.omits_call
    {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    (scope : Safe.FixScope state result context current)
    (argument : Syntax.Core.Phrase current (.val state)) :
    scope.omits (Syntax.Core.Phrase.force (.app (.var scope.again) argument)) = false := by
  show (Syntax.Core.Phrase.force <$>
      (Syntax.Core.Phrase.app <$> (Syntax.Core.Phrase.var <$> scope.drop scope.again) <*>
        Syntax.Binding.PartialRenaming.renameOption argument scope.drop)).isSome = false
  rw [scope.dropAgain]
  rfl

section Operators

variable {context current : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
  (scope : Safe.FixScope state result context current) (invariant : Safe.Invariant state context)

/-- A child that never names `again`, safe on a region, reads its own law
there at every approximant. -/
@[trust_claim] theorem fixChild_own_operator {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty)) (omitted : scope.omits phrase = true)
    {region : Safe.Region current} (safe : Safe phrase region) :
    ∃ reads : (Safe.fixChild scope phrase (Safe.denoteOn phrase region)
        (Safe.fixRead phrase scope invariant region)).Dom,
      ∀ family point,
        ((Safe.fixChild scope phrase (Safe.denoteOn phrase region)
                (Safe.fixRead phrase scope invariant region)).get
              reads).operator
            family point =
          Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.meaningOn phrase region safe point) := by
  refine ⟨StateLoop.fixChild_own_dom_of scope phrase omitted safe, fun family point => ?_⟩
  rw [StateLoop.fixChild_own_get scope phrase omitted]
  exact (congrArg
    (fun reading : Hom region.space (Space.Monad.laws grade (Space.Types.space ty)) =>
      Space.Monad.Laws.embed grade (Space.Types.space ty) (reading point))
    (Safe.meaningOn_eq_get phrase region safe)).symm

/-- A call of `again` at a state that never names it, safe on a region whose
states lie in the invariant beside the outer environment, reads the
approximant there. -/
@[trust_claim] theorem fixChild_call_operator (argument : Syntax.Core.Phrase current (.val state))
    (omitted : scope.omits argument = true) {region : Safe.Region current}
    (safe : Safe argument region)
    (holds : ∀ point,
      invariant (Safe.meaningOn argument region safe point, scope.outer point.val)) :
    ∃ reads : (Safe.fixChild scope (.force (.app (.var scope.again) argument))
        (Safe.denoteOn (.force (.app (.var scope.again) argument)) region)
        (Safe.fixRead (.force (.app (.var scope.again) argument)) scope invariant region)).Dom,
      ∀ family point,
        ((Safe.fixChild scope (.force (.app (.var scope.again) argument))
                (Safe.denoteOn (.force (.app (.var scope.again) argument)) region)
                (Safe.fixRead (.force (.app (.var scope.again) argument)) scope invariant
                  region)).get
              reads).operator
            family point =
          family
            ⟨(Safe.meaningOn argument region safe point, scope.outer point.val), holds point⟩ := by
  have opened : (Safe.fixRead (.force (.app (.var scope.again) argument)) scope invariant
      region).Dom :=
    Safe.fixRead_force rfl (Safe.fixRead_app ⟨rfl, omitted, rfl, safe, fun point => by
      show invariant ((Safe.denoteOn argument region).get safe point, scope.outer point.val)
      rw [← Safe.meaningOn_eq_get]
      exact holds point⟩)
  refine ⟨StateLoop.fixChild_opened_dom_of scope _ (scope.omits_call argument) opened,
    fun family point => ?_⟩
  rw [StateLoop.fixChild_opened_get scope _ (scope.omits_call argument), Safe.fixRead_force_get]
  exact congrArg family (Subtype.ext (fixRead_app_val (Safe.fixRead_force_child opened) safe point))

/-- A bind that names `again`, whose source reads on a region and whose
continuation reads on the whole extension of it, reads at every approximant and
point as the source's reading there bound into the continuation's at each drawn
value beside the point. -/
@[trust_claim] theorem fixChild_bind_operator {left right : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    {region : Safe.Region current}
    (sourceReads : (Safe.fixChild scope source (Safe.denoteOn source region)
      (Safe.fixRead source scope invariant region)).Dom)
    (bodyReads : (Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
      (Safe.fixRead body (scope.cons first) invariant (region.extend first))).Dom) :
    ∃ reads : (Safe.fixChild scope (.bind source body) (Safe.denoteOn (.bind source body) region)
        (Safe.fixRead (.bind source body) scope invariant region)).Dom,
      ∀ family point,
        ((Safe.fixChild scope (.bind source body) (Safe.denoteOn (.bind source body) region)
                (Safe.fixRead (.bind source body) scope invariant region)).get
              reads).operator
            family point =
          SFinite.bind
            (((Safe.fixChild scope source (Safe.denoteOn source region)
                  (Safe.fixRead source scope invariant region)).get
                sourceReads).operator
              family point)
            (Hom.comp
              (((Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
                    (Safe.fixRead body (scope.cons first) invariant (region.extend first))).get
                  bodyReads).operator
                family)
              (Hom.comp (region.extendMap first)
                (Space.pair (Hom.identity _) (Hom.constant _ _ point)))) := by
  have measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion (region.extend first)) :=
    Safe.measurable_of_forall (set := region.bindRegion (region.extend first)) fun point =>
      point.1.property
  have safe : ∀ family point,
      SFinite.safe
        (((Safe.fixChild scope source (Safe.denoteOn source region)
              (Safe.fixRead source scope invariant region)).get
            sourceReads).operator
          family)
        (region.bindRegion (region.extend first)) point := fun _ point =>
          Safe.safe_of_forall _ point fun _ => point.property
  have opened : (Safe.fixRead (.bind source body) scope invariant region).Dom :=
    Safe.fixRead_bind sourceReads (region.extend first) measurable bodyReads safe
  refine ⟨StateLoop.fixChild_opened_dom_of scope _ named opened, fun family point => ?_⟩
  rw [StateLoop.fixChild_opened_get scope _ named,
    fixRead_bind_operator opened (region.extend first) measurable bodyReads safe family,
    SFinite.PositiveMap.bindContext_operator, SFinite.bindContext_apply]
  congr 1
  apply Hom.ext
  intro value
  exact SFinite.PositiveMap.extendZero_inside measurable _ family (point, value) point.property

/-- A case split that names `again`, on a scrutinee that never names it and is
safe on a region, reads at every approximant and point as the branch the
scrutinee selects, at the selected value beside the point. -/
@[trust_claim] theorem fixChild_cases_operator {left right ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade} (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty))
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    (omitted : scope.omits scrutinee = true) {region : Safe.Region current}
    (safe : Safe scrutinee region)
    (firstReads : (Safe.fixChild (scope.cons left) first
      (Safe.denoteOn first (region.leftCases (Safe.meaningOn scrutinee region safe)))
      (Safe.fixRead first (scope.cons left) invariant
        (region.leftCases (Safe.meaningOn scrutinee region safe)))).Dom)
    (secondReads : (Safe.fixChild (scope.cons right) second
      (Safe.denoteOn second (region.rightCases (Safe.meaningOn scrutinee region safe)))
      (Safe.fixRead second (scope.cons right) invariant
        (region.rightCases (Safe.meaningOn scrutinee region safe)))).Dom) :
    ∃ reads : (Safe.fixChild scope (.sumCases scrutinee first second)
        (Safe.denoteOn (.sumCases scrutinee first second) region)
        (Safe.fixRead (.sumCases scrutinee first second) scope invariant region)).Dom,
      ∀ family point,
        (∀ value (selected : Safe.meaningOn scrutinee region safe point = .inl value),
            ((Safe.fixChild scope (.sumCases scrutinee first second)
                    (Safe.denoteOn (.sumCases scrutinee first second) region)
                    (Safe.fixRead (.sumCases scrutinee first second) scope invariant region)).get
                  reads).operator
                family point =
              ((Safe.fixChild (scope.cons left) first
                    (Safe.denoteOn first (region.leftCases (Safe.meaningOn scrutinee region safe)))
                    (Safe.fixRead first (scope.cons left) invariant
                      (region.leftCases (Safe.meaningOn scrutinee region safe)))).get
                  firstReads).operator
                family ⟨(value, point.val), point.property, selected⟩) ∧
          (∀ value (selected : Safe.meaningOn scrutinee region safe point = .inr value),
            ((Safe.fixChild scope (.sumCases scrutinee first second)
                    (Safe.denoteOn (.sumCases scrutinee first second) region)
                    (Safe.fixRead (.sumCases scrutinee first second) scope invariant region)).get
                  reads).operator
                family point =
              ((Safe.fixChild (scope.cons right) second
                    (Safe.denoteOn second
                      (region.rightCases (Safe.meaningOn scrutinee region safe)))
                    (Safe.fixRead second (scope.cons right) invariant
                      (region.rightCases (Safe.meaningOn scrutinee region safe)))).get
                  secondReads).operator
                family ⟨(value, point.val), point.property, selected⟩) := by
  have opened : (Safe.fixRead (.sumCases scrutinee first second) scope invariant region).Dom := by
    revert firstReads secondReads
    rw [Safe.meaningOn_eq_get scrutinee region safe]
    exact Safe.fixRead_sumCases omitted safe
  refine ⟨StateLoop.fixChild_opened_dom_of scope _ named opened, fun family point => ⟨?_, ?_⟩⟩
  · intro value selected
    have member : Hom.leftRegion (Safe.meaningOn scrutinee region safe) point := by
      show (Safe.meaningOn scrutinee region safe point).isLeft = true
      rw [show Safe.meaningOn scrutinee region safe point = .inl value from selected]
      rfl
    have payload : Hom.leftPayload (Safe.meaningOn scrutinee region safe) ⟨point, member⟩ = value :=
      Sum.inl.inj ((Hom.leftPayload_spec _ ⟨point, member⟩).symm.trans selected)
    rw [StateLoop.fixChild_opened_get scope _ named, Safe.fixRead_sumCases_get,
      SFinite.PositiveMap.cases_inside _ _ _ family point member]
    show ((Safe.fixChild (scope.cons left) first _ _).get _).operator family
        ((region.leftCasesMap _) ⟨point, member⟩) = _
    congr 1
    exact Subtype.ext (Prod.ext payload rfl)
  · intro value selected
    have nonmember : ¬Hom.leftRegion (Safe.meaningOn scrutinee region safe) point := by
      show ¬(Safe.meaningOn scrutinee region safe point).isLeft = true
      rw [show Safe.meaningOn scrutinee region safe point = .inr value from selected]
      exact Bool.false_ne_true
    have payload : Hom.rightPayload (Safe.meaningOn scrutinee region safe) ⟨point, nonmember⟩ =
        value := Sum.inr.inj ((Hom.rightPayload_spec _ ⟨point, nonmember⟩).symm.trans selected)
    rw [StateLoop.fixChild_opened_get scope _ named, Safe.fixRead_sumCases_get,
      SFinite.PositiveMap.cases_outside _ _ _ family point nonmember]
    show ((Safe.fixChild (scope.cons right) second _ _).get _).operator family
        ((region.rightCasesMap _) ⟨point, nonmember⟩) = _
    congr 1
    exact Subtype.ext (Prod.ext payload rfl)

end Operators

end RePPL.Ch.Meaning.Fix.Induction
