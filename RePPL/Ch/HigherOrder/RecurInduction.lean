import RePPL.Ch.HigherOrder.RecurLaw
import Problib.QuasiBorel.SFinite.Iteration.Induction
import Trust.Claim

set_option autoImplicit false

/-!
# Fixpoint induction for `recur`

Two recursions are compared through their bodies' positive readings
(`Recur.bodyReading`), by Problib's fixpoint induction
(`SFinite.least_agree`). When one step of each reading keeps paired tests
equal at related points of the two recursions, their meanings integrate the
tests equally there (`interpret_recur_agree`). Decoded tests give equality of
laws (`interpret_recur_eq`), a bound on them a lower bound
(`interpret_recur_le`), and a class that holds the mass pair equal mass
(`interpret_recur_mass`). At the probability grade, the unweighted pair
`(1, 1)` makes a delivered recursion ready at its root points
(`Recur.ready_of_agree`).

The step is a statement about readings at every pair of s-finite families,
never about ordinary meanings. `bind (force self) (fun _ => ret u)` and
`ret u` have the same meaning at every probability law of `self`, and their
least laws differ (`Recur.lean`). A reading is a `PositiveMap` because each
child that never names the recursive binder is read as its own law, on the
environment with the binder erased, and a call reads the approximant at the
captured environment, so the least family exists without a new existence
theorem (`SFinite.least`).

The step is built from Problib's rule per constructor (`SFinite.Keeps`), and
`keeps_leaf`, `keeps_call`, `keeps_bind` and `keeps_cases` state those rules
for the reading's constructors with decoded tests. A bind's delivered
continuation, its case splits and its calls respect the decoding: they are
related wherever the bound value decodes to the source's.
-/

namespace RePPL.Ch.HigherOrder

open Problib
open QuasiBorel.SFinite (Agree Bounds Keeps decoded)

namespace Recur

variable {context context' : Ctx} {grade grade' : Grade} {ty ty' : Ty}

/-- Read at any held law, a recursion's meaning is its body reading's least
law. -/
@[trust_claim] theorem interpret_recur_least (body : Phrase (.thunk grade ty :: context) (.code grade ty))
    (interpretable : Interpretable (Phrase.recur body)) (slot : (space (.thunk grade ty)).Carrier)
    (point : (environment context).Carrier) :
    Laws.embed grade (space ty) (interpret (.recur body) interpretable point) =
      QuasiBorel.SFinite.least ((bodyReading body).get interpretable.1) (slot, point) :=
  (congrArg (fun family : QuasiBorel.SFinite.FamilyHom (environment context) (space ty) =>
    family point) (interpret_recur_embed body interpretable)).trans
      (least_slot interpretable.1 _ slot point)

/-- A delivered probability recursion is ready when its tests hold the
unweighted pair `(1, 1)` and each of its root points is related to one of the
source's (`start`). Mass one carries over at those root points only, which is
all a recursion's law reads. A weighted sampler keeps its own readiness
premise: its pair `(1, w)` equates mass with expected weight. -/
@[trust_claim] theorem ready_of_agree
    {body : Phrase (.thunk .prob ty :: context) (.code .prob ty)}
    {body' : Phrase (.thunk .prob ty' :: context') (.code .prob ty')}
    (interpretable : Interpretable (Phrase.recur body)) (reading' : (bodyReading body').Dom)
    {related : (Outer context .prob ty).Carrier → (Outer context' .prob ty').Carrier → Prop}
    {tests : QuasiBorel.SFinite.Tests (space ty) (space ty')}
    (unit : tests (fun _ => Real.ENNReal.one) (fun _ => Real.ENNReal.one))
    (step : Keeps related tests related tests ((bodyReading body).get interpretable.1)
      ((bodyReading body').get reading'))
    (slot' : (environment context').Carrier → (space (.thunk .prob ty')).Carrier)
    (start : ∀ point', ∃ slot point, related (slot, point) (slot' point', point')) :
    Interpretable (Phrase.recur body') := by
  refine Interpretable.recur reading' slot' fun _ point' => ?_
  obtain ⟨slot, point, r⟩ := start point'
  have source : Measure.Measure.IsProbability
      (QuasiBorel.SFinite.least ((bodyReading body).get interpretable.1) (slot, point)).val :=
    ⟨by rw [← interpret_recur_least body interpretable slot point]
        exact QuasiBorel.SFinite.ofProbability_univ _⟩
  exact (QuasiBorel.SFinite.least_probability_iff _ _).1
    (QuasiBorel.SFinite.probability_of_agree _ _ unit step r source)

variable {body : Phrase (.thunk grade ty :: context) (.code grade ty)}
  {body' : Phrase (.thunk grade' ty' :: context') (.code grade' ty')}
  (interpretable : Interpretable (Phrase.recur body))
  (interpretable' : Interpretable (Phrase.recur body'))
  {related : (Outer context grade ty).Carrier → (Outer context' grade' ty').Carrier → Prop}
  {slot : (space (.thunk grade ty)).Carrier} {point : (environment context).Carrier}
  {slot' : (space (.thunk grade' ty')).Carrier} {point' : (environment context').Carrier}

/-- Fixpoint induction for two recursions: what one step of each body's
reading keeps, at every pair of families, their meanings have. -/
@[trust_claim] theorem interpret_recur_agree {tests : QuasiBorel.SFinite.Tests (space ty) (space ty')}
    (step : Keeps related tests related tests ((bodyReading body).get interpretable.1)
      ((bodyReading body').get interpretable'.1))
    (r : related (slot, point) (slot', point')) {t t'} (paired : tests t t') :
    Measure.lintegral (Laws.embed grade (space ty) (interpret (.recur body) interpretable point)).val t =
      Measure.lintegral (Laws.embed grade' (space ty') (interpret (.recur body') interpretable' point')).val t' := by
  rw [interpret_recur_least body interpretable slot point,
    interpret_recur_least body' interpretable' slot' point']
  exact QuasiBorel.SFinite.least_agree _ _ related tests step _ _ r t t' paired

/-- Equality of laws through a measurable decoding of the second recursion's
results. -/
@[trust_claim] theorem interpret_recur_eq (decode : QuasiBorel.Hom (space ty') (space ty))
    (step : Keeps related (decoded decode) related (decoded decode)
      ((bodyReading body).get interpretable.1) ((bodyReading body').get interpretable'.1))
    (r : related (slot, point) (slot', point')) :
    Laws.embed grade (space ty) (interpret (.recur body) interpretable point) =
      QuasiBorel.SFinite.map decode
        (Laws.embed grade' (space ty') (interpret (.recur body') interpretable' point')) := by
  rw [interpret_recur_least body interpretable slot point,
    interpret_recur_least body' interpretable' slot' point']
  exact QuasiBorel.SFinite.eq_of_agree_decoded decode
    (QuasiBorel.SFinite.least_agree _ _ related _ step) r

/-- A lower bound on the second recursion's law, through a decoding. -/
@[trust_claim] theorem interpret_recur_le (decode : QuasiBorel.Hom (space ty') (space ty))
    (step : ∀ f f', Bounds related (decoded decode) f f' →
      Bounds related (decoded decode) (((bodyReading body).get interpretable.1).operator f)
        (((bodyReading body').get interpretable'.1).operator f'))
    (r : related (slot, point) (slot', point')) {set : Measure.Set (space ty).Carrier}
    (measurable : (space ty).toMeasurable.Measurable set) :
    Real.ENNReal.le ((Laws.embed grade (space ty) (interpret (.recur body) interpretable point)).val set)
      ((QuasiBorel.SFinite.map decode
        (Laws.embed grade' (space ty') (interpret (.recur body') interpretable' point'))).val set) := by
  rw [interpret_recur_least body interpretable slot point,
    interpret_recur_least body' interpretable' slot' point']
  exact QuasiBorel.SFinite.le_of_bounds_decoded decode
    (QuasiBorel.SFinite.least_bounds _ _ related _ step) r @measurable

/-- Equal mass, read off agreement on a class that holds the mass pair. -/
@[trust_claim] theorem interpret_recur_mass {tests : QuasiBorel.SFinite.Tests (space ty) (space ty')}
    (unit : tests (fun _ => Real.ENNReal.one) (fun _ => Real.ENNReal.one))
    (step : Keeps related tests related tests ((bodyReading body).get interpretable.1)
      ((bodyReading body').get interpretable'.1))
    (r : related (slot, point) (slot', point')) :
    QuasiBorel.SFinite.mass _ (Laws.embed grade (space ty) (interpret (.recur body) interpretable point)) =
      QuasiBorel.SFinite.mass _ (Laws.embed grade' (space ty') (interpret (.recur body') interpretable' point')) := by
  rw [interpret_recur_least body interpretable slot point,
    interpret_recur_least body' interpretable' slot' point']
  exact QuasiBorel.SFinite.mass_eq_of_agree unit
    (QuasiBorel.SFinite.least_agree _ _ related tests step) r

/-! ### The reading's constructors, with decoded tests -/

variable {current current' : Ctx} {result result' : Ty}
  {outer : (Outer context grade ty).Carrier → (Outer context' grade' ty').Carrier → Prop}
  {decodeRoot : QuasiBorel.Hom (space ty') (space ty)}
  {inner : (environment current).Carrier → (environment current').Carrier → Prop}

/-- Related environments under one more binder hold values that decode to
each other there. -/
@[trust_claim] def Cons {first first' : Ty} (decode : QuasiBorel.Hom (space first') (space first))
    (inner : (environment current).Carrier → (environment current').Carrier → Prop) :
    (environment (first :: current)).Carrier → (environment (first' :: current')).Carrier → Prop :=
  fun q q' => q.1 = decode q'.1 ∧ inner q.2 q'.2

/-- Leaves whose laws agree after the decoding at related environments. -/
@[trust_claim] theorem keeps_leaf {childGrade childGrade' : Grade}
    {decode : QuasiBorel.Hom (space result') (space result)}
    {meaning : QuasiBorel.Hom (environment current) (laws childGrade (space result))}
    {meaning' : QuasiBorel.Hom (environment current') (laws childGrade' (space result'))}
    (equal : ∀ q q', inner q q' → Laws.embed childGrade (space result) (meaning q) =
      QuasiBorel.SFinite.map decode (Laws.embed childGrade' (space result') (meaning' q'))) :
    Keeps outer (decoded decodeRoot) inner (decoded decode) (leaf meaning) (leaf meaning') :=
  QuasiBorel.SFinite.Keeps.constant (QuasiBorel.SFinite.agree_decoded_of_eq decode equal)

/-- Calls at related captured environments. -/
@[trust_claim] theorem keeps_call (scope : Scope context grade ty current)
    (scope' : Scope context' grade' ty' current')
    (captured : ∀ q q', inner q q' → outer (scope.capture q) (scope'.capture q')) :
    Keeps outer (decoded decodeRoot) inner (decoded decodeRoot) (call scope) (call scope') :=
  QuasiBorel.SFinite.Keeps.call _ _ captured

@[trust_claim] theorem keeps_bind {first first' : Ty}
    {decode : QuasiBorel.Hom (space first') (space first)}
    {decodeOut : QuasiBorel.Hom (space result') (space result)}
    {source : Map context grade ty current first} {source' : Map context' grade' ty' current' first'}
    {body : Map context grade ty (first :: current) result}
    {body' : Map context' grade' ty' (first' :: current') result'}
    (sources : Keeps outer (decoded decodeRoot) inner (decoded decode) source source')
    (bodies : Keeps outer (decoded decodeRoot) (Cons decode inner) (decoded decodeOut) body body') :
    Keeps outer (decoded decodeRoot) inner (decoded decodeOut) (bind source body)
      (bind source' body') :=
  QuasiBorel.SFinite.Keeps.bindContext sources
    (fun _ _ paired => QuasiBorel.SFinite.decoded_measurable decodeOut paired)
    (QuasiBorel.SFinite.decoded_pullback decode decodeOut
      (QuasiBorel.SFinite.Keeps.precomp bodies _ _ fun _ _ r => ⟨r.2, r.1⟩))

/-- Case splits whose scrutinees select the same branch with the same payload
at related environments. -/
@[trust_claim] theorem keeps_cases {left right : Ty}
    {decodeOut : QuasiBorel.Hom (space result') (space result)}
    {scrutinee : QuasiBorel.Hom (environment current) (space (.sum left right))}
    {scrutinee' : QuasiBorel.Hom (environment current') (space (.sum left right))}
    {first : Map context grade ty (left :: current) result}
    {first' : Map context' grade' ty' (left :: current') result'}
    {second : Map context grade ty (right :: current) result}
    {second' : Map context' grade' ty' (right :: current') result'}
    (same : ∀ q q', inner q q' → scrutinee q = scrutinee' q')
    (firsts : Keeps outer (decoded decodeRoot)
      (Cons (QuasiBorel.Hom.identity _) inner) (decoded decodeOut) first first')
    (seconds : Keeps outer (decoded decodeRoot)
      (Cons (QuasiBorel.Hom.identity _) inner) (decoded decodeOut) second second') :
    Keeps outer (decoded decodeRoot) inner (decoded decodeOut) (cases scrutinee first second)
      (cases scrutinee' first' second') := by
  refine QuasiBorel.SFinite.Keeps.precomp (QuasiBorel.SFinite.Keeps.copair firsts seconds) _ _ ?_
  intro q q' r
  rw [sumCases_apply, sumCases_apply, same q q' r]
  cases scrutinee' q' with
  | inl value => exact ⟨rfl, r⟩
  | inr value => exact ⟨rfl, r⟩

end Recur

end RePPL.Ch.HigherOrder
