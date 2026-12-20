module

public import RePPL.Ch.Meaning.Space.Rank
public import RePPL.Ch.Meaning.Space.Comparison
public import RePPL.Ch.Carrier.Points
public import RePPL.Ch.Meaning.RecursiveRead
public import Probability.QuasiBorel.Ranked
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# A rank type ranks a space

A rank of a rank type, read at a space's points through a morphism, ranks the
space (`ofRank`): a point's level is its rank's raw value, ordered as the rank
type orders it, which is well-founded. The levels are countable, since a rank
type is a key (`RankType.key`) and a key's enumeration codes its values
injectively. Every random element meets the levels measurably: the points at
one code are the preimage of a singleton or of the empty set under the rank,
read on the rank type's measurable carrier.
-/

namespace RePPL.Ch.Syntax.Core.RankType

/-- A rank type is a key: naturals and their products. -/
def key : {ty : Type.Ty} → RankType ty → Key ty
  | _, .nat => .nat
  | _, .product left right => .product left.key right.key

end RePPL.Ch.Syntax.Core.RankType

namespace RePPL.Ch.Meaning.Space.Ranking

open Probability

variable {X : QuasiBorel.Space Types.randomSource} {rankTy : Syntax.Type.Ty}

/-- A rank's raw value at a point, read through the rank type's measurable
carrier. -/
noncomputable def rankValue (order : Syntax.Core.RankType rankTy) (rank : QuasiBorel.Hom X (Types.space rankTy))
    (point : X.Carrier) : rankTy.denote Carrier.Base.base :=
  Comparison.toAtomic order.key.firstOrder (rank point)

/-- A rank ranks the space it reads: a point's level is its rank's raw value,
ordered by the rank type's well-order, and coded by the rank type's
enumeration. -/
noncomputable def ofRank (order : Syntax.Core.RankType rankTy) (rank : QuasiBorel.Hom X (Types.space rankTy)) :
    QuasiBorel.Ranking X where
  Level := rankTy.denote Carrier.Base.base
  lt := (order.order Carrier.Base.base).lt
  wellFounded := (order.order Carrier.Base.base).wf
  level := rankValue order rank
  code := (order.key.enumeration Carrier.Base.base).encode
  injective := fun first second same =>
    (order.key.enumeration Carrier.Base.base).encode_injective first second same
  classifies := by
    intro random accepted code
    have coded : order.key.firstOrder.space.Measurable
        (fun value => (order.key.enumeration Carrier.Base.base).encode value = code) := by
      by_cases named : ∃ value, (order.key.enumeration Carrier.Base.base).encode value = code
      · obtain ⟨value, encoded⟩ := named
        have same : (fun other => (order.key.enumeration Carrier.Base.base).encode other = code) =
            Measure.Set.singleton value :=
          Measure.Set.ext fun other =>
            ⟨fun found => (order.key.enumeration Carrier.Base.base).encode_injective _ _
                (found.trans encoded.symm),
              fun equal => equal ▸ encoded⟩
        rw [same]
        exact order.key.firstOrder.singleton_measurable value
      · have none : (fun other => (order.key.enumeration Carrier.Base.base).encode other = code) =
            Measure.Set.empty :=
          Measure.Set.ext fun other => ⟨fun found => named ⟨other, found⟩, False.elim⟩
        rw [none]
        exact order.key.firstOrder.space.empty
    exact (Comparison.toAtomic order.key.firstOrder).map_random (rank.map_random accepted) coded

/-- Levels are compared as the rank type compares raw ranks. -/
theorem ofRank_lt (order : Syntax.Core.RankType rankTy) (rank : QuasiBorel.Hom X (Types.space rankTy))
    (first second : rankTy.denote Carrier.Base.base) :
    (ofRank order rank).lt first second ↔ order.lt Carrier.Base.base first second := by
  show (order.order Carrier.Base.base).lt first second ↔ _
  rw [Syntax.Core.RankType.order_lt]

/-- The masked call's law when the target rank does not descend: the Dirac law
at `Sum.inl ()`. -/
@[trust_claim] noncomputable def blankLaw (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty) :
    (Monad.laws grade (Types.space (.sum .unit result))).Carrier :=
  Monad.Laws.unit grade (Types.space (.sum .unit result)) (Sum.inl ())

/-- Lift a result law into a call's `Sum.inr` law at either grade. -/
@[trust_claim] noncomputable def wrapResult :
    (grade : Syntax.Type.Grade) → (result : Syntax.Type.Ty) →
      QuasiBorel.Hom (Monad.laws grade (Types.space result))
        (Monad.laws grade (Types.space (.sum .unit result)))
  | .prob, result =>
      QuasiBorel.Probability.map (QuasiBorel.Space.inr (Types.space .unit) (Types.space result))
  | .sfin, result =>
      QuasiBorel.SFinite.map (QuasiBorel.Space.inr (Types.space .unit) (Types.space result))

/-- Rank `((current, point), target)` pairs by `(rank target, rank current)`. -/
noncomputable def pairRanking {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy)) :
    QuasiBorel.Ranking
      (QuasiBorel.Space.product
        (QuasiBorel.Space.product (Types.space state) parameter)
        (Types.space state)) :=
  ofRank (.product order order)
    (QuasiBorel.Space.pair
      (QuasiBorel.Hom.comp rank (QuasiBorel.Space.second _ _))
      (QuasiBorel.Hom.comp rank
        (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.first _ _))))

/-- Uncurried masked recursive call: answers `family (target, point)` where
`rank target < rank current`, and `blankLaw` otherwise. -/
@[trust_claim] noncomputable def rankCall {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result)))) :
    QuasiBorel.Hom
      (QuasiBorel.Space.product
        (QuasiBorel.Space.product (Types.space state) parameter)
        (Types.space state))
      (Monad.laws grade (Types.space (.sum .unit result))) :=
  (pairRanking order rank).glue (blankLaw grade result)
    (fun levels => (order.order Carrier.Base.base).lt levels.1 levels.2)
    (fun _ _ =>
      QuasiBorel.Hom.comp family
        (QuasiBorel.Space.pair (QuasiBorel.Space.second _ _)
          (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.first _ _))))

/-- The masked recursive handle at a state and parameter. -/
@[trust_claim] noncomputable def rankMask {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result)))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Types.space (.arrow state (.thunk grade (.sum .unit result)))) :=
  QuasiBorel.Space.curry (rankCall order grade result rank family)

@[trust_claim] theorem rankMask_lt {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result))))
    {current target : (Types.space state).Carrier} (point : parameter.Carrier)
    (descends : (order.order Carrier.Base.base).lt
      (rankValue order rank target) (rankValue order rank current)) :
    rankMask order grade result rank family (current, point) target = family (target, point) := by
  change rankCall order grade result rank family ((current, point), target) = family (target, point)
  exact (pairRanking order rank).glue_kept (blankLaw grade result)
    (fun levels => (order.order Carrier.Base.base).lt levels.1 levels.2) _ (x := ((current, point), target))
    descends

@[trust_claim] theorem rankMask_not_lt {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result))))
    {current target : (Types.space state).Carrier} (point : parameter.Carrier)
    (blocked : ¬ (order.order Carrier.Base.base).lt
      (rankValue order rank target) (rankValue order rank current)) :
    rankMask order grade result rank family (current, point) target = blankLaw grade result := by
  letI := Classical.propDecidable
  exact dite_eq_right blocked

@[trust_claim] theorem rankMask_apply {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade) (result : Syntax.Type.Ty)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result))))
    (current target : (Types.space state).Carrier) (point : parameter.Carrier) :
    rankMask order grade result rank family (current, point) target =
      (open Classical in
        if (order.order Carrier.Base.base).lt
            (rankValue order rank target) (rankValue order rank current) then
          family (target, point)
        else
          blankLaw grade result) := by
  letI := Classical.propDecidable
  by_cases descends : (order.order Carrier.Base.base).lt
      (rankValue order rank target) (rankValue order rank current)
  · rw [ite_eq_left descends, rankMask_lt order grade result rank family point descends]
  · rw [ite_eq_right descends, rankMask_not_lt order grade result rank family point descends]

/-- Rank `(state, parameter)` pairs by the state's rank. -/
noncomputable def stateRanking {parameter : QuasiBorel.Space Types.randomSource}
    {state : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy)) :
    QuasiBorel.Ranking (QuasiBorel.Space.product (Types.space state) parameter) :=
  ofRank order (QuasiBorel.Hom.comp rank (QuasiBorel.Space.first _ _))

/-- Run the body at each state and parameter against the masked handle of a
call family. -/
@[trust_claim] noncomputable def rankStep {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result)))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result)))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space result)) :=
  QuasiBorel.Hom.comp body
    (QuasiBorel.Space.pair (QuasiBorel.Space.first _ _)
      (QuasiBorel.Space.pair (rankMask order grade result rank family)
        (QuasiBorel.Space.second _ _)))

/-- The operator on `Sum.inr`-wrapped call families induced by `rankStep`. -/
@[trust_claim] noncomputable def rankOperator {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result)))
    (family : QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result)))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result))) :=
  QuasiBorel.Hom.comp (wrapResult grade result) (rankStep order grade rank body family)

/-- `rankOperator` reads its family only at states of strictly lower rank. -/
@[trust_claim] theorem rankOperator_guarded {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))) :
    (stateRanking order rank).Guarded (rankOperator order grade rank body) := by
  letI := Classical.propDecidable
  intro left right pair agree
  have sameMask :
      rankMask order grade result rank left pair =
        rankMask order grade result rank right pair := by
    apply QuasiBorel.Hom.ext
    intro target
    obtain ⟨current, point⟩ := pair
    by_cases descends : (order.order Carrier.Base.base).lt
        (rankValue order rank target) (rankValue order rank current)
    · rw [rankMask_lt order grade result rank left point descends,
        rankMask_lt order grade result rank right point descends]
      exact agree (target, point) descends
    · rw [rankMask_not_lt order grade result rank left point descends,
        rankMask_not_lt order grade result rank right point descends]
  show wrapResult grade result (body (pair.1, (rankMask order grade result rank left pair, pair.2))) =
    wrapResult grade result (body (pair.1, (rankMask order grade result rank right pair, pair.2)))
  rw [sameMask]

/-- The unique fixed point of `rankOperator`, built with `blankLaw` so the
target space needs no inhabitant of `result`. -/
@[trust_claim] noncomputable def rankFixCalls {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space (.sum .unit result))) :=
  (stateRanking order rank).rankedFix (blankLaw grade result)
    (rankOperator order grade rank body)

@[trust_claim] theorem rankFixCalls_unfold {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))) :
    rankOperator order grade rank body (rankFixCalls order grade rank body) =
      rankFixCalls order grade rank body :=
  (stateRanking order rank).rankedFix_unfold (rankOperator_guarded order grade rank body)
    (blankLaw grade result)

/-- The ranked fixed-point law at every `(state, parameter)` pair. -/
@[trust_claim] noncomputable def rankFixStates {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))) :
    QuasiBorel.Hom (QuasiBorel.Space.product (Types.space state) parameter)
      (Monad.laws grade (Types.space result)) :=
  rankStep order grade rank body (rankFixCalls order grade rank body)

@[trust_claim] theorem rankFixCalls_eq_wrap {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))) :
    rankFixCalls order grade rank body =
      QuasiBorel.Hom.comp (wrapResult grade result) (rankFixStates order grade rank body) :=
  (rankFixCalls_unfold order grade rank body).symm

/-- Unfolding `rankFixStates` runs the body against the masked handle of
`rankFixStates` itself. -/
@[trust_claim] theorem rankFixStates_unfold {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result)))
    (current : (Types.space state).Carrier) (point : parameter.Carrier) :
    rankFixStates order grade rank body (current, point) =
      body (current,
        (rankMask order grade result rank
          (QuasiBorel.Hom.comp (wrapResult grade result)
            (rankFixStates order grade rank body))
          (current, point),
         point)) := by
  change body (current, (rankMask order grade result rank (rankFixCalls order grade rank body)
      (current, point), point)) = _
  rw [rankFixCalls_eq_wrap]

/-- The meaning of `rankFix`: `rankFixStates` evaluated at the initial state. -/
@[trust_claim] noncomputable def rankFixValue {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (initial : QuasiBorel.Hom parameter (Types.space state))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))) :
    QuasiBorel.Hom parameter (Monad.laws grade (Types.space result)) :=
  QuasiBorel.Hom.comp (rankFixStates order grade rank body)
    (QuasiBorel.Space.pair initial (QuasiBorel.Hom.identity parameter))

@[trust_claim] theorem rankFixValue_apply {parameter : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    (rank : QuasiBorel.Hom (Types.space state) (Types.space rankTy))
    (initial : QuasiBorel.Hom parameter (Types.space state))
    (body : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result)))
    (point : parameter.Carrier) :
    rankFixValue order grade rank initial body point =
      rankFixStates order grade rank body (initial point, point) :=
  rfl

/-- Ranked recursions whose ranks, initial states, and bodies agree at a
parameter agree there. -/
@[trust_claim] theorem rankFixValue_congr_at {parameter other : QuasiBorel.Space Types.randomSource}
    {state result : Syntax.Type.Ty} (order : Syntax.Core.RankType rankTy)
    (grade : Syntax.Type.Grade)
    {firstRank secondRank : QuasiBorel.Hom (Types.space state) (Types.space rankTy)}
    {firstInitial : QuasiBorel.Hom parameter (Types.space state)}
    {secondInitial : QuasiBorel.Hom other (Types.space state)}
    {firstBody : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          parameter))
      (Monad.laws grade (Types.space result))}
    {secondBody : QuasiBorel.Hom
      (QuasiBorel.Space.product (Types.space state)
        (QuasiBorel.Space.product
          (Types.space (.arrow state (.thunk grade (.sum .unit result))))
          other))
      (Monad.laws grade (Types.space result))}
    {firstPoint : parameter.Carrier} {secondPoint : other.Carrier}
    (ranks : ∀ current, firstRank current = secondRank current)
    (initials : firstInitial firstPoint = secondInitial secondPoint)
    (bodies : ∀ current handle,
      firstBody (current, (handle, firstPoint)) = secondBody (current, (handle, secondPoint))) :
    rankFixValue order grade firstRank firstInitial firstBody firstPoint =
      rankFixValue order grade secondRank secondInitial secondBody secondPoint := by
  letI := Classical.propDecidable
  have rankValues : ∀ current, rankValue order firstRank current = rankValue order secondRank current :=
    fun current => congrArg (Comparison.toAtomic order.key.firstOrder) (ranks current)
  have statesAgree :
      ∀ level current,
        rankValue order firstRank current = level →
        rankFixStates order grade firstRank firstBody (current, firstPoint) =
          rankFixStates order grade secondRank secondBody (current, secondPoint) := by
    intro level
    induction level using (order.order Carrier.Base.base).wf.induction with
    | _ level previous =>
      intro current located
      rw [rankFixStates_unfold, rankFixStates_unfold]
      have sameMask :
          rankMask order grade result firstRank
              (QuasiBorel.Hom.comp (wrapResult grade result)
                (rankFixStates order grade firstRank firstBody))
              (current, firstPoint) =
            rankMask order grade result secondRank
              (QuasiBorel.Hom.comp (wrapResult grade result)
                (rankFixStates order grade secondRank secondBody))
              (current, secondPoint) := by
        apply QuasiBorel.Hom.ext
        intro target
        by_cases descends : (order.order Carrier.Base.base).lt
            (rankValue order firstRank target) (rankValue order firstRank current)
        · have secondDescends : (order.order Carrier.Base.base).lt
              (rankValue order secondRank target) (rankValue order secondRank current) := by
            rwa [← rankValues target, ← rankValues current]
          rw [rankMask_lt order grade result firstRank _ firstPoint descends,
            rankMask_lt order grade result secondRank _ secondPoint secondDescends]
          exact congrArg (wrapResult grade result)
            (previous _ (located ▸ descends) target rfl)
        · have secondBlocked : ¬ (order.order Carrier.Base.base).lt
              (rankValue order secondRank target) (rankValue order secondRank current) := by
            rwa [← rankValues target, ← rankValues current]
          rw [rankMask_not_lt order grade result firstRank _ firstPoint descends,
            rankMask_not_lt order grade result secondRank _ secondPoint secondBlocked]
      rw [sameMask]
      exact bodies current _
  rw [rankFixValue_apply, rankFixValue_apply, initials]
  exact statesAgree _ (secondInitial secondPoint) rfl

end RePPL.Ch.Meaning.Space.Ranking
