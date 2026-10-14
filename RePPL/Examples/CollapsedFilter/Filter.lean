import RePPL.Examples.CollapsedFilter.Sampler

set_option autoImplicit false

/-! # Fearnhead's filter as a chain

`prefixSMC` runs over a chain: an initial program, then one bind of a step per
input. This module writes the collapsed filter's model as that chain over the
items. The state is the assignment. Item `k`'s step seats it by the urn's draw
(`drawStep`), then scores its predictive weight (`predictive`): the conjugate
step's evidence at its key, from the key's state after the items before it.
That weight is Fearnhead's per-step weight, `stepWeight`.

The state carries no per-table statistics. A Church tensor update is a
`tabulate`, `O(n)` per step, and recomputing the key's state over the `k`
earlier items is `O(k)`, so carrying them buys no asymptotic work. The chain
does `O(n²)` work per particle either way.

`filterUpTo_law` reads the chain over the first `count` items as the urn's
draw over them, weighed by their predictive weights. `filter_law` closes it at
every item with `drawUpTo_law` and `telescoping`: the chain has the law of the
collapsed allocation, `collapsedSource (urnUpTo chooser n)`.
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag RePPL.Ag.Templates
open Problib Problib.QuasiBorel

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-! ### Scoring the assignment at the head -/

section Score

variable {current : Ctx} {n : Nat}

/-- Score a weight and return the assignment at the head. -/
def scoreBlock (weight : Val (Assignment n :: current) .nnreal) : Code (Assignment n :: current) .sfin (Assignment n) :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score weight) ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit)

theorem scoreBlock_interpretable {weight : Val (Assignment n :: current) .nnreal} (weightI : Interpretable weight) :
    Interpretable (scoreBlock weight) :=
  ⟨weightI, (MemoBlock.liftRet_interpretable (value := .var (context := Assignment n :: current) .head) True.intro).rename _⟩

/-- The block is the Dirac law at the assignment, scaled by the weight. -/
theorem scoreBlock_apply {weight : Val (Assignment n :: current) .nnreal} (weightI : Interpretable weight)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment current).Carrier) :
    interpret (scoreBlock weight) (scoreBlock_interpretable weightI) (assignment, outer) =
      SFinite.scale _ (Real.ENNReal.finite (interpret weight weightI (assignment, outer)), SFinite.pure _ assignment) := by
  have liftI : Interpretable (Phrase.lift (Phrase.ret (Phrase.var (context := Assignment n :: current) .head))) :=
    True.intro
  refine (interpret_score_bind weight _ (scoreBlock_interpretable weightI) (assignment, outer)).trans ?_
  rw [show interpret ((Phrase.lift (Phrase.ret (Phrase.var .head))).weaken .unit) (scoreBlock_interpretable weightI).2
        ((), (assignment, outer)) = interpret _ liftI (assignment, outer) from
      interpret_rename_at _ liftI _ _ _ _ (fun _ => rfl),
    interpret_lift_ret]
  rfl

end Score

/-! ### The predictive weight -/

section Predictive

open Problib.Real

variable {context : Ctx} {n : Nat} (priorVariance likelihoodVariance : Val context .positive)
  (observations : Fin n → Val context .real)

/-- An item's predictive weight at a key: the conjugate step's evidence from
the key's state after the items before it, at unit evidence. -/
def predictiveAt (item : Fin n) : Val (.nat :: Assignment n :: context) .nnreal :=
  .projectSecond (.app (.lam (step likelihoodVariance observations item))
    (.pair (.projectFirst (stateAfter likelihoodVariance observations ((List.finRange n).take item.val)
      (priorState priorVariance))) (.nnrat 1)))

/-- An item's predictive weight at the key the assignment at the head gives it. -/
def predictive (item : Fin n) : Val (Assignment n :: context) .nnreal :=
  .app (.lam (predictiveAt priorVariance likelihoodVariance observations item)) (MemoBlock.itemKey (.var .head) item)

variable {priorVariance likelihoodVariance observations}
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include priorI likelihoodI observationsI in
theorem predictive_interpretable (item : Fin n) :
    Interpretable (predictive priorVariance likelihoodVariance observations item) :=
  ⟨⟨step_interpretable likelihoodI observationsI item,
    stateAfter_interpretable likelihoodI observationsI _ (priorState_interpretable priorI), True.intro⟩, by parts⟩

include priorI in
/-- The prior state reads the outer context alone. -/
theorem priorState_at (key other : Nat) (assignment moved : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret (priorState priorVariance) (priorState_interpretable priorI) (key, (assignment, outer)) =
      interpret (priorState priorVariance) (priorState_interpretable priorI) (other, (moved, outer)) := by
  have read := interpret_rename_at priorVariance priorI (beneathValue (n := n) (head := .nat)) (priorI.rename _)
  exact Prod.ext (Prod.ext rfl ((read _ outer fun _ => rfl).trans (read _ outer fun _ => rfl).symm)) rfl

/-- An item's predictive weight reads as Fearnhead's per-step weight at the
assignment's keys. -/
theorem predictive_apply (item : Fin n) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    ENNReal.finite (interpret (predictive priorVariance likelihoodVariance observations item)
        (predictive_interpretable priorI likelihoodI observationsI item) (assignment, outer)) =
      stepWeight (interpret likelihoodVariance likelihoodI outer)
        (fun item => interpret (observations item) (observationsI item) outer) (fun item => assignment (item, ()))
        (interpret (priorState priorVariance) (priorState_interpretable priorI) ((0 : Nat), (assignment, outer))) item := by
  have stateI := stateAfter_interpretable likelihoodI observationsI ((List.finRange n).take item.val)
    (priorState_interpretable priorI)
  let key := assignment (item, ())
  let unit := interpret (Phrase.nnrat (context := .nat :: Assignment n :: context) 1) True.intro (key, (assignment, outer))
  change ENNReal.finite (interpret (step likelihoodVariance observations item) (step_interpretable likelihoodI observationsI item)
    (((interpret _ stateI (key, (assignment, outer))).1, unit), (key, (assignment, outer)))).2 = _
  rw [step_apply likelihoodI observationsI item, updateAt, ite_eq_left rfl,
    stateAfter_apply likelihoodI observationsI _ (priorState_interpretable priorI) stateI key assignment outer,
    priorState_at priorI key 0 assignment assignment outer]
  change ENNReal.finite (NNReal.mul unit _) = _
  rw [← ENNReal.finite_mul_finite, MemoBlock.finite_one, ENNReal.one_mul]
  rfl

end Predictive

/-! ### Which keys a predictive weight reads -/

section Keys

open Problib.Real

variable {n : Nat} (variance : (space .positive).Carrier) (observations : Fin n → (space .real).Carrier)
  (prior : (space State).Carrier)

/-- A key's state after the listed items reads the keys of those items alone. -/
theorem foldAt_congr {keys moved : Fin n → Nat} (key : Nat) :
    ∀ items : List (Fin n), (∀ item ∈ items, keys item = moved item) → ∀ state,
      foldAt variance observations keys key items state = foldAt variance observations moved key items state
  | [], _, _ => rfl
  | item :: items, same, state => by
    have head : updateAt variance (observations item) (keys item) key state =
        updateAt variance (observations item) (moved item) key state := by
      rw [same item (List.Mem.head _)]
    unfold foldAt
    rw [List.foldl_cons, List.foldl_cons, head]
    exact foldAt_congr key items (fun other member => same other (List.Mem.tail _ member)) _

/-- An item's predictive weight reads the keys of the item and the items before
it alone. -/
theorem stepWeight_congr {keys moved : Fin n → Nat} (item : Fin n)
    (same : ∀ other : Fin n, other.val ≤ item.val → keys other = moved other) :
    stepWeight variance observations keys prior item = stepWeight variance observations moved prior item := by
  unfold stepWeight
  rw [same item (Nat.le_refl _), foldAt_congr variance observations (moved item) _
    (fun other member => same other (Nat.le_of_lt (lt_of_mem_take member))) prior]

end Keys

/-! ### The filter's chain -/

section Chain

open Problib.Real

variable {context : Ctx} {n : Nat} (draw : Code (.list .nat :: context) .prob (.product .nat .unit))
  (priorVariance likelihoodVariance : Val context .positive) (observations : Fin n → Val context .real)

/-- The context below a fresh assignment, past the previous one. -/
def skipPrevious : Renaming (Assignment n :: context) (Assignment n :: Assignment n :: context)
  | _, .head => .head
  | _, .tail boundVar => .tail (.tail boundVar)

/-- Item `k`'s step: seat it by the urn's draw, then score its predictive
weight at the new assignment. -/
def filterStep (item : Fin n) : Code (Assignment n :: context) .sfin (Assignment n) :=
  Phrase.bind (left := .sfin) (right := .sfin) (.lift (drawStep draw item))
    (scoreBlock ((predictive priorVariance likelihoodVariance observations item).rename skipPrevious))

/-- The filter's chain over the first `count` items, from the unseated
assignment. -/
def filterUpTo (count : Nat) : Code context .sfin (Assignment n) :=
  chainCode (filterStep draw priorVariance likelihoodVariance observations) ((List.finRange n).take count) unseated

/-- The urn's draw over the first `count` items, weighed by their predictive
weights. -/
def weighedUpTo (count : Nat) : Code context .sfin (Assignment n) :=
  Phrase.bind (left := .sfin) (right := .sfin) (.lift (drawUpTo draw count))
    (scoreBlock (MemoBlock.productOver ((List.finRange n).take count)
      (predictive priorVariance likelihoodVariance observations)))

variable {draw priorVariance likelihoodVariance observations} (drawI : Interpretable draw)
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include drawI in
theorem drawStep_interpretable (item : Fin n) : Interpretable (drawStep draw item) :=
  ⟨drawI.subst _ (seatingSubst_images item), seated_interpretable item⟩

include drawI priorI likelihoodI observationsI in
theorem filterStep_interpretable (item : Fin n) :
    Interpretable (filterStep draw priorVariance likelihoodVariance observations item) :=
  ⟨drawStep_interpretable drawI item,
    scoreBlock_interpretable ((predictive_interpretable priorI likelihoodI observationsI item).rename _)⟩

include drawI priorI likelihoodI observationsI in
theorem filterUpTo_interpretable (count : Nat) :
    Interpretable (filterUpTo draw priorVariance likelihoodVariance observations count) :=
  chainCode_interpretable _ _ _ (by parts) fun item _ =>
    filterStep_interpretable drawI priorI likelihoodI observationsI item

include drawI priorI likelihoodI observationsI in
theorem weighedUpTo_interpretable (count : Nat) :
    Interpretable (weighedUpTo draw priorVariance likelihoodVariance observations count) :=
  ⟨drawUpTo_interpretable drawI count, scoreBlock_interpretable
    (MemoBlock.productOver_interpretable _ (predictive_interpretable priorI likelihoodI observationsI))⟩

include drawI in
/-- Seating one item draws its label from the seating of the items before it
and records the label at the item's slot. -/
theorem drawStep_bind (item : Fin n) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom (space (Assignment n)) (SFinite.object target)) :
    SFinite.bind (Laws.embed .prob _
        (interpret (drawStep draw item) (drawStep_interpretable drawI item) (assignment, outer))) kernel =
      SFinite.bind (Laws.embed .prob _ (interpret (draw.subst (seatingSubst item))
        (drawI.subst _ (seatingSubst_images item)) (assignment, outer)))
        (Hom.comp kernel (Hom.comp (interpret (seated item) (seated_interpretable item))
          (Space.pair (Hom.identity _) (Hom.constant _ _ (assignment, outer))))) := by
  rw [show Laws.embed .prob _ (interpret (drawStep draw item) (drawStep_interpretable drawI item)
      (assignment, outer)) = _ from interpret_bind_embed (left := .prob) (right := .prob) _ _
      (drawStep_interpretable drawI item) (assignment, outer), SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun choice => ?_
  change SFinite.bind (Laws.embed .prob _ (interpret (Phrase.ret (seated item)) (drawStep_interpretable drawI item).2
    (choice, (assignment, outer)))) kernel = _
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
  rfl

/-- A new seat keeps the keys of the items before it. -/
theorem seated_before {item other : Fin n} (before : other.val < item.val)
    (choice : (space (.product .nat .unit)).Carrier) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)) (other, ()) =
      assignment (other, ()) := by
  rw [seatAt_apply (by parts) (by parts) item (seated_interpretable item)]
  exact ite_eq_right fun same => Nat.ne_of_lt before (congrArg Fin.val (congrArg Prod.fst same))

include priorI likelihoodI observationsI in
/-- A new seat keeps the predictive weights of the items before it. -/
theorem weights_seated (item : Fin n) (choice : (space (.product .nat .unit)).Carrier)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    Measure.Pi.massProduct ((List.finRange n).take item.val) (fun other =>
        ENNReal.finite (interpret (predictive priorVariance likelihoodVariance observations other)
          (predictive_interpretable priorI likelihoodI observationsI other)
          (interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)), outer))) =
      Measure.Pi.massProduct ((List.finRange n).take item.val) (fun other =>
        ENNReal.finite (interpret (predictive priorVariance likelihoodVariance observations other)
          (predictive_interpretable priorI likelihoodI observationsI other) (assignment, outer))) := by
  refine Measure.Pi.massProduct_congr fun other member => ?_
  rw [predictive_apply priorI likelihoodI observationsI, predictive_apply priorI likelihoodI observationsI,
    priorState_at priorI 0 0 _ assignment outer]
  exact stepWeight_congr _ _ _ other fun earlier fits =>
    seated_before (Nat.lt_of_le_of_lt fits (lt_of_mem_take member)) choice assignment outer

include drawI priorI likelihoodI observationsI in
/-- Before any item, the chain and the weighed draw are the unseated
assignment. -/
theorem filterUpTo_zero (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (filterUpTo draw priorVariance likelihoodVariance observations (n := n) 0)
        (filterUpTo_interpretable drawI priorI likelihoodI observationsI 0) outer) =
      Laws.embed .sfin _ (interpret (weighedUpTo draw priorVariance likelihoodVariance observations 0)
        (weighedUpTo_interpretable drawI priorI likelihoodI observationsI 0) outer) := by
  have weighedI := weighedUpTo_interpretable drawI priorI likelihoodI observationsI (n := n) 0
  have productI := MemoBlock.productOver_interpretable ((List.finRange n).take 0)
    (predictive_interpretable priorI likelihoodI observationsI)
  have unseatedI : Interpretable (unseated (context := context) (n := n)) :=
    filterUpTo_interpretable drawI priorI likelihoodI observationsI 0
  have zeroI : Interpretable ((.ret (.tabulate (.nat 0)) : Code context .prob (Assignment n))) :=
    drawUpTo_interpretable drawI 0
  rw [show Laws.embed .sfin _ (interpret _ weighedI outer) = _ from
    interpret_bind_embed (left := .sfin) (right := .sfin) _ _ weighedI outer]
  change Laws.embed .sfin _ (interpret unseated unseatedI outer) =
    SFinite.bind (Laws.embed .prob _ (interpret _ zeroI outer)) _
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
  change _ = interpret (scoreBlock _) (scoreBlock_interpretable productI) (_, outer)
  rw [scoreBlock_apply productI, MemoBlock.finite_productOver _ _ (predictive_interpretable priorI likelihoodI observationsI),
    List.take_zero, Measure.Pi.massProduct_nil, SFinite.scale_one]
  exact congrArg (fun law => law outer) (interpret_lift_ret _ unseatedI)

include drawI priorI likelihoodI observationsI in
/-- At one assignment, the item's step under the earlier items' weights is the
item's seat under the weights of the items through it. -/
theorem step_weighed (item : Fin n) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    SFinite.scale _ (ENNReal.finite (interpret (MemoBlock.productOver ((List.finRange n).take item.val)
          (predictive priorVariance likelihoodVariance observations))
          (MemoBlock.productOver_interpretable _ (predictive_interpretable priorI likelihoodI observationsI))
          (assignment, outer)),
        Laws.embed .sfin _ (interpret (filterStep draw priorVariance likelihoodVariance observations item)
          (filterStep_interpretable drawI priorI likelihoodI observationsI item) (assignment, outer))) =
      SFinite.bind (Laws.embed .prob _ (interpret (drawStep draw item) (drawStep_interpretable drawI item)
        (assignment, outer))) (Hom.comp (Laws.embed .sfin _) (Hom.comp
          (interpret (scoreBlock (MemoBlock.productOver ((List.finRange n).take (item.val + 1))
            (predictive priorVariance likelihoodVariance observations)))
            (scoreBlock_interpretable (MemoBlock.productOver_interpretable _
              (predictive_interpretable priorI likelihoodI observationsI))))
          (Space.pair (Hom.identity _) (Hom.constant _ _ outer)))) := by
  have stepI := filterStep_interpretable drawI priorI likelihoodI observationsI item
  have predictiveI := predictive_interpretable priorI likelihoodI observationsI
  have productI := MemoBlock.productOver_interpretable ((List.finRange n).take (item.val + 1)) predictiveI
  have scoredI : Interpretable ((predictive priorVariance likelihoodVariance observations item).rename
    skipPrevious) := (predictiveI item).rename _
  rw [show Laws.embed .sfin _ (interpret _ stepI (assignment, outer)) = _ from
    interpret_bind_embed (left := .sfin) (right := .sfin) _ _ stepI (assignment, outer)]
  change SFinite.scale _ (_, SFinite.bind (Laws.embed .prob _ (interpret (drawStep draw item)
    (drawStep_interpretable drawI item) (assignment, outer))) _) = _
  rw [drawStep_bind drawI item assignment outer, drawStep_bind drawI item assignment outer]
  refine scale_bind_kernel _ _ _ _ fun choice => ?_
  have seatedI := seated_interpretable (context := context) item
  have succ : (List.finRange n).take (item.val + 1) = (List.finRange n).take item.val ++ [item] :=
    take_finRange_succ item.isLt
  change interpret _ (scoreBlock_interpretable productI)
      (interpret (seated item) seatedI (choice, (assignment, outer)), outer) =
    SFinite.scale _ (_, interpret _ (scoreBlock_interpretable scoredI)
      (interpret (seated item) seatedI (choice, (assignment, outer)), (assignment, outer)))
  rw [scoreBlock_apply productI, scoreBlock_apply scoredI, SFinite.scale_scale,
    interpret_rename_at _ (predictiveI item) skipPrevious scoredI _
      (interpret (seated item) seatedI (choice, (assignment, outer)), outer) fun boundVar => by cases boundVar <;> rfl,
    MemoBlock.finite_productOver _ _ predictiveI, MemoBlock.finite_productOver _ _ predictiveI,
    succ, Measure.Pi.massProduct_append, Measure.Pi.massProduct_cons,
    Measure.Pi.massProduct_nil, ENNReal.mul_one, weights_seated priorI likelihoodI observationsI item choice assignment outer]

include drawI priorI likelihoodI observationsI in
/-- One more item: the chain's step seats it by the urn's draw and scores its
predictive weight, which is the weighed draw's next factor. -/
theorem filterUpTo_succ (outer : (environment context).Carrier) (item : Fin n)
    (earlier : Laws.embed .sfin _ (interpret (filterUpTo draw priorVariance likelihoodVariance observations item.val)
        (filterUpTo_interpretable drawI priorI likelihoodI observationsI item.val) outer) =
      Laws.embed .sfin _ (interpret (weighedUpTo draw priorVariance likelihoodVariance observations item.val)
        (weighedUpTo_interpretable drawI priorI likelihoodI observationsI item.val) outer)) :
    Laws.embed .sfin _ (interpret (filterUpTo draw priorVariance likelihoodVariance observations (item.val + 1))
        (filterUpTo_interpretable drawI priorI likelihoodI observationsI (item.val + 1)) outer) =
      Laws.embed .sfin _ (interpret (weighedUpTo draw priorVariance likelihoodVariance observations (item.val + 1))
        (weighedUpTo_interpretable drawI priorI likelihoodI observationsI (item.val + 1)) outer) := by
  have stepI := filterStep_interpretable drawI priorI likelihoodI observationsI item
  have chainI := filterUpTo_interpretable drawI priorI likelihoodI observationsI item.val
  have weighedI := weighedUpTo_interpretable drawI priorI likelihoodI observationsI item.val
  have predictiveI := predictive_interpretable priorI likelihoodI observationsI
  have earlierI := MemoBlock.productOver_interpretable ((List.finRange n).take item.val) predictiveI
  have productI := MemoBlock.productOver_interpretable ((List.finRange n).take (item.val + 1)) predictiveI
  have drawnI : Interpretable (Phrase.bind (left := .prob) (right := .prob) (drawUpTo draw item.val)
      (drawStep draw item)) := ⟨drawUpTo_interpretable drawI item.val, drawStep_interpretable drawI item⟩
  have chainedI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
      (filterUpTo draw priorVariance likelihoodVariance observations item.val)
      (filterStep draw priorVariance likelihoodVariance observations item)) := ⟨chainI, stepI⟩
  have nextI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
      (.lift (Phrase.bind (left := .prob) (right := .prob) (drawUpTo draw item.val) (drawStep draw item)))
      (scoreBlock (MemoBlock.productOver ((List.finRange n).take (item.val + 1))
        (predictive priorVariance likelihoodVariance observations)))) :=
    ⟨drawnI, scoreBlock_interpretable productI⟩
  have chained : filterUpTo draw priorVariance likelihoodVariance observations (item.val + 1) =
      Phrase.bind (left := .sfin) (right := .sfin)
        (filterUpTo draw priorVariance likelihoodVariance observations item.val)
        (filterStep draw priorVariance likelihoodVariance observations item) := by
    unfold filterUpTo
    rw [take_finRange_succ item.isLt]
    exact chainCode_append _ _ _ _
  have next : weighedUpTo draw priorVariance likelihoodVariance observations (item.val + 1) =
      Phrase.bind (left := .sfin) (right := .sfin)
        (.lift (Phrase.bind (left := .prob) (right := .prob) (drawUpTo draw item.val) (drawStep draw item)))
        (scoreBlock (MemoBlock.productOver ((List.finRange n).take (item.val + 1))
          (predictive priorVariance likelihoodVariance observations))) := by
    unfold weighedUpTo
    rw [drawUpTo, dite_eq_left item.isLt]
  refine (congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of chained _ chainedI)).trans
    (Eq.trans ?_ (congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of next _ nextI)).symm)
  rw [show Laws.embed .sfin _ (interpret _ chainedI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ chainedI outer,
    show Laws.embed .sfin _ (interpret _ nextI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ nextI outer]
  change SFinite.bind (Laws.embed .sfin _ (interpret _ chainI outer)) _ =
    SFinite.bind (Laws.embed .prob _ (interpret _ drawnI outer)) _
  rw [earlier, show Laws.embed .sfin _ (interpret _ weighedI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ weighedI outer,
    show Laws.embed .prob _ (interpret _ drawnI outer) = _ from
      interpret_bind_embed (left := .prob) (right := .prob) _ _ drawnI outer,
    SFinite.bind_assoc, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun assignment => ?_
  change SFinite.bind (interpret (scoreBlock _) (scoreBlock_interpretable earlierI) (assignment, outer)) _ =
    SFinite.bind (Laws.embed .prob _ (interpret (drawStep draw item) (drawStep_interpretable drawI item)
      (assignment, outer))) _
  rw [scoreBlock_apply earlierI, ← SFinite.scale_bind, SFinite.pure_bind]
  exact step_weighed drawI priorI likelihoodI observationsI item assignment outer

include drawI priorI likelihoodI observationsI in
/-- The chain over the first `count` items is the urn's draw over them,
weighed by their predictive weights. -/
theorem filterUpTo_law (outer : (environment context).Carrier) : ∀ count, count ≤ n →
    Laws.embed .sfin _ (interpret (filterUpTo draw priorVariance likelihoodVariance observations count)
        (filterUpTo_interpretable drawI priorI likelihoodI observationsI count) outer) =
      Laws.embed .sfin _ (interpret (weighedUpTo draw priorVariance likelihoodVariance observations count)
        (weighedUpTo_interpretable drawI priorI likelihoodI observationsI count) outer)
  | 0, _ => filterUpTo_zero drawI priorI likelihoodI observationsI outer
  | count + 1, fits => filterUpTo_succ drawI priorI likelihoodI observationsI outer ⟨count, fits⟩
      (filterUpTo_law outer count (Nat.le_of_lt fits))

include drawI priorI likelihoodI observationsI in
/-- The filter's chain over every item has the law of the collapsed
allocation: the urn weighed by the used keys' masses. `drawUpTo_law` reads the
draw as the urn, and `telescoping` reads the product of the predictive weights
as the masses. -/
theorem filter_law {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)}
    (chooserI : Interpretable chooser) (lifted : chooser = .lift draw) (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (filterUpTo draw priorVariance likelihoodVariance observations n)
        (filterUpTo_interpretable drawI priorI likelihoodI observationsI n) outer) =
      Laws.embed .sfin _ (interpret (MemoBlock.collapsed (urnUpTo chooser n)
          (keyMass priorVariance likelihoodVariance observations))
        ⟨urnUpTo_interpretable chooserI n,
          MemoBlock.collapsedBlock_interpretable (keyMass_interpretable priorI likelihoodI observationsI)⟩ outer) := by
  have weighedI := weighedUpTo_interpretable drawI priorI likelihoodI observationsI n
  have predictiveI := predictive_interpretable priorI likelihoodI observationsI
  have productI := MemoBlock.productOver_interpretable ((List.finRange n).take n) predictiveI
  have massI := keyMass_interpretable priorI likelihoodI observationsI
  have collapsedI : Interpretable (MemoBlock.collapsed (urnUpTo chooser n)
      (keyMass priorVariance likelihoodVariance observations)) :=
    ⟨urnUpTo_interpretable chooserI n, MemoBlock.collapsedBlock_interpretable massI⟩
  rw [filterUpTo_law drawI priorI likelihoodI observationsI outer n (Nat.le_refl n),
    show Laws.embed .sfin _ (interpret _ weighedI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ weighedI outer,
    show Laws.embed .sfin _ (interpret _ collapsedI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ collapsedI outer]
  change SFinite.bind (Laws.embed .prob _ (interpret (drawUpTo draw n) (drawUpTo_interpretable drawI n) outer)) _ = _
  rw [drawUpTo_law drawI chooserI lifted outer n (Nat.le_refl n)]
  refine SFinite.bind_congr rfl fun assignment => ?_
  change interpret (scoreBlock _) (scoreBlock_interpretable productI) (assignment, outer) =
    interpret (scoreBlock _) (scoreBlock_interpretable (MemoBlock.collapsedWeight_interpretable massI)) (assignment, outer)
  rw [scoreBlock_apply productI, scoreBlock_apply (MemoBlock.collapsedWeight_interpretable massI),
    MemoBlock.finite_productOver _ _ predictiveI,
    List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl n),
    ← telescoping priorI likelihoodI observationsI assignment outer]
  exact congrArg (fun weight => SFinite.scale _ (weight, SFinite.pure _ assignment))
    (Measure.Pi.massProduct_congr fun item _ => predictive_apply priorI likelihoodI observationsI item assignment outer)

end Chain

/-! ### Appendix D's filter chain -/

section Mixture

variable {context : Ctx} {n : Nat} (horizon : Nat)

theorem seatDraw_interpretable : Interpretable (seatDraw (context := context) horizon) :=
  ⟨Distributions.Categorical.code_interpretable ((Interpretable.of_pure (PitmanYor.seatWeights_pure horizon)).rename
    PitmanYor.seatingScope), by parts⟩

variable {priorVariance likelihoodVariance : Val context .positive} {observations : Fin n → Val context .real}
  (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
  (observationsP : ∀ item, Pure (observations item))

/-- Appendix D's filter chain over every item has the law of the collapsed
allocation that `collapsedFilter` samples: the urn over every item, weighed by
the delivered key masses. -/
theorem mixture_filter_law (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (filterUpTo (seatDraw horizon) priorVariance likelihoodVariance observations n)
        (filterUpTo_interpretable (seatDraw_interpretable horizon) (Interpretable.of_pure priorP)
          (Interpretable.of_pure likelihoodP) (fun item => Interpretable.of_pure (observationsP item)) n) outer) =
      Laws.embed .sfin _ (interpret (collapsedSource (allocation := urnUpTo (PitmanYor.choose horizon) n)
          (keyAnswers (Interpretable.of_pure priorP) (Interpretable.of_pure likelihoodP)
            (fun item => Interpretable.of_pure (observationsP item)) priorP likelihoodP observationsP).1)
        ⟨urnUpTo_interpretable (PitmanYor.choose_interpretable horizon) n, MemoBlock.collapsedBlock_interpretable
          (keyMass_interpretable (Interpretable.of_pure priorP) (Interpretable.of_pure likelihoodP)
            (fun item => Interpretable.of_pure (observationsP item)))⟩ outer) :=
  filter_law (seatDraw_interpretable horizon) (Interpretable.of_pure priorP) (Interpretable.of_pure likelihoodP)
    (fun item => Interpretable.of_pure (observationsP item)) (PitmanYor.choose_interpretable horizon) rfl outer

end Mixture

end RePPL.Examples.CollapsedFilter
