import RePPL.Ch.HigherOrder.MemoCollapse
import RePPL.Ch.HigherOrder.Reads
import RePPL.Ch.Canonical
import RePPL.Ch.First
import RePPL.Ch.Semantics.Renaming

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder.MemoBlock

open Problib Problib.QuasiBorel

variable {context : Ctx} {n : Nat} {result : Ty}

local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-- The first item assigned to the current item's key, including itself. -/
def firstAt {current : Ctx} (assignment : Val current (Assignment n))
    (item : Val current (.index [n])) : Val current (.index [n]) :=
  firstIndex (List.finRange n)
    (fun other => .natEq (itemKey assignment other) (.tensorIndex assignment item)) item

theorem firstAt_interpretable {current : Ctx} {assignment : Val current (Assignment n)}
    {item : Val current (.index [n])} (assignmentI : Interpretable assignment)
    (itemI : Interpretable item) : Interpretable (firstAt assignment item) := by
  unfold firstAt firstIndex
  induction List.finRange n with
  | nil => exact itemI
  | cons other rest induction => parts

theorem firstAt_pure {current : Ctx} {assignment : Val current (Assignment n)}
    {item : Val current (.index [n])} (assignmentPure : Pure assignment) (itemPure : Pure item) :
    Pure (firstAt assignment item) :=
  firstIndex_pure _ _ _ (fun other => by
    simp only [itemKey, Pure, Phrase.admitted, assignmentPure, itemPure, Bool.and_self]) itemPure

/-- The finite representative function used by the executable fold. -/
def firstLane (keys : Fin n → Nat) (item : Fin n) : Fin n :=
  ((List.finRange n).find? fun other => Nat.beq (keys other) (keys item)).getD item

theorem firstLane_key (keys : Fin n → Nat) (item : Fin n) :
    keys (firstLane keys item) = keys item := by
  unfold firstLane
  cases found : (List.finRange n).find? (fun other => Nat.beq (keys other) (keys item)) with
  | none => rfl
  | some other =>
      change keys other = keys item
      have matched : Nat.beq (keys other) (keys item) = true :=
        List.find?_some (p := fun other => Nat.beq (keys other) (keys item)) found
      exact Nat.eq_of_beq_eq_true matched

theorem firstLane_shared (keys : Fin n → Nat) (left right : Fin n)
    (same : keys left = keys right) : firstLane keys left = firstLane keys right := by
  unfold firstLane
  rw [same]
  cases found : (List.finRange n).find? (fun other => Nat.beq (keys other) (keys right)) with
  | none =>
      have impossible := List.find?_eq_none.mp found right (List.mem_finRange right)
      simp at impossible
  | some _ => rfl

private theorem firstIndex_interpretable {current : Ctx} (positions : List (Fin n))
    (same : Fin n → Val current .bool) (fallback : Val current (.index [n]))
    (sameI : ∀ item, Interpretable (same item)) (fallbackI : Interpretable fallback) :
    Interpretable (firstIndex positions same fallback) := by
  induction positions with
  | nil => exact fallbackI
  | cons item rest induction => exact ⟨sameI item, True.intro, induction⟩

private theorem firstIndex_apply {current : Ctx} (positions : List (Fin n))
    (same : Fin n → Val current .bool) (fallback : Val current (.index [n]))
    (sameI : ∀ item, Interpretable (same item)) (fallbackI : Interpretable fallback)
    (interpretable : Interpretable (firstIndex positions same fallback))
    (input : (environment current).Carrier) :
    interpret (firstIndex positions same fallback) interpretable input =
      ((positions.find? fun item => interpret (same item) (sameI item) input).map
        fun item => (item, ())).getD (interpret fallback fallbackI input) := by
  induction positions with
  | nil => rfl
  | cons item rest induction =>
      refine (interpret_ite_apply interpretable (sameI item) True.intro
        (firstIndex_interpretable rest same fallback sameI fallbackI) input).trans ?_
      cases decided : interpret (same item) (sameI item) input with
      | true => simp only [List.find?_cons, decided]; rfl
      | false =>
          simp only [List.find?_cons, decided]
          exact induction (firstIndex_interpretable rest same fallback sameI fallbackI)

/-- The fold's QBS reading requires no first-order restriction on its context. -/
theorem firstAt_apply {current : Ctx} {assignment : Val current (Assignment n)}
    {item : Val current (.index [n])} (assignmentI : Interpretable assignment)
    (itemI : Interpretable item) (input : (environment current).Carrier) :
    interpret (firstAt assignment item) (firstAt_interpretable assignmentI itemI) input =
      (firstLane (fun other => interpret assignment assignmentI input (other, ()))
        (interpret item itemI input).1, ()) := by
  refine (firstIndex_apply _ _ _ (fun _ => by parts) itemI
    (firstAt_interpretable assignmentI itemI) input).trans ?_
  change (((List.finRange n).find? (fun other => Nat.beq
      (interpret assignment assignmentI input (other, ()))
      (interpret assignment assignmentI input (interpret item itemI input)))).map
        (fun item => (item, ()))).getD (interpret item itemI input) = _
  obtain ⟨index, ⟨⟩⟩ := interpret item itemI input
  unfold firstLane
  cases (List.finRange n).find? (fun other => Nat.beq
      (interpret assignment assignmentI input (other, ()))
      (interpret assignment assignmentI input (index, ()))) <;> rfl

/-- Draw the posterior at this item's key, keeping the assignment captured. -/
def laneDraw (posterior : Code (.nat :: Assignment n :: context) .prob result) :
    Code (.index [n] :: Assignment n :: context) .prob result :=
  .bind (.ret (.tensorIndex (.var (.tail .head)) (.var .head)))
    (posterior.rename (Renaming.lift (Renaming.weaken _)))

/-- Duplicate lanes return a closed canonical value without a posterior draw. -/
def firstDraw (canonical : Canonical result)
    (posterior : Code (.nat :: Assignment n :: context) .prob result) :
    Code (.index [n] :: Assignment n :: context) .prob result :=
  Code.ite (.indexEq (firstAt (.var (.tail .head)) (.var .head)) (.var .head))
    (laneDraw posterior) (.ret (canonical.inContext _))

/-- Spread the representative entries and keep the original assignment. -/
def firstReturned : Val (.tensor [n] result :: Assignment n :: context)
    (.product (Assignment n) (.tensor [n] result)) :=
  .pair (.var (.tail .head))
    (.tabulate (.tensorIndex (.var (.tail .head))
      (firstAt (.var (.tail (.tail .head))) (.var .head))))

theorem laneDraw_interpretable
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) : Interpretable (laneDraw posterior) :=
  ⟨by parts, posteriorI.rename _⟩

theorem firstDraw_interpretable (canonical : Canonical result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) : Interpretable (firstDraw canonical posterior) := by
  unfold firstDraw Code.ite
  exact ⟨⟨⟨firstAt_interpretable True.intro True.intro, True.intro⟩, by parts, by parts⟩,
    (laneDraw_interpretable posteriorI).rename _,
    (Interpretable.of_pure (canonical.inContext_pure _)).rename _⟩

theorem firstReturned_interpretable :
    Interpretable (firstReturned (context := context) (n := n) (result := result)) := by
  exact ⟨True.intro, ⟨True.intro, firstAt_interpretable True.intro True.intro⟩⟩

theorem firstReturned_pure (total : result.total = true) :
    Pure (firstReturned (context := context) (n := n) (result := result)) := by
  have first : Pure (firstAt
      (current := .index [n] :: .tensor [n] result :: Assignment n :: context)
      (.var (.tail (.tail .head))) (.var .head)) := firstAt_pure rfl rfl
  simp only [firstReturned, Pure, Phrase.admitted, Ty.total, total, first,
    Bool.and_self]

/-- The reconstruction with deterministic duplicate lanes. -/
def firstBlock (canonical : Canonical result)
    (posterior : Code (.nat :: Assignment n :: context) .prob result) :
    Code (Assignment n :: context) .prob (.product (Assignment n) (.tensor [n] result)) :=
  .bind (.vmap (.tabulate (.var .head)) (firstDraw canonical posterior)) (.ret firstReturned)

/-- Zero items execute zero posterior draws and require no closed result. -/
def emptyBlock (posterior : Code (.nat :: Assignment 0 :: context) .prob result) :
    Code (Assignment 0 :: context) .prob (.product (Assignment 0) (.tensor [0] result)) :=
  .bind (.vmap (.tabulate (.var .head)) (laneDraw posterior)) (.ret firstReturned)

theorem firstBlock_interpretable (canonical : Canonical result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) : Interpretable (firstBlock canonical posterior) :=
  ⟨⟨True.intro, firstDraw_interpretable canonical posteriorI⟩, firstReturned_interpretable⟩

theorem emptyBlock_interpretable
    {posterior : Code (.nat :: Assignment 0 :: context) .prob result}
    (posteriorI : Interpretable posterior) : Interpretable (emptyBlock posterior) :=
  ⟨⟨True.intro, laneDraw_interpretable posteriorI⟩, firstReturned_interpretable⟩

theorem laneDraw_apply
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) (index : Shape.Index [n])
    (input : (environment (Assignment n :: context)).Carrier) :
    interpret (laneDraw posterior) (laneDraw_interpretable posteriorI) (index, input) =
      interpret posterior posteriorI (input.1 index, input) := by
  apply Laws.embed_injective .prob (space result)
  refine (interpret_bind_embed _ _ (laneDraw_interpretable posteriorI) (index, input)).trans ?_
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
  exact congrArg (Laws.embed .prob (space result)).toFun
    (interpret_rename_at posterior posteriorI
      (target := .nat :: .index [n] :: Assignment n :: context)
      (Renaming.lift (Renaming.weaken (.index [n]))) (posteriorI.rename _)
      (input.1 index, (index, input)) (input.1 index, input)
      fun boundVar => by cases boundVar <;> rfl)

private theorem firstAt_guard (item : Fin n)
    (input : (environment (Assignment n :: context)).Carrier)
    (first : firstLane (fun other => input.1 (other, ())) item = item) :
    interpret
      (Phrase.indexEq (firstAt (current := .index [n] :: Assignment n :: context)
        (.var (.tail .head)) (.var .head)) (.var .head))
      ⟨firstAt_interpretable True.intro True.intro, True.intro⟩ ((item, ()), input) = true := by
  change Shape.indexEqual [n]
    (interpret (firstAt (current := .index [n] :: Assignment n :: context)
      (.var (.tail .head)) (.var .head))
      (firstAt_interpretable True.intro True.intro) ((item, ()), input)) (item, ()) = true
  rw [firstAt_apply (assignment := (.var (.tail .head) :
    Val (.index [n] :: Assignment n :: context) (Assignment n)))
    (item := .var .head) True.intro True.intro]
  change Shape.indexEqual [n] (firstLane (fun other => input.1 (other, ())) item, ())
    (item, ()) = true
  rw [first]
  exact Shape.indexEqual_iff.mpr rfl

private theorem codeIte_true {current : Ctx} {ty : Ty}
    (condition : Val current .bool) (left right : Code current .prob ty)
    (conditionI : Interpretable condition) (leftI : Interpretable left)
    (rightI : Interpretable right) (input : (environment current).Carrier)
    (selected : interpret condition conditionI input = true) :
    interpret (Code.ite condition left right)
      ⟨⟨conditionI, True.intro, True.intro⟩, leftI.rename _, rightI.rename _⟩ input =
      interpret left leftI input := by
  have choice : interpret (Phrase.ite condition (.inl .unit) (.inr .unit))
      ⟨conditionI, True.intro, True.intro⟩ input = Sum.inl () := by
    change (match interpret condition conditionI input with
      | true => Sum.inl () | false => Sum.inr ()) = _
    rw [selected]
  change sumCases (interpret (Phrase.ite condition (.inl .unit) (.inr .unit))
      ⟨conditionI, True.intro, True.intro⟩)
      (interpret (left.weaken .unit) (leftI.rename _))
      (interpret (right.weaken .unit) (rightI.rename _)) input = _
  rw [sumCases_apply, choice]
  exact interpret_rename_at left leftI (Renaming.weaken .unit) (leftI.rename _)
    ((), input) input (fun _ => rfl)

/-- The selected branch at a representative is exactly one posterior draw. -/
theorem firstDraw_first (canonical : Canonical result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) (item : Fin n)
    (input : (environment (Assignment n :: context)).Carrier)
    (first : firstLane (fun other => input.1 (other, ())) item = item) :
    interpret (firstDraw canonical posterior) (firstDraw_interpretable canonical posteriorI)
        ((item, ()), input) = interpret posterior posteriorI (input.1 (item, ()), input) := by
  have defaultI : Interpretable (Phrase.ret (canonical.inContext
      (.index [n] :: Assignment n :: context))) :=
    show Interpretable (canonical.inContext (.index [n] :: Assignment n :: context)) from
      Interpretable.of_pure (canonical.inContext_pure _)
  exact (codeIte_true
    (Phrase.indexEq (firstAt (current := .index [n] :: Assignment n :: context)
      (.var (.tail .head)) (.var .head)) (.var .head))
    (laneDraw posterior) (.ret (canonical.inContext (.index [n] :: Assignment n :: context)))
    ⟨firstAt_interpretable True.intro True.intro, True.intro⟩
    (laneDraw_interpretable posteriorI) defaultI ((item, ()), input)
    (firstAt_guard item input first)).trans (laneDraw_apply posteriorI (item, ()) input)

theorem firstReturned_apply (firstOrder : Semantics.FirstOrder result)
    (lanes : Shape.Index [n] → result.denote Semantics.base)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    interpret (firstReturned (context := context) (n := n) (result := result))
        firstReturned_interpretable (ofAtomic (.tensor [n] firstOrder) lanes, (assignment, outer)) =
      (assignment, ofAtomic (.tensor [n] firstOrder) fun index =>
        lanes (firstLane (fun item => assignment (item, ())) index.1, ())) := by
  refine Prod.ext (by rfl) ?_
  apply Hom.ext
  intro index
  change (ofAtomic (.tensor [n] firstOrder) lanes)
      (interpret (firstAt (current := .index [n] :: .tensor [n] result :: Assignment n :: context)
        (.var (.tail (.tail .head))) (.var .head))
        (firstAt_interpretable True.intro True.intro)
        (index, (ofAtomic (.tensor [n] firstOrder) lanes, (assignment, outer)))) = _
  rw [firstAt_apply (assignment := (.var (.tail (.tail .head)) :
      Val (.index [n] :: .tensor [n] result :: Assignment n :: context) (Assignment n)))
    (item := .var .head) True.intro True.intro]
  rfl

/-- A vmap is an independent product on its first-order entries, even in an
arbitrary higher-order captured context. -/
@[trust_claim] theorem vmap_isProduct (firstOrder : Semantics.FirstOrder result)
    {argument : Ty} (values : Hom (environment (Assignment n :: context))
      (space (.tensor [n] argument)))
    (body : Hom (environment (argument :: Assignment n :: context)) (laws .prob (space result)))
    (input : (environment (Assignment n :: context)).Carrier) :
    Measure.Pi.IsProduct
      ((lawMeasure .prob (.tensor [n] firstOrder) (vmapValue values body input)).map
        (fun tuple (item : Fin n) => tuple (item, ()))
        (Measure.Space.pi_reindex (fun _ : Shape.Index [n] => firstOrder.space) fun item => (item, ())))
      (fun item => lawMeasure .prob firstOrder (body (values input (item, ()), input))) := by
  have product := Laws.product_isProduct (toAtomic_measurable firstOrder) [n]
    (vmapFactor values body) input
  have independent := product.reindex (fun item : Fin n => (item, ()))
    (fun _ _ equal => congrArg Prod.fst equal)
  have equal : lawMeasure .prob (.tensor [n] firstOrder) (vmapValue values body input) =
      (Laws.embed .prob _ (Laws.product .prob [n] (vmapFactor values body) input)).val.map
        (fun tuple index => toAtomic firstOrder (tuple index))
        (entries_measurable (toAtomic_measurable firstOrder)) := by
    rw [lawMeasure_eq, vmapValue_apply, Laws.embed_map, SFinite.map_val, Measure.Measure.map_comp]
    rfl
  rw [equal]
  exact independent.congr_laws fun _ => (lawMeasure_eq .prob firstOrder _).symm

/-- Matching the posterior only at representative lanes suffices for the
exact reconstruction law. Unused lane laws can be any probability laws. -/
@[trust_claim] theorem reconstruct_mixed (firstOrder : Semantics.FirstOrder result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior)
    {lanes : Code (Assignment n :: context) .prob (.tensor [n] result)}
    (lanesI : Interpretable lanes)
    (laneLaws : (environment (Assignment n :: context)).Carrier → Fin n → Measure.Measure firstOrder.space)
    (independent : ∀ input, Measure.Pi.IsProduct
      ((lawMeasure .prob (.tensor [n] firstOrder) (interpret lanes lanesI input)).map
        (fun tuple (item : Fin n) => tuple (item, ()))
        (Measure.Space.pi_reindex (fun _ : Shape.Index [n] => firstOrder.space) fun item => (item, ())))
      (laneLaws input))
    (agree : ∀ input item, firstLane (fun other => input.1 (other, ())) item = item →
      laneLaws input item = lawMeasure .prob firstOrder
        (interpret posterior posteriorI (input.1 (item, ()), input))) :
    interpret (reconstructBlock posterior)
        ⟨Interpretable.mem_firstOrder .nat posteriorI firstOrder, returned_interpretable⟩ =
      interpret (.bind lanes (.ret firstReturned)) ⟨lanesI, firstReturned_interpretable⟩ := by
  apply Laws.ext_embed .prob
  intro input
  obtain ⟨assignment, outer⟩ := input
  let keys : Fin n → Nat := fun item => assignment (item, ())
  have oldI : Interpretable (reconstructBlock posterior) :=
    ⟨Interpretable.mem_firstOrder .nat posteriorI firstOrder, returned_interpretable⟩
  have newI : Interpretable (.bind lanes (.ret firstReturned)) :=
    ⟨lanesI, firstReturned_interpretable⟩
  refine (interpret_bind_embed _ _ oldI (assignment, outer)).trans
    (Eq.trans ?_ (interpret_bind_embed _ _ newI (assignment, outer)).symm)
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro set measurable
  rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measurable),
    Measure.Measure.bind_apply _ _ (by exact measurable)]
  let oldKernel := Hom.comp (Laws.embed .prob (space (.product (Assignment n) (.tensor [n] result))))
    (Hom.comp (interpret (Phrase.ret (returned (context := context) (n := n) (result := result)))
      returned_interpretable)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (assignment, outer))))
  let newKernel := Hom.comp (Laws.embed .prob (space (.product (Assignment n) (.tensor [n] result))))
    (Hom.comp (interpret (Phrase.ret (firstReturned (context := context) (n := n) (result := result)))
      firstReturned_interpretable)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (assignment, outer))))
  change Measure.lintegral (Laws.embed .prob _
      (memValue .nat firstOrder (interpret posterior posteriorI) (assignment, outer))).val
      (fun table => (oldKernel table).val set) =
    Measure.lintegral (Laws.embed .prob _ (interpret lanes lanesI (assignment, outer))).val
      (fun tuple => (newKernel tuple).val set)
  rw [lintegral_embed (.memo .nat firstOrder) _ oldKernel (by exact measurable),
    lintegral_embed (.tensor [n] firstOrder) _ newKernel (by exact measurable)]
  have oldAt : ∀ table, (oldKernel (ofAtomic (.memo .nat firstOrder) table)).val set =
      returnedAt firstOrder assignment set (fun item => table (keys item)) := fun table => by
    change (Laws.embed .prob _ (Laws.unit .prob _ (interpret
      (returned (context := context) (n := n) (result := result)) returned_interpretable
      (ofAtomic (.memo .nat firstOrder) table, (assignment, outer))))).val set = _
    rw [Laws.embed_unit, returned_apply firstOrder]
    rfl
  have newAt : ∀ tuple, (newKernel (ofAtomic (.tensor [n] firstOrder) tuple)).val set =
      returnedAt firstOrder assignment set (fun item => tuple (firstLane keys item, ())) := fun tuple => by
    change (Laws.embed .prob _ (Laws.unit .prob _ (interpret
      (firstReturned (context := context) (n := n) (result := result)) firstReturned_interpretable
      (ofAtomic (.tensor [n] firstOrder) tuple, (assignment, outer))))).val set = _
    rw [Laws.embed_unit, firstReturned_apply firstOrder]
    rfl
  simp only [oldAt, newAt]
  have read := (memValue_isProduct .nat firstOrder (interpret posterior posteriorI)
      (assignment, outer)).reads_mixed keys (firstLane keys) (firstLane_key keys)
      (firstLane_shared keys) (independent (assignment, outer)) (agree (assignment, outer))
  have testMeasurable := returnedAt_measurable firstOrder assignment (by exact measurable)
  have equality := congrArg (fun measure => Measure.lintegral measure
    (returnedAt firstOrder assignment set)) read
  let tableLaw := lawMeasure .prob (.memo .nat firstOrder)
    (memValue .nat firstOrder (interpret posterior posteriorI) (assignment, outer))
  let tensorLaw := lawMeasure .prob (.tensor [n] firstOrder) (interpret lanes lanesI (assignment, outer))
  let itemLaw := tensorLaw.map (fun tuple (item : Fin n) => tuple (item, ()))
    (Measure.Space.pi_reindex (fun _ : Shape.Index [n] => firstOrder.space) fun item => (item, ()))
  have oldRead := Measure.lintegral_map tableLaw (fun table item => table (keys item))
    (Measure.Space.pi_reindex (fun _ : Nat => firstOrder.space) keys) testMeasurable
  have spreadRead := Measure.lintegral_map itemLaw (fun tuple item => tuple (firstLane keys item))
    (Measure.Space.pi_reindex (fun _ : Fin n => firstOrder.space) (firstLane keys)) testMeasurable
  have laneRead := Measure.lintegral_map tensorLaw (fun tuple (item : Fin n) => tuple (item, ()))
    (Measure.Space.pi_reindex (fun _ : Shape.Index [n] => firstOrder.space) fun item => (item, ()))
    (Measure.ENNRealMeasurable.comp testMeasurable (Measure.Space.pi_reindex (fun _ : Fin n => firstOrder.space) (firstLane keys)))
  exact oldRead.symm.trans (equality.trans (spreadRead.trans laneRead))

@[trust_claim] theorem firstBlock_law (firstOrder : Semantics.FirstOrder result)
    (canonical : Canonical result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) :
    interpret (firstBlock canonical posterior) (firstBlock_interpretable canonical posteriorI) =
      interpret (reconstructBlock posterior)
        ⟨Interpretable.mem_firstOrder .nat posteriorI firstOrder, returned_interpretable⟩ := by
  apply Eq.symm
  apply reconstruct_mixed firstOrder posteriorI
    (show Interpretable (.vmap (.tabulate (.var .head)) (firstDraw canonical posterior)) from
      ⟨True.intro, firstDraw_interpretable canonical posteriorI⟩)
    (fun input item => lawMeasure .prob firstOrder
      (interpret (firstDraw canonical posterior) (firstDraw_interpretable canonical posteriorI)
        ((item, ()), input)))
  · intro input
    exact vmap_isProduct firstOrder _ _ input
  · intro input item first
    exact congrArg (lawMeasure .prob firstOrder)
      (firstDraw_first canonical posteriorI item input first)

@[trust_claim] theorem emptyBlock_law (firstOrder : Semantics.FirstOrder result)
    {posterior : Code (.nat :: Assignment 0 :: context) .prob result}
    (posteriorI : Interpretable posterior) :
    interpret (emptyBlock posterior) (emptyBlock_interpretable posteriorI) =
      interpret (reconstructBlock posterior)
        ⟨Interpretable.mem_firstOrder .nat posteriorI firstOrder, returned_interpretable⟩ := by
  apply Eq.symm
  apply reconstruct_mixed firstOrder posteriorI
    (show Interpretable (.vmap (.tabulate (.var .head)) (laneDraw posterior)) from
      ⟨True.intro, laneDraw_interpretable posteriorI⟩)
    (fun input item => lawMeasure .prob firstOrder
      (interpret (laneDraw posterior) (laneDraw_interpretable posteriorI) ((item, ()), input)))
  · intro input
    exact vmap_isProduct firstOrder _ _ input
  · intro input item
    exact Fin.elim0 item

/-- The executable route is selected by type-derived canonical availability.
Refusal retains the original mem-bearing exhibit and its exact law. -/
def reconstructAvailable (count : Nat) (ty : Ty) : Bool :=
  count == 0 || (Canonical.synthesize? ty).isSome

def reconstructFinite : {n : Nat} →
    Code (.nat :: Assignment n :: context) .prob result →
    Code (Assignment n :: context) .prob (.product (Assignment n) (.tensor [n] result))
  | 0, posterior => emptyBlock posterior
  | _ + 1, posterior =>
      match Canonical.synthesize? result with
      | some canonical => firstBlock canonical posterior
      | none => reconstructBlock posterior

theorem reconstructFinite_interpretable (firstOrder : Semantics.FirstOrder result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) : Interpretable (reconstructFinite posterior) := by
  cases n with
  | zero => exact emptyBlock_interpretable posteriorI
  | succ count =>
      simp only [reconstructFinite]
      cases Canonical.synthesize? result with
      | none => exact ⟨Interpretable.mem_firstOrder .nat posteriorI firstOrder, returned_interpretable⟩
      | some canonical => exact firstBlock_interpretable canonical posteriorI

/-- The guarded block's kernel reading reuses the posterior reading, including
its loops, rather than requiring the whole rewrite to be loop-free. -/
@[trust_claim] noncomputable def interpretFirstBlock
    {environment : Semantics.FirstOrderContext context} (resultType : Semantics.FirstOrder result)
    (canonical : Canonical result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (reading : Semantics.Interpretation
      (Semantics.FirstOrderContext.cons .nat
        (Semantics.FirstOrderContext.cons (.tensor [n] .nat) environment)) resultType posterior) :
    Semantics.Interpretation (Semantics.FirstOrderContext.cons (.tensor [n] .nat) environment)
      (.product (.tensor [n] .nat) (.tensor [n] resultType)) (firstBlock canonical posterior) := by
  let assigned := Semantics.FirstOrderContext.cons (.tensor [n] .nat) environment
  let indexed := Semantics.FirstOrderContext.cons (.index [n]) assigned
  let key : Val (.index [n] :: Assignment n :: context) .nat :=
    .tensorIndex (.var (.tail .head)) (.var .head)
  let original : Semantics.Interpretation indexed resultType (laneDraw posterior) :=
    (Semantics.Interpretation.ret key (Semantics.ValueMeasurable.of_pure indexed .nat key rfl)).bind
      (reading.rename (Semantics.FirstOrderContext.cons .nat indexed)
        (Renaming.lift (Renaming.weaken (.index [n]))))
  let condition : Val (.index [n] :: Assignment n :: context) .bool :=
    .indexEq (firstAt (.var (.tail .head)) (.var .head)) (.var .head)
  have conditionPure : Pure condition := Bool.and_eq_true_iff.mpr ⟨firstAt_pure rfl rfl, rfl⟩
  let choice := Val.ite condition (Val.inl (right := .unit) Val.unit) (Val.inr Val.unit)
  have choicePure : Pure choice := Bool.and_eq_true_iff.mpr
    ⟨conditionPure, Bool.and_eq_true_iff.mpr ⟨rfl, rfl⟩⟩
  let default : Semantics.Interpretation indexed resultType (.ret (canonical.inContext _)) :=
    Semantics.Interpretation.ret _ (canonical.inContext_measurable indexed resultType)
  let guarded : Semantics.Interpretation indexed resultType (firstDraw canonical posterior) :=
    Semantics.Interpretation.sumCases .unit .unit choice
      (Semantics.ValueMeasurable.of_pure indexed (.sum .unit .unit) choice choicePure)
      (original.rename (Semantics.FirstOrderContext.cons .unit indexed) (Renaming.weaken .unit))
      (default.rename (Semantics.FirstOrderContext.cons .unit indexed) (Renaming.weaken .unit))
  have indexes : Semantics.ValueMeasurable assigned (.tensor [n] (.index [n]))
      (.tabulate (.var .head)) rfl := Semantics.ValueMeasurable.of_pure assigned _ _ rfl
  let draws : Semantics.Interpretation assigned (.tensor [n] resultType)
      (.vmap (.tabulate (.var .head)) (firstDraw canonical posterior)) :=
    ⟨Semantics.Meaning.vmap (.index [n]) _ indexes guarded.meaning,
      Semantics.Derivation.vmap _ indexes guarded.derivation⟩
  exact draws.bind (Semantics.Interpretation.ret firstReturned
    (Semantics.ValueMeasurable.of_pure
      (Semantics.FirstOrderContext.cons (.tensor [n] resultType) assigned)
      (.product (.tensor [n] .nat) (.tensor [n] resultType)) _ (firstReturned_pure resultType.total)))

@[trust_claim] theorem reconstructFinite_law (firstOrder : Semantics.FirstOrder result)
    {posterior : Code (.nat :: Assignment n :: context) .prob result}
    (posteriorI : Interpretable posterior) :
    interpret (reconstructFinite posterior) (reconstructFinite_interpretable firstOrder posteriorI) =
      interpret (reconstructBlock posterior)
        ⟨Interpretable.mem_firstOrder .nat posteriorI firstOrder, returned_interpretable⟩ := by
  cases n with
  | zero => exact emptyBlock_law firstOrder posteriorI
  | succ count =>
      have congruent : ∀ {left right : Code (Assignment (count + 1) :: context) .prob
          (.product (Assignment (count + 1)) (.tensor [count + 1] result))}
          (equal : left = right) (leftI : Interpretable left) (rightI : Interpretable right),
          interpret left leftI = interpret right rightI := by
        intro left right equal leftI rightI
        cases equal
        rfl
      cases chosen : Canonical.synthesize? result with
      | none => exact congruent (by simp only [reconstructFinite, chosen]) _ _
      | some canonical =>
          exact (congruent (right := firstBlock canonical posterior)
            (by simp only [reconstructFinite, chosen]) _ _).trans
              (firstBlock_law firstOrder canonical posteriorI)

end RePPL.Ch.HigherOrder.MemoBlock
