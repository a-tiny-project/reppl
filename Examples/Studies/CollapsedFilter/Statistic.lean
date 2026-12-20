module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.CollapsedFilter.Steps
public import RePPL.Inference.SMC.Statistic.Bridge
public import RePPL.Distributions.Categorical.Call
public import Probability.Real.Grind.Basic
public import Probability.Discrete.List
public import Probability.Discrete.Nat

@[expose] public section

/-! # The collapsed filter's count-carrying statistic

The instance of the statistic template for the example's collapsed filter. The
source is `filterBody` factored through its label. The statistic is the number
of open tables and, for each of `cap + 1` slots, the items seated there and
their sum. A choice is a slot, and slot `K` opens the next table. The last slot
exists so that an attempt to open table `cap` has somewhere to go: `fits` kills
it, and `update` leaves the table count where it was.
-/

set_option autoImplicit false

namespace Examples.Studies.CollapsedFilter.Statistic

open RePPL

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.FirstOrder Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Inference.SMC.Statistic.Contract
open RePPL.Distributions
open Probability.Measure.Real (Carrier)
open Probability.Discrete.List Probability.Discrete.Nat

variable {context : Ctx} {n cap : Nat}

/-- One slot: the items seated there and the sum of their observations. -/
abbrev Table : Ty := .product .nat (.real .all)

/-- The open tables and every slot. -/
abbrev Counts (cap : Nat) : Ty := .product .nat (.tensor [cap + 1] Table)

/-- The source's label: the table, as the urn draw returns it. -/
abbrev Label : Ty := .product .nat .unit

/-- Each lane's number. -/
def labels {current : Ctx} (m : Nat) : Val current (.tensor [m] .nat) :=
  let lanes : Fin m → Nat := fun lane => lane.val
  ch% lanes

/-- A lane's number. -/
abbrev position {current : Ctx} {m : Nat} (lane : Val current (.index [m])) : Val current .nat :=
  ch% (labels m)[lane]

/-! ### The source -/

section Source

variable (priorVariance likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all)))

/-- The urn's draw at a row and a path, as `filterBody` makes it. -/
def chooseCode : Code (.index [n] :: Assignment n :: context) .prob Label :=
  (((Urn.seatDraw n).rename (Renaming.lift (Renaming.weaken (.index [n])))).subst (Urn.seatingSubst
      (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
        (.index [n])))).rename
    Laws.swap

/-- The label written at the row. -/
def writeValue : Val (Label :: .index [n] :: Assignment n :: context) (Assignment n) :=
  (Urn.seated (context := .index [n] :: context)
      (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
        (.index [n]))).rename
    (Renaming.lift Laws.swap)

/-- The predictive's site past its path: the row, then the outer context. -/
def writtenRest :
    Substitution (.index [n] :: context) (Label :: .index [n] :: Assignment n :: context)
  | _, .head => ch% assignment, item, label ⊢ item
  | _, .tail boundVar => .var (.tail (.tail (.tail boundVar)))

/-- The site of the predictive: the written path above the row. -/
def writtenSite :
    Substitution (Assignment n :: .index [n] :: context)
      (Label :: .index [n] :: Assignment n :: context)
  | _, .head => writeValue
  | _, .tail boundVar => writtenRest boundVar

/-- The predictive weight at the written path. -/
def weightValue : Val (Label :: .index [n] :: Assignment n :: context) (.real .nonneg) :=
  (Filter.predictive (priorVariance.weaken (.index [n])) (likelihoodVariance.weaken (.index [n]))
      (observations.weaken (.index [n]))
      (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
        (.index [n]))).subst
    writtenSite

/-- The collapsed filter factored through its label. -/
def source : Source context (.index [n]) (Assignment n) Label where
  initial := ch% ⟨(item : Fin [n]) ↦ 0⟩
  choose := chooseCode
  weight := weightValue priorVariance likelihoodVariance observations
  write := writeValue

end Source

/-! ### The statistic of a prefix -/

section Terms

variable (priorVariance likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all)))

/-- One item's step of the open-table count, for the items before `k`. -/
def tablesStep : Val (.nat :: .index [n] :: .nat :: Assignment n :: context) .nat :=
  let key : Val (.nat :: .index [n] :: .nat :: Assignment n :: context) .nat :=
    ch% assignment, cursor, item, tables ⊢ assignment[item]
  ch% assignment, cursor, item, tables ⊢
    if (labels n)[item] < cursor then
      if tables < key + 1 then key + 1 else tables
    else tables

/-- The observations beneath a row accumulator, an item, a slot, `k` and a path. -/
def rowBeneath :
    Renaming context (Table :: .index [n] :: .index [cap + 1] :: .nat :: Assignment n :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail (.tail boundVar))))

/-- One item's step of a slot's row, for the items before `k` seated there. -/
def rowStep :
    Val (Table :: .index [n] :: .index [cap + 1] :: .nat :: Assignment n :: context) Table :=
  let key : Val (Table :: .index [n] :: .index [cap + 1] :: .nat :: Assignment n :: context) .nat :=
    ch% assignment, cursor, slot, item, row ⊢ assignment[item]
  ch% assignment, cursor, slot, item, row ⊢
    if (labels n)[item] < cursor then
      if key == (labels (cap + 1))[slot] then (row.1 + 1, row.2 + (observations.rename (rowBeneath (cap := cap)))[item]) else row
    else row

/-- The open-table count of the first `k` items of a path. -/
def tablesValue : Val (.nat :: Assignment n :: context) .nat :=
  ch% foldr (fun (item : Fin [n]) => fun (tables : ℕ) => tablesStep) 0 (itemCoordinates n)

/-- A slot's row among the first `k` items of a path. -/
def rowValue : Val (.index [cap + 1] :: .nat :: Assignment n :: context) Table :=
  ch% foldr (fun (item : Fin [n]) => fun (row : ℕ × ℝ) => rowStep observations) (0, 0) (itemCoordinates n)

/-- The statistic of the first `k` items of a path. -/
def statValue : Val (.nat :: Assignment n :: context) (Counts cap) :=
  ch% (tablesValue, ⟨(slot : Fin [cap + 1]) ↦ rowValue observations⟩)

/-- One slot's unnormalized seat mass: `c - d` at an open table, `θ + K d` at the
next, at `θ = 1` and `d = 1/2`, and nothing past it. -/
def massValue : Val (.index [cap + 1] :: .index [n] :: Counts cap :: context) (.real .nonneg) :=
  ch% carried, item, slot ⊢ toNNReal
    (if (labels (cap + 1))[slot] < carried.1 then toReal carried.2[slot].1 - (1/2 : ℝ)
      else if (labels (cap + 1))[slot] == carried.1 then 1 + (1/2 : ℝ) * toReal carried.1
      else 0)

/-- The statistic's draw of a slot. -/
def proposeCode : Code (.index [n] :: Counts cap :: context) .prob (.index [cap + 1]) :=
  Categorical.Code.code (cap + 1) (ch% ⟨(slot : Fin [cap + 1]) ↦ massValue⟩)

/-- The arguments of the statistic's predictive at a choice. -/
def predictiveSite :
    Substitution [(.real .all), (.real .all), .nat, (.real .positive), (.real .positive)]
      (.index [cap + 1] :: .index [n] :: Counts cap :: context)
  | _, .head => ch% carried, item, slot ⊢ (observations.rename (Renaming.shift [_, _, _]))[item]
  | _, .tail .head => ch% carried, item, slot ⊢ carried.2[slot].2
  | _, .tail (.tail .head) => ch% carried, item, slot ⊢ carried.2[slot].1
  | _, .tail (.tail (.tail .head)) => likelihoodVariance.rename (Renaming.shift [_, _, _])
  | _, .tail (.tail (.tail (.tail .head))) => priorVariance.rename (Renaming.shift [_, _, _])

/-- The Normal predictive at a choice's slot. -/
def weightTerm : Val (.index [cap + 1] :: .index [n] :: Counts cap :: context) (.real .nonneg) :=
  ch% toNNReal (Normal.Statistic.predictiveCode.subst (predictiveSite priorVariance likelihoodVariance observations))

/-- The arguments of the statistic's growth at a slot of the update. -/
def growSite :
    Substitution [(.real .all), (.real .all), .nat]
      (.index [cap + 1] :: .index [cap + 1] :: .index [n] :: Counts cap :: context)
  | _, .head =>
      ch% carried, item, chosen, slot ⊢ (observations.rename (Renaming.shift [_, _, _, _]))[item]
  | _, .tail .head => ch% carried, item, chosen, slot ⊢ carried.2[slot].2
  | _, .tail (.tail .head) => ch% carried, item, chosen, slot ⊢ carried.2[slot].1

/-- The statistic after a choice: the slot grows, and the choice opens a table
when it is the next one and one remains. -/
def updateValue : Val (.index [cap + 1] :: .index [n] :: Counts cap :: context) (Counts cap) :=
  ch% carried, item, chosen ⊢
    (if (labels (cap + 1))[chosen] < carried.1 then carried.1
      else if carried.1 < cap then carried.1 + 1 else carried.1,
      ⟨(slot : Fin [cap + 1]) ↦
        if (labels (cap + 1))[slot] == (labels (cap + 1))[chosen] then Normal.Statistic.growCode.subst (growSite observations)
        else carried.2[slot]⟩)

/-- A choice's label: its slot's number. -/
def labelOf : Val (.index [cap + 1] :: .index [n] :: Counts cap :: context) Label :=
  ch% carried, item, slot ⊢ ((labels (cap + 1))[slot], ())

/-- A label fits when it is below the capacity. -/
def fitsValue : Val (Label :: .index [n] :: Counts cap :: context) .bool :=
  ch% carried, item, label ⊢ label.1 < cap

/-- The statistic of no items. -/
def startValue : Val context (Counts cap) := ch% (0, ⟨(slot : Fin [cap + 1]) ↦ (0, 0)⟩)

/-- A row's position. -/
def cursorValue : Val (.index [n] :: context) .nat := position (ch% item ⊢ item)

/-- The terms of the count-carrying filter. -/
def terms : Terms context (.index [n]) (Assignment n) (Counts cap) (.index [cap + 1]) Label where
  cursor := cursorValue
  stat := statValue observations
  start := startValue
  propose := proposeCode
  embed := labelOf
  weight := weightTerm priorVariance likelihoodVariance observations
  update := updateValue observations
  fits := fitsValue

end Terms

/-! ### The seating and the first-order statistic -/

/-- The seating of the first `k` items. -/
def seatingAt (k : Nat) (keys : Shape.Index [n] → Nat) : List Nat :=
  ((List.finRange n).take k).map fun item => keys (item, ())

/-- The statistic's first-order type. -/
theorem countsType (cap : Nat) : FirstOrder (Counts cap) :=
  FirstOrder.product FirstOrder.nat
    (FirstOrder.tensor [cap + 1] (FirstOrder.product FirstOrder.nat (FirstOrder.real .all)))

theorem massValues_pure :
    Pure (.tabulate massValue : Val (.index [n] :: Counts cap :: context)
      (.tensor [cap + 1] (.real .nonneg))) :=
  rfl

theorem massValue_pure : Pure (massValue (n := n) (cap := cap) (context := context)) := rfl

/-! ### The statistic as plain lists -/

section Plain

open Probability.Measure.Exchangeable.PitmanYor (Valid tables)
open Probability.Real.Construction.Dedekind

/-- Gating the schema by rank folds its prefix. -/
theorem foldr_finRange_gate {β : Type} (k : Nat) (step : Fin n → β → β) (start : β) :
    (List.finRange n).foldr
        (fun item accumulated => if item.val < k then step item accumulated else accumulated)
        start = ((List.finRange n).take k).foldr step start := by
  rw [foldr_gate, coordinates_filter_lt]

/-- The largest key plus one, folded from the right, is the seating's table count. -/
theorem tables_foldr (seating : List Nat) :
    seating.foldr (fun key frontier => if frontier < key + 1 then key + 1 else frontier) 0 =
      tables seating := by
  have general : ∀ (keys : List Nat) (start : Nat),
      keys.foldl (fun frontier label => max frontier (label + 1)) start =
        max start
          (keys.foldr (fun key frontier => if frontier < key + 1 then key + 1 else frontier)
            0) := by
    intro keys
    induction keys with
    | nil => intro start; simp
    | cons key keys ih =>
        intro start
        simp only [List.foldl_cons, List.foldr_cons, ih]
        split <;> omega
  have whole := general seating 0
  unfold tables
  rw [whole]
  omega

/-- One item's contribution to a slot's row. -/
noncomputable def rowGrow (observation : Fin n → Carrier) (keys : Fin n → Nat) (slot : Nat)
    (item : Fin n) (row : Nat × Carrier) : Nat × Carrier :=
  if keys item = slot then (row.1 + 1, add row.2 (observation item)) else row

/-- A slot's row among the listed items: how many sit there, and their sum. -/
noncomputable def rowOf (observation : Fin n → Carrier) (keys : Fin n → Nat) (slot : Nat)
    (items : List (Fin n)) : Nat × Carrier :=
  items.foldr (rowGrow observation keys slot) (0, zero)

/-- Items' contributions to a row commute. -/
theorem rowGrow_comm (observation : Fin n → Carrier) (keys : Fin n → Nat) (slot : Nat)
    (first second : Fin n) (row : Nat × Carrier) :
    rowGrow observation keys slot first (rowGrow observation keys slot second row) =
      rowGrow observation keys slot second (rowGrow observation keys slot first row) := by
  unfold rowGrow
  by_cases one : keys first = slot <;>
    by_cases two : keys second = slot <;>
    simp only [one, two, ↓reduceIte]
  refine Prod.ext rfl ?_
  show add (add row.2 (observation second)) (observation first) =
    add (add row.2 (observation first)) (observation second)
  real_grind

/-- A row grows at the end of its list. -/
theorem rowOf_append (observation : Fin n → Carrier) (keys : Fin n → Nat) (slot : Nat)
    (items : List (Fin n)) (item : Fin n) :
    rowOf observation keys slot (items ++ [item]) =
      rowGrow observation keys slot item (rowOf observation keys slot items) := by
  unfold rowOf
  induction items with
  | nil => rfl
  | cons head items ih =>
      simp only [List.cons_append, List.foldr_cons, ih]
      exact rowGrow_comm observation keys slot head item _

/-- A row reads only the listed items' keys. -/
theorem rowOf_congr (observation : Fin n → Carrier) {keys moved : Fin n → Nat} (slot : Nat)
    (items : List (Fin n)) (same : ∀ item ∈ items, keys item = moved item) :
    rowOf observation keys slot items = rowOf observation moved slot items := by
  unfold rowOf
  induction items with
  | nil => rfl
  | cons head items ih =>
      simp only [List.foldr_cons]
      rw [ih fun item member => same item (List.mem_cons_of_mem _ member)]
      unfold rowGrow
      rw [same head List.mem_cons_self]

/-- A row's count is the seating's count at its slot. -/
theorem rowGrow_count (observation : Fin n → Carrier) (keys : Fin n → Nat) (slot : Nat)
    (item : Fin n) (row : Nat × Carrier) :
    (rowGrow observation keys slot item row).1 = row.1 + (if keys item == slot then 1 else 0) := by
  unfold rowGrow
  by_cases same : keys item = slot <;> simp [same]

theorem rowOf_count (observation : Fin n → Carrier) (keys : Fin n → Nat) (slot : Nat)
    (items : List (Fin n)) :
    (rowOf observation keys slot items).1 = (items.map keys).count slot := by
  unfold rowOf
  induction items with
  | nil => rfl
  | cons head items ih =>
      simp only [List.foldr_cons, List.map_cons, List.count_cons, rowGrow_count, ih]

end Plain

/-! ### The statistic's evaluation -/

section Evaluation

open Probability.Measure.Exchangeable.PitmanYor (Valid tables)
open Probability.Real.Construction.Dedekind

/-- The label of a lane is its position. -/
theorem labels_eval {current : Ctx} {m : Nat} (pure : Pure (labels (current := current) m))
    (input : Env base current) (lane : Shape.Index [m]) :
    (labels m).eval base pure input lane = lane.1.val := by
  simp only [labels, phrase_eval] <;> rfl

/-- The schema's coordinates evaluate to its finite range. -/
theorem itemCoordinates_eval {current : Ctx} (n : Nat)
    (pure : Pure (itemCoordinates (current := current) n)) (input : Env base current) :
    Surface.Derived.ListLaw.denoteDecode base (.index [n])
        ((itemCoordinates (current := current) n).eval base pure input) =
      (List.finRange n).map fun item => (item, ()) := by
  have all : ∀ (coordinates : List (Shape.Index [n]))
      (reading : Pure (Fold.ofList
        (coordinates.map (fun item => (.literal (.index [n]) item : Val current (.index [n])))))),
      Surface.Derived.ListLaw.denoteDecode base (.index [n])
          ((Fold.ofList (coordinates.map
              (fun item => (.literal (.index [n]) item : Val current (.index [n]))))).eval
            base reading input) = coordinates := by
    intro coordinates
    induction coordinates with
    | nil =>
        intro reading
        exact (congrArg (Surface.Derived.ListLaw.denoteDecode base (.index [n]))
            (Surface.Derived.ListLaw.eval_nilValue base reading input)).trans
          (Surface.Derived.ListLaw.denoteDecode_encode _ _ _)
    | cons item coordinates ih =>
        intro reading
        refine (congrArg (Surface.Derived.ListLaw.denoteDecode base (.index [n]))
            (Surface.Derived.ListLaw.eval_consValue base (head := .literal (.index [n]) item)
              (tail := Fold.ofList (coordinates.map
                (fun item => (.literal (.index [n]) item : Val current (.index [n])))))
              reading input)).trans
          ?_
        rw [Surface.Derived.ListLaw.denoteDecode_encode, ih]
        simp only [phrase_eval] <;> rfl
  have flatten : ∀ coordinates : List (Fin n),
      coordinates.flatMap (fun item => [(item, ())]) =
        coordinates.map (fun item => (item, ())) := by
    intro coordinates
    induction coordinates with
    | nil => rfl
    | cons item coordinates ih => exact congrArg (List.cons (item, ())) ih
  exact (all _ _).trans (flatten (List.finRange n))

theorem literal_nat {place : LiteralPlace} (value : Nat) :
    LiteralForm.denote base (place := place) LiteralForm.nat value = value :=
  rfl

/-- One item's step of the open-table count. -/
theorem tablesStep_eval (pure : Pure (tablesStep (n := n) (context := context))) (frontier k : Nat)
    (item : Fin n) (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    (tablesStep (n := n) (context := context)).eval base pure (frontier, (item, ()), k, keys, ρ) =
      if item.val < k then
        (if frontier < keys (item, ()) + 1 then keys (item, ()) + 1 else frontier)
      else frontier := by
  simp only [tablesStep, phrase_eval, Var.get, labels_eval, blt_decide, literal_nat]
  by_cases gate : item.val < k
  · by_cases grows : frontier < keys (item, ()) + 1
    · simp only [gate, grows, decide_true, ↓reduceIte] <;> rfl
    · simp only [gate, grows, decide_true, decide_false, ↓reduceIte] <;> rfl
  · simp only [gate, decide_false, ↓reduceIte]

/-- Folds with pointwise equal steps agree. -/
theorem foldr_read {α β : Type} {first second : α → β → β}
    (same : ∀ item accumulated, first item accumulated = second item accumulated) (start : β)
    (items : List α) : items.foldr first start = items.foldr second start := by
  rw [show first = second from funext fun item => funext (same item)]

/-- The open-table count of a path's prefix. -/
theorem tablesValue_eval (pure : Pure (tablesValue (n := n) (context := context))) (k : Nat)
    (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    (tablesValue (n := n) (context := context)).eval base pure (k, keys, ρ) =
      tables (seatingAt k keys) := by
  refine (Surface.Derived.ListLaw.eval_listFold base (step := .lam (.lam tablesStep))
      (initial := .nat 0) (values := itemCoordinates n) pure (k, keys, ρ)).trans
    ?_
  rw [itemCoordinates_eval, List.foldr_map]
  simp only [Ty.share, phrase_eval, literal_nat]
  refine Eq.trans
    (foldr_read (α := Fin n) (β := Nat)
      (second := fun item frontier =>
        if item.val < k then
          (if frontier < keys (item, ()) + 1 then keys (item, ()) + 1 else frontier)
        else frontier)
      (fun item frontier => tablesStep_eval _ frontier k item keys ρ) _ _)
    ?_
  refine (foldr_finRange_gate k _ _).trans ?_
  rw [← tables_foldr, seatingAt, List.foldr_map]

variable {observations : Val context (.tensor [n] (.real .all))} (observationsP : Pure observations)

/-- An environment's outer part beneath a row step's binders. -/
theorem rowBeneath_eval (row : (Table).denote base) (item : Shape.Index [n])
    (slot : Shape.Index [cap + 1]) (k : Nat) (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    Renaming.eval base (rowBeneath (n := n) (cap := cap) (context := context))
        (row, item, slot, k, keys, ρ) = ρ := by
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate, rowBeneath, Var.get]

/-- A row on the plain reals, lifted to the language's row. -/
def liftRow (row : Nat × Carrier) : (Table).denote base :=
  (row.1, Carrier.Stock.Real.realLift row.2)

/-- A language row, read on the plain reals. -/
def lowerRow (row : (Table).denote base) : Nat × Carrier := (row.1, row.2.val)

include observationsP in
/-- One item's step of a slot's row. -/
theorem rowStep_eval (pure : Pure (rowStep (cap := cap) observations)) (row : (Table).denote base)
    (item : Fin n) (slot : Shape.Index [cap + 1]) (k : Nat) (keys : Shape.Index [n] → Nat)
    (ρ : Env base context) :
    (rowStep (cap := cap) observations).eval base pure (row, (item, ()), slot, k, keys, ρ) =
      if item.val < k then
        liftRow (rowGrow (fun item => (observations.eval base observationsP ρ (item, ())).val)
          (fun item => keys (item, ())) slot.1.val item (lowerRow row))
      else row := by
  simp only [rowStep, phrase_eval, Var.get, labels_eval, blt_decide, beq_decide, Phrase.eval_rename,
    JDen.comap, rowBeneath_eval, rowGrow, liftRow, lowerRow]
  by_cases gate : item.val < k
  · by_cases seated : keys (item, ()) = slot.1.val
    · simp only [gate, seated, decide_true, ↓reduceIte] <;> rfl
    · simp only [gate, seated, decide_true, decide_false, ↓reduceIte] <;> rfl
  · simp only [gate, decide_false, ↓reduceIte]

/-- A fold of lifted steps is the lifted fold. -/
theorem foldr_liftRow {α : Type} (step : α → Nat × Carrier → Nat × Carrier) (start : Nat × Carrier)
    (items : List α) :
    items.foldr (fun item row => liftRow (step item (lowerRow row))) (liftRow start) =
      liftRow (items.foldr step start) := by
  induction items with
  | nil => rfl
  | cons head items ih => simp only [List.foldr_cons, ih] <;> rfl

include observationsP in
/-- A slot's row in a path's prefix. -/
theorem rowValue_eval (pure : Pure (rowValue (cap := cap) observations))
    (slot : Shape.Index [cap + 1]) (k : Nat) (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    (rowValue (cap := cap) observations).eval base pure (slot, k, keys, ρ) =
      liftRow (rowOf (fun item => (observations.eval base observationsP ρ (item, ())).val)
        (fun item => keys (item, ())) slot.1.val ((List.finRange n).take k)) := by
  refine (Surface.Derived.ListLaw.eval_listFold base (step := .lam (.lam (rowStep observations)))
      (initial := .pair (.nat 0) (.rat .all ⟨0, rfl⟩)) (values := itemCoordinates n) pure
      (slot, k, keys, ρ)).trans
    ?_
  rw [itemCoordinates_eval, List.foldr_map]
  simp only [Ty.share, phrase_eval, rowStep_eval observationsP]
  refine (foldr_finRange_gate k _ _).trans ?_
  unfold rowOf
  refine Eq.trans ?_ (foldr_liftRow _ (0, zero) _)
  exact congrArg (fun start : (Table).denote base => List.foldr _ start _)
    (Prod.ext rfl (Subtype.ext ofRat_zero))

include observationsP in
/-- The statistic of a path's prefix. -/
theorem statValue_eval (pure : Pure (statValue (cap := cap) observations)) (k : Nat)
    (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    (statValue (cap := cap) observations).eval base pure (k, keys, ρ) =
      (tables (seatingAt k keys),
        fun slot =>
          liftRow (rowOf (fun item => (observations.eval base observationsP ρ (item, ())).val)
            (fun item => keys (item, ())) slot.1.val ((List.finRange n).take k))) := by
  simp only [statValue, phrase_eval, tablesValue_eval]
  exact Prod.ext rfl (funext fun slot => rowValue_eval observationsP _ slot k keys ρ)

end Evaluation

/-! ### Two draws with one label law -/

section Draw

open Probability Probability.Measure Probability.Real
open Probability.Algebra (AdditiveCommutativeMonoidLaws)
open Probability.Measure.Measure (dirac map_dirac dirac_apply_of_not_mem)
open Probability.Analysis (categorical categoricalShare categorical_apply categorical_scale)
open Categorical.Law (laneWeights laneDraw_categorical)

variable {m K : Nat} [NeZero m]

/-- At a positive total, the draw reads its own weights. -/
theorem laneWeights_positive (weights : Shape.Index [m] → NNReal)
    (total : laneTotal m weights ≠ NNReal.zero) : laneWeights m weights = weights := by
  unfold laneWeights
  exact ite_eq_right total

/-- The lane at position `K` of an enumeration. -/
theorem lane_at (fits : K < m) : ((⟨K, fits⟩, ()) : Shape.Index [m]) ∈ (indexLanes m).list :=
  Shape.mem_enumerate [m] _

/-- A weight that is positive at one lane has a positive total. -/
theorem laneTotal_positive (weights : Shape.Index [m] → NNReal) (fits : K < m)
    (top : weights (⟨K, fits⟩, ()) ≠ NNReal.zero) : laneTotal m weights ≠ NNReal.zero :=
  fun vanishing => top (NNReal.listSum_member_zero weights _ _ (lane_at fits) vanishing)

/-- The law of what a draw's lane labels, when its weights are a common factor
times a function of position that vanishes past `K`. The answer does not mention
the draw's width. -/
theorem labelled_draw_apply {β : Type} {space : Space β} (M : Nat → NNReal)
    (weights : Shape.Index [m] → NNReal) {factor : NNReal} (nonzero : factor ≠ NNReal.zero)
    (read : ∀ lane, weights lane = NNReal.mul factor (M lane.1.val)) (fits : K < m)
    (vanish : ∀ j, K < j → M j = NNReal.zero) (top : M K ≠ NNReal.zero)
    (function : Shape.Index [m] → β) (label : Nat → β)
    (labelled : ∀ lane, function lane = label lane.1.val)
    (measurable : MeasurableMap (Space.discrete (Shape.Index [m])) space function) {region : Set β}
    (regionM : space.Measurable region) :
    ((laneDraw m weights).map function measurable) region =
      ENNReal.additiveLaws.listSum ((List.range (K + 1)).map fun j =>
        ENNReal.mul
          (ENNReal.finite
            (NNReal.div (M j) (NNReal.additiveLaws.listSum ((List.range (K + 1)).map M))))
          (dirac space (label j) region)) := by
  have positive : laneTotal m weights ≠ NNReal.zero := by
    apply laneTotal_positive weights fits
    rw [read]
    exact fun vanishing => (NNReal.mul_eq_zero_iff.mp vanishing).elim nonzero top
  have scaled : categorical (indexLanes m).list weights =
      categorical (indexLanes m).list (fun lane : Shape.Index [m] => M lane.1.val) := by
    rw [show weights = (fun lane => NNReal.mul factor (M lane.1.val)) from funext read]
    exact categorical_scale _ nonzero _
  have moved : ∀ lane : Shape.Index [m],
      dirac (Space.discrete (Shape.Index [m])) lane (Set.preimage function region) =
        dirac space (label lane.1.val) region := by
    intro lane
    rw [← labelled lane, ← map_dirac function measurable lane, Measure.map_apply _ _ _ regionM]
  have total : NNReal.additiveLaws.listSum
        ((indexLanes m).list.map fun lane : Shape.Index [m] => M lane.1.val) =
      NNReal.additiveLaws.listSum ((List.range (K + 1)).map M) := by
    rw [show (indexLanes m).list.map (fun lane : Shape.Index [m] => M lane.1.val) =
        (List.range m).map M
        from Shape.enumerate_map m M]
    exact Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_range_extend _ M fits vanish
  rw [Measure.map_apply _ _ _ regionM, laneDraw_categorical, laneWeights_positive _ positive,
    scaled, categorical_apply]
  unfold categoricalShare
  rw [total]
  simp only [moved]
  rw [show (indexLanes m).list.map (fun lane : Shape.Index [m] =>
        ENNReal.mul
          (ENNReal.finite
            (NNReal.div (M lane.1.val) (NNReal.additiveLaws.listSum ((List.range (K + 1)).map M))))
          (dirac space (label lane.1.val) region)) =
      (List.range m).map (fun j =>
        ENNReal.mul
          (ENNReal.finite
            (NNReal.div (M j) (NNReal.additiveLaws.listSum ((List.range (K + 1)).map M))))
          (dirac space (label j) region))
      from Shape.enumerate_map m (fun j =>
        ENNReal.mul
          (ENNReal.finite
            (NNReal.div (M j) (NNReal.additiveLaws.listSum ((List.range (K + 1)).map M))))
          (dirac space (label j) region))]
  apply Probability.Algebra.AdditiveCommutativeMonoidLaws.listSum_range_extend _ _ fits
  intro j beyond
  rw [vanish j beyond, NNReal.zero_div]
  exact ENNReal.zero_mul _

/-- Two draws whose weights are common factors of one function of position label
the same law, whatever their widths. -/
theorem labelled_draws_eq {β : Type} {space : Space β} {m₁ m₂ : Nat} [NeZero m₁] [NeZero m₂]
    (M : Nat → NNReal) (w₁ : Shape.Index [m₁] → NNReal) (w₂ : Shape.Index [m₂] → NNReal)
    {a₁ a₂ : NNReal} (nonzero₁ : a₁ ≠ NNReal.zero) (nonzero₂ : a₂ ≠ NNReal.zero)
    (read₁ : ∀ lane, w₁ lane = NNReal.mul a₁ (M lane.1.val))
    (read₂ : ∀ lane, w₂ lane = NNReal.mul a₂ (M lane.1.val)) (fits₁ : K < m₁) (fits₂ : K < m₂)
    (vanish : ∀ j, K < j → M j = NNReal.zero) (top : M K ≠ NNReal.zero) (f₁ : Shape.Index [m₁] → β)
    (f₂ : Shape.Index [m₂] → β) (label : Nat → β) (labelled₁ : ∀ lane, f₁ lane = label lane.1.val)
    (labelled₂ : ∀ lane, f₂ lane = label lane.1.val)
    (measurable₁ : MeasurableMap (Space.discrete (Shape.Index [m₁])) space f₁)
    (measurable₂ : MeasurableMap (Space.discrete (Shape.Index [m₂])) space f₂) :
    (laneDraw m₁ w₁).map f₁ measurable₁ = (laneDraw m₂ w₂).map f₂ measurable₂ :=
  Measure.ext
    fun _ regionM => by
      rw [labelled_draw_apply M w₁ nonzero₁ read₁ fits₁ vanish top f₁ label labelled₁ measurable₁
          regionM,
        labelled_draw_apply M w₂ nonzero₂ read₂ fits₂ vanish top f₂ label labelled₂ measurable₂
          regionM]

/-- A draw at positive total lands only where its weights are positive. -/
theorem laneDraw_ae (weights : Shape.Index [m] → NNReal) (total : laneTotal m weights ≠ NNReal.zero)
    {holds : Shape.Index [m] → Prop} (support : ∀ lane, weights lane ≠ NNReal.zero → holds lane) :
    (laneDraw m weights).AE holds := by
  show (laneDraw m weights) (Set.complement holds) = ENNReal.zero
  rw [laneDraw_categorical, laneWeights_positive _ total, categorical_apply]
  apply ENNReal.additiveLaws.listSum_map_eq_zero
  intro lane _
  try dsimp only
  by_cases vanishing : weights lane = NNReal.zero
  · unfold categoricalShare
    rw [vanishing, NNReal.zero_div]
    exact ENNReal.zero_mul _
  · rw [dirac_apply_of_not_mem _ _ (Space.discrete_measurable _)
        (fun outside => outside (support lane vanishing))]
    exact ENNReal.mul_zero _

end Draw

/-! ### The laws of a path -/

section Laws

open Probability.Measure.Exchangeable.PitmanYor (Valid tables tables_snoc)
open Examples.Studies.PitmanYor (weightsAt Lane seatWeights_occupied seatWeights_new seatWeights_padding seatWeights_support laneLabels seatWeights seatWeights_pure)
open Examples.Studies.PitmanYorFilter.Model (seatingScope)
open Categorical.Law (laneWeights laneDraw_categorical code_reading)
open RePPL.Distributions.Normal.Statistic (State)
open Probability Probability.Measure Probability.Real
open Probability.Real.Construction.Dedekind

/-! #### The seating -/

theorem seatingAt_zero (keys : Shape.Index [n] → Nat) : seatingAt 0 keys = [] := by
  unfold seatingAt
  rw [List.take_zero]
  rfl

theorem seatingAt_length {k : Nat} (within : k ≤ n) (keys : Shape.Index [n] → Nat) :
    (seatingAt k keys).length = k := by
  unfold seatingAt
  rw [List.length_map, List.length_take, List.length_finRange]
  omega

theorem seatingAt_succ {k : Nat} (below : k < n) (keys : Shape.Index [n] → Nat) :
    seatingAt (k + 1) keys = seatingAt k keys ++ [keys (⟨k, below⟩, ())] := by
  unfold seatingAt
  rw [take_finRange_succ below, List.map_append]
  rfl

theorem seatingAt_congr {k : Nat} {keys moved : Shape.Index [n] → Nat}
    (same : ∀ item : Fin n, item.val < k → keys (item, ()) = moved (item, ())) :
    seatingAt k keys = seatingAt k moved := by
  unfold seatingAt
  exact List.map_congr_left fun item member =>
    same item (Probability.Discrete.List.lt_of_mem_take_finRange member)

theorem rowOf_seatingAt (observation : Fin n → Carrier) (keys : Shape.Index [n] → Nat)
    (slot k : Nat) :
    (rowOf observation (fun item => keys (item, ())) slot ((List.finRange n).take k)).1 =
      (seatingAt k keys).count slot :=
  rowOf_count observation _ slot _

/-- The path a choice writes: the row's key, and the rest as they were. -/
def writtenAt (x : Shape.Index [n] → Nat) (r : Shape.Index [n]) (key : Nat) :
    Shape.Index [n] → Nat :=
  fun index => if index = r then key else x index

theorem written_at (x : Shape.Index [n] → Nat) (r : Shape.Index [n]) (key : Nat) :
    writtenAt x r key (r.1, ()) = key :=
  ite_eq_left rfl

theorem written_before (x : Shape.Index [n] → Nat) (r : Shape.Index [n]) (key : Nat) (item : Fin n)
    (before : item.val < r.1.val) : writtenAt x r key (item, ()) = x (item, ()) :=
  ite_eq_right fun same => by
    have equal : item.val = r.1.val := congrArg (fun index : Shape.Index [n] => index.1.val) same
    omega

/-- What a choice's write does to the seating. -/
theorem written_seating (x : Shape.Index [n] → Nat) (r : Shape.Index [n]) (key : Nat) :
    seatingAt (r.1.val + 1) (writtenAt x r key) = seatingAt r.1.val x ++ [key] := by
  rw [seatingAt_succ r.1.isLt,
    seatingAt_congr (moved := x) fun item before => written_before x r key item before]
  exact congrArg (fun last => seatingAt r.1.val x ++ [last]) (written_at x r key)

/-- A path's prefix is seated validly, inside the capacity. -/
def PathFits (cap k : Nat) (x : Shape.Index [n] → Nat) : Prop :=
  Valid (seatingAt k x) ∧ tables (seatingAt k x) ≤ cap

theorem position_before {α : Type} {all visited : List α} {r : α} {rest : List α}
    (split : all = visited ++ r :: rest) : all.length - (r :: rest).length = visited.length := by
  subst split
  simp only [List.length_append, List.length_cons]
  omega

theorem position_after {α : Type} {all visited : List α} {r : α} {rest : List α}
    (split : all = visited ++ r :: rest) : all.length - rest.length = visited.length + 1 := by
  subst split
  simp only [List.length_append, List.length_cons]
  omega

/-- A write at a supported, fitting seat keeps the path valid and inside the capacity. -/
theorem pathFits_written {x : Shape.Index [n] → Nat} {r : Shape.Index [n]} {key : Nat}
    (fitsAt : PathFits cap r.1.val x) (supported : key ≤ tables (seatingAt r.1.val x))
    (room : key < cap) : PathFits cap (r.1.val + 1) (writtenAt x r key) := by
  unfold PathFits
  rw [written_seating, tables_snoc]
  refine ⟨Valid.snoc fitsAt.1 supported, ?_⟩
  have bound := fitsAt.2
  omega

theorem pathFits_zero (x : Shape.Index [n] → Nat) : PathFits cap 0 x := by
  unfold PathFits
  rw [seatingAt_zero]
  exact ⟨Valid.nil, Nat.zero_le _⟩

/-- A reach at a row in order is a fit at the row's position. -/
theorem pathFits_at {all visited : List (Shape.Index [n])} {r : Shape.Index [n]}
    {rest : List (Shape.Index [n])} {x : Shape.Index [n] → Nat} (split : all = visited ++ r :: rest)
    (counted : r.1.val = visited.length)
    (reach : PathFits cap (all.length - (r :: rest).length) x) : PathFits cap r.1.val x := by
  rw [counted, ← position_before split]
  exact reach

/-! #### The masses -/

/-- The seat's unnormalized mass at a position. -/
def massRat (seating : List Nat) (j : Nat) : Rat :=
  if j < tables seating then (seating.count j : Rat) - 1 / 2
  else if j = tables seating then 1 + 1 / 2 * (tables seating : Rat)
  else 0

/-- The seat's unnormalized mass, as a weight. -/
noncomputable def massOf (seating : List Nat) (j : Nat) : NNReal :=
  NNReal.ofReal (selection.ofRat (massRat seating j))

/-- The urn's common factor at a seating. -/
noncomputable def scaleOf (seating : List Nat) : NNReal :=
  NNReal.ofReal (selection.ofRat (1 / ((seating.length : Rat) + 1)))

theorem massOf_beyond {seating : List Nat} {j : Nat} (beyond : tables seating < j) :
    massOf seating j = NNReal.zero := by
  apply NNReal.ext
  have vanishing : massRat seating j = 0 := by
    have notBelow : ¬ j < tables seating := by omega
    have notNext : ¬ j = tables seating := by omega
    unfold massRat
    rw [ite_eq_right notBelow, ite_eq_right notNext]
  unfold massOf
  rw [vanishing, ofRat_zero, NNReal.ofReal_zero]

/-- The urn's weights are a common factor times the masses. -/
theorem seat_read {seating : List Nat} (valid : Valid seating) (fits : seating.length ≤ n)
    (lane : Lane n) :
    weightsAt n seating lane = NNReal.mul (scaleOf seating) (massOf seating lane.1.val) := by
  have lengthNonneg : (0 : Rat) ≤ (seating.length : Rat) := by exact_mod_cast Nat.zero_le _
  have totalNonneg : (0 : Rat) ≤ 1 / ((seating.length : Rat) + 1) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  rcases Nat.lt_trichotomy lane.1.val (tables seating) with below | next | beyond
  · apply NNReal.ext
    have counted : (1 : Rat) ≤ (seating.count lane.1.val : Rat) := by
      exact_mod_cast valid.count_pos _ below
    have massEq : massRat seating lane.1.val = (seating.count lane.1.val : Rat) - 1 / 2 := by
      unfold massRat
      rw [ite_eq_left below]
    have massNonneg : (0 : Rat) ≤ (seating.count lane.1.val : Rat) - 1 / 2 := by grind
    have occupied : (weightsAt n seating lane).toReal =
        selection.ofRat
          (((seating.count lane.1.val : Rat) - 1 / 2) / ((seating.length : Rat) + 1)) :=
      seatWeights_occupied valid lane below
    rw [occupied, NNReal.toReal_mul]
    unfold massOf scaleOf
    rw [massEq,
      NNReal.toReal_ofReal
        (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 _).mpr totalNonneg),
      NNReal.toReal_ofReal
        (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 _).mpr massNonneg), ← ofRat_mul]
    exact congrArg _ (by simp only [Rat.div_def, Rat.one_mul]; exact Rat.mul_comm _ _)
  · apply NNReal.ext
    have tablesNonneg : (0 : Rat) ≤ (tables seating : Rat) := by exact_mod_cast Nat.zero_le _
    have massEq : massRat seating lane.1.val = 1 + 1 / 2 * (tables seating : Rat) := by
      unfold massRat
      have notBelow : ¬ lane.1.val < tables seating := by omega
      rw [ite_eq_right notBelow, ite_eq_left next]
    have massNonneg : (0 : Rat) ≤ 1 + 1 / 2 * (tables seating : Rat) := by grind
    rw [seatWeights_new valid fits lane next, NNReal.toReal_mul]
    unfold massOf scaleOf
    rw [massEq,
      NNReal.toReal_ofReal
        (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 _).mpr totalNonneg),
      NNReal.toReal_ofReal
        (by rw [← ofRat_zero]; exact (ofRat_le_iff 0 _).mpr massNonneg), ← ofRat_mul]
    exact congrArg _ (by simp only [Rat.div_def, Rat.one_mul]; exact Rat.mul_comm _ _)
  · rw [seatWeights_padding valid lane beyond, massOf_beyond beyond, NNReal.mul_zero]

/-- The common factor and the next table's mass are positive. -/
theorem seat_positive {seating : List Nat} (valid : Valid seating) (fits : seating.length ≤ n) :
    scaleOf seating ≠ NNReal.zero ∧ massOf seating (tables seating) ≠ NNReal.zero := by
  have below : tables seating < n + 1 := by
    have bound := valid.tables_le_length
    omega
  have nonzero :=
    (seatWeights_support valid fits ((⟨tables seating, below⟩, ()) : Lane n)).mpr (Nat.le_refl _)
  rw [seat_read valid fits] at nonzero
  have split : NNReal.mul (scaleOf seating) (massOf seating (tables seating)) ≠ NNReal.zero :=
    nonzero
  exact ⟨fun vanishing =>
      split
        (by rw [vanishing]; exact NNReal.zero_mul _),
    fun vanishing => split (by rw [vanishing]; exact NNReal.mul_zero _)⟩

/-- The mass term reads the seating through its statistic. -/
theorem massValue_eval (pure : Pure (massValue (n := n) (cap := cap) (context := context)))
    (slot : Shape.Index [cap + 1]) (r : Shape.Index [n]) (s : (Counts cap).denote base)
    (ρ : Env base context) (seating : List Nat) (tablesEq : s.1 = tables seating)
    (countEq : (s.2 slot).1 = seating.count slot.1.val) :
    (massValue (n := n) (cap := cap) (context := context)).eval base pure (slot, r, s, ρ) =
      massOf seating slot.1.val := by
  simp only [massValue, phrase_eval, Var.get, labels_eval, blt_decide, beq_decide, tablesEq,
    countEq]
  unfold massOf massRat
  by_cases occupied : slot.1.val < tables seating
  · simp only [occupied, decide_true, ↓reduceIte]
    exact congrArg NNReal.ofReal (ofRat_sub _ _).symm
  · by_cases next : slot.1.val = tables seating
    · simp only [next, decide_true, decide_false, ↓reduceIte, Nat.lt_irrefl]
      exact congrArg NNReal.ofReal ((ofRat_add _ _).trans (congrArg _ (ofRat_mul _ _))).symm
    · simp only [occupied, next, decide_false, ↓reduceIte]
      rfl

/-! #### The statistic -/

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (observationsP : Pure observations)
  (environment : FirstOrderContext context)

include observationsP in
theorem statValue_pure : Pure (statValue (cap := cap) observations) := by
  have coordinates : ∀ current : Ctx, Pure (itemCoordinates (current := current) n) := fun _ =>
    itemCoordinates_pure n
  simp [Core.Pure, statValue, tablesValue, rowValue, tablesStep, rowStep, labels, Phrase.admitted,
    Phrase.admitted_rename, Ty.total, observationsP, coordinates]

include observationsP in
/-- The statistic's masses at a path's prefix. -/
theorem massValue_stat (statP : Pure (statValue (cap := cap) observations)) (k : Nat)
    (x : Shape.Index [n] → Nat) (slot : Shape.Index [cap + 1]) (r : Shape.Index [n])
    (ρ : Env base context) :
    (massValue (n := n) (cap := cap) (context := context)).eval base massValue_pure
        (slot, r, (statValue (cap := cap) observations).eval base statP (k, x, ρ), ρ) =
      massOf (seatingAt k x) slot.1.val := by
  apply massValue_eval
  · rw [statValue_eval observationsP]
  · rw [statValue_eval observationsP]
    exact rowOf_seatingAt _ x _ k

/-! #### The draws -/

theorem label_measurable (m : Nat) :
    MeasurableMap (Space.discrete (Shape.Index [m]))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit).space
      (fun lane : Shape.Index [m] => ((lane.1.val, ()) : Nat × Unit)) :=
  fun _ => Space.discrete_measurable _

theorem swap_eval {first second : Ty} (a : first.denote base) (b : second.denote base)
    (ρ : Env base context) :
    Renaming.eval base (Laws.swap (context := context) (first := first) (second := second))
        (a, b, ρ) = (b, a, ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar => rfl

theorem keysOf_eval {current : Ctx} {assignment : Val current (Assignment n)}
    {items : Val current (.list (.index [n]))} (pure : Pure (keysOf assignment items))
    (assignmentP : Pure assignment) (itemsP : Pure items) (input : Env base current) :
    Surface.Derived.ListLaw.denoteDecode base .nat
        ((keysOf assignment items).eval base pure input) =
      (Surface.Derived.ListLaw.denoteDecode base (.index [n]) (items.eval base itemsP input)).map
        (assignment.eval base assignmentP input) := by
  refine (congrArg (Surface.Derived.ListLaw.denoteDecode base .nat)
      (Surface.Derived.ListLaw.eval_listFold base pure input)).trans
    ?_
  generalize Surface.Derived.ListLaw.denoteDecode base (.index [n]) (items.eval base _ input) = coordinates
  induction coordinates with
  | nil =>
      exact (congrArg (Surface.Derived.ListLaw.denoteDecode base .nat)
          (Surface.Derived.ListLaw.eval_nilValue base _ input)).trans
        (Surface.Derived.ListLaw.denoteDecode_encode _ _ _)
  | cons head coordinates ih =>
      rw [List.foldr_cons, List.map_cons, ← ih]
      simp only [phrase_eval]
      refine (congrArg (Surface.Derived.ListLaw.denoteDecode base .nat)
          (Surface.Derived.ListLaw.eval_consValue base _ _)).trans
        ?_
      rw [Surface.Derived.ListLaw.denoteDecode_encode]
      simp only [phrase_eval, Var.get, Phrase.weaken_read]

/-- The keys of the items before a coordinate are its seating. -/
theorem seatingHead_eval {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item)
    (pure : Pure (keysOf (.var .head)
      (.app
        (.app ((earlierItems (n := n) (m := n)).subst RePPL.Ch.Syntax.Binding.Substitution.empty)
          (itemCoordinates n))
        item)))
    (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    (keysOf (.var .head)
          (.app
            (.app ((earlierItems (n := n) (m := n)).subst RePPL.Ch.Syntax.Binding.Substitution.empty)
              (itemCoordinates n))
            item)).eval
        base pure (keys, ρ) =
      Surface.Derived.ListLaw.denoteEncode base .nat
        (seatingAt (item.eval base itemP (keys, ρ)).1.val keys) := by
  have called : Surface.Derived.ListLaw.denoteDecode base (.index [n])
        ((.app
            (.app ((earlierItems (n := n) (m := n)).subst RePPL.Ch.Syntax.Binding.Substitution.empty)
              (itemCoordinates n))
            item : Val (Assignment n :: context) (.list (.index [n]))).eval
          base (earlierItems_call_pure itemP) (keys, ρ)) =
      ((List.finRange n).take (item.eval base itemP (keys, ρ)).1.val).map fun c => (c, ()) := by
    simp only [phrase_eval]
    rw [Measurable.Substitution.eval_subst_pure earlierItems_pure _
        (fun boundVar => nomatch boundVar)]
    rw [← Surface.Derived.ListLaw.denoteEncode_decode base (.index [n])
        ((itemCoordinates (current := Assignment n :: context) n).eval base _ (keys, ρ))]
    refine (congrArg (Surface.Derived.ListLaw.denoteDecode base (.index [n]))
        (earlierItems_eval _ _)).trans
      ?_
    rw [Surface.Derived.ListLaw.denoteDecode_encode,
      itemCoordinates_eval n (itemCoordinates_pure n), List.filter_map]
    exact congrArg (List.map _) (coordinates_filter_lt _)
  rw [← Surface.Derived.ListLaw.denoteEncode_decode base .nat
      ((keysOf (.var .head)
          (.app
            (.app ((earlierItems (n := n) (m := n)).subst RePPL.Ch.Syntax.Binding.Substitution.empty)
              (itemCoordinates n))
            item)).eval
        base pure (keys, ρ)),
    keysOf_eval pure rfl (earlierItems_call_pure itemP), called, List.map_map]
  apply congrArg (Surface.Derived.ListLaw.denoteEncode base .nat)
  simp only [phrase_eval, Var.get] <;> rfl

theorem seatingSubst_eval {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item)
    (pure : ∀ {ty : Ty} (boundVar : Var (.list .nat :: context) ty),
      Pure (Urn.seatingSubst item boundVar))
    (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (Urn.seatingSubst item) pure (keys, ρ) =
      (Surface.Derived.ListLaw.denoteEncode base .nat
          (seatingAt (item.eval base itemP (keys, ρ)).1.val keys),
        ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => exact seatingHead_eval itemP _ keys ρ
  | tail boundVar =>
      show Phrase.eval base (Phrase.var (.tail boundVar)) _ _ = _
      simp only [phrase_eval, Var.get]

include environment in
/-- The urn's draw at a seating. -/
theorem seatDraw_kernel (horizon : Nat)
    (i : FirstOrderInterpretation (FirstOrderContext.cons (.list .nat) environment)
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (Urn.seatDraw (context := context) horizon))
    (seating : List Nat) (ρ : Env base context) :
    i.kernel (Surface.Derived.ListLaw.denoteEncode base .nat seating, ρ) =
      (laneDraw (horizon + 1) (weightsAt horizon seating)).map _
        (label_measurable (horizon + 1)) := by
  refine (FirstOrderInterpretation.kernel_bind_ret (FirstOrder.index [horizon + 1])
      (Steps.seatLabel_pure horizon) i (FirstOrderInterpretation.ret (Steps.seatLabel_pure horizon))
      (Surface.Derived.ListLaw.denoteEncode base .nat seating, ρ)
      (fun _ => Space.discrete_measurable _)).trans
    ?_
  have pureWeights : Pure
      ((seatWeights (n := horizon)).rename seatingScope : Val (.list .nat :: context) _) :=
    (Phrase.admitted_rename _ _).trans (seatWeights_pure horizon)
  have weightsEq :
      ((seatWeights (n := horizon)).rename seatingScope : Val (.list .nat :: context) _).eval base
            pureWeights (Surface.Derived.ListLaw.denoteEncode base .nat seating, ρ) =
          weightsAt horizon seating := by
    simp only [Phrase.eval_rename, JDen.comap]
    have narrowed : Renaming.eval base (seatingScope (context := context))
          (Surface.Derived.ListLaw.denoteEncode base .nat seating, ρ) =
        (Surface.Derived.ListLaw.denoteEncode base .nat seating, ()) := by
      apply Env.ext
      intro ty boundVar
      simp only [Renaming.eval, Var.get_tabulate]
      cases boundVar with
      | head => rfl
      | tail boundVar => cases boundVar
    rw [narrowed]
    rfl
  rw [code_reading pureWeights (i.source (a := FirstOrder.index [horizon + 1]))
      (Surface.Derived.ListLaw.denoteEncode base .nat seating, ρ),
    weightsEq]
  refine Measure.map_congr_function _ _ _ (funext fun lane => ?_)
  simp only [laneLabels, phrase_eval, Var.get] <;> rfl

include environment in
/-- The source's draw at a path's prefix. -/
theorem chooseCode_kernel
    (i : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (chooseCode (n := n) (context := context)))
    (r : Shape.Index [n]) (x : Shape.Index [n] → Nat) (ρ : Env base context) :
    i.kernel (r, x, ρ) =
      (laneDraw (n + 1) (weightsAt n (seatingAt r.1.val x))).map _ (label_measurable (n + 1)) := by
  have itemP : Pure
      (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])) := rfl
  have pure : ∀ {ty : Ty} (boundVar : Var (.list .nat :: .index [n] :: context) ty),
      Pure (Urn.seatingSubst (context := .index [n] :: context) (.var (.tail .head))
        boundVar) := fun boundVar =>
          Steps.seatingSubst_pure
            (firstOrder := FirstOrderContext.cons (FirstOrder.index [n]) environment) itemP boundVar
  have images : ∀ {ty : Ty} (boundVar : Var (.list .nat :: .index [n] :: context) ty),
      Safe (Urn.seatingSubst (context := .index [n] :: context) (.var (.tail .head)) boundVar)
        Set.univ := fun boundVar => Safe.of_pure (pure boundVar) Set.univ
  have I0 := Steps.seatDrawMeaning (firstOrder := environment) n
  have I1 := I0.rename (Renaming.lift (Renaming.weaken (.index [n])))
    (FirstOrderContext.cons (.list .nat)
      (FirstOrderContext.cons (FirstOrder.index [n]) environment))
  have I2 := I1.subst
    (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
      (FirstOrderContext.cons (FirstOrder.index [n]) environment))
    (Urn.seatingSubst
      (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
    images
  have itemEval :
      ((.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n]))).eval base
            itemP (x, r, ρ) = r := by simp only [phrase_eval, Var.get]
  have lifted : Renaming.eval base (Renaming.lift (Renaming.weaken (.index [n])))
        ((Surface.Derived.ListLaw.denoteEncode base .nat (seatingAt r.1.val x), r, ρ) : Env base
          (.list .nat :: .index [n] :: context)) =
      (Surface.Derived.ListLaw.denoteEncode base .nat (seatingAt r.1.val x), ρ) := by
    apply Env.ext
    intro ty boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar with
    | head => rfl
    | tail boundVar => rfl
  refine (FirstOrderInterpretation.kernel_rename_apply i I2 _).trans ?_
  rw [swap_eval, FirstOrderInterpretation.kernel_subst_apply I2 I1 pure images,
    seatingSubst_eval itemP pure, itemEval, FirstOrderInterpretation.kernel_rename_apply I1 I0,
    lifted]
  exact seatDraw_kernel environment n I0 _ ρ

/-- The urn's draw at the seating of a row, past its path. -/
theorem drawnReading :
    FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (((Urn.seatDraw n).rename (Renaming.lift (Renaming.weaken (.index [n])))).subst
        (Urn.seatingSubst (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
          (.index [n])))) := by
  have itemP : Pure
      (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])) := rfl
  have images : ∀ {ty : Ty} (boundVar : Var (.list .nat :: .index [n] :: context) ty),
      Safe (Urn.seatingSubst (context := .index [n] :: context) (.var (.tail .head)) boundVar)
        Set.univ := fun boundVar =>
          Safe.of_pure
            (Steps.seatingSubst_pure
              (firstOrder := FirstOrderContext.cons (FirstOrder.index [n]) environment) itemP
              boundVar)
            Set.univ
  have I0 := Steps.seatDrawMeaning (firstOrder := environment) n
  have I1 := I0.rename (Renaming.lift (Renaming.weaken (.index [n])))
    (FirstOrderContext.cons (.list .nat)
      (FirstOrderContext.cons (FirstOrder.index [n]) environment))
  have I2 := I1.subst
    (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
      (FirstOrderContext.cons (FirstOrder.index [n]) environment))
    (Urn.seatingSubst
      (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
    images
  exact I2

/-- The urn's draw is interpreted over first-order inputs. -/
theorem chooseReading :
    FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (chooseCode (n := n) (context := context)) :=
  (drawnReading environment).rename Laws.swap _

include environment in
/-- The statistic's proposal at a statistic. -/
theorem proposeCode_kernel
    (i : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (countsType cap) environment))
      (FirstOrder.index [cap + 1]) (proposeCode (n := n) (cap := cap) (context := context)))
    (r : Shape.Index [n]) (s : (Counts cap).denote base) (ρ : Env base context) :
    i.kernel (r, s, ρ) = laneDraw (cap + 1) fun slot =>
      (massValue (n := n) (cap := cap) (context := context)).eval base massValue_pure
        (slot, r, s, ρ) := by
  refine (code_reading massValues_pure i (r, s, ρ)).trans ?_
  exact congrArg (laneDraw (cap + 1)) (by simp only [phrase_eval])

theorem labelOf_pure : Pure (labelOf (n := n) (cap := cap) (context := context)) := rfl

theorem labelOf_eval (pure : Pure (labelOf (n := n) (cap := cap) (context := context)))
    (c : Shape.Index [cap + 1]) (r : Shape.Index [n]) (s : (Counts cap).denote base)
    (ρ : Env base context) :
    (labelOf (n := n) (cap := cap) (context := context)).eval base pure (c, r, s, ρ) =
      (c.1.val, ()) := by
  simp only [labelOf, phrase_eval, Var.get, labels_eval]

include environment in
/-- The embedded proposal at a statistic. -/
theorem embedded_kernel
    (i : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (countsType cap) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (.bind (left := .prob) (right := .prob)
        (proposeCode (n := n) (cap := cap) (context := context)) (.ret labelOf)))
    (r : Shape.Index [n]) (s : (Counts cap).denote base) (ρ : Env base context) :
    i.kernel (r, s, ρ) =
      (laneDraw (cap + 1) fun slot =>
          (massValue (n := n) (cap := cap) (context := context)).eval base massValue_pure
            (slot, r, s, ρ)).map
        _ (label_measurable (cap + 1)) := by
  refine (FirstOrderInterpretation.kernel_bind_ret (FirstOrder.index [cap + 1]) rfl i
      (FirstOrderInterpretation.ret rfl) (r, s, ρ) (fun _ => Space.discrete_measurable _)).trans
    ?_
  rw [proposeCode_kernel environment (i.source (a := FirstOrder.index [cap + 1])) r s ρ]
  exact Measure.map_congr_function _ _ _ (funext fun lane => labelOf_eval rfl lane r s ρ)

include observationsP environment in
/-- `propose_law` at a position: both draws label one law. -/
theorem draw_matches (statP : Pure (statValue (cap := cap) observations)) (r : Shape.Index [n])
    (x : Shape.Index [n] → Nat) (ρ : Env base context) (fitsAt : PathFits cap r.1.val x)
    (embedded : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (countsType cap) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (.bind (left := .prob) (right := .prob)
        (proposeCode (n := n) (cap := cap) (context := context)) (.ret labelOf)))
    (source : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (chooseCode (n := n) (context := context))) :
    embedded.kernel (r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ) =
      source.kernel (r, x, ρ) := by
  rw [embedded_kernel environment, chooseCode_kernel environment]
  have within := r.1.isLt
  have length := seatingAt_length (Nat.le_of_lt r.1.isLt) x
  have shortFits : (seatingAt r.1.val x).length ≤ n := by omega
  obtain ⟨scaleNonzero, top⟩ := seat_positive fitsAt.1 shortFits
  have tablesBound := fitsAt.1.tables_le_length
  refine labelled_draws_eq (K := tables (seatingAt r.1.val x)) (massOf (seatingAt r.1.val x)) _ _
    NNReal.one_ne_zero scaleNonzero ?_ (seat_read fitsAt.1 shortFits)
    (by have := fitsAt.2; omega)
    (by omega) (fun j beyond => massOf_beyond beyond) top _ _ (fun j => (j, ())) (fun _ => rfl)
    (fun _ => rfl) _ _
  intro lane
  exact (massValue_stat observationsP statP _ x lane r ρ).trans (NNReal.one_mul _).symm

include observationsP environment in
/-- The proposal lands on the open tables or the next one. -/
theorem propose_support (statP : Pure (statValue (cap := cap) observations)) (r : Shape.Index [n])
    (x : Shape.Index [n] → Nat) (ρ : Env base context) (fitsAt : PathFits cap r.1.val x)
    (i : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (countsType cap) environment))
      (FirstOrder.index [cap + 1]) (proposeCode (n := n) (cap := cap) (context := context))) :
    (i.kernel (r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ)).AE
      fun c => c.1.val ≤ tables (seatingAt r.1.val x) := by
  rw [proposeCode_kernel environment]
  have within := r.1.isLt
  have length := seatingAt_length (Nat.le_of_lt r.1.isLt) x
  obtain ⟨_, top⟩ := seat_positive (n := n) fitsAt.1 (by omega)
  have weightsEq : (fun slot : Shape.Index [cap + 1] =>
        (massValue (n := n) (cap := cap) (context := context)).eval base massValue_pure
          (slot, r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ)) =
      fun slot => massOf (seatingAt r.1.val x) slot.1.val := funext fun slot =>
    massValue_stat observationsP statP r.1.val x slot r ρ
  rw [weightsEq]
  have below : tables (seatingAt r.1.val x) < cap + 1 := by have := fitsAt.2; omega
  refine laneDraw_ae _ (laneTotal_positive _ below top) fun lane nonzero => ?_
  exact Nat.le_of_not_lt fun beyond => nonzero (massOf_beyond beyond)

/-! #### The weight -/

/-- A row's statistic grown by one item, when it sits there. -/
noncomputable def rowStat (prior variance : (space (.real .positive)).Carrier)
    (observation : Fin n → Carrier) (keys : Fin n → Nat) (key : Nat) (stat : Normal.Statistic.Stat)
    (item : Fin n) : Normal.Statistic.Stat :=
  if keys item = key then Normal.Statistic.grow prior variance stat (observation item) else stat

theorem foldAt_closed (prior variance : (space (.real .positive)).Carrier)
    (observation : Fin n → Carrier) (keys : Fin n → Nat) (key : Nat) (items : List (Fin n))
    (stat : Normal.Statistic.Stat) :
    Conjugate.foldAt variance observation keys key items
        (Normal.Statistic.closed prior variance stat) =
      Normal.Statistic.closed prior variance
        (items.foldl (rowStat prior variance observation keys key) stat) := by
  induction items generalizing stat with
  | nil => rfl
  | cons head items ih =>
      have step : Conjugate.updateAt variance (observation head) (keys head) key
            (Normal.Statistic.closed prior variance stat) =
          Normal.Statistic.closed prior variance
            (rowStat prior variance observation keys key stat head) := by
        unfold Conjugate.updateAt rowStat
        by_cases same : keys head = key
        · rw [ite_eq_left same, ite_eq_left same]
          exact Normal.Statistic.update_closed prior variance stat _
        · rw [ite_eq_right same, ite_eq_right same]
      show Conjugate.foldAt variance observation keys key items
          (Conjugate.updateAt variance (observation head) (keys head) key
            (Normal.Statistic.closed prior variance stat)) = _
      rw [step]
      exact ih _

theorem rowStat_foldl (prior variance : (space (.real .positive)).Carrier)
    (observation : Fin n → Carrier) (keys : Fin n → Nat) (key : Nat) (items : List (Fin n))
    (stat : Normal.Statistic.Stat) :
    (items.foldl (rowStat prior variance observation keys key) stat).1 =
        stat.1 + (rowOf observation keys key items).1 ∧
      (items.foldl (rowStat prior variance observation keys key) stat).2.1 =
        add stat.2.1 (rowOf observation keys key items).2 := by
  induction items generalizing stat with
  | nil =>
      refine ⟨rfl, ?_⟩
      show stat.2.1 = add stat.2.1 zero
      real_grind
  | cons head items ih =>
      obtain ⟨counts, sums⟩ := ih (rowStat prior variance observation keys key stat head)
      simp only [List.foldl_cons]
      rw [counts, sums]
      by_cases same : keys head = key
      · have grown : rowStat prior variance observation keys key stat head =
            Normal.Statistic.grow prior variance stat (observation head) := ite_eq_left same
        have row : rowOf observation keys key (head :: items) =
            ((rowOf observation keys key items).1 + 1,
              add (rowOf observation keys key items).2 (observation head)) := ite_eq_left same
        rw [grown, row]
        refine ⟨?_, ?_⟩
        · show stat.1 + 1 + _ = stat.1 + (_ + 1)
          omega
        · show add (add stat.2.1 (observation head)) _ = add stat.2.1 (add _ (observation head))
          real_grind
      · have kept : rowStat prior variance observation keys key stat head = stat :=
          ite_eq_right same
        have row : rowOf observation keys key (head :: items) = rowOf observation keys key items :=
          ite_eq_right same
        rw [kept, row]
        exact ⟨rfl, rfl⟩

/-- The conjugate evidence of a gated fold of `update`s is the statistic's predictive. -/
theorem evidence_rowOf (prior variance : (space (.real .positive)).Carrier)
    (observation : Fin n → Carrier) (keys : Fin n → Nat) (key : Nat) (items : List (Fin n))
    (evidence : NNReal) (y : Carrier) :
    Normal.Conjugate.evidence (Normal.Statistic.problem
        (Conjugate.foldAt variance observation keys key items
          ((⟨zero, trivial⟩, prior), evidence)).1
        variance y) =
      Normal.Statistic.predictive prior variance (rowOf observation keys key items).1
        (rowOf observation keys key items).2 y := by
  have start : (((⟨zero, trivial⟩, prior), evidence) : (space Normal.Statistic.State).Carrier) =
      Normal.Statistic.closed prior variance (0, zero, evidence) :=
    Prod.ext (congrArg Prod.fst (Normal.Statistic.closed_empty prior variance)).symm rfl
  rw [start, foldAt_closed]
  obtain ⟨counts, sums⟩ := rowStat_foldl prior variance observation keys key items (0, zero, evidence)
  have countsEq : (items.foldl (rowStat prior variance observation keys key)
        (0, zero, evidence)).1 = (rowOf observation keys key items).1 :=
    counts.trans (Nat.zero_add _)
  have sumsEq : (items.foldl (rowStat prior variance observation keys key)
        (0, zero, evidence)).2.1 = (rowOf observation keys key items).2 := by
    rw [sums]
    show add zero _ = _
    real_grind
  rw [← countsEq, ← sumsEq]
  rfl

include priorP likelihoodP observationsP in
theorem predictiveBody_pure {item : Val (Assignment n :: context) (.index [n])}
    (itemP : Pure item) :
    Pure (Filter.predictive priorVariance likelihoodVariance observations item) := by
  have itemWeakP : Pure (item.weaken .nat) := (Phrase.admitted_rename _ _).trans itemP
  have selectedP : Pure ((((earlierItems (n := n) (m := n)).call
      (.base Substitution.empty)).app (itemCoordinates n)).app (item.weaken .nat)) :=
    earlierItems_call_pure (n := n) (item := item.weaken .nat) itemWeakP
  have stateP :=
    Conjugate.stateAfter_pure likelihoodP observationsP selectedP (Conjugate.priorState_pure priorP)
  have stepP := Conjugate.step_pure likelihoodP observationsP
  simp [Core.Pure, Filter.predictive, Phrase.admitted, Ty.total, State, stateP, stepP, itemWeakP,
    itemP]

include environment in
/-- The source's predictive at an assignment, as the statistic's predictive at
the row of the item's key among the items before it. -/
theorem predictive_eval {item : Val (Assignment n :: context) (.index [n])} (itemP : Pure item)
    (pure : Pure (Filter.predictive priorVariance likelihoodVariance observations item))
    (keys : Shape.Index [n] → Nat) (ρ : Env base context) :
    (Filter.predictive priorVariance likelihoodVariance observations item).eval base pure
        (keys, ρ) =
      Normal.Statistic.predictive (priorVariance.eval base priorP ρ)
        (likelihoodVariance.eval base likelihoodP ρ)
        (rowOf (fun c => (observations.eval base observationsP ρ (c, ())).val)
          (fun c => keys (c, ())) (keys ((item.eval base itemP (keys, ρ)).1, ()))
          ((List.finRange n).take (item.eval base itemP (keys, ρ)).1.val)).1
        (rowOf (fun c => (observations.eval base observationsP ρ (c, ())).val)
          (fun c => keys (c, ())) (keys ((item.eval base itemP (keys, ρ)).1, ()))
          ((List.finRange n).take (item.eval base itemP (keys, ρ)).1.val)).2
        (observations.eval base observationsP ρ ((item.eval base itemP (keys, ρ)).1, ())).val := by
  let assignmentType : FirstOrder (Assignment n) := FirstOrder.tensor [n] FirstOrder.nat
  let outer := ofAtomicEnvironmentHom environment ρ
  let assignment := ofAtomic assignmentType keys
  let envC := FirstOrderContext.cons assignmentType environment
  have priorS : Safe priorVariance Set.univ := Safe.of_pure priorP Set.univ
  have likelihoodS : Safe likelihoodVariance Set.univ := Safe.of_pure likelihoodP Set.univ
  have observationsS : Safe observations Set.univ := Safe.of_pure observationsP Set.univ
  have itemS : Safe item Set.univ := Safe.of_pure itemP Set.univ
  have safe := Safe.of_pure pure Set.univ
  have stateP : Pure (Conjugate.priorState (n := n) priorVariance) :=
    Conjugate.priorState_pure priorP
  have meaningEq : meaning (Filter.predictive priorVariance likelihoodVariance observations item)
        safe (assignment, outer) =
      (Filter.predictive priorVariance likelihoodVariance observations item).eval base pure
        (keys, ρ) := toAtomic_meaning_ofAtomic envC (FirstOrder.real .nonneg) _ pure safe (keys, ρ)
  have likelihoodEq : meaning likelihoodVariance likelihoodS outer =
      likelihoodVariance.eval base likelihoodP ρ :=
    toAtomic_meaning_ofAtomic environment (FirstOrder.real .positive) _ likelihoodP likelihoodS ρ
  have observationsEq : (fun c => (meaning observations observationsS outer (c, ())).val) =
      fun c => (observations.eval base observationsP ρ (c, ())).val := funext fun c =>
    congrArg Subtype.val
      (congrFun
        (toAtomic_meaning_ofAtomic environment (FirstOrder.tensor [n] (FirstOrder.real .all)) _
          observationsP observationsS ρ)
        (c, ()))
  have itemEq : meaning item itemS (assignment, outer) = item.eval base itemP (keys, ρ) :=
    toAtomic_meaning_ofAtomic envC (FirstOrder.index [n]) _ itemP itemS (keys, ρ)
  have stateEq : meaning (Conjugate.priorState (n := n) priorVariance)
        (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
        ((0 : Nat), (assignment, outer)) =
      (Conjugate.priorState (n := n) priorVariance).eval base stateP ((0 : Nat), keys, ρ) :=
    toAtomic_meaning_ofAtomic (FirstOrderContext.cons FirstOrder.nat envC)
      (FirstOrder.product (FirstOrder.product (FirstOrder.real .all) (FirstOrder.real .positive))
        (FirstOrder.real .nonneg))
      _ stateP (Conjugate.priorState_safe (n := n) (priorVariance := priorVariance) priorS)
      ((0 : Nat), keys, ρ)
  have stateFst : ((Conjugate.priorState (n := n) priorVariance).eval base stateP
        ((0 : Nat), keys, ρ)).1 = (⟨zero, trivial⟩, priorVariance.eval base priorP ρ) := by
    have beneath : Renaming.eval base
          (Conjugate.beneathValue (n := n) (context := context) (head := .nat))
          ((0 : Nat), keys, ρ) = ρ := by
      apply Env.ext
      intro ty boundVar
      simp only [Renaming.eval, Var.get_tabulate, Conjugate.beneathValue, Var.get]
    simp only [Conjugate.priorState, phrase_eval, Phrase.eval_rename, JDen.comap, beneath]
    exact Prod.ext (Subtype.ext ofRat_zero) rfl
  obtain ⟨evidence, stateValue⟩ : ∃ evidence, (Conjugate.priorState (n := n) priorVariance).eval base stateP ((0 : Nat), keys, ρ) =
      ((⟨zero, trivial⟩, priorVariance.eval base priorP ρ), evidence) :=
    ⟨_, Prod.ext stateFst rfl⟩
  have applied := Filter.predictive_apply (priorS := priorS) (likelihoodS := likelihoodS)
    (observationsS := observationsS) itemS safe assignment outer
  rw [meaningEq, likelihoodEq, observationsEq, stateEq, stateValue, itemEq] at applied
  apply ENNReal.finite_injective
  refine applied.trans ?_
  unfold Conjugate.stepWeight
  exact congrArg ENNReal.finite (evidence_rowOf _ _ _ _ _ _ evidence _)

theorem writeValue_pure : Pure (writeValue (n := n) (context := context)) := by
  have itemP : Pure
      (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])) := rfl
  exact (Phrase.admitted_rename _ _).trans (Steps.seated_pure itemP)

/-- The row, weakened past the label. -/
theorem weakenedRow_eval
    (pure : Pure (Phrase.weaken Label
      (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n]))))
    (l : (Label).denote base) (x : Shape.Index [n] → Nat) (r : Shape.Index [n])
    (ρ : Env base context) :
    (Phrase.weaken Label
          (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n]))).eval
        base pure (l, x, r, ρ) = r :=
  (Phrase.weaken_read pure l (x, r, ρ)).trans (by simp only [phrase_eval, Var.get])

/-- The seat written at a row reads the row past the label. -/
theorem seatedAtRow_eval
    (pure : Pure (Urn.seated (context := .index [n] :: context)
      (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n]))))
    (l : (Label).denote base) (r : Shape.Index [n]) (x : Shape.Index [n] → Nat)
    (ρ : Env base context) :
    (Urn.seated (context := .index [n] :: context)
          (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
            (.index [n]))).eval
        base pure (l, x, r, ρ) = writtenAt x r l.1 := by
  have seatAtP : Pure (seatAt (n := n)) := by rfl
  have seatEval := Measurable.Substitution.eval_subst_pure seatAtP
    (Assignment.base (@Substitution.empty (Label :: Assignment n :: .index [n] :: context))).substitution
    (fun boundVar => nomatch boundVar) rfl (l, x, r, ρ)
  simp only [phrase_eval, Var.get]
  rw [weakenedRow_eval]
  refine (congrFun (congrFun (congrFun seatEval x) r) l.1).trans ?_
  funext index
  exact seatAt_eval _ x r l.1 index

/-- The source's write. -/
theorem writeValue_eval (pure : Pure (writeValue (n := n) (context := context)))
    (l : (Label).denote base) (r : Shape.Index [n]) (x : Shape.Index [n] → Nat)
    (ρ : Env base context) :
    (writeValue (n := n) (context := context)).eval base pure (l, r, x, ρ) = writtenAt x r l.1 := by
  have lifted : Renaming.eval base
        (Renaming.lift
          (Laws.swap (context := context) (first := .index [n]) (second := Assignment n)))
        ((l, r, x, ρ) : Env base (Label :: .index [n] :: Assignment n :: context)) =
      (l, x, r, ρ) := by
    apply Env.ext
    intro ty boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        cases boundVar with
        | head => rfl
        | tail boundVar =>
            cases boundVar with
            | head => rfl
            | tail boundVar => rfl
  refine (congrFun
      (Phrase.eval_rename base
        (Urn.seated (context := .index [n] :: context)
          (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context) (.index [n])))
        (Renaming.lift Laws.swap) pure)
      (l, r, x, ρ)).trans
    ?_
  simp only [JDen.comap, lifted]
  exact seatedAtRow_eval _ l r x ρ

include environment in
theorem writtenSite_pure :
    ∀ {ty : Ty} (boundVar : Var (Assignment n :: .index [n] :: context) ty),
      Pure (writtenSite (n := n) (context := context) boundVar)
  | _, .head => writeValue_pure
  | _, .tail .head => rfl
  | _, .tail (.tail boundVar) => (environment.lookup boundVar).total

/-- The predictive's site at a label: the written path, the row, the outer context. -/
theorem writtenSite_eval
    (pure : ∀ {ty : Ty} (boundVar : Var (Assignment n :: .index [n] :: context) ty),
      Pure (writtenSite (n := n) (context := context) boundVar))
    (l : (Label).denote base) (r : Shape.Index [n]) (x : Shape.Index [n] → Nat)
    (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base writtenSite pure (l, r, x, ρ) =
      (writtenAt x r l.1, r, ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => exact writeValue_eval _ l r x ρ
  | tail boundVar =>
      cases boundVar with
      | head =>
          show Phrase.eval base (Phrase.var (.tail .head)) _ _ = _
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          show Phrase.eval base (Phrase.var (.tail (.tail (.tail boundVar)))) _ _ = _
          simp only [phrase_eval, Var.get]

/-- Skipping the previous path reads the new one over the row. -/
theorem skipPrevious_eval (a x : Shape.Index [n] → Nat) (r : Shape.Index [n])
    (ρ : Env base context) :
    Renaming.eval base (Filter.skipPrevious (n := n) (context := .index [n] :: context))
        ((a, x, r, ρ) : Env base (Assignment n :: Assignment n :: .index [n] :: context)) =
      (a, r, ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar => rfl

include priorP likelihoodP observationsP environment in
theorem weightValue_pure : Pure (weightValue priorVariance likelihoodVariance observations) :=
  Measurable.Substitution.subst_pure
    (predictiveBody_pure ((Phrase.admitted_rename _ _).trans priorP)
      ((Phrase.admitted_rename _ _).trans likelihoodP)
      ((Phrase.admitted_rename _ _).trans observationsP) rfl)
    _ (writtenSite_pure environment)

include priorP likelihoodP observationsP environment in
/-- The source's weight at a choice, as the statistic's predictive before the
row is written. -/
theorem weightValue_eval (pure : Pure (weightValue priorVariance likelihoodVariance observations))
    (l : (Label).denote base) (r : Shape.Index [n]) (x : Shape.Index [n] → Nat)
    (ρ : Env base context) :
    (weightValue priorVariance likelihoodVariance observations).eval base pure (l, r, x, ρ) =
      Normal.Statistic.predictive (priorVariance.eval base priorP ρ)
        (likelihoodVariance.eval base likelihoodP ρ)
        (rowOf (fun c => (observations.eval base observationsP ρ (c, ())).val) (fun c => x (c, ()))
          l.1 ((List.finRange n).take r.1.val)).1
        (rowOf (fun c => (observations.eval base observationsP ρ (c, ())).val) (fun c => x (c, ()))
          l.1 ((List.finRange n).take r.1.val)).2
        (observations.eval base observationsP ρ r).val := by
  have priorWeak : Pure (priorVariance.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans priorP
  have likelihoodWeak : Pure (likelihoodVariance.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans likelihoodP
  have observationsWeak : Pure (observations.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans observationsP
  have bodyP := predictiveBody_pure
    (item := (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])))
    priorWeak likelihoodWeak observationsWeak rfl
  unfold weightValue at pure ⊢
  rw [Measurable.Substitution.eval_subst_pure bodyP _ (writtenSite_pure environment),
    writtenSite_eval]
  rw [predictive_eval priorWeak likelihoodWeak observationsWeak
      (FirstOrderContext.cons (FirstOrder.index [n]) environment) rfl bodyP]
  have itemEval :
      ((.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n]))).eval base
            rfl (writtenAt x r l.1, r, ρ) = r := by simp only [phrase_eval, Var.get]
  have observed : (fun c =>
        ((observations.weaken (.index [n])).eval base observationsWeak (r, ρ) (c, ())).val) =
      fun c => (observations.eval base observationsP ρ (c, ())).val := funext fun c =>
    congrArg Subtype.val (congrFun (Phrase.weaken_eval observationsP observationsWeak r ρ) (c, ()))
  have moved := rowOf_congr (fun c => (observations.eval base observationsP ρ (c, ())).val)
    (keys := fun c => writtenAt x r l.1 (c, ())) (moved := fun c => x (c, ())) l.1
    ((List.finRange n).take r.1.val) (fun item member =>
      written_before x r l.1 item (Probability.Discrete.List.lt_of_mem_take_finRange member))
  rw [itemEval, Phrase.weaken_eval priorP priorWeak r ρ,
      Phrase.weaken_eval likelihoodP likelihoodWeak r ρ, observed, written_at x r l.1, moved,
      Phrase.weaken_eval observationsP observationsWeak r ρ] <;> rfl

include priorP likelihoodP observationsP in
theorem predictiveSite_pure :
    ∀ {ty : Ty}
      (boundVar : Var [(.real .all), (.real .all), .nat, (.real .positive), (.real .positive)] ty),
      Pure (predictiveSite (n := n) (cap := cap) priorVariance likelihoodVariance observations
        boundVar)
  | _, .head => by
      simp [Core.Pure, predictiveSite, Phrase.admitted, Phrase.admitted_rename, Ty.total,
        observationsP]
  | _, .tail .head => rfl
  | _, .tail (.tail .head) => rfl
  | _, .tail (.tail (.tail .head)) => (Phrase.admitted_rename _ _).trans likelihoodP
  | _, .tail (.tail (.tail (.tail .head))) => (Phrase.admitted_rename _ _).trans priorP

include priorP likelihoodP observationsP in
/-- The predictive's arguments at a choice. -/
theorem predictiveSite_eval (c : Shape.Index [cap + 1]) (r : Shape.Index [n])
    (s : (Counts cap).denote base) (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base
        (predictiveSite (n := n) (cap := cap) priorVariance likelihoodVariance observations)
        (predictiveSite_pure priorP likelihoodP observationsP) (c, r, s, ρ) =
      (observations.eval base observationsP ρ r, (s.2 c).2, (s.2 c).1,
        likelihoodVariance.eval base likelihoodP ρ, priorVariance.eval base priorP ρ, ()) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      refine Eq.trans
        (Phrase.eval_read
          (right := .tensorIndex (observations.rename (Renaming.shift [_, _, _]))
            (.var (.tail .head)))
          rfl _ _)
        ?_
      simp only [phrase_eval, Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval,
        Renaming.shift_cons, Renaming.shift_nil, Env.tabulate_get]
  | tail boundVar =>
      cases boundVar with
      | head =>
          refine Eq.trans
            (Phrase.eval_read
              (right := .projectSecond
                (.tensorIndex (.projectSecond (.var (.tail (.tail .head)))) (.var .head)))
              rfl _ _)
            ?_
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          cases boundVar with
          | head =>
              refine Eq.trans
                (Phrase.eval_read
                  (right := .projectFirst
                    (.tensorIndex (.projectSecond (.var (.tail (.tail .head)))) (.var .head)))
                  rfl _ _)
                ?_
              simp only [phrase_eval, Var.get]
          | tail boundVar =>
              cases boundVar with
              | head =>
                  refine Eq.trans
                    (Phrase.eval_read
                      (right := likelihoodVariance.rename (Renaming.shift [_, _, _])) rfl _ _)
                    ?_
                  simp only [Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval,
                    Renaming.shift_cons, Renaming.shift_nil, Env.tabulate_get]
              | tail boundVar =>
                  cases boundVar with
                  | head =>
                      refine Eq.trans
                        (Phrase.eval_read (right := priorVariance.rename (Renaming.shift [_, _, _]))
                          rfl _ _)
                        ?_
                      simp only [Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval,
                        Renaming.shift_cons, Renaming.shift_nil, Env.tabulate_get]
                  | tail boundVar => nomatch boundVar

include priorP likelihoodP observationsP in
theorem weightTerm_pure :
    Pure (weightTerm (cap := cap) priorVariance likelihoodVariance observations) := by
  have inner : Pure (Normal.Statistic.predictiveCode.subst
    (predictiveSite (n := n) (cap := cap) priorVariance likelihoodVariance observations)) :=
    Measurable.Substitution.subst_pure rfl _ (predictiveSite_pure priorP likelihoodP observationsP)
  simpa [Core.Pure, weightTerm, Phrase.admitted] using inner

include priorP likelihoodP observationsP in
/-- The statistic's weight at a choice. -/
theorem weightTerm_eval
    (pure : Pure (weightTerm (cap := cap) priorVariance likelihoodVariance observations))
    (c : Shape.Index [cap + 1]) (r : Shape.Index [n]) (s : (Counts cap).denote base)
    (ρ : Env base context) :
    (weightTerm (cap := cap) priorVariance likelihoodVariance observations).eval base pure
        (c, r, s, ρ) =
      Normal.Statistic.predictive (priorVariance.eval base priorP ρ)
        (likelihoodVariance.eval base likelihoodP ρ) (s.2 c).1 (s.2 c).2.val
        (observations.eval base observationsP ρ r).val := by
  simp only [weightTerm, phrase_eval]
  rw [Measurable.Substitution.eval_subst_pure (value := Normal.Statistic.predictiveCode) rfl _
      (predictiveSite_pure priorP likelihoodP observationsP)]
  rw [predictiveSite_eval priorP likelihoodP observationsP]
  exact Normal.Statistic.predictiveCode_eval _ _ _ _ _ _

/-! #### The update -/

include observationsP in
theorem growSite_pure :
    ∀ {ty : Ty} (boundVar : Var [(.real .all), (.real .all), .nat] ty),
      Pure (growSite (n := n) (cap := cap) observations boundVar)
  | _, .head => by
      simp [Core.Pure, growSite, Phrase.admitted, Phrase.admitted_rename, Ty.total, observationsP]
  | _, .tail .head => rfl
  | _, .tail (.tail .head) => rfl

include observationsP in
theorem updateValue_pure : Pure (updateValue (cap := cap) observations) := by
  have growP : Pure
      (Normal.Statistic.growCode.subst (growSite (n := n) (cap := cap) observations)) :=
    Measurable.Substitution.subst_pure rfl _ (growSite_pure observationsP)
  simp [Core.Pure, updateValue, labels, Phrase.admitted, Ty.total, growP]

include observationsP in
/-- The growth's arguments at a slot. -/
theorem growSite_eval (slot c : Shape.Index [cap + 1]) (r : Shape.Index [n])
    (s : (Counts cap).denote base) (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (growSite (n := n) (cap := cap) observations)
        (growSite_pure observationsP) (slot, c, r, s, ρ) =
      (observations.eval base observationsP ρ r, (s.2 slot).2, (s.2 slot).1, ()) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      refine Eq.trans
        (Phrase.eval_read
          (right := .tensorIndex (observations.rename (Renaming.shift [_, _, _, _]))
            (.var (.tail (.tail .head))))
          rfl _ _)
        ?_
      simp only [phrase_eval, Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval,
        Renaming.shift_cons, Renaming.shift_nil, Env.tabulate_get]
  | tail boundVar =>
      cases boundVar with
      | head =>
          refine Eq.trans
            (Phrase.eval_read
              (right := .projectSecond
                (.tensorIndex (.projectSecond (.var (.tail (.tail (.tail .head))))) (.var .head)))
              rfl _ _)
            ?_
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          cases boundVar with
          | head =>
              refine Eq.trans
                (Phrase.eval_read
                  (right := .projectFirst (.tensorIndex
                    (.projectSecond (.var (.tail (.tail (.tail .head))))) (.var .head)))
                  rfl _ _)
                ?_
              simp only [phrase_eval, Var.get]
          | tail boundVar => nomatch boundVar

include observationsP in
/-- The statistic's update at a choice. -/
theorem updateValue_eval (pure : Pure (updateValue (cap := cap) observations))
    (c : Shape.Index [cap + 1]) (r : Shape.Index [n])
    (s : Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) (ρ : Env base context) :
    (updateValue (cap := cap) observations).eval base pure (c, r, s, ρ) =
      ((if c.1.val < s.1 then s.1
        else if s.1 < cap then s.1 + 1
        else s.1,
        fun slot =>
          if slot.1.val = c.1.val then
            liftRow ((s.2 slot).1 + 1,
              add (s.2 slot).2.val (observations.eval base observationsP ρ r).val)
          else s.2 slot) : Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) := by
  simp only [updateValue, phrase_eval, Var.get, labels_eval, blt_decide, beq_decide, literal_nat]
  show @Eq ((Counts cap).denote base) _ _
  refine Prod.ext ?_ (funext fun slot => ?_)
  · by_cases below : c.1.val < s.1 <;>
      by_cases room : s.1 < cap <;>
      simp only [below, room, decide_true, decide_false, ↓reduceIte] <;>
      rfl
  · by_cases same : slot.1.val = c.1.val
    · simp only [same, decide_true, ↓reduceIte]
      have growP : Pure Normal.Statistic.growCode := rfl
      rw [Measurable.Substitution.eval_subst_pure growP _ (growSite_pure observationsP),
        growSite_eval observationsP slot c r s ρ]
      simp only [Normal.Statistic.growCode, phrase_eval, Var.get]
      rfl
    · simp only [same, decide_false, ↓reduceIte]

include observationsP in
/-- `update_law` at a position: a fitting choice moves the statistic to the written path's. -/
theorem update_matches (statP : Pure (statValue (cap := cap) observations))
    (updateP : Pure (updateValue (cap := cap) observations)) (c : Shape.Index [cap + 1])
    (r : Shape.Index [n]) (x : Shape.Index [n] → Nat) (ρ : Env base context)
    (supported : c.1.val ≤ tables (seatingAt r.1.val x)) (room : c.1.val < cap) :
    (updateValue (cap := cap) observations).eval base updateP
        (c, r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ) =
      (statValue (cap := cap) observations).eval base statP
        (r.1.val + 1, writtenAt x r c.1.val, ρ) := by
  rw [statValue_eval observationsP, statValue_eval observationsP]
  refine (updateValue_eval observationsP updateP c r _ ρ).trans ?_
  rw [written_seating, tables_snoc]
  show @Eq ((Counts cap).denote base) _ _
  refine Prod.ext ?_ (funext fun slot => ?_)
  · show (if c.1.val < tables (seatingAt r.1.val x) then tables (seatingAt r.1.val x)
      else if tables (seatingAt r.1.val x) < cap then tables (seatingAt r.1.val x) + 1
      else tables (seatingAt r.1.val x)) = max (tables (seatingAt r.1.val x)) (c.1.val + 1)
    by_cases below : c.1.val < tables (seatingAt r.1.val x)
    · rw [ite_eq_left below]
      omega
    · have open_ : tables (seatingAt r.1.val x) < cap := by omega
      rw [ite_eq_right below, ite_eq_left open_]
      omega
  · have split := take_finRange_succ r.1.isLt
    have moved := rowOf_congr
      (fun coordinate => (observations.eval base observationsP ρ (coordinate, ())).val)
      (keys := fun item => writtenAt x r c.1.val (item, ())) (moved := fun item => x (item, ()))
      slot.1.val ((List.finRange n).take r.1.val) (fun item member =>
        written_before x r c.1.val item (Probability.Discrete.List.lt_of_mem_take_finRange member))
    show (if slot.1.val = c.1.val then
        liftRow
          ((rowOf (fun coordinate => (observations.eval base observationsP ρ (coordinate, ())).val)
                (fun item => x (item, ())) slot.1.val ((List.finRange n).take r.1.val)).1 + 1,
            add
              (rowOf
                (fun coordinate => (observations.eval base observationsP ρ (coordinate, ())).val)
                (fun item => x (item, ())) slot.1.val ((List.finRange n).take r.1.val)).2
              (observations.eval base observationsP ρ r).val)
      else
        liftRow (rowOf
          (fun coordinate => (observations.eval base observationsP ρ (coordinate, ())).val)
          (fun item => x (item, ())) slot.1.val ((List.finRange n).take r.1.val))) =
      liftRow (rowOf
        (fun coordinate => (observations.eval base observationsP ρ (coordinate, ())).val)
        (fun item => writtenAt x r c.1.val (item, ())) slot.1.val
        ((List.finRange n).take (r.1.val + 1)))
    rw [split, rowOf_append, moved]
    unfold rowGrow
    have key : writtenAt x r c.1.val (r.1, ()) = c.1.val := written_at x r c.1.val
    by_cases same : slot.1.val = c.1.val
    · have keyEq : writtenAt x r c.1.val (r.1, ()) = slot.1.val := key.trans same.symm
      rw [ite_eq_left same]
      exact congrArg liftRow (ite_eq_left keyEq).symm
    · have notKey : writtenAt x r c.1.val (r.1, ()) ≠ slot.1.val := fun equal =>
        same (equal.symm.trans key)
      rw [ite_eq_right same]
      exact congrArg liftRow (ite_eq_right notKey).symm

theorem fitsValue_eval (pure : Pure (fitsValue (n := n) (cap := cap) (context := context)))
    (l : Nat × Unit) (r : Shape.Index [n]) (s : (Counts cap).denote base) (ρ : Env base context) :
    (fitsValue (n := n) (cap := cap) (context := context)).eval base pure (l, r, s, ρ) =
      decide (l.1 < cap) := by
  simp only [fitsValue, phrase_eval, Var.get, blt_decide, literal_nat]

/-! #### The start and the cursor -/

theorem cursorValue_eval (pure : Pure (cursorValue (n := n) (context := context)))
    (r : Shape.Index [n]) (ρ : Env base context) :
    (cursorValue (n := n) (context := context)).eval base pure (r, ρ) = r.1.val := by
  simp only [cursorValue, phrase_eval, Var.get, labels_eval]

include observationsP in
theorem start_matches (startP : Pure (startValue (cap := cap) (context := context)))
    (initialP : Pure (.tabulate (.nat 0) : Val context (Assignment n)))
    (statP : Pure (statValue (cap := cap) observations)) (ρ : Env base context) :
    (startValue (cap := cap) (context := context)).eval base startP ρ =
      (statValue (cap := cap) observations).eval base statP
        ((0 : Nat), (.tabulate (.nat 0) : Val context (Assignment n)).eval base initialP ρ, ρ) := by
  rw [statValue_eval observationsP, seatingAt_zero]
  simp only [startValue, phrase_eval]
  show @Eq ((Counts cap).denote base) _ _
  refine Prod.ext rfl (funext fun slot => Prod.ext ?_ ?_)
  · rfl
  · exact Subtype.ext ofRat_zero

/-! #### A choice's label -/

include priorP likelihoodP observationsP environment in
/-- `weight_law` at a position. -/
theorem weight_matches
    (weightTP : Pure (weightTerm (cap := cap) priorVariance likelihoodVariance observations))
    (weightP : Pure (weightValue priorVariance likelihoodVariance observations))
    (statP : Pure (statValue (cap := cap) observations)) (c : Shape.Index [cap + 1])
    (r : Shape.Index [n]) (x : Shape.Index [n] → Nat) (ρ : Env base context) :
    (weightTerm (cap := cap) priorVariance likelihoodVariance observations).eval base weightTP
        (c, r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ) =
      (weightValue priorVariance likelihoodVariance observations).eval base weightP
        ((labelOf (n := n) (cap := cap) (context := context)).eval base labelOf_pure
            (c, r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ),
          r, x, ρ) := by
  rw [labelOf_eval, weightTerm_eval priorP likelihoodP observationsP,
      weightValue_eval priorP likelihoodP observationsP environment,
      statValue_eval observationsP] <;> rfl

/-- A choice that fits is below the capacity. -/
theorem fits_room (fitsP : Pure (fitsValue (n := n) (cap := cap) (context := context)))
    (c : Shape.Index [cap + 1]) (r : Shape.Index [n]) (s : (Counts cap).denote base)
    (ρ : Env base context)
    (holds : (fitsValue (n := n) (cap := cap) (context := context)).eval base fitsP
        ((labelOf (n := n) (cap := cap) (context := context)).eval base labelOf_pure (c, r, s, ρ),
          r, s, ρ) = true) : c.1.val < cap := by
  rw [labelOf_eval labelOf_pure c r s ρ] at holds
  exact of_decide_eq_true ((fitsValue_eval fitsP (c.1.val, ()) r s ρ).symm.trans holds)

/-- A choice's write. -/
theorem write_label (pure : Pure (writeValue (n := n) (context := context)))
    (c : Shape.Index [cap + 1]) (r : Shape.Index [n]) (s : (Counts cap).denote base)
    (x : Shape.Index [n] → Nat) (ρ : Env base context) :
    (writeValue (n := n) (context := context)).eval base pure
        ((labelOf (n := n) (cap := cap) (context := context)).eval base labelOf_pure (c, r, s, ρ),
          r, x, ρ) = writtenAt x r c.1.val := by
  rw [labelOf_eval labelOf_pure c r s ρ]
  exact writeValue_eval pure (c.1.val, ()) r x ρ

end Laws

/-! ### The premises -/

section Premises

open Probability Probability.Measure

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (observationsP : Pure observations)
  (environment : FirstOrderContext context) (rows : Val context (.list (.index [n])))
  (rowsP : Pure rows)

/-- The count-carrying filter's premises over a list of rows in order. `ordered`
is a limit of this instance: a list that repeats a row demands two cursors of it,
and has no answer here. -/
noncomputable def witness
    (ordered : ∀ ρ visited r rest,
      Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = visited ++ r :: rest →
        r.1.val = visited.length) :
    Witness (source priorVariance likelihoodVariance observations)
      (terms (cap := cap) priorVariance likelihoodVariance observations) rows rowsP environment
      (FirstOrder.index [n]) (FirstOrder.tensor [n] FirstOrder.nat) (countsType cap)
      (FirstOrder.index [cap + 1]) (FirstOrder.product FirstOrder.nat FirstOrder.unit) where
  Reach ρ rest x := PathFits cap
    ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length - rest.length) x
  initialP := rfl
  weightP := weightValue_pure priorP likelihoodP observationsP environment
  writeP := writeValue_pure
  cursorP := rfl
  statP := statValue_pure observationsP
  startP := rfl
  embedP := rfl
  weightTP := weightTerm_pure priorP likelihoodP observationsP
  updateP := updateValue_pure observationsP
  fitsP := rfl
  statM := valueMeasurable _ _ _ _
  chooseI := chooseReading environment
  proposeI := Categorical.Call.callInterpretation (cap + 1)
    ⟨massValues_pure, valueMeasurable _ _ _ _⟩
  embeddedI :=
    (Categorical.Call.callInterpretation (cap + 1) ⟨massValues_pure, valueMeasurable _ _ _ _⟩).bind
      (FirstOrderInterpretation.ret rfl)
  cursor_law ρ visited r rest rowsEq := (cursorValue_eval rfl r ρ).trans
    (ordered ρ visited r rest rowsEq)
  propose_law ρ visited r rest x rowsEq reach := by
    have counted := ordered ρ visited r rest rowsEq
    have fitsAt : PathFits cap r.1.val x := pathFits_at rowsEq counted reach
    rw [← counted]
    exact draw_matches observationsP environment _ r x ρ fitsAt _ _
  weight_law ρ visited r rest x rowsEq reach := by
    have counted := ordered ρ visited r rest rowsEq
    rw [← counted]
    exact Measure.ae_of_forall fun c =>
      weight_matches priorP likelihoodP observationsP environment _ _ _ c r x ρ
  update_law ρ visited r rest x rowsEq reach := by
    have counted := ordered ρ visited r rest rowsEq
    have fitsAt : PathFits cap r.1.val x := pathFits_at rowsEq counted reach
    rw [← counted]
    refine (propose_support observationsP environment (statValue_pure observationsP) r x ρ fitsAt
        _).mono
      fun c below => ?_
    intro s l fitsTrue
    have room := fits_room _ c r _ ρ fitsTrue
    refine (update_matches observationsP (statValue_pure observationsP) _ c r x ρ below room).trans
      ?_
    exact congrArg
      (fun path : Shape.Index [n] → Nat =>
        (statValue (cap := cap) observations).eval base (statValue_pure observationsP)
          (r.1.val + 1, path, ρ))
      (write_label writeValue_pure c r _ x ρ).symm
  start_law ρ := start_matches observationsP _ _ _ ρ
  reach_initial ρ := by
    show PathFits cap
      ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length -
        (Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length)
      _
    rw [Nat.sub_self]
    exact pathFits_zero _
  reach_step ρ visited r rest x rowsEq reach := by
    have counted := ordered ρ visited r rest rowsEq
    have fitsAt : PathFits cap r.1.val x := pathFits_at rowsEq counted reach
    rw [← counted]
    refine (propose_support observationsP environment (statValue_pure observationsP) r x ρ fitsAt
        _).mono
      fun c below => ?_
    intro s l fitsTrue
    have room := fits_room _ c r _ ρ fitsTrue
    show PathFits cap
      ((Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ)).length - rest.length)
      _
    rw [position_after rowsEq, ← counted]
    exact (congrArg (PathFits cap (r.1.val + 1)) (write_label writeValue_pure c r _ x ρ)).mpr
      (pathFits_written fitsAt below room)

/-- The schema's coordinates are in order: each sits at its own position. -/
theorem itemCoordinates_ordered {ρ : Env base context} {visited : List (Shape.Index [n])}
    {r : Shape.Index [n]} {rest : List (Shape.Index [n])}
    (rowsEq : Surface.Derived.ListLaw.denoteDecode base (.index [n])
        ((itemCoordinates (current := context) n).eval base (itemCoordinates_pure n) ρ) =
      visited ++ r :: rest) : r.1.val = visited.length := by
  rw [itemCoordinates_eval] at rowsEq
  have found : ((List.finRange n).map fun item => ((item, ()) : Shape.Index [n]))[visited.length]? =
      some r := by
    rw [rowsEq]
    simp
  obtain ⟨within, value⟩ := List.getElem?_eq_some_iff.mp found
  rw [← value]
  simp

/-- The count-carrying filter's premises over the schema's coordinates, the rows
the figure's program runs. -/
noncomputable def itemsWitness :
    Witness (source priorVariance likelihoodVariance observations)
      (terms (cap := cap) priorVariance likelihoodVariance observations) (itemCoordinates n)
      (itemCoordinates_pure n) environment (FirstOrder.index [n])
      (FirstOrder.tensor [n] FirstOrder.nat) (countsType cap) (FirstOrder.index [cap + 1])
      (FirstOrder.product FirstOrder.nat FirstOrder.unit) :=
  witness priorP likelihoodP observationsP environment (itemCoordinates n) (itemCoordinates_pure n)
    fun _ _ _ _ rowsEq => itemCoordinates_ordered rowsEq

/-- When the capacity reaches the item count, every supported label fits: an item
sees at most as many tables as items before it. Past that, the law stays
restricted. -/
theorem itemsWitness_fitsTotal (within : n ≤ cap) :
    (itemsWitness (cap := cap) priorP likelihoodP observationsP environment).FitsTotal := by
  intro ρ visited r rest x rowsEq reach
  have fitsAt : PathFits cap r.1.val x := pathFits_at rowsEq (itemCoordinates_ordered rowsEq) reach
  have statP := statValue_pure (cap := cap) observationsP
  have proposal : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (countsType cap) environment))
      (FirstOrder.index [cap + 1]) (proposeCode (n := n) (cap := cap) (context := context)) :=
    Categorical.Call.callInterpretation (cap + 1) ⟨massValues_pure, valueMeasurable _ _ _ _⟩
  have embedded : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (countsType cap) environment))
      (FirstOrder.product FirstOrder.nat FirstOrder.unit)
      (.bind (left := .prob) (right := .prob)
        (proposeCode (n := n) (cap := cap) (context := context)) (.ret labelOf)) :=
    proposal.bind (FirstOrderInterpretation.ret rfl)
  have room : ∀ c : Shape.Index [cap + 1],
      c.1.val ≤ Probability.Measure.Exchangeable.PitmanYor.tables (seatingAt r.1.val x) →
        c.1.val < cap := by
    intro c below
    have bound := fitsAt.1.tables_le_length
    rw [seatingAt_length (Nat.le_of_lt r.1.isLt)] at bound
    have item := r.1.isLt
    omega
  have measurableBelow : (FirstOrder.product FirstOrder.nat FirstOrder.unit).space.Measurable
      (fun l : Nat × Unit => l.1 < cap) :=
    Space.first_measurable (FirstOrder.nat).space (FirstOrder.unit).space
      (show (FirstOrder.nat).space.Measurable (fun k : Nat => k < cap)
        from Space.discrete_measurable _)
  have onProposal :=
    (Measure.ae_map_iff
        (measure := proposal.kernel
          (r, (statValue (cap := cap) observations).eval base statP (r.1.val, x, ρ), ρ))
        _ (label_measurable (cap + 1)) measurableBelow).mpr
      ((propose_support observationsP environment statP r x ρ fitsAt proposal).mono fun c below =>
        room c below)
  have law :=
    (draw_matches observationsP environment statP r x ρ fitsAt embedded
        (itemsWitness (cap := cap) priorP likelihoodP observationsP environment).chooseI).symm.trans
      ((embedded_kernel environment embedded r _ ρ).trans (congrArg
        (fun measure => measure.map _ (label_measurable (cap + 1)))
        (proposeCode_kernel environment proposal r _ ρ).symm))
  have labelled : Measure.AE
      ((itemsWitness (cap := cap) priorP likelihoodP observationsP environment).chooseI.kernel
        (r, x, ρ))
      (fun l : Nat × Unit => l.1 < cap) := law ▸ onProposal
  exact labelled.mono fun l below => (fitsValue_eval _ l r _ ρ).trans (decide_eq_true below)

/-- A scored return is interpreted at any pure weight. -/
theorem scoreBlockReading {current : Ctx} {outer : FirstOrderContext current}
    {weight : Val (Assignment n :: current) (.real .nonneg)} (weightP : Pure weight) :
    FirstOrderInterpretation (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) outer)
      (FirstOrder.tensor [n] FirstOrder.nat) (Filter.scoreBlock weight) := by
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) outer)
      (FirstOrder.tensor [n] FirstOrder.nat) (Phrase.lift (Phrase.ret (.var .head))) :=
    (FirstOrderInterpretation.ret rfl).lift
  exact (FirstOrderInterpretation.score weightP).bind (returned.rename (Renaming.weaken .unit) _)

/-- A scored return is its weight times a point at the head. -/
theorem scoreBlock_kernel {current : Ctx} {outer : FirstOrderContext current}
    {weight : Val (Assignment n :: current) (.real .nonneg)} (weightP : Pure weight)
    (i : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) outer)
      (FirstOrder.tensor [n] FirstOrder.nat) (Filter.scoreBlock weight))
    (a : Shape.Index [n] → Nat) (input : Env base current) :
    i.kernel (a, input) =
      Measure.smul (Probability.Real.ENNReal.finite (weight.eval base weightP (a, input)))
        (Measure.dirac _ a) := by
  have returned : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) outer)
      (FirstOrder.tensor [n] FirstOrder.nat) (Phrase.lift (Phrase.ret (.var .head))) :=
    (FirstOrderInterpretation.ret rfl).lift
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons FirstOrder.unit
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) outer))
      (FirstOrder.tensor [n] FirstOrder.nat)
      ((Phrase.lift (Phrase.ret (.var .head))).weaken .unit) :=
    returned.rename (Renaming.weaken .unit) _
  have past : Renaming.eval base (Renaming.weaken (Ty.unit) (context := Assignment n :: current))
        (((), a, input) : Env base (.unit :: Assignment n :: current)) = (a, input) := by
    apply Env.ext
    intro ty boundVar
    simp only [Renaming.eval, Var.get_tabulate]
    rfl
  refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit i body (a, input)).trans ?_
  rw [FirstOrderInterpretation.kernel_score_apply _ weightP, Measure.smul_bind, Measure.dirac_bind,
    Kernel.precomp_apply]
  refine congrArg _ ((FirstOrderInterpretation.kernel_rename_apply body returned _).trans ?_)
  rw [past, FirstOrderInterpretation.kernel_lift_apply,
    FirstOrderInterpretation.kernel_ret_eval rfl]
  simp only [phrase_eval, Var.get]

include priorP likelihoodP observationsP in
/-- The program's step before its row moves to the head. -/
theorem filterStepReading :
    FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Filter.filterStep ((Urn.seatDraw n).rename (Renaming.lift (Renaming.weaken (.index [n]))))
        (priorVariance.weaken (.index [n])) (likelihoodVariance.weaken (.index [n]))
        (observations.weaken (.index [n])) (.var (.tail .head))) := by
  have itemP : Pure
      (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])) := rfl
  have seatedP := Steps.seated_pure (context := .index [n] :: context) itemP
  have priorWeak : Pure (priorVariance.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans priorP
  have likelihoodWeak : Pure (likelihoodVariance.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans likelihoodP
  have observationsWeak : Pure (observations.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans observationsP
  have predictedP := predictiveBody_pure
    (item := (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])))
    priorWeak likelihoodWeak observationsWeak rfl
  have movedP : Pure
      ((Filter.predictive (priorVariance.weaken (.index [n]))
          (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n]))
          (.var (.tail .head))).rename
        Filter.skipPrevious) := (Phrase.admitted_rename _ _).trans predictedP
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product FirstOrder.nat FirstOrder.unit)
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
          (FirstOrderContext.cons (FirstOrder.index [n]) environment)))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (.ret (Urn.seated (context := .index [n] :: context)
        (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
          (.index [n])))) := FirstOrderInterpretation.ret seatedP
  have drawI := (drawnReading (n := n) environment).bind retI
  have scoreI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
          (FirstOrderContext.cons (FirstOrder.index [n]) environment)))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Filter.scoreBlock
        ((Filter.predictive (priorVariance.weaken (.index [n]))
            (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n]))
            (.var (.tail .head))).rename
          Filter.skipPrevious)) :=
    scoreBlockReading
      (outer := FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      movedP
  exact (FirstOrderInterpretation.lift drawI).bind scoreI

include priorP likelihoodP observationsP in
/-- The program's step has the source's law at every point: the two write one
draw's seat and score one predictive at it. -/
theorem filterBody_kernel
    (w : Witness (source priorVariance likelihoodVariance observations)
      (terms (cap := cap) priorVariance likelihoodVariance observations) rows rowsP environment
      (FirstOrder.index [n]) (FirstOrder.tensor [n] FirstOrder.nat) (countsType cap)
      (FirstOrder.index [cap + 1]) (FirstOrder.product FirstOrder.nat FirstOrder.unit))
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Filter.filterBody (Urn.seatDraw n) priorVariance likelihoodVariance observations))
    (sourceI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (source priorVariance likelihoodVariance observations).step)
    (r : Shape.Index [n]) (x : Shape.Index [n] → Nat) (ρ : Env base context) :
    stepI.kernel (r, x, ρ) = sourceI.kernel (r, x, ρ) := by
  obtain ⟨K, factored, atLabel⟩ := w.step_factor sourceI r x ρ
  refine Eq.trans ?_ factored.symm
  have itemP : Pure
      (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])) := rfl
  have I2 := drawnReading (n := n) environment
  have seatedP := Steps.seated_pure (context := .index [n] :: context) itemP
  have retI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product FirstOrder.nat FirstOrder.unit)
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
          (FirstOrderContext.cons (FirstOrder.index [n]) environment)))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (.ret (Urn.seated (context := .index [n] :: context)
        (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
          (.index [n])))) := FirstOrderInterpretation.ret seatedP
  have priorWeak : Pure (priorVariance.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans priorP
  have likelihoodWeak : Pure (likelihoodVariance.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans likelihoodP
  have observationsWeak : Pure (observations.weaken (.index [n])) :=
    (Phrase.admitted_rename _ _).trans observationsP
  have predictedP := predictiveBody_pure
    (item := (.var (.tail .head) : Val (Assignment n :: .index [n] :: context) (.index [n])))
    priorWeak likelihoodWeak observationsWeak rfl
  have movedP : Pure
      ((Filter.predictive (priorVariance.weaken (.index [n]))
          (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n]))
          (.var (.tail .head))).rename
        Filter.skipPrevious) := (Phrase.admitted_rename _ _).trans predictedP
  have scoreI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
          (FirstOrderContext.cons (FirstOrder.index [n]) environment)))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Filter.scoreBlock
        ((Filter.predictive (priorVariance.weaken (.index [n]))
            (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n]))
            (.var (.tail .head))).rename
          Filter.skipPrevious)) :=
    scoreBlockReading
      (outer := FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      movedP
  have canonicalI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Filter.filterStep ((Urn.seatDraw n).rename (Renaming.lift (Renaming.weaken (.index [n]))))
        (priorVariance.weaken (.index [n])) (likelihoodVariance.weaken (.index [n]))
        (observations.weaken (.index [n])) (.var (.tail .head))) :=
    filterStepReading priorP likelihoodP observationsP environment
  have measurable : MeasurableMap (FirstOrder.product FirstOrder.nat FirstOrder.unit).space
      (FirstOrder.tensor [n] FirstOrder.nat).space (fun point =>
        (Urn.seated (context := .index [n] :: context)
            (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
              (.index [n]))).eval
          base seatedP (point, x, r, ρ)) :=
    MeasurableMap.comp
      (valueMeasurable
        (FirstOrderContext.cons (FirstOrder.product FirstOrder.nat FirstOrder.unit)
          (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
            (FirstOrderContext.cons (FirstOrder.index [n]) environment)))
        (FirstOrder.tensor [n] FirstOrder.nat) _ seatedP)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ (x, r, ρ)))
  have drawn : ∀ i : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Urn.drawStep ((Urn.seatDraw n).rename (Renaming.lift (Renaming.weaken (.index [n])))) (.var (.tail .head))),
      i.kernel (x, r, ρ) = (I2.kernel (x, r, ρ)).map _ measurable := fun i =>
        FirstOrderInterpretation.kernel_bind_ret (FirstOrder.product FirstOrder.nat FirstOrder.unit)
          seatedP i retI (x, r, ρ) measurable
  have chosen : w.chooseI.kernel (r, x, ρ) = I2.kernel (x, r, ρ) :=
    (FirstOrderInterpretation.kernel_rename_apply
        (show FirstOrderInterpretation _ _ (chooseCode (n := n) (context := context))
          from w.chooseI)
        I2 _).trans
      (congrArg I2.kernel (swap_eval (first := .index [n]) (second := Assignment n) r x ρ))
  rw [chosen]
  refine (FirstOrderInterpretation.kernel_rename_apply stepI canonicalI _).trans ?_
  rw [swap_eval]
  refine (FirstOrderInterpretation.kernel_bind_apply (FirstOrder.tensor [n] FirstOrder.nat)
      canonicalI scoreI (x, r, ρ)).trans
    ?_
  rw [FirstOrderInterpretation.kernel_lift_apply, drawn, Measure.bind_map]
  refine congrArg (Measure.bind _) (Kernel.ext fun l => ?_)
  simp only [Kernel.precomp_apply]
  rw [scoreBlock_kernel
      (outer := FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat)
        (FirstOrderContext.cons (FirstOrder.index [n]) environment))
      movedP scoreI,
    atLabel l]
  have written :
      (Urn.seated (context := .index [n] :: context)
              (ch% item, assignment ⊢ item : Val (Assignment n :: .index [n] :: context)
                (.index [n]))).eval
            base seatedP (l, x, r, ρ) = writtenAt x r l.1 := seatedAtRow_eval seatedP l r x ρ
  have wrote : (source priorVariance likelihoodVariance observations).write.eval base w.writeP
        (l, r, x, ρ) = writtenAt x r l.1 := writeValue_eval w.writeP l r x ρ
  have weighed : (source priorVariance likelihoodVariance observations).weight.eval base w.weightP
        (l, r, x, ρ) =
      ((Filter.predictive (priorVariance.weaken (.index [n]))
            (likelihoodVariance.weaken (.index [n])) (observations.weaken (.index [n]))
            (.var (.tail .head))).rename
          Filter.skipPrevious).eval
        base movedP (writtenAt x r l.1, x, r, ρ) := by
    refine (Measurable.Substitution.eval_subst_pure predictedP writtenSite
        (writtenSite_pure environment) w.weightP (l, r, x, ρ)).trans
      ?_
    refine (congrArg (Phrase.eval base _ predictedP) (writtenSite_eval _ l r x ρ)).trans ?_
    refine Eq.symm ((congrFun (Phrase.eval_rename base _ Filter.skipPrevious movedP) _).trans ?_)
    exact congrArg (Phrase.eval base _ predictedP) (skipPrevious_eval _ x r ρ)
  rw [written, wrote, weighed]

/-- W2's program step factors through the source's labelled step. -/
noncomputable def factorization
    (w : Witness (source priorVariance likelihoodVariance observations)
      (terms (cap := cap) priorVariance likelihoodVariance observations) rows rowsP environment
      (FirstOrder.index [n]) (FirstOrder.tensor [n] FirstOrder.nat) (countsType cap)
      (FirstOrder.index [cap + 1]) (FirstOrder.product FirstOrder.nat FirstOrder.unit)) :
    w.Factorization
      (Filter.filterBody (Urn.seatDraw n) priorVariance likelihoodVariance observations) := by
  have valueWeak : Pure ((source priorVariance likelihoodVariance observations).labelledValue.rename
    (Renaming.weaken .unit)) := (Phrase.admitted_rename _ _).trans w.labelledValue_pure
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product FirstOrder.nat FirstOrder.unit)
        (FirstOrderContext.cons (FirstOrder.index [n])
          (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment)))
      (FirstOrder.product (FirstOrder.product FirstOrder.nat FirstOrder.unit)
        (FirstOrder.tensor [n] FirstOrder.nat))
      (.bind (left := .sfin) (right := .sfin)
        (.score (source priorVariance likelihoodVariance observations).weight)
        (.lift (.ret ((source priorVariance likelihoodVariance observations).labelledValue.rename
          (Renaming.weaken .unit))))) :=
    (FirstOrderInterpretation.score w.weightP).bind (FirstOrderInterpretation.ret valueWeak).lift
  have labelledI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.product (FirstOrder.product FirstOrder.nat FirstOrder.unit)
        (FirstOrder.tensor [n] FirstOrder.nat))
      (source priorVariance likelihoodVariance observations).labelled :=
    (FirstOrderInterpretation.lift w.chooseI).bind body
  have stepI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Filter.filterBody (Urn.seatDraw n) priorVariance likelihoodVariance observations) :=
    (filterStepReading priorP likelihoodP observationsP environment).rename Laws.swap _
  have stepS := w.step_interpretation
  exact { labelledStep := (source priorVariance likelihoodVariance observations).labelled
          stepI := stepI
          labelledI := labelledI
          sourceI := labelledI
          erase := by
            intro point
            obtain ⟨r, x, ρ⟩ := point
            exact (filterBody_kernel priorP likelihoodP observationsP environment rows rowsP w stepI
                stepS r x ρ).trans
              (w.labelled_erases labelledI stepS r x ρ).symm
          labelled_law := fun _ _ _ _ _ _ _ => rfl }

end Premises

end Examples.Studies.CollapsedFilter.Statistic
