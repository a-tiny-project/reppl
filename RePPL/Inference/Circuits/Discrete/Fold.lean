module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Inference.Circuits.Discrete.Value
public import RePPL.Inference.Circuits.Discrete.Layout
public import RePPL.Inference.Circuits.Discrete.Rational
public import RePPL.Inference.Exact.Deterministic.Code
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-!
# A diagram's count as a fold

`Layout.rows` computes a diagram's count one level at a time over a vector of
a fixed width. This file is that computation as Church code, and the proof
that the code's value is the count.

The code binds two tables once and then folds. The sources are the pairs of
weights the levels read: one pair for each distinct input of the circuit, so
a thousand flips of one bias are one pair. A pair that reads no variable is an
entry of a literal, so a network's hundreds of rational thresholds cost no
operations; only a pair that reads a variable is computed. The levels are a literal: for each
level, where each entry reads on each side, and which source holds the level's
weights. The fold runs over the levels from the last to the first, and each
step computes every entry of the vector from the vector beneath it. What the
program is and what its free variables are decide only the sources; the
diagram decides only the literal.

The code is deterministic, so it is a `ChurchCode`: its law at every
environment is the point mass at `Layout.rows` above level zero, and
`Layout.rows_root` reads the diagram's count at every root from that.
-/

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Fold

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Syntax.Binding RePPL.Ch.Carrier.Space
open RePPL.Inference.Circuits.Discrete.Value
open RePPL.Inference.Circuits.Discrete.Value.Term (var tabulate read literal same position positions var_eval tabulate_eval read_eval literal_eval same_eval position_eval positions_eval)
open RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Deterministic

variable {context : Ctx} {ty : Ty}

deriving instance DecidableEq for Run.Input

variable {outer : Ctx}

abbrev Pair : Ty := .product Weight Weight

abbrev Vector (width : Nat) : Ty := .tensor [width] Weight

abbrev Reads (width : Nat) : Ty := .tensor [width] (.index [width])

abbrev Level (width count : Nat) : Ty :=
  .product (.product (Reads width) (Reads width)) (.index [count])

abbrev Levels (levels width count : Nat) : Ty := .tensor [levels] (Level width count)

abbrev Sources (count : Nat) : Ty := .tensor [count] Pair

theorem weight_total : Weight.total = true := rfl

theorem pair_total : Pair.total = true := rfl

theorem index_total (shape : Shape) : (Ty.index shape).total = true := rfl

theorem vector_total (width : Nat) : (Vector width).total = true := rfl

theorem reads_total (width : Nat) : (Reads width).total = true := rfl

theorem tables_total (width : Nat) : (Ty.product (Reads width) (Reads width)).total = true := rfl

theorem levels_total (levels width count : Nat) : (Levels levels width count).total = true := rfl

theorem sources_total (count : Nat) : (Sources count).total = true := rfl

/-- Each distinct input of a compiled fragment, once. -/
def kinds (compiled : Compile.Compiled outer) : List (Run.Input outer) :=
  compiled.inputs.toList.foldr List.insert []

theorem mem_kinds (compiled : Compile.Compiled outer) (key : Nat) (input : Run.Input outer)
    (found : compiled.inputs[key]? = some input) : input ∈ kinds compiled := by
  have listed : input ∈ compiled.inputs.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)
  unfold kinds
  generalize compiled.inputs.toList = items at listed
  induction items with
  | nil => cases listed
  | cons head rest induction =>
      rw [List.foldr_cons, List.mem_insert_iff]
      cases listed with
      | head => exact .inl rfl
      | tail _ inside => exact .inr (induction inside)

/-- The pairs of weights a level reads: one and zero for a key with no input,
then each distinct input's. -/
def sources (compiled : Compile.Compiled outer) : List (Term outer Pair) :=
  .pair .one .zero ::
    (kinds compiled).map fun input => .pair (inputTerms input).1 (inputTerms input).2

/-- Where a key's weights sit among the sources. -/
def sourceAt (compiled : Compile.Compiled outer) (key : Nat) : Nat :=
  match compiled.inputs[key]? with
  | some input => (kinds compiled).idxOf input + 1
  | none => 0

theorem sourceAt_lt (compiled : Compile.Compiled outer) (key : Nat) :
    sourceAt compiled key < (sources compiled).length := by
  unfold sourceAt sources
  rw [List.length_cons, List.length_map]
  split
  · rename_i input found
    exact Nat.succ_lt_succ (List.idxOf_lt_length_of_mem (mem_kinds compiled key input found))
  · exact Nat.succ_pos _

theorem sources_eval (compiled : Compile.Compiled outer) (environment : Env base outer)
    (key : Nat) (fallback : Term outer Pair) :
    (((sources compiled)[sourceAt compiled key]?).getD fallback).eval environment =
      weights compiled environment key := by
  unfold sourceAt sources weights
  split
  · rename_i input found
    have inside := List.idxOf_lt_length_of_mem (mem_kinds compiled key input found)
    rw [List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem inside,
      List.getElem_idxOf]
    simp only [Option.map_some, Option.getD_some, Term.pair_eval, found]
  · rename_i missing
    simp only [List.getElem?_cons_zero, Option.getD_some, Term.pair_eval, Term.one_eval,
      Term.zero_eval, missing]

/-- The pair a key with no input reads: one and zero. -/
def idle : Domain.RatIn .nonneg × Domain.RatIn .nonneg := (⟨1, rfl⟩, ⟨0, rfl⟩)

/-- A pair of rationals as a pair of weights. -/
noncomputable def pairValue (pair : Domain.RatIn .nonneg × Domain.RatIn .nonneg) :
    Pair.denote base :=
  (LiteralForm.product (.real .nonneg) (.real .nonneg)).denote base pair

/-- The weights of an input that reads no variable, as rationals. -/
def closedWeights : Run.Input outer → Option (Domain.RatIn .nonneg × Domain.RatIn .nonneg)
  | .draw (.inl threshold) =>
      some
        (⟨1 - threshold.val,
            decide_eq_true ((Rat.le_iff_sub_nonneg threshold.val 1).mp
              (Domain.holdsRat_unitInterval threshold.property).2)⟩,
          ⟨threshold.val, decide_eq_true (Domain.holdsRat_unitInterval threshold.property).1⟩)
  | .draw (.inr _) => none
  | .leaf (.inl weight) => some (⟨1, rfl⟩, weight)
  | .leaf (.inr _) => none
  | .boundary _ => none

/-- A closed input's rationals are what its weight terms evaluate to. -/
theorem closedWeights_eval (input : Run.Input outer)
    (pair : Domain.RatIn .nonneg × Domain.RatIn .nonneg) (closed : closedWeights input = some pair)
    (environment : Env base outer) :
    ((inputTerms input).1.eval environment, (inputTerms input).2.eval environment) =
      pairValue pair := by
  cases input with
  | draw threshold =>
      cases threshold with
      | inr bound => cases closed
      | inl given =>
          cases closed
          have terms := inputTerms_eval (.draw (.inl given) : Run.Input outer) environment
          have rational := Run.Input.rationalWeights_eq (.draw (.inl given) : Run.Input [])
          exact Prod.ext
            (ENNReal.finite_injective
              ((congrArg Prod.fst terms).trans (congrArg Prod.fst rational).symm))
            (ENNReal.finite_injective
              ((congrArg Prod.snd terms).trans (congrArg Prod.snd rational).symm))
  | leaf weight =>
      cases weight with
      | inr bound => cases closed
      | inl given =>
          cases closed
          simp only [inputTerms, Term.eval, Term.one, Term.rat, phrase_eval]
          rfl
  | boundary position => cases closed

/-- Each source beside its rationals, where it reads no variable. -/
def rows (compiled : Compile.Compiled outer) :
    List (Term outer Pair × Option (Domain.RatIn .nonneg × Domain.RatIn .nonneg)) :=
  (.pair .one .zero, some idle) ::
    (kinds compiled).map fun input =>
      (.pair (inputTerms input).1 (inputTerms input).2, closedWeights input)

theorem rows_sources (compiled : Compile.Compiled outer) :
    (rows compiled).map (·.1) = sources compiled := by
  rw [rows, sources, List.map_cons, List.map_map]
  rfl

theorem rows_closed (compiled : Compile.Compiled outer)
    (row : Term outer Pair × Option (Domain.RatIn .nonneg × Domain.RatIn .nonneg))
    (member : row ∈ rows compiled) (pair : Domain.RatIn .nonneg × Domain.RatIn .nonneg)
    (closed : row.2 = some pair) (environment : Env base outer) :
    row.1.eval environment = pairValue pair := by
  rw [rows, List.mem_cons] at member
  cases member with
  | inl first =>
      subst first
      cases closed
      rw [Term.pair_eval]
      exact Prod.ext (by simp only [Term.eval, Term.one, phrase_eval]; rfl)
        (by simp only [Term.eval, Term.zero, phrase_eval]; rfl)
  | inr later =>
      obtain ⟨input, _, built⟩ := List.mem_map.mp later
      subst built
      rw [Term.pair_eval]
      exact closedWeights_eval input pair closed environment

theorem sources_positive (compiled : Compile.Compiled outer) : 0 < (sources compiled).length :=
  Nat.succ_pos _

/-- The rationals held at a place, and one and zero where none are. -/
def heldAt (held : Array (Option (Domain.RatIn .nonneg × Domain.RatIn .nonneg))) (count : Nat)
    (place : Fin count) : Domain.RatIn .nonneg × Domain.RatIn .nonneg :=
  (held.getD place.val none).getD idle

/-- The sources as one vector, built once. A source that reads no variable is
an entry of a literal, and only the others are computed: each by one test of
the entry's index. -/
def sourcesTerm (compiled : Compile.Compiled outer) :
    Term outer (.tensor [(sources compiled).length] Pair) :=
  tabulate
    (chain (sources_positive compiled) (var (index_total _) .head) 0
      ((rows compiled).map fun row =>
        match row.2 with
        | some _ => none
        | none => some (row.1.rename (Renaming.weaken _)))
      (read
        (literal
          (.tensor [(sources compiled).length] (.product (.real .nonneg) (.real .nonneg)))
          (heldAt ((rows compiled).map (·.2)).toArray (sources compiled).length))
        (var (index_total _) .head)))

theorem sourcesTerm_eval (compiled : Compile.Compiled outer) (environment : Env base outer)
    (key : Nat) :
    (sourcesTerm compiled).eval environment
        ((⟨sourceAt compiled key, sourceAt_lt compiled key⟩, ()) :
          Shape.Index [(sources compiled).length]) =
      weights compiled environment key := by
  have inside := sourceAt_lt compiled key
  have length : (rows compiled).length = (sources compiled).length := by
    rw [← rows_sources, List.length_map]
  have within : sourceAt compiled key < (rows compiled).length := by
    rw [length]
    exact inside
  have point : (var (context := .index [(sources compiled).length] :: outer) (index_total _)
        .head).eval
        (((⟨sourceAt compiled key, sourceAt_lt compiled key⟩, ()) :
          Shape.Index [(sources compiled).length]), environment) =
      ((⟨sourceAt compiled key, sourceAt_lt compiled key⟩, ()) :
        Shape.Index [(sources compiled).length]) := var_eval (index_total _) .head _
  have source : (rows compiled)[sourceAt compiled key].1.eval environment =
      weights compiled environment key := by
    have listed := sources_eval compiled environment key (.pair .one .zero)
    rw [← rows_sources, List.getElem?_map, List.getElem?_eq_getElem within] at listed
    exact listed
  rw [sourcesTerm, tabulate_eval,
    chain_eval _ _ _ _ 0 _
      (by rw [List.length_map, Nat.zero_add, length]; exact Nat.le_refl _)
      (sourceAt compiled key)
      (by
        rw [Nat.zero_add]
        exact congrArg (fun point : Shape.Index [(sources compiled).length] => point.1.val) point),
    List.getElem?_map, List.getElem?_eq_getElem within]
  cases closed : (rows compiled)[sourceAt compiled key].2 with
  | none =>
      simp only [Option.map_some, closed, Option.join_some, Option.getD_some, Term.rename_eval,
        Renaming.eval_weaken]
      exact source
  | some pair =>
      simp only [Option.map_some, closed, Option.join_some, Option.getD_none]
      rw [read_eval, literal_eval, point, ← source,
        rows_closed compiled _ (List.getElem_mem within) pair closed environment]
      have held : heldAt ((rows compiled).map (·.2)).toArray (sources compiled).length
          ⟨sourceAt compiled key, inside⟩ = pair := by
        rw [heldAt, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
          List.getElem?_eq_getElem within]
        simp only [Option.map_some, Option.getD_some, closed]
      exact congrArg pairValue held

/-! ### The fold -/

/-- A place in a vector, as an index. -/
def slot (width : Nat) (positive : 0 < width) (place : Nat) : Shape.Index [width] :=
  (⟨place % width, Nat.mod_lt _ positive⟩, ())

/-- What one step of the fold reads: the two tables of its level, and where
the level's weights sit among the sources. Step `k` is level `levels - 1 - k`,
so the fold runs from the last level to the first. -/
def levelData (layout : Layout) (places : Array Nat) (levels width count : Nat)
    (wide : 0 < width) (held : 0 < count) (step : Fin levels) :
    ((Fin width → Shape.Index [width]) × (Fin width → Shape.Index [width])) ×
      Shape.Index [count] :=
  ((fun entry => slot width wide (layout.lowAt (levels - 1 - step.val) entry.val),
      fun entry => slot width wide (layout.highAt (levels - 1 - step.val) entry.val)),
    slot count held (places.getD (levels - 1 - step.val) 0))

def levelsTerm {context : Ctx} (layout : Layout) (places : Array Nat) (levels width count : Nat)
    (wide : 0 < width) (held : 0 < count) : Term context (Levels levels width count) :=
  literal
    (.tensor [levels]
      (.product (.product (.tensor [width] (.index [width])) (.tensor [width] (.index [width])))
        (.index [count])))
    (levelData layout places levels width count wide held)

theorem levelsTerm_eval {context : Ctx} (layout : Layout) (places : Array Nat)
    (levels width count : Nat) (wide : 0 < width) (held : 0 < count) (input : Env base context)
    (step : Fin levels) :
    (levelsTerm (context := context) layout places levels width count wide held).eval input
        ((step, ()) : Shape.Index [levels]) =
      ((fun entry : Shape.Index [width] =>
            slot width wide (layout.lowAt (levels - 1 - step.val) entry.1.val),
          fun entry : Shape.Index [width] =>
            slot width wide (layout.highAt (levels - 1 - step.val) entry.1.val)),
        slot count held (places.getD (levels - 1 - step.val) 0)) := by
  rw [levelsTerm, literal_eval]
  rfl

/-- The vector beneath every level: zero at the first entry, one elsewhere. -/
def baseTerm {context : Ctx} (width : Nat) (wide : 0 < width) : Term context (Vector width) :=
  tabulate (.choose (same (var (index_total _) .head) (position width wide 0)) .zero .one)

/-- One step of the fold, with the step's position at the head, the vector
beneath it, the levels and the sources: each entry is the level's false weight
times one entry beneath plus its true weight times another. -/
def stepTerm {context : Ctx} (levels width count : Nat) :
    Term (.index [levels] :: Vector width :: Levels levels width count :: Sources count :: context)
      (Vector width) :=
  let inner : Ctx :=
    .index [width] :: .index [levels] :: Vector width :: Levels levels width count ::
      Sources count :: context
  let level : Term inner (Level width count) :=
    read (var (levels_total _ _ _) (.tail (.tail (.tail .head)))) (var (index_total _) (.tail .head))
  let weights : Term inner Pair :=
    read (var (sources_total _) (.tail (.tail (.tail (.tail .head)))))
      (.second (tables_total _) (index_total _) level)
  let previous : Term inner (Vector width) := var (vector_total _) (.tail (.tail .head))
  let tables : Term inner (.product (Reads width) (Reads width)) :=
    .first (tables_total _) (index_total _) level
  tabulate
    (.add
      (.mul (.first weight_total weight_total weights)
        (read previous
          (read (.first (reads_total _) (reads_total _) tables) (var (index_total _) .head))))
      (.mul (.second weight_total weight_total weights)
        (read previous
          (read (.second (reads_total _) (reads_total _) tables) (var (index_total _) .head)))))

theorem stepTerm_eval {context : Ctx} (levels width count : Nat) (input : Env base context)
    (step : Shape.Index [levels]) (previous : (Vector width).denote base)
    (tables : (Levels levels width count).denote base) (sources : (Sources count).denote base)
    (entry : Shape.Index [width]) :
    (stepTerm (context := context) levels width count).eval
        (step, previous, tables, sources, input) entry =
      NNReal.add
        (NNReal.mul (sources (tables step).2).1 (previous ((tables step).1.1 entry)))
        (NNReal.mul (sources (tables step).2).2 (previous ((tables step).1.2 entry))) := by
  simp only [stepTerm, tabulate_eval, Term.add_eval, Term.mul_eval, read_eval, var_eval,
    Term.first_eval, Term.second_eval, Var.get]

theorem baseTerm_eval {context : Ctx} (width : Nat) (wide : 0 < width) (input : Env base context)
    (entry : Shape.Index [width]) :
    (baseTerm (context := context) width wide).eval input entry =
      Layout.start indicator entry.1.val := by
  have read : (var (index_total _) .head : Term (.index [width] :: context) (.index [width])).eval
      (entry, input) = entry := var_eval _ _ _
  rw [baseTerm, tabulate_eval, Term.choose_eval, same_eval, position_eval, Term.zero_eval,
    Term.one_eval, read]
  unfold Layout.start indicator
  by_cases first : entry.1.val = 0
  · have equal : Shape.indexEqual [width] entry
        ((⟨0 % width, Nat.mod_lt _ wide⟩, ()) : Shape.Index [width]) = true :=
      Shape.indexEqual_iff.mpr (Prod.ext (Fin.ext (by simpa using first)) rfl)
    simp only [equal, first, ↓reduceIte]
    rfl
  · have different : Shape.indexEqual [width] entry
        ((⟨0 % width, Nat.mod_lt _ wide⟩, ()) : Shape.Index [width]) = false := by
      cases held : Shape.indexEqual [width] entry
          ((⟨0 % width, Nat.mod_lt _ wide⟩, ()) : Shape.Index [width]) with
      | false => rfl
      | true =>
          have equal := congrArg (fun point : Shape.Index [width] => point.1.val)
            (Shape.indexEqual_iff.mp held)
          exact absurd (by simpa using equal) first
    simp only [different, first, ↓reduceIte]
    rfl

theorem enumerate_one (count : Nat) :
    Shape.enumerate [count] =
      (List.finRange count).map fun place => ((place, ()) : Shape.Index [count]) := by
  change (List.finRange count).flatMap
      (fun place => ([()] : List Unit).map fun rest => ((place, rest) : Shape.Index [count])) = _
  generalize List.finRange count = places
  induction places with
  | nil => rfl
  | cons head rest induction =>
      rw [List.flatMap_cons, induction]
      rfl

/-- The fold's vector after any number of steps is the vector above the level
it has reached. -/
theorem fold_rows (layout : Layout) (order : List Nat) (given : Weights NNReal)
    (wide : 0 < layout.width)
    (inside : ∀ level, level < order.length → ∀ place, place < layout.width →
      layout.lowAt level place < layout.width ∧ layout.highAt level place < layout.width)
    (next : (Shape.Index [layout.width] → NNReal) → Shape.Index [order.length] →
      Shape.Index [layout.width] → NNReal)
    (stepped : ∀ state (step : Fin order.length) key,
      order[order.length - 1 - step.val]? = some key → ∀ entry,
        next state (step, ()) entry =
          NNReal.add
            (NNReal.mul (given key).1
              (state (slot layout.width wide
                (layout.lowAt (order.length - 1 - step.val) entry.1.val))))
            (NNReal.mul (given key).2
              (state (slot layout.width wide
                (layout.highAt (order.length - 1 - step.val) entry.1.val)))))
    (count : Nat) (bound : count ≤ order.length) :
    (((List.finRange order.length).map fun place =>
        ((place, ()) : Shape.Index [order.length])).take count).foldl next
        (fun entry => Layout.start indicator entry.1.val) =
      fun entry => Layout.rows NNReal.semiring given indicator layout (order.length - count)
        (order.drop (order.length - count)) entry.1.val := by
  induction count with
  | zero =>
      rw [List.take_zero, List.foldl_nil, Nat.sub_zero, List.drop_length]
      rfl
  | succ count induction =>
      have earlier := induction (Nat.le_of_succ_le bound)
      have inRange : count < order.length := bound
      have item : ((List.finRange order.length).map fun place =>
          ((place, ()) : Shape.Index [order.length]))[count]? =
            some ((⟨count, inRange⟩, ()) : Shape.Index [order.length]) := by
        rw [List.getElem?_map,
          List.getElem?_eq_getElem (by rw [List.length_finRange]; exact inRange),
          List.getElem_finRange]
        rfl
      rw [List.take_add_one, item, Option.toList_some, List.foldl_append, earlier, List.foldl_cons,
        List.foldl_nil]
      funext entry
      obtain ⟨level, located⟩ : ∃ level, order.length - (count + 1) = level := ⟨_, rfl⟩
      have below : level < order.length := by omega
      have same : order.length - 1 - count = level := by omega
      have above : order.length - count = level + 1 := by omega
      have found : order[order.length - 1 - count]? = some order[level] := by
        rw [same, List.getElem?_eq_getElem below]
      rw [stepped _ ⟨count, inRange⟩ _ found entry]
      have reads := inside level below entry.1.val entry.1.isLt
      simp only [same, above, located]
      rw [List.drop_eq_getElem_cons below]
      simp only [Layout.rows, slot, Nat.mod_eq_of_lt reads.1, Nat.mod_eq_of_lt reads.2]

/-- A term as a delivered value. -/
def church (term : Term context ty) (environment : FirstOrderContext context)
    (result : FirstOrder ty) : Exact.Plan.ChurchValue environment result :=
  ⟨term.value, term.pure, Ch.Meaning.Measurable.Evidence.valueMeasurable _ _ _ term.pure⟩

theorem vectorType (width : Nat) : FirstOrder (Vector width) := .tensor _ (.real _)

theorem pairType : FirstOrder Pair := .product (.real _) (.real _)

theorem sourcesType (count : Nat) : FirstOrder (Sources count) := .tensor _ pairType

theorem readsType (width : Nat) : FirstOrder (Reads width) := .tensor _ (.index _)

theorem levelsType (levels width count : Nat) : FirstOrder (Levels levels width count) :=
  .tensor _ (.product (.product (readsType _) (readsType _)) (.index _))

/-- Where each level's weights sit among the sources. -/
def places (compiled : Compile.Compiled outer) (order : List Nat) : Array Nat :=
  let kinds := kinds compiled
  (order.map fun key =>
    match compiled.inputs[key]? with
    | some input => kinds.idxOf input + 1
    | none => 0).toArray

theorem places_getD (compiled : Compile.Compiled outer) (order : List Nat) (level key : Nat)
    (found : order[level]? = some key) :
    (places compiled order).getD level 0 = sourceAt compiled key := by
  have listed : (places compiled order) = (order.map (sourceAt compiled)).toArray := rfl
  rw [listed, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, found]
  rfl

section Fold

variable (compiled : Compile.Compiled outer) (layout : Layout) (order : List Nat)

/-- The count as code: the sources and the levels bound once, then one step
for each level over a vector of the layout's width. -/
def vectorCode (wide : 0 < layout.width) : outer ⊢ Prob (Vector layout.width) :=
  ch% do
    let sourceWeights := (sourcesTerm compiled).value
    let levels := (levelsTerm layout (places compiled order) order.length layout.width
      (sources compiled).length wide (sources_positive compiled)).value
    Code.foldM (pure (baseTerm layout.width wide).value)
      (fun weights level =>
        pure ((stepTerm order.length layout.width (sources compiled).length).value
          sourceWeights levels weights level))
      (range order.length)

/-- `vectorCode` as deterministic code, put together from its parts. -/
noncomputable def vectorParts (environment : FirstOrderContext outer) (wide : 0 < layout.width) :
    ChurchCode environment (vectorType layout.width) :=
  (church (sourcesTerm compiled) environment (sourcesType _)).toChurchCode.bind
    ((church
        (levelsTerm layout (places compiled order) order.length layout.width
          (sources compiled).length wide (sources_positive compiled))
        (.cons (sourcesType _) environment) (levelsType _ _ _)).toChurchCode.bind
      (ChurchCode.foldM (elementType := .index [order.length])
        (church (baseTerm layout.width wide) _ (vectorType _)).toChurchCode
        (church (stepTerm order.length layout.width (sources compiled).length) _
          (vectorType _)).toChurchCode
        (church (positions [order.length]) _ (.list (.index [order.length])))))

/-- `vectorCode` as deterministic code. Its code is `vectorCode` as written,
which compiled code builds without the parts' proofs. -/
noncomputable def vector (environment : FirstOrderContext outer) (wide : 0 < layout.width) :
    ChurchCode environment (vectorType layout.width) where
  code := vectorCode compiled layout order wide
  eval := (vectorParts compiled layout order environment wide).eval
  meaning := (vectorParts compiled layout order environment wide).meaning
  law := (vectorParts compiled layout order environment wide).law

/-- The sources at an environment. -/
noncomputable def sourcesAt (input : Env base outer) :
    (Sources (sources compiled).length).denote base :=
  (sourcesTerm compiled).eval input

/-- The levels at an environment. -/
noncomputable def levelsAt (wide : 0 < layout.width) (input : Env base outer) :
    (Levels order.length layout.width (sources compiled).length).denote base :=
  (levelsTerm (context := Sources (sources compiled).length :: outer) layout
    (places compiled order) order.length layout.width (sources compiled).length wide
    (sources_positive compiled)).eval (sourcesAt compiled input, input)

/-- One step of the fold at an environment. -/
noncomputable def stepAt (wide : 0 < layout.width) (input : Env base outer)
    (state : (Vector layout.width).denote base) (item : Shape.Index [order.length]) :
    (Vector layout.width).denote base :=
  (stepTerm (context := outer) order.length layout.width (sources compiled).length).eval
    (item, state, levelsAt compiled layout order wide input, sourcesAt compiled input, input)

/-- The fold's vector is the vector above level zero. -/
theorem vector_eval (environment : FirstOrderContext outer) (wide : 0 < layout.width)
    (inside : ∀ level, level < order.length → ∀ place, place < layout.width →
      layout.lowAt level place < layout.width ∧ layout.highAt level place < layout.width)
    (input : Env base outer) (entry : Shape.Index [layout.width]) :
    (vector compiled layout order environment wide).eval input entry =
      Layout.rows NNReal.semiring (weights compiled input) indicator layout 0 order
        entry.1.val := by
  have folded := fold_rows layout order (weights compiled input) wide inside
    (stepAt compiled layout order wide input)
    (by
      intro state step key found entry
      have placed : slot (sources compiled).length (sources_positive compiled)
          ((places compiled order).getD (order.length - 1 - step.val) 0) =
            ((⟨sourceAt compiled key, sourceAt_lt compiled key⟩, ()) :
              Shape.Index [(sources compiled).length]) := by
        rw [places_getD compiled order _ key found]
        exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt (sourceAt_lt compiled key))) rfl
      rw [stepAt, stepTerm_eval, levelsAt, levelsTerm_eval]
      simp only [placed, sourcesAt, sourcesTerm_eval])
    order.length (Nat.le_refl _)
  rw [List.take_of_length_le (by rw [List.length_map, List.length_finRange]; exact Nat.le_refl _),
    Nat.sub_self, List.drop_zero, ← enumerate_one] at folded
  have unfolded : (vector compiled layout order environment wide).eval input =
      (Surface.Derived.ListLaw.denoteDecode base (.index [order.length])
        ((positions
            (context := Levels order.length layout.width (sources compiled).length ::
              Sources (sources compiled).length :: outer) [order.length]).eval
          (levelsAt compiled layout order wide input, sourcesAt compiled input, input))).foldl
        (stepAt compiled layout order wide input)
        ((baseTerm
            (context := Levels order.length layout.width (sources compiled).length ::
              Sources (sources compiled).length :: outer) layout.width wide).eval
          (levelsAt compiled layout order wide input, sourcesAt compiled input, input)) :=
    rfl
  have started : (baseTerm
        (context := Levels order.length layout.width (sources compiled).length ::
          Sources (sources compiled).length :: outer) layout.width wide).eval
        (levelsAt compiled layout order wide input, sourcesAt compiled input, input) =
      fun entry => Layout.start indicator entry.1.val :=
    funext fun entry => baseTerm_eval layout.width wide _ entry
  rw [unfolded, positions_eval, started, folded]

/-- The fold's value at a root's entry. -/
def rootTerm (wide : 0 < layout.width) (index : Nat) :
    Term (Vector layout.width :: outer) Weight :=
  read (var (vector_total _) .head) (position layout.width wide (layout.rootAt index))

theorem rootTerm_eval (wide : 0 < layout.width) (index : Nat)
    (vector : (Vector layout.width).denote base) (input : Env base outer) :
    (rootTerm (outer := outer) layout wide index).eval (vector, input) =
      vector (slot layout.width wide (layout.rootAt index)) := by
  rw [rootTerm, read_eval, var_eval, position_eval]
  rfl

/-- The fold's vector holds the diagram's count at every root. -/
theorem vector_root (diagram : Diagram) (roots : Array Nat)
    (environment : FirstOrderContext outer) (wide : 0 < layout.width)
    (reads : layout.Reads diagram order roots) (valid : diagram.Valid order) (nodup : order.Nodup)
    (input : Env base outer) (index : Nat) (bound : index < roots.size) :
    (vector compiled layout order environment wide).eval input
        (slot layout.width wide (layout.rootAt index)) =
      diagram.countAt NNReal.semiring order (weights compiled input) indicator
        (roots.getD index 0) := by
  rw [vector_eval compiled layout order environment wide
    (fun level below place within =>
      have step := reads.step level order[level] (List.getElem?_eq_getElem below) place within
      ⟨step.1, step.2.1⟩)]
  have placed : (slot layout.width wide (layout.rootAt index)).1.val = layout.rootAt index :=
    Nat.mod_eq_of_lt (reads.root index bound).1
  rw [placed]
  exact Layout.rows_root NNReal.semiring (weights compiled input) indicator diagram order layout
    roots reads valid nodup index bound

/-- The count as code, with what is read from the vector. -/
def countCode (wide : 0 < layout.width) (final : Term (Vector layout.width :: outer) ty) :
    outer ⊢ Prob ty :=
  ch% do
    let weights ← vectorCode compiled layout order wide
    return final.value weights

/-- `countCode` as deterministic code. -/
noncomputable def count (environment : FirstOrderContext outer) (result : FirstOrder ty)
    (wide : 0 < layout.width) (final : Term (Vector layout.width :: outer) ty) :
    ChurchCode environment result where
  code := countCode compiled layout order wide final
  eval input := final.eval ((vector compiled layout order environment wide).eval input, input)
  meaning :=
    ((vector compiled layout order environment wide).bind
      (church final _ result).toChurchCode).meaning
  law :=
    ((vector compiled layout order environment wide).bind (church final _ result).toChurchCode).law

end Fold

/-! ### A checked table's counts -/

/-- The diagram's roots for some outcomes' accepting operations, in the order
the outcomes are listed. -/
def rootsOf (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) : Array Nat :=
  (listed.map fun pattern => compilation.rootAt (compiled.accept pattern)).toArray

theorem rootsOf_size (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) : (rootsOf compiled compilation listed).size = listed.length := by
  rw [rootsOf, List.size_toArray, List.length_map]

theorem rootsOf_getD (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) (index : Nat) (bound : index < listed.length) :
    (rootsOf compiled compilation listed).getD index 0 =
      compilation.rootAt (compiled.accept listed[index]) := by
  rw [rootsOf, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_eq_getElem bound]
  rfl

/-- The layout a compilation's count at some outcomes is delivered over. -/
def layoutOf (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) : Layout :=
  Layout.ofCompilation compilation (rootsOf compiled compilation listed)

theorem layoutOf_wide (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) : 0 < (layoutOf compiled compilation listed).width :=
  Layout.ofCompilation_wide _ _

/-- The count at one listed outcome, read from the fold's vector. -/
def outcomeTerm (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) (pattern : List Bool) :
    Term (Vector (layoutOf compiled compilation listed).width :: outer) Weight :=
  rootTerm (layoutOf compiled compilation listed) (layoutOf_wide compiled compilation listed)
    (listed.idxOf pattern)

/-- The fold's vector over a compilation at some outcomes. -/
noncomputable def vectorOf (compiled : Compile.Compiled outer) (compilation : Compilation)
    (listed : List (List Bool)) (environment : FirstOrderContext outer) :
    ChurchCode environment (vectorType (layoutOf compiled compilation listed).width) :=
  vector compiled (layoutOf compiled compilation listed) compilation.order environment
    (layoutOf_wide compiled compilation listed)

section Table

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : Fragment source}

/-- The delivered layout reads a checked table's diagram. -/
@[trust_claim] theorem layoutOf_reads (table : Table.CheckedTable fragment)
    (listed : List (List Bool)) :
    (layoutOf fragment.compile table.compilation listed).Reads table.compilation.diagram
      table.compilation.order (rootsOf fragment.compile table.compilation listed) := by
  have valid := checkCompilation_valid table.accepted
  refine Layout.checked_reads _ _ _ _ valid.2.2.1 fun index bound => ?_
  have inside : index < listed.length := by
    rw [rootsOf_size] at bound
    exact bound
  rw [rootsOf_getD _ _ _ _ inside]
  exact table.compilation.rootAt_bound valid _ (fragment.accept_bound _)

/-- What the fold's vector holds for a listed outcome is the table's weight
at it. -/
@[trust_claim] theorem outcome_weight (table : Table.CheckedTable fragment)
    (listed : List (List Bool)) (environment : FirstOrderContext context)
    (input : Env base context) (pattern : List Bool) (member : pattern ∈ listed) :
    ENNReal.finite ((outcomeTerm fragment.compile table.compilation listed pattern).eval
        ((vectorOf fragment.compile table.compilation listed environment).eval input, input)) =
      table.weight input pattern := by
  have valid := checkCompilation_valid table.accepted
  have permutation := List.isPerm_iff.mp valid.2.1
  have nodup := permutation.nodup_iff.mpr List.nodup_range
  have inside := List.idxOf_lt_length_of_mem member
  have bound : listed.idxOf pattern < (rootsOf fragment.compile table.compilation listed).size := by
    rw [rootsOf_size]
    exact inside
  rw [outcomeTerm, rootTerm_eval, vectorOf,
    vector_root fragment.compile _ table.compilation.order table.compilation.diagram _ environment
      _ (layoutOf_reads table listed) valid.2.2.1 nodup input _ bound,
    rootsOf_getD _ _ _ _ inside, List.getElem_idxOf]
  exact count_weight table input pattern

end Table

/-! ### Both masses of a Boolean program -/

def massesFinal (compiled : Compile.Compiled outer) (compilation : Compilation) :
    Term (Vector (layoutOf compiled compilation [[false], [true]]).width :: outer) Pair :=
  .pair (outcomeTerm compiled compilation [[false], [true]] [false])
    (outcomeTerm compiled compilation [[false], [true]] [true])

/-- Both masses of a Boolean program, as a fold over its diagram. -/
def massesCode (compiled : Compile.Compiled outer) (compilation : Compilation) :
    outer ⊢ Prob Pair :=
  countCode compiled (layoutOf compiled compilation [[false], [true]]) compilation.order
    (layoutOf_wide compiled compilation [[false], [true]]) (massesFinal compiled compilation)

noncomputable def masses (compiled : Compile.Compiled outer) (compilation : Compilation)
    (environment : FirstOrderContext outer) (result : FirstOrder Pair) :
    ChurchCode environment result :=
  count compiled (layoutOf compiled compilation [[false], [true]]) compilation.order environment
    result (layoutOf_wide compiled compilation [[false], [true]])
    (massesFinal compiled compilation)

section Masses

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : Fragment source}

/-- The fold's two masses are the table's exact weights of false and true. -/
@[trust_claim] theorem masses_weight (table : Table.CheckedTable fragment)
    (environment : FirstOrderContext context) (result : FirstOrder Pair)
    (input : Env base context) :
    (ENNReal.finite ((masses fragment.compile table.compilation environment result).eval input).1,
      ENNReal.finite
        ((masses fragment.compile table.compilation environment result).eval input).2) =
      (table.weight input [false], table.weight input [true]) := by
  change (ENNReal.finite ((massesFinal fragment.compile table.compilation).eval _).1,
    ENNReal.finite ((massesFinal fragment.compile table.compilation).eval _).2) = _
  rw [massesFinal, Term.pair_eval]
  exact Prod.ext
    (outcome_weight table [[false], [true]] environment input [false] (by decide))
    (outcome_weight table [[false], [true]] environment input [true] (by decide))

end Masses

/-! ### Every outcome's mass -/

/-- The count at the outcome bound at the head: one test for each Boolean
selects the outcome's entry of the vector. -/
def outcomeAt {ty : Ty} (shape : Fragment.Shape ty) (compiled : Compile.Compiled outer)
    (compilation : Compilation) :
    Term (ty :: Vector (layoutOf compiled compilation (patterns shape.width)).width :: outer)
      Weight :=
  select shape (point shape _) fun pattern =>
    (outcomeTerm compiled compilation (patterns shape.width) pattern).rename (Renaming.weaken ty)

def tableFinal {ty : Ty} (shape : Fragment.Shape ty) (compiled : Compile.Compiled outer)
    (compilation : Compilation) :
    Term (Vector (layoutOf compiled compilation (patterns shape.width)).width :: outer)
      ((space shape).Dense Weight) :=
  ⟨(space shape).tabulate (outcomeAt shape compiled compilation).value,
    (space shape).tabulate_pure rfl (outcomeAt shape compiled compilation).pure⟩

/-- Every outcome's mass as one dense table, by a fold over the diagram. -/
def tableCode {ty : Ty} (shape : Fragment.Shape ty) (compiled : Compile.Compiled outer)
    (compilation : Compilation) : outer ⊢ Prob ((space shape).Dense Weight) :=
  countCode compiled (layoutOf compiled compilation (patterns shape.width)) compilation.order
    (layoutOf_wide compiled compilation (patterns shape.width))
    (tableFinal shape compiled compilation)

noncomputable def dense {ty : Ty} (shape : Fragment.Shape ty) (compiled : Compile.Compiled outer)
    (compilation : Compilation) (environment : FirstOrderContext outer)
    (result : FirstOrder ((space shape).Dense Weight)) : ChurchCode environment result :=
  count compiled (layoutOf compiled compilation (patterns shape.width)) compilation.order
    environment result (layoutOf_wide compiled compilation (patterns shape.width))
    (tableFinal shape compiled compilation)

section Dense

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Code context grade ty}
  {fragment : Fragment source}

/-- The fold's table holds the fragment's exact weight at every outcome. -/
@[trust_claim] theorem dense_weight (table : Table.CheckedTable fragment)
    (environment : FirstOrderContext context)
    (result : FirstOrder ((space fragment.shape).Dense Weight)) (input : Env base context)
    (value : ty.denote base) :
    ENNReal.finite ((space fragment.shape).read base
        ((dense fragment.shape fragment.compile table.compilation environment result).eval input)
        value) =
      table.weight input (fragment.shape.bits value) := by
  change ENNReal.finite ((space fragment.shape).read base
    ((tableFinal fragment.shape fragment.compile table.compilation).eval _) value) = _
  rw [tableFinal]
  refine (congrArg ENNReal.finite (((space fragment.shape).eval_tabulate base rfl
    (outcomeAt fragment.shape fragment.compile table.compilation).pure _ value).trans ?_)).trans
    (outcome_weight table (patterns fragment.shape.width) environment input
      (fragment.shape.bits value)
      (mem_patterns _ _ (fragment.shape.bits_length value)))
  refine (select_eval fragment.shape (point fragment.shape _) _ _).trans ?_
  rw [Term.rename_eval, Renaming.eval_weaken]
  have held : ∀ (inner : Ctx) (rest : Env base inner),
      (point fragment.shape inner).eval (value, rest) = value := by
    intro inner rest
    simp only [Term.eval, point, phrase_eval, Var.get]
  rw [held]
  rfl

end Dense

end RePPL.Inference.Circuits.Discrete.Fold

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
