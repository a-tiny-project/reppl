module

public import RePPL.Inference.Circuits.Discrete.Fragment
public import Probability.Inference.KnowledgeCompilation.Measure
public import Probability.Measure.Integral.Lebesgue.Algebra
public import Probability.Measure.Uniform
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Run

open Probability.Discrete
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type
open Carrier.Base (base)
open Fragment (position)

/-! A fragment's circuit has one Boolean input per draw, one per score leaf,
and one per coordinate of the environment outside the fragment. This file
states what each input weighs, how a fragment reads an assignment of its
inputs, and the finite sum that the assignments add up to. -/

/-- How a fragment's context sits over the context outside it. A fragment binds
only Booleans and units, so every interval and weight variable it reads lies
outside it, and the frame names that outside variable. -/
@[trust_claim] structure Frame (context outer : Ctx) where
  restrict : Env base context → Env base outer
  interval : Var context (ty% 𝕀) → Var outer (ty% 𝕀)
  weight : Var context (ty% ℝ≥0) → Var outer (ty% ℝ≥0)
  interval_get : ∀ bound environment,
    (interval bound).get base (restrict environment) = bound.get base environment
  weight_get : ∀ bound environment,
    (weight bound).get base (restrict environment) = bound.get base environment

namespace Frame

/-- The context outside a fragment frames itself. -/
def root (outer : Ctx) : Frame outer outer where
  restrict := id
  interval := id
  weight := id
  interval_get := fun _ _ => rfl
  weight_get := fun _ _ => rfl

/-- Enter a Boolean binder. -/
def bool {context outer : Ctx} (frame : Frame context outer) : Frame (.bool :: context) outer where
  restrict := fun environment => frame.restrict environment.2
  interval := fun
    | .tail bound => frame.interval bound
  weight := fun
    | .tail bound => frame.weight bound
  interval_get := fun
    | .tail bound, environment => frame.interval_get bound environment.2
  weight_get := fun
    | .tail bound, environment => frame.weight_get bound environment.2

/-- Enter a unit binder. -/
def unit {context outer : Ctx} (frame : Frame context outer) : Frame (.unit :: context) outer where
  restrict := fun environment => frame.restrict environment.2
  interval := fun
    | .tail bound => frame.interval bound
  weight := fun
    | .tail bound => frame.weight bound
  interval_get := fun
    | .tail bound, environment => frame.interval_get bound environment.2
  weight_get := fun
    | .tail bound, environment => frame.weight_get bound environment.2

/-- Enter the binder of a drawn lane. -/
def lane {context outer : Ctx} {count : Nat} (frame : Frame context outer) :
    Frame (Ty.index [count] :: context) outer where
  restrict := fun environment => frame.restrict environment.2
  interval := fun
    | .tail bound => frame.interval bound
  weight := fun
    | .tail bound => frame.weight bound
  interval_get := fun
    | .tail bound, environment => frame.interval_get bound environment.2
  weight_get := fun
    | .tail bound, environment => frame.weight_get bound environment.2

end Frame

/-- What a circuit input stands for. A draw weighs its two outcomes by the
threshold law. A score leaf weighs one and its weight, and the fragment forces
it to the leaf's path condition. A boundary input carries one coordinate of the
environment outside the fragment, with all its weight on that coordinate's
Boolean, so the circuit never depends on the environment. -/
@[trust_claim] inductive Input (outer : Ctx) where
  | draw (threshold : RatIn .unitInterval ⊕ Var outer (ty% 𝕀))
  | leaf (weight : RatIn .nonneg ⊕ Var outer (ty% ℝ≥0))
  | boundary (position : Nat)

/-- The law of a flip at a threshold: Uniform pushed through the comparison. -/
@[trust_claim] noncomputable def thresholdLaw (threshold : UnitInterval) :
    Measure (Space.discrete Bool) :=
  uniform01.map (unitThreshold threshold) (unitThreshold_measurable threshold)

/-- A flip's two masses add up to one. -/
@[trust_claim] theorem thresholdLaw_normalized (threshold : UnitInterval) :
    ENNReal.add (thresholdLaw threshold (Set.singleton false))
        (thresholdLaw threshold (Set.singleton true)) = ENNReal.one := by
  have probability : Measure.IsProbability (thresholdLaw threshold) :=
    uniform01_isProbability.map _ (unitThreshold_measurable threshold)
  have split := lintegral_bool (thresholdLaw threshold) (fun _ => ENNReal.one)
  rw [lintegral_const, ENNReal.one_mul, probability.univ_eq_one, ENNReal.mul_one,
    ENNReal.mul_one] at split
  exact split.symm

/-- The Boolean a coordinate of an environment carries: its value when it is a
Boolean, and false otherwise. -/
def headBool : (ty : Ty) → ty.denote base → Bool
  | .bool, value => value
  | _, _ => false

/-- The Boolean at each position of an environment, false past its end. -/
@[trust_claim] def boundaryTarget : (outer : Ctx) → Env base outer → Nat → Bool
  | [], _, _ => false
  | ty :: _, environment, 0 => headBool ty environment.1
  | _ :: rest, environment, position + 1 => boundaryTarget rest environment.2 position

/-- Every Boolean variable reads its own position's target. -/
@[trust_claim] theorem boundaryTarget_var :
    {outer : Ctx} →
      (bound : Var outer (ty% 𝔹)) →
      (environment : Env base outer) →
      boundaryTarget outer environment (position bound) = bound.get base environment
  | _, .head, _ => rfl
  | _, .tail bound, environment => boundaryTarget_var bound environment.2

/-- The weights that put all mass on one Boolean. -/
noncomputable def forcedWeights (value : Bool) : ENNReal × ENNReal :=
  if value then (ENNReal.zero, ENNReal.one) else (ENNReal.one, ENNReal.zero)

/-- The false and true weights of an input in the environment outside the
fragment. -/
@[trust_claim] noncomputable def Input.weights {outer : Ctx} :
    Input outer → Env base outer → ENNReal × ENNReal
  | .draw (.inl given), _ =>
      (thresholdLaw (Carrier.Uniform.intervalLiteral given) (Set.singleton false),
        thresholdLaw (Carrier.Uniform.intervalLiteral given) (Set.singleton true))
  | .draw (.inr bound), environment =>
      (thresholdLaw (bound.get base environment) (Set.singleton false),
        thresholdLaw (bound.get base environment) (Set.singleton true))
  | .leaf (.inl given), _ =>
      (ENNReal.one,
        ENNReal.finite (⟨base.rat given.val, base.rat_mem given.property⟩ : base.Refined .nonneg))
  | .leaf (.inr bound), environment => (ENNReal.one, ENNReal.finite (bound.get base environment))
  | .boundary position, environment => forcedWeights (boundaryTarget outer environment position)

/-- Draws and boundary inputs weigh one in total. Score leaves are the only
inputs that do not. -/
def Input.normalizing {outer : Ctx} : Input outer → Bool
  | .leaf _ => false
  | _ => true

@[trust_claim] theorem Input.normalized {outer : Ctx} (input : Input outer)
    (environment : Env base outer) (normalizing : input.normalizing = true) :
    ENNReal.add (input.weights environment).1 (input.weights environment).2 = ENNReal.one := by
  cases input with
  | draw threshold => cases threshold <;> exact thresholdLaw_normalized _
  | leaf weight => exact Bool.noConfusion normalizing
  | boundary position =>
      change ENNReal.add (forcedWeights _).1 (forcedWeights _).2 = ENNReal.one
      cases boundaryTarget outer environment position
      · exact ENNReal.add_zero ENNReal.one
      · exact ENNReal.zero_add ENNReal.one

/-- The weights of consecutive inputs from an offset are theirs in an
environment. -/
@[trust_claim] def Matches {outer : Ctx} (weights : Weights ENNReal)
    (environment : Env base outer) : Nat → List (Input outer) → Prop
  | _, [] => True
  | offset, input :: rest =>
      weights offset = input.weights environment ∧ Matches weights environment (offset + 1) rest

@[trust_claim] theorem Matches.append {outer : Ctx} {weights : Weights ENNReal}
    {environment : Env base outer} (first second : List (Input outer)) (offset : Nat) :
    Matches weights environment offset (first ++ second) ↔
      Matches weights environment offset first ∧
        Matches weights environment (offset + first.length) second := by
  induction first generalizing offset with
  | nil => simp [Matches]
  | cons input rest induction =>
      rw [List.cons_append, List.length_cons,
        show offset + (rest.length + 1) = offset + 1 + rest.length by omega]
      simp only [Matches, induction, and_assoc]

/-- Inputs that each weigh one in total weigh one at every summed key. -/
@[trust_claim] theorem Matches.normalized {outer : Ctx} {weights : Weights ENNReal}
    {environment : Env base outer} :
    (inputs : List (Input outer)) →
      (offset : Nat) →
      Matches weights environment offset inputs →
      (∀ input, input ∈ inputs → input.normalizing = true) →
      ∀ key,
        key ∈ List.range' offset inputs.length →
          ENNReal.semiring.additive.add (weights key).1 (weights key).2 =
            ENNReal.semiring.multiplicative.one
  | [], _, _, _, key, member => by simp at member
  | input :: rest, offset, matching, normalizing, key, member => by
      rw [List.length_cons, List.range'_succ] at member
      rcases List.mem_cons.mp member with same | later
      · subst key
        rw [matching.1]
        exact input.normalized environment (normalizing input List.mem_cons_self)
      · exact Matches.normalized rest (offset + 1) matching.2
          (fun other inside => normalizing other (List.mem_cons_of_mem _ inside)) key later

/-- One lane's test in the scan of a row of weights: a lane taken or passed
whatever is drawn, or a flip at a threshold. -/
inductive Stick where
  | fixed (taken : Bool)
  | drawn (threshold : RatIn .unitInterval)

namespace Stick

/-- A rational as a threshold, zero when it lies outside the unit interval. -/
def interval (value : Rat) : RatIn .unitInterval :=
  if holds : Domain.unitInterval.HoldsRat value = true then ⟨value, holds⟩
  else ⟨0, by decide +kernel⟩

/-- The test of a lane that weighs `weight` before lanes that weigh `later` in
total: taken at once when nothing follows, passed at once when it weighs
nothing, and otherwise a flip at its share of what is left. A flip at zero or
one is therefore a constant and allocates no input. -/
def test (weight later : Rat) : Stick :=
  if later = 0 then .fixed true
  else if weight = 0 then .fixed false
  else .drawn (interval (weight / (weight + later)))

/-- The total of a row and the tests of its lanes. -/
def scan : List Rat → Rat × List Stick
  | [] => (0, [])
  | weight :: rest =>
      let later := scan rest
      (weight + later.1, test weight later.1 :: later.2)

/-- The tests of a row's lanes, in lane order. The lane drawn is the first
whose test holds. A row of total zero is read as one of equal weights, as the
categorical code reads it. -/
def row (weights : List Rat) : List Stick :=
  if (scan weights).1 = 0 then (scan (weights.map fun _ => 1)).2 else (scan weights).2

/-- The tests of a literal row. -/
def ofRow {count : Nat} (weights : Fin count → RatIn .nonneg) : List Stick :=
  row ((List.finRange count).map fun lane => (weights lane).val)

/-- The number of inputs a scan allocates: one per flip before the first lane
taken at once. -/
def width : List Stick → Nat
  | [] => 0
  | .fixed true :: _ => 0
  | .fixed false :: rest => width rest
  | .drawn _ :: rest => width rest + 1

/-- A scan's inputs, in lane order. -/
def inputs {outer : Ctx} : List Stick → List (Input outer)
  | [] => []
  | .fixed true :: _ => []
  | .fixed false :: rest => inputs rest
  | .drawn threshold :: rest => .draw (.inl threshold) :: inputs rest

theorem inputs_length {outer : Ctx} :
    (sticks : List Stick) → (inputs (outer := outer) sticks).length = width sticks
  | [] => rfl
  | .fixed true :: _ => rfl
  | .fixed false :: rest => inputs_length rest
  | .drawn _ :: rest => congrArg (· + 1) (inputs_length rest)

theorem normalizing {outer : Ctx} :
    (sticks : List Stick) → ∀ input, input ∈ inputs (outer := outer) sticks →
      input.normalizing = true
  | [], _, member => nomatch member
  | .fixed true :: _, _, member => nomatch member
  | .fixed false :: rest, input, member => normalizing rest input member
  | .drawn _ :: rest, input, member => by
      rcases List.mem_cons.mp member with same | later
      · subst input
        rfl
      · exact normalizing rest input later

/-- The lane a scan draws from an assignment of its inputs, counting from
`current`: the first lane whose test holds. -/
def lane : List Stick → Nat → (Nat → Bool) → Nat → Nat
  | [], _, _, current => current
  | .fixed true :: _, _, _, current => current
  | .fixed false :: rest, offset, assignment, current => lane rest offset assignment (current + 1)
  | .drawn _ :: rest, offset, assignment, current =>
      cond (assignment offset) current (lane rest (offset + 1) assignment (current + 1))

/-- A scan reads only its own inputs. -/
theorem lane_congr :
    (sticks : List Stick) → (offset : Nat) → (first second : Nat → Bool) →
      (∀ key, offset ≤ key → key < offset + width sticks → first key = second key) →
      (current : Nat) → lane sticks offset first current = lane sticks offset second current
  | [], _, _, _, _, _ => rfl
  | .fixed true :: _, _, _, _, _, _ => rfl
  | .fixed false :: rest, offset, first, second, agree, current =>
      lane_congr rest offset first second agree (current + 1)
  | .drawn _ :: rest, offset, first, second, agree, current => by
      simp only [width] at agree
      simp only [lane]
      rw [agree offset (Nat.le_refl _) (by omega),
        lane_congr rest (offset + 1) first second
          (fun key lower upper => agree key (by omega) (by omega)) (current + 1)]

/-- The integral of a payoff over the lane a scan draws, counting from
`current`. -/
noncomputable def integral : List Stick → Nat → (Nat → ENNReal) → ENNReal
  | [], current, payoff => payoff current
  | .fixed true :: _, current, payoff => payoff current
  | .fixed false :: rest, current, payoff => integral rest (current + 1) payoff
  | .drawn threshold :: rest, current, payoff =>
      ENNReal.add
        (ENNReal.mul
          (thresholdLaw (Carrier.Uniform.intervalLiteral threshold) (Set.singleton false))
          (integral rest (current + 1) payoff))
        (ENNReal.mul
          (thresholdLaw (Carrier.Uniform.intervalLiteral threshold) (Set.singleton true))
          (payoff current))

end Stick

namespace Rows

/-- The inputs of a table's scans, one row after another. -/
def width : List (List Stick) → Nat
  | [] => 0
  | row :: rest => Stick.width row + width rest

def inputs {outer : Ctx} : List (List Stick) → List (Input outer)
  | [] => []
  | row :: rest => Stick.inputs row ++ inputs rest

theorem inputs_length {outer : Ctx} :
    (rows : List (List Stick)) → (inputs (outer := outer) rows).length = width rows
  | [] => rfl
  | row :: rest => by
      simp only [inputs, width, List.length_append, Stick.inputs_length, inputs_length rest]

theorem normalizing {outer : Ctx} :
    (rows : List (List Stick)) → ∀ input, input ∈ inputs (outer := outer) rows →
      input.normalizing = true
  | [], _, member => nomatch member
  | row :: rest, input, member =>
      (List.mem_append.mp member).elim (Stick.normalizing row input) (normalizing rest input)

/-- The lane the row at `position` draws. Every row has its own inputs, and
the rows before it are read past. -/
def lane : List (List Stick) → Nat → (Nat → Bool) → Nat → Nat
  | [], _, _, _ => 0
  | row :: _, offset, assignment, 0 => Stick.lane row offset assignment 0
  | row :: rest, offset, assignment, position + 1 =>
      lane rest (offset + Stick.width row) assignment position

theorem lane_congr :
    (rows : List (List Stick)) → (offset : Nat) → (first second : Nat → Bool) →
      (∀ key, offset ≤ key → key < offset + width rows → first key = second key) →
      (position : Nat) → lane rows offset first position = lane rows offset second position
  | [], _, _, _, _, _ => rfl
  | row :: _, offset, first, second, agree, 0 =>
      Stick.lane_congr row offset first second
        (fun key lower upper => agree key lower (by simp only [width]; omega)) 0
  | row :: rest, offset, first, second, agree, position + 1 =>
      lane_congr rest (offset + Stick.width row) first second
        (fun key lower upper => agree key (by omega) (by simp only [width]; omega)) position

end Rows

namespace Table

/-- Every literal a table can read, in row-major order of the values it is read
at. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.candidates {depth : Nat}
    {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} : Fragment.Table depth form value → List form.Carrier
  | .literal _ given => [given]
  | .lookup (extent := extent) table _ =>
      table.candidates.flatMap fun tensor =>
        (List.finRange extent).map fun coordinate => tensor coordinate

/-- The number of literals a table can read. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.count {depth : Nat}
    {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} : Fragment.Table depth form value → Nat
  | .literal _ _ => 1
  | .lookup (extent := extent) table _ => table.count * extent

/-- Where the literal a table reads sits among its candidates. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.position {depth : Nat}
    {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} : Fragment.Table depth form value → Fragment.Valuation context → Nat
  | .literal _ _, _ => 0
  | .lookup (extent := extent) table index, valuation =>
      table.position valuation * extent + (index.eval valuation).1.val

theorem length_flatMap_const {first second : Type} (function : first → List second)
    (size : Nat) (same : ∀ item, (function item).length = size) :
    (items : List first) → (items.flatMap function).length = items.length * size
  | [] => by simp
  | item :: rest => by
      rw [List.flatMap_cons, List.length_append, same, length_flatMap_const function size same rest,
        List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.candidates_length
    {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} (table : Fragment.Table depth form value) :
    table.candidates.length = table.count := by
  induction table with
  | literal _ _ => rfl
  | @lookup extent _ _ _ _ _ table _ inner =>
      simp only [Fragment.Table.candidates, Fragment.Table.count]
      rw [length_flatMap_const _ extent (fun _ => by simp), inner]

theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.position_lt
    {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} (table : Fragment.Table depth form value)
    (valuation : Fragment.Valuation context) : table.position valuation < table.count := by
  induction table with
  | literal _ _ => exact Nat.zero_lt_one
  | @lookup extent _ _ _ _ _ table index inner =>
      simp only [Fragment.Table.position, Fragment.Table.count]
      have grown := Nat.mul_le_mul_right extent (Nat.succ_le_of_lt inner)
      rw [Nat.succ_mul] at grown
      have below := (index.eval valuation).1.isLt
      omega

theorem getElem?_flatMap_const {first second : Type} (function : first → List second)
    (size : Nat) (same : ∀ item, (function item).length = size) :
    (items : List first) → (group coordinate : Nat) → coordinate < size →
      (items.flatMap function)[group * size + coordinate]? =
        (items[group]?).bind fun item => (function item)[coordinate]?
  | [], _, _, _ => by simp
  | item :: rest, 0, coordinate, inside => by
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left (by rw [same]; exact inside)]
      rfl
  | item :: rest, group + 1, coordinate, inside => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [same, Nat.succ_mul]; omega), same,
        show (group + 1) * size + coordinate - size = group * size + coordinate by
          rw [Nat.succ_mul]; omega,
        getElem?_flatMap_const function size same rest group coordinate inside]
      rfl

/-- The literal a table reads sits at its position among the candidates. -/
theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.candidates_position
    {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace} {form : LiteralForm place ty}
    {value : context ⊢ ty} (table : Fragment.Table depth form value)
    (valuation : Fragment.Valuation context) :
    table.candidates[table.position valuation]? = some (table.pick valuation) := by
  induction table with
  | literal _ _ => rfl
  | @lookup extent _ _ _ _ _ table index inner =>
      simp only [Fragment.Table.candidates, Fragment.Table.position, Fragment.Table.pick]
      rw [getElem?_flatMap_const _ extent (fun _ => by simp) _ _ _ (index.eval valuation).1.isLt,
        inner]
      simp

/-- The scans of the rows a draw's table can read. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.rows {depth : Nat}
    {context : Ctx} {count : Nat} {place : LiteralPlace}
    {weights : context ⊢ Ty.tensor [count] (.real .nonneg)}
    (table : Fragment.Table depth (Fragment.rowForm place count) weights) : List (List Stick) :=
  table.candidates.map fun row => Stick.ofRow row

/-- The row at a table's position is the scan of the row the table reads. -/
theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Table.rows_getD {depth : Nat}
    {context : Ctx} {count : Nat} {place : LiteralPlace}
    {weights : context ⊢ Ty.tensor [count] (.real .nonneg)}
    (table : Fragment.Table depth (Fragment.rowForm place count) weights)
    (valuation : Fragment.Valuation context) :
    table.rows.getD (table.position valuation) [] = Stick.ofRow (table.pick valuation) := by
  rw [Fragment.Table.rows, List.getD_eq_getElem?_getD, List.getElem?_map,
    table.candidates_position valuation]
  rfl

end Table

namespace Weight

/-- The number of leaves, one circuit input each. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.width {context : Ctx}
    {depth : Nat} {weight : context ⊢ ℝ≥0} : Fragment.Weight depth weight → Nat
  | .literal _ => 1
  | .parameter _ => 1
  | .ite _ high low => high.width + low.width

/-- The leaves' inputs, in order. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.inputs
    {context outer : Ctx} {depth : Nat} {weight : context ⊢ ℝ≥0} :
    Fragment.Weight depth weight → Frame context outer → List (Input outer)
  | .literal given, _ => [.leaf (.inl given)]
  | .parameter bound, frame => [.leaf (.inr (frame.weight bound))]
  | .ite _ high low, frame => high.inputs frame ++ low.inputs frame

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.inputs_length
    {context outer : Ctx} {depth : Nat} {weight : context ⊢ ℝ≥0}
    (expression : Fragment.Weight depth weight)
    (frame : Frame context outer) : (expression.inputs frame).length = expression.width := by
  induction expression with
  | literal _ => rfl
  | parameter _ => rfl
  | ite _ high low highLength lowLength =>
      simp only [Fragment.Weight.inputs, Fragment.Weight.width, List.length_append, highLength,
        lowLength]

/-- Whether an assignment sets every leaf to its path condition. `active` is
the condition of the path that reached this subtree. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.run {context : Ctx}
    {depth : Nat} {weight : context ⊢ ℝ≥0} :
    Fragment.Weight depth weight → Nat → Fragment.Valuation context → (Nat → Bool) → Bool → Bool
  | .literal _, offset, _, assignment, active => assignment offset == active
  | .parameter _, offset, _, assignment, active => assignment offset == active
  | .ite condition high low, offset, valuation, assignment, active =>
      high.run offset valuation assignment (active && condition.eval valuation) &&
        low.run (offset + high.width) valuation assignment (active && !condition.eval valuation)

/-- A weight reads only its own inputs. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.run_congr
    {context : Ctx} {depth : Nat} {weight : context ⊢ ℝ≥0}
    (expression : Fragment.Weight depth weight) (offset : Nat)
    (valuation : Fragment.Valuation context) (first second : Nat → Bool)
    (agree : ∀ key, offset ≤ key → key < offset + expression.width → first key = second key)
    (active : Bool) :
    expression.run offset valuation first active =
      expression.run offset valuation second active := by
  induction expression generalizing offset active with
  | literal _ =>
      simp only [Fragment.Weight.run,
        agree offset (Nat.le_refl _) (by simp [Fragment.Weight.width])]
  | parameter _ =>
      simp only [Fragment.Weight.run,
        agree offset (Nat.le_refl _) (by simp [Fragment.Weight.width])]
  | ite condition high low highCongr lowCongr =>
      simp only [Fragment.Weight.run, Fragment.Weight.width] at agree ⊢
      rw [highCongr offset (fun key lower upper =>
          agree key lower
            (by omega)),
        lowCongr (offset + high.width) (fun key lower upper => agree key (by omega) (by omega))]

end Weight

namespace Fragment

/-- The number of circuit inputs a fragment allocates. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.width {context : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty} : Fragment.Within depth source → Nat
  | .ret _ => 0
  | .flip _ => 1
  | .bind first body => first.width + body.width
  | .score weight body => weight.width + body.width
  | .branch _ left right => left.width + right.width
  | .lift body => body.width
  | .draw _ table body => Rows.width table.rows + body.width

/-- The fragment's inputs, in the order it allocates them. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.inputs {context outer : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty} :
    Fragment.Within depth source → Frame context outer → List (Input outer)
  | .ret _, _ => []
  | .flip (.literal given), _ => [.draw (.inl given)]
  | .flip (.parameter bound), frame => [.draw (.inr (frame.interval bound))]
  | .bind first body, frame => first.inputs frame ++ body.inputs frame.bool
  | .score weight body, frame => weight.inputs frame ++ body.inputs frame.unit
  | .branch _ left right, frame => left.inputs frame.unit ++ right.inputs frame.unit
  | .lift body, frame => body.inputs frame
  | .draw _ table body, frame => Rows.inputs table.rows ++ body.inputs frame.lane

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.inputs_length
    {context outer : Ctx} {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty}
    (fragment : Fragment.Within depth source) (frame : Frame context outer) :
    (fragment.inputs frame).length = fragment.width := by
  induction fragment generalizing outer with
  | ret _ => rfl
  | flip threshold => cases threshold <;> rfl
  | bind first body firstLength bodyLength =>
      simp only [Fragment.Within.inputs, Fragment.Within.width, List.length_append, firstLength, bodyLength]
  | score weight body bodyLength =>
      simp only [Fragment.Within.inputs, Fragment.Within.width, List.length_append, weight.inputs_length,
        bodyLength]
  | branch _ left right leftLength rightLength =>
      simp only [Fragment.Within.inputs, Fragment.Within.width, List.length_append, leftLength, rightLength]
  | lift body bodyLength => exact bodyLength frame
  | draw _ table body bodyLength =>
      simp only [Fragment.Within.inputs, Fragment.Within.width, List.length_append,
        Rows.inputs_length, bodyLength]

/-- Probability fragments hold no score, so every input they allocate weighs
one in total. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.normalizing
    {context outer : Ctx} {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty}
    (fragment : Fragment.Within depth source) (probability : grade = .prob)
    (frame : Frame context outer) :
    ∀ input, input ∈ fragment.inputs frame → input.normalizing = true := by
  induction fragment generalizing outer with
  | ret _ => intro input member; simp [Fragment.Within.inputs] at member
  | flip threshold =>
      intro input member
      cases threshold <;>
        simp only [Fragment.Within.inputs, List.mem_singleton] at member <;>
        subst input <;>
        rfl
  | @bind _ _ left right _ _ _ first body firstNormal bodyNormal =>
      cases left <;> cases right
      all_goals try exact absurd probability (by decide)
      intro input member
      rcases List.mem_append.mp member with inFirst | inBody
      · exact firstNormal rfl frame input inFirst
      · exact bodyNormal rfl frame.bool input inBody
  | score _ _ _ => exact nomatch probability
  | branch _ left right leftNormal rightNormal =>
      intro input member
      rcases List.mem_append.mp member with inLeft | inRight
      · exact leftNormal rfl frame.unit input inLeft
      · exact rightNormal rfl frame.unit input inRight
  | lift _ _ => exact nomatch probability
  | @draw _ _ _ _ _ _ right _ _ table body bodyNormal =>
      cases right
      all_goals try exact absurd probability (by decide)
      intro input member
      rcases List.mem_append.mp member with inRows | inBody
      · exact Rows.normalizing _ input inRows
      · exact bodyNormal rfl frame.lane input inBody

/-- Read a fragment from an assignment of its inputs: whether every score leaf
takes its path condition, and the value the fragment returns. Booleans bound
before the fragment come from the environment. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.run {context : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty} :
    Fragment.Within depth source → Nat → Fragment.Valuation context → (Nat → Bool) →
      Bool × ty.denote base
  | .ret value, _, valuation, _ => (true, value.eval valuation)
  | .flip _, offset, _, assignment => (true, assignment offset)
  | .bind first body, offset, valuation, assignment =>
      let head := first.run offset valuation assignment
      let tail := body.run (offset + first.width) (valuation.push head.2) assignment
      (head.1 && tail.1, tail.2)
  | .score weight body, offset, valuation, assignment =>
      let tail := body.run (offset + weight.width) valuation.unit assignment
      (weight.run offset valuation assignment true && tail.1, tail.2)
  | .branch condition left right, offset, valuation, assignment =>
      cond (condition.eval valuation) (left.run offset valuation.unit assignment)
        (right.run (offset + left.width) valuation.unit assignment)
  | .lift body, offset, valuation, assignment => body.run offset valuation assignment
  | .draw (count := count) lanes table body, offset, valuation, assignment =>
      body.run (offset + Rows.width table.rows)
        (valuation.lane
          (@Fin.ofNat count lanes
            (Rows.lane table.rows offset assignment (table.position valuation)), ()))
        assignment

/-- The shape of the value a fragment returns, read off the fragment. -/
def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.returned {context : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty} :
    Fragment.Within depth source → Fragment.Shape ty
  | .ret output => output.shape
  | .flip _ => .bool
  | .bind _ body => body.returned
  | .score _ body => body.returned
  | .branch _ left _ => left.returned
  | .lift body => body.returned
  | .draw _ _ body => body.returned

/-- The shape of the value a fragment returns. A type has at most one shape, so this is the
type's, and the fragment is only the evidence that the type has one: a term whose type or form
is written through `shape` reduces without recognizing the program again. -/
@[trust_claim] def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.shape {context : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty}
    (fragment : Fragment.Within depth source) : Fragment.Shape ty :=
  Fragment.Shape.ofType ty ⟨fragment.returned⟩

/-- A return's shape is its output's. -/
theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.shape_ret {context : Ctx}
    {ty : Ty} {depth : Nat} {value : Val context ty} (output : Fragment.Output depth value) :
    (Fragment.Within.ret output).shape = output.shape :=
  Fragment.Shape.unique _ _

/-- A fragment reads only its own inputs. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.run_congr {context : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty}
    (fragment : Fragment.Within depth source)
    (offset : Nat) (valuation : Fragment.Valuation context) (first second : Nat → Bool)
    (agree : ∀ key, offset ≤ key → key < offset + fragment.width → first key = second key) :
    fragment.run offset valuation first = fragment.run offset valuation second := by
  induction fragment generalizing offset with
  | ret _ => rfl
  | flip _ => simp only [Fragment.Within.run, agree offset (Nat.le_refl _) (by simp [Fragment.Within.width])]
  | bind head body headCongr bodyCongr =>
      simp only [Fragment.Within.width] at agree
      simp only [Fragment.Within.run]
      rw [headCongr offset valuation (fun key lower upper => agree key lower (by omega))]
      rw [bodyCongr (offset + head.width) _
          (fun key lower upper => agree key (by omega) (by omega))]
  | score weight body bodyCongr =>
      simp only [Fragment.Within.width] at agree
      simp only [Fragment.Within.run]
      rw [weight.run_congr offset valuation first second
          (fun key lower upper =>
            agree key lower
              (by omega)),
        bodyCongr (offset + weight.width) _
          (fun key lower upper => agree key (by omega) (by omega))]
  | branch condition left right leftCongr rightCongr =>
      simp only [Fragment.Within.width] at agree
      simp only [Fragment.Within.run]
      rw [leftCongr offset _ (fun key lower upper =>
          agree key lower
            (by omega)),
        rightCongr (offset + left.width) _ (fun key lower upper => agree key (by omega) (by omega))]
  | lift body bodyCongr => exact bodyCongr offset valuation agree
  | draw lanes table body bodyCongr =>
      simp only [Fragment.Within.width] at agree
      simp only [Fragment.Within.run]
      rw [Rows.lane_congr table.rows offset first second
          (fun key lower upper => agree key lower (by omega)),
        bodyCongr (offset + Rows.width table.rows) _
          (fun key lower upper => agree key (by omega) (by omega))]

/-- The integral of a payoff against the fragment, computed by its grammar. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.integral
    {context : Ctx} {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty} :
    Fragment.Within depth source → Env base context → (ty.denote base → ENNReal) → ENNReal
  | .ret value, environment, payoff => payoff (value.eval (Fragment.Valuation.of environment))
  | .flip threshold, environment, payoff =>
      ENNReal.add
        (ENNReal.mul (thresholdLaw (threshold.value environment) (Set.singleton false))
          (payoff false))
        (ENNReal.mul (thresholdLaw (threshold.value environment) (Set.singleton true))
          (payoff true))
  | .bind first body, environment, payoff =>
      first.integral environment (fun value => body.integral (value, environment) payoff)
  | .score weight body, environment, payoff =>
      ENNReal.mul (ENNReal.finite (weight.value environment))
        (body.integral ((), environment) payoff)
  | .branch condition left right, environment, payoff =>
      cond (condition.eval (Fragment.Valuation.of environment))
        (left.integral ((), environment) payoff) (right.integral ((), environment) payoff)
  | .lift body, environment, payoff => body.integral environment payoff
  | .draw (count := count) lanes table body, environment, payoff =>
      Stick.integral (Stick.ofRow (table.pick (Fragment.Valuation.of environment))) 0
        (fun lane => body.integral ((@Fin.ofNat count lanes lane, ()), environment) payoff)

end Fragment

/-- A sum of a constant over inputs that each weigh one is the constant. -/
private theorem orderedSum_constant (weights : Weights ENNReal) (order : List Nat)
    (nodup : order.Nodup)
    (normalized : ∀ key,
      key ∈ order →
        ENNReal.semiring.additive.add (weights key).1 (weights key).2 =
          ENNReal.semiring.multiplicative.one)
    (assignment : Nat → Bool) (value : ENNReal) :
    orderedSum ENNReal.semiring weights order assignment (fun _ => value) = value :=
  orderedSum_normalized ENNReal.semiring weights order nodup normalized assignment (fun _ => value)
    (fun _ _ _ _ => rfl)

/-- An assignment the sum over a range reaches agrees below the range. -/
private theorem below_range {offset width : Nat} {input assignment : Nat → Bool}
    (reachable : ∀ key, key ∉ List.range' offset width → input key = assignment key) (key : Nat)
    (below : key < offset) : input key = assignment key := reachable key (fun member => by
  rw [List.mem_range'_1] at member
  omega)

/-- Summing a scan's inputs against a payoff at the lane it draws gives the
scan's integral. -/
theorem Stick.sum {outer : Ctx} (weights : Weights ENNReal) (environment : Env base outer) :
    (sticks : List Stick) → (offset : Nat) →
      Matches weights environment offset (Stick.inputs sticks) →
      (assignment : Nat → Bool) → (current : Nat) → (payoff : Nat → ENNReal) →
      orderedSum ENNReal.semiring weights (List.range' offset (Stick.width sticks)) assignment
          (fun input => payoff (Stick.lane sticks offset input current)) =
        Stick.integral sticks current payoff
  | [], _, _, _, _, _ => rfl
  | .fixed true :: _, _, _, _, _, _ => rfl
  | .fixed false :: rest, offset, matching, assignment, current, payoff =>
      Stick.sum weights environment rest offset matching assignment (current + 1) payoff
  | .drawn threshold :: rest, offset, matching, assignment, current, payoff => by
      have matching : weights offset = (Input.draw (.inl threshold)).weights environment ∧
          Matches weights environment (offset + 1) (Stick.inputs rest) := matching
      have normal := Matches.normalized (Stick.inputs (outer := outer) rest) (offset + 1)
        matching.2 (Stick.normalizing rest)
      rw [Stick.inputs_length] at normal
      have taken : orderedSum ENNReal.semiring weights
            (List.range' (offset + 1) (Stick.width rest)) (assign assignment offset true)
            (fun input => payoff (Stick.lane (.drawn threshold :: rest) offset input current)) =
          payoff current := by
        rw [orderedSum_congr_outside ENNReal.semiring weights _ _ _ (fun _ => payoff current)
          (fun input reachable => by
            have read : input offset = true :=
              (below_range reachable offset (Nat.lt_succ_self _)).trans (by simp [assign])
            change payoff (cond (input offset) current _) = _
            rw [read]
            rfl)]
        exact orderedSum_constant weights _ List.nodup_range' normal _ _
      have passed : orderedSum ENNReal.semiring weights
            (List.range' (offset + 1) (Stick.width rest)) (assign assignment offset false)
            (fun input => payoff (Stick.lane (.drawn threshold :: rest) offset input current)) =
          Stick.integral rest (current + 1) payoff := by
        rw [orderedSum_congr_outside ENNReal.semiring weights _ _ _
          (fun input => payoff (Stick.lane rest (offset + 1) input (current + 1)))
          (fun input reachable => by
            have read : input offset = false :=
              (below_range reachable offset (Nat.lt_succ_self _)).trans (by simp [assign])
            change payoff (cond (input offset) current _) = _
            rw [read]
            rfl)]
        exact Stick.sum weights environment rest (offset + 1) matching.2 _ (current + 1) payoff
      change orderedSum ENNReal.semiring weights (List.range' offset (Stick.width rest + 1))
        assignment _ = _
      rw [List.range'_succ]
      simp only [orderedSum]
      rw [taken, passed, matching.1]
      rfl

/-- Summing every row's inputs against a payoff at the lane one row draws gives
that row's integral: the other rows' inputs weigh one in total. -/
theorem Rows.sum {outer : Ctx} (weights : Weights ENNReal) (environment : Env base outer) :
    (rows : List (List Stick)) → (offset : Nat) →
      Matches weights environment offset (Rows.inputs rows) →
      (assignment : Nat → Bool) → (position : Nat) → position < rows.length →
      (payoff : Nat → ENNReal) →
      orderedSum ENNReal.semiring weights (List.range' offset (Rows.width rows)) assignment
          (fun input => payoff (Rows.lane rows offset input position)) =
        Stick.integral (rows.getD position []) 0 payoff
  | [], _, _, _, _, inside, _ => nomatch inside
  | row :: rest, offset, matching, assignment, 0, _, payoff => by
      have split := (Matches.append (Stick.inputs row) (Rows.inputs rest) offset).mp matching
      rw [Stick.inputs_length] at split
      have normal := Matches.normalized (Rows.inputs (outer := outer) rest)
        (offset + Stick.width row) split.2 (Rows.normalizing rest)
      rw [Rows.inputs_length] at normal
      change orderedSum ENNReal.semiring weights
        (List.range' offset (Stick.width row + Rows.width rest)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _
          (fun head => payoff (Stick.lane row offset head 0)) (fun head => by
            rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
              (fun _ => payoff (Stick.lane row offset head 0))
              (fun input reachable => by
                change payoff (Stick.lane row offset input 0) = _
                rw [Stick.lane_congr row offset input head
                  (fun key _ upper => below_range reachable key upper)])]
            exact orderedSum_constant weights _ List.nodup_range' normal head _)]
      exact Stick.sum weights environment row offset split.1 assignment 0 payoff
  | row :: rest, offset, matching, assignment, position + 1, inside, payoff => by
      have split := (Matches.append (Stick.inputs row) (Rows.inputs rest) offset).mp matching
      rw [Stick.inputs_length] at split
      have normal := Matches.normalized (Stick.inputs (outer := outer) row) offset split.1
        (Stick.normalizing row)
      rw [Stick.inputs_length] at normal
      change orderedSum ENNReal.semiring weights
        (List.range' offset (Stick.width row + Rows.width rest)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append]
      refine (orderedSum_congr ENNReal.semiring weights _ assignment
        (fun head => orderedSum ENNReal.semiring weights
          (List.range' (offset + Stick.width row) (Rows.width rest)) head
          (fun input => payoff (Rows.lane (row :: rest) offset input (position + 1))))
        (fun _ => Stick.integral (rest.getD position []) 0 payoff) (fun head =>
          Rows.sum weights environment rest (offset + Stick.width row) split.2 head position
            (Nat.lt_of_succ_lt_succ inside) payoff)).trans ?_
      exact orderedSum_constant weights _ List.nodup_range' normal assignment _

/-- Summing a weight's leaves against their path conditions gives the weight
on an active path and one elsewhere. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Weight.sum
    {context outer : Ctx} {depth : Nat} {weight : context ⊢ ℝ≥0}
    (expression : Fragment.Weight depth weight)
    (frame : Frame context outer) (weights : Weights ENNReal) (offset : Nat)
    (environment : Env base context)
    (matching : Matches weights (frame.restrict environment) offset (expression.inputs frame))
    (assignment : Nat → Bool) (active : Bool) (value : ENNReal) :
    orderedSum ENNReal.semiring weights (List.range' offset expression.width) assignment
        (fun input =>
          cond (expression.run offset (Fragment.Valuation.of environment) input active) value
            ENNReal.zero) =
      cond active (ENNReal.mul (ENNReal.finite (expression.value environment)) value) value := by
  induction expression generalizing offset assignment active value with
  | literal given =>
      simp only [Fragment.Weight.inputs, Matches] at matching
      simp only [Fragment.Weight.width, List.range'_one, orderedSum, matching.1, Input.weights,
        Fragment.Weight.run, assign, ↓reduceIte, Fragment.Weight.value]
      cases active <;> simp [ENNReal.one_mul, ENNReal.mul_zero, ENNReal.add_zero, ENNReal.zero_add]
  | parameter bound =>
      simp only [Fragment.Weight.inputs, Matches] at matching
      simp only [Fragment.Weight.width, List.range'_one, orderedSum, matching.1, Input.weights,
        frame.weight_get, Fragment.Weight.run, assign, ↓reduceIte, Fragment.Weight.value]
      cases active <;> simp [ENNReal.one_mul, ENNReal.mul_zero, ENNReal.add_zero, ENNReal.zero_add]
  | ite condition high low highSum lowSum =>
      simp only [Fragment.Weight.inputs] at matching
      rw [Matches.append, high.inputs_length] at matching
      let highActive := active && condition.eval (Fragment.Valuation.of environment)
      let lowActive := active && !condition.eval (Fragment.Valuation.of environment)
      have inner : ∀ first : Nat → Bool,
          orderedSum ENNReal.semiring weights (List.range' (offset + high.width) low.width) first
              (fun input =>
                cond
                  ((Fragment.Weight.ite condition high low).run offset
                    (Fragment.Valuation.of environment) input active)
                  value ENNReal.zero) =
            cond (high.run offset (Fragment.Valuation.of environment) first highActive)
              (cond lowActive (ENNReal.mul (ENNReal.finite (low.value environment)) value) value)
              ENNReal.zero := by
        intro first
        rw [orderedSum_congr_outside ENNReal.semiring weights _ first _
            (fun input =>
              cond (high.run offset (Fragment.Valuation.of environment) first highActive)
                (cond
                  (low.run (offset + high.width) (Fragment.Valuation.of environment) input
                    lowActive)
                  value ENNReal.zero)
                ENNReal.zero)
            (fun input reachable => by
              simp only [Fragment.Weight.run]
              rw [high.run_congr offset (Fragment.Valuation.of environment) input first
                  (fun key _ upper => below_range reachable key upper)]
              cases high.run offset (Fragment.Valuation.of environment) first highActive <;> rfl)]
        cases high.run offset (Fragment.Valuation.of environment) first highActive
        · exact orderedSum_zero ENNReal.semiring weights _ first
        · exact lowSum (offset + high.width) matching.2 first lowActive value
      change orderedSum ENNReal.semiring weights
        (List.range' offset (high.width + low.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner,
        highSum offset matching.1 assignment highActive]
      cases active <;>
        cases selected : condition.eval (Fragment.Valuation.of environment) <;>
        simp [highActive, lowActive, Fragment.Weight.value, selected]

/-- The fragment's finite sum: summing its inputs against the indicator of its
guard, weighted by the payoff at its return, gives its integral. -/
@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Fragment.Within.sum {context outer : Ctx}
    {grade : Grade} {ty : Ty} {depth : Nat} {source : Code context grade ty}
    (fragment : Fragment.Within depth source)
    (frame : Frame context outer) (weights : Weights ENNReal) (offset : Nat)
    (environment : Env base context)
    (matching : Matches weights (frame.restrict environment) offset (fragment.inputs frame))
    (assignment : Nat → Bool) (payoff : ty.denote base → ENNReal) :
    orderedSum ENNReal.semiring weights (List.range' offset fragment.width) assignment (fun input =>
        cond (fragment.run offset (Fragment.Valuation.of environment) input).1
          (payoff (fragment.run offset (Fragment.Valuation.of environment) input).2) ENNReal.zero) =
      fragment.integral environment payoff := by
  induction fragment generalizing outer offset assignment with
  | ret value => rfl
  | flip threshold =>
      cases threshold <;>
        simp only [Fragment.Within.inputs, Matches] at matching <;>
        simp only [Fragment.Within.width, List.range'_one, orderedSum, matching.1, Input.weights,
          frame.interval_get, Fragment.Within.run, assign, ↓reduceIte, Fragment.Within.integral,
          Fragment.Threshold.value] <;>
        rfl
  | bind first body firstSum bodySum =>
      simp only [Fragment.Within.inputs] at matching
      rw [Matches.append, first.inputs_length frame] at matching
      have inner : ∀ head : Nat → Bool,
          orderedSum ENNReal.semiring weights (List.range' (offset + first.width) body.width) head
              (fun input =>
                cond
                  ((Fragment.Within.bind first body).run offset (Fragment.Valuation.of environment)
                    input).1
                  (payoff ((Fragment.Within.bind first body).run offset (Fragment.Valuation.of environment)
                    input).2)
                  ENNReal.zero) =
            cond (first.run offset (Fragment.Valuation.of environment) head).1
              (body.integral
                ((first.run offset (Fragment.Valuation.of environment) head).2, environment) payoff)
              ENNReal.zero := by
        intro head
        rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
            (fun input =>
              cond (first.run offset (Fragment.Valuation.of environment) head).1
                (cond
                  (body.run (offset + first.width)
                    (Fragment.Valuation.of
                      ((first.run offset (Fragment.Valuation.of environment) head).2, environment))
                    input).1
                  (payoff (body.run (offset + first.width)
                    (Fragment.Valuation.of
                      ((first.run offset (Fragment.Valuation.of environment) head).2, environment))
                    input).2)
                  ENNReal.zero)
                ENNReal.zero)
            (fun input reachable => by
              simp only [Fragment.Within.run, Fragment.Valuation.of_bool]
              rw [first.run_congr offset (Fragment.Valuation.of environment) input head
                  (fun key _ upper => below_range reachable key upper)]
              cases (first.run offset (Fragment.Valuation.of environment) head).1 <;> rfl)]
        cases (first.run offset (Fragment.Valuation.of environment) head).1
        · exact orderedSum_zero ENNReal.semiring weights _ head
        · exact bodySum frame.bool (offset + first.width)
            ((first.run offset (Fragment.Valuation.of environment) head).2, environment) matching.2
            head payoff
      change orderedSum ENNReal.semiring weights
        (List.range' offset (first.width + body.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
      exact firstSum frame offset environment matching.1 assignment
        (fun value => body.integral (value, environment) payoff)
  | score weight body bodySum =>
      simp only [Fragment.Within.inputs] at matching
      rw [Matches.append, weight.inputs_length frame] at matching
      have inner : ∀ head : Nat → Bool,
          orderedSum ENNReal.semiring weights (List.range' (offset + weight.width) body.width) head
              (fun input =>
                cond
                  ((Fragment.Within.score weight body).run offset (Fragment.Valuation.of environment)
                    input).1
                  (payoff ((Fragment.Within.score weight body).run offset
                    (Fragment.Valuation.of environment) input).2)
                  ENNReal.zero) =
            cond (weight.run offset (Fragment.Valuation.of environment) head true)
              (body.integral ((), environment) payoff) ENNReal.zero := by
        intro head
        rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
            (fun input =>
              cond (weight.run offset (Fragment.Valuation.of environment) head true)
                (cond
                  (body.run (offset + weight.width) (Fragment.Valuation.of environment).unit
                    input).1
                  (payoff (body.run (offset + weight.width) (Fragment.Valuation.of environment).unit
                    input).2)
                  ENNReal.zero)
                ENNReal.zero)
            (fun input reachable => by
              simp only [Fragment.Within.run]
              rw [weight.run_congr offset (Fragment.Valuation.of environment) input head
                  (fun key _ upper => below_range reachable key upper)]
              cases weight.run offset (Fragment.Valuation.of environment) head true <;> rfl)]
        cases weight.run offset (Fragment.Valuation.of environment) head true
        · exact orderedSum_zero ENNReal.semiring weights _ head
        · have tailSum :=
            bodySum frame.unit (offset + weight.width) ((), environment) matching.2 head payoff
          rwa [Fragment.Valuation.of_unit] at tailSum
      change orderedSum ENNReal.semiring weights
        (List.range' offset (weight.width + body.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner,
        weight.sum frame weights offset environment matching.1 assignment true]
      rfl
  | branch condition left right leftSum rightSum =>
      simp only [Fragment.Within.inputs] at matching
      rw [Matches.append, left.inputs_length frame.unit] at matching
      change orderedSum ENNReal.semiring weights
        (List.range' offset (left.width + right.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append]
      cases selected : condition.eval (Fragment.Valuation.of environment)
      · have inner : ∀ head : Nat → Bool,
            orderedSum ENNReal.semiring weights (List.range' (offset + left.width) right.width) head
                (fun input =>
                  cond
                    ((Fragment.Within.branch condition left right).run offset
                      (Fragment.Valuation.of environment) input).1
                    (payoff ((Fragment.Within.branch condition left right).run offset
                      (Fragment.Valuation.of environment) input).2)
                    ENNReal.zero) = right.integral ((), environment) payoff := by
          intro head
          simp only [Fragment.Within.run, selected, Bool.cond_false]
          have tailSum :=
            rightSum frame.unit (offset + left.width) ((), environment) matching.2 head payoff
          rwa [Fragment.Valuation.of_unit] at tailSum
        rw [orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
        simp only [Fragment.Within.integral, selected, Bool.cond_false]
        apply orderedSum_constant weights _ List.nodup_range'
        have normal := Matches.normalized (left.inputs frame.unit) offset matching.1
          (left.normalizing rfl frame.unit)
        rwa [left.inputs_length frame.unit] at normal
      · have inner : ∀ head : Nat → Bool,
            orderedSum ENNReal.semiring weights (List.range' (offset + left.width) right.width) head
                (fun input =>
                  cond
                    ((Fragment.Within.branch condition left right).run offset
                      (Fragment.Valuation.of environment) input).1
                    (payoff ((Fragment.Within.branch condition left right).run offset
                      (Fragment.Valuation.of environment) input).2)
                    ENNReal.zero) =
              cond (left.run offset (Fragment.Valuation.of environment).unit head).1
                (payoff (left.run offset (Fragment.Valuation.of environment).unit head).2)
                ENNReal.zero := by
          intro head
          rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
              (fun _ =>
                cond (left.run offset (Fragment.Valuation.of environment).unit head).1
                  (payoff (left.run offset (Fragment.Valuation.of environment).unit head).2)
                  ENNReal.zero)
              (fun input reachable => by
                simp only [Fragment.Within.run, selected, Bool.cond_true]
                rw [left.run_congr offset _ input head
                    (fun key _ upper => below_range reachable key upper)])]
          apply orderedSum_constant weights _ List.nodup_range'
          have normal := Matches.normalized (right.inputs frame.unit) (offset + left.width)
            matching.2 (right.normalizing rfl frame.unit)
          rwa [right.inputs_length frame.unit] at normal
        rw [orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
        simp only [Fragment.Within.integral, selected, Bool.cond_true]
        have headSum := leftSum frame.unit offset ((), environment) matching.1 assignment payoff
        rwa [Fragment.Valuation.of_unit] at headSum
  | lift body bodySum => exact bodySum frame offset environment matching assignment payoff
  | @draw depth context count lanes place weightsValue right ty bodyCode table body bodySum =>
      simp only [Fragment.Within.inputs] at matching
      rw [Matches.append, Rows.inputs_length] at matching
      have inside : table.position (Fragment.Valuation.of environment) < table.rows.length := by
        rw [Fragment.Table.rows, List.length_map, table.candidates_length]
        exact table.position_lt _
      have inner : ∀ head : Nat → Bool,
          orderedSum ENNReal.semiring weights
              (List.range' (offset + Rows.width table.rows) body.width) head
              (fun input =>
                cond
                  ((Fragment.Within.draw lanes table body).run offset
                    (Fragment.Valuation.of environment) input).1
                  (payoff ((Fragment.Within.draw lanes table body).run offset
                    (Fragment.Valuation.of environment) input).2)
                  ENNReal.zero) =
            body.integral
              ((@Fin.ofNat count lanes
                (Rows.lane table.rows offset head
                  (table.position (Fragment.Valuation.of environment))), ()), environment)
              payoff := by
        intro head
        rw [orderedSum_congr_outside ENNReal.semiring weights _ head _
            (fun input =>
              cond
                (body.run (offset + Rows.width table.rows)
                  (Fragment.Valuation.of
                    ((@Fin.ofNat count lanes
                      (Rows.lane table.rows offset head
                        (table.position (Fragment.Valuation.of environment))), ()),
                      environment))
                  input).1
                (payoff (body.run (offset + Rows.width table.rows)
                  (Fragment.Valuation.of
                    ((@Fin.ofNat count lanes
                      (Rows.lane table.rows offset head
                        (table.position (Fragment.Valuation.of environment))), ()),
                      environment))
                  input).2)
                ENNReal.zero)
            (fun input reachable => by
              simp only [Fragment.Within.run, Fragment.Valuation.of_lane]
              rw [Rows.lane_congr table.rows offset input head
                (fun key _ upper => below_range reachable key upper)])]
        exact bodySum frame.lane (offset + Rows.width table.rows) (_, environment) matching.2
          head payoff
      change orderedSum ENNReal.semiring weights
        (List.range' offset (Rows.width table.rows + body.width)) assignment _ = _
      rw [← List.range'_append_1, orderedSum_append,
        orderedSum_congr ENNReal.semiring weights _ assignment _ _ inner]
      refine (Rows.sum weights (frame.restrict environment) table.rows offset matching.1
        assignment _ inside
        (fun lane => body.integral ((@Fin.ofNat count lanes lane, ()), environment) payoff)).trans ?_
      rw [table.rows_getD]
      rfl

end RePPL.Inference.Circuits.Discrete.Run

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
