module

public import RePPL.Inference.Circuits.Discrete.Compile

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete

open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open Builder

namespace Plain

/-! The compiler's emitters without the proofs they carry. `Fragment.compile`
builds its circuit and the proof of what the circuit means in one recursion,
so a kernel that reduces the circuit carries the proof through every step. The
emitters here take and return operations, their count and references alone,
and `Fragment.compile_plain` states that they emit the compiler's circuit. A
kernel that reduces `circuit` does the work of a fold over a list.

Each emitter that reads an earlier one takes its result as an argument, so a
result is named once where it is used twice.

The emitters cover the whole fragment grammar. -/

/-- A builder's operations, newest first, and their count. -/
structure Build where
  reversed : List Operation
  size : Nat

/-- Append one operation. -/
def Build.push (build : Build) (operation : Operation) : Build :=
  ⟨operation :: build.reversed, build.size + 1⟩

/-- Operations and one reference among them. -/
structure Wire where
  build : Build
  root : Nat

/-- Operations and a list of references among them. -/
structure Lines where
  build : Build
  roots : List Nat

/-- What a fragment emits: operations, its guard, the references of its value,
and the first input after its own. -/
structure Out where
  build : Build
  guard : Nat
  values : List Nat
  offset : Nat

/-- Operations, the reference of a weight's leaves, and the first input after
them. -/
structure Leaf where
  build : Build
  root : Nat
  offset : Nat

/-- Operations and lists of references among them. -/
structure Bunch where
  build : Build
  items : List (List Nat)

/-- The references of the variables in scope, newest first: one for each
variable, and the digits of each finite variable the fragment bound. -/
structure Scope where
  wires : List Nat
  lanes : List (List Nat)

/-- Enter a binder. -/
def Scope.cons (scope : Scope) (reference : Nat) (digits : List Nat) : Scope :=
  ⟨reference :: scope.wires, digits :: scope.lanes⟩

/-- An emitter of one reference, given the variables in scope. -/
abbrev Reader : Type := Scope → Build → Wire

/-- An emitter of a list of references. -/
abbrev Gatherer : Type := Scope → Build → Lines

/-- An emitter of a fragment, given the variables in scope, the guard reached
and the first input free. -/
abbrev Emitter : Type := Scope → Build → Nat → Nat → Out

/-- An emitter of the item a table reads among one per literal it can read. -/
abbrev Selector : Type := List (List Nat) → Scope → Build → Lines

/-- What a builder holds apart from its proofs. -/
def erase {variables : Nat} (builder : Builder variables) : Build :=
  ⟨builder.reversed, builder.size⟩

/-- An emitter of a weight's leaves, given the variables in scope, the guard
reached and the first input free. -/
abbrev Weigher : Type := Scope → Build → Nat → Nat → Leaf

/-- What an emission holds apart from its proofs. -/
def wireOf {variables depth : Nat} {context : Ctx} {input : Builder variables}
    {bindings : Bindings input depth context}
    {meaning : Fragment.Valuation context → (Nat → Bool) → Bool}
    (emitted : Emitted input bindings meaning) : Wire :=
  ⟨erase emitted.builder, emitted.root.val⟩

/-- What a weight's emission holds apart from its proofs, beside the first
input after its own. -/
def leafOf {variables depth : Nat} {context : Ctx} {input : Builder variables}
    {bindings : Bindings input depth context}
    {meaning : Fragment.Valuation context → (Nat → Bool) → Bool}
    (emitted : Emitted input bindings meaning) (offset : Nat) : Leaf :=
  ⟨erase emitted.builder, emitted.root.val, offset⟩

/-- What a bundle holds apart from its proofs. -/
def linesOf {variables depth : Nat} {context : Ctx} {input : Builder variables}
    {bindings : Bindings input depth context}
    {meaning : Fragment.Valuation context → (Nat → Bool) → List Bool}
    (bundle : Compile.Bundle input bindings meaning) : Lines :=
  ⟨erase bundle.builder, bundle.roots⟩

/-- What emitted lists of references hold apart from their proofs. -/
def bunchOf {variables depth : Nat} {context : Ctx} {input : Builder variables}
    {bindings : Bindings input depth context}
    {meaning : Fragment.Valuation context → (Nat → Bool) → List (List Bool)}
    (bundles : Compile.Bundles input bindings meaning) : Bunch :=
  ⟨erase bundles.builder, bundles.items⟩

/-- What a compiled fragment holds apart from its proofs, beside the first
input after its own. -/
def outOf {variables depth : Nat} {context : Ctx} {input : Builder variables}
    {bindings : Bindings input depth context} {ty : Ty}
    {bits : ty.denote Carrier.Base.base → List Bool}
    {meaning : Fragment.Valuation context → (Nat → Bool) → Bool × ty.denote Carrier.Base.base}
    (pair : Compile.Pair input bindings bits meaning) (offset : Nat) : Out :=
  ⟨erase pair.builder, pair.guard.val, pair.values, offset⟩

/-- The references in scope are the bindings': a Boolean variable's one, and a
finite variable's digits. -/
structure Reads {variables depth : Nat} {context : Ctx} {builder : Builder variables}
    (bindings : Bindings builder depth context) (scope : Scope) : Prop where
  bool : ∀ bound : Var context .bool,
    bindings.bool bound = scope.wires.getD (Fragment.position bound) 0
  index : ∀ {count : Nat} (bound : Var context (Ty.index [count])),
    bindings.index bound = scope.lanes.getD (Fragment.position bound) []

theorem Reads.extend {variables depth : Nat} {context : Ctx} {earlier later : Builder variables}
    {bindings : Bindings earlier depth context} {scope : Scope} (reads : Reads bindings scope)
    (extension : Extension earlier later) : Reads (bindings.extend extension) scope :=
  ⟨reads.bool, reads.index⟩

theorem Reads.cons {variables depth : Nat} {context : Ctx} {builder : Builder variables}
    {bindings : Bindings builder depth context} {scope : Scope} (reads : Reads bindings scope)
    (reference : Fin builder.size) (digits : List Nat) (bounded : Bounded builder digits)
    (next : Nat) {ty : Ty} :
    Reads (bindings.cons reference digits bounded next (ty := ty))
      (scope.cons reference.val digits) :=
  ⟨fun bound => by
      cases bound with
      | head => rfl
      | tail bound => exact reads.bool bound,
    fun bound => by
      cases bound with
      | head => rfl
      | tail bound => exact reads.index bound⟩

/-- Emit a constant. -/
def constant (value : Bool) (build : Build) : Wire :=
  ⟨build.push (cond value .truth .falsity), build.size⟩

theorem constant_plain {variables depth : Nat} {context : Ctx} (input : Builder variables)
    (bindings : Bindings input depth context) (value : Bool) :
    wireOf (Emitted.constant input bindings value) = constant value (erase input) := by
  cases value <;> rfl

/-- Emit the conjunction of two references. -/
def conj (left right : Nat) (build : Build) : Wire :=
  ⟨(build.push .falsity).push (.ite left right build.size), build.size + 1⟩

/-- Emit the negation of a reference. -/
def negate (operand : Nat) (build : Build) : Wire :=
  ⟨((build.push .falsity).push .truth).push (.ite operand build.size (build.size + 1)),
    build.size + 2⟩

/-- Emit the equality of two references. -/
def same (left right : Nat) (build : Build) : Wire :=
  ⟨(negate right build).build.push (.ite left right (build.size + 2)), build.size + 3⟩

def sameEnd (head : Nat) (tail : Wire) : Wire :=
  conj head tail.root tail.build

/-- Emit whether two lists of references read the same Booleans. -/
def sameLines : List Nat → List Nat → Build → Wire
  | [], [], build => constant true build
  | [], _ :: _, build => constant false build
  | _ :: _, [], build => constant false build
  | first :: left, second :: right, build =>
      sameEnd (build.size + 3) (sameLines left right (same first second build).build)

theorem same_plain {variables depth : Nat} {context : Ctx} :
    (left right : List Nat) → (input : Builder variables) →
      (bindings : Bindings input depth context) → (leftBounded : Bounded input left) →
      (rightBounded : Bounded input right) →
      sameLines left right (erase input) =
        wireOf (Compile.Bundle.same left right input bindings leftBounded rightBounded)
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | first :: left, second :: right, input, bindings, leftBounded, rightBounded =>
      congrArg (sameEnd (input.size + 3))
        (same_plain left right
          (Emitted.beq input bindings ⟨first, leftBounded.head⟩ ⟨second, rightBounded.head⟩).builder
          (bindings.extend
            (Emitted.beq input bindings ⟨first, leftBounded.head⟩
              ⟨second, rightBounded.head⟩).extension)
          (leftBounded.tail.extend
            (Emitted.beq input bindings ⟨first, leftBounded.head⟩
              ⟨second, rightBounded.head⟩).extension)
          (rightBounded.tail.extend
            (Emitted.beq input bindings ⟨first, leftBounded.head⟩
              ⟨second, rightBounded.head⟩).extension))

/-- A Boolean literal. -/
def literal (value : Bool) : Reader :=
  fun _ build => constant value build

/-- A Boolean variable, by its place among the variables in scope. -/
def lookup (place : Nat) : Reader :=
  fun scope build => ⟨build, scope.wires.getD place 0⟩

/-- A finite variable's digits, by its place among the variables in scope. -/
def lane (place : Nat) : Gatherer :=
  fun scope build => ⟨build, scope.lanes.getD place []⟩

/-- The digits of a constant: references to the two constants. -/
def numeral (bits : List Bool) : Gatherer :=
  fun _ build =>
    ⟨(build.push .falsity).push .truth, Compile.constants build.size (build.size + 1) bits⟩

def equalRight (first : List Nat) (second : Lines) : Wire :=
  sameLines first second.roots second.build

def equalFrom (right : Gatherer) (scope : Scope) (first : Lines) : Wire :=
  equalRight first.roots (right scope first.build)

/-- Whether two finite values are equal. -/
def equal (left right : Gatherer) : Reader :=
  fun scope build => equalFrom right scope (left scope build)

def muxRight (condition left : Nat) (third : Wire) : Wire :=
  ⟨third.build.push (.ite condition left third.root), third.build.size⟩

def muxLeft (right : Reader) (scope : Scope) (condition : Nat) (second : Wire) : Wire :=
  muxRight condition second.root (right scope second.build)

def muxFrom (left right : Reader) (scope : Scope) (first : Wire) : Wire :=
  muxLeft right scope first.root (left scope first.build)

/-- A Boolean conditional. -/
def mux (condition left right : Reader) : Reader :=
  fun scope build => muxFrom left right scope (condition scope build)

def single (wire : Wire) : Lines :=
  ⟨wire.build, [wire.root]⟩

/-- A Boolean as a list of one reference. -/
def one (value : Reader) : Gatherer :=
  fun scope build => single (value scope build)

/-- No reference. -/
def nothing : Gatherer :=
  fun _ build => ⟨build, []⟩

def appendTo (roots : List Nat) (tail : Lines) : Lines :=
  ⟨tail.build, roots ++ tail.roots⟩

def appendFrom (second : Gatherer) (scope : Scope) (head : Lines) : Lines :=
  appendTo head.roots (second scope head.build)

/-- The references of a pair: its first component's, then its second's. -/
def both (first second : Gatherer) : Gatherer :=
  fun scope build => appendFrom second scope (first scope build)

def returnedFrom (active offset : Nat) (lines : Lines) : Out :=
  ⟨lines.build, active, lines.roots, offset⟩

/-- A return. -/
def returned (value : Gatherer) : Emitter :=
  fun scope build active offset => returnedFrom active offset (value scope build)

/-- A flip: the next input. -/
def coin : Emitter :=
  fun _ build active offset => ⟨build.push (.variable offset), active, [build.size], offset + 1⟩

def boundFrom (body : Emitter) (scope : Scope) (head : Out) : Out :=
  body (scope.cons (head.values.headD head.guard) []) head.build head.guard head.offset

/-- A bind of a Boolean. -/
def bound (first body : Emitter) : Emitter :=
  fun scope build active offset => boundFrom body scope (first scope build active offset)

/-- One conditional per pair of references. -/
def muxLines : List Nat → List Nat → Nat → Build → Lines
  | [], _, _, build => ⟨build, []⟩
  | _ :: _, [], _, build => ⟨build, []⟩
  | high :: left, low :: right, condition, build =>
      appendTo [build.size] (muxLines left right condition (build.push (.ite condition high low)))

def branchRight (condition : Nat) (left right : Out) : Out :=
  returnedFrom right.build.size right.offset
    (muxLines left.values right.values condition
      (right.build.push (.ite condition left.guard right.guard)))

def branchLeft (right : Emitter) (scope : Scope) (active condition : Nat) (left : Out) : Out :=
  branchRight condition left (right (scope.cons active []) left.build active left.offset)

def branchFrom (left right : Emitter) (scope : Scope) (active offset : Nat) (tested : Wire) :
    Out :=
  branchLeft right scope active tested.root (left (scope.cons active []) tested.build active offset)

/-- A branch on a Boolean. -/
def branch (condition : Reader) (left right : Emitter) : Emitter :=
  fun scope build active offset =>
    branchFrom left right scope active offset (condition scope build)

/-- A weight's leaf: the next input, constrained to the guard reached. -/
def leaf : Weigher :=
  fun _ build active offset =>
    ⟨(same build.size active (build.push (.variable offset))).build, build.size + 4, offset + 1⟩

def weighEnd (highRoot : Nat) (low : Leaf) : Leaf :=
  ⟨(conj highRoot low.root low.build).build, low.build.size + 1, low.offset⟩

def weighLow (low : Weigher) (scope : Scope) (lowActive : Nat) (high : Leaf) : Leaf :=
  weighEnd high.root (low scope high.build lowActive high.offset)

def weighFrom (high low : Weigher) (scope : Scope) (active offset : Nat) (tested : Wire) :
    Leaf :=
  weighLow low scope (tested.build.size + 2)
    (high scope
      (((tested.build.push .falsity).push (.ite tested.root active tested.build.size)).push
        (.ite tested.root tested.build.size active))
      (tested.build.size + 1) offset)

/-- A weight chosen by a Boolean: each arm's leaves under its own guard. -/
def weigh (condition : Reader) (high low : Weigher) : Weigher :=
  fun scope build active offset => weighFrom high low scope active offset (condition scope build)

def scoredFrom (body : Emitter) (scope : Scope) (active : Nat) (leaves : Leaf) : Out :=
  body (scope.cons (leaves.build.size + 1) []) (conj active leaves.root leaves.build).build
    (leaves.build.size + 1) leaves.offset

/-- A score: the weight's leaves conjoined to the guard of what follows. -/
def scored (weight : Weigher) (body : Emitter) : Emitter :=
  fun scope build active offset =>
    scoredFrom body scope active (weight scope (build.push .truth) build.size offset)

def scanEnd (taken : List Nat) (flip : Nat) (later : Lines) : Lines :=
  muxLines taken later.roots flip later.build

/-- The digits of the lane a row's scan draws: a flip per lane that is neither
taken nor passed whatever is drawn. -/
def scanLines (width count falsity truth : Nat) : List Run.Stick → Nat → Nat → Build → Lines
  | [], _, current, build =>
      ⟨build, Compile.constants falsity truth (Fragment.digits width (current % count))⟩
  | .fixed true :: _, _, current, build =>
      ⟨build, Compile.constants falsity truth (Fragment.digits width (current % count))⟩
  | .fixed false :: rest, offset, current, build =>
      scanLines width count falsity truth rest offset (current + 1) build
  | .drawn _ :: rest, offset, current, build =>
      scanEnd (Compile.constants falsity truth (Fragment.digits width (current % count)))
        build.size
        (scanLines width count falsity truth rest (offset + 1) (current + 1)
          (build.push (.variable offset)))

def consFrom (rest : Build → Bunch) (head : Lines) : Bunch :=
  ⟨(rest head.build).build, head.roots :: (rest head.build).items⟩

/-- Every row's scan, one after another. -/
def rowsLines (width count falsity truth : Nat) : List (List Run.Stick) → Nat → Build → Bunch
  | [], _, build => ⟨build, []⟩
  | row :: rest, offset, build =>
      consFrom (rowsLines width count falsity truth rest (offset + Run.Stick.width row))
        (scanLines width count falsity truth row offset 0 build)

def chooseEnd (bit : Nat) (low : List Nat) (high : Lines) : Lines :=
  muxLines high.roots low bit high.build

def chooseSplit (bit : Nat) (high : Build → Lines) (low : Lines) : Lines :=
  chooseEnd bit low.roots (high low.build)

/-- The item the references of a list of digits choose. -/
def chooseLines : List Nat → List (List Nat) → Build → Lines
  | [], [], build => ⟨build, []⟩
  | [], item :: _, build => ⟨build, item⟩
  | bit :: rest, items, build =>
      if items.length ≤ 2 ^ rest.length then chooseLines rest items build
      else
        chooseSplit bit (chooseLines rest (items.drop (2 ^ rest.length)))
          (chooseLines rest (items.take (2 ^ rest.length)) build)

/-- For every group, the item the digits choose. -/
def eachLines (bits : List Nat) : List (List (List Nat)) → Build → Bunch
  | [], build => ⟨build, []⟩
  | group :: rest, build => consFrom (eachLines bits rest) (chooseLines bits group build)

/-- A literal table: its one item. -/
def chosenLiteral : Selector :=
  fun items _ build => ⟨build, items.headD []⟩

def chosenGroups (inner : Selector) (scope : Scope) (groups : Bunch) : Lines :=
  inner groups.items scope groups.build

def chosenFrom (count extent : Nat) (inner : Selector) (items : List (List Nat)) (scope : Scope)
    (bits : Lines) : Lines :=
  chosenGroups inner scope (eachLines bits.roots (Compile.slices count extent items) bits.build)

/-- A table read at a finite value: its digits choose within each group of the
items the last axis ranges over, and the table beneath chooses among those. -/
def chosenLookup (count extent : Nat) (index : Gatherer) (inner : Selector) : Selector :=
  fun items scope build => chosenFrom count extent inner items scope (index scope build)

def drawTail (body : Emitter) (scope : Scope) (active offset : Nat) (chosen : Lines) : Out :=
  body (scope.cons active chosen.roots) chosen.build active offset

def drawRows (select : Selector) (body : Emitter) (scope : Scope) (active offset : Nat)
    (rows : Bunch) : Out :=
  drawTail body scope active offset (select rows.items scope rows.build)

/-- A draw from a table: every row's scan, the scan of the row the table reads,
and what follows with its digits bound. -/
def draw (count : Nat) (rows : List (List Run.Stick)) (select : Selector) (body : Emitter) :
    Emitter :=
  fun scope build active offset =>
    drawRows select body scope active (offset + Run.Rows.width rows)
      (rowsLines (Fragment.bitWidth count) count build.size (build.size + 1) rows offset
        ((build.push .falsity).push .truth))

/-- The operations that split a guard on one reference. -/
def fork (active bit : Nat) (build : Build) : Build :=
  (conj active (negate bit (conj active bit build).build).root
    (negate bit (conj active bit build).build).build).build

def twice (high low : Build → Lines) (build : Build) : Lines :=
  appendTo (high build).roots (low (high build).build)

/-- One reference per bit pattern of a list of references. -/
def split : List Nat → Nat → Build → Lines
  | [], active, build => ⟨build, [active]⟩
  | bit :: rest, active, build =>
      twice (split rest (build.size + 1)) (split rest (build.size + 6)) (fork active bit build)

/-- One input per variable outside the fragment. -/
def boundary : Nat → Nat → Build → Lines
  | 0, _, build => ⟨build, []⟩
  | count + 1, offset, build =>
      appendTo [build.size] (boundary count (offset + 1) (build.push (.variable offset)))

def finishFrom (variables guard : Nat) (all : Lines) : Circuit :=
  ⟨variables, all.build.reversed.reverse.toArray, all.roots.headD guard⟩

def finish (out : Out) : Circuit :=
  finishFrom out.offset out.guard (split out.values out.guard out.build)

def startFrom (emit : Emitter) (length : Nat) (edge : Lines) : Circuit :=
  finish (emit ⟨edge.roots, []⟩ (edge.build.push .truth) edge.build.size length)

/-- The circuit of a fragment closed over `length` variables. -/
def circuit (length : Nat) (emit : Emitter) : Circuit :=
  startFrom emit length (boundary length 0 ⟨[], 0⟩)

end Plain

namespace Fragment

/-- A finite value's emitter. -/
def Finite.plain {depth : Nat} {context : Ctx} {count : Nat}
    {value : Val context (Ty.index [count])} : Finite depth value → Plain.Gatherer
  | .var bound _ => Plain.lane (position bound)
  | .literal given => Plain.numeral (digits (bitWidth count) given.1.val)

/-- A Boolean's emitter. -/
def Boolean.plain {depth : Nat} {context : Ctx} {value : Val context .bool} :
    Boolean depth value → Plain.Reader
  | .var bound => Plain.lookup (position bound)
  | .literal given => Plain.literal given
  | .ite condition left right => Plain.mux condition.plain left.plain right.plain
  | .equal left right => Plain.equal left.plain right.plain

/-- A return's emitter. -/
def Output.plain {depth : Nat} {context : Ctx} {ty : Ty} {value : Val context ty} :
    Output depth value → Plain.Gatherer
  | .bool expression => Plain.one expression.plain
  | .finite _ expression => expression.plain
  | .unit => Plain.nothing
  | .pair first second => Plain.both first.plain second.plain

/-- A weight's emitter. -/
def Weight.plain {depth : Nat} {context : Ctx} {weight : Val context (.real .nonneg)} :
    Weight depth weight → Plain.Weigher
  | .literal _ => Plain.leaf
  | .parameter _ => Plain.leaf
  | .ite condition high low => Plain.weigh condition.plain high.plain low.plain

/-- A table's emitter of the item it reads. -/
def Table.plain {depth : Nat} {context : Ctx} {ty : Ty} {place : LiteralPlace}
    {form : LiteralForm place ty} {value : Val context ty} :
    Table depth form value → Plain.Selector
  | .literal _ _ => Plain.chosenLiteral
  | .lookup (extent := extent) table index =>
      Plain.chosenLookup table.count extent index.plain table.plain

/-- A fragment's emitter. -/
def Within.plain {depth : Nat} {context : Ctx} {grade : Grade} {ty : Ty}
    {source : Code context grade ty} : Within depth source → Plain.Emitter
  | .ret output => Plain.returned output.plain
  | .flip _ => Plain.coin
  | .bind first body => Plain.bound first.plain body.plain
  | .score weight body => Plain.scored weight.plain body.plain
  | .branch condition left right => Plain.branch condition.plain left.plain right.plain
  | .lift body => body.plain
  | .draw (count := count) _ table body => Plain.draw count table.rows table.plain body.plain

end Fragment

namespace Plain

theorem finite_plain {depth : Nat} {context : Ctx} {variables : Nat} (scope : Scope)
    {count : Nat} :
    {value : Val context (Ty.index [count])} → (expression : Fragment.Finite depth value) →
      (builder : Builder variables) → (bindings : Bindings builder depth context) →
      Reads bindings scope →
      expression.plain scope (erase builder) = linesOf (expression.compile builder bindings)
  | _, .var bound _, builder, _, reads =>
      congrArg (Lines.mk (erase builder)) (reads.index bound).symm
  | _, .literal _, _, _, _ => rfl

theorem boolean_plain {depth : Nat} {context : Ctx} {variables : Nat} (scope : Scope) :
    {value : Val context .bool} → (expression : Fragment.Boolean depth value) →
      (builder : Builder variables) → (bindings : Bindings builder depth context) →
      Reads bindings scope →
      expression.plain scope (erase builder) = wireOf (expression.compile builder bindings)
  | _, .var bound, builder, _, reads =>
      congrArg (Wire.mk (erase builder)) (reads.bool bound).symm
  | _, .literal given, builder, bindings, _ => (constant_plain builder bindings given).symm
  | _, .ite condition left right, builder, bindings, reads => by
      let first := condition.compile builder bindings
      let second := left.compile first.builder (bindings.extend first.extension)
      exact (congrArg (muxFrom left.plain right.plain scope)
          (boolean_plain scope condition builder bindings reads)).trans
        ((congrArg (muxLeft right.plain scope first.root.val)
            (boolean_plain scope left first.builder (bindings.extend first.extension)
              (reads.extend first.extension))).trans
          (congrArg (muxRight first.root.val second.root.val)
            (boolean_plain scope right second.builder
              ((bindings.extend first.extension).extend second.extension)
              ((reads.extend first.extension).extend second.extension))))
  | _, .equal left right, builder, bindings, reads => by
      let first := left.compile builder bindings
      let second := right.compile first.builder (bindings.extend first.extension)
      exact (congrArg (equalFrom right.plain scope)
          (finite_plain scope left builder bindings reads)).trans
        ((congrArg (equalRight first.roots)
            (finite_plain scope right first.builder (bindings.extend first.extension)
              (reads.extend first.extension))).trans
          (same_plain first.roots second.roots second.builder
            ((bindings.extend first.extension).extend second.extension)
            (first.bounded.extend second.extension) second.bounded))

theorem output_plain {depth : Nat} {context : Ctx} {variables : Nat} (scope : Scope) :
    {ty : Ty} → {value : Val context ty} → (output : Fragment.Output depth value) →
      (builder : Builder variables) → (bindings : Bindings builder depth context) →
      Reads bindings scope →
      output.plain scope (erase builder) = linesOf (output.compile builder bindings)
  | _, _, .bool expression, builder, bindings, reads =>
      congrArg single (boolean_plain scope expression builder bindings reads)
  | _, _, .finite _ expression, builder, bindings, reads =>
      finite_plain scope expression builder bindings reads
  | _, _, .unit, _, _, _ => rfl
  | _, _, .pair first second, builder, bindings, reads => by
      let head := first.compile builder bindings
      exact (congrArg (appendFrom second.plain scope)
          (output_plain scope first builder bindings reads)).trans
        (congrArg (appendTo head.roots)
          (output_plain scope second head.builder (bindings.extend head.extension)
            (reads.extend head.extension)))

theorem weight_plain {depth : Nat} {context : Ctx} {variables : Nat} (scope : Scope) :
    {weight : Val context (.real .nonneg)} → (expression : Fragment.Weight depth weight) →
      (builder : Builder variables) → (bindings : Bindings builder depth context) →
      Reads bindings scope → (active : Fin builder.size) → (offset : Nat) →
      (fits : offset + expression.width ≤ variables) →
      expression.plain scope (erase builder) active.val offset =
        leafOf (expression.compile builder bindings active offset fits)
          (offset + expression.width)
  | _, .literal _, _, _, _, _, _, _ => rfl
  | _, .parameter _, _, _, _, _, _, _ => rfl
  | _, .ite condition high low, builder, bindings, reads, active, offset, fits => by
      have fitsHigh : offset + high.width ≤ variables := by
        simp only [Fragment.Weight.width] at fits
        omega
      have fitsLow : offset + high.width + low.width ≤ variables := by
        simp only [Fragment.Weight.width] at fits
        omega
      have tested := boolean_plain scope condition builder bindings reads
      let testedWire := condition.compile builder bindings
      let falsity := Emitted.constant testedWire.builder (bindings.extend testedWire.extension) false
      let toTested := testedWire.extension.trans falsity.extension
      let highActive := Emitted.ite falsity.builder
        ((bindings.extend testedWire.extension).extend falsity.extension)
        (falsity.extension.reference testedWire.root) (toTested.reference active) falsity.root
      let lowActive := Emitted.ite highActive.builder
        (((bindings.extend testedWire.extension).extend falsity.extension).extend
          highActive.extension)
        (highActive.extension.reference (falsity.extension.reference testedWire.root))
        (highActive.extension.reference falsity.root)
        (highActive.extension.reference (toTested.reference active))
      let highBindings :=
        (((bindings.extend testedWire.extension).extend falsity.extension).extend
            highActive.extension).extend
          lowActive.extension
      have highReads : Reads highBindings scope :=
        (((reads.extend testedWire.extension).extend falsity.extension).extend
            highActive.extension).extend
          lowActive.extension
      have highEq := weight_plain scope high lowActive.builder highBindings highReads
        (lowActive.extension.reference highActive.root) offset fitsHigh
      let highLeaf := high.compile lowActive.builder highBindings
        (lowActive.extension.reference highActive.root) offset fitsHigh
      have lowEq := weight_plain scope low highLeaf.builder
        (highBindings.extend highLeaf.extension) (highReads.extend highLeaf.extension)
        (highLeaf.extension.reference lowActive.root) (offset + high.width) fitsLow
      refine (congrArg (weighFrom high.plain low.plain scope active.val offset) tested).trans
        ((congrArg (weighLow low.plain scope (testedWire.builder.size + 2)) highEq).trans
          ((congrArg (weighEnd highLeaf.root.val) lowEq).trans ?_))
      rw [Nat.add_assoc]
      rfl

theorem muxLines_plain {variables : Nat} :
    (left right : List Nat) → (input : Builder variables) → (condition : Fin input.size) →
      (leftBounded : Bounded input left) → (rightBounded : Bounded input right) →
      muxLines left right condition.val (erase input) =
        ⟨erase (Compile.muxWires left right input condition leftBounded rightBounded).builder,
          (Compile.muxWires left right input condition leftBounded rightBounded).roots⟩
  | [], _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | high :: left, low :: right, input, condition, leftBounded, rightBounded =>
      congrArg (appendTo [input.size])
        (muxLines_plain left right
          (input.push (.ite condition high low)
            ⟨condition.isLt, leftBounded.head, rightBounded.head⟩)
          ((input.extension_push (.ite condition high low)
            ⟨condition.isLt, leftBounded.head, rightBounded.head⟩).reference condition)
          (leftBounded.tail.extend (input.extension_push (.ite condition high low)
            ⟨condition.isLt, leftBounded.head, rightBounded.head⟩))
          (rightBounded.tail.extend (input.extension_push (.ite condition high low)
            ⟨condition.isLt, leftBounded.head, rightBounded.head⟩)))

theorem scan_plain {variables : Nat} (width count : Nat) :
    (sticks : List Run.Stick) → (input : Builder variables) → (falsity truth : Fin input.size) →
      (offset : Nat) → (fits : offset + Run.Stick.width sticks ≤ variables) → (current : Nat) →
      scanLines width count falsity.val truth.val sticks offset current (erase input) =
        ⟨erase (Compile.scanWires width count sticks input falsity truth offset fits current).builder,
          (Compile.scanWires width count sticks input falsity truth offset fits current).roots⟩
  | [], _, _, _, _, _, _ => rfl
  | .fixed true :: _, _, _, _, _, _, _ => rfl
  | .fixed false :: rest, input, falsity, truth, offset, fits, current =>
      scan_plain width count rest input falsity truth offset fits (current + 1)
  | .drawn _ :: rest, input, falsity, truth, offset, fits, current => by
      have below : offset < variables := by
        simp only [Run.Stick.width] at fits
        omega
      have fitsLater : offset + 1 + Run.Stick.width rest ≤ variables := by
        simp only [Run.Stick.width] at fits
        omega
      let extension := input.extension_push (.variable offset) below
      let later := Compile.scanWires width count rest (input.push (.variable offset) below)
        (extension.reference falsity) (extension.reference truth) (offset + 1) fitsLater
        (current + 1)
      let toLater := extension.trans later.extension
      exact (congrArg
          (scanEnd
            (Compile.constants falsity.val truth.val (Fragment.digits width (current % count)))
            input.size)
          (scan_plain width count rest (input.push (.variable offset) below)
            (extension.reference falsity) (extension.reference truth) (offset + 1) fitsLater
            (current + 1))).trans
        (muxLines_plain
          (Compile.constants falsity.val truth.val (Fragment.digits width (current % count)))
          later.roots later.builder
          (later.extension.reference (input.last (.variable offset) below))
          (Compile.constants_bounded (toLater.reference falsity) (toLater.reference truth) _)
          later.bounded)

theorem rows_plain {variables depth : Nat} {context : Ctx} (width count : Nat) :
    (rows : List (List Run.Stick)) → (input : Builder variables) →
      (bindings : Bindings input depth context) → (falsity truth : Fin input.size) →
      (falseReads : ∀ assignment, input.eval assignment falsity = false) →
      (trueReads : ∀ assignment, input.eval assignment truth = true) →
      (offset : Nat) → (fits : offset + Run.Rows.width rows ≤ variables) →
      rowsLines width count falsity.val truth.val rows offset (erase input) =
        bunchOf (Compile.Bundles.rows width count rows input bindings falsity truth falseReads
          trueReads offset fits)
  | [], _, _, _, _, _, _, _, _ => rfl
  | row :: rest, input, bindings, falsity, truth, falseReads, trueReads, offset, fits => by
      have fitsRow : offset + Run.Stick.width row ≤ variables := by
        simp only [Run.Rows.width] at fits
        omega
      have fitsRest : offset + Run.Stick.width row + Run.Rows.width rest ≤ variables := by
        simp only [Run.Rows.width] at fits
        omega
      let head := Compile.Bundle.scan width count row input bindings falsity truth falseReads
        trueReads offset fitsRow 0
      have tail := rows_plain width count rest head.builder (bindings.extend head.extension)
        (head.extension.reference falsity) (head.extension.reference truth)
        (fun assignment => (head.extension.eval_reference assignment falsity).trans
          (falseReads assignment))
        (fun assignment => (head.extension.eval_reference assignment truth).trans
          (trueReads assignment))
        (offset + Run.Stick.width row) fitsRest
      exact (congrArg
          (consFrom (rowsLines width count falsity.val truth.val rest
            (offset + Run.Stick.width row)))
          (scan_plain width count row input falsity truth offset fitsRow 0)).trans
        (congrArg (fun bunch : Bunch => Bunch.mk bunch.build (head.roots :: bunch.items)) tail)

theorem choose_plain {variables : Nat} :
    (bits : List Nat) → (items : List (List Nat)) → (input : Builder variables) →
      (bitsBounded : Bounded input bits) → (itemsBounded : Compile.BoundedAll input items) →
      chooseLines bits items (erase input) =
        ⟨erase (Compile.chooseWires bits items input bitsBounded itemsBounded).builder,
          (Compile.chooseWires bits items input bitsBounded itemsBounded).roots⟩
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, _ => rfl
  | bit :: rest, items, input, bitsBounded, itemsBounded => by
      by_cases small : items.length ≤ 2 ^ rest.length
      · rw [chooseLines, Compile.chooseWires]
        simp only [small, ↓reduceIte]
        exact choose_plain rest items input bitsBounded.tail itemsBounded
      · let low := Compile.chooseWires rest (items.take (2 ^ rest.length)) input bitsBounded.tail
          (fun item member => itemsBounded item (List.mem_of_mem_take member))
        let high := Compile.chooseWires rest (items.drop (2 ^ rest.length)) low.builder
          (bitsBounded.tail.extend low.extension)
          (fun item member =>
            (itemsBounded item (List.mem_of_mem_drop member)).extend low.extension)
        have lowEq := choose_plain rest (items.take (2 ^ rest.length)) input bitsBounded.tail
          (fun item member => itemsBounded item (List.mem_of_mem_take member))
        have highEq := choose_plain rest (items.drop (2 ^ rest.length)) low.builder
          (bitsBounded.tail.extend low.extension)
          (fun item member =>
            (itemsBounded item (List.mem_of_mem_drop member)).extend low.extension)
        have both := muxLines_plain high.roots low.roots high.builder
          ((low.extension.trans high.extension).reference ⟨bit, bitsBounded.head⟩) high.bounded
          (low.bounded.extend high.extension)
        rw [chooseLines, Compile.chooseWires]
        simp only [small, ↓reduceIte]
        exact (congrArg
            (chooseSplit bit (chooseLines rest (items.drop (2 ^ rest.length)))) lowEq).trans
          ((congrArg (chooseEnd bit low.roots) highEq).trans both)

theorem each_plain {variables depth : Nat} {context : Ctx} :
    (bits : List Nat) → (groups : List (List (List Nat))) → (input : Builder variables) →
      (bindings : Bindings input depth context) → (bitsBounded : Bounded input bits) →
      (groupsBounded : ∀ group, group ∈ groups → Compile.BoundedAll input group) →
      eachLines bits groups (erase input) =
        bunchOf (Compile.Bundles.each bits groups input bindings bitsBounded groupsBounded)
  | _, [], _, _, _, _ => rfl
  | bits, group :: rest, input, bindings, bitsBounded, groupsBounded => by
      let head := Compile.Bundle.choose bits group input bindings bitsBounded
        (groupsBounded group List.mem_cons_self)
      have tail := each_plain bits rest head.builder (bindings.extend head.extension)
        (bitsBounded.extend head.extension)
        (fun other member =>
          (groupsBounded other (List.mem_cons_of_mem _ member)).extend head.extension)
      exact (congrArg (consFrom (eachLines bits rest))
          (choose_plain bits group input bitsBounded
            (groupsBounded group List.mem_cons_self))).trans
        (congrArg (fun bunch : Bunch => Bunch.mk bunch.build (head.roots :: bunch.items)) tail)

theorem select_plain {depth : Nat} {context : Ctx} {variables : Nat} (scope : Scope) :
    {ty : Ty} → {place : LiteralPlace} → {form : LiteralForm place ty} →
      {value : Val context ty} → (table : Fragment.Table depth form value) →
      (items : List (List Nat)) → (input : Builder variables) →
      (bindings : Bindings input depth context) → Reads bindings scope →
      (bounded : Compile.BoundedAll input items) →
      table.plain items scope (erase input) = linesOf (table.select items input bindings bounded)
  | _, _, _, _, .literal _ _, [], _, _, _, _ => rfl
  | _, _, _, _, .literal _ _, _ :: _, _, _, _, _ => rfl
  | _, _, _, _, .lookup (extent := extent) table index, items, input, bindings, reads,
      bounded => by
      let bits := index.compile input bindings
      have groupsBounded : ∀ group, group ∈ Compile.slices table.count extent items →
          Compile.BoundedAll bits.builder group := fun group inGroups entry inEntry => by
        rw [Compile.slices_eq] at inGroups
        rcases List.mem_map.mp inGroups with ⟨position, _, rfl⟩
        rcases List.mem_map.mp inEntry with ⟨coordinate, _, rfl⟩
        exact (Compile.BoundedAll.getD bounded _).extend bits.extension
      let groups := Compile.Bundles.each bits.roots (Compile.slices table.count extent items)
        bits.builder (bindings.extend bits.extension) bits.bounded groupsBounded
      exact (congrArg (chosenFrom table.count extent table.plain items scope)
          (finite_plain scope index input bindings reads)).trans
        ((congrArg (chosenGroups table.plain scope)
            (each_plain bits.roots (Compile.slices table.count extent items) bits.builder
              (bindings.extend bits.extension) bits.bounded groupsBounded)).trans
          (select_plain scope table groups.items groups.builder
            ((bindings.extend bits.extension).extend groups.extension)
            ((reads.extend bits.extension).extend groups.extension) groups.bounded))

theorem within_plain {variables : Nat} :
    {depth : Nat} → {context : Ctx} → {grade : Grade} → {ty : Ty} →
      {source : Code context grade ty} → (fragment : Fragment.Within depth source) →
      (builder : Builder variables) →
      (bindings : Bindings builder depth context) → (scope : Scope) → Reads bindings scope →
      (active : Fin builder.size) → (offset : Nat) →
      (fits : offset + fragment.width ≤ variables) →
      fragment.plain scope (erase builder) active.val offset =
        outOf (fragment.compileAt builder bindings active offset fits) (offset + fragment.width)
  | _, _, _, _, _, .ret output, builder, bindings, scope, reads, active, offset, _ =>
      congrArg (returnedFrom active.val offset) (output_plain scope output builder bindings reads)
  | _, _, _, _, _, .flip _, _, _, _, _, _, _, _ => rfl
  | depth, _, _, _, _, .bind first body, builder, bindings, scope, reads, active, offset,
      fits => by
      have fitsFirst : offset + first.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      have fitsBody : offset + first.width + body.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      have head := within_plain first builder bindings scope reads active offset fitsFirst
      have tail := within_plain body
        (first.compileAt builder bindings active offset fitsFirst).builder
        ((bindings.extend (first.compileAt builder bindings active offset fitsFirst).extension).push
          (first.compileAt builder bindings active offset fitsFirst).value)
        (scope.cons (first.compileAt builder bindings active offset fitsFirst).value.val [])
        ((reads.extend (first.compileAt builder bindings active offset fitsFirst).extension).cons
          (first.compileAt builder bindings active offset fitsFirst).value [] (Bounded.nil _)
          (depth + 1))
        (first.compileAt builder bindings active offset fitsFirst).guard (offset + first.width)
        fitsBody
      refine (congrArg (boundFrom body.plain scope) head).trans (tail.trans ?_)
      rw [Nat.add_assoc]
      rfl
  | depth, _, _, _, _, .score weight body, builder, bindings, scope, reads, active, offset,
      fits => by
      have fitsWeight : offset + weight.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      have fitsBody : offset + weight.width + body.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      let truth := Emitted.constant builder bindings true
      have leavesEq := weight_plain scope weight truth.builder
        (bindings.extend truth.extension) (reads.extend truth.extension) truth.root offset
        fitsWeight
      let leaves := weight.compile truth.builder (bindings.extend truth.extension) truth.root
        offset fitsWeight
      let reached := Emitted.and leaves.builder
        ((bindings.extend truth.extension).extend leaves.extension)
        ((truth.extension.trans leaves.extension).reference active) leaves.root
      have tail := within_plain body reached.builder
        ((((bindings.extend truth.extension).extend leaves.extension).extend
          reached.extension).unit reached.root)
        (scope.cons reached.root.val [])
        ((((reads.extend truth.extension).extend leaves.extension).extend reached.extension).cons
          reached.root [] (Bounded.nil _) (depth + 1))
        reached.root (offset + weight.width) fitsBody
      refine (congrArg (scoredFrom body.plain scope active.val) leavesEq).trans (tail.trans ?_)
      rw [Nat.add_assoc]
      rfl
  | depth, _, _, _, _, .branch condition left right, builder, bindings, scope, reads, active,
      offset, fits => by
      have fitsLeft : offset + left.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      have fitsRight : offset + left.width + right.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      have tested := boolean_plain scope condition builder bindings reads
      generalize testedDef : condition.compile builder bindings = testedPair at tested
      have leftEq := within_plain left testedPair.builder
        ((bindings.extend testedPair.extension).unit (testedPair.extension.reference active))
        (scope.cons active.val [])
        ((reads.extend testedPair.extension).cons (testedPair.extension.reference active) []
          (Bounded.nil _) (depth + 1))
        (testedPair.extension.reference active) offset fitsLeft
      generalize leftDef :
        left.compileAt testedPair.builder
          ((bindings.extend testedPair.extension).unit (testedPair.extension.reference active))
          (testedPair.extension.reference active) offset fitsLeft = leftPair at leftEq
      have rightEq := within_plain right leftPair.builder
        (((bindings.extend testedPair.extension).extend leftPair.extension).unit
          ((testedPair.extension.trans leftPair.extension).reference active))
        (scope.cons active.val [])
        (((reads.extend testedPair.extension).extend leftPair.extension).cons
          ((testedPair.extension.trans leftPair.extension).reference active) [] (Bounded.nil _)
          (depth + 1))
        ((testedPair.extension.trans leftPair.extension).reference active) (offset + left.width)
        fitsRight
      generalize rightDef :
        right.compileAt leftPair.builder
          (((bindings.extend testedPair.extension).extend leftPair.extension).unit
            ((testedPair.extension.trans leftPair.extension).reference active))
          ((testedPair.extension.trans leftPair.extension).reference active) (offset + left.width)
          fitsRight = rightPair at rightEq
      have chosen := muxLines_plain leftPair.values rightPair.values
        (rightPair.builder.push
          (.ite ((leftPair.extension.trans rightPair.extension).reference testedPair.root)
            (rightPair.extension.reference leftPair.guard) rightPair.guard)
          ⟨((leftPair.extension.trans rightPair.extension).reference testedPair.root).isLt,
            (rightPair.extension.reference leftPair.guard).isLt, rightPair.guard.isLt⟩)
        ((rightPair.builder.extension_push
          (.ite ((leftPair.extension.trans rightPair.extension).reference testedPair.root)
            (rightPair.extension.reference leftPair.guard) rightPair.guard)
          ⟨((leftPair.extension.trans rightPair.extension).reference testedPair.root).isLt,
            (rightPair.extension.reference leftPair.guard).isLt, rightPair.guard.isLt⟩).reference
          ((leftPair.extension.trans rightPair.extension).reference testedPair.root))
        (leftPair.bounded.extend (rightPair.extension.trans
          (rightPair.builder.extension_push
            (.ite ((leftPair.extension.trans rightPair.extension).reference testedPair.root)
              (rightPair.extension.reference leftPair.guard) rightPair.guard)
            ⟨((leftPair.extension.trans rightPair.extension).reference testedPair.root).isLt,
              (rightPair.extension.reference leftPair.guard).isLt, rightPair.guard.isLt⟩)))
        (rightPair.bounded.extend
          (rightPair.builder.extension_push
            (.ite ((leftPair.extension.trans rightPair.extension).reference testedPair.root)
              (rightPair.extension.reference leftPair.guard) rightPair.guard)
            ⟨((leftPair.extension.trans rightPair.extension).reference testedPair.root).isLt,
              (rightPair.extension.reference leftPair.guard).isLt, rightPair.guard.isLt⟩))
      refine (congrArg (branchFrom left.plain right.plain scope active.val offset) tested).trans
        ((congrArg (branchLeft right.plain scope active.val testedPair.root.val) leftEq).trans
          ((congrArg (branchRight testedPair.root.val (outOf leftPair (offset + left.width)))
              rightEq).trans
            ((congrArg (returnedFrom rightPair.builder.size (offset + left.width + right.width))
                chosen).trans ?_)))
      subst rightDef leftDef testedDef
      rw [Nat.add_assoc]
      rfl
  | _, _, _, _, _, .lift body, builder, bindings, scope, reads, active, offset, fits =>
      within_plain body builder bindings scope reads active offset fits
  | depth, _, _, _, _, .draw (count := count) _ table body, builder, bindings, scope, reads,
      active, offset, fits => by
      have fitsRows : offset + Run.Rows.width table.rows ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      have fitsBody : offset + Run.Rows.width table.rows + body.width ≤ variables := by
        simp only [Fragment.Within.width] at fits
        omega
      let falsity := Emitted.constant builder bindings false
      let truth := Emitted.constant falsity.builder (bindings.extend falsity.extension) true
      let toTruth := falsity.extension.trans truth.extension
      let rows := Compile.Bundles.rows (Fragment.bitWidth count) count table.rows truth.builder
        (bindings.extend toTruth) (truth.extension.reference falsity.root) truth.root
        (fun assignment => (truth.extension.eval_reference assignment falsity.root).trans
          (Emitted.constant_eval builder bindings false assignment))
        (Emitted.constant_eval falsity.builder (bindings.extend falsity.extension) true)
        offset fitsRows
      have rowsEq := rows_plain (Fragment.bitWidth count) count table.rows truth.builder
        (bindings.extend toTruth) (truth.extension.reference falsity.root) truth.root
        (fun assignment => (truth.extension.eval_reference assignment falsity.root).trans
          (Emitted.constant_eval builder bindings false assignment))
        (Emitted.constant_eval falsity.builder (bindings.extend falsity.extension) true)
        offset fitsRows
      let chosen := table.select rows.items rows.builder
        ((bindings.extend toTruth).extend rows.extension) rows.bounded
      have chosenEq := select_plain scope table rows.items rows.builder
        ((bindings.extend toTruth).extend rows.extension)
        ((reads.extend toTruth).extend rows.extension) rows.bounded
      let toChosen := toTruth.trans (rows.extension.trans chosen.extension)
      have tail := within_plain body chosen.builder
        ((bindings.extend toChosen).lane (toChosen.reference active) chosen.roots chosen.bounded)
        (scope.cons active.val chosen.roots)
        ((reads.extend toChosen).cons (toChosen.reference active) chosen.roots chosen.bounded
          (depth + 1))
        (toChosen.reference active) (offset + Run.Rows.width table.rows) fitsBody
      refine (congrArg
          (drawRows table.plain body.plain scope active.val (offset + Run.Rows.width table.rows))
          rowsEq).trans
        ((congrArg
            (drawTail body.plain scope active.val (offset + Run.Rows.width table.rows))
            chosenEq).trans (tail.trans ?_))
      rw [Nat.add_assoc]
      rfl

theorem split_plain {variables depth : Nat} {context : Ctx} :
    (bits : List Nat) → (input : Builder variables) → (bindings : Bindings input depth context) →
      (active : Fin input.size) → (bounded : Bounded input bits) →
      split bits active.val (erase input) = linesOf (Compile.Bundle.split bits input bindings active bounded)
  | [], _, _, _, _ => rfl
  | bit :: rest, input, bindings, active, bounded => by
      generalize yesDef : Emitted.and input bindings active ⟨bit, bounded.head⟩ = yes
      generalize negatedDef :
        Emitted.not yes.builder (bindings.extend yes.extension)
          (yes.extension.reference ⟨bit, bounded.head⟩) = negated
      generalize noDef :
        Emitted.and negated.builder ((bindings.extend yes.extension).extend negated.extension)
          ((yes.extension.trans negated.extension).reference active) negated.root = no
      have high := split_plain rest no.builder
        (bindings.extend (yes.extension.trans (negated.extension.trans no.extension)))
        (no.extension.reference (negated.extension.reference yes.root))
        (bounded.tail.extend (yes.extension.trans (negated.extension.trans no.extension)))
      generalize highDef :
        Compile.Bundle.split rest no.builder
          (bindings.extend (yes.extension.trans (negated.extension.trans no.extension)))
          (no.extension.reference (negated.extension.reference yes.root))
          (bounded.tail.extend (yes.extension.trans (negated.extension.trans no.extension))) =
          highBundle at high
      have low := split_plain rest highBundle.builder
        ((bindings.extend (yes.extension.trans (negated.extension.trans no.extension))).extend
          highBundle.extension)
        (highBundle.extension.reference no.root)
        ((bounded.tail.extend (yes.extension.trans (negated.extension.trans no.extension))).extend
          highBundle.extension)
      have built : fork active.val bit (erase input) = erase no.builder := by
        subst noDef negatedDef yesDef
        rfl
      have yesRoot : (erase input).size + 1 = yes.root.val := by
        subst yesDef
        rfl
      have noRoot : (erase input).size + 6 = no.root.val := by
        subst noDef negatedDef yesDef
        rfl
      refine (show split (bit :: rest) active.val (erase input) =
          appendTo (split rest ((erase input).size + 1) (fork active.val bit (erase input))).roots
            (split rest ((erase input).size + 6)
              (split rest ((erase input).size + 1) (fork active.val bit (erase input))).build)
        from rfl).trans ?_
      rw [built, yesRoot, noRoot]
      refine (congrArg
        (fun lines : Lines => appendTo lines.roots (split rest no.root.val lines.build))
        high).trans ((congrArg (appendTo highBundle.roots) low).trans ?_)
      subst highDef noDef negatedDef yesDef
      rfl

theorem boundary_plain {variables : Nat} :
    (input : Builder variables) → (context : Ctx) → (offset : Nat) →
      (fits : offset + context.length ≤ variables) →
      (boundary context.length offset (erase input)).build =
          erase (Compile.boundary input context offset fits).builder ∧
        Reads (Compile.boundary input context offset fits).bindings
          ⟨(boundary context.length offset (erase input)).roots, []⟩
  | _, [], _, _ => ⟨rfl, ⟨(fun bound => nomatch bound), (fun bound => nomatch bound)⟩⟩
  | input, _ :: rest, offset, fits =>
      have below : offset < variables := by
        simp only [List.length_cons] at fits
        omega
      have tail := boundary_plain
        (Emitted.coordinate input (Bindings.empty input) ⟨offset, below⟩).builder rest (offset + 1)
        (by simp only [List.length_cons] at fits; omega)
      ⟨tail.1,
        ⟨fun bound => by
            cases bound with
            | head => rfl
            | tail bound => exact tail.2.bool bound,
          fun bound => by
            cases bound with
            | head => rfl
            | tail bound => exact (tail.2.index bound).trans (by simp)⟩⟩

end Plain

/-- The plain emitters emit the compiler's circuit. -/
theorem Fragment.compile_plain {outer : Ctx} {grade : Grade} {ty : Ty}
    {source : Code outer grade ty} (fragment : Fragment source) :
    fragment.compile.circuit = Plain.circuit outer.length fragment.plain := by
  have fitsEdge : 0 + outer.length ≤ outer.length + fragment.width := by omega
  have edge := Plain.boundary_plain (Builder.empty (outer.length + fragment.width)) outer 0 fitsEdge
  generalize edgeDef :
    Compile.boundary (Builder.empty (outer.length + fragment.width)) outer 0 fitsEdge =
      edgeBoundary at edge
  have pair := Plain.within_plain fragment
    (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).builder
    (edgeBoundary.bindings.extend
      (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).extension)
    ⟨(Plain.boundary outer.length 0 ⟨[], 0⟩).roots, []⟩
    (edge.2.extend (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).extension)
    (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).root outer.length
    (Nat.le_refl _)
  generalize pairDef :
    fragment.compileAt
      (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).builder
      (edgeBoundary.bindings.extend
        (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).extension)
      (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).root outer.length
      (Nat.le_refl _) = compiled at pair
  have all := Plain.split_plain compiled.values compiled.builder
    ((edgeBoundary.bindings.extend
      (Builder.Emitted.constant edgeBoundary.builder edgeBoundary.bindings true).extension).extend
      compiled.extension)
    compiled.guard compiled.bounded
  refine Eq.symm ((congrArg
    (fun build : Plain.Build =>
      Plain.finish (fragment.plain ⟨(Plain.boundary outer.length 0 ⟨[], 0⟩).roots, []⟩
        (build.push .truth) build.size outer.length)) edge.1).trans
    ((congrArg Plain.finish pair).trans
      ((congrArg (Plain.finishFrom (outer.length + fragment.width) compiled.guard.val) all).trans
        ?_)))
  subst pairDef edgeDef
  rfl

end RePPL.Inference.Circuits.Discrete
