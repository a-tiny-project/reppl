module

public import RePPL.Ch.Syntax.Site
public import RePPL.Inference.Marginal.Marginalize.CellId
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-! # Plan: frames as computed data, and the decision at each statement

The planner's state is a frame as data. A cell, a residual variable and a
source variable each have an identity that no frame operation changes, and a
value is a phrase applied to such identities, so weakening, reordering and
forgetting leave every value as it is. The planner never reads a Lean term: a
phrase is a tree of payloads of a type `α` it does not inspect, over source
variables, and what it needs of a payload, whether it is a product, a sum or
a table read at a key, the contract environment says.

`planStep` decides one statement: which rule derives it, and which cells must
be drawn, moved or presented as a store first. `plan` decides a program: blocks
are closed by capturing what their reads still need. The arms of a branch end
at one frame over the branch's tag: a variable the arms read differently reads
the value of the arm that ran, so a latent both arms keep stays delayed. The
turns of a loop must leave the frame they began with. Where sides cannot be
joined so, they are planned again from a frame adapted for them, with a cell
presented as a store or drawn first. Every decision
is made on data before any proof is assembled; a plan is a tree an interpreter
turns into one derivation of the frame judgment, rule by rule, and it records
the frame after each rule so the interpreter computes none.

A memo table of a family's draws is one cell, the family's table. A score at a
key is absorbed there; a statement that needs the table's value at a key draws
that key alone, and the table holds the value, so a second read of the key
draws nothing.

A decision the planner cannot make is a `Refusal` that says why: a binder the
script delays that no fact reads, a draw the script forbids, a join no rule
derives yet. -/

namespace RePPL.Inference.Marginal.Marginalize.Plan

open RePPL.Ch.Syntax (Site)

/-- A residual variable's identity. -/
structure ResidualId where
  index : Nat
  deriving DecidableEq, Repr

/-- A source variable's identity. -/
structure SourceId where
  index : Nat
  deriving DecidableEq, Repr

/-- A program's or a family's identity in the contract environment. -/
structure Ref where
  index : Nat
  deriving DecidableEq, Repr

/-- A source phrase: a source variable, or a payload applied to phrases. A
product or a sum is its operator's payload applied to its two operands. -/
inductive Phrase (α : Type) : Type where
  | source (id : SourceId)
  | apply (body : α) (arguments : List (Phrase α))

namespace Phrase

variable {α : Type}

mutual

/-- The source variables a phrase mentions. -/
def free : Phrase α → List SourceId
  | .source id => [id]
  | .apply _ arguments => freeOf arguments

def freeOf : List (Phrase α) → List SourceId
  | [] => []
  | phrase :: rest => phrase.free ++ freeOf rest

end

end Phrase

/-- A value over a frame: a cell's latent, a residual variable, a phrase applied
to values, or a tuple a rule built. After a branch, `choice` is the value of
the arm that ran, chosen by the branch's tag, and inside its alternatives
`part` is one part of what that arm returned. -/
inductive Value (α : Type) : Type where
  | cell (id : CellId)
  | residual (id : ResidualId)
  | apply (body : α) (arguments : List (Value α))
  | tuple (parts : List (Value α))
  | part (tag : Value α) (first : Bool) (index : Nat)
  | choice (tag left right : Value α)
  | place (network : Value α) (index : Nat)

namespace Value

variable {α : Type}

mutual

/-- The cells a value reads. -/
def cells : Value α → List CellId
  | .cell id => [id]
  | .residual _ => []
  | .apply _ arguments => cellsOf arguments
  | .tuple parts => cellsOf parts
  | .part tag _ _ => tag.cells
  | .choice tag left right => tag.cells ++ left.cells ++ right.cells
  | .place network _ => network.cells

def cellsOf : List (Value α) → List CellId
  | [] => []
  | value :: rest => value.cells ++ cellsOf rest

end

mutual

/-- The residual variables a value reads. -/
def residuals : Value α → List ResidualId
  | .cell _ => []
  | .residual id => [id]
  | .apply _ arguments => residualsOf arguments
  | .tuple parts => residualsOf parts
  | .part tag _ _ => tag.residuals
  | .choice tag left right => tag.residuals ++ left.residuals ++ right.residuals
  | .place network _ => network.residuals

def residualsOf : List (Value α) → List ResidualId
  | [] => []
  | value :: rest => value.residuals ++ residualsOf rest

end

mutual

/-- A value with one cell's latent read off the residual variable it was drawn
into. -/
def settle (cell : CellId) (drawn : ResidualId) : Value α → Value α
  | .cell id => if id = cell then .residual drawn else .cell id
  | .residual id => .residual id
  | .apply body arguments => .apply body (settleAll cell drawn arguments)
  | .tuple parts => .tuple (settleAll cell drawn parts)
  | .part tag first index => .part (tag.settle cell drawn) first index
  | .choice tag left right =>
      .choice (tag.settle cell drawn) (left.settle cell drawn) (right.settle cell drawn)
  | .place network index => .place (network.settle cell drawn) index

def settleAll (cell : CellId) (drawn : ResidualId) : List (Value α) → List (Value α)
  | [] => []
  | value :: rest => value.settle cell drawn :: settleAll cell drawn rest

end

mutual

/-- A value with its cells renamed. -/
def renamed (rename : CellId → CellId) : Value α → Value α
  | .cell id => .cell (rename id)
  | .residual id => .residual id
  | .apply body arguments => .apply body (renamedAll rename arguments)
  | .tuple parts => .tuple (renamedAll rename parts)
  | .part tag first index => .part (tag.renamed rename) first index
  | .choice tag left right =>
      .choice (tag.renamed rename) (left.renamed rename) (right.renamed rename)
  | .place network index => .place (network.renamed rename) index

def renamedAll (rename : CellId → CellId) : List (Value α) → List (Value α)
  | [] => []
  | value :: rest => value.renamed rename :: renamedAll rename rest

end

mutual

/-- A value with one residual variable read as a cell's latent again. -/
def hold (drawn : ResidualId) (cell : CellId) : Value α → Value α
  | .cell id => .cell id
  | .residual id => if id = drawn then .cell cell else .residual id
  | .apply body arguments => .apply body (holdAll drawn cell arguments)
  | .tuple parts => .tuple (holdAll drawn cell parts)
  | .part tag first index => .part (tag.hold drawn cell) first index
  | .choice tag left right =>
      .choice (tag.hold drawn cell) (left.hold drawn cell) (right.hold drawn cell)
  | .place network index => .place (network.hold drawn cell) index

def holdAll (drawn : ResidualId) (cell : CellId) : List (Value α) → List (Value α)
  | [] => []
  | value :: rest => value.hold drawn cell :: holdAll drawn cell rest

end

mutual

/-- Whether two values are the same phrase applied to the same identities. -/
def same [BEq α] : Value α → Value α → Bool
  | .cell left, .cell right => left = right
  | .residual left, .residual right => left = right
  | .apply left leftArguments, .apply right rightArguments =>
      left == right && sameAll leftArguments rightArguments
  | .tuple left, .tuple right => sameAll left right
  | .part left leftFirst leftIndex, .part right rightFirst rightIndex =>
      left.same right && leftFirst == rightFirst && leftIndex == rightIndex
  | .choice left leftFirst leftSecond, .choice right rightFirst rightSecond =>
      left.same right && leftFirst.same rightFirst && leftSecond.same rightSecond
  | .place left leftIndex, .place right rightIndex =>
      left.same right && leftIndex == rightIndex
  | _, _ => false

def sameAll [BEq α] : List (Value α) → List (Value α) → Bool
  | [], [] => true
  | left :: leftRest, right :: rightRest => left.same right && sameAll leftRest rightRest
  | _, _ => false

end

/-- A residual value: one that reads no cell. -/
def isResidual (value : Value α) : Bool := value.cells.isEmpty

end Value

/-- A cell: a family at a place, a residual value. `stored` says the cell is
presented as its family's store, a statistic or the latent's value; `drawn` is
then the residual variable its latent was drawn into, which the cell holds
again when its block ends. `parents` are the cells its statistic reads, and
`updates` are the scores it absorbed through them, the first absorbed first:
each is the whole weight scored, what it reads of the cell with its factors,
what it observed and the key it was observed at, over the cells and over the
residual values the place then carried, where residual identity `i` stands for
the `i`-th value carried. A family, the parents and
the updates say what the statistic is, so two cells that agree on them have
one statistic at their own places. `depth` counts the loop turns open where its latent was
bound. `keyed` says the cell is the family's table, a latent at every key;
`held` are then the keys the table holds a drawn value at, each with the
residual variable it was drawn into. -/
structure Cell (α : Type) where
  id : CellId
  family : Ref
  stored : Bool := false
  drawn : Option ResidualId := none
  place : Value α
  parents : List CellId := []
  resume : Option Ref := none
  updates : List (Value α) := []
  depth : Nat := 0
  keyed : Bool := false
  held : List (Value α × ResidualId) := []
  nodes : Option Nat := none

/-- What a source variable reads. `depth` counts the loop turns open where it
was bound. -/
structure Read (α : Type) where
  source : SourceId
  depth : Nat := 0
  value : Value α

/-- A frame as data: its cells, the newest first, each reading only cells after
it; what each source variable in scope reads; and the next free residual
identity. -/
structure Frame (α : Type) where
  cells : List (Cell α) := []
  reads : List (Read α) := []
  nextResidual : Nat := 0

namespace Frame

variable {α : Type}

def cell? (frame : Frame α) (id : CellId) : Option (Cell α) :=
  frame.cells.find? (·.id = id)

def read? (frame : Frame α) (source : SourceId) : Option (Value α) :=
  (frame.reads.find? (·.source = source)).map (·.value)

/-- A fresh residual variable. -/
def residual (frame : Frame α) : ResidualId × Frame α :=
  (⟨frame.nextResidual⟩, { frame with nextResidual := frame.nextResidual + 1 })

/-- A source variable bound to a value. -/
def bind (frame : Frame α) (source : SourceId) (depth : Nat) (value : Value α) : Frame α :=
  { frame with reads := ⟨source, depth, value⟩ :: frame.reads.filter (·.source ≠ source) }

/-- A cell and the cells it reads, the cells read first. -/
def ancestry (frame : Frame α) : Nat → CellId → List CellId
  | 0, id => [id]
  | fuel + 1, id =>
      match frame.cell? id with
      | some cell => (cell.parents.flatMap (ancestry frame fuel)) ++ [id]
      | none => []

/-- The cells a list of cells needs drawn, each once, a cell's parents before
it. -/
def drawOrder (frame : Frame α) (cells : List CellId) : List CellId :=
  (cells.flatMap (frame.ancestry frame.cells.length)).eraseDups

/-- The frame after a cell's latent is drawn into a residual variable, which
every read of the latent then reads. A cell of a store stays, to hold the value
when its block ends; any other cell is gone, and the cells that read it read
the variable. -/
def drawInto (frame : Frame α) (id : CellId) : ResidualId × Frame α :=
  let (drawn, frame) := frame.residual
  let settle := Value.settle (α := α) id drawn
  let stays := (frame.cell? id).any (·.stored)
  (drawn, { frame with
    cells := (frame.cells.filter fun cell => stays || cell.id ≠ id).map fun cell =>
      if cell.id = id then { cell with drawn := some drawn }
      else if cell.parents.contains id then
        let parents := cell.parents.erase id
        { cell with
          parents
          updates := if parents.isEmpty then [] else cell.updates
          place := .tuple [settle cell.place, .residual drawn] }
      else { cell with place := settle cell.place }
    reads := frame.reads.map fun read => { read with value := settle read.value } })

def draw (frame : Frame α) (id : CellId) : Frame α := (frame.drawInto id).2

/-- The frame with its cells renamed. -/
def renamed (frame : Frame α) (rename : CellId → CellId) : Frame α :=
  { frame with
    cells := frame.cells.map fun cell =>
      { cell with
        id := rename cell.id
        parents := cell.parents.map rename
        place := cell.place.renamed rename
        updates := cell.updates.map (·.renamed rename)
        held := cell.held.map fun (key, drawn) => (key.renamed rename, drawn) }
    reads := frame.reads.map fun read => { read with value := read.value.renamed rename } }

def carriedNames (frame : Frame α) (site : Site) : List (CellId × CellId) :=
  frame.cells.mapIdx fun index cell => (cell.id, { site, carried := some index })

/-- **The cells a loop carries.** The frame with each cell named by the loop's
site and the cell's position, and the cells' names before, each with its name
after. -/
def carried (frame : Frame α) (site : Site) : Frame α × List (CellId × CellId) :=
  let names := frame.carriedNames site
  (frame.renamed fun id => ((names.find? (·.1 = id)).map (·.2)).getD id, names)

/-- The frame with each cell of a store that was drawn holding its value: the
reads of the variable it was drawn into read the cell again. -/
def held (frame : Frame α) : Frame α :=
  frame.cells.foldl (init := frame) fun frame cell =>
    match cell.drawn with
    | none => frame
    | some drawn =>
        { frame with
          cells := frame.cells.map fun other =>
            if other.id = cell.id then { other with drawn := none, place := .residual drawn }
            else other
          reads := frame.reads.map fun read => { read with value := read.value.hold drawn cell.id } }

/-- The cells the reads need: the ones they mention and the ones those read. -/
def live (frame : Frame α) : List CellId :=
  frame.drawOrder (frame.reads.flatMap (·.value.cells))

end Frame

/-- A statement the planner decides in one step. `memo` is a memo table of a
call, one for each value of `key`. `examine` is the value a branch or a loop
reads before its arms run. -/
inductive Statement (α : Type) where
  | ret (value : Phrase α)
  | call (site : Site) (callee : Ref) (arguments : List (Phrase α))
  | memo (site : Site) (key : SourceId) (callee : Ref) (arguments : List (Phrase α))
  | score (weight : Phrase α)
  | examine (value : Phrase α)

/-- A program as the planner sees it. Code that is none of these, a primitive
or a forced thunk, is a call of a callee no fact reads. -/
inductive Node (α : Type) where
  | statement (statement : Statement α)
  | lift (body : Node α)
  | bind (bound : SourceId) (first rest : Node α)
  | branch (scrutinee : Phrase α) (leftBound : SourceId) (left : Node α)
      (rightBound : SourceId) (right : Node α)
  | foldM (site : Site) (initial : Node α) (list : Phrase α) (state item : SourceId) (turn : Node α)

/-- Whether a program only returns. -/
def Node.onlyReturns {α : Type} : Node α → Bool
  | .statement (.ret _) => true
  | .lift body => body.onlyReturns
  | .bind _ first rest => first.onlyReturns && rest.onlyReturns
  | _ => false

def Node.allCalls {α : Type} (selected : Site → Bool) : Node α → Bool
  | .statement (.call site ..) | .statement (.memo site ..) => selected site
  | .statement _ => true
  | .lift body => body.allCalls selected
  | .bind _ left right | .branch _ _ left _ right | .foldM _ left _ _ _ right =>
      left.allCalls selected && right.allCalls selected

/-- Whether a program's last statement is a return. -/
def Node.tailReturns {α : Type} : Node α → Bool
  | .statement (.ret _) => true
  | .lift body => body.tailReturns
  | .bind _ _ rest => rest.tailReturns
  | _ => false

/-- Whether a program is a block: its own binders go out of scope where it
ends. -/
def Node.isBlock {α : Type} : Node α → Bool
  | .statement _ => false
  | .lift body => body.isBlock
  | _ => true

/-- How deep a program's constructors nest. -/
def Node.height {α : Type} : Node α → Nat
  | .statement _ => 1
  | .lift body => body.height + 1
  | .bind _ first rest => max first.height rest.height + 1
  | .branch _ _ left _ right => max left.height right.height + 1
  | .foldM _ initial _ _ _ turn => max initial.height turn.height + 1

/-- The source variables a statement mentions. -/
def Statement.free {α : Type} : Statement α → List SourceId
  | .ret value => value.free
  | .call _ _ arguments => Phrase.freeOf arguments
  | .memo _ key _ arguments => key :: Phrase.freeOf arguments
  | .score weight => weight.free
  | .examine value => value.free

/-- The source variables a program mentions outside its own binders. -/
def Node.free {α : Type} : Node α → List SourceId
  | .statement stmt => stmt.free
  | .lift body => body.free
  | .bind bound first rest => first.free ++ rest.free.filter (· ≠ bound)
  | .branch scrutinee leftBound left rightBound right =>
      scrutinee.free ++ left.free.filter (· ≠ leftBound) ++ right.free.filter (· ≠ rightBound)
  | .foldM _ initial list state item turn =>
      initial.free ++ list.free ++ turn.free.filter fun id => id ≠ state && id ≠ item

/-- Whether a program's immediate next statement is a score. -/
def Node.startsWithScore {α : Type} : Node α → Bool
  | .statement (.score _) => true
  | .lift body => body.startsWithScore
  | .bind _ first _ => first.startsWithScore
  | _ => false

/-- A family's fact about a draw. `root`: the draw is the family's own at a
parameter that reads no cell. `chain`: the draw's mean is linear in one root
cell of `parent`, which the chain then conditions on the new latent. `named`
facts hold only for a binder the script names. -/
inductive DrawFact (α : Type) where
  | root (family : Ref) (parameters : List (Phrase α)) (named : Bool)
  | chain (chain parent child : Ref) (mean : Phrase α) (parameters : List (Phrase α)) (named : Bool)
      (keyed : Bool := false) (emission : Bool := false)

/-- The family whose rule a draw fact applies. -/
def DrawFact.family {α : Type} : DrawFact α → Ref
  | .root family _ _ => family
  | .chain family .. => family

def DrawFact.named {α : Type} : DrawFact α → Bool
  | .root _ _ named => named
  | .chain _ _ _ _ _ named .. => named

/-- A score fact applies its family's likelihood to one reading. Values in
`observed` may read other delayed cells. Values in `residual` must already
translate out of the frame. -/
structure ScoreFact (α : Type) where
  family : Ref
  reading : Phrase α
  observed : List (Phrase α)
  residual : List (Phrase α) := []

/-- What a payload may be of its operands: multiplication, addition, subtraction,
negation, pairing, first/second projection, widening, or a table read at a key. -/
inductive Operator where
  | mul
  | add
  | sub
  | neg
  | pair
  | fst
  | snd
  | widen
  | app
  deriving DecidableEq, Repr

/-- Apply a payload operator to evaluated argument values, reducing trivial pair projections. -/
def Value.applyOp {α : Type} (operator : Option (α → Option Operator)) (body : α)
    (arguments : List (Value α)) : Value α :=
  match operator with
  | none => .apply body arguments
  | some op =>
      match op body, arguments with
      | some .fst, [.apply inner [first, _]] =>
          if op inner == some .pair then first else .apply body arguments
      | some .snd, [.apply inner [_, second]] =>
          if op inner == some .pair then second else .apply body arguments
      | some .fst, [.tuple (first :: _)] => first
      | some .snd, [.tuple [_, second]] => second
      | _, _ => .apply body arguments

mutual

/-- A source phrase read through a frame, reducing trivial payload operators when supplied. -/
def Phrase.readWith {α : Type} (operator : Option (α → Option Operator)) (frame : Frame α) :
    Phrase α → Option (Value α)
  | .source id => frame.read? id
  | .apply body arguments => (Phrase.readAllWith operator frame arguments).map (Value.applyOp operator body)

def Phrase.readAllWith {α : Type} (operator : Option (α → Option Operator)) (frame : Frame α) :
    List (Phrase α) → Option (List (Value α))
  | [] => some []
  | phrase :: rest => do
      let value ← phrase.readWith operator frame
      let values ← Phrase.readAllWith operator frame rest
      some (value :: values)

end

/-- A source phrase read through a frame: each variable as what it reads. -/
def Phrase.read {α : Type} (frame : Frame α) : Phrase α → Option (Value α) :=
  Phrase.readWith none frame

/-- Phrases read through a frame. -/
def Phrase.readAll {α : Type} (frame : Frame α) : List (Phrase α) → Option (List (Value α)) :=
  Phrase.readAllWith none frame

mutual

/-- A value with every part a test picks out read off a residual variable. -/
def Value.readOff {α : Type} (picked : Value α → Bool) (drawn : ResidualId) : Value α → Value α
  | .cell id => if picked (.cell id) then .residual drawn else .cell id
  | .residual id => .residual id
  | .apply body arguments =>
      if picked (.apply body arguments) then .residual drawn
      else .apply body (Value.readOffAll picked drawn arguments)
  | .tuple parts =>
      if picked (.tuple parts) then .residual drawn
      else .tuple (Value.readOffAll picked drawn parts)
  | .part tag first index =>
      if picked (.part tag first index) then .residual drawn
      else .part (tag.readOff picked drawn) first index
  | .choice tag left right =>
      if picked (.choice tag left right) then .residual drawn
      else .choice (tag.readOff picked drawn) (left.readOff picked drawn) (right.readOff picked drawn)
  | .place network index =>
      if picked (.place network index) then .residual drawn
      else .place (network.readOff picked drawn) index

def Value.readOffAll {α : Type} (picked : Value α → Bool) (drawn : ResidualId) :
    List (Value α) → List (Value α)
  | [] => []
  | value :: rest => value.readOff picked drawn :: Value.readOffAll picked drawn rest

end

mutual

/-- A value with the residual variables a renaming names renamed. -/
def Value.rebind {α : Type} (renamed : ResidualId → Option ResidualId) : Value α → Value α
  | .cell id => .cell id
  | .residual id => .residual ((renamed id).getD id)
  | .apply body arguments => .apply body (Value.rebindAll renamed arguments)
  | .tuple parts => .tuple (Value.rebindAll renamed parts)
  | .part tag first index => .part (tag.rebind renamed) first index
  | .choice tag left right =>
      .choice (tag.rebind renamed) (left.rebind renamed) (right.rebind renamed)
  | .place network index => .place (network.rebind renamed) index

def Value.rebindAll {α : Type} (renamed : ResidualId → Option ResidualId) :
    List (Value α) → List (Value α)
  | [] => []
  | value :: rest => value.rebind renamed :: Value.rebindAll renamed rest

end

mutual

/-- A value an arm of a branch leaves, read after the branch: each residual
variable the arm bound is a part of what the arm returned. -/
def Value.parts {α : Type} (base : Nat) (tag : Value α) (first : Bool) : Value α → Value α
  | .cell id => .cell id
  | .residual id => if base ≤ id.index then .part tag first (id.index - base) else .residual id
  | .apply body arguments => .apply body (Value.partsAll base tag first arguments)
  | .tuple parts => .tuple (Value.partsAll base tag first parts)
  | .part inner innerFirst index => .part (Value.parts base tag first inner) innerFirst index
  | .choice inner left right =>
      .choice (Value.parts base tag first inner) (Value.parts base tag first left)
        (Value.parts base tag first right)
  | .place network index => .place (Value.parts base tag first network) index

def Value.partsAll {α : Type} (base : Nat) (tag : Value α) (first : Bool) :
    List (Value α) → List (Value α)
  | [] => []
  | value :: rest => Value.parts base tag first value :: Value.partsAll base tag first rest

end

mutual

/-- The first read of a table at a key in a value, the innermost first: the
read, the table's cell and the key. -/
def Value.keyed? {α : Type} (operator : α → Option Operator) (keyed : CellId → Bool) :
    Value α → Option (Value α × CellId × Value α)
  | .cell _ => none
  | .residual _ => none
  | .part _ _ _ => none
  | .choice _ _ _ => none
  | .place network _ => network.keyed? operator keyed
  | .tuple parts => Value.keyedIn? operator keyed parts
  | .apply body arguments =>
      match Value.keyedIn? operator keyed arguments with
      | some found => some found
      | none =>
          match operator body, arguments with
          | some .app, [.cell id, key] =>
              if keyed id then some (.apply body arguments, id, key) else none
          | _, _ => none

def Value.keyedIn? {α : Type} (operator : α → Option Operator) (keyed : CellId → Bool) :
    List (Value α) → Option (Value α × CellId × Value α)
  | [] => none
  | value :: rest =>
      match value.keyed? operator keyed with
      | some found => some found
      | none => Value.keyedIn? operator keyed rest

end

mutual

/-- Node indices of network cell `id` referenced by `value`. -/
def Value.placeNodes {α : Type} (id : CellId) : Value α → List Nat
  | .cell _ => []
  | .residual _ => []
  | .apply _ arguments => Value.placeNodesOf id arguments
  | .tuple parts => Value.placeNodesOf id parts
  | .part tag _ _ => tag.placeNodes id
  | .choice tag left right => tag.placeNodes id ++ left.placeNodes id ++ right.placeNodes id
  | .place (.cell other) index => if other = id then [index] else []
  | .place network _ => network.placeNodes id

def Value.placeNodesOf {α : Type} (id : CellId) : List (Value α) → List Nat
  | [] => []
  | value :: rest => value.placeNodes id ++ Value.placeNodesOf id rest

end

mutual

/-- Drop the oldest `turn` nodes of network cell `id`, failing if any read references `< turn`. -/
def Value.cutPlaces {α : Type} (id : CellId) (turn : Nat) : Value α → Option (Value α)
  | .cell other => if other = id then none else some (.cell other)
  | .residual rid => some (.residual rid)
  | .apply body arguments => (Value.cutPlacesAll id turn arguments).map (.apply body)
  | .tuple parts => (Value.cutPlacesAll id turn parts).map .tuple
  | .part tag first index => (tag.cutPlaces id turn).map fun t => .part t first index
  | .choice tag left right => do
      let t ← tag.cutPlaces id turn
      let l ← left.cutPlaces id turn
      let r ← right.cutPlaces id turn
      some (.choice t l r)
  | .place (.cell other) index =>
      if other = id then
        if turn ≤ index then some (.place (.cell id) (index - turn)) else none
      else some (.place (.cell other) index)
  | .place network index => (network.cutPlaces id turn).map (.place · index)

def Value.cutPlacesAll {α : Type} (id : CellId) (turn : Nat) :
    List (Value α) → Option (List (Value α))
  | [] => some []
  | value :: rest => do
      let v ← value.cutPlaces id turn
      let vs ← Value.cutPlacesAll id turn rest
      some (v :: vs)

end

/-- Whether an affine scalar expression uses at most one network cell's places and no scalar cells. -/
def Value.affineCell? {α : Type} (operator : α → Option Operator) :
    Value α → Option (Option CellId)
  | .cell _ => none
  | .residual _ => some none
  | .place (.cell id) _ => some (some id)
  | .place _ _ => none
  | .tuple _ => none
  | .part _ _ _ => none
  | .choice _ _ _ => none
  | .apply body arguments =>
      let merge (left right : Option CellId) : Option (Option CellId) :=
        match left, right with
        | none, r => some r
        | l, none => some l
        | some a, some b => if a = b then some (some a) else none
      match operator body, arguments with
      | some .add, [left, right] | some .sub, [left, right] => do
          merge (← left.affineCell? operator) (← right.affineCell? operator)
      | some .neg, [inner] | some .widen, [inner] => inner.affineCell? operator
      | some .mul, [left, right] =>
          if left.isResidual then right.affineCell? operator
          else if right.isResidual then left.affineCell? operator
          else none
      | _, _ =>
          if arguments.all (·.isResidual) then some none else none

/-- How a value is a slope times one reading: the reading itself; a factor
that reads no cell times such a value, the factor first or second; a sum of two
such values of one reading; one of two such values of one reading, chosen by a
tag that reads no cell. -/
inductive Reading where
  | one
  | scale (factorFirst : Bool) (inner : Reading)
  | add (left right : Reading)
  | choice (left right : Reading)
  deriving DecidableEq, Repr

mutual

/-- **The reading a value is linear in**, and how: a cell's latent, or a cell
read at a key. Decided on the value's operators, so the certificate is built
from the answer and never searched for. -/
def linear {α : Type} [BEq α] (operator : α → Option Operator) :
    Value α → Option (Value α × Reading)
  | .cell id => some (.cell id, .one)
  | .residual _ => none
  | .tuple _ => none
  | .part _ _ _ => none
  | .place _ _ => none
  | .choice tag left right =>
      match tag.isResidual, linear operator left, linear operator right with
      | true, some (leaf, leftReading), some (other, rightReading) =>
          if leaf.same other then some (leaf, .choice leftReading rightReading) else none
      | _, _, _ => none
  | .apply body arguments =>
      match operator body, arguments, linearAll operator arguments with
      | some .mul, [left, right], [inLeft, inRight] =>
          if left.isResidual then inRight.map fun (leaf, reading) => (leaf, .scale true reading)
          else if right.isResidual then
            inLeft.map fun (leaf, reading) => (leaf, .scale false reading)
          else none
      | some .add, _, [some (left, leftReading), some (right, rightReading)] =>
          if left.same right then some (left, .add leftReading rightReading) else none
      | some .app, [.cell _, _], _ => some (.apply body arguments, .one)
      | _, _, _ => none

def linearAll {α : Type} [BEq α] (operator : α → Option Operator) :
    List (Value α) → List (Option (Value α × Reading))
  | [] => []
  | value :: rest => linear operator value :: linearAll operator rest

end

/-- Contracts for absorbing coupled Gaussian draws and scores into a single network cell. -/
structure NetworkContract (α : Type) where
  family : Ref
  draw? : Ref → List (Phrase α) → Option (Phrase α × List (Phrase α)) := fun _ _ => none
  scores : Phrase α → List (Phrase α × List (Phrase α)) := fun _ => []

/-- What the planner's facts say about calls and scores. `draws` gives the draw
facts a callee has at the written arguments. `scores` gives the score facts a
weight has. `operator` says what an argument phrase's operator is when it is
known. `scoresAny` says a family takes any weight as its likelihood, where the
weight reads only its cell and no other. `opens` is the body a callee grants at a call
site, with its parameters: its binders and sites are the call's own, so two
calls bind different cells. `network` gives the joint Gaussian network contract when present. -/
structure Contracts (α : Type) where
  draws : Ref → List (Phrase α) → List (DrawFact α) := fun _ _ => []
  scores : Phrase α → List (ScoreFact α) := fun _ => []
  operator : α → Option Operator := fun _ => none
  scoresAny : Ref → Bool := fun _ => false
  opens : Site → Ref → Option (List SourceId × Node α) := fun _ _ => none
  network : Option (NetworkContract α) := none

/-- The script. `delays` is `none` when no binder is named: every draw a family
reads unnamed is then delayed. `strict` forbids drawing a delayed latent before
its boundary. `enters` says which callees the planner may enter where they
grant a body. `depth` bounds how deep the callees it enters nest; a program's
own syntax may nest to any depth. `joint` plans coupled normal draws into one
network cell; `networkPad` sets initial spare nodes allocated for a loop. -/
structure Policy where
  delays : Option (List Site) := none
  strict : Bool := false
  enters : Ref → Bool := fun _ => true
  depth : Nat := 256
  joint : Bool := false
  networkPad : Nat := 0

def Policy.delayed (policy : Policy) (site : Site) : Bool :=
  match policy.delays with
  | none => true
  | some sites => sites.contains site

def Policy.names (policy : Policy) (site : Site) : Bool :=
  match policy.delays with
  | none => false
  | some sites => sites.contains site

/-- Where a statement stands. `returns` says only returns follow it in the
program or the innermost turn; `depth` counts the loop turns open. -/
structure Position where
  returns : Bool := true
  depth : Nat := 0
  outerLive : List SourceId := []

/-- One rule of the plan. `defer` defers a draw as its family's cell, or a memo
of a family's draws as the family's table: the cell in the frame after says
which. `extend` and `absorb` say how the mean or the reading is linear in the
cell; `absorb` names the key where the cell is a table, and gives no reading
where the family takes any weight as its likelihood. `absorbThrough` absorbs at
an observation or a key that reads other cells, and leaves the family's
predictive weight to be scored, which the steps after it do. `draw` names the
cell whose latent the residual draws, and whether that is reported: it is not
at the latent's own boundary. `forceKey` draws a table's latent at one key, and
says whether that is reported, as `draw` does; `readHeld` reads a key off the
variable it was drawn into. -/
inductive Step (α : Type) where
  | alias
  | pass
  | defer (cell : CellId) (family : Ref)
  | extend (parent child : CellId) (chain : Ref) (mean : Reading)
  | absorb (cell : CellId) (key : Option (Value α)) (reading : Option Reading)
  | absorbThrough (cell : CellId) (key : Option (Value α)) (reading : Reading)
  | draw (cell : CellId) (reported : Bool)
  | forceKey (cell : CellId) (key : Value α) (reported : Bool)
  | readHeld (cell : CellId) (key : Value α)
  | front (cell : CellId)
  | store (cell : CellId)
  | restate (cell : CellId)
  | network (cell : CellId) (family : Ref) (count : Nat)
  | grow (cell : CellId) (node : Nat) (origin : Site)
  | absorbRow (cell : CellId) (count : Nat)
  | newest (cell : CellId) (keep drop : Nat)

/-- Why the planner did not decide. `readsKey` is a memo the script names whose
entries' arguments read their key: a table delays one family's draw at every
key, and no fact says such entries are one. -/
inductive Refusal where
  | unbound (source : SourceId)
  | needsFact (callee : Ref)
  | readsKey (callee : Ref)
  | forbidden (cell : CellId)
  | noJoin (what : String)
  | ambiguous (families : List Ref)
  | tooDeep
  deriving DecidableEq, Repr

variable {α : Type}

/-- Steps, each with the frame it leads to. -/
abbrev Trace (α : Type) := List (Step α × Frame α)

/-- Whether drawing a cell at a statement is at the latent's own boundary: the
statement is a return, only returns follow, and no variable bound outside the
innermost turn reads the cell. -/
def atBoundary (position : Position) (frame : Frame α) (returning : Bool) (cell : CellId) : Bool :=
  returning && position.returns &&
    frame.reads.all fun read => position.depth ≤ read.depth || !read.value.cells.contains cell

/-- Whether drawing a table's latent at one key, at a statement, is at the
table's boundary: the statement is a return, only returns follow, and no loop
turn is open. It is the mark `Deriv.footprint` gives a `forceKey`, which is the
authority: a table has no proof that a turn's reads stay inside the turn, so a
key drawn in a turn is before the boundary. -/
def keyBoundary (position : Position) (returning : Bool) : Bool :=
  returning && position.returns && position.depth == 0

def drawSteps (frame : Frame α) (id : CellId) (reported : Bool) :
    ResidualId × Trace α × Frame α :=
  let (drawn, after) := frame.drawInto id
  let moves : Trace α := [(.draw id reported, after)]
  let result := after.cells.foldl (init := (moves, after)) fun (steps, current) cell =>
    match cell.resume, cell.parents with
    | some family, [] =>
        let cells := current.cells.map fun other =>
          if other.id == cell.id then { other with family, resume := none } else other
        let next := { current with cells }
        (steps ++ [(.restate cell.id, next)], next)
    | _, _ => (steps, current)
  (drawn, result)

/-- Draw the given cells and the cells they read, in order: the steps, the
frame after, and the variable each latent was drawn into. -/
def drawing (policy : Policy) (position : Position) (returning : Bool) (frame : Frame α)
    (cells : List CellId) : Except Refusal (Trace α × Frame α × List (CellId × ResidualId)) :=
  (frame.drawOrder cells).foldlM (init := ([], frame, [])) fun (steps, frame, settled) cell =>
    let reported := !atBoundary position frame returning cell
    if reported && policy.strict then .error (.forbidden cell)
    else
      let (drawn, moves, frame) := drawSteps frame cell reported
      .ok (steps ++ moves, frame, settled ++ [(cell, drawn)])

def drawAll (policy : Policy) (position : Position) (returning : Bool) (frame : Frame α)
    (cells : List CellId) : Except Refusal (Trace α × Frame α) := do
  let (steps, frame, _) ← drawing policy position returning frame cells
  return (steps, frame)

/-- A phrase read through the frame, or the variable it mentions that is not in
scope. -/
def readOrWith {α : Type} (operator : Option (α → Option Operator)) (frame : Frame α)
    (phrase : Phrase α) : Except Refusal (Value α) :=
  match phrase.readWith operator frame with
  | some value => .ok value
  | none =>
      match phrase.free.find? fun source => (frame.read? source).isNone with
      | some source => .error (.unbound source)
      | none => .error (.unbound ⟨0⟩)

def readOr {α : Type} (frame : Frame α) (phrase : Phrase α) : Except Refusal (Value α) :=
  readOrWith none frame phrase

/-- The frame with a cell moved first. -/
def Frame.front (frame : Frame α) (id : CellId) : Frame α :=
  match frame.cell? id with
  | some cell => { frame with cells := cell :: frame.cells.filter (·.id ≠ id) }
  | none => frame

/-- The steps that put a root cell first, where no cell before it reads it. -/
def frontSteps (frame : Frame α) (cell : CellId) : Option (Trace α) :=
  match frame.cells with
  | [] => none
  | first :: _ =>
      if first.id = cell then some []
      else if frame.cells.any (·.parents.contains cell) then none
      else some [(.front cell, frame.front cell)]

/-- A value as it reads after cells were drawn into variables. -/
def settledBy (settled : List (CellId × ResidualId)) (value : Value α) : Value α :=
  settled.foldl (init := value) fun value (cell, drawn) => value.settle cell drawn

/-- The cells a value reads, of those that may be drawn, drawn whole. -/
def drawWhole (policy : Policy) (position : Position) (returning : Bool) (within : CellId → Bool)
    (frame : Frame α) (value : Value α) (steps : Trace α) :
    Except Refusal (Trace α × Frame α × Value α) := do
  let (draws, frame, settled) ← drawing policy position returning frame (value.cells.filter within)
  return (steps ++ draws, frame, settledBy settled value)

/-- **What a value needs drawn to be read as a residual value.** A table read
at a key is read there alone: off the variable the key was drawn into, where
the table holds one, and otherwise by drawing the table's latent at that key,
which the table then holds. The cells a key reads are drawn first, and any
other cell is drawn whole. `returning` says the statement is a return, and
`within` which cells may be drawn: a table read at a key that reads a cell
outside them is drawn whole. The value comes back as it reads afterwards. -/
def readResidual [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (returning : Bool) (within : CellId → Bool) :
    Nat → Frame α → Value α → Trace α → Except Refusal (Trace α × Frame α × Value α)
  | 0, frame, value, steps => drawWhole policy position returning within frame value steps
  | fuel + 1, frame, value, steps =>
      match value.keyed? contracts.operator fun id =>
          within id && (frame.cell? id).any (·.keyed) with
      | none => drawWhole policy position returning within frame value steps
      | some (read, id, key) =>
          if key.cells.all within then do
            let (draws, frame, settled) ← drawing policy position returning frame key.cells
            let (read, key, value) := (settledBy settled read, settledBy settled key, settledBy settled value)
            match (frame.cell? id).filter (·.parents.isEmpty), frontSteps frame id with
            | some cell, some moves =>
                match cell.held.find? (·.1.same key) with
                | some (_, drawn) =>
                    readResidual policy contracts position returning within fuel frame
                      (value.readOff (·.same read) drawn)
                      (steps ++ draws ++ [(.readHeld id key, frame)])
                | none =>
                    let reported := !keyBoundary position returning
                    if reported && policy.strict then throw (.forbidden id)
                    let frame := frame.front id
                    let (drawn, frame) := frame.residual
                    let cells := frame.cells.map fun other =>
                      if other.id = id then
                        { other with
                          held := (key, drawn) :: other.held
                          place := .tuple [other.place, key, .residual drawn] }
                      else other
                    let frame := { frame with cells }
                    readResidual policy contracts position returning within fuel frame
                      (value.readOff (·.same read) drawn)
                      (steps ++ draws ++ moves ++ [(.forceKey id key reported, frame)])
            | _, _ => drawWhole policy position returning within frame value (steps ++ draws)
          else drawWhole policy position returning within frame value steps

/-- The steps and the frame at which values are read as residual values, at a
statement that is not a return. -/
def residualAt [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (frame : Frame α) (values : List (Value α)) : Except Refusal (Trace α × Frame α) := do
  let (steps, frame, _) ← readResidual policy contracts position false (fun _ => true)
    ((Value.cellsOf values).length + 1) frame (.tuple values) []
  return (steps, frame)

/-- A draw fact that applies at a frame, for the draw at `site`: the steps
before its rule, the rule, and the frame after, with the new latent's cell. -/
def applyDraw [BEq α] (contracts : Contracts α) (position : Position) (frame : Frame α)
    (binder : SourceId) (site : Site) :
    DrawFact α → Option (Trace α × Frame α × CellId)
  | .root family parameters _ => do
      let values ← parameters.mapM (·.read frame)
      guard (values.all (·.isResidual))
      let (place, frame) := frame.residual
      let id : CellId := { site }
      let frame := { frame with
        cells := { id, family, place := .residual place, depth := position.depth } :: frame.cells }
      let frame := frame.bind binder position.depth (.cell id)
      some ([(.defer id family, frame)], frame, id)
  | .chain chain parent child mean parameters _ keyed emission => do
      let meanValue ← mean.read frame
      let values ← parameters.mapM (·.read frame)
      guard (values.all (·.isResidual))
      let (.cell parentId, reading) ← linear contracts.operator meanValue | none
      let parentCell ← frame.cell? parentId
      guard (parentCell.family = parent && parentCell.keyed == keyed && parentCell.parents.isEmpty &&
        !parentCell.stored)
      let moves ← frontSteps frame parentId
      let frame := frame.front parentId
      let (place, frame) := frame.residual
      let id : CellId := { site }
      let cells := frame.cells.flatMap fun cell =>
        if cell.id = parentId then
          [{ cell with family := chain, place := .residual place, parents := [id]
                       resume := if emission then some parent else none },
           { id, family := child, place := .residual place, depth := position.depth }]
        else [cell]
      let frame := ({ frame with cells } : Frame α).bind binder position.depth (.cell id)
      some (moves ++ [(.extend parentId id chain reading, frame)], frame, id)

/-- **A score of a weight.** A fact that names a reading applies where the
reading is linear in a cell, or in a table at a key, and neither the
observation nor the key reads that cell. A family that takes any weight
applies where the weight reads its cell and no other.

Where the observation and the key read no cell and the cell is a root, the
cell absorbs where it stands: the residual scores the family's predictive
weight and names the moved statistic. Otherwise the cell absorbs through the
cells: no later cell may read it, it then reads the cells the observation and
the key read, and what is left is the predictive weight, which reads those
cells and is scored the same way.

Where no fact applies, what the weight reads is drawn and the residual scores
it. Where more than one applies the score is refused, naming their families:
which absorbs is the script's to say. -/
def planScore [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (finish : Frame α → Frame α) :
    Nat → Frame α → Value α → List (ScoreFact α) → Trace α → Except Refusal (Trace α × Frame α)
  | 0, frame, weight, _, steps => do
      let (draws, frame) ← residualAt policy contracts position frame [weight]
      let frame := finish frame
      return (steps ++ draws ++ [(.pass, frame)], frame)
  | fuel + 1, frame, weight, facts, steps => do
      let named : List (CellId × Ref × Option (Value α) × Reading × Value α) :=
        facts.filterMap fun fact => do
          let reading ← fact.reading.read frame
          let residual ← fact.residual.mapM (·.read frame)
          guard (residual.all (·.isResidual))
          let observed ← fact.observed.mapM (·.read frame)
          let (leaf, how) ← linear contracts.operator reading
          let (id, key) ←
            match leaf with
            | .cell id => some (id, none)
            | .apply _ [.cell id, key] => some (id, some key)
            | _ => none
          let read : Value α := .tuple (observed ++ key.toList)
          let cell ← frame.cell? id
          guard (cell.family = fact.family && cell.drawn.isNone && !read.cells.contains id &&
            cell.keyed == key.isSome)
          guard ((read.isResidual && cell.parents.isEmpty) || (frontSteps frame id).isSome)
          some (id, fact.family, key, how, read)
      let any : List (CellId × Ref) :=
        match weight.cells.eraseDups with
        | [id] =>
            (frame.cell? id).toList.filterMap fun cell =>
              if contracts.scoresAny cell.family && cell.drawn.isNone && !cell.keyed &&
                  cell.parents.isEmpty then some (id, cell.family)
              else none
        | _ => []
      let stands (id : CellId) (step : Step α) : Except Refusal (Trace α × Frame α) :=
        let (place, frame) := frame.residual
        let cells := frame.cells.map fun cell =>
          if cell.id = id then { cell with place := .residual place } else cell
        let frame := finish { frame with cells }
        .ok (steps ++ [(step, frame)], frame)
      match named, any with
      | [], [] => do
          let (draws, frame) ← residualAt policy contracts position frame [weight]
          let frame := finish frame
          return (steps ++ draws ++ [(.pass, frame)], frame)
      | [], [(id, _)] => stands id (.absorb id none none)
      | [(id, _, key, how, read)], [] =>
          let root := ((frame.cell? id).map (·.parents.isEmpty)).getD false
          if read.isResidual && root then
            stands id (.absorb id key (some how))
          else
            let moves := (frontSteps frame id).getD []
            let frame := frame.front id
            let before := frame.cell? id
            let place := (before.map (·.place)).getD (.tuple [])
            let parents := (((before.map (·.parents)).getD []) ++ read.cells).eraseDups
            let carrying := weight.residuals.eraseDups
            let carried : List (Value α) := carrying.map .residual
            let updates := (before.map (·.updates)).getD []
            let held := (Value.residualsOf updates).eraseDups.length
            let update := weight.rebind fun id => (carrying.idxOf? id).map fun index => ⟨held + index⟩
            let frame : Frame α :=
              { frame with
                cells := frame.cells.map fun cell =>
                  if cell.id = id then
                    { cell with
                      parents
                      updates := updates ++ [update]
                      place := if carried.isEmpty then cell.place else .tuple (cell.place :: carried) }
                  else cell }
            planScore policy contracts position finish fuel frame
              (.tuple (place :: parents.map .cell ++ carried)) []
              (steps ++ moves ++ [(.absorbThrough id key how, frame)])
      | _, _ => throw (.ambiguous (named.map (·.2.1) ++ any.map (·.2)))

/-- What `planStep` decides: steps and the frame after them, or a callee to
enter, with its parameters and its body. `asWritten` is the call passed as it
stands, where that needs nothing drawn and the script names nothing at it: the
decision where entering the body turns out to change no cell. -/
inductive Decision (α : Type) where
  | steps (steps : Trace α) (frame : Frame α)
  | enter (callee : Ref) (parameters : List SourceId) (body : Node α)
      (asWritten : Option (Trace α × Frame α))

/-- The value a branch or a loop examines has the cells it reads drawn. -/
def examine [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (frame : Frame α) (value : Phrase α) : Except Refusal (Trace α × Frame α) := do
  residualAt policy contracts position frame [← readOr frame value]

/-- **The decision at one statement**, whose result `binder` is bound to: the
steps, in order, and the frame after them, or the callee to enter.

* A return reads its value through the frame.
* A call is decided by its callee's facts first. A draw the script delays takes
  the one fact that applies. A draw the script does not delay, whose arguments
  read cells, extends a chain and draws the new latent where one chain fact
  applies.
* Where no fact answers, the call is entered where its callee grants a body and
  the script lets the planner enter it; a binder the script names must then
  read a cell. Otherwise a binder the script names is refused, and any other
  call is passed with the cells its arguments read drawn first.
* A memo of a draw the script delays, whose arguments do not read the key, is
  deferred as the family's table where a root fact applies. Any other memo the
  script names is refused, as reading its key where it does, and any other has
  the cells its body reads drawn whole.
* A score is decided by `planScore`: absorbed where one fact applies, passed
  where it reads no cell, and otherwise the cells it reads are drawn first.
* Where more than one fact applies to a draw, it is refused, naming their
  families.
* The value a branch or a loop examines has the cells it reads drawn.

Where cells are drawn for a value, a table read at a key is drawn at that key
alone (`readResidual`). -/
def planStep [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (frame : Frame α) (binder : SourceId) : Statement α → Except Refusal (Decision α)
  | .ret value => do
      let op := if policy.joint then some contracts.operator else none
      let value ← readOrWith op frame value
      let frame := frame.bind binder position.depth value
      return .steps [(.alias, frame)] frame
  | .examine value => do
      let (steps, frame) ← examine policy contracts position frame value
      return .steps steps frame
  | .score weight => do
      let op := if policy.joint then some contracts.operator else none
      let value ← readOrWith op frame weight
      let finish (frame : Frame α) : Frame α := frame.bind binder position.depth (.tuple [])
      if policy.joint then
        if let some net := contracts.network then
          let netMatches := (net.scores weight).filterMap fun (meanPhrase, observedPhrases) => do
            let reading ← meanPhrase.readWith op frame
            let observed ← observedPhrases.mapM (·.readWith op frame)
            guard (observed.all (·.isResidual))
            let some netId ← reading.affineCell? contracts.operator | none
            let cell ← frame.cell? netId
            let count ← cell.nodes
            guard (cell.drawn.isNone && cell.parents.isEmpty)
            let moves ← frontSteps frame netId
            some (netId, count, moves)
          match netMatches with
          | [(netId, count, moves)] =>
              let frame := frame.front netId
              let (place, frame) := frame.residual
              let cells := frame.cells.map fun cell =>
                if cell.id = netId then { cell with place := .residual place } else cell
              let frame := finish { frame with cells }
              return .steps (moves ++ [(.absorbRow netId count, frame)]) frame
          | _ :: _ :: _ => throw (.ambiguous [net.family])
          | [] => pure ()
      let (steps, frame) ← planScore policy contracts position
        finish (frame.cells.length + 1) frame
        value (contracts.scores weight) []
      return .steps steps frame
  | .memo site key callee arguments => do
      let passed (steps : Trace α) (frame : Frame α) : Decision α :=
        let (result, frame) := frame.residual
        let frame := frame.bind binder position.depth (.residual result)
        .steps (steps ++ [(.pass, frame)]) frame
      let facts := (contracts.draws callee arguments).filter fun fact =>
        !fact.named || policy.names site
      let tables := facts.filterMap fun fact =>
        match fact with
        | .root .. =>
            if arguments.all fun argument => !argument.free.contains key then
              (applyDraw contracts position frame binder site fact).map (fact.family, ·)
            else none
        | .chain .. => none
      match (if policy.delayed site then tables else []) with
      | _ :: _ :: _ => throw (.ambiguous (tables.map (·.1)))
      | [(_, _, frame, id)] =>
          let cells := frame.cells.map fun cell =>
            if cell.id = id then { cell with keyed := true } else cell
          let family := ((frame.cell? id).map (·.family)).getD callee
          let frame := { frame with cells }
          return .steps [(.defer id family, frame)] frame
      | [] =>
          if policy.names site then
            if facts.any (· matches .root ..) && arguments.any (·.free.contains key) then
              throw (.readsKey callee)
            throw (.needsFact callee)
          let (keyValue, scratch) := frame.residual
          let scratch := scratch.bind key position.depth (.residual keyValue)
          let values ← arguments.mapM (readOr scratch)
          let (steps, frame) ← drawAll policy position false frame (Value.cellsOf values)
          return passed steps frame
  | .call site callee arguments => do
      let op := if policy.joint then some contracts.operator else none
      let values ← arguments.mapM (readOrWith op frame)
      if policy.joint && policy.delayed site then
        if let some net := contracts.network then
          if let some (meanPhrase, noisePhrases) := net.draw? callee arguments then
            if let (some meanVal, some noiseVals) :=
                (meanPhrase.readWith op frame, noisePhrases.mapM (·.readWith op frame)) then
              if noiseVals.all (·.isResidual) then
                let growExisting (netId : CellId) (count : Nat) (moves : Trace α) :
                    Trace α × Frame α :=
                  let frame := frame.front netId
                  let (place, frame) := frame.residual
                  let cells := frame.cells.map fun other =>
                    if other.id = netId then
                      { other with place := .residual place, nodes := some (count + 1) }
                    else other
                  let frame := ({ frame with cells } : Frame α).bind binder position.depth
                    (.place (.cell netId) count)
                  (moves ++ [(.grow netId count site, frame)], frame)
                match meanVal.affineCell? contracts.operator with
                | some (some netId) =>
                    if let (some cell, some moves) := (frame.cell? netId, frontSteps frame netId) then
                      if let (some count, true, true) := (cell.nodes, cell.drawn.isNone, cell.parents.isEmpty) then
                        let (steps, frame) := growExisting netId count moves
                        return .steps steps frame
                | some none =>
                    let existing := frame.cells.filter fun cell =>
                      cell.nodes.isSome && cell.drawn.isNone && cell.parents.isEmpty
                    match existing with
                    | [netCell] =>
                        if let (some count, some moves) := (netCell.nodes, frontSteps frame netCell.id) then
                          let (steps, frame) := growExisting netCell.id count moves
                          return .steps steps frame
                    | [] =>
                        let pad := policy.networkPad
                        let (place0, frame) := frame.residual
                        let netId : CellId := { site }
                        let cell : Cell α :=
                          { id := netId, family := net.family, place := .residual place0,
                            depth := position.depth, nodes := some pad }
                        let netFrame : Frame α := { frame with cells := cell :: frame.cells }
                        let (place1, grownFrame) := netFrame.residual
                        let cells := grownFrame.cells.map fun other =>
                          if other.id = netId then
                            { other with place := .residual place1, nodes := some (pad + 1) }
                          else other
                        let grownFrame := ({ grownFrame with cells } : Frame α).bind binder position.depth
                          (.place (.cell netId) pad)
                        return .steps [(.network netId net.family pad, netFrame),
                          (.grow netId pad site, grownFrame)] grownFrame
                    | _ => pure ()
                | none => pure ()
      let facts := (contracts.draws callee arguments).filter fun fact =>
        !fact.named || policy.names site
      let passed (steps : Trace α) (frame : Frame α) : Trace α × Frame α :=
        let (result, frame) := frame.residual
        let frame := frame.bind binder position.depth (.residual result)
        (steps ++ [(.pass, frame)], frame)
      let applied (facts : List (DrawFact α)) : List (Ref × Trace α × Frame α × CellId) :=
        facts.filterMap fun fact =>
          (applyDraw contracts position frame binder site fact).map (fact.family, ·)
      let unanswered : Except Refusal (Decision α) :=
        match (if policy.enters callee then contracts.opens site callee else none) with
        | some (parameters, body) =>
            let asWritten :=
              if (Value.cellsOf values).isEmpty && !policy.names site then some (passed [] frame)
              else none
            return .enter callee parameters body asWritten
        | none => do
            if policy.names site then throw (.needsFact callee)
            let (steps, frame) ← residualAt policy contracts position frame values
            let (steps, frame) := passed steps frame
            return .steps steps frame
      let answers :=
        if policy.delayed site && !facts.isEmpty then
          (applied facts).map fun (family, steps, frame, _) => (family, steps, frame)
        else if (Value.cellsOf values).isEmpty then []
        else
          (applied (facts.filter fun fact => fact matches .chain ..)).map
            fun (family, steps, frame, id) =>
              let (_, moves, frame) := drawSteps frame id false
              (family, steps ++ moves, frame)
      match answers with
      | _ :: _ :: _ => throw (.ambiguous (answers.map (·.1)))
      | [(_, steps, frame)] => return .steps steps frame
      | [] => unanswered

/-- A plan: the rules that derive a program, in the program's shape, each with
the frame it leads to. `block` closes a nested block by forgetting the cells
nothing reads and capturing those residual values. `enter` derives a call
by its callee's body. -/
inductive Plan (α : Type) where
  | steps (steps : Trace α)
  | lift (body : Plan α)
  | enter (callee : Ref) (body : Plan α)
  | seq (first rest : Plan α)
  | block (body : Plan α) (forgotten : List CellId) (captured : List (Value α)) (after : Frame α)
  | branch (before : Trace α) (left right : Plan α)
  | loop (site : Site) (before : Trace α) (initial turn : Plan α)

/-- Where a residual variable is among the values a block captures as
variables. -/
def variableAt (holes : List (Bool × Value α)) (id : ResidualId) : Option Nat :=
  holes.findIdx? fun (whole, value) =>
    !whole && (match value with | .residual other => other == id | _ => false)

/-- **A block's end.** A drawn cell of a store holds its value again. The source
variables in scope before the block, and the block's result, stay; the cells
none of them reads are forgotten; each cell kept is placed at its own part of
the block's result, and the values captured come after them.

What is captured never evaluates a part of a value the source did not. A
variable that reads a cell keeps its value, with each residual variable the
block bound captured as itself, once. A variable that reads no cell, and is the
block's result or reads a variable the block bound, is captured whole, as one
value of its own: it is a value the frame reads, so it is safe where the frame
is defined. The result is so one captured value whatever the block returned,
which is how two arms that return different values leave one frame; and which
values are captured depends only on which variables read a cell, so two sides
that agree on that capture alike. Residual identities the block used are free
again. -/
def close [BEq α] (mark : Frame α) (result : SourceId) (frame : Frame α) :
    List CellId × List (Value α) × Frame α :=
  let scope := result :: mark.reads.map (·.source)
  let frame := frame.held
  let frame := { frame with reads := frame.reads.filter fun read => scope.contains read.source }
  let live := frame.live
  let forgotten := (frame.cells.filter fun cell => !live.contains cell.id).map (·.id)
  let cells := frame.cells.filter fun cell => live.contains cell.id
  let base := mark.nextResidual
  let first := base + cells.length
  let bound (value : Value α) : List ResidualId := value.residuals.filter (base ≤ ·.index)
  let (reads, holes) := frame.reads.foldl (init := ([], [])) fun (done, holes) read =>
    if read.value.isResidual && (read.source = result || !(bound read.value).isEmpty) then
      (done ++ [{ read with value := .residual ⟨first + holes.length⟩ }],
        holes ++ [(true, read.value)])
    else
      let holes := (bound read.value).foldl (init := holes) fun holes id =>
        if (variableAt holes id).isSome then holes else holes ++ [(false, .residual id)]
      let renamed (id : ResidualId) : Option ResidualId :=
        if id.index < base then none else (variableAt holes id).map fun index => ⟨first + index⟩
      (done ++ [{ read with value := read.value.rebind renamed }], holes)
  let cells := cells.mapIdx fun index cell =>
    { cell with
      place := .residual ⟨base + index⟩
      held := cell.held.filter fun (key, drawn) =>
        drawn.index < base && key.residuals.all (·.index < base) }
  (forgotten, holes.map (·.2),
    { frame with cells, reads, nextResidual := first + holes.length })

/-- Whether two cells have one structure: the family, the state, the cells the
statistic reads, the scores absorbed through them, and the keys held. Their
places may differ. -/
def Cell.alike [BEq α] (first second : Cell α) : Bool :=
  first.id = second.id && first.family = second.family && first.stored = second.stored &&
    first.drawn = second.drawn && first.parents = second.parents && first.resume = second.resume &&
    Value.sameAll first.updates second.updates && first.keyed = second.keyed &&
    first.nodes == second.nodes &&
    first.held.length = second.held.length &&
    (first.held.zip second.held).all fun ((key, drawn), (otherKey, otherDrawn)) =>
      key.same otherKey && drawn = otherDrawn

/-- Whether two frames have the same cells, in their order, each with one
structure. -/
def alike [BEq α] (left right : Frame α) : Bool :=
  left.cells.length = right.cells.length &&
    (left.cells.zip right.cells).all fun (first, second) => first.alike second

/-- Whether two frames a join's sides leave are one frame: the same cells with
one structure at the same places, and the same reads. -/
def agree [BEq α] (left right : Frame α) : Bool :=
  alike left right &&
    (left.cells.zip right.cells).all (fun (first, second) => first.place.same second.place) &&
    left.reads.length = right.reads.length &&
    (left.reads.zip right.reads).all fun (first, second) =>
      first.source = second.source && first.value.same second.value

/-- The cells of the frame a join starts from that its sides leave in different
states. -/
def disagreed (start : Frame α) (sides : List (Frame α)) : List CellId :=
  (start.cells.filter fun cell =>
    let states := sides.map fun side => (side.cell? cell.id).map (·.stored)
    match states with
    | [] => false
    | first :: rest => rest.any (· != first)).map (·.id)

/-- The cells that the values a variable reads at the sides' ends mention,
where those values differ. -/
def misread [BEq α] (sides : List (Frame α)) : List CellId :=
  match sides with
  | [] => []
  | first :: rest =>
      (first.reads.flatMap fun read =>
        let values := rest.filterMap fun side => side.read? read.source
        if values.all (·.same read.value) then []
        else read.value.cells ++ Value.cellsOf values).eraseDups

/-- The cells of the frame a join starts from that its sides do not leave
alike: one that two sides leave with different structures, or that one side
leaves and another does not. A cell no side leaves was drawn in each, and is
not one. -/
def reshaped [BEq α] (start : Frame α) (sides : List (Frame α)) : List CellId :=
  (start.cells.filter fun cell =>
    match sides.filterMap fun side => side.cell? cell.id with
    | [] => false
    | first :: rest => rest.length + 1 != sides.length || rest.any fun other => !first.alike other).map
      (·.id)

/-- **The frame two arms leave, as one frame over the branch's tag.** The arms
left the same cells, in their order and each with one structure, and read the
same variables. A place or a read that both arms left alike, over
the cells and the variables bound before the branch, stays. Any other is the
value of the arm that ran: each arm's own value, its residual variables read as
parts of what that arm returned. -/
def tagged [BEq α] (start left right : Frame α) : Option (Frame α) :=
  let base := start.nextResidual
  let tag : Value α := .residual ⟨base⟩
  let join (first second : Value α) : Value α :=
    if first.same second && first.residuals.all (·.index < base) then first
    else .choice tag (Value.parts base tag true first) (Value.parts base tag false second)
  if alike left right && left.reads.map (·.source) = right.reads.map (·.source) then
    some
      { cells := (left.cells.zip right.cells).map fun (first, second) =>
          { first with place := join first.place second.place }
        reads := (left.reads.zip right.reads).map fun (first, second) =>
          { first with value := join first.value second.value }
        nextResidual := base + 1 }
  else none

/-- **Sides that must end at one frame**: the arms of a branch, or a loop's
turn and no turn. The sides are planned from the frame, and each gives its
plan, the frame it leaves, and that frame with its cells named as the join's
start names them, which is the one the sides are compared by when they do not
agree. A loop's sides must leave the same frame. A branch's arms (`tagging`) must leave the same cells,
each with one structure in both, and what they then read differently is read by
the branch's tag. Where the sides leave a root cell in different states, the
cell is presented as its family's store and they are planned again. Where they
still differ, or where the stores cannot be joined inside a side, the cells
they differ in are drawn before the join and the sides are planned once more:
the cells the sides leave with different structures, and for a loop also the
cells in different states or read differently. -/
def joined [BEq α] (tagging : Bool) (policy : Policy) (position : Position) (frame : Frame α)
    (sides : Frame α → Except Refusal (List (Plan α × Frame α × Frame α))) :
    Except Refusal (Trace α × List (Plan α) × Frame α) := do
  let attempt (before : Trace α) (frame : Frame α) :
      Except Refusal (Option (Trace α × List (Plan α) × Frame α) × List (Frame α)) := do
    let planned ← sides frame
    match tagging, planned with
    | _, [] => throw (.noJoin "a join of no sides")
    | true, [(_, left, _), (_, right, _)] =>
        return ((tagged frame left right).map fun after => (before, planned.map (·.1), after),
          planned.map (·.2.2))
    | true, _ => throw (.noJoin "a branch of other than two arms")
    | false, (_, first, _) :: rest =>
        if rest.all fun (_, other, _) => agree first other then
          return (some (before, planned.map (·.1), first), planned.map (·.2.2))
        else return (none, planned.map (·.2.2))
  let (found, ends) ← attempt [] frame
  if let some result := found then return result
  let storable := (disagreed frame ends).filter fun id =>
    (frame.cell? id).any fun cell => cell.parents.isEmpty && !cell.stored
  let storeAll (cells : List CellId) : Trace α × Frame α :=
    cells.foldl (init := ([], frame)) fun (steps, frame) id =>
      let frame : Frame α :=
        { frame with
          cells := frame.cells.map fun cell =>
            if cell.id = id then { cell with stored := true } else cell }
      (steps ++ [(.store id, frame)], frame)
  let (stores, stored) := storeAll storable
  let (found, storedEnds) :=
    if storable.isEmpty then (none, ends)
    else
      match attempt stores stored with
      | .ok result => result
      | .error _ => (none, [])
  if let some result := found then return result
  let differing :=
    (if tagging then
        (if storedEnds.isEmpty then reshaped frame ends else reshaped stored storedEnds)
      else if storedEnds.isEmpty then storable ++ misread ends ++ reshaped frame ends
      else disagreed stored storedEnds ++ misread storedEnds ++
        reshaped stored storedEnds).eraseDups.filter fun id =>
        (frame.cell? id).isSome
  if differing.isEmpty then throw (.noJoin "sides that differ in what a variable reads")
  let kept := storable.filter fun id => !differing.contains id
  let (keeps, plain) := storeAll kept
  let (draws, drawn) ← drawAll policy position false plain differing
  let (found, _) ← attempt (keeps ++ draws) drawn
  match found with
  | some result => return result
  | none => throw (.noJoin "sides that differ after their cells are drawn")

def restoreOrder (outer frame : Frame α) : Trace α × Frame α :=
  let rec restore : List CellId → List CellId → Option (Trace α × Frame α)
    | [], _ => some ([], frame)
    | id :: rest, current => do
        if id :: rest == current then return ([], frame)
        let (moves, after) ← restore rest (current.erase id)
        let front ← frontSteps after id
        return (moves ++ front, after.front id)
  let current := frame.cells.map (·.id)
  let order := outer.cells.map (·.id)
  if current == order then ([], frame)
  else
    let kept := order.filter current.contains
    if kept.length != current.length then ([], frame)
    else (restore kept current).getD ([], frame)

/-- A side of a join, closed. `mark` is the frame the join started from, whose
variables stay, and `outer` the frame the side started from, whose cells are
not the side's own. Of the cells the side's own block bound, those the
variables that stay still read are drawn, a table read at a key at that key
alone (`readResidual`), and the rest are forgotten undrawn, so the frame it
leaves holds only cells it started with. A side that `keeps` draws none: the
cells its block bound that are still read stay delayed. -/
def closeSide [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (mark outer : Frame α) (keeps : Bool) (result : SourceId) (plan : Plan α) (frame : Frame α) :
    Except Refusal (Plan α × Frame α) := do
  let scope := result :: mark.reads.map (·.source)
  let stay := frame.reads.filter fun read => scope.contains read.source
  let values := stay.map (·.value)
  let (draws, frame, read) ← readResidual policy contracts position true
    (fun id => !keeps && (outer.cell? id).isNone) ((Value.cellsOf values).length + 1) frame
    (.tuple values) []
  let after : List (SourceId × Value α) :=
    match read with
    | .tuple parts => (stay.map (·.source)).zip parts
    | _ => []
  let frame := { frame with
    reads := frame.reads.map fun read =>
      match after.find? (·.1 = read.source) with
      | some (_, value) => { read with value }
      | none => read }
  let (moves, frame) := restoreOrder outer frame
  let (forgotten, captured, frame) := close mark result frame
  return (.block (.seq plan (.steps (draws ++ moves))) forgotten captured frame, frame)

/-- Whether a callee's body, entered, changed no cell and left its result
reading none: the call passed as it stands derives the same. -/
def unchanged [BEq α] (before after : Frame α) (result : SourceId) : Bool :=
  before.cells.length = after.cells.length &&
    ((before.cells.zip after.cells).all fun (one, other) =>
      one.alike other && one.place.same other.place) &&
    (after.read? result).all (·.isResidual)

/-- Retain only the newest `keep` nodes of network cell `id`, dropping the oldest `drop` nodes. -/
def applyNewest {α : Type} (id : CellId) (keep drop : Nat) (frame : Frame α) :
    Option (Step α × Frame α) := do
  let (place, frame) := frame.residual
  let cells := frame.cells.map fun cell =>
    if cell.id = id then { cell with nodes := some keep, place := .residual place } else cell
  let reads ← frame.reads.mapM fun read => do
    let value ← read.value.cutPlaces id drop
    some { read with value }
  return (.newest id keep drop, { frame with cells, reads })

/-- Prune dead front nodes of a single joint Gaussian network cell before `rest`,
when observations follow, when dropped nodes match or exceed live nodes (keeping
unrolled chains bounded at `O(d)` rows), or before a loop turn returns. -/
def pruneNetworkBefore {α : Type} (policy : Policy)
    (live : List SourceId) (rest : Node α) (frame : Frame α) :
    Option (Step α × Frame α) := do
  if !policy.joint then none
  match frame.cells with
  | [netCell] =>
      let nNodes ← netCell.nodes
      if nNodes == 0 then none
      let liveReads := frame.reads.filter fun r => live.contains r.source
      let referenced := liveReads.flatMap fun r => r.value.placeNodes netCell.id
      if referenced.isEmpty then none
      let cut := referenced.foldl min nNodes
      let keep := nNodes - cut
      if cut == 0 || keep == 0 then none
      if rest.startsWithScore || cut ≥ keep || rest.onlyReturns then
        applyNewest netCell.id keep cut { frame with reads := liveReads }
      else none
  | _ => none

/-- Append a final step sequence to a plan. -/
def appendSteps {α : Type} (plan : Plan α) (steps : Trace α) : Plan α :=
  if steps.isEmpty then plan else .seq plan (.steps steps)

/-- The plan of a program whose constructors nest no deeper than the fuel,
with `enter` the plan of a callee's body. A call whose body, entered, changes
no cell is passed as it stands. -/
def planWith [BEq α] (policy : Policy) (contracts : Contracts α)
    (enter : Ref → Position → Frame α → SourceId → Node α → Except Refusal (Plan α × Frame α)) :
    Nat → Position → Frame α → SourceId → Node α → Except Refusal (Plan α × Frame α)
  | 0, _, _, _, _ => .error .tooDeep
  | _ + 1, position, frame, binder, .statement statement => do
      match ← planStep policy contracts position frame binder statement with
      | .steps steps frame => return (.steps steps, frame)
      | .enter callee parameters body asWritten =>
          let arguments ←
            match statement with
            | .call _ _ arguments => arguments.mapM (readOr frame)
            | _ => pure []
          let inner := (parameters.zip arguments).foldl (init := frame) fun inner (parameter, value) =>
            inner.bind parameter position.depth value
          let calleePos : Position :=
            { position with outerLive := parameters ++ frame.reads.map (·.source) ++ position.outerLive }
          let (bodyPlan, after) ← enter callee calleePos inner binder body
          let named := match statement with
            | .call site _ _ => policy.names site
            | _ => false
          if named && (after.read? binder).all (·.isResidual) then throw (.needsFact callee)
          match asWritten with
          | some (steps, passed) =>
              if unchanged frame after binder then return (.steps steps, passed)
          | none => pure ()
          return (.enter callee bodyPlan,
            { after with reads := after.reads.filter fun read => !parameters.contains read.source })
  | fuel + 1, position, frame, binder, .lift body => do
      let (bodyPlan, after) ← planWith policy contracts enter fuel position frame binder body
      return (.lift bodyPlan, after)
  | fuel + 1, position, frame, binder, .bind bound first rest => do
      let inner : Position :=
        { position with
          returns := position.returns && rest.onlyReturns
          outerLive := rest.free.filter (· ≠ bound) ++ position.outerLive }
      let (firstPlan, after) ← planWith policy contracts enter fuel inner frame bound first
      let entered : Plan α → Bool
        | .enter _ (.steps _) => false
        | .enter _ _ => true
        | _ => false
      let (firstPlan, after) :=
        if first.isBlock || entered firstPlan then
          let (forgotten, captured, after) := close frame bound after
          (.block firstPlan forgotten captured after, after)
        else (firstPlan, after)
      let liveAfter := rest.free ++ position.outerLive
      let (firstPlan, after) :=
        match pruneNetworkBefore policy liveAfter rest after with
        | some (step, pruned) => (appendSteps firstPlan [(step, pruned)], pruned)
        | none => (firstPlan, after)
      let (restPlan, after) ← planWith policy contracts enter fuel position after binder rest
      return (.seq firstPlan restPlan, after)
  | fuel + 1, position, frame, binder, .branch scrutinee leftBound left rightBound right => do
      let (examined, frame) ← examine policy contracts position frame scrutinee
      let arm (start : Frame α) (bound : SourceId) (node : Node α) :
          Except Refusal (Plan α × Frame α × Frame α) := do
        let (payload, inner) := start.residual
        let (armPlan, after) ← planWith policy contracts enter fuel position
          (inner.bind bound position.depth (.residual payload)) binder node
        let (armPlan, after) ← closeSide policy contracts position start start false binder armPlan after
        return (armPlan, after, after)
      let (before, plans, after) ← joined true policy position frame fun start => do
        return [← arm start leftBound left, ← arm start rightBound right]
      match plans with
      | [leftPlan, rightPlan] => return (.branch (examined ++ before) leftPlan rightPlan, after)
      | _ => throw (.noJoin "a branch of other than two arms")
  | fuel + 1, position, frame, binder, .foldM site initial list state item turn => do
      let (examined, frame) ← examine policy contracts position frame list
      let inner : Position := { returns := true, depth := position.depth + 1 }
      let finishLoop (before : Trace α) (startPlan turnPlan : Plan α) (after : Frame α) :
          Plan α × Frame α :=
        let value := (after.read? state).getD (.tuple [])
        (.loop site (examined ++ before) startPlan turnPlan,
          { after with reads := after.reads.filter (·.source ≠ state) }.bind binder
            position.depth value)
      let scalarFold : Except Refusal (Plan α × Frame α) := do
        let sides (keeps : Bool) (start : Frame α) :
            Except Refusal (List (Plan α × Frame α × Frame α)) := do
          let (startPlan, begun) ← planWith policy contracts enter fuel { position with returns := false }
            start state initial
          let (startPlan, begun) ← closeSide policy contracts { position with returns := false }
            start start keeps state startPlan begun
          let (invariant, names) := begun.carried site
          let (element, body) := invariant.residual
          let body := body.bind item inner.depth (.residual element)
          let (turnPlan, turned) ← planWith policy contracts enter fuel inner body state turn
          let (turnPlan, turned) ← closeSide policy contracts { inner with returns := turn.tailReturns }
            start invariant keeps state turnPlan turned
          let before (id : CellId) : CellId := ((names.find? (·.2 = id)).map (·.1)).getD id
          return [(startPlan, invariant, begun),
            (turnPlan, (turned.carried site).1, turned.renamed before)]
        let (before, plans, after) ←
          match joined false policy position frame (sides true) with
          | .ok found => pure found
          | .error _ => joined false policy position frame (sides false)
        match plans with
        | [startPlan, turnPlan] => return finishLoop before startPlan turnPlan after
        | _ => throw (.noJoin "a loop of other than a start and a turn")
      if policy.joint && frame.cells.isEmpty then
        let trimScope (f : Frame α) : Frame α :=
          { f with reads := f.reads.filter fun r =>
              r.source == state || frame.reads.any (·.source == r.source) }
        let outerSources := frame.reads.map (·.source)
        let initPos : Position := { position with returns := false, outerLive := outerSources }
        let turnPos : Position := { inner with outerLive := outerSources }
        let (probePlan, probeBegun) ← planWith { policy with networkPad := 0 } contracts enter fuel
          initPos frame state initial
        match probeBegun.cells with
        | [netCell] =>
            if let some nStart := netCell.nodes then
              if nStart > 0 then
                let probeTrimmed := trimScope probeBegun
                let some stateRead := probeTrimmed.read? state
                  | throw (.noJoin "network loop has no state read")
                let referenced := stateRead.placeNodes netCell.id
                if referenced.isEmpty then
                  throw (.noJoin "network loop state carries no nodes")
                let cutStart := referenced.foldl min nStart
                let keep := nStart - cutStart
                if keep == 0 then throw (.noJoin "network loop keeps zero nodes")
                let outerReadsNet := probeTrimmed.reads.any fun r =>
                  r.source ≠ state && r.value.cells.contains netCell.id
                if outerReadsNet then throw (.noJoin "network cell read outside loop state")
                let some probeCut :=
                  (if cutStart > 0 then (applyNewest netCell.id keep cutStart probeTrimmed).map (·.2)
                   else some probeTrimmed)
                  | throw (.noJoin "network start state drops a kept node")
                let (_, closedProbe) ← closeSide policy contracts initPos
                  frame frame true state probePlan probeCut
                let (invariant, names) := closedProbe.carried site
                let carriedId := ((names.find? (·.1 = netCell.id)).map (·.2)).getD netCell.id
                let (element, body) := invariant.residual
                let body := body.bind item turnPos.depth (.residual element)
                let (turnPlan, turned) ← planWith policy contracts enter fuel turnPos body state turn
                let [turnedCell] := turned.cells
                  | throw (.noJoin "network turn changed cell count")
                if turnedCell.id ≠ carriedId then throw (.noJoin "network turn replaced carried cell")
                let some totalTurn := turnedCell.nodes
                  | throw (.noJoin "network turn lost node count")
                if totalTurn < keep then throw (.noJoin "network turn shrank below kept nodes")
                let kTurn := totalTurn - keep
                let turnedTrimmed := trimScope turned
                let (turnPlan', turned') ←
                  if kTurn > 0 then
                    let some (step, turnedAfter) := applyNewest carriedId keep kTurn turnedTrimmed
                      | throw (.noJoin "network turn state drops a kept node")
                    pure (appendSteps turnPlan [(step, turnedAfter)], turnedAfter)
                  else pure (turnPlan, turnedTrimmed)
                let (turnPlanClosed, turnedClosed) ←
                  closeSide policy contracts { turnPos with returns := false }
                    frame invariant true state turnPlan' turned'
                let (turnedInv, _) := turnedClosed.carried site
                if !agree invariant turnedInv then
                  throw (.noJoin "network turn did not preserve loop frame")
                let (startPlan', begun') ←
                  if cutStart > 0 then
                    let some (step, begunAfter) := applyNewest netCell.id keep cutStart probeTrimmed
                      | throw (.noJoin "network start drops a kept node")
                    pure (appendSteps probePlan [(step, begunAfter)], begunAfter)
                  else pure (probePlan, probeTrimmed)
                let (startPlanClosed, _) ←
                  closeSide policy contracts initPos
                    frame frame true state startPlan' begun'
                return finishLoop [] startPlanClosed turnPlanClosed invariant
              else scalarFold
            else scalarFold
        | _ => scalarFold
      else scalarFold

/-- The plan of a program that enters callees nested no deeper than a depth.
Inside a callee's body the callee grants no body: a call to itself is decided
as a call, so entering ends whatever the depth. -/
def planTo [BEq α] (policy : Policy) : Nat → Contracts α → Position → Frame α → SourceId → Node α →
    Except Refusal (Plan α × Frame α)
  | 0, contracts, position, frame, binder, node =>
      planWith policy contracts (fun _ _ _ _ _ => .error .tooDeep) (node.height + 1) position frame
        binder node
  | depth + 1, contracts, position, frame, binder, node =>
      planWith policy contracts
        (fun callee => planTo policy depth
          { contracts with
            opens := fun site other => if other = callee then none else contracts.opens site other })
        (node.height + 1) position frame binder node

/-- **The plan of a program**, whose result `binder` is bound to. Callees are
entered to the depth the script allows; a program that needs more is refused.
The program is itself a block, closed where it ends: the cells it leaves are
the latents still delayed, which the collapsed program draws for the result. -/
def plan [BEq α] (policy : Policy) (contracts : Contracts α) (position : Position)
    (frame : Frame α) (binder : SourceId) (node : Node α) : Except Refusal (Plan α × Frame α) :=
  let run (policy : Policy) : Except Refusal (Plan α × Frame α) := do
    let (body, after) ← planTo policy policy.depth contracts position frame binder node
    let (forgotten, captured, after) := close frame binder after
    return (.block body forgotten captured after, after)
  if policy.joint then
    run policy
  else
    match run { policy with strict := true } with
    | .ok found => .ok found
    | .error scalarRefusal =>
        if contracts.network.isSome && (policy.delays.isNone || node.allCalls policy.delayed) then
          match run { policy with strict := true, joint := true } with
          | .ok found => .ok found
          | .error _ =>
              if policy.strict then .error scalarRefusal else run policy
        else if policy.strict then .error scalarRefusal
        else run policy

end RePPL.Inference.Marginal.Marginalize.Plan

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
