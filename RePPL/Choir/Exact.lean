module
public import RePPL.Choir.Semantics.Decode

public import RePPL.Ch.Exact.Table
public import RePPL.Choir.Lower
public import RePPL.Choir.Semantics
public import RePPL.Choir.Exact.Context
public import RePPL.Choir.Experiment.Selection
public import RePPL.Ch.Surface.Literal
public import Lean.Data.Json
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

namespace RePPL.Choir.Exact

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Lean

def decimal? (value : Rat) : Option Json :=
  (List.range 19).findSome? fun exponent =>
    let scaled := value * (10 ^ exponent : Nat)
    if scaled.den == 1 then some (Json.num ⟨scaled.num, exponent⟩) else none

def input? : {ty : Ty} → Val [] ty → Option Json
  | _, .unit => some .null
  | _, .bool value => some (.bool value)
  | _, .nat value => some (.str (toString value))
  | _, .atom value => some (.str value)
  | _, .rat _ literal => decimal? literal.val
  | _, .pair left right => do pure (.arr #[← input? left, ← input? right])
  | _, _ => none

def value? : (ty : Ty) → ty.denote Exact.Core.base → Option Json
  | .unit, _ => some .null
  | .bool, (value : Bool) => some (.bool value)
  | .nat, (value : Nat) => some (.str (toString value))
  | .atom, (value : String) => some (.str value)
  | .real _, value => some (.str value.val.render)
  | .product left right, ((first, second) : left.denote Exact.Core.base × right.denote Exact.Core.base) =>
      match value? left first, value? right second with
      | some first, some second => some (.arr #[first, second])
      | _, _ => none
  | _, _ => none

def components :
    (first : Ty) →
      (rest : List Ty) →
      Val [] (Context.tuple first rest) →
      Option (Substitution (first :: rest) [])
  | _, [], value =>
      some fun
        | .head => value
  | _, earlier :: rest, .pair front last =>
      (components earlier rest front).map fun substitution => fun
        | .head => last
        | .tail bound => substitution bound
  | _, _ :: _, _ => none

@[runtime_only] def read? [Lower.Fusion.Fusions] {ty : Ty} (input : Val [] ty) :
    Option (Dialect.Value ty) := do
  let emitted ← Lower.lower 0 input [] 1
  let tree ← Semantics.Symbolic.Eval.evalOps Semantics.Symbolic.Value.Store.empty 1 emitted.2.1
  let final ← Semantics.Symbolic.Convert.leaf? tree
  let value ← final.read emitted.1 ty
  Semantics.Symbolic.Convert.reify ty value

structure Reference (argument result : Ty) where
  module : Dialect.Module
  argument : Dialect.Value argument
  table : Exact.Table (Dialect.Value result)

inductive TableError where
  | context
  | argument
  | lowering (budget : Dialect.Loops)
  | evaluation
  | decoding
  deriving DecidableEq, Repr

def TableError.describe : TableError → String
  | .context => "the input does not match the program's parameter tuple"
  | .argument => "the reference interpreter could not read the input as a closed value"
  | .lowering (.within budget) => s!"the program could not be lowered with a loop budget of {budget}"
  | .lowering .exact => "the program could not be lowered with unbounded loops"
  | .evaluation => "the lowered program did not yield a finite table. Check for a continuous draw \
      that reaches the result, another draw or a control operation"
  | .decoding => "a result of the reference interpreter has no exact value"

@[runtime_only] def checkedReference [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (input : Val [] (Context.tuple first rest))
    (budget : Nat := 0) : Except TableError (Reference (Context.tuple first rest) result) := do
  let _ ← (Exact.components first rest input).getDM (.error .context)
  let argument ← (read? input).getDM (.error .argument)
  let module ← (Lower.lowerWithinAt budget (Context.uncurry program)).getDM (.error (.lowering budget))
  let table ← (Semantics.runModuleAt result module ⟨Context.tuple first rest, argument⟩).getDM
    (.error .evaluation)
  pure ⟨module, argument, table⟩

@[runtime_only] def reference? [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (input : Val [] (Context.tuple first rest))
    (budget : Nat := 0) : Option (Reference (Context.tuple first rest) result) :=
  (checkedReference program input budget).toOption

def decodeTable? (result : Ty) (table : Exact.Table (Dialect.Value result)) :
    Option (Exact.Table (result.denote Exact.Core.base)) :=
  if table.weights.all (fun row => (Semantics.Decode.decode result row.1).isSome) then
    some (Semantics.Decode.decodedTable result table)
  else none

@[runtime_only] def checkedClosed [Lower.Fusion.Fusions] {result : Ty} (program : Code [] .prob result)
    (budget : Dialect.Loops := .exact) : Except TableError (Exact.Table (result.denote Exact.Core.base)) := do
  let module ← (Lower.lowerWithin budget program).getDM (.error (.lowering budget))
  let table ← (Semantics.runModule result module).getDM (.error .evaluation)
  (decodeTable? result table).getDM (.error .decoding)

@[runtime_only] def checkedTable [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (input : Val [] (Context.tuple first rest))
    (budget : Nat := 0) : Except TableError (Exact.Table (result.denote Exact.Core.base)) := do
  let reference ← checkedReference program input budget
  (decodeTable? result reference.table).getDM (.error .decoding)

@[runtime_only] def table? [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (input : Val [] (Context.tuple first rest))
    (budget : Nat := 0) : Option (Exact.Table (result.denote Exact.Core.base)) :=
  (checkedTable program input budget).toOption

def orderAlgebra :
    TyFold.Lazy.Algebra
      (fun ty => Option (ty.denote Exact.Core.base → ty.denote Exact.Core.base → Ordering))
      (fun _ => PUnit) (fun _ => PUnit) := by
  constructor <;> intros
  case unit => exact some fun _ _ => .eq
  case bool => exact some fun left right => compare (show Bool from left) right
  case nat => exact some fun left right => compare (show Nat from left) right
  case atom => exact some fun left right => compare (show String from left) right
  case product left right onLeft onRight =>
    exact do
      let first ← onLeft ()
      let second ← onRight ()
      pure fun left right =>
        match first left.1 right.1 with
        | .eq => second left.2 right.2
        | order => order
  case fieldsNil => exact PUnit.unit
  case fieldsCons => exact PUnit.unit
  case listNil => exact PUnit.unit
  case listCons => exact PUnit.unit
  all_goals exact none

def valueOrder (ty : Ty) :
    Option (ty.denote Exact.Core.base → ty.denote Exact.Core.base → Ordering) :=
  TyFold.Lazy.walk orderAlgebra ty

@[runtime_only] def law? [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result) (input : Val [] (Context.tuple first rest))
    (budget : Nat := 0) : Except String Json := do
  let some inputJson := input? input | throw "an exact point is not a JSON literal"
  let table ← (checkedTable program input budget).mapError fun reason =>
    s!"{reason.describe} at {inputJson.compress}"
  let some rows := Exact.Table.rationalRows? table.weights
    | throw s!"a weight at {inputJson.compress} is not rational"
  let rows ← match valueOrder result with
    | some order => pure (rows.mergeSort fun left right => order left.1 right.1 != Ordering.gt)
    | none =>
        if rows.isEmpty then pure rows else throw "a result value has no JSON form"
  let mut merged : Array (String × Json × Rat) := #[]
  for (value, weight) in rows do
    let some json := value? result value | throw "a result value has no JSON form"
    let key := json.compress
    match merged.findIdx? (·.1 == key) with
    | some index => merged := merged.modify index fun (k, j, w) => (k, j, w + weight.val)
    | none => merged := merged.push (key, json, weight.val)
  let law := merged.filter (·.2.2 != 0) |>.map fun (_, json, weight) =>
    Json.mkObj [("value", json), ("probability",
      .str (if weight.den == 1 then toString weight.num else s!"{weight.num}/{weight.den}"))]
  return Json.mkObj [("input", inputJson), ("law", .arr law)]

@[runtime_only] def document [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result)
    (points : List (Val [] (Context.tuple first rest))) (budget : Nat := 0) :
    Except String Json := do
  let mut seen : Array String := #[]
  let mut laws : Array Json := #[]
  for point in points do
    let some key := (input? point).map Json.compress | throw "an exact point is not a JSON literal"
    unless seen.contains key do
      seen := seen.push key
      laws := laws.push (← law? program point budget)
  return Json.mkObj [("schema", "reppl-exact/1"),
    ("method", "finite enumeration of the prepared delivered program"),
    ("points", .arr laws)]

def interval? (numerator denominator : Nat) : Option (Val [] (.real .unitInterval)) :=
  if positive : 1 ≤ denominator then
    if bounded : numerator ≤ denominator then
      some (.rat .unitInterval (Surface.Literal.interval numerator denominator positive bounded))
    else none
  else none

structure Spec where
  name : String
  first : Ty
  rest : List Ty
  result : Ty
  program : Code (first :: rest) .prob result
  points : List (Val [] (Context.tuple first rest))
  attempts : Nat := 0

def Spec.ofProgram (name : String) {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result)
    (points : List (Val [] (Context.tuple first rest))) (attempts : Nat := 0) : Spec :=
  ⟨name, first, rest, result, program, points, attempts⟩

def exportAll [Lower.Fusion.Fusions] (specs : List Spec)
    (selection : Experiment.Selection.ExportSelection) : IO Unit := do
  IO.FS.createDirAll selection.directory
  for spec in selection.select (·.name) specs do
    match document spec.program spec.points spec.attempts with
    | .ok json => IO.FS.writeFile (selection.directory / s!"{spec.name}.exact.json") json.compress
    | .error reason => throw (IO.userError s!"{spec.name}: exact law refused: {reason}")

end RePPL.Choir.Exact

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
