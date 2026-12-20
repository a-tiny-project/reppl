module

public import Lean.Data.Json
public import Probability.Inference.KnowledgeCompilation.Certificate
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Circuits.Protocol

open Probability.Inference.KnowledgeCompilation

structure Checked (source : Circuit) where
  compilation : Compilation
  accepted : checkCompilation source compilation = true

@[trust_claim] theorem Checked.sound {source : Circuit} (checked : Checked source)
    (assignment : Nat → Bool) :
    checked.compilation.diagram.eval assignment (checked.compilation.rootAt source.root) =
      source.eval assignment :=
  checkCompilation_sound checked.accepted assignment

section

open Lean

def schema : String := "reppl.certificate/v3"

def tuple (json : Json) (size : Nat) : Except String (Array Nat) := do
  let values ← fromJson? (α := Array Nat) json
  if values.size != size then throw s!"expected a tuple of {size} natural numbers"
  return values

def operation (json : Json) : Except String Operation := do
  let values ← tuple json 4
  match values[0]!, values[1]!, values[2]!, values[3]! with
  | 0, 0, 0, 0 => return .falsity
  | 1, 0, 0, 0 => return .truth
  | 2, key, 0, 0 => return .variable key
  | 3, condition, whenTrue, whenFalse => return .ite condition whenTrue whenFalse
  | _, _, _, _ => throw "unknown operation or noncanonical unused fields"

def node (json : Json) : Except String Node := do
  let values ← tuple json 3
  return ⟨values[0]!, values[1]!, values[2]!⟩

def claim (json : Json) : Except String Claim := do
  let values ← tuple json 8
  let statement : Statement := ⟨values[0]!, values[1]!, values[2]!, values[3]!⟩
  let rule ← match values[4]!, values[5]!, values[6]!, values[7]! with
    | 0, 0, 0, 0 => pure Rule.terminal
    | 1, key, low, high => pure (Rule.split key low high)
    | _, _, _, _ => throw "unknown rule or noncanonical unused fields"
  return ⟨statement, rule⟩

def circuit (json : Json) : Except String Circuit := do
  let variables ← json.getObjValAs? Nat "variables"
  let operations ← (← json.getObjValAs? (Array Json) "operations").mapM operation
  let root ← json.getObjValAs? Nat "root"
  return ⟨variables, operations, root⟩

def operationJson : Operation → Json
  | .falsity => toJson (#[0, 0, 0, 0] : Array Nat)
  | .truth => toJson (#[1, 0, 0, 0] : Array Nat)
  | .variable key => toJson #[2, key, 0, 0]
  | .ite condition whenTrue whenFalse => toJson #[3, condition, whenTrue, whenFalse]

/-- Where a request asks the producer to put the circuit's variables in the
diagram: `strict` has variable zero at the root, `reverse` the last variable,
and `auto` leaves the two to the producer, which returns the smaller
certificate. The certificate states the order it used. -/
inductive Order where
  | strict
  | reverse
  | auto

def Order.name : Order → String
  | .strict => "strict"
  | .reverse => "reverse"
  | .auto => "auto"

/-- The work a request allows the producer: the certificate's diagram nodes
and claims, and the recursive `ite` calls that build the diagram. A capacity
the request leaves out is the producer's own, and a request past one is
refused by name. -/
structure Capacity where
  nodes : Option Nat := none
  claims : Option Nat := none
  iteCalls : Option Nat := none

def Capacity.json (capacity : Capacity) : Json :=
  Json.mkObj <| [("nodes", capacity.nodes), ("claims", capacity.claims),
    ("ite_calls", capacity.iteCalls)].filterMap fun (name, bound) =>
      bound.map fun bound => (name, toJson bound)

def request (source : Circuit) (order : Order := .strict) (capacity : Capacity := {}) : Json :=
  Json.mkObj [
    ("variables", toJson source.variables),
    ("operations", Json.arr (source.operations.map operationJson)),
    ("root", toJson source.root),
    ("order", order.name),
    ("capacity", capacity.json)]

def decode (source : Circuit) (text : String) : Except String (Checked source) := do
  let json ← Json.parse text
  if (← json.getObjValAs? String "schema") != schema then throw "unsupported certificate schema"
  let nodes ← (← json.getObjValAs? (Array Json) "nodes").mapM node
  let roots ← json.getObjValAs? (Array Nat) "roots"
  let claims ← (← json.getObjValAs? (Array Json) "claims").mapM claim
  let steps ← json.getObjValAs? (Array Nat) "steps"
  let order ← json.getObjValAs? (List Nat) "order"
  let compilation : Compilation := ⟨order, ⟨nodes⟩, roots, claims, steps⟩
  if accepted : checkCompilation source compilation = true then return ⟨compilation, accepted⟩
  else throw "invalid circuit compilation certificate"

end
end RePPL.Inference.Circuits.Protocol
