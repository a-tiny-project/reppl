import Lean.Data.Json
import RePPL.Inference.Certificate
import Trust.Claim

namespace RePPL.Inference

/-- Compiler output admitted for this particular user-owned circuit. -/
structure Checked (source : Circuit) where
  compilation : Compilation
  accepted : checkCompilation source compilation = true

/-- Admission proves the circuit result for every assignment. -/
@[trust_claim] theorem Checked.sound {source : Circuit} (checked : Checked source)
    (assignment : Nat → Bool) :
    checked.compilation.diagram.eval assignment
      (checked.compilation.rootAt source.root) = source.eval assignment :=
  checkCompilation_sound checked.accepted assignment

namespace Protocol

open Lean

/-- Versioned structural evidence. Weights never pass through the compiler. -/
def schema : String := "reppl.certificate/v1"

private def tuple (json : Json) (size : Nat) : Except String (Array Nat) := do
  let values ← fromJson? (α := Array Nat) json
  if values.size != size then
    throw s!"expected a tuple of {size} natural numbers"
  return values

private def operation (json : Json) : Except String Operation := do
  let values ← tuple json 4
  match values[0]!, values[1]!, values[2]!, values[3]! with
  | 0, 0, 0, 0 => return .falsity
  | 1, 0, 0, 0 => return .truth
  | 2, key, 0, 0 => return .variable key
  | 3, condition, whenTrue, whenFalse => return .ite condition whenTrue whenFalse
  | _, _, _, _ => throw "unknown operation or noncanonical unused fields"

private def node (json : Json) : Except String Node := do
  let values ← tuple json 3
  return ⟨values[0]!, values[1]!, values[2]!⟩

private def claim (json : Json) : Except String Claim := do
  let values ← tuple json 8
  let statement : Statement := ⟨values[0]!, values[1]!, values[2]!, values[3]!⟩
  let rule ← match values[4]!, values[5]!, values[6]!, values[7]! with
    | 0, 0, 0, 0 => pure Rule.terminal
    | 1, key, low, high => pure (Rule.split key low high)
    | _, _, _, _ => throw "unknown rule or noncanonical unused fields"
  return ⟨statement, rule⟩

/-- Parse the circuit independently of any certificate or backend result. -/
def circuit (json : Json) : Except String Circuit := do
  let variables ← json.getObjValAs? Nat "variables"
  let operations ← (← json.getObjValAs? (Array Json) "operations").mapM operation
  let root ← json.getObjValAs? Nat "root"
  return ⟨variables, operations, root⟩

private def operationJson : Operation → Json
  | .falsity => toJson (#[0, 0, 0, 0] : Array Nat)
  | .truth => toJson (#[1, 0, 0, 0] : Array Nat)
  | .variable key => toJson #[2, key, 0, 0]
  | .ite condition whenTrue whenFalse => toJson #[3, condition, whenTrue, whenFalse]

/-- The compiler request has no probability or proof fields. -/
def request (source : Circuit) : Json := Json.mkObj [
  ("variables", toJson source.variables),
  ("operations", Json.arr (source.operations.map operationJson)),
  ("root", toJson source.root)]

/-- Decode structural evidence and bind it to the original request before checking. -/
def decode (source : Circuit) (text : String) : Except String (Checked source) := do
  let json ← Json.parse text
  if (← json.getObjValAs? String "schema") != schema then
    throw "unsupported certificate schema"
  let echoed ← circuit json
  if echoed.variables != source.variables || echoed.operations != source.operations ||
      echoed.root != source.root then
    throw "certificate belongs to a different circuit"
  let nodes ← (← json.getObjValAs? (Array Json) "nodes").mapM node
  let roots ← json.getObjValAs? (Array Nat) "roots"
  let claims ← (← json.getObjValAs? (Array Json) "claims").mapM claim
  let steps ← json.getObjValAs? (Array Nat) "steps"
  let compilation : Compilation := ⟨⟨nodes⟩, roots, claims, steps⟩
  if accepted : checkCompilation source compilation = true then
    return ⟨compilation, accepted⟩
  else
    throw "invalid circuit compilation certificate"

end Protocol
end RePPL.Inference
