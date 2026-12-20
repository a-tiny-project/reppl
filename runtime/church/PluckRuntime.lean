import Lean.Data.Json

/-! Pluck's certificate producer, called in process.

One string crosses in each direction. The answer is evidence to be checked, and
nothing here is trusted: `RePPL.Inference.Circuits.Protocol.decode`, or
the kernel's check of the tables `read` packs, decides whether a certificate is
accepted. This module is beside
`ChurchRuntime` because it too must be compiled for an elaborator to call it.

A certificate states every entry of its diagram and proof, millions for a large
network, and the elaborator interprets the code of the libraries it has not
loaded as shared objects. `read` turns a certificate into the packed numbers a
table states, here, where it is compiled, so the elaborator's own work is in
the number of literals and not of entries.
-/

set_option autoImplicit false

namespace PluckRuntime

/-- Compile a circuit request, as `Protocol.request` writes one, to a
`reppl.certificate/v3` certificate. A request Pluck cannot read, or one past its
certificate capacities, comes back as the reason. -/
@[extern "reppl_pluck_lean_certify"]
opaque certify (request : @& String) : Except String String

open Lean

/-- One table of a certificate, its rows packed at one bit width per field. A row's fields
are its tuple's entries, the first in the lowest bits. A literal holds `chunk` rows, the first
in the lowest bits. -/
structure Packed where
  width : Nat
  size : Nat
  literals : Array Nat

/-- The tables of a certificate: the variable order, each variable's position in it, the
diagram's nodes, the proof's claims, and the roots and claim of each source operation. -/
structure Tables where
  order : Packed
  positions : Packed
  nodes : Packed
  claims : Packed
  roots : Packed
  steps : Packed

private def natural (json : Json) : Except String Nat :=
  match json with
  | .num ⟨.ofNat value, 0⟩ => .ok value
  | _ => json.getNat?

private def tuple (size : Nat) (json : Json) : Except String (Array Nat) := do
  let .arr values := json | throw s!"expected a tuple of {size} natural numbers"
  if values.size != size then throw s!"expected a tuple of {size} natural numbers"
  values.mapM natural

private def packRows (width bits : Nat) (rows : Array (Array Nat)) (low high : Nat) : Nat :=
  if high ≤ low then 0
  else if high = low + 1 then
    (rows[low]?.getD #[]).foldr (fun entry total => total <<< width ||| entry) 0
  else
    let middle := (low + high) / 2
    packRows width bits rows middle high <<< (bits * (middle - low)) |||
      packRows width bits rows low middle
termination_by high - low

/-- Pack `rows` of `fields` entries each, `chunk` rows to a literal. -/
def pack (chunk fields : Nat) (rows : Array (Array Nat)) : Packed :=
  let width := (rows.foldl (fun (most : Nat) (row : Array Nat) => row.foldl max most) 0).log2 + 1
  let bits := width * fields
  { width, size := rows.size
    literals := (Array.range ((rows.size + chunk - 1) / chunk)).map fun index =>
      packRows width bits rows (index * chunk) (min (index * chunk + chunk) rows.size) }

/-- Read a certificate of schema `schema` into its tables, packed for `chunk` rows a literal.
Its entries are taken as they are; the kernel's check of the tables is the check of the
certificate. -/
def read (schema : String) (chunk : Nat) (certificate : String) : Except String Tables := do
  let json ← Json.parse certificate
  if (← json.getObjValAs? String "schema") != schema then throw "unsupported certificate schema"
  let rows (field : String) (size : Nat) : Except String (Array (Array Nat)) := do
    (← json.getObjValAs? (Array Json) field).mapM (tuple size)
  let numbers (field : String) : Except String (Array (Array Nat)) := do
    (← json.getObjValAs? (Array Json) field).mapM fun value => return #[← natural value]
  let order ← numbers "order"
  let positions := order.size.fold (init := Array.replicate order.size #[0])
    fun place _ table =>
      let index := order.size - 1 - place
      let key := order[index]![0]!
      if key < table.size then table.set! key #[index] else table
  let pack := pack chunk
  return {
    order := pack 1 order
    positions := pack 1 positions
    nodes := pack 3 (← rows "nodes" 3)
    claims := pack 8 (← rows "claims" 8)
    roots := pack 1 (← numbers "roots")
    steps := pack 1 (← numbers "steps") }

end PluckRuntime
