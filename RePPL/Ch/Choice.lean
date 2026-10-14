import RePPL.Ch.Data
import RePPL.Ch.TypeNotation

set_option autoImplicit false

namespace RePPL.Ch

open Problib.Probability

/-- A finite inverse-CDF value expression over one bound Uniform draw. -/
structure Decoder (context : Ctx) (result : Ty) where
  value : (context, 𝕀) ⊢ result
  thresholds : List NNRat

private def quoteRow {context : Ctx} {result : Ty} (data : Data result)
    (value : result.denote Finite.base) : Except String (context ⊢ result) :=
  match data.quoteFinite? value with
  | some literal => .ok literal
  | none => .error "a finite decoder value has no quotation as Church code"

private def decodeRows {context : Ctx} {result : Ty} (data : Data result)
    (cumulative : NNRat) : List (result.denote Finite.base × NNRat) →
      Except String (Decoder context result)
  | [] => .error "a finite decoder requires positive probability mass"
  | [(value, _)] => do
      return ⟨← quoteRow data value, []⟩
  | (value, weight) :: rest => do
      let threshold := cumulative + weight
      if bounded : (threshold : Rat) ≤ 1 then
        let literal ← quoteRow data value
        let tail ← decodeRows data threshold rest
        return {
          value := Val.ite (Val.intervalLt (Val.var .head) (Val.interval ⟨threshold, bounded⟩))
            literal tail.value
          thresholds := threshold :: tail.thresholds
        }
      else
        throw "finite decoder thresholds exceed unit probability"

/-- Synthesize Church values from a probability table, omitting zero rows. -/
def Decoder.ofRows {context : Ctx} {result : Ty} (data : Data result)
    (rows : List (result.denote Finite.base × NNRat)) :
    Except String (Decoder context result) := do
  if (FiniteMeasure.mk rows).total ≠ 1 then
    throw "categorical weights must sum to one"
  decodeRows data 0 (rows.filter fun row => decide (row.2 ≠ 0))

/-- One Uniform draw decoded by the threshold value. -/
def Decoder.code {context : Ctx} {result : Ty} (decoder : Decoder context result) :
    context ⊢ Prob result :=
  Code.bind Uniform (Code.ret decoder.value)

end RePPL.Ch
