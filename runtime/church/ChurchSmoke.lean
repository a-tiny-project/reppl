import Church.Native
import RePPL.Inference.Exact.Enumerated
import RePPL.Choir.Deliver
import RePPL.Choir.Lower
import RePPL.Choir.Lower.Fusion.Default
import RePPL.Inference.Density.Enumerated

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace ChurchSmoke

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Choir.Lower ChurchRuntime Church.Native

def source : ⊢ Measure 𝔹 :=
  ch% do
    score (3 : ℝ≥0)
    return true

noncomputable def answer :
    RePPL.Inference.Exact.Encoded.ChurchDensityAnswer Carrier.Space.FirstOrderContext.nil.space .nil
      .bool .sfin source :=
  RePPL.Inference.Exact.Enumerated.enumeratedStockDensityValue .bool

#deliver densityValue : Val [.bool] (.real .nonneg) := answer.exhibit.value

def density : ⊢ (𝔹 → ℝ≥0) := ch% fun (point : 𝔹) => densityValue point

theorem density_exact : density = .lam answer.exhibit.value := rfl

def program : [𝔹] ⊢ Prob ℝ≥0 := ch% point ⊢ pure (densityValue point)

theorem program_exact : program = .ret answer.exhibit.value := rfl

private def check (label : String) (actual expected : Float) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"churchSmoke: {label}: expected {expected}, received {actual}")

def run : IO Unit := do
  let some module := lowerWithinAt 0 program
    | throw (IO.userError "churchSmoke: the derived density did not lower")
  let native ← compileAs ⟨.bool, .sum .unit (.real .nonneg)⟩ module (data := some ⟨1 <<< 12, none⟩)
  for (point, expected) in [(true, 3), (false, 0)] do
    match ← native.call point with
    | .inl () => throw (IO.userError "churchSmoke: runtime table traversal exhausted")
    | .inr value => check (toString point) value expected
  IO.println "churchSmoke: derived Boolean density returned true=3, false=0"

end ChurchSmoke

def main : IO UInt32 := do
  try
    ChurchSmoke.run
    return 0
  catch error =>
    IO.eprintln error.toString
    return 1
