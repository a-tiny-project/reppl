import Church.Native
import RePPL.Ag.Derive
import RePPL.Ag.Density.Finite
import RePPL.Choir.Lower

/-! The native release's deterministic self-check. A source puts three units
of mass at true. Its derived density against Boolean counting measure is
three at true and zero at false. The delivered program is lowered, written,
compiled and called in this executable's run, with both Boolean arguments.
-/

set_option autoImplicit false

namespace RePPL.Church.Smoke

open RePPL.Ch RePPL.Ag RePPL.Choir RePPL.Church
open Problib.Probability

def source : ⊢ Measure 𝔹 :=
  .bind (.score (.nnrat (1 + 1 + 1))) (.ret (.bool true))

def counting : Finite.Table Bool :=
  ⟨[(false, Finite.NNTerm.one), (true, Finite.NNTerm.one)]⟩

noncomputable def answer : DensityAnswer source counting := by derive

/-- The computable delivery, pinned to the derive answer below. -/
def density : ⊢ (𝔹 → ℝ≥0) :=
  .lam (.ite (.var .head) (.nnrat (1 + 1 + 1)) (.nnrat 0))

/-- This runnable branch is exactly the derived exhibit, by kernel reduction. -/
theorem density_exact : density = answer.exhibit.val := by
  with_unfolding_all rfl

def program : [𝔹] ⊢ Prob ℝ≥0 :=
  .ret (.app (density.weaken .bool) (.var .head))

/-- The runnable phrase applies the delivered branch to its entry argument. -/
theorem program_exact :
    program = .ret (.app (.lam (.ite (.var .head) (.nnrat (1 + 1 + 1)) (.nnrat 0)))
      (.var .head)) := rfl

private def check (label : String) (actual expected : Float) : IO Unit := do
  unless actual == expected do
    throw (IO.userError s!"churchSmoke: {label}: expected {expected}, received {actual}")

def run : IO Unit := do
  let some module := lowerWithinAt 0 program
    | throw (IO.userError "churchSmoke: the derived density did not lower")
  let native ← compileAs ⟨.bool, .nnreal⟩ module
  check "true" (← native.call true) 3
  check "false" (← native.call false) 0
  IO.println "churchSmoke: derived Boolean density returned true=3, false=0"

end RePPL.Church.Smoke

def main : IO UInt32 := do
  try
    RePPL.Church.Smoke.run
    return 0
  catch error =>
    IO.eprintln error.toString
    return 1
