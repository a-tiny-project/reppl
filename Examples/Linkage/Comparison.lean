module

public import Examples.Linkage.Plans
public import RePPL.Ch.Exact.Table.Moments
public import RePPL.Choir.Exact
public import RePPL.Choir.Lower.Fusion.Default

@[expose] public section

set_option autoImplicit false

namespace Examples.Linkage.Comparison

open RePPL RePPL.Ch Ch.Exact
open Plans

structure Readings where
  evidence : Moments
  shared : Moments
  smyth : Moments

@[runtime_only] def measurements (sampler : ⊢ Prob ((𝔹 × String × String) × ℝ≥0)) :
    Except String Readings := do
  let table ← (Choir.Exact.checkedClosed sampler).mapError (·.describe)
  return {
    evidence := ← table.readMoments Prod.snd
    shared := ← table.readMoments fun draw => if draw.1.1 = true then draw.2 else .zero
    smyth := ← table.readMoments fun draw => if draw.1.2.1 == "Smyth" then draw.2 else .zero }

@[runtime_only] def integrated (_ : Unit) : Except String Moments := do
  let table ← (Choir.Exact.checkedClosed projected).mapError (·.describe)
  table.readMoments Prod.snd

@[runtime_only] def report (_ : Unit) : Except String String := do
  let mut lines := #[]
  for (label, sampler) in [("Sample", sampled), ("Enumerate after same", delivered),
      ("Enumerate all", enumerated)] do
    let readings ← measurements sampler
    lines := lines.push s!"{label}\n  evidence    {readings.evidence}\n  same        {readings.shared}\n  first Smyth {readings.smyth}"
  return String.intercalate "\n" (lines.push s!"Integrate names\n  first Smyth {← integrated ()}").toList

end Examples.Linkage.Comparison
