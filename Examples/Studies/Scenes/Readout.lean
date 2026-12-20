module

public import RePPL.Ch.Exact.Table.Moments
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Choir.Exact
public import RePPL.Choir.Lower.Fusion.Default

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes.Readout

open RePPL RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.ListLaw (denoteDecode)

abbrev Output (result : Ty) := result.denote Ch.Exact.Core.base

def labels (xs : Output (.list .nat)) : List Nat :=
  denoteDecode Ch.Exact.Core.base .nat xs

structure Reading where
  evidence : Rat
  posterior : Rat
  variance : Rat
  deriving DecidableEq, Repr

instance : ToString Reading where
  toString r := s!"evidence {r.evidence}, posterior {r.posterior}, weight variance {r.variance}"

@[runtime_only] def observe {result : Ty} (program : Code [] .prob (.product result (.real .nonneg)))
    (event : Output result → Bool) : Except String Reading := do
  let law ← (Choir.Exact.checkedClosed program).mapError (·.describe)
  let stats ← law.readMoments Prod.snd
  let mass := law.integral fun (value, w) => if event value then w else .zero
  let some joint := mass.rational? | throw "expected a rational event mass"
  let evidence := stats.mean.val
  unless evidence > 0 do throw "posterior needs positive evidence"
  return ⟨evidence, joint.val / evidence, stats.variance⟩

end Examples.Studies.Scenes.Readout
