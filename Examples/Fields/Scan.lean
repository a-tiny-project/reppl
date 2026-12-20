module

public import RePPL.Ch.Data.Field
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace Examples.Fields.Scan

open scoped RePPL
open RePPL.Ch RePPL.Ch.Syntax.Type

ch def squaredDistance {n : Nat} (x y : ℝ^[n]) ⊢ ℝ :=
  ∑ i : Fin [n], (x[i] - y[i]) * (x[i] - y[i])

ch def line {n : Nat} (origin direction : ℝ^[n]) ⊢ ℝ → ℝ^[n] :=
  fun (t : ℝ) => ⟨(i : Fin [n]) ↦ origin[i] + t * direction[i]⟩

abbrev Disk : Ty := ty% {center : ℝ^[2], radius : ℝ≥0, transmission : 𝕀}

ch def attenuate (disk : Disk) (point : ℝ^[2]) : ℝ≥0 :=
  let r := toReal disk.radius
  if squaredDistance disk.center point ≤ r * r then toNNReal (toReal disk.transmission) else 1

ch def transmission (disks : List Disk) ⊢ ℝ^[2] → ℝ≥0 :=
  Field.foldMap disks attenuate (fun (a b : ℝ≥0) => a * b) 1

ch def scan (disks : List Disk) (origin direction : ℝ^[2]) ⊢ ℝ → ℝ≥0 :=
  Field.pullback (line origin direction) (transmission disks)

ch def filters : List Disk :=
  [{center := [0, 0], radius := 1, transmission := 1/2},
   {center := [2, 0], radius := 1, transmission := 1/3}]

end Examples.Fields.Scan
