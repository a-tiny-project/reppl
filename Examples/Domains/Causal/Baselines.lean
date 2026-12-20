module

public import Examples.Domains.Causal.Binary

@[expose] public section

namespace Examples.Domains.Causal.Baselines

def deltaP (counts : Binary.Counts) : Option Rat := do
  let present := counts.presentEffect + counts.presentNoEffect
  let absent := counts.absentEffect + counts.absentNoEffect
  if present == 0 || absent == 0 then none
  else some ((counts.presentEffect : Rat) / present - (counts.absentEffect : Rat) / absent)

def causalPower (counts : Binary.Counts) (generative : Bool) : Option Rat := do
  let difference ← deltaP counts
  let absent := (counts.absentEffect : Rat) / (counts.absentEffect + counts.absentNoEffect)
  let denominator := if generative then 1 - absent else absent
  if denominator == 0 then none
  else some ((if generative then difference else -difference) / denominator)

def confirmingInstances (counts : Binary.Counts) (generative : Bool) : Option Rat :=
  let total :=
    counts.presentEffect + counts.presentNoEffect + counts.absentEffect + counts.absentNoEffect
  if total == 0 then none
  else
    let value := ((counts.presentEffect : Rat) + counts.absentNoEffect -
        counts.presentNoEffect -
        counts.absentEffect) / total
    some (if generative then value else -value)

def chiSquare (counts : Binary.Counts) : Option Rat :=
  let present := counts.presentEffect + counts.presentNoEffect
  let absent := counts.absentEffect + counts.absentNoEffect
  let effect := counts.presentEffect + counts.absentEffect
  let noEffect := counts.presentNoEffect + counts.absentNoEffect
  let determinant := (counts.presentEffect : Int) * counts.absentNoEffect -
    (counts.presentNoEffect : Int) * counts.absentEffect
  if present * absent * effect * noEffect == 0 then none
  else
    some (((present + absent : Nat) : Rat) * (determinant : Rat) * (determinant : Rat) /
      ((present : Rat) * absent * effect * noEffect))

end Examples.Domains.Causal.Baselines
