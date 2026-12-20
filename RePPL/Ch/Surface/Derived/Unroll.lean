module

public import RePPL.Ch.Surface.Derived.TabulateM

@[expose] public section

/-! # Choosing where to sequence a `vmap`

`unroll` reads each argument from the input tensor at the current index.
`TabulateM.tabulateM` supplies the order and writes the result at that index.

`prepareLanes` separates a pure prefix. A table reader can visit this
tabulation in order and leave the remaining effects under `vmap`.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Unroll

open Syntax.Core Syntax.Binding Syntax.Type

variable {context : Ctx} {shape : Shape} {argument ty : Ty}

/-- Read the body's argument at `lane` and each older variable in place. -/
abbrev laneAt {head : Ty} (values : Val context (.tensor shape argument))
    (lane : Val (head :: context) (.index shape)) :
    Substitution (argument :: context) (head :: context) :=
  Substitution.replaceHead (.tensorIndex (values.rename (Renaming.weaken head)) lane)

/-- Run a `vmap` in row-major order, overwriting every position of `initial`. -/
abbrev unroll {grade : Grade} (values : Val context (.tensor shape argument))
    (body : Code (argument :: context) grade ty) (initial : Val context (.tensor shape ty)) :
    Code context grade (.tensor shape ty) :=
  TabulateM.tabulateM (body.subst (laneAt values (.var .head))) initial

/-- Inside the second map, the first two variables come from a single pair.
The tensor of all pairs sits below the current lane. -/
def lanePair {prepared : Ty} (shape : Shape) :
    Substitution (prepared :: argument :: context)
      (.product prepared argument :: .tensor shape (.product prepared argument) :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail .head => .projectSecond (.var .head)
  | _, .tail (.tail old) => .var (.tail (.tail old))

/-- Compute a value for each lane, then run the body on that value and the original argument. -/
abbrev prepareLanes {prepared result : Ty} {grade : Grade} (values : Val context (.tensor shape argument))
    (prepare : Val (argument :: context) prepared)
    (body : Code (prepared :: argument :: context) grade result) : Code context grade (.tensor shape result) :=
  .bind (.ret (.tabulate ((Phrase.pair prepare (.var .head)).subst (laneAt values (.var .head)))))
    (.vmap (.var .head) (body.subst (lanePair shape)))

end RePPL.Ch.Surface.Derived.Unroll
