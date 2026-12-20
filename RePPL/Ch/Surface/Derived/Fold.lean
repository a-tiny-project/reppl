module
public import RePPL.Ch.Syntax.Core

import RePPL.Ch.Surface.Core

@[expose] public section

set_option autoImplicit false

/-!
# Sequencing and return at a grade

Code generic in its grade, such as a fold's initial code and step, sequences
and returns through `Fold.seq` and `Fold.unit`. Each matches on the grade, so
the code it builds reduces at either grade. The fold itself is the core
constructor `Code.foldM`.
-/

namespace RePPL.Ch.Surface.Derived.Fold

variable {context : Syntax.Core.Ctx}

/-- Sequence two probabilistic steps that share the same grade (`prob` or
`sfin`), keeping the combined step at that grade for generic fold combinators. -/
def seq {first result : Syntax.Type.Ty} :
    {grade : Syntax.Type.Grade} →
      Syntax.Core.Code context grade first →
      Syntax.Core.Code (first :: context) grade result →
      Syntax.Core.Code context grade result :=
  Syntax.Core.Code.seq

/-- Return a deterministic value inside a generic fold combinator at either
grade: directly as `pure value` for `.prob`, or lifted via `lift (pure value)`
for `.sfin`. -/
def unit {result : Syntax.Type.Ty} :
    {grade : Syntax.Type.Grade} →
      Syntax.Core.Val context result →
      Syntax.Core.Code context grade result
  | .prob, value => ch% pure value
  | .sfin, value => ch% lift (pure value)

end RePPL.Ch.Surface.Derived.Fold
