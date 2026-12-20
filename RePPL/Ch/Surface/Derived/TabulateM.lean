module

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Surface.Derived.Fold
public import RePPL.Ch.Syntax.Binding.Substitution

@[expose] public section

/-! # A sequential tabulate

`tabulateM entry seed` runs `entry` once per index of a static shape, in
enumeration order (`Shape.enumerate`, the row-major order), and writes each
result into its lane of a tensor that starts at `seed`. It is one `foldM` over
the shape's `positions` (`lanes`), whose step runs the entry at the lane
(`step`) and writes the result there (`write`).

The entries read only the context, never the tensor being built, so the order
fixes no dependence between lanes: the law is the product of the entries over
the indices, and with entries that return values it is the `tabulate` of those
values (`Fold.TabulateM.tabulateM_unit_embed`).

Every lane overwrites the seed, so its value never reaches the result. The seed
must be a value: it is returned, never run. An entry that is a value seeds with
its value at one index, bound once and broadcast (`seeded`); a client whose
entries draw must seed with some other tensor, since running an entry to seed
would draw once more.
-/

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.TabulateM

variable {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape} {ty : Syntax.Type.Ty}

/-- The indices of a shape in enumeration order. -/
def lanes (shape : Syntax.Type.Shape) : Syntax.Core.Val context (.list (.index shape)) :=
  .nullary (.positions shape)

/-- Write the head into the lane beneath it, in the tensor beneath both. -/
def write : Syntax.Core.Val (ty :: .index shape :: .tensor shape ty :: context) (.tensor shape ty) :=
  .tabulate (.ite (.indexEq (.var .head) (.var (.tail (.tail .head))))
    (.var (.tail .head))
    (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var .head)))

/-- The entry's index is the lane; its context sits beneath the tensor. -/
def atLane : Syntax.Binding.Renaming (.index shape :: context) (.index shape :: .tensor shape ty :: context) :=
  Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (.tensor shape ty))

/-- One lane: run the entry at the lane and write the result into it. -/
def step {grade : Syntax.Type.Grade} (entry : Syntax.Core.Code (.index shape :: context) grade ty) :
    Syntax.Core.Code (.index shape :: .tensor shape ty :: context) grade (.tensor shape ty) :=
  Fold.seq (entry.rename atLane) (Fold.unit write)

/-- Populate a fixed-shape tensor by running a probabilistic or scored step
`entry` once at every coordinate index in row-major order and writing each
outcome into its slot of the tensor.

Implemented as a `Code.foldM` over `lanes shape` starting from `seed`,
preserving `grade` (`prob` or `sfin`). Because `entry` reads only the index and
outer context, its law is the independent product over all coordinates. -/
def tabulateM {grade : Syntax.Type.Grade} (entry : Syntax.Core.Code (.index shape :: context) grade ty)
    (seed : Syntax.Core.Val context (.tensor shape ty)) :
    Syntax.Core.Code context grade (.tensor shape ty) :=
  .foldM (Fold.unit seed) (step entry) (lanes shape)

/-- A shape's first index in enumeration order, when it has one: zero on
every axis. -/
def first? : (shape : Syntax.Type.Shape) → Option (Syntax.Type.Shape.Index shape)
  | [] => some ()
  | 0 :: _ => none
  | (_ + 1) :: rest => (first? rest).map fun index => (⟨0, Nat.succ_pos _⟩, index)

/-- Read the entry at `first`, whatever its index. -/
def atFirst (first : Syntax.Type.Shape.Index shape) :
    Syntax.Binding.Substitution (.index shape :: context) context
  | _, .head => .literal (.index shape) first
  | _, .tail boundVar => .var boundVar

/-- The entry's context beneath a bound entry value. -/
def underFirst : Syntax.Binding.Renaming (.index shape :: context) (.index shape :: ty :: context) :=
  Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken ty)

/-- The sequential tabulate of an entry that is a value, seeded by its value at
`first` broadcast: the value is bound once, so the seed reads nothing the
entry reads, and every lane then overwrites it. -/
def seeded {grade : Syntax.Type.Grade} (entry : Syntax.Core.Val (.index shape :: context) ty)
    (first : Syntax.Type.Shape.Index shape) : Syntax.Core.Code context grade (.tensor shape ty) :=
  Fold.seq (Fold.unit (entry.subst (atFirst first)))
    (tabulateM (Fold.unit (entry.rename underFirst)) (.tabulate (.var (.tail .head))))

end RePPL.Ch.Surface.Derived.TabulateM
