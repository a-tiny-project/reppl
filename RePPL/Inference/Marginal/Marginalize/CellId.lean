module

public import RePPL.Ch.Syntax.Site
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Init.Meta.Defs
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Meta.Defs
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Cell identities

A cell is named by where the program creates it. A cell a draw delays is named
by the site of the binder whose draw it delays. A cell a loop carries is named
by the loop's site and its position in the loop's invariant: the cell at
position `carried` of the invariant of the join at `site`. Each turn's cells
leave it under those names, whichever turn's draw made them, so a footprint
inside the turn names a carried cell the same way at every turn. A branch's
join names the cells it joins the same way, at the `sumCases`'s site. Nothing
here imports a frame, so a planner and a derivation can share the names. -/

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Marginalize

open RePPL.Ch.Syntax (Site)

/-- A cell: the site of the binder whose draw it delays, or, with `carried`,
the position in the invariant of the join at `site`. -/
structure CellId where
  site : Site
  carried : Option Nat := none
  deriving DecidableEq, Repr

/-- The names of the cells an invariant of `count` latents carries at `site`,
by position. -/
def carriedLabels (site : Site) (count : Nat) : List CellId :=
  (List.range count).map fun position => { site, carried := some position }

end RePPL.Inference.Marginal.Marginalize

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
