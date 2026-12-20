module

public import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.Scenes

open RePPL.Ch RePPL.Ch.Syntax.Type

abbrev Point : Ty := ty% ℕ × ℕ

ch def manhattan (a b : Point) : ℕ :=
  (a.1 - b.1) + (b.1 - a.1) + (a.2 - b.2) + (b.2 - a.2)

ch def inside (lo hi pixel : Point) : 𝔹 :=
  lo.1 ≤ pixel.1 && pixel.1 < hi.1 && lo.2 ≤ pixel.2 && pixel.2 < hi.2

end Examples.Studies.Scenes
