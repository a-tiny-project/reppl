module

public import RePPL.Distributions.Functions.List.Reverse
public import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List

open RePPL.Ch RePPL.Ch.Syntax.Type

ch def traverse over context {item result : Ty}
    (items : List item) (draw : item → Thunk (Prob result)) ⊢ Prob (List result) :=
  collect part in items do
    force (draw part)

end RePPL.Distributions.Functions.List
