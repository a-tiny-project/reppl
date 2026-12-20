module

public import RePPL.Ch.Surface.Notation
meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Field

open RePPL.Ch.Syntax.Type

ch def pullback over context {source target value : Ty}
    (coordinates : source → target) (field : target → value) ⊢ source → value :=
  fun point => field (coordinates point)

ch def foldMap over context {item query value : Ty}
    (items : List item) (contribute : item → query → value)
    (combine : value → value → value) (initial : value) ⊢ query → value :=
  fun point =>
    foldr (fun (part : item) (rest : value) => combine (contribute part point) rest) initial items

end RePPL.Ch.Field
