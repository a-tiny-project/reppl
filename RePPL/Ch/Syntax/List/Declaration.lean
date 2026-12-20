module

public import RePPL.Ch.Syntax.Type
public import RePPL.Ch.Syntax.Declared.ConstructorName
import RePPL.Ch.Syntax.Declared.Command
meta import RePPL.Ch.Syntax.Declared.Command

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type.Ty

ch data list (element : Ty) where
  | nil : list element
  | cons : element → list element → list element

end RePPL.Ch.Syntax.Type.Ty

namespace RePPL.Ch

/-- `Count` is `List Unit`, a natural number as the list a loop or a fold runs
over. It is an ordinary declaration, so a `Count` the author declares nearer is
read by Lean's own name resolution. -/
abbrev Count : Syntax.Type.Ty := .list .unit

end RePPL.Ch

namespace RePPL.Ch.Syntax.List.Declaration

abbrev children : Type.Children := Type.Ty.list.children

abbrev fields (element : Type.Ty) : Type.Fields children := Type.Ty.list.fields element

abbrev ty (element : Type.Ty) : Type.Ty := Type.Ty.list element

end RePPL.Ch.Syntax.List.Declaration
