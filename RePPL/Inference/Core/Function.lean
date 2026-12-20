module
import RePPL.Ch.Syntax.Notation

public import RePPL.Inference.Core.Answer
public import RePPL.Ch.Meaning.FirstOrder.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Core.Function

open RePPL.Ch RePPL.Ch.Syntax.Type

@[implicit_reducible] def functionInterface (argument result : Ty) :
    Request.Interface (argument.denote Carrier.Base.base → result.denote Carrier.Base.base) where
  Exhibit := { code : ⊢ argument → result // Syntax.Core.Pure code }
  realizes exhibit witness :=
    ∀ point, exhibit.val.eval Carrier.Base.base exhibit.property () point = witness point

end RePPL.Inference.Core.Function
