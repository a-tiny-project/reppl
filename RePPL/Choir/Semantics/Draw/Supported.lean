module

public import RePPL.Ch.Exact.Table

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Draw

open RePPL.Ch

def Supported {α : Type} (measure : Exact.Table α) (value : α) : Prop :=
  ∃ row ∈ measure.weights, row.1 = value

end RePPL.Choir.Semantics.Draw
