module

public import RePPL.Ch.Syntax.List.Schema
public import RePPL.Ch.Syntax.Core

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.List.Denote

theorem denote_eq (base : Syntax.Core.Base) (element : Syntax.Type.Ty) :
    (Syntax.List.Declaration.ty element).denote base =
      Syntax.List.Schema.Carrier (element.denote base) := by
  change Probability.Tree Syntax.List.Schema.signature
    (fun sort ctor => (Syntax.List.Declaration.fields element).fieldDenote base sort ctor.val) 0 = _
  apply congrArg (fun field : (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → Type =>
    Probability.Tree Syntax.List.Schema.signature field 0)
  funext sort ctor
  cases sort with
  | succ sort => rfl
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => rfl
          | succ ctor => cases ctor <;> rfl

theorem total_eq (element : Syntax.Type.Ty) :
    (Syntax.List.Declaration.ty element).total = element.total := by
  change ((true && (element.total && true)) && true) = element.total
  cases element.total <;> rfl

end RePPL.Ch.Surface.Derived.List.Denote
