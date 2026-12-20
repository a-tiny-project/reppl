module

public import RePPL.Ch.Surface.Derived.List
import RePPL.Ch.Syntax.EvalSimp

@[expose] public section

set_option autoImplicit false
namespace RePPL.Ch.Surface.Derived.List
open Syntax.Core Syntax.Type

def lengthValue {context : Ctx} {element : Ty} (values : Val context (.list element)) :
    Val context .nat :=
  .fold (children := Syntax.List.Declaration.children)
    (fields := Syntax.List.Declaration.fields element) (sort := 0) (results := [.nat])
    (.lam (.valueSumCases (.var .head) (.literal .nat 0)
      (.natAdd (.projectSecond (.var .head)) (.literal .nat 1)))) values ⟨rfl⟩

def length (base : Base) (element : Ty) (values : (Ty.list element).denote base) : Nat :=
  (lengthValue (.var .head) : Val [.list element] .nat).evalV base (values, ())

@[simp] theorem evalV_lengthValue {context : Ctx} {element : Ty}
    (values : Val context (.list element)) (base : Base) (environment : Env base context) :
    (lengthValue values).evalV base environment = length base element (values.evalV base environment) := by
  simp only [lengthValue, length, phrase_eval, Var.get]
  rfl

@[simp] theorem length_cons (base : Base) (element : Ty) (head : element.denote base)
    (tail : (Ty.list element).denote base) :
    length base element
      (Probability.Tree.roll (Ty.list.fields element |>.openLayer base (Ty.data Syntax.List.Declaration.children (Ty.list.fields element)) 0
        (Sum.inr (head, tail)))) = length base element tail + 1 := by
  simp only [lengthValue, length, phrase_eval, Var.get]
  rfl

@[simp] theorem length_nil (base : Base) (element : Ty) :
    length base element
      (Probability.Tree.roll (Ty.list.fields element |>.openLayer base (Ty.data Syntax.List.Declaration.children (Ty.list.fields element)) 0
        (Sum.inl ()))) = 0 := by
  simp only [lengthValue, length, phrase_eval, Var.get]
  rfl
@[simp] theorem evalV_listLength {context : Ctx} {element : Ty}
    (values : Val context (.list element)) (base : Base) (environment : Env base context) :
    (Phrase.listFold (.lam (.lam (.natAdd (.var .head) (.literal .nat 1))))
      (.literal .nat 0) values).evalV base environment =
      length base element (values.evalV base environment) := by
  simp only [Phrase.listFold, foldValue, foldBody, length, lengthValue, phrase_eval,
    Phrase.weaken, Phrase.evalV_rename, JDen.comap, Syntax.Binding.Renaming.eval_weaken,
    Var.get, Ty.share]
  rfl

@[simp] theorem length_consPart (base : Base) (element : Ty)
    (part : (Ty.product element (.list element)).denote base) :
    length base element
      (Probability.Tree.roll (Ty.list.fields element |>.openLayer base
        (Ty.data Syntax.List.Declaration.children (Ty.list.fields element)) 0
        (Sum.inr part))) = length base element part.2 + 1 := by
  cases part with
  | mk head tail => exact length_cons base element head tail

@[simp] theorem length_consLayer (base : Base) (element : Ty)
    (part : (Ty.product element (.list element)).denote base) :
    length base element
      (Probability.Tree.roll (signature := Ty.list.children.signature)
        (Field := fun sort ctor => (Ty.list.fields element).fieldDenote base sort ctor.val)
        (sort := 0)
        (FieldList.openLayer base (Ty.data Ty.list.children (Ty.list.fields element))
          (.cons .unit (.cons element .nil) : FieldList [[], [0]]) (Sum.inr part))) =
      length base element part.2 + 1 := length_consPart base element part

end RePPL.Ch.Surface.Derived.List
