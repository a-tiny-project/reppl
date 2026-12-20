module

public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Surface.Derived.Declared.Law

@[expose] public section

set_option autoImplicit false

/-!
# A match on a list

A list is declared data, and a source `match` on one is a match on its root
layer. `eval_listCases` reads that layer through the list the value decodes
to: the empty arm at the empty list, the other arm at a head and the encoded
tail.
-/

namespace RePPL.Ch.Surface.Derived.ListLaw

open Probability

theorem eval_listCases (base : Syntax.Core.Base) {context : Syntax.Core.Ctx}
    {element result : Syntax.Type.Ty}
    (values : Syntax.Core.Val context (Syntax.List.Declaration.ty element))
    (arms : Declared.Term.Arms result context
      (Declared.Term.parts (Syntax.List.Declaration.fields element)
        (.data Syntax.List.Declaration.children (Syntax.List.Declaration.fields element)) 0))
    (pure : Syntax.Core.Pure (Declared.Term.cases values arms))
    (environment : Syntax.Core.Env base context) :
    (Declared.Term.cases values arms).eval base pure environment =
      arms.denote base (Declared.Law.cases_pure pure).1
        (match denoteDecode base element
            (values.eval base (Declared.Law.cases_pure pure).2 environment) with
          | [] => Sum.inl ()
          | head :: tail => Sum.inr (head, denoteEncode base element tail))
        environment := by
  rw [Declared.Law.eval_cases]
  generalize values.eval base (Declared.Law.cases_pure pure).2 environment = tree
  obtain ⟨list, rfl⟩ : ∃ list, tree = denoteEncode base element list :=
    ⟨_, (denoteEncode_decode base element tree).symm⟩
  rw [denoteDecode_encode]
  cases list with
  | nil => rw [denoteEncode_nil]; rfl
  | cons head tail => rw [denoteEncode_cons]; rfl

end RePPL.Ch.Surface.Derived.ListLaw
