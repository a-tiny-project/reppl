module

import RePPL.Ch.Surface.Core
public import RePPL.Ch.Surface.Derived.Declared.Term
public import RePPL.Ch.Syntax.Binding.Substitution
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Declared.Generate

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty}

abbrev Coalgebra (fields : Syntax.Type.Fields children) (seed : Syntax.Type.Ty)
    (context : Syntax.Core.Ctx) :=
  ∀ sort, Syntax.Core.Code (seed :: context) .sfin (fields.layerOver (fun _ => seed) sort)

def Coalgebra.rename {source target : Syntax.Core.Ctx} (coalgebra : Coalgebra fields seed source)
    (mapping : Syntax.Binding.Renaming source target) : Coalgebra fields seed target :=
  fun sort => (coalgebra sort).rename (Syntax.Binding.Renaming.lift mapping)

abbrev Growth (children : Syntax.Type.Children) (fields : Syntax.Type.Fields children)
    (seed : Syntax.Type.Ty) (source : Syntax.Core.Ctx) :=
  ∀ {context : Syntax.Core.Ctx},
    Syntax.Binding.Renaming source context →
      (sort : Nat) →
      Syntax.Core.Val context seed →
      Syntax.Core.Code context .sfin (.data children fields sort)

def growChildren {source : Syntax.Core.Ctx} (grow : Growth children fields seed source) :
    (first : Nat) →
      (rest : List Nat) →
      {context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source context →
      Syntax.Core.Val context (Syntax.Type.Ty.children (fun _ => seed) first rest) →
      Syntax.Core.Code context .sfin (Syntax.Type.Ty.children (.data children fields) first rest)
  | first, [], _, mapping, value => grow mapping first value
  | first, next :: rest, _, mapping, value =>
      ch% do
        let firstChild ← grow mapping first value.1
        let otherChildren ← growChildren grow next rest
          (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) value.2
        lift (pure (firstChild, otherChildren))

def growPart {source : Syntax.Core.Ctx} (grow : Growth children fields seed source)
    (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      {context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source context →
      Syntax.Core.Val context (Syntax.Type.Ty.part (fun _ => seed) kids field) →
      Syntax.Core.Code context .sfin (Syntax.Type.Ty.part (.data children fields) kids field)
  | [], _, _, value => ch% lift (pure value)
  | first :: rest, _, mapping, value =>
      ch% do
        let grown ← growChildren grow first rest mapping value.2
        lift (pure (value.1, grown))

def growLayer {source : Syntax.Core.Ctx} (grow : Growth children fields seed source) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source context →
      Syntax.Core.Val context (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed))) →
      Syntax.Core.Code context .sfin (Syntax.Type.Ty.sumOf (list.parts (.data children fields)))
  | _, .nil, _, _, _ => ch% fail
  | _, .cons field .nil, _, mapping, value => growPart grow field _ mapping value
  | _, .cons field (.cons next rest), _, mapping, value =>
      ch% match value with
        | inl part => do
          let grown ← growPart grow field _ (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) part
          lift (pure (inl grown))
        | inr alternatives => do
          let grown ← growLayer grow (.cons next rest)
            (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) alternatives
          lift (pure (inr grown))

@[trust_claim] def generateWithin :
    (fuel : Nat) →
      {context : Syntax.Core.Ctx} →
      Coalgebra fields seed context →
      (sort : Nat) →
      Syntax.Core.Val context seed →
      Syntax.Core.Code context .sfin (.data children fields sort)
  | 0, _, _, _, _ => ch% fail
  | fuel + 1, _, coalgebra, sort, initial =>
      ch% do
        let layer ← (coalgebra sort).instantiate initial
        let grown ← growLayer (fun mapping sort initial =>
          generateWithin fuel (coalgebra.rename mapping) sort initial)
          (fields.at sort) (Syntax.Binding.Renaming.weaken _) layer
        lift (pure (Syntax.Core.Val.roll grown))

end RePPL.Ch.Surface.Derived.Declared.Generate
