module

import RePPL.Ch.Surface.Core
import RePPL.Ch.Surface.Notation.Core
public import RePPL.Ch.Surface.Derived.Declared.Generate
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Surface.Derived.Declared.Attempt

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty}

def optionBind {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob (.sum .unit first))
    (body : Syntax.Core.Code (first :: context) .prob (.sum .unit result)) :
    Syntax.Core.Code context .prob (.sum .unit result) :=
  ch% do
    let outcome ← source
    match outcome with
    | none => return none
    | some value => body value

def accepted {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context .prob (.sum .unit result)) :
    Syntax.Core.Code context .sfin result :=
  ch% do
    let outcome ← source
    match outcome with
    | none => fail
    | some value => lift (pure value)

abbrev AttemptCoalgebra (fields : Syntax.Type.Fields children) (seed : Syntax.Type.Ty)
    (context : Syntax.Core.Ctx) :=
  ∀ sort,
    Syntax.Core.Code (seed :: context) .prob (.sum .unit (fields.layerOver (fun _ => seed) sort))

def AttemptCoalgebra.rename {source target : Syntax.Core.Ctx}
    (coalgebra : AttemptCoalgebra fields seed source)
    (mapping : Syntax.Binding.Renaming source target) : AttemptCoalgebra fields seed target :=
  fun sort => (coalgebra sort).rename (Syntax.Binding.Renaming.lift mapping)

def AttemptCoalgebra.accepted {context : Syntax.Core.Ctx}
    (coalgebra : AttemptCoalgebra fields seed context) : Generate.Coalgebra fields seed context :=
  fun sort => Attempt.accepted (coalgebra sort)

abbrev AttemptGrowth (children : Syntax.Type.Children) (fields : Syntax.Type.Fields children)
    (seed : Syntax.Type.Ty) (source : Syntax.Core.Ctx) :=
  ∀ {context : Syntax.Core.Ctx},
    Syntax.Binding.Renaming source context →
      (sort : Nat) →
      Syntax.Core.Val context seed →
      Syntax.Core.Code context .prob (.sum .unit (.data children fields sort))

def attemptChildren {source : Syntax.Core.Ctx} (grow : AttemptGrowth children fields seed source) :
    (first : Nat) →
      (rest : List Nat) →
      {context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source context →
      Syntax.Core.Val context (Syntax.Type.Ty.children (fun _ => seed) first rest) →
      Syntax.Core.Code context .prob
        (.sum .unit (Syntax.Type.Ty.children (.data children fields) first rest))
  | first, [], _, mapping, value => grow mapping first value
  | first, next :: rest, _, mapping, value =>
      ch% optionBind (grow mapping first value.1) fun firstChild =>
        optionBind (attemptChildren grow next rest
          (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) value.2) fun otherChildren =>
          pure (some (firstChild, otherChildren))

def attemptPart {source : Syntax.Core.Ctx} (grow : AttemptGrowth children fields seed source)
    (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      {context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source context →
      Syntax.Core.Val context (Syntax.Type.Ty.part (fun _ => seed) kids field) →
      Syntax.Core.Code context .prob
        (.sum .unit (Syntax.Type.Ty.part (.data children fields) kids field))
  | [], _, _, value => ch% pure (some value)
  | first :: rest, _, mapping, value =>
      ch% optionBind (attemptChildren grow first rest mapping value.2) fun grown =>
        pure (some (value.1, grown))

def attemptLayer {source : Syntax.Core.Ctx} (grow : AttemptGrowth children fields seed source) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming source context →
      Syntax.Core.Val context (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed))) →
      Syntax.Core.Code context .prob
        (.sum .unit (Syntax.Type.Ty.sumOf (list.parts (.data children fields))))
  | _, .nil, _, _, _ => ch% pure none
  | _, .cons field .nil, _, mapping, value => attemptPart grow field _ mapping value
  | _, .cons field (.cons next rest), _, mapping, value =>
      ch% match value with
        | inl part =>
          optionBind (attemptPart grow field _ (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) part)
            fun grown => pure (some (inl grown))
        | inr alternatives =>
          optionBind (attemptLayer grow (.cons next rest)
            (Syntax.Binding.Renaming.comp mapping (Syntax.Binding.Renaming.weaken _)) alternatives)
            fun grown => pure (some (inr grown))

/-- A failed child returns `none` immediately, without sampling later siblings. -/
@[trust_claim] def attemptWithin :
    (fuel : Nat) →
      {context : Syntax.Core.Ctx} →
      AttemptCoalgebra fields seed context →
      (sort : Nat) →
      Syntax.Core.Val context seed →
      Syntax.Core.Code context .prob (.sum .unit (.data children fields sort))
  | 0, _, _, _, _ => ch% pure none
  | fuel + 1, _, coalgebra, sort, initial =>
      ch% optionBind ((coalgebra sort).instantiate initial) fun layer =>
        optionBind (attemptLayer (fun mapping sort initial =>
          attemptWithin fuel (coalgebra.rename mapping) sort initial)
          (fields.at sort) (Syntax.Binding.Renaming.weaken _) layer) fun grown =>
          pure (some (Syntax.Core.Val.roll grown))

end RePPL.Ch.Surface.Derived.Declared.Attempt
