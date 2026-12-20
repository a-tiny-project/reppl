module

public import RePPL.Ch.Surface.Derived.Declared.Generate
public import RePPL.Ch.Meaning.Declared.Combinators
public import RePPL.Ch.Meaning.Fold.Laws
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.Safe

open Probability Meaning.Fold.Laws Meaning.Safe.Equations

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty}

def GrowthSafe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source) : Prop :=
  ∀ {context : Syntax.Core.Ctx} (mapping : Syntax.Binding.Renaming source context) (sort : Nat)
    (initial : Syntax.Core.Val context seed),
    Safe initial Measure.Set.univ → Safe (grow mapping sort initial) Measure.Set.univ

@[trust_claim] theorem growChildren_safe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : GrowthSafe grow) :
    (first : Nat) →
      (rest : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.children (fun _ => seed) first rest)) →
      Safe value Measure.Set.univ →
      Safe (Surface.Derived.Declared.Generate.growChildren grow first rest mapping value)
        Measure.Set.univ
  | first, [], _, mapping, value, valueSafe => growSafe mapping first value valueSafe
  | first, next :: rest, _, mapping, value, valueSafe =>
      Safe.bind (growSafe mapping first _ (Safe.projectFirst valueSafe))
        (Safe.bind
          (growChildren_safe grow growSafe next rest _ _
            (Safe.projectSecond (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe)))
          (Safe.lift (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))))

@[trust_claim] theorem growPart_safe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : GrowthSafe grow) (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.part (fun _ => seed) kids field)) →
      Safe value Measure.Set.univ →
      Safe (Surface.Derived.Declared.Generate.growPart grow field kids mapping value)
        Measure.Set.univ
  | [], _, _, _, valueSafe => Safe.lift (Safe.ret valueSafe)
  | first :: rest, _, mapping, value, valueSafe =>
      Safe.bind
        (growChildren_safe grow growSafe first rest mapping _ (Safe.projectSecond valueSafe))
        (Safe.lift (Safe.ret (Safe.pair
          (Safe.projectFirst (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe))
          (Safe.var _))))

@[trust_claim] theorem growLayer_safe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Generate.Growth children fields seed source)
    (growSafe : GrowthSafe grow) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))) →
      Safe value Measure.Set.univ →
      Safe (Surface.Derived.Declared.Generate.growLayer grow list mapping value) Measure.Set.univ
  | _, .nil, _, _, _, _ => Safe.failOn
  | _, .cons field .nil, _, mapping, value, valueSafe =>
      growPart_safe grow growSafe field _ mapping value valueSafe
  | _, .cons field (.cons next rest), _, _, _, valueSafe =>
      sumCases_safe_everywhere valueSafe
        (Safe.bind (growPart_safe grow growSafe field _ _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.inl (Safe.var _)))))
        (Safe.bind (growLayer_safe grow growSafe (.cons next rest) _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.inr (Safe.var _)))))

@[trust_claim] theorem generateWithin_safe :
    (fuel : Nat) →
      {context : Syntax.Core.Ctx} →
      (coalgebra : Surface.Derived.Declared.Generate.Coalgebra fields seed context) →
      (∀ sort, Safe (coalgebra sort) Measure.Set.univ) →
      (sort : Nat) →
      (initial : Syntax.Core.Val context seed) →
      Safe initial Measure.Set.univ →
      Safe (Surface.Derived.Declared.Generate.generateWithin fuel coalgebra sort initial)
        Measure.Set.univ
  | 0, _, _, _, _, _, _ => Safe.failOn
  | fuel + 1, _, coalgebra, coalgebraSafe, sort, initial, initialSafe =>
      Safe.bind
        (Safe.subst (coalgebra sort) _ (single_images initial initialSafe) (coalgebraSafe sort))
        (Safe.bind
          (growLayer_safe _
            (fun mapping child value valueSafe =>
              generateWithin_safe fuel (coalgebra.rename mapping)
                (fun sort =>
                  Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (coalgebraSafe sort))
                child value valueSafe)
            (fields.at sort) _ _ (Safe.var _))
          (Safe.lift (Safe.ret (Safe.roll (Safe.var _)))))

end RePPL.Ch.Meaning.Declared.Generate.Safe
