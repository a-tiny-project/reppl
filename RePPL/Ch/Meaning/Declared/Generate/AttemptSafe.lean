module

public import RePPL.Ch.Surface.Derived.Declared.Attempt
public import RePPL.Ch.Meaning.Declared.Generate.Safe
public import RePPL.Ch.Meaning.Safe.Promote
public import Probability.QuasiBorel.SFinite.Failure
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Generate.AttemptSafe

open Probability Probability.QuasiBorel Meaning.Fold.Laws Meaning.Safe.Equations

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children}
  {seed : Syntax.Type.Ty}

@[trust_claim] theorem optionBind_safe {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    {source : Syntax.Core.Code context .prob (.sum .unit first)}
    {body : Syntax.Core.Code (first :: context) .prob (.sum .unit result)}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Safe (Surface.Derived.Declared.Attempt.optionBind source body) Measure.Set.univ :=
  Safe.bind sourceSafe
    (sumCases_safe_everywhere (Safe.var _) (Safe.ret (Safe.inl Safe.unit))
      (Safe.rename body
        (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken (.sum .unit first)))
        bodySafe))

@[trust_claim] theorem accepted_safe {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {source : Syntax.Core.Code context .prob (.sum .unit result)}
    (sourceSafe : Safe source Measure.Set.univ) :
    Safe (Surface.Derived.Declared.Attempt.accepted source) Measure.Set.univ :=
  Safe.bind sourceSafe
    (sumCases_safe_everywhere (Safe.var _) Safe.failOn (Safe.lift (Safe.ret (Safe.var _))))

def AttemptGrowthSafe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source) : Prop :=
  ∀ {context : Syntax.Core.Ctx} (mapping : Syntax.Binding.Renaming source context) (sort : Nat)
    (initial : Syntax.Core.Val context seed),
    Safe initial Measure.Set.univ → Safe (grow mapping sort initial) Measure.Set.univ

@[trust_claim] theorem attemptChildren_safe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (growSafe : AttemptGrowthSafe grow) :
    (first : Nat) →
      (rest : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.children (fun _ => seed) first rest)) →
      Safe value Measure.Set.univ →
      Safe (Surface.Derived.Declared.Attempt.attemptChildren grow first rest mapping value)
        Measure.Set.univ
  | first, [], _, mapping, value, valueSafe => growSafe mapping first value valueSafe
  | first, next :: rest, _, mapping, value, valueSafe =>
      optionBind_safe (growSafe mapping first _ (Safe.projectFirst valueSafe))
        (optionBind_safe
          (attemptChildren_safe grow growSafe next rest _ _
            (Safe.projectSecond (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe)))
          (Safe.ret (Safe.inr (Safe.pair (Safe.var _) (Safe.var _)))))

@[trust_claim] theorem attemptPart_safe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (growSafe : AttemptGrowthSafe grow) (field : Syntax.Type.Ty) :
    (kids : List Nat) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.part (fun _ => seed) kids field)) →
      Safe value Measure.Set.univ →
      Safe (Surface.Derived.Declared.Attempt.attemptPart grow field kids mapping value)
        Measure.Set.univ
  | [], _, _, _, valueSafe => Safe.ret (Safe.inr valueSafe)
  | first :: rest, _, mapping, value, valueSafe =>
      optionBind_safe
        (attemptChildren_safe grow growSafe first rest mapping _ (Safe.projectSecond valueSafe))
        (Safe.ret (Safe.inr (Safe.pair
          (Safe.projectFirst (Safe.rename value (Syntax.Binding.Renaming.weaken _) valueSafe))
          (Safe.var _))))

@[trust_claim] theorem attemptLayer_safe {source : Syntax.Core.Ctx}
    (grow : Surface.Derived.Declared.Attempt.AttemptGrowth children fields seed source)
    (growSafe : AttemptGrowthSafe grow) :
    {ctors : List (List Nat)} →
      (list : Syntax.Type.FieldList ctors) →
      {context : Syntax.Core.Ctx} →
      (mapping : Syntax.Binding.Renaming source context) →
      (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (list.parts (fun _ => seed)))) →
      Safe value Measure.Set.univ →
      Safe (Surface.Derived.Declared.Attempt.attemptLayer grow list mapping value) Measure.Set.univ
  | _, .nil, _, _, _, _ => Safe.ret (Safe.inl Safe.unit)
  | _, .cons field .nil, _, mapping, value, valueSafe =>
      attemptPart_safe grow growSafe field _ mapping value valueSafe
  | _, .cons field (.cons next rest), _, _, _, valueSafe =>
      sumCases_safe_everywhere valueSafe
        (optionBind_safe (attemptPart_safe grow growSafe field _ _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.inl (Safe.var _)))))
        (optionBind_safe (attemptLayer_safe grow growSafe (.cons next rest) _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.inr (Safe.var _)))))

@[trust_claim] theorem attemptWithin_safe :
    (fuel : Nat) →
      {context : Syntax.Core.Ctx} →
      (coalgebra : Surface.Derived.Declared.Attempt.AttemptCoalgebra fields seed context) →
      (∀ sort, Safe (coalgebra sort) Measure.Set.univ) →
      (sort : Nat) →
      (initial : Syntax.Core.Val context seed) →
      Safe initial Measure.Set.univ →
      Safe (Surface.Derived.Declared.Attempt.attemptWithin fuel coalgebra sort initial)
        Measure.Set.univ
  | 0, _, _, _, _, _, _ => Safe.ret (Safe.inl Safe.unit)
  | fuel + 1, _, coalgebra, coalgebraSafe, sort, initial, initialSafe =>
      optionBind_safe
        (Safe.subst (coalgebra sort) _ (single_images initial initialSafe) (coalgebraSafe sort))
        (optionBind_safe
          (attemptLayer_safe _
            (fun mapping child value valueSafe =>
              attemptWithin_safe fuel (coalgebra.rename mapping)
                (fun sort =>
                  Safe.rename _ (Syntax.Binding.Renaming.lift mapping) (coalgebraSafe sort))
                child value valueSafe)
            (fields.at sort) _ _ (Safe.var _))
          (Safe.ret (Safe.inr (Safe.roll (Safe.var _)))))

end RePPL.Ch.Meaning.Declared.Generate.AttemptSafe
