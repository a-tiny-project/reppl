module

public import RePPL.Ch.Surface.Derived.Declared.Term
public import RePPL.Ch.Meaning.Safe
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Constructor

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Space

def injectValue :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      index < types.length →
      (Types.space (types.getD index .unit)).Carrier →
      (Types.space (Syntax.Type.Ty.sumOf types)).Carrier
  | [], _, bound, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, value => value
  | [_], _ + 1, bound, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, value => Sum.inl value
  | _ :: next :: rest, index + 1, bound, value =>
      Sum.inr (injectValue (types := next :: rest) index (Nat.lt_of_succ_lt_succ bound) value)

variable {context : Syntax.Core.Ctx} {region : Region context}

@[trust_claim] theorem inject_safe :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      (bound : index < types.length) →
      {value : Syntax.Core.Val context (types.getD index .unit)} →
      Safe value region →
      Safe (Surface.Derived.Declared.Term.inject index bound value) region
  | [], _, bound, _, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, _, safe => safe
  | [_], _ + 1, bound, _, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, _, safe => Safe.inl safe
  | _ :: next :: rest, index + 1, bound, _, safe =>
      Safe.inr (inject_safe (types := next :: rest) index (Nat.lt_of_succ_lt_succ bound) safe)

@[trust_claim] theorem inject_apply :
    {types : List Syntax.Type.Ty} →
      (index : Nat) →
      (bound : index < types.length) →
      (value : Syntax.Core.Val context (types.getD index .unit)) →
      (safe : Safe (Surface.Derived.Declared.Term.inject index bound value) region) →
      (valueSafe : Safe value region) →
      (point : region.space.Carrier) →
      meaningOn (Surface.Derived.Declared.Term.inject index bound value) region safe point =
        injectValue index bound (meaningOn value region valueSafe point)
  | [], _, bound, _, _, _, _ => absurd bound (Nat.not_lt_zero _)
  | [_], 0, _, _, _, _, _ => rfl
  | [_], _ + 1, bound, _, _, _, _ => absurd bound (by simp)
  | _ :: _ :: _, 0, _, value, safe, valueSafe, point => inlOn_apply value safe valueSafe point
  | _ :: next :: rest, index + 1, bound, value, safe, valueSafe, point =>
      (inrOn_apply _ safe (inject_safe (types := next :: rest) index _ valueSafe) point).trans
        (congrArg Sum.inr
          (inject_apply (types := next :: rest) index (Nat.lt_of_succ_lt_succ bound) value _
            valueSafe point))

section Construct

variable {children : Syntax.Type.Children} {fields : Syntax.Type.Fields children} (sort index : Nat)
  (bound : index < (Surface.Derived.Declared.Term.parts fields (.data children fields) sort).length)
  (part : Syntax.Core.Val context
    ((Surface.Derived.Declared.Term.parts fields (.data children fields) sort).getD index .unit))

@[trust_claim] theorem construct_safe (partSafe : Safe part region) :
    Safe (Surface.Derived.Declared.Term.construct sort index bound part) region :=
  Safe.roll (inject_safe index bound partSafe)

@[trust_claim] theorem construct_apply
    (safe : Safe (Surface.Derived.Declared.Term.construct sort index bound part) region)
    (partSafe : Safe part region) (point : region.space.Carrier) :
    meaningOn (Surface.Derived.Declared.Term.construct sort index bound part) region safe point =
      Data.roll fields sort (injectValue index bound (meaningOn part region partSafe point)) :=
  (rollOn_apply _ safe (inject_safe index bound partSafe) point).trans
    (congrArg (Data.roll fields sort) (inject_apply index bound part _ partSafe point))

@[trust_claim] theorem unroll_construct_apply
    (safe : Safe
      (Syntax.Core.Phrase.unroll (Surface.Derived.Declared.Term.construct sort index bound part)
        ⟨rfl⟩)
      region)
    (partSafe : Safe part region) (point : region.space.Carrier) :
    meaningOn
        (Syntax.Core.Phrase.unroll (Surface.Derived.Declared.Term.construct sort index bound part)
          ⟨rfl⟩)
        region safe point = injectValue index bound (meaningOn part region partSafe point) := by
  rw [unrollOn_apply _ safe (construct_safe sort index bound part partSafe),
    construct_apply sort index bound part _ partSafe]
  exact congrArg (fun morphism : Hom _ _ => morphism _) (Data.unroll_roll fields sort)

end Construct

end RePPL.Ch.Meaning.Safe.Constructor
