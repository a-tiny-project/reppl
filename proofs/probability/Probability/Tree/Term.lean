module

public import Probability.Tree

set_option autoImplicit false

/-!
# Simply typed terms as trees

Simply typed terms over any base types form a signature with a sort for each
context and type. A variable is a position of the context holding its type. An
application's argument type is part of its constructor, so an application at
one type has a constructor for every argument type, with its function at the
arrow from the argument type. An abstraction of a function type binds the
domain in its body. An injective natural code of the base types gives types an
injective natural code, so each sort's constructors have one too, and so does
each sort, by pairing its context's type codes with its type's.
-/

namespace Probability.Signature

@[expose] public section

universe b

namespace Term

variable {Base : Type b}

/-- A base type, or a function type. -/
inductive Ty (Base : Type b) where
  | base (name : Base)
  | arrow (domain codomain : Ty Base)

def Ty.code (baseCode : Base → Nat) : Ty Base → Nat
  | .base name => Countable.Pair.encode (0, baseCode name)
  | .arrow domain codomain =>
      Countable.Pair.encode (1, Countable.Pair.encode (Ty.code baseCode domain, Ty.code baseCode codomain))

theorem Ty.code_injective {baseCode : Base → Nat} (injective : Function.Injective baseCode) :
    Function.Injective (Ty.code baseCode) := by
  intro left
  induction left with
  | base name =>
      intro right same
      cases right with
      | base name' =>
          obtain ⟨-, sameName⟩ := Prod.mk.inj (Countable.Pair.encode_injective same)
          rw [injective sameName]
      | arrow => exact absurd (Prod.mk.inj (Countable.Pair.encode_injective same)).1 (by decide)
  | arrow domain codomain domainSame codomainSame =>
      intro right same
      cases right with
      | base => exact absurd (Prod.mk.inj (Countable.Pair.encode_injective same)).1 (by decide)
      | arrow domain' codomain' =>
          obtain ⟨-, inner⟩ := Prod.mk.inj (Countable.Pair.encode_injective same)
          obtain ⟨sameDomain, sameCodomain⟩ := Prod.mk.inj (Countable.Pair.encode_injective inner)
          rw [domainSame sameDomain, codomainSame sameCodomain]

/-- A natural code of a sort: the list code of its context's type codes, paired
with its type's code. -/
def sortCode (baseCode : Base → Nat) (sort : List (Ty Base) × Ty Base) : Nat :=
  Countable.Pair.encode (Countable.Pair.encodeList (sort.1.map (Ty.code baseCode)),
    Ty.code baseCode sort.2)

theorem sortCode_injective {baseCode : Base → Nat} (injective : Function.Injective baseCode) :
    Function.Injective (sortCode baseCode) := by
  intro left right same
  obtain ⟨sameContext, sameType⟩ := Prod.mk.inj (Countable.Pair.encode_injective same)
  exact Prod.ext
    ((List.map_inj_right fun _ _ same => Ty.code_injective injective same).mp
      (Countable.Pair.encodeList_injective sameContext))
    (Ty.code_injective injective sameType)

/-- Terms of a type in a context. -/
inductive Ctor : List (Ty Base) × Ty Base → Type b where
  | var {context : List (Ty Base)} {type : Ty Base} (index : Nat) (found : context[index]? = some type) :
      Ctor (context, type)
  | app {context : List (Ty Base)} {type : Ty Base} (argument : Ty Base) : Ctor (context, type)
  | lam {context : List (Ty Base)} {domain codomain : Ty Base} : Ctor (context, .arrow domain codomain)

def Ctor.arity : {sort : List (Ty Base) × Ty Base} → Ctor sort → Nat
  | _, .var _ _ => 0
  | _, .app _ => 2
  | _, .lam => 1

/-- An application's function and argument, and an abstraction's body. -/
def Ctor.childSort : {sort : List (Ty Base) × Ty Base} → (ctor : Ctor sort) → Fin ctor.arity →
    List (Ty Base) × Ty Base
  | _, .var _ _, index => index.elim0
  | _, @Ctor.app _ context type argument, index =>
      match index.val with
      | 0 => (context, .arrow argument type)
      | _ => (context, argument)
  | _, @Ctor.lam _ context domain codomain, _ => (domain :: context, codomain)

def Ctor.code (baseCode : Base → Nat) : {sort : List (Ty Base) × Ty Base} → Ctor sort → Nat
  | _, .var index _ => Countable.Pair.encode (0, index)
  | _, .app argument => Countable.Pair.encode (1, Ty.code baseCode argument)
  | _, .lam => Countable.Pair.encode (2, 0)

end Term

/-- Simply typed terms over base types, with a sort for each context and type. -/
abbrev term (Base : Type b) : Signature.{b, b} (List (Term.Ty Base) × Term.Ty Base) where
  Ctor := Term.Ctor
  arity := fun _ ctor => ctor.arity
  childSort := fun _ ctor => ctor.childSort

/-- Each context and type has countably many constructors, from an injective
code of the base types. -/
def termCode {Base : Type b} (baseCode : Base → Nat) (injective : Function.Injective baseCode) :
    (term Base).FibreCode where
  code := fun _ => Term.Ctor.code baseCode
  code_injective := by
    intro sort left right
    cases left <;> cases right <;> intro same <;>
      first
      | rfl
      | (obtain ⟨first, second⟩ := Prod.mk.inj (Countable.Pair.encode_injective same)
         first
         | exact absurd first (by decide)
         | (cases second; rfl)
         | (cases Term.Ty.code_injective injective second; rfl))

end

end Probability.Signature
