module

public import Probability.Tree

set_option autoImplicit false

/-!
# Vectors as trees

Vectors form a signature with a sort for each length. The empty vector is the
one constructor of length zero, and a cons is the one constructor of each
successor length, with its tail at the predecessor. Each length has one
constructor, so the fibres are coded by zero.
-/

namespace Probability.Signature

@[expose] public section

namespace Vector

/-- The empty vector has length zero, and a cons has the successor of its
tail's length. -/
inductive Ctor : Nat → Type where
  | nil : Ctor 0
  | cons (length : Nat) : Ctor (length + 1)

def Ctor.arity : {length : Nat} → Ctor length → Nat
  | _, .nil => 0
  | _, .cons _ => 1

def Ctor.childSort : {length : Nat} → (ctor : Ctor length) → Fin ctor.arity → Nat
  | _, .nil, index => index.elim0
  | _, .cons length, _ => length

end Vector

/-- Vectors, with a sort for each length. -/
abbrev vector : Signature Nat where
  Ctor := Vector.Ctor
  arity := fun _ ctor => ctor.arity
  childSort := fun _ ctor => ctor.childSort

/-- Each length has one constructor. -/
def vectorCode : vector.FibreCode where
  code := fun _ _ => 0
  code_injective := by
    intro length left right _
    cases left <;> cases right <;> rfl

end

end Probability.Signature
