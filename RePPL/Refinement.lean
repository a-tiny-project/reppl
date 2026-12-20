module

public import Init
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL

universe u v w x

/-- An unfinished construction with an explicit premise and checked completion.
The premise can contain dependent sums, functions, propositions, and artifacts.
-/
structure Refinement (Result : Sort u) where
  Premise : Sort v
  reconstruct : Premise → Result

namespace Refinement

variable {Result : Sort u}

/-- Leave the whole requested result as the remaining premise. -/
def identity (Result : Sort u) : Refinement Result where
  Premise := Result
  reconstruct := id

/-- A completed construction has only the inhabited unit premise. -/
def solved (result : Result) : Refinement.{u, 1} Result where
  Premise := Unit
  reconstruct := fun _ => result

/-- Expose successful checked construction as a proof obligation.
A refusal cannot yield a result until this proposition is proved. -/
@[trust_claim] def checked {Value : Type u} (computation : Except String Value) :
    Refinement Value where
  Premise := computation.toOption.isSome = true
  reconstruct := fun available => computation.toOption.get available

/-- Refine the current premise while retaining its checked reconstruction. -/
def refine (parent : Refinement.{u, v} Result) (child : Refinement.{v, w} parent.Premise) :
    Refinement.{u, w} Result where
  Premise := child.Premise
  reconstruct := fun premise => parent.reconstruct (child.reconstruct premise)

/-- Transport a constructed artifact through a checked library function. -/
def map {Target : Sort w} (function : Result → Target) (refinement : Refinement.{u, v} Result) :
    Refinement.{w, v} Target where
  Premise := refinement.Premise
  reconstruct := fun premise => function (refinement.reconstruct premise)

/-- A dependent first premise determines the remaining premise type. -/
def dependent (Head : Sort v) (tail : Head → Refinement.{u, w} Result) :
    Refinement.{u, max 1 v w} Result where
  Premise := (head : Head) ×' (tail head).Premise
  reconstruct := fun premise => (tail premise.1).reconstruct premise.2

/-- Supply the first premise and retain only its specialized tail. -/
def fillHead {Head : Sort v} (tail : Head → Refinement.{u, w} Result) (head : Head) :
    Refinement.{u, w} Result :=
  tail head

/-- Combine a family of refinements while retaining every contextual premise. -/
def all {Index : Sort v} {Result : Index → Sort u}
    (family : (index : Index) → Refinement.{u, w} (Result index)) :
    Refinement ((index : Index) → Result index) where
  Premise := (index : Index) → (family index).Premise
  reconstruct := fun premise index => (family index).reconstruct (premise index)

/-- Refine two results side by side. The premise is the pair of both premises. -/
def pair {First : Sort u} {Second : Sort w} (first : Refinement.{u, v} First)
    (second : Refinement.{w, x} Second) :
    Refinement.{max 1 u w, max 1 v x} (PProd First Second) where
  Premise := PProd first.Premise second.Premise
  reconstruct := fun premise => ⟨first.reconstruct premise.1, second.reconstruct premise.2⟩

/-- Offer the whole result as an alternative to the refinement's premise. -/
def withCut (plan : Refinement.{u, v} Result) : Refinement.{u, max 1 u v} Result where
  Premise := PSum Result plan.Premise
  reconstruct | .inl result => result
              | .inr premise => plan.reconstruct premise

/-- A construction with no premise that could ever be supplied. -/
def unsupported : Refinement.{u, 1} Result where
  Premise := Empty
  reconstruct := fun impossible => nomatch impossible

/-- The second premise depends on the first reconstructed result. -/
def andThen {Next : Result → Sort w} (first : Refinement.{u, v} Result)
    (next : (result : Result) → Refinement.{w, x} (Next result)) :
    Refinement.{max 1 u w, max 1 v x} ((result : Result) ×' Next result) where
  Premise := (premise : first.Premise) ×' (next (first.reconstruct premise)).Premise
  reconstruct := fun premise =>
    ⟨first.reconstruct premise.1, (next (first.reconstruct premise.1)).reconstruct premise.2⟩

/-- A condition left whole to the caller of a plan. It is its own type, not
`PLift`, so `derive` exposes exactly these premises and no other plan's. -/
structure Held (Goal : Prop) : Type where
  holds : Goal

/-- A proposition left whole as the premise, in the plans' premise universe. -/
def lifted (Goal : Prop) : Refinement.{0, 1} Goal where
  Premise := Held Goal
  reconstruct := Held.holds

/-- Both of two plans' conclusions, with both premises in order. -/
def both {First Second : Prop} (first : Refinement.{0, 1} First)
    (second : Refinement.{0, 1} Second) : Refinement.{0, 1} (First ∧ Second) :=
  (first.pair second).map fun held => ⟨held.1, held.2⟩

/-- All three of three plans' conclusions. -/
def three {First Second Third : Prop} (first : Refinement.{0, 1} First)
    (second : Refinement.{0, 1} Second) (third : Refinement.{0, 1} Third) :
    Refinement.{0, 1} (First ∧ Second ∧ Third) :=
  both first (both second third)

/-- Refinement composition preserves the same dependent residual and result. -/
@[trust_claim] theorem refine_assoc (parent : Refinement.{u, v} Result)
    (child : Refinement.{v, w} parent.Premise) (grandchild : Refinement.{w, x} child.Premise) :
    (parent.refine child).refine grandchild = parent.refine (child.refine grandchild) :=
  rfl

/-- Completing a premise closes the original construction with that evidence. -/
@[trust_claim] theorem refine_solved (refinement : Refinement.{u, v} Result)
    (premise : refinement.Premise) :
    refinement.refine (solved premise) = solved (refinement.reconstruct premise) :=
  rfl

/-- Filling a dependent prefix reconstructs exactly the original construction. -/
@[trust_claim] theorem reconstruct_fillHead {Head : Sort v} (tail : Head → Refinement.{u, w} Result)
    (head : Head) (premise : (tail head).Premise) :
    (fillHead tail head).reconstruct premise = (dependent Head tail).reconstruct ⟨head, premise⟩ :=
  rfl

@[simp, trust_claim] theorem reconstruct_all {Index : Sort v} {Result : Index → Sort u}
    (family : (index : Index) → Refinement.{u, w} (Result index))
    (premise : (index : Index) → (family index).Premise) (index : Index) :
    (all family).reconstruct premise index = (family index).reconstruct (premise index) :=
  rfl

end Refinement

end RePPL
