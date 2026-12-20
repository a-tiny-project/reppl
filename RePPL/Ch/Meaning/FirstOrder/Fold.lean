module
public import RePPL.Ch.Surface.Derived.List

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Space.Laws
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# A fold over a runtime list

`foldM initial step ys` runs `initial`, then `step` once per element of the
runtime list `ys`, in order, each time from the state the last step left.
The list is a value of the program, so one program serves every list: no type
or definition mentions its length.

The fold is the core constructor `Code.foldM`. It has one grade throughout: a
probability fold of probability steps is a Markov kernel, and an s-finite fold
may score.

Read as an s-finite law, the fold is the initial law bound against `Fold.rest`,
the s-finite kernel that runs the step once per host element
(`Fold.Rule.foldM_embed`). `Fold.rest` is `kernel`, the ordered kernel of a
host list of kernels, at the step's kernel.

The ordered kernel has the laws of a list fold: appending lists composes their
kernels (`kernel_append`), mapping the list precomposes the kernels
(`kernel_map`), a kernel that commutes with every step commutes with the whole
fold (`kernel_fusion`), and probability steps at every listed element make a
probability kernel (`kernel_probability`). Their code-level corollaries are in
`Fold.Laws`.
-/

namespace RePPL.Ch.Meaning.FirstOrder.Fold

open Probability Probability.QuasiBorel

universe a b

variable {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {element state : Syntax.Type.Ty}

section Fold

/-- The ordered kernel of a host list of s-finite kernels: each kernel in turn,
from the first element to the last. -/
noncomputable def kernel {space : Space SFinite.realSource} {α : Type a}
    (k : α → Hom space (SFinite.object space)) : List α → Hom space (SFinite.object space)
  | [] => SFinite.unit space
  | y :: ys => Hom.comp (SFinite.extend (kernel k ys)) (k y)

section Kernel

variable {space other : Space SFinite.realSource} {α : Type a} {β : Type b}

theorem kernel_nil_apply (k : α → Hom space (SFinite.object space)) (point : space.Carrier) :
    kernel k [] point = SFinite.pure space point :=
  rfl

theorem kernel_cons_apply (k : α → Hom space (SFinite.object space)) (y : α) (ys : List α)
    (point : space.Carrier) : kernel k (y :: ys) point = SFinite.bind (k y point) (kernel k ys) :=
  rfl

/-- The kernel of an appended list runs the first list's kernel, then the
second's. -/
@[trust_claim] theorem kernel_append (k : α → Hom space (SFinite.object space)) (xs ys : List α)
    (point : space.Carrier) :
    kernel k (xs ++ ys) point = SFinite.bind (kernel k xs point) (kernel k ys) := by
  induction xs generalizing point with
  | nil => exact (SFinite.pure_bind point (kernel k ys)).symm
  | cons y xs holds =>
      refine Eq.trans ?_ (SFinite.bind_assoc (k y point) (kernel k xs) (kernel k ys)).symm
      exact SFinite.bind_congr (left := kernel k (xs ++ ys))
        (right := Hom.comp (SFinite.extend (kernel k ys)) (kernel k xs)) rfl holds

/-- The kernel of a mapped list is the kernel of the precomposed steps. -/
@[trust_claim] theorem kernel_map (k : α → Hom space (SFinite.object space)) (f : β → α) :
    (xs : List β) → kernel k (xs.map f) = kernel (fun y => k (f y)) xs
  | [] => rfl
  | y :: xs => congrArg (fun rest => Hom.comp (SFinite.extend rest) (k (f y))) (kernel_map k f xs)

/-- Kernels whose steps agree at every listed element agree. -/
@[trust_claim] theorem kernel_congr {k k' : α → Hom space (SFinite.object space)} :
    (xs : List α) →
      (∀ y ∈ xs, ∀ point, k y point = k' y point) →
      ∀ point, kernel k xs point = kernel k' xs point
  | [], _, _ => rfl
  | y :: xs, agree, point => by
      rw [kernel_cons_apply, kernel_cons_apply, agree y (List.mem_cons_self ..) point]
      exact SFinite.bind_congr rfl
        (kernel_congr xs (fun z member => agree z (List.mem_cons_of_mem _ member)))

/-- Probability steps at every listed element make a probability kernel. -/
@[trust_claim] theorem kernel_probability {k : α → Hom space (SFinite.object space)} :
    (xs : List α) →
      (∀ y ∈ xs, ∀ point, Measure.Measure.IsProbability (k y point).val) →
      ∀ point, Measure.Measure.IsProbability (kernel k xs point).val
  | [], _, point => SFinite.pure_probability space point
  | y :: xs, normalized, point =>
      SFinite.bind_probability (k y point) (kernel k xs)
        (normalized y (List.mem_cons_self ..) point)
        (kernel_probability xs fun z member => normalized z (List.mem_cons_of_mem _ member))

/-- Fusion: a kernel `relate` that commutes with each step, taking the steps
`k'` on its domain to the steps `k` on its codomain, commutes with the whole
ordered kernel. -/
@[trust_claim] theorem kernel_fusion (relate : Hom other (SFinite.object space))
    (k : α → Hom space (SFinite.object space)) (k' : α → Hom other (SFinite.object other)) :
    (xs : List α) →
      (∀ y ∈ xs, ∀ point, SFinite.bind (k' y point) relate = SFinite.bind (relate point) (k y)) →
      ∀ point, SFinite.bind (kernel k' xs point) relate = SFinite.bind (relate point) (kernel k xs)
  | [], _, point => (SFinite.pure_bind point relate).trans (SFinite.bind_unit (relate point)).symm
  | y :: xs, commute, point => by
      have later := kernel_fusion relate k k' xs fun z member =>
        commute z (List.mem_cons_of_mem _ member)
      rw [kernel_cons_apply, SFinite.bind_assoc]
      refine (SFinite.bind_congr (right := Hom.comp (SFinite.extend (kernel k xs)) relate) rfl
          later).trans
        ?_
      rw [← SFinite.bind_assoc, commute y (List.mem_cons_self ..) point, SFinite.bind_assoc]
      rfl

end Kernel

/-- Host values as a runtime list. -/
def ofList : List (Syntax.Core.Val context element) → Syntax.Core.Val context (.list element)
  | [] => ch% []
  | y :: ys =>
      let rest := ofList ys
      ch% y :: rest

/-! ### Folds over runtime lists of values -/

/-- Two runtime lists, one after the other. -/
def append (xs ys : Syntax.Core.Val context (.list element)) :
    Syntax.Core.Val context (.list element) :=
  ch% foldr (fun (head : element) => fun (tail : .list element) => head :: tail) ys xs

/-- A runtime list with `f` applied to each element. -/
def map {source : Syntax.Type.Ty} (f : Syntax.Core.Val (source :: context) element)
    (ys : Syntax.Core.Val context (.list source)) : Syntax.Core.Val context (.list element) :=
  ch% foldr (fun (head : source) => fun (tail : .list element) => f :: tail) [] ys

/-- The sum of a real summand over a runtime list of keys, added in order. -/
def sumOver {key : Syntax.Type.Ty} (keys : Syntax.Core.Val context (.list key))
    (summand : Syntax.Core.Val (key :: context) (.real .all)) :
    Syntax.Core.Val context (.real .all) :=
  ch% foldr (fun (key : key) => fun (total : ℝ) => summand + total) 0 keys

/-- A fold step that reads `f` at its source element in place of the element. -/
def mapSubst {source : Syntax.Type.Ty} (f : Syntax.Core.Val (source :: context) element) :
    Syntax.Binding.Substitution (element :: state :: context) (source :: state :: context) :=
  fun {_} boundVar =>
    match boundVar with
    | .head => f.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken state))
    | .tail boundVar => .var (.tail boundVar)

end Fold

/-! ### Append, map and fusion -/

end RePPL.Ch.Meaning.FirstOrder.Fold

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
