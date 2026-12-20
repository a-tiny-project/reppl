module

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.OpenRelations

structure Step where
  rel : Nat
  backward : Bool
  deriving BEq, Hashable, Repr

abbrev Program := List Step

structure Edge where
  src : Nat
  rel : Nat
  dst : Nat

abbrev Graph := List Edge

def Step.fromNode (step : Step) (e : Edge) := if step.backward then e.dst else e.src

def Step.toNode (step : Step) (e : Edge) := if step.backward then e.src else e.dst

def follow (g : Graph) (step : Step) (mask : Nat) : Nat :=
  g.foldr (fun e out =>
    if e.rel == step.rel && mask.testBit (step.fromNode e) then
      out ||| (1 <<< step.toNode e)
    else out) 0

def reachable (g : Graph) (path : Program) (x : Nat) : Nat :=
  path.foldl (fun mask h => follow g h mask) (1 <<< x)

def predecessors (g : Graph) (h : Step) (ys : List Nat) : List Nat :=
  g.foldr (fun e xs =>
    if e.rel == h.rel && ys.contains (h.toNode e) then h.fromNode e :: xs else xs) []

theorem follow_iff (g : Graph) (step : Step) (mask y : Nat) :
    (follow g step mask).testBit y = true ↔
      ∃ e ∈ g, e.rel = step.rel ∧ mask.testBit (step.fromNode e) = true ∧ step.toNode e = y := by
  induction g with
  | nil => simp [follow]
  | cons e g ih =>
    unfold follow at *
    simp only [List.foldr_cons, List.mem_cons]
    split
    · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih]
      grind
    · rw [ih]
      grind

theorem predecessors_iff (g : Graph) (h : Step) (ys : List Nat) (x : Nat) :
    x ∈ predecessors g h ys ↔
      ∃ e ∈ g, e.rel = h.rel ∧ h.toNode e ∈ ys ∧ h.fromNode e = x := by
  induction g with
  | nil => simp [predecessors]
  | cons e g ih =>
    unfold predecessors at *
    simp only [List.foldr_cons, List.mem_cons, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at ih ⊢
    split
    · rw [List.mem_cons, ih]
      grind
    · rw [ih]
      grind

theorem dual (g : Graph) (path : Program) (mask : Nat) (ys : List Nat) :
    (∃ y ∈ ys, (path.foldl (fun m h => follow g h m) mask).testBit y = true) ↔
    (∃ x ∈ path.foldr (predecessors g) ys, mask.testBit x = true) := by
  induction path generalizing mask with
  | nil => rfl
  | cons h path ih =>
    rw [List.foldl_cons, ih, List.foldr_cons]
    simp only [follow_iff, predecessors_iff]
    constructor
    · rintro ⟨y, hy, e, he, rel, bit, rfl⟩
      exact ⟨_, ⟨e, he, rel, hy, rfl⟩, bit⟩
    · rintro ⟨x, ⟨e, he, rel, target, rfl⟩, bit⟩
      exact ⟨_, target, e, he, rel, bit, rfl⟩

theorem reachable_iff (g : Graph) (path : Program) (x y : Nat) :
    (reachable g path x).testBit y = true ↔ x ∈ path.foldr (predecessors g) [y] := by
  simpa only [reachable, List.mem_singleton, exists_eq_left, Nat.one_shiftLeft,
    Nat.testBit_two_pow, decide_eq_true_eq, exists_eq_right', exists_eq_left']
    using dual g path (1 <<< x) [y]

end Examples.Studies.OpenRelations
