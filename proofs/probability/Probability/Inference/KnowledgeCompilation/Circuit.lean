module

public import Init

namespace Probability.Inference.KnowledgeCompilation
@[expose] public section

/-- Boolean source operations refer only to earlier operation indices. -/
inductive Operation where
  | falsity
  | truth
  | variable (index : Nat)
  | ite (condition whenTrue whenFalse : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A finite Boolean source circuit with an explicit output operation. -/
structure Circuit where
  variables : Nat
  operations : Array Operation
  root : Nat
  deriving Repr, Inhabited

def allFrom {α : Type} (test : Nat → α → Bool) (size : Nat) : List α → Nat → Bool
  | [], index => Nat.beq index size
  | head :: rest, index => test index head && allFrom test size rest (index + 1)

theorem allFrom_spec {α : Type} {test : Nat → α → Bool} {size : Nat} {list : List α}
    {start : Nat} (accepted : allFrom test size list start = true) :
    start + list.length = size ∧
      ∀ (index : Nat) (bound : index < list.length), test (start + index) list[index] = true := by
  induction list generalizing start with
  | nil =>
      refine ⟨?_, fun index bound => absurd bound (Nat.not_lt_zero index)⟩
      simpa [allFrom] using accepted
  | cons head rest ih =>
      rw [allFrom, Bool.and_eq_true] at accepted
      obtain ⟨length, each⟩ := ih accepted.2
      refine ⟨by simp only [List.length_cons]; omega, fun index bound => ?_⟩
      cases index with
      | zero => exact accepted.1
      | succ index =>
          have later := each index (by simpa using bound)
          have shifted : start + (index + 1) = start + 1 + index := by omega
          simpa only [shifted, List.getElem_cons_succ] using later

theorem allFrom_intro {α : Type} {test : Nat → α → Bool} {size : Nat} {list : List α}
    {start : Nat} (length : start + list.length = size)
    (each : ∀ (index : Nat) (bound : index < list.length), test (start + index) list[index] = true) :
    allFrom test size list start = true := by
  induction list generalizing start with
  | nil => simpa [allFrom] using length
  | cons head rest ih =>
    rw [allFrom, Bool.and_eq_true]
    constructor
    · exact each 0 (by simp)
    · apply ih
      · simp only [List.length_cons] at length
        omega
      · intro index bound
        have result := each (index + 1) (by simpa using bound)
        have shifted : start + (index + 1) = start + 1 + index := by omega
        rw [shifted] at result
        exact result

def decideEntries {α : Type} (entries : Array α) (predicate : Nat → α → Prop)
    [∀ index entry, Decidable (predicate index entry)] :
    Decidable (∀ index : Fin entries.size, predicate index entries[index]) :=
  decidable_of_iff (allFrom (fun index entry => decide (predicate index entry))
      entries.size entries.toList 0 = true) <| by
    constructor
    · intro accepted index
      simpa using (allFrom_spec accepted).2 index.val index.isLt
    · intro holds
      apply allFrom_intro (by simp)
      intro index bound
      simpa using holds ⟨index, bound⟩

def decideEntriesByIndex {α : Type} (entries : Array α) (predicate : Nat → α → Prop)
    [∀ index entry, Decidable (predicate index entry)] :
    Decidable (∀ index : Fin entries.size, predicate index entries[index]) :=
  inferInstance

@[csimp] theorem decideEntries_eq : @decideEntries = @decideEntriesByIndex := by
  funext α entries predicate decision
  exact Subsingleton.elim _ _

/-- The local source invariant rejects cycles and unbound variables. -/
def Operation.Valid (variables index : Nat) : Operation → Prop
  | .falsity | .truth => True
  | .variable key => key < variables
  | .ite condition whenTrue whenFalse =>
      condition < index ∧ whenTrue < index ∧ whenFalse < index

instance (variables index : Nat) (operation : Operation) :
    Decidable (operation.Valid variables index) := by
  cases operation <;> unfold Operation.Valid <;> infer_instance

/-- A circuit is closed and its operation graph is acyclic. -/
def Circuit.Valid (source : Circuit) : Prop :=
  source.root < source.operations.size ∧
    ∀ index : Fin source.operations.size,
      source.operations[index].Valid source.variables index

instance (source : Circuit) : Decidable source.Valid :=
  @instDecidableAnd _ _ inferInstance
    (decideEntries source.operations fun index operation => operation.Valid source.variables index)

/-- Total interpretation rejects cyclic edges before recursive evaluation. -/
def Circuit.evalAt (source : Circuit) (assignment : Nat → Bool) (index : Nat) : Bool :=
  match source.operations[index]? with
  | none => false
  | some .falsity => false
  | some .truth => true
  | some (.variable key) => assignment key
  | some (.ite condition whenTrue whenFalse) =>
      if _bound : condition < index ∧ whenTrue < index ∧ whenFalse < index then
        if source.evalAt assignment condition then source.evalAt assignment whenTrue
        else source.evalAt assignment whenFalse
      else false
termination_by index

/-- Evaluate the designated output of a source circuit. -/
def Circuit.eval (source : Circuit) (assignment : Nat → Bool) : Bool :=
  source.evalAt assignment source.root

end
end Probability.Inference.KnowledgeCompilation
