module

public import Probability.Inference.KnowledgeCompilation.Circuit

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Extraction.Builder

open Probability.Inference.KnowledgeCompilation

/-- Appending source operations preserves all previously defined circuit roots. -/
theorem evalAt_prefix (earlier later : Circuit)
    (preserved : ∀ index,
      index < earlier.operations.size → later.operations[index]? = earlier.operations[index]?)
    (assignment : Nat → Bool) (index : Nat) (bound : index < earlier.operations.size) :
    later.evalAt assignment index = earlier.evalAt assignment index := by
  induction index using Nat.strongRecOn with
  | ind index induction =>
      rw [Circuit.evalAt, Circuit.evalAt, preserved index bound]
      cases found : earlier.operations[index]? with
      | none => rfl
      | some operation =>
          cases operation with
          | falsity => rfl
          | truth => rfl
          | «variable» key => rfl
          | ite condition left right =>
              simp only
              split
              · rename_i before
                rw [induction condition before.1
                    (by omega), induction left before.2.1
                    (by omega), induction right before.2.2 (by omega)]
              · rfl

/-- Each emitted operation is valid before the next operation is added. -/
structure _root_.RePPL.Inference.Circuits.Extraction.Builder (variables : Nat) where
  operations : Array Operation
  valid : ∀ index : Fin operations.size, operations[index].Valid variables index.val

/-- An empty builder admits every declared input count. -/
def empty (variables : Nat) : Builder variables where
  operations := #[]
  valid := by intro index; exact Fin.elim0 index

/-- Interpret an existing builder reference using the canonical circuit semantics. -/
def eval {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (reference : Nat) : Bool :=
  (Circuit.mk variables builder.operations 0).evalAt assignment reference

/-- A typed output reference closes an already valid operation graph. -/
def circuit {variables : Nat} (builder : Builder variables) (root : Fin builder.operations.size) :
    Circuit :=
  ⟨variables, builder.operations, root.val⟩

theorem circuit_valid {variables : Nat} (builder : Builder variables)
    (root : Fin builder.operations.size) : (builder.circuit root).Valid :=
  ⟨root.isLt, builder.valid⟩

theorem circuit_eval {variables : Nat} (builder : Builder variables)
    (root : Fin builder.operations.size) (assignment : Nat → Bool) :
    (builder.circuit root).eval assignment = builder.eval assignment root :=
  evalAt_prefix ⟨variables, builder.operations, 0⟩ (builder.circuit root) (fun _ _ => rfl)
    assignment root root.isLt

/-- Builder extension retains the exact earlier operations. -/
structure Extension {variables : Nat} (earlier later : Builder variables) : Prop where
  size : earlier.operations.size ≤ later.operations.size
  preserved : ∀ index, index < earlier.operations.size →
    later.operations[index]? = earlier.operations[index]?

theorem Extension.refl {variables : Nat} (builder : Builder variables) :
    Extension builder builder :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extension.trans {variables : Nat} {first middle last : Builder variables}
    (left : Extension first middle) (right : Extension middle last) : Extension first last :=
  ⟨Nat.le_trans left.size right.size,
    fun index bound =>
      (right.preserved index (Nat.lt_of_lt_of_le bound left.size)).trans
        (left.preserved index bound)⟩

theorem Extension.eval {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (assignment : Nat → Bool)
    (root : Fin earlier.operations.size) :
    later.eval assignment root = earlier.eval assignment root :=
  evalAt_prefix _ _ extension.preserved assignment root root.isLt

/-- Extend a typed reference without changing its operation index. -/
def Extension.reference {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (root : Fin earlier.operations.size) :
    Fin later.operations.size :=
  ⟨root.val, Nat.lt_of_lt_of_le root.isLt extension.size⟩

/-- Append one operation after checking its references and input coordinate. -/
def push {variables : Nat} (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.operations.size) : Builder variables where
  operations := builder.operations.push operation
  valid := by
    intro index
    change (builder.operations.push operation)[index.val].Valid variables index.val
    by_cases earlier : index.val < builder.operations.size
    · have inherited := builder.valid ⟨index.val, earlier⟩
      change builder.operations[index.val].Valid variables index.val at inherited
      simpa only [Array.getElem_push_lt earlier] using inherited
    · have last : index.val = builder.operations.size := by
        have bound := index.isLt
        simp only [Array.size_push] at bound
        omega
      simpa only [last, Array.getElem_push_eq] using valid

theorem extension_push {variables : Nat} (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.operations.size) :
    Extension builder (builder.push operation valid) where
  size := by simp [Builder.push]
  preserved := by
    intro index bound
    simp only [Builder.push, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt bound)]

/-- The appended operation has the next consecutive reference. -/
def last {variables : Nat} (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.operations.size) :
    Fin (builder.push operation valid).operations.size :=
  ⟨builder.operations.size, by simp [Builder.push]⟩

theorem push_false {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool) :
    (builder.push .falsity trivial).eval assignment builder.operations.size = false := by
  rw [Builder.eval, Circuit.evalAt]
  simp only [Builder.push, Array.getElem?_push_size]

theorem push_true {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool) :
    (builder.push .truth trivial).eval assignment builder.operations.size = true := by
  rw [Builder.eval, Circuit.evalAt]
  simp only [Builder.push, Array.getElem?_push_size]

theorem push_variable {variables : Nat} (builder : Builder variables) (key : Fin variables)
    (assignment : Nat → Bool) :
    (builder.push (.variable key) key.isLt).eval assignment builder.operations.size =
      assignment key := by
  rw [Builder.eval, Circuit.evalAt]
  simp only [Builder.push, Array.getElem?_push_size]

theorem push_ite {variables : Nat} (builder : Builder variables)
    (condition left right : Fin builder.operations.size) (assignment : Nat → Bool) :
    (builder.push (.ite condition left right) ⟨condition.isLt, left.isLt, right.isLt⟩).eval
        assignment builder.operations.size =
      if builder.eval assignment condition then builder.eval assignment left
      else builder.eval assignment right := by
  let operation := Operation.ite condition left right
  have valid : operation.Valid variables builder.operations.size :=
    ⟨condition.isLt, left.isLt, right.isLt⟩
  have extension := builder.extension_push operation valid
  have localEquation : (builder.push operation valid).eval assignment builder.operations.size =
      if (builder.push operation valid).eval assignment condition then
        (builder.push operation valid).eval assignment left
      else (builder.push operation valid).eval assignment right := by
    rw [Builder.eval, Circuit.evalAt]
    simp only [Builder.push, Array.getElem?_push_size, operation]
    rw [dite_eq_left ⟨condition.isLt, left.isLt, right.isLt⟩]
    rfl
  exact localEquation.trans
    (by
      rw [extension.eval assignment condition, extension.eval assignment left,
        extension.eval assignment right])

end RePPL.Inference.Circuits.Extraction.Builder
