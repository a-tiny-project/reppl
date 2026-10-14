import RePPL.Ag.Reflection.DiscreteCertificate.Run
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ag.Reflection.Discrete

open Problib.Inference.KnowledgeCompilation
open RePPL.Ch
open RePPL.Ch.Semantics (base)

/-! A builder appends circuit operations one at a time and carries the proof
that each is valid. Every emitter below returns the builder it extends to and a
reference whose value it proves, so compilation and its correctness are one
recursion. -/

/-- Appending operations preserves every earlier operation's value. -/
@[trust_claim] theorem evalAt_prefix (earlier later : Circuit)
    (preserved : ∀ index, index < earlier.operations.size →
      later.operations[index]? = earlier.operations[index]?)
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
                rw [induction condition before.1 (by omega),
                  induction left before.2.1 (by omega),
                  induction right before.2.2 (by omega)]
              · rfl

/-- Operations each valid when emitted. -/
@[trust_claim] structure Builder (variables : Nat) where
  operations : Array Operation
  valid : ∀ index : Fin operations.size, operations[index].Valid variables index.val

namespace Builder

def empty (variables : Nat) : Builder variables where
  operations := #[]
  valid := by intro index; exact Fin.elim0 index

/-- The value of an emitted reference. -/
def eval {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (reference : Nat) : Bool :=
  (Circuit.mk variables builder.operations 0).evalAt assignment reference

/-- Close the builder at an output reference. -/
def circuit {variables : Nat} (builder : Builder variables)
    (root : Fin builder.operations.size) : Circuit :=
  ⟨variables, builder.operations, root.val⟩

@[trust_claim] theorem circuit_valid {variables : Nat} (builder : Builder variables)
    (root : Fin builder.operations.size) : (builder.circuit root).Valid :=
  ⟨root.isLt, builder.valid⟩

@[trust_claim] theorem circuit_evalAt {variables : Nat} (builder : Builder variables)
    (root : Fin builder.operations.size) (assignment : Nat → Bool) (reference : Nat)
    (bound : reference < builder.operations.size) :
    (builder.circuit root).evalAt assignment reference = builder.eval assignment reference :=
  evalAt_prefix ⟨variables, builder.operations, 0⟩ (builder.circuit root)
    (fun _ _ => rfl) assignment reference bound

end Builder

/-- A later builder keeps an earlier one's operations. -/
@[trust_claim] structure Extension {variables : Nat} (earlier later : Builder variables) : Prop where
  size : earlier.operations.size ≤ later.operations.size
  preserved : ∀ index, index < earlier.operations.size →
    later.operations[index]? = earlier.operations[index]?

namespace Extension

@[trust_claim] theorem refl {variables : Nat} (builder : Builder variables) : Extension builder builder :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

@[trust_claim] theorem trans {variables : Nat} {first middle last : Builder variables}
    (left : Extension first middle) (right : Extension middle last) : Extension first last :=
  ⟨Nat.le_trans left.size right.size,
    fun index bound => (right.preserved index (Nat.lt_of_lt_of_le bound left.size)).trans
      (left.preserved index bound)⟩

@[trust_claim] theorem eval {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (assignment : Nat → Bool)
    (root : Fin earlier.operations.size) :
    later.eval assignment root = earlier.eval assignment root :=
  evalAt_prefix _ _ extension.preserved assignment root root.isLt

/-- An earlier reference in the later builder. -/
def reference {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (root : Fin earlier.operations.size) :
    Fin later.operations.size := ⟨root.val, Nat.lt_of_lt_of_le root.isLt extension.size⟩

@[trust_claim] theorem eval_reference {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (assignment : Nat → Bool)
    (root : Fin earlier.operations.size) :
    later.eval assignment (extension.reference root) = earlier.eval assignment root :=
  extension.eval assignment root

end Extension

namespace Builder

/-- Append one operation after checking its references and input. -/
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

@[trust_claim] theorem extension_push {variables : Nat} (builder : Builder variables)
    (operation : Operation) (valid : operation.Valid variables builder.operations.size) :
    Extension builder (builder.push operation valid) where
  size := by simp [push]
  preserved := by
    intro index bound
    simp only [push, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt bound)]

/-- The appended operation's reference. -/
def last {variables : Nat} (builder : Builder variables)
    (operation : Operation) (valid : operation.Valid variables builder.operations.size) :
    Fin (builder.push operation valid).operations.size :=
  ⟨builder.operations.size, by simp [push]⟩

@[trust_claim] theorem push_false {variables : Nat} (builder : Builder variables)
    (assignment : Nat → Bool) :
    (builder.push .falsity trivial).eval assignment builder.operations.size = false := by
  rw [eval, Circuit.evalAt]
  simp only [push, Array.getElem?_push_size]

@[trust_claim] theorem push_true {variables : Nat} (builder : Builder variables)
    (assignment : Nat → Bool) :
    (builder.push .truth trivial).eval assignment builder.operations.size = true := by
  rw [eval, Circuit.evalAt]
  simp only [push, Array.getElem?_push_size]

@[trust_claim] theorem push_variable {variables : Nat} (builder : Builder variables)
    (key : Fin variables) (assignment : Nat → Bool) :
    (builder.push (.variable key) key.isLt).eval assignment builder.operations.size =
      assignment key := by
  rw [eval, Circuit.evalAt]
  simp only [push, Array.getElem?_push_size]

@[trust_claim] theorem push_ite {variables : Nat} (builder : Builder variables)
    (condition left right : Fin builder.operations.size) (assignment : Nat → Bool) :
    (builder.push (.ite condition left right) ⟨condition.isLt, left.isLt, right.isLt⟩).eval
        assignment builder.operations.size =
      cond (builder.eval assignment condition) (builder.eval assignment left)
        (builder.eval assignment right) := by
  let operation := Operation.ite condition left right
  have valid : operation.Valid variables builder.operations.size :=
    ⟨condition.isLt, left.isLt, right.isLt⟩
  have extension := builder.extension_push operation valid
  have localEquation : (builder.push operation valid).eval assignment builder.operations.size =
      if (builder.push operation valid).eval assignment condition then
        (builder.push operation valid).eval assignment left
      else (builder.push operation valid).eval assignment right := by
    rw [eval, Circuit.evalAt]
    simp only [push, Array.getElem?_push_size, operation]
    rw [dite_eq_left ⟨condition.isLt, left.isLt, right.isLt⟩]
    rfl
  rw [localEquation, extension.eval assignment condition, extension.eval assignment left,
    extension.eval assignment right]
  cases builder.eval assignment condition <;> rfl

end Builder

/-- A Boolean variable of the source refers to one emitted operation. -/
abbrev Bindings {variables : Nat} (builder : Builder variables) (context : Ctx) :=
  Var context .bool → Fin builder.operations.size

namespace Bindings

def empty {variables : Nat} (builder : Builder variables) : Bindings builder [] :=
  fun bound => nomatch bound

def extend {variables : Nat} {earlier later : Builder variables} {context : Ctx}
    (bindings : Bindings earlier context) (extension : Extension earlier later) :
    Bindings later context := fun bound => extension.reference (bindings bound)

/-- Bind the head of a context to a reference. The head is read only when it
is a Boolean. -/
def cons {variables : Nat} {builder : Builder variables} {context : Ctx}
    (bindings : Bindings builder context) (reference : Fin builder.operations.size) :
    {ty : Ty} → Var (ty :: context) (ty% 𝔹) → Fin builder.operations.size
  | _, .head => reference
  | _, .tail bound => bindings bound

/-- Enter a unit binder. -/
def unit {variables : Nat} {builder : Builder variables} {context : Ctx}
    (bindings : Bindings builder context) : Bindings builder (.unit :: context)
  | .tail bound => bindings bound

/-- The circuit agrees with the Booleans in scope. -/
@[trust_claim] def Agree {variables : Nat} {builder : Builder variables} {context : Ctx}
    (bindings : Bindings builder context) (assignment : Nat → Bool)
    (valuation : Valuation context) : Prop :=
  ∀ bound, builder.eval assignment (bindings bound) = valuation bound

@[trust_claim] theorem Agree.extend {variables : Nat} {earlier later : Builder variables}
    {context : Ctx} {bindings : Bindings earlier context} {assignment : Nat → Bool}
    {valuation : Valuation context} (agree : bindings.Agree assignment valuation)
    (extension : Extension earlier later) :
    (bindings.extend extension).Agree assignment valuation :=
  fun bound => (extension.eval assignment (bindings bound)).trans (agree bound)

@[trust_claim] theorem Agree.bool {variables : Nat} {builder : Builder variables}
    {context : Ctx} {bindings : Bindings builder context} {assignment : Nat → Bool}
    {valuation : Valuation context} (agree : bindings.Agree assignment valuation)
    (reference : Fin builder.operations.size) (value : Bool)
    (correct : builder.eval assignment reference = value) :
    Agree (bindings.cons (ty := .bool) reference : Bindings builder (.bool :: context))
      assignment (valuation.bool value)
  | .head => correct
  | .tail bound => agree bound

@[trust_claim] theorem Agree.unit {variables : Nat} {builder : Builder variables}
    {context : Ctx} {bindings : Bindings builder context} {assignment : Nat → Bool}
    {valuation : Valuation context} (agree : bindings.Agree assignment valuation) :
    bindings.unit.Agree assignment valuation.unit
  | .tail bound => agree bound

end Bindings

/-- An emitted reference whose value is a function of the Booleans in scope and
the assignment wherever the bindings agree with them. -/
@[trust_claim] structure Emitted {variables : Nat} (input : Builder variables) {context : Ctx}
    (bindings : Bindings input context) (meaning : Valuation context → (Nat → Bool) → Bool) where
  builder : Builder variables
  extension : Extension input builder
  root : Fin builder.operations.size
  correct : ∀ assignment valuation, bindings.Agree assignment valuation →
    builder.eval assignment root = meaning valuation assignment

namespace Emitted

variable {variables : Nat} {context : Ctx}

/-- Emit a constant. -/
def constant (input : Builder variables) (bindings : Bindings input context) (value : Bool) :
    Emitted input bindings (fun _ _ => value) :=
  match value with
  | false => ⟨input.push .falsity trivial, input.extension_push .falsity trivial,
      input.last .falsity trivial, fun assignment _ _ => input.push_false assignment⟩
  | true => ⟨input.push .truth trivial, input.extension_push .truth trivial,
      input.last .truth trivial, fun assignment _ _ => input.push_true assignment⟩

/-- Emit an input. -/
def coordinate (input : Builder variables) (bindings : Bindings input context)
    (key : Fin variables) : Emitted input bindings (fun _ assignment => assignment key) :=
  ⟨input.push (.variable key) key.isLt, input.extension_push (.variable key) key.isLt,
    input.last (.variable key) key.isLt, fun assignment _ _ => input.push_variable key assignment⟩

/-- Emit a conditional over three existing references. -/
def ite (input : Builder variables) (bindings : Bindings input context)
    (condition left right : Fin input.operations.size) :
    Emitted input bindings (fun _ assignment =>
      cond (input.eval assignment condition) (input.eval assignment left)
        (input.eval assignment right)) :=
  let operation := Operation.ite condition left right
  let valid : operation.Valid variables input.operations.size :=
    ⟨condition.isLt, left.isLt, right.isLt⟩
  ⟨input.push operation valid, input.extension_push operation valid, input.last operation valid,
    fun assignment _ _ => input.push_ite condition left right assignment⟩

/-- Emit after an earlier emission, reading its root. -/
def after {input : Builder variables} {bindings : Bindings input context}
    {first second : Valuation context → (Nat → Bool) → Bool}
    (earlier : Emitted input bindings first)
    (later : Emitted earlier.builder (bindings.extend earlier.extension) second) :
    Emitted input bindings second :=
  ⟨later.builder, earlier.extension.trans later.extension, later.root,
    fun assignment valuation agree =>
      later.correct assignment valuation (agree.extend earlier.extension)⟩

/-- Restate an emission's meaning where the bindings agree. -/
def congr {input : Builder variables} {bindings : Bindings input context}
    {first second : Valuation context → (Nat → Bool) → Bool}
    (emitted : Emitted input bindings first)
    (equal : ∀ assignment valuation, bindings.Agree assignment valuation →
      first valuation assignment = second valuation assignment) :
    Emitted input bindings second :=
  ⟨emitted.builder, emitted.extension, emitted.root,
    fun assignment valuation agree =>
      (emitted.correct assignment valuation agree).trans (equal assignment valuation agree)⟩

/-- Emit the conjunction of two existing references. -/
def and (input : Builder variables) (bindings : Bindings input context)
    (left right : Fin input.operations.size) :
    Emitted input bindings (fun _ assignment =>
      input.eval assignment left && input.eval assignment right) :=
  let falsity := constant input bindings false
  (falsity.after (ite falsity.builder (bindings.extend falsity.extension)
      (falsity.extension.reference left) (falsity.extension.reference right) falsity.root)).congr
    (fun assignment valuation agree => by
      simp only [Extension.eval_reference,
        falsity.correct assignment valuation agree]
      cases input.eval assignment left <;> rfl)

/-- Emit the negation of an existing reference. -/
def not (input : Builder variables) (bindings : Bindings input context)
    (operand : Fin input.operations.size) :
    Emitted input bindings (fun _ assignment => !input.eval assignment operand) :=
  let falsity := constant input bindings false
  let truth := constant falsity.builder (bindings.extend falsity.extension) true
  let both := falsity.extension.trans truth.extension
  (falsity.after (truth.after (ite truth.builder
      ((bindings.extend falsity.extension).extend truth.extension)
      (both.reference operand) (truth.extension.reference falsity.root) truth.root))).congr
    (fun assignment valuation agree => by
      have truthCorrect := truth.correct assignment valuation (agree.extend falsity.extension)
      simp only [Extension.eval_reference, truthCorrect,
        falsity.correct assignment valuation agree]
      cases input.eval assignment operand <;> rfl)

/-- Emit the equality of two existing references. -/
def beq (input : Builder variables) (bindings : Bindings input context)
    (left right : Fin input.operations.size) :
    Emitted input bindings (fun _ assignment =>
      input.eval assignment left == input.eval assignment right) :=
  let negated := not input bindings right
  (negated.after (ite negated.builder (bindings.extend negated.extension)
      (negated.extension.reference left) (negated.extension.reference right)
      negated.root)).congr
    (fun assignment valuation agree => by
      simp only [Extension.eval_reference, negated.correct assignment valuation agree]
      cases input.eval assignment left <;> cases input.eval assignment right <;> rfl)

end Emitted

end RePPL.Ag.Reflection.Discrete
