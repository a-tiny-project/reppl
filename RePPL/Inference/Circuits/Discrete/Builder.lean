module

public import RePPL.Inference.Circuits.Discrete.Run
import RePPL.Inference.Circuits.Extraction.Builder
import RePPL.Ch.Syntax.Notation
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Discrete.Builder

open Probability.Inference.KnowledgeCompilation
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open Carrier.Base (base)

/-! A builder appends circuit operations one at a time and carries the proof
that each is valid. Every emitter below returns the builder it extends to and a
reference whose value it proves, so compilation and its correctness are one
recursion. The builder holds its operations newest first beside their count:
appending is a cons, a reference is the count, and the kernel reduces a built
circuit in time linear in its operations. -/

/-- Appending operations preserves every earlier operation's value. -/
@[trust_claim] theorem evalAt_prefix (earlier later : Circuit)
    (preserved : ∀ index,
      index < earlier.operations.size → later.operations[index]? = earlier.operations[index]?)
    (assignment : Nat → Bool) (index : Nat) (bound : index < earlier.operations.size) :
    later.evalAt assignment index = earlier.evalAt assignment index :=
  Extraction.Builder.evalAt_prefix earlier later preserved assignment index bound

/-- Operations each valid when emitted, newest first beside their count. -/
@[trust_claim] structure _root_.RePPL.Inference.Circuits.Discrete.Builder (variables : Nat) where
  reversed : List Operation
  size : Nat
  counted : reversed.length = size
  valid : ∀ (index : Nat) (operation : Operation),
    reversed.reverse.toArray[index]? = some operation → operation.Valid variables index

namespace Builder

/-- The operations in the order they were emitted. -/
def _root_.RePPL.Inference.Circuits.Discrete.Builder.operations {variables : Nat}
    (builder : Builder variables) : Array Operation :=
  builder.reversed.reverse.toArray

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.size_operations
    {variables : Nat} (builder : Builder variables) :
    builder.operations.size = builder.size := by
  simp [operations, builder.counted]

def _root_.RePPL.Inference.Circuits.Discrete.Builder.empty (variables : Nat) :
    Builder variables where
  reversed := []
  size := 0
  counted := rfl
  valid := by intro index operation found; simp at found

/-- The value of an emitted reference. -/
def _root_.RePPL.Inference.Circuits.Discrete.Builder.eval {variables : Nat}
    (builder : Builder variables) (assignment : Nat → Bool) (reference : Nat) : Bool :=
  (Circuit.mk variables builder.operations 0).evalAt assignment reference

/-- Close the builder at an output reference. -/
def _root_.RePPL.Inference.Circuits.Discrete.Builder.circuit {variables : Nat}
    (builder : Builder variables) (root : Fin builder.size) : Circuit :=
  ⟨variables, builder.operations, root.val⟩

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.circuit_valid
    {variables : Nat} (builder : Builder variables) (root : Fin builder.size) :
    (builder.circuit root).Valid :=
  ⟨Nat.lt_of_lt_of_eq root.isLt builder.size_operations.symm,
    fun index => builder.valid index.val _ (Array.getElem?_eq_getElem index.isLt)⟩

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.circuit_evalAt
    {variables : Nat} (builder : Builder variables) (root : Fin builder.size)
    (assignment : Nat → Bool) (reference : Nat) (bound : reference < builder.size) :
    (builder.circuit root).evalAt assignment reference = builder.eval assignment reference :=
  evalAt_prefix ⟨variables, builder.operations, 0⟩ (builder.circuit root) (fun _ _ => rfl)
    assignment reference (Nat.lt_of_lt_of_eq bound builder.size_operations.symm)

end Builder

/-- A later builder keeps an earlier one's operations. -/
@[trust_claim] structure Extension {variables : Nat} (earlier later : Builder variables) : Prop where
  size : earlier.size ≤ later.size
  preserved : ∀ index, index < earlier.size →
    later.operations[index]? = earlier.operations[index]?

namespace Extension

@[trust_claim] theorem refl {variables : Nat} (builder : Builder variables) :
    Extension builder builder :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

@[trust_claim] theorem trans {variables : Nat} {first middle last : Builder variables}
    (left : Extension first middle) (right : Extension middle last) : Extension first last :=
  ⟨Nat.le_trans left.size right.size,
    fun index bound =>
      (right.preserved index (Nat.lt_of_lt_of_le bound left.size)).trans
        (left.preserved index bound)⟩

@[trust_claim] theorem eval {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (assignment : Nat → Bool)
    (root : Fin earlier.size) :
    later.eval assignment root = earlier.eval assignment root :=
  evalAt_prefix ⟨variables, earlier.operations, 0⟩ ⟨variables, later.operations, 0⟩
    (fun index bound =>
      extension.preserved index (Nat.lt_of_lt_of_eq bound earlier.size_operations))
    assignment root (Nat.lt_of_lt_of_eq root.isLt earlier.size_operations.symm)

/-- An earlier reference in the later builder. -/
def reference {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (root : Fin earlier.size) :
    Fin later.size :=
  ⟨root.val, Nat.lt_of_lt_of_le root.isLt extension.size⟩

@[trust_claim] theorem eval_reference {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (assignment : Nat → Bool)
    (root : Fin earlier.size) :
    later.eval assignment (extension.reference root) = earlier.eval assignment root :=
  extension.eval assignment root

end Extension

namespace Builder

/-- Append one operation after checking its references and input. -/
def _root_.RePPL.Inference.Circuits.Discrete.Builder.push {variables : Nat}
    (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.size) : Builder variables where
  reversed := operation :: builder.reversed
  size := builder.size + 1
  counted := congrArg (· + 1) builder.counted
  valid := by
    intro index found present
    have equal : (operation :: builder.reversed).reverse.toArray =
        builder.operations.push operation := by
      simp [operations]
    rw [equal, Array.getElem?_push] at present
    split at present
    · rename_i last
      cases present
      rw [last, builder.size_operations]
      exact valid
    · exact builder.valid index found present

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.operations_push
    {variables : Nat} (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.size) :
    (builder.push operation valid).operations = builder.operations.push operation := by
  simp [push, operations]

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.getElem?_push
    {variables : Nat} (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.size) :
    (builder.push operation valid).operations[builder.size]? = some operation := by
  rw [operations_push, ← builder.size_operations, Array.getElem?_push_size]

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.extension_push
    {variables : Nat} (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.size) :
    Extension builder (builder.push operation valid) where
  size := Nat.le_succ _
  preserved := by
    intro index bound
    rw [operations_push, Array.getElem?_push,
      ite_eq_right (builder.size_operations ▸ Nat.ne_of_lt bound)]

/-- The appended operation's reference. -/
def _root_.RePPL.Inference.Circuits.Discrete.Builder.last {variables : Nat}
    (builder : Builder variables) (operation : Operation)
    (valid : operation.Valid variables builder.size) :
    Fin (builder.push operation valid).size :=
  ⟨builder.size, Nat.lt_succ_self _⟩

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.push_false {variables : Nat}
    (builder : Builder variables) (assignment : Nat → Bool) :
    (builder.push .falsity trivial).eval assignment builder.size = false := by
  have found := builder.getElem?_push .falsity trivial
  rw [eval, Circuit.evalAt]
  simp only [found]

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.push_true {variables : Nat}
    (builder : Builder variables) (assignment : Nat → Bool) :
    (builder.push .truth trivial).eval assignment builder.size = true := by
  have found := builder.getElem?_push .truth trivial
  rw [eval, Circuit.evalAt]
  simp only [found]

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.push_variable
    {variables : Nat} (builder : Builder variables) (key : Fin variables)
    (assignment : Nat → Bool) :
    (builder.push (.variable key) key.isLt).eval assignment builder.size =
      assignment key := by
  have found := builder.getElem?_push (.variable key) key.isLt
  rw [eval, Circuit.evalAt]
  simp only [found]

@[trust_claim] theorem _root_.RePPL.Inference.Circuits.Discrete.Builder.push_ite {variables : Nat}
    (builder : Builder variables) (condition left right : Fin builder.size)
    (assignment : Nat → Bool) :
    (builder.push (.ite condition left right) ⟨condition.isLt, left.isLt, right.isLt⟩).eval
        assignment builder.size =
      cond (builder.eval assignment condition) (builder.eval assignment left)
        (builder.eval assignment right) := by
  let operation := Operation.ite condition left right
  have valid : operation.Valid variables builder.size :=
    ⟨condition.isLt, left.isLt, right.isLt⟩
  have extension := builder.extension_push operation valid
  have localEquation : (builder.push operation valid).eval assignment builder.size =
      if (builder.push operation valid).eval assignment condition then
        (builder.push operation valid).eval assignment left
      else (builder.push operation valid).eval assignment right := by
    have found := builder.getElem?_push operation valid
    rw [eval, Circuit.evalAt]
    simp only [found, operation]
    rw [dite_eq_left ⟨condition.isLt, left.isLt, right.isLt⟩]
    rfl
  rw [localEquation, extension.eval assignment condition, extension.eval assignment left,
    extension.eval assignment right]
  cases builder.eval assignment condition <;> rfl

end Builder

/-- The values of a list of references. -/
def read {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (roots : List Nat) : List Bool :=
  roots.map (builder.eval assignment)

/-- Every reference of a list is an operation of the builder. -/
def Bounded {variables : Nat} (builder : Builder variables) (roots : List Nat) : Prop :=
  ∀ root, root ∈ roots → root < builder.size

theorem Bounded.nil {variables : Nat} (builder : Builder variables) : Bounded builder [] :=
  fun _ member => nomatch member

theorem Bounded.cons {variables : Nat} {builder : Builder variables} {roots : List Nat}
    (root : Fin builder.size) (rest : Bounded builder roots) :
    Bounded builder (root.val :: roots) := fun found member => by
  cases member with
  | head => exact root.isLt
  | tail _ inner => exact rest found inner

theorem Bounded.head {variables : Nat} {builder : Builder variables} {root : Nat}
    {roots : List Nat} (bounded : Bounded builder (root :: roots)) :
    root < builder.size :=
  bounded root List.mem_cons_self

theorem Bounded.tail {variables : Nat} {builder : Builder variables} {root : Nat}
    {roots : List Nat} (bounded : Bounded builder (root :: roots)) : Bounded builder roots :=
  fun found member => bounded found (List.mem_cons_of_mem _ member)

theorem Bounded.append {variables : Nat} {builder : Builder variables} {first second : List Nat}
    (left : Bounded builder first) (right : Bounded builder second) :
    Bounded builder (first ++ second) := fun found member =>
  (List.mem_append.mp member).elim (left found) (right found)

theorem Bounded.extend {variables : Nat} {earlier later : Builder variables} {roots : List Nat}
    (bounded : Bounded earlier roots) (extension : Extension earlier later) :
    Bounded later roots :=
  fun found member => Nat.lt_of_lt_of_le (bounded found member) extension.size

theorem read_length {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (roots : List Nat) : (read builder assignment roots).length = roots.length :=
  List.length_map _

theorem read_append {variables : Nat} (builder : Builder variables) (assignment : Nat → Bool)
    (first second : List Nat) :
    read builder assignment (first ++ second) =
      read builder assignment first ++ read builder assignment second :=
  List.map_append

/-- Earlier references read the same in a later builder. -/
@[trust_claim] theorem read_extend {variables : Nat} {earlier later : Builder variables}
    (extension : Extension earlier later) (assignment : Nat → Bool) :
    (roots : List Nat) → Bounded earlier roots →
      read later assignment roots = read earlier assignment roots
  | [], _ => rfl
  | root :: roots, bounded => by
      have rest := read_extend extension assignment roots bounded.tail
      have first : later.eval assignment root = earlier.eval assignment root :=
        extension.eval assignment ⟨root, bounded.head⟩
      exact (congrArg (· :: read later assignment roots) first).trans
        (congrArg (earlier.eval assignment root :: ·) rest)

/-- What the source's variables refer to in the circuit: a Boolean variable to
one emitted operation, and a finite variable to one operation per binary digit,
most significant first. The references are numbers beside the proof that the
builder holds them, so a later builder keeps the same bindings and a variable
is found in as many steps as binders lie above it. -/
@[trust_claim] structure Bindings {variables : Nat} (builder : Builder variables) (depth : Nat)
    (context : Ctx) where
  bool : Var context .bool → Nat
  index : {count : Nat} → Var context (Ty.index [count]) → List Nat
  boolBound : ∀ bound, bool bound < builder.size
  indexBound : ∀ {count : Nat} (bound : Var context (Ty.index [count])),
    Bounded builder (index bound)

namespace Bindings

def empty {variables : Nat} (builder : Builder variables) : Bindings builder 0 [] where
  bool := fun bound => nomatch bound
  index := fun bound => nomatch bound
  boolBound := fun bound => nomatch bound
  indexBound := fun bound => nomatch bound

def extend {variables : Nat} {earlier later : Builder variables} {depth : Nat} {context : Ctx}
    (bindings : Bindings earlier depth context) (extension : Extension earlier later) :
    Bindings later depth context where
  bool := bindings.bool
  index := bindings.index
  boolBound := fun bound => Nat.lt_of_lt_of_le (bindings.boolBound bound) extension.size
  indexBound := fun bound => (bindings.indexBound bound).extend extension

/-- The Boolean variables of a context under a new head. -/
def headBool {context : Ctx} (rest : Var context .bool → Nat) (reference : Nat) :
    {ty : Ty} → Var (ty :: context) (ty% 𝔹) → Nat
  | _, .head => reference
  | _, .tail bound => rest bound

/-- The finite variables of a context under a new head. -/
def headIndex {context : Ctx} (rest : {count : Nat} → Var context (Ty.index [count]) → List Nat)
    (digits : List Nat) : {ty : Ty} → {count : Nat} → Var (ty :: context) (Ty.index [count]) → List Nat
  | _, _, .head => digits
  | _, _, .tail bound => rest bound

theorem headBool_bound {context : Ctx} {rest : Var context .bool → Nat} {reference size : Nat}
    (restBound : ∀ bound, rest bound < size) (referenceBound : reference < size) :
    {ty : Ty} → (bound : Var (ty :: context) (ty% 𝔹)) → headBool rest reference bound < size
  | _, .head => referenceBound
  | _, .tail bound => restBound bound

theorem headIndex_bound {variables : Nat} {builder : Builder variables} {context : Ctx}
    {rest : {count : Nat} → Var context (Ty.index [count]) → List Nat} {digits : List Nat}
    (restBound : ∀ {count : Nat} (bound : Var context (Ty.index [count])),
      Bounded builder (rest bound))
    (bounded : Bounded builder digits) :
    {ty : Ty} → {count : Nat} → (bound : Var (ty :: context) (Ty.index [count])) →
      Bounded builder (headIndex rest digits bound)
  | _, _, .head => bounded
  | _, _, .tail bound => restBound bound

/-- Bind the head of a context: to a reference, read when the head is a
Boolean, and to the references of its digits, read when it is finite. -/
def cons {variables : Nat} {builder : Builder variables} {depth : Nat} {context : Ctx}
    (bindings : Bindings builder depth context) (reference : Fin builder.size)
    (digits : List Nat) (bounded : Bounded builder digits) (next : Nat) {ty : Ty} :
    Bindings builder next (ty :: context) where
  bool := headBool bindings.bool reference.val
  index := headIndex bindings.index digits
  boolBound := headBool_bound bindings.boolBound reference.isLt
  indexBound := headIndex_bound bindings.indexBound bounded

/-- Enter a binder of the fragment that names a Boolean. -/
abbrev push {variables : Nat} {builder : Builder variables} {depth : Nat} {context : Ctx}
    (bindings : Bindings builder depth context) (reference : Fin builder.size) :
    Bindings builder (depth + 1) (.bool :: context) :=
  bindings.cons reference [] (Bounded.nil builder) (depth + 1)

/-- Enter a unit binder of the fragment. -/
abbrev unit {variables : Nat} {builder : Builder variables} {depth : Nat} {context : Ctx}
    (bindings : Bindings builder depth context) (reference : Fin builder.size) :
    Bindings builder (depth + 1) (.unit :: context) :=
  bindings.cons reference [] (Bounded.nil builder) (depth + 1)

/-- Enter a binder of the fragment that names a drawn lane. -/
abbrev lane {variables : Nat} {builder : Builder variables} {depth : Nat} {context : Ctx}
    (bindings : Bindings builder depth context) (reference : Fin builder.size)
    (digits : List Nat) (bounded : Bounded builder digits) {count : Nat} :
    Bindings builder (depth + 1) (Ty.index [count] :: context) :=
  bindings.cons reference digits bounded (depth + 1)

/-- The circuit agrees with the Booleans in scope and with the finite values
the fragment bound. -/
@[trust_claim] structure Agree {variables : Nat} {builder : Builder variables} {depth : Nat}
    {context : Ctx} (bindings : Bindings builder depth context) (assignment : Nat → Bool)
    (valuation : Fragment.Valuation context) : Prop where
  bool : ∀ bound, builder.eval assignment (bindings.bool bound) = valuation.bool bound
  index : ∀ {count : Nat} (bound : Var context (Ty.index [count])),
    Fragment.position bound < depth →
      read builder assignment (bindings.index bound) =
        Fragment.digits (Fragment.bitWidth count) (valuation.index bound).1.val

@[trust_claim] theorem Agree.extend {variables : Nat} {earlier later : Builder variables}
    {depth : Nat} {context : Ctx} {bindings : Bindings earlier depth context}
    {assignment : Nat → Bool} {valuation : Fragment.Valuation context}
    (agree : bindings.Agree assignment valuation) (extension : Extension earlier later) :
    (bindings.extend extension).Agree assignment valuation where
  bool := fun bound =>
    (extension.eval assignment ⟨bindings.bool bound, bindings.boolBound bound⟩).trans
      (agree.bool bound)
  index := fun bound inside =>
    (read_extend extension assignment _ (bindings.indexBound bound)).trans
      (agree.index bound inside)

@[trust_claim] theorem Agree.push {variables : Nat} {builder : Builder variables} {depth : Nat}
    {context : Ctx} {bindings : Bindings builder depth context} {assignment : Nat → Bool}
    {valuation : Fragment.Valuation context} (agree : bindings.Agree assignment valuation)
    (reference : Fin builder.size) (value : Bool)
    (correct : builder.eval assignment reference = value) :
    (bindings.push reference).Agree assignment (valuation.push value) where
  bool := fun
    | .head => correct
    | .tail bound => agree.bool bound
  index := fun
    | .tail bound => fun inside => agree.index bound (Nat.lt_of_succ_lt_succ inside)

@[trust_claim] theorem Agree.unit {variables : Nat} {builder : Builder variables} {depth : Nat}
    {context : Ctx} {bindings : Bindings builder depth context} {assignment : Nat → Bool}
    {valuation : Fragment.Valuation context} (agree : bindings.Agree assignment valuation)
    (reference : Fin builder.size) :
    (bindings.unit reference).Agree assignment valuation.unit where
  bool := fun
    | .tail bound => agree.bool bound
  index := fun
    | .tail bound => fun inside => agree.index bound (Nat.lt_of_succ_lt_succ inside)

@[trust_claim] theorem Agree.lane {variables : Nat} {builder : Builder variables} {depth : Nat}
    {context : Ctx} {bindings : Bindings builder depth context} {assignment : Nat → Bool}
    {valuation : Fragment.Valuation context} (agree : bindings.Agree assignment valuation)
    (reference : Fin builder.size) (digits : List Nat) (bounded : Bounded builder digits)
    {count : Nat} (value : Shape.Index [count])
    (correct : read builder assignment digits =
      Fragment.digits (Fragment.bitWidth count) value.1.val) :
    (bindings.lane reference digits bounded (count := count)).Agree assignment
      (valuation.lane value) where
  bool := fun
    | .tail bound => agree.bool bound
  index := fun
    | .head => fun _ => correct
    | .tail bound => fun inside => agree.index bound (Nat.lt_of_succ_lt_succ inside)

end Bindings

/-- An emitted reference whose value is a function of the Booleans in scope and
the assignment wherever the bindings agree with them. -/
@[trust_claim] structure Emitted {variables : Nat} (input : Builder variables) {depth : Nat}
    {context : Ctx} (bindings : Bindings input depth context) (meaning : Fragment.Valuation context → (Nat → Bool) → Bool) where
  builder : Builder variables
  extension : Extension input builder
  root : Fin builder.size
  correct : ∀ assignment valuation, bindings.Agree assignment valuation →
    builder.eval assignment root = meaning valuation assignment

namespace Emitted

variable {variables : Nat} {depth : Nat} {context : Ctx}

/-- Emit a constant. -/
def constant (input : Builder variables) (bindings : Bindings input depth context) (value : Bool) :
    Emitted input bindings (fun _ _ => value) :=
  match value with
  | false =>
      ⟨input.push .falsity trivial, input.extension_push .falsity trivial,
        input.last .falsity trivial, fun assignment _ _ => input.push_false assignment⟩
  | true =>
      ⟨input.push .truth trivial, input.extension_push .truth trivial, input.last .truth trivial,
        fun assignment _ _ => input.push_true assignment⟩

/-- A constant reads its value under every assignment. -/
theorem constant_eval (input : Builder variables) (bindings : Bindings input depth context)
    (value : Bool) (assignment : Nat → Bool) :
    (constant input bindings value).builder.eval assignment (constant input bindings value).root =
      value := by
  cases value
  · exact input.push_false assignment
  · exact input.push_true assignment

/-- Emit an input. -/
def coordinate (input : Builder variables) (bindings : Bindings input depth context)
    (key : Fin variables) : Emitted input bindings (fun _ assignment => assignment key) :=
  ⟨input.push (.variable key) key.isLt, input.extension_push (.variable key) key.isLt,
    input.last (.variable key) key.isLt, fun assignment _ _ => input.push_variable key assignment⟩

/-- Emit a conditional over three existing references. -/
def ite (input : Builder variables) (bindings : Bindings input depth context)
    (condition left right : Fin input.size) :
    Emitted input bindings (fun _ assignment =>
      cond (input.eval assignment condition) (input.eval assignment left)
        (input.eval assignment right)) :=
  let operation := Operation.ite condition left right
  let valid : operation.Valid variables input.size :=
    ⟨condition.isLt, left.isLt, right.isLt⟩
  ⟨input.push operation valid, input.extension_push operation valid, input.last operation valid,
    fun assignment _ _ => input.push_ite condition left right assignment⟩

/-- Emit after an earlier emission, reading its root. -/
def after {input : Builder variables} {bindings : Bindings input depth context}
    {first second : Fragment.Valuation context → (Nat → Bool) → Bool}
    (earlier : Emitted input bindings first)
    (later : Emitted earlier.builder (bindings.extend earlier.extension) second) :
    Emitted input bindings second :=
  ⟨later.builder, earlier.extension.trans later.extension, later.root,
    fun assignment valuation agree =>
      later.correct assignment valuation (agree.extend earlier.extension)⟩

/-- Restate an emission's meaning where the bindings agree. -/
def congr {input : Builder variables} {bindings : Bindings input depth context}
    {first second : Fragment.Valuation context → (Nat → Bool) → Bool}
    (emitted : Emitted input bindings first)
    (equal : ∀ assignment valuation,
      bindings.Agree assignment valuation →
        first valuation assignment = second valuation assignment) : Emitted input bindings second :=
  ⟨emitted.builder, emitted.extension, emitted.root,
    fun assignment valuation agree =>
      (emitted.correct assignment valuation agree).trans (equal assignment valuation agree)⟩

/-- Emit the conjunction of two existing references. -/
def and (input : Builder variables) (bindings : Bindings input depth context)
    (left right : Fin input.size) :
    Emitted input bindings
      (fun _ assignment => input.eval assignment left && input.eval assignment right) :=
  let falsity := constant input bindings false
  (falsity.after (ite falsity.builder (bindings.extend falsity.extension)
      (falsity.extension.reference left) (falsity.extension.reference right) falsity.root)).congr
    (fun assignment valuation agree => by
      simp only [Extension.eval_reference, falsity.correct assignment valuation agree]
      cases input.eval assignment left <;> rfl)

/-- Emit the negation of an existing reference. -/
def not (input : Builder variables) (bindings : Bindings input depth context)
    (operand : Fin input.size) :
    Emitted input bindings (fun _ assignment => !input.eval assignment operand) :=
  let falsity := constant input bindings false
  let truth := constant falsity.builder (bindings.extend falsity.extension) true
  let both := falsity.extension.trans truth.extension
  (falsity.after (truth.after (ite truth.builder
      ((bindings.extend falsity.extension).extend truth.extension) (both.reference operand)
      (truth.extension.reference falsity.root) truth.root))).congr
    (fun assignment valuation agree => by
      have truthCorrect := truth.correct assignment valuation (agree.extend falsity.extension)
      simp only [Extension.eval_reference, truthCorrect, falsity.correct assignment valuation agree]
      cases input.eval assignment operand <;> rfl)

/-- Emit the equality of two existing references. -/
def beq (input : Builder variables) (bindings : Bindings input depth context)
    (left right : Fin input.size) :
    Emitted input bindings
      (fun _ assignment => input.eval assignment left == input.eval assignment right) :=
  let negated := not input bindings right
  (negated.after (ite negated.builder (bindings.extend negated.extension)
      (negated.extension.reference left) (negated.extension.reference right) negated.root)).congr
    (fun assignment valuation agree => by
      simp only [Extension.eval_reference, negated.correct assignment valuation agree]
      cases input.eval assignment left <;> cases input.eval assignment right <;> rfl)

end Emitted

end RePPL.Inference.Circuits.Discrete.Builder
