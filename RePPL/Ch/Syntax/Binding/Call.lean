module

public import RePPL.Ch.Syntax.Binding.Substitution

@[expose] public section

/-! # Calls

A call is a program over its own context applied to one value for each of that
context's variables. `Assignment` is that choice of values as data: the values a caller
writes, one after another, over a base substitution for the rest of the
callee's context. A property of a call's arguments, such as their safety,
their purity or what they read, is a statement about the value each variable
gets (`Assignment.get`), proved one written value at a time
(`Assignment.forall_cons`). The base is empty for a closed callee, the identity for a
callee declared over the caller's context, and a weakening when the caller sits
under further binders. `Phrase.call` is the call. Its callee is any phrase: a
declared program, a program a theorem takes as a parameter, a field of a family.

Substituting into a call substitutes into its arguments and leaves the callee
alone (`Phrase.call_subst`), so a tool that moves a call between contexts never
reads the program it calls.
-/

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Binding

namespace Renaming

/-- The renaming out of the empty context. -/
def empty {target : Core.Ctx} : Renaming [] target :=
  fun boundVar => nomatch boundVar

end Renaming

namespace Substitution

/-- The substitution out of the empty context. -/
def empty {target : Core.Ctx} : Substitution [] target :=
  fun boundVar => nomatch boundVar

/-- The empty substitution has no variable to send anywhere, so it admits. -/
theorem empty_admits {target : Core.Ctx} :
    Substitution.Admits (empty (target := target)) := by
  intro ty boundVar
  exact nomatch boundVar

/-- The identity substitution admits: every variable at a total type is admitted. -/
theorem id_admits {target : Core.Ctx} :
    Substitution.Admits (Substitution.id (context := target)) := by
  intro ty boundVar total
  exact total

/-- A closed call has no free parameters, so a substitution after it changes nothing. -/
theorem empty_comp {middle target : Core.Ctx} (after : Substitution middle target) :
    @Substitution.comp [] middle target empty after = @empty target := by
  funext ty boundVar
  exact nomatch boundVar

/-- A closed call has no free parameters, so renaming after it changes nothing. -/
theorem empty_rename {middle target : Core.Ctx} (contextMap : Renaming middle target) :
    @Substitution.rename [] middle target empty contextMap = @empty target := by
  funext ty boundVar
  exact nomatch boundVar

/-- Every substitution out of the empty context equals `Substitution.empty`. -/
theorem empty_eq {target : Core.Ctx} (images : Substitution [] target) :
    @images = @empty target := by
  funext ty boundVar
  exact nomatch boundVar

end Substitution

/-- A value over `target` for every variable of a context: written values over
a base substitution. -/
inductive Assignment (target : Core.Ctx) : Core.Ctx → Type where
  | base {source : Core.Ctx} (images : Substitution source target) : Assignment target source
  | cons {bound : Type.Ty} {source : Core.Ctx} (value : Core.Val target bound)
      (rest : Assignment target source) : Assignment target (bound :: source)

namespace Assignment

variable {source middle target : Core.Ctx}

/-- No arguments: the assignment for a closed callee. -/
abbrev nil : Assignment target [] := .base Substitution.empty

/-- Every variable passed as itself. -/
abbrev id {context : Core.Ctx} : Assignment context context := .base Substitution.id

/-- The value an assignment gives a variable. -/
def get : {source : Core.Ctx} → Assignment target source → {ty : Type.Ty} → Core.Var source ty →
    Core.Val target ty
  | _, .base images, _, boundVar => images boundVar
  | _, .cons value _, _, .head => value
  | _, .cons _ rest, _, .tail boundVar => rest.get boundVar

/-- An assignment read as a substitution. -/
def substitution (arguments : Assignment target source) : Substitution source target :=
  fun boundVar => arguments.get boundVar

/-- Substitute into every value of an assignment. -/
def subst : {source : Core.Ctx} → Assignment middle source → Substitution middle target →
    Assignment target source
  | _, .base images, after => .base (Substitution.comp images after)
  | _, .cons value rest, after => .cons (value.subst after) (rest.subst after)

/-- Rename every value of an assignment. -/
def rename : {source : Core.Ctx} → Assignment middle source → Renaming middle target →
    Assignment target source
  | _, .base images, contextMap => .base (Substitution.rename images contextMap)
  | _, .cons value rest, contextMap => .cons (value.rename contextMap) (rest.rename contextMap)

/-- Move every value of an assignment beneath one new binder. -/
def weaken (bound : Type.Ty) (arguments : Assignment target source) :
    Assignment (bound :: target) source :=
  arguments.rename (Renaming.weaken bound)

@[simp] theorem get_base (images : Substitution source target) {ty : Type.Ty}
    (boundVar : Core.Var source ty) : (Assignment.base images).get boundVar = images boundVar := rfl

@[simp] theorem get_cons_head {bound : Type.Ty} (value : Core.Val target bound)
    (rest : Assignment target source) : (Assignment.cons value rest).get .head = value := rfl

@[simp] theorem get_cons_tail {bound ty : Type.Ty} (value : Core.Val target bound)
    (rest : Assignment target source) (boundVar : Core.Var source ty) :
    (Assignment.cons value rest).get (.tail boundVar) = rest.get boundVar := rfl

/-- A property of each variable's value holds of written values over a rest
when it holds of the written value and of the rest. -/
theorem forall_cons {bound : Type.Ty} {value : Core.Val target bound}
    {rest : Assignment target source}
    {motive : (ty : Type.Ty) → Core.Var (bound :: source) ty → Core.Val target ty → Prop}
    (head : motive bound .head value)
    (tail : ∀ {ty : Type.Ty} (boundVar : Core.Var source ty),
      motive ty (.tail boundVar) (rest.get boundVar)) :
    ∀ {ty : Type.Ty} (boundVar : Core.Var (bound :: source) ty),
      motive ty boundVar ((Assignment.cons value rest).get boundVar)
  | _, .head => head
  | _, .tail boundVar => tail boundVar

theorem pure_nil {ty : Type.Ty} (v : Core.Var [] ty) :
    Core.Pure ((nil (target := target)).get v) := nomatch v

theorem pure_cons {bound : Type.Ty} {value : Core.Val target bound}
    {rest : Assignment target source} (head : Core.Pure value)
    (tail : ∀ {ty : Type.Ty} (v : Core.Var source ty), Core.Pure (rest.get v)) :
    ∀ {ty : Type.Ty} (v : Core.Var (bound :: source) ty),
      Core.Pure ((Assignment.cons value rest).get v) :=
  forall_cons (motive := fun _ _ image => Core.Pure image) head tail

theorem substitution_apply (arguments : Assignment target source) {ty : Type.Ty}
    (boundVar : Core.Var source ty) : arguments.substitution boundVar = arguments.get boundVar := rfl

def tabulate {target : Core.Ctx} : {source : Core.Ctx} →
    Substitution source target → Assignment target source
  | [], _ => .nil
  | _ :: _, images => .cons (images .head) (tabulate fun i => images (.tail i))

theorem substitution_tabulate (images : Substitution source target) :
    @Assignment.substitution source target (tabulate images) = @images := by
  funext ty i
  induction i with
  | head => rfl
  | tail i ih => exact ih (fun j => images (.tail j))

theorem substitution_cons {bound : Type.Ty} (value : Core.Val target bound)
    (rest : Assignment target source) :
    @Assignment.substitution (bound :: source) target (.cons value rest) =
      @Substitution.push source target bound (@Assignment.substitution source target rest)
        value := by
  funext ty boundVar
  cases boundVar <;> rfl

/-- A value pushed onto an assignment's substitution is the substitution of the
assignment that writes it. -/
theorem substitution_push {bound : Type.Ty} {rest : Substitution source target}
    {arguments : Assignment target source} (value : Core.Val target bound)
    (same : @rest = @Assignment.substitution source target arguments) :
    @Substitution.push source target bound rest value =
      @Assignment.substitution (bound :: source) target (.cons value arguments) := by
  subst same
  funext ty boundVar
  cases boundVar <;> rfl

/-- A substitution out of the empty context is the substitution of no arguments. -/
theorem substitution_nil (images : Substitution [] target) :
    @images = @Assignment.substitution [] target Assignment.nil := by
  funext ty boundVar
  exact nomatch boundVar

theorem subst_base (images : Substitution source middle) (after : Substitution middle target) :
    (Assignment.base images).subst after = Assignment.base (Substitution.comp images after) := rfl

theorem subst_nil (after : Substitution middle target) :
    (Assignment.nil (target := middle)).subst after = Assignment.nil :=
  congrArg Assignment.base (Substitution.empty_comp after)

theorem subst_cons {bound : Type.Ty} (value : Core.Val middle bound)
    (rest : Assignment middle source) (after : Substitution middle target) :
    (Assignment.cons value rest).subst after =
      Assignment.cons (value.subst after) (rest.subst after) := rfl

theorem rename_nil (contextMap : Renaming middle target) :
    (Assignment.nil (target := middle)).rename contextMap = Assignment.nil :=
  congrArg Assignment.base (Substitution.empty_rename contextMap)

theorem rename_cons {bound : Type.Ty} (value : Core.Val middle bound)
    (rest : Assignment middle source) (contextMap : Renaming middle target) :
    (Assignment.cons value rest).rename contextMap =
      Assignment.cons (value.rename contextMap) (rest.rename contextMap) := rfl

theorem admits_base {images : Substitution source target}
    (admits : Substitution.Admits images) :
    Substitution.Admits (Assignment.base images).substitution :=
  admits

theorem admits_nil : Substitution.Admits (Assignment.nil (target := target)).substitution :=
  Substitution.empty_admits

theorem admits_id : Substitution.Admits (Assignment.id (context := target)).substitution :=
  Substitution.id_admits

theorem admits_cons {bound : Type.Ty} {value : Core.Val target bound}
    {rest : Assignment target source}
    (admitted : bound.total = true → value.admitted = true)
    (tail : Substitution.Admits rest.substitution) :
    Substitution.Admits (Assignment.cons value rest).substitution := by
  intro ty boundVar total
  cases boundVar with
  | head => exact admitted total
  | tail boundVar => exact tail boundVar total

theorem get_subst (arguments : Assignment middle source) (after : Substitution middle target)
    {ty : Type.Ty} (boundVar : Core.Var source ty) :
    (arguments.subst after).get boundVar = (arguments.get boundVar).subst after := by
  induction arguments with
  | base images => rfl
  | cons value rest ih =>
      cases boundVar with
      | head => rfl
      | tail boundVar => exact ih boundVar

theorem get_rename (arguments : Assignment middle source) (contextMap : Renaming middle target)
    {ty : Type.Ty} (boundVar : Core.Var source ty) :
    (arguments.rename contextMap).get boundVar = (arguments.get boundVar).rename contextMap := by
  induction arguments with
  | base images => rfl
  | cons value rest ih =>
      cases boundVar with
      | head => rfl
      | tail boundVar => exact ih boundVar

theorem substitution_subst (arguments : Assignment middle source)
    (after : Substitution middle target) :
    @Assignment.substitution source target (arguments.subst after) =
      @Substitution.comp source middle target (@Assignment.substitution source middle arguments)
        after := by
  funext ty boundVar
  exact get_subst arguments after boundVar

theorem substitution_rename (arguments : Assignment middle source)
    (contextMap : Renaming middle target) :
    @Assignment.substitution source target (arguments.rename contextMap) =
      @Substitution.rename source middle target (@Assignment.substitution source middle arguments)
        contextMap := by
  funext ty boundVar
  exact get_rename arguments contextMap boundVar

end Assignment

/-- Call a parameterized `λCh` model, distribution, or helper expression with a
list of argument expressions, substituting those arguments for the callee's
parameters.

Applies `callee : Phrase source judgment` to `arguments : Assignment target
source` via `Phrase.subst`, producing `Phrase target judgment`. -/
def _root_.RePPL.Ch.Syntax.Core.Phrase.call {source target : Core.Ctx} {judgment : Core.Judgment}
    (callee : Core.Phrase source judgment) (arguments : Assignment target source) :
    Core.Phrase target judgment :=
  callee.subst arguments.substitution

namespace Phrase

variable {source middle target : Core.Ctx} {judgment : Core.Judgment}

theorem _root_.RePPL.Ch.Syntax.Core.Phrase.call_eq_subst (callee : Core.Phrase source judgment)
    (arguments : Assignment target source) :
    callee.call arguments = callee.subst arguments.substitution := rfl

/-- A phrase substituted by an assignment's substitution is a call. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.subst_eq_call_of
    (callee : Core.Phrase source judgment) {images : Substitution source target}
    {arguments : Assignment target source}
    (same : @images = @Assignment.substitution source target arguments) :
    callee.subst images = callee.call arguments := by
  subst same
  rfl

/-- Calling an admitted callee with an admitting assignment preserves admission. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.admitted_call
    (callee : Core.Phrase source judgment) {arguments : Assignment target source}
    (admits : Substitution.Admits arguments.substitution)
    (admitted : callee.admitted = true) :
    (callee.call arguments).admitted = true :=
  callee.admitted_subst admits admitted

/-- **Substitution enters a call's arguments and leaves its callee alone.** -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.call_subst (callee : Core.Phrase source judgment)
    (arguments : Assignment middle source) (after : Substitution middle target) :
    (callee.call arguments).subst after = callee.call (arguments.subst after) := by
  rw [Core.Phrase.call_eq_subst, Core.Phrase.call_eq_subst, Core.Phrase.subst_comp,
    Assignment.substitution_subst]

/-- Calling a call composes its arguments and leaves its callee alone. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.call_call (callee : Core.Phrase source judgment)
    (inner : Assignment middle source) (outer : Assignment target middle) :
    (callee.call inner).call outer = callee.call (inner.subst outer.substitution) :=
  Core.Phrase.call_subst callee inner outer.substitution

/-- Renaming enters a call's arguments and leaves its callee alone. -/
theorem _root_.RePPL.Ch.Syntax.Core.Phrase.call_rename (callee : Core.Phrase source judgment)
    (arguments : Assignment middle source) (contextMap : Renaming middle target) :
    (callee.call arguments).rename contextMap = callee.call (arguments.rename contextMap) := by
  rw [Core.Phrase.call_eq_subst, Core.Phrase.call_eq_subst, Core.Phrase.rename_subst,
    Assignment.substitution_rename]

/-- A call at every variable passed as itself is its callee. -/
@[simp] theorem _root_.RePPL.Ch.Syntax.Core.Phrase.call_id {context : Core.Ctx}
    (callee : Core.Phrase context judgment) : callee.call Assignment.id = callee :=
  callee.subst_id

end Phrase

end RePPL.Ch.Syntax.Binding
