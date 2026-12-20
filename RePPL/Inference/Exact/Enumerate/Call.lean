module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.Exact.Enumerate.Partition
public import RePPL.Ch.Syntax.Binding.Share
public import RePPL.Ch.Meaning.Safe.Arguments

@[expose] public section

/-! # Calls in the rows walk

A call is its callee substituted at its arguments, so a program that calls one
definition at several places holds a copy of that definition's emission at each.
The rule here emits the callee once in its own context, makes that emission a
closed function of the callee's parameters, and applies the function at the
call (`emits_call`). The function is written `marked`, so the emission of a
program that calls it at several places can name it once.

The rule reads a call this way when every parameter of the callee has a
first-order type and the callee has an emission in its own context. Any other
call is read as before, by the walk over the substituted program. A registered
`Emitted` instance of a callee is found at each of its calls without reading
the callee again.

A call is written `callee.call arguments`, or as the surface writes it:
`callee.subst substitution`, and `callee.rename contextMap` where every argument
is a variable. There is an instance for each spelling over the one rule.

The instances are scoped: a file opens this namespace to have its calls read
this way. The walk then stops at a call instead of reading through it, so such
a file registers an emission for each definition it calls.

The function is named once by `Sharing.sharing`, which a writer applies to the
emission of the program that is run. A definition that others call is
registered without it. -/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Call

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Syntax.FirstOrderDecision Ch.Meaning.Safe.FirstOrder Ch.Meaning.FirstOrder.Values Ch.Meaning Probability.Measure Probability.Real
open Walk

variable (ops : ListOps.Carrier) {context : Ctx} {grade : Grade} {ty : Ty}

/-! ## A closed function of a context -/

/-- The type of a function of every variable of a context, the oldest first. -/
def arrows : Ctx → Ty → Ty
  | [], result => result
  | bound :: rest, result => arrows rest (.arrow bound result)

/-- A value over a context as a closed function of the context's variables. -/
def curried : (parameters : Ctx) → {result : Ty} → Val parameters result →
    Val [] (arrows parameters result)
  | [], _, body => body
  | _ :: rest, _, body => curried rest (.lam body)

/-- A function of a context's variables applied to a value for each. -/
def applied : (parameters : Ctx) → {result : Ty} → {context : Ctx} →
    Val context (arrows parameters result) → Substitution parameters context → Val context result
  | [], _, _, function, _ => function
  | _ :: rest, _, _, function, arguments =>
      .app (applied rest function (fun boundVar => arguments (.tail boundVar))) (arguments .head)

theorem arrows_total : (parameters : Ctx) → {result : Ty} → FirstOrderContext parameters →
    result.total = true → (arrows parameters result).total = true
  | [], _, _, resultTotal => resultTotal
  | _ :: rest, _, order, resultTotal =>
      arrows_total rest order.2 (by simp [total_reads, order.1.total, resultTotal])

theorem curried_pure : (parameters : Ctx) → {result : Ty} → FirstOrderContext parameters →
    result.total = true → {body : Val parameters result} → Core.Pure body →
    Core.Pure (curried parameters body)
  | [], _, _, _, _, bodyPure => bodyPure
  | _ :: rest, _, order, resultTotal, _, bodyPure =>
      curried_pure rest order.2 (by simp [total_reads, order.1.total, resultTotal])
        (by
          simp only [Core.Pure] at bodyPure
          simp [Core.Pure, Phrase.admitted, order.1.total, resultTotal, bodyPure])

theorem applied_pure : (parameters : Ctx) → {result : Ty} → {context : Ctx} →
    {function : Val context (arrows parameters result)} →
    {arguments : Substitution parameters context} → Core.Pure function →
    (∀ {bound : Ty} (boundVar : Var parameters bound), Core.Pure (arguments boundVar)) →
    Core.Pure (applied parameters function arguments)
  | [], _, _, _, _, functionPure, _ => functionPure
  | _ :: rest, _, _, _, _, functionPure, argumentsPure => by
      have inner := applied_pure rest functionPure (fun boundVar => argumentsPure (.tail boundVar))
      have head := argumentsPure .head
      simp only [Core.Pure] at inner head
      simp [applied, Core.Pure, Phrase.admitted, inner, head]

/-- The environment a substitution evaluates to holds its newest value before
the environment of the rest. -/
theorem eval_cons {bound : Ty} {parameters : Ctx}
    (arguments : Substitution (bound :: parameters) context)
    (argumentsPure : ∀ {ty : Ty} (boundVar : Var (bound :: parameters) ty),
      Core.Pure (arguments boundVar))
    (input : Env base context) :
    arguments.eval base argumentsPure input =
      ((arguments .head).eval base (argumentsPure .head) input,
        Substitution.eval base (fun boundVar => arguments (.tail boundVar))
          (fun boundVar => argumentsPure (.tail boundVar)) input) :=
  rfl

/-- A function that evaluates as the closed function of a value, applied to
arguments, evaluates as the value at the environment the arguments give. -/
theorem eval_applied : (parameters : Ctx) → {result : Ty} →
    (order : FirstOrderContext parameters) → (resultTotal : result.total = true) →
    (body : Val parameters result) → (bodyPure : Core.Pure body) →
    (function : Val context (arrows parameters result)) → (functionPure : Core.Pure function) →
    (arguments : Substitution parameters context) →
    (argumentsPure : ∀ {bound : Ty} (boundVar : Var parameters bound),
      Core.Pure (arguments boundVar)) →
    (input : Env base context) → (closed : Env base []) →
    function.eval base functionPure input =
      (curried parameters body).eval base (curried_pure parameters order resultTotal bodyPure)
        closed →
    (applied parameters function arguments).eval base
        (applied_pure parameters functionPure argumentsPure) input =
      body.eval base bodyPure (arguments.eval base argumentsPure input)
  | [], _, _, _, body, bodyPure, function, functionPure, arguments, argumentsPure, input, closed,
      same => by
      have empty : arguments.eval base argumentsPure input = closed := rfl
      rw [empty]
      exact same
  | bound :: rest, result, order, resultTotal, body, bodyPure, function, functionPure, arguments,
      argumentsPure, input, closed, same => by
      have arrowTotal : (Ty.arrow bound result).total = true := by
        simp [total_reads, order.1.total, resultTotal]
      have lamPure : Core.Pure (Phrase.lam body) := by
        simp only [Core.Pure] at bodyPure
        simp [Core.Pure, Phrase.admitted, order.1.total, resultTotal, bodyPure]
      have inner := eval_applied rest order.2 arrowTotal (Phrase.lam body) lamPure function
        functionPure (fun boundVar => arguments (.tail boundVar))
        (fun boundVar => argumentsPure (.tail boundVar)) input closed same
      rw [eval_cons arguments argumentsPure input]
      simp only [applied, phrase_eval]
      rw [inner]
      simp only [phrase_eval]

/-! ## The call rule -/

/-- The emission of a call: the callee's emission as a closed function, marked
as one to name, at the call's arguments. -/
def callCode {parameters : Ctx} (code : Val parameters (Accum ops ty))
    (arguments : Assignment context parameters) : Val context (Accum ops ty) :=
  applied parameters
    (Share.marked (Share.Closed.phrase ⟨arrows parameters (Accum ops ty), curried parameters code⟩))
    arguments.substitution

/-- A call of a callee with an emission in its own first-order context, at pure
arguments, emits as that emission's closed function applied to the arguments. -/
@[trust_claim] theorem emits_call {parameters : Ctx} {callee : Code parameters grade ty}
    {code : Val parameters (Accum ops ty)} (order : FirstOrderContext parameters)
    (tyTotal : ty.total = true) (arguments : Assignment context parameters)
    (argumentsPure : ∀ {bound : Ty} (boundVar : Var parameters bound),
      Core.Pure (arguments.get boundVar))
    (emits : Emits ops callee code) :
    Emits ops (callee.call arguments) (callCode ops code arguments) := by
  have accumTotal : (Accum ops ty).total = true := by simp [total_reads, ops.total tyTotal]
  have closedPure := curried_pure parameters order accumTotal emits.pure
  have functionTotal := arrows_total parameters order accumTotal
  have heldPure : Core.Pure (Share.Closed.phrase (context := context)
      ⟨arrows parameters (Accum ops ty), curried parameters code⟩) :=
    (Phrase.admitted_rename _ _).trans closedPure
  have markedPure : Core.Pure (Share.marked (Share.Closed.phrase (context := context)
      ⟨arrows parameters (Accum ops ty), curried parameters code⟩)) := by
    simp only [Core.Pure] at heldPure
    simp [Share.marked, Core.Pure, Phrase.admitted, functionTotal, heldPure]
  refine ⟨applied_pure parameters markedPure argumentsPure, fun environment result => ?_⟩
  obtain ⟨meaning, law⟩ := emits.sound order result
  have images : Meaning.Safe.AssignmentSafe arguments Set.univ :=
    fun boundVar => Meaning.Safe.of_pure (argumentsPure boundVar) _
  refine ⟨meaning.call environment arguments images, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_call_apply (meaning.call environment arguments images)
    meaning argumentsPure images input]
  have same := eval_applied parameters order accumTotal code emits.pure _ markedPure
    arguments.substitution argumentsPure input
    (Renaming.eval base (fun boundVar => nomatch boundVar) input)
    (by
      simp only [Share.marked, phrase_eval, Var.get]
      exact congrFun (Phrase.eval_rename base _ _ heldPure) input)
  rw [show (callCode ops code arguments).eval base
      (applied_pure parameters markedPure argumentsPure) input = _ from same]
  exact law _

/-! ## The walk at a call -/

theorem pure_cons {bound : Ty} {parameters : Ctx}
    {arguments : Substitution (bound :: parameters) context}
    (head : Core.Pure (arguments .head))
    (tail : ∀ {ty : Ty} (boundVar : Var parameters ty), Core.Pure (arguments (.tail boundVar))) :
    ∀ {ty : Ty} (boundVar : Var (bound :: parameters) ty), Core.Pure (arguments boundVar)
  | _, .head => head
  | _, .tail boundVar => tail boundVar

/-- Whether every value of a substitution is pure. -/
def argumentsPure? : (parameters : Ctx) → (arguments : Substitution parameters context) →
    Decidable (∀ {bound : Ty} (boundVar : Var parameters bound), Core.Pure (arguments boundVar))
  | [], _ => isTrue (fun boundVar => nomatch boundVar)
  | _ :: rest, arguments =>
      if head : Core.Pure (arguments .head) then
        match argumentsPure? rest (fun boundVar => arguments (.tail boundVar)) with
        | isTrue tail => isTrue (pure_cons head tail)
        | isFalse impure => isFalse (fun pure => impure (fun boundVar => pure (.tail boundVar)))
      else isFalse (fun pure => head (pure .head))

/-- A call's emission: the call rule over the callee's emission where
the callee's context is first order, the callee emits in it and the arguments
are pure, and the walk over the substituted program otherwise. -/
def rowsCall {parameters : Ctx} {callee : Code parameters grade ty} (emitted : Result ops callee)
    (arguments : Assignment context parameters) : Result ops (callee.call arguments) :=
  match FirstOrderContext.decide? parameters, emitted with
  | some order, .ok table =>
      if tyTotal : ty.total = true then
        match argumentsPure? parameters arguments.substitution with
        | isTrue pure =>
            .ok ⟨_, emits_call ops order.down tyTotal arguments pure table.2⟩
        | isFalse _ => Partition.emitPartition ops (callee.call arguments)
      else Partition.emitPartition ops (callee.call arguments)
  | _, _ => Partition.emitPartition ops (callee.call arguments)

scoped instance {parameters : Ctx} {callee : Code parameters grade ty}
    {arguments : Assignment context parameters} [emitted : Emitted ops callee] :
    Emitted ops (callee.call arguments) :=
  ⟨rowsCall ops emitted.result arguments⟩

scoped instance (priority := high) {parameters : Ctx} {callee : Code parameters grade ty}
    {substitution : Substitution parameters context} [emitted : Emitted ops callee] :
    Emitted ops (callee.subst substitution) :=
  ⟨rowsCall ops emitted.result (.base substitution)⟩

scoped instance {parameters : Ctx} {callee : Code parameters grade ty}
    {contextMap : Renaming parameters context} [emitted : Emitted ops callee] :
    Emitted ops (callee.rename contextMap) :=
  Emitted.restated ops (Phrase.subst_ofRenaming callee contextMap).symm
    ⟨rowsCall ops emitted.result (.base (Substitution.ofRenaming contextMap))⟩

end RePPL.Inference.Exact.Enumerate.Call
