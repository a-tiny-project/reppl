import RePPL.Ag.Math
import RePPL.Ag.Normalization.Laws
import RePPL.Ch.Finite.Integral.Bind
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The evaluator as an Ag semantics, and the twelve mathematical premises it
meets.

Traces are Church types, and points, values and table rows are their carriers
over the term evaluator. An output measure is the evaluator's table itself, and
a joint is the evaluator's answer at the source: the table it computes is the
pushforward of the trace table. Every premise therefore names exactly the
table the evaluator computes for its construct.

A law is a table up to integration: two tables with one law integrate every
nonnegative weight to the same real. Normalization keeps every row while the
Bernoulli table at the threshold has two, so the two have one law and are two
tables, and `normalizedLaw` is stated at laws.
-/

set_option autoImplicit false

namespace RePPL.Ag

open RePPL.Ch
open Problib.Probability

/-! ### Values agree with pure evaluation -/

/-- A value, where it exists, is the pure evaluation at the same environment.
Code and argument judgments agree trivially. -/
def ValueAgrees {context : Ctx} :
    (judgment : Judgment) → ValueResult context judgment → JDen Finite.base context judgment →
      Prop
  | .val ty, value, denotation => ∀ environment (found : ty.denote Finite.base),
      value environment = some found → denotation environment = found
  | .code _ _, _, _ => True
  | .args _, _, _ => True

private theorem value_agrees {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (pure : Pure phrase) :
    ValueAgrees judgment (Phrase.value phrase) (phrase.eval Finite.base pure) := by
  induction phrase with
  | var | unit | bool | atom | nat | real | nnrat | positive | interval | literal | nullary
    | listNil =>
      intro environment found evaluates
      cases evaluates
      rfl
  | atomEq | indexEq | indexArith | lam | app | thunk | listFold =>
      intro environment found evaluates
      cases evaluates
  | listCons head tail headAgrees tailAgrees =>
      intro environment found evaluates
      change ((Phrase.value head environment).bind fun first =>
        (Phrase.value tail environment).map (List.cons first)) = some found at evaluates
      obtain ⟨first, headEvaluates, restEvaluates⟩ := Option.bind_eq_some_iff.mp evaluates
      obtain ⟨rest, tailEvaluates, rfl⟩ := Option.map_eq_some_iff.mp restEvaluates
      simp only [Phrase.eval]
      rw [headAgrees (Pure.left pure) environment first headEvaluates,
        tailAgrees (Pure.right pure) environment rest tailEvaluates]
  | listView values valuesAgree =>
      intro environment found evaluates
      obtain ⟨list, evaluated, rfl⟩ := Option.map_eq_some_iff.mp evaluates
      simp only [Phrase.eval]
      rw [valuesAgree pure environment list evaluated]
      cases list <;> rfl
  | unary op child childAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, answered⟩ := evaluates
      unfold unaryValue? at answered
      split at answered
      · cases answered
        simp only [Phrase.eval]
        rw [childAgrees pure environment value childEvaluates]
      · cases answered
  | binary op left right leftAgrees rightAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨leftValue, leftEvaluates, rightValue, rightEvaluates, answered⟩ := evaluates
      unfold binaryValue? at answered
      split at answered
      · cases answered
        simp only [Phrase.eval]
        rw [leftAgrees (Pure.left pure) environment leftValue leftEvaluates,
          rightAgrees (Pure.right pure) environment rightValue rightEvaluates]
      · cases answered
  | reduce op numeric tensor tensorAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, tensorEvaluates, answered⟩ := evaluates
      unfold reduceValue? at answered
      split at answered
      · cases answered
        simp only [Phrase.eval]
        rw [tensorAgrees pure environment value tensorEvaluates]
      · cases answered
  | @tabulate _ shape _ body bodyAgrees =>
      intro environment found evaluates
      refine funext fun index => ?_
      exact bodyAgrees pure (index, environment) (found index)
        (Shape.product_eq_some shape evaluates index)
  | tensorIndex tensor index tensorAgrees indexAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨table, tableEvaluates, position, positionEvaluates, ⟨⟩⟩ := evaluates
      simp only [Phrase.eval]
      rw [tensorAgrees (Pure.left pure) environment table tableEvaluates,
        indexAgrees (Pure.right pure) environment position positionEvaluates]
  | pair first second firstAgrees secondAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨leftValue, leftEvaluates, rightValue, rightEvaluates, ⟨⟩⟩ := evaluates
      exact Prod.ext (firstAgrees (Pure.left pure) environment leftValue leftEvaluates)
        (secondAgrees (Pure.right pure) environment rightValue rightEvaluates)
  | projectFirst child childAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, ⟨⟩⟩ := evaluates
      exact congrArg Prod.fst
        (childAgrees (Pure.right (Pure.right pure)) environment value childEvaluates)
  | projectSecond child childAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, ⟨⟩⟩ := evaluates
      exact congrArg Prod.snd
        (childAgrees (Pure.right (Pure.right pure)) environment value childEvaluates)
  | inl child childAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, ⟨⟩⟩ := evaluates
      exact congrArg Sum.inl
        (childAgrees (Pure.right (Pure.right pure)) environment value childEvaluates)
  | inr child childAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, ⟨⟩⟩ := evaluates
      exact congrArg Sum.inr
        (childAgrees (Pure.right (Pure.right pure)) environment value childEvaluates)
  | valueSumCases scrutinee first second scrutineeAgrees firstAgrees secondAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨selected, scrutineeEvaluates, branchEvaluates⟩ := evaluates
      have scrutineeEq := scrutineeAgrees (Pure.left pure) environment selected scrutineeEvaluates
      simp only [Phrase.eval]
      rw [scrutineeEq]
      cases selected with
      | inl value =>
          exact firstAgrees (Pure.left (Pure.right pure)) (value, environment) found
            branchEvaluates
      | inr value =>
          exact secondAgrees (Pure.right (Pure.right pure)) (value, environment) found
            branchEvaluates
  | ite condition first second conditionAgrees firstAgrees secondAgrees =>
      intro environment found evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨selected, conditionEvaluates, branchEvaluates⟩ := evaluates
      have conditionEq := conditionAgrees (Pure.left pure) environment selected conditionEvaluates
      simp only [Phrase.eval]
      rw [conditionEq]
      cases selected with
      | true =>
          exact firstAgrees (Pure.left (Pure.right pure)) environment found branchEvaluates
      | false =>
          exact secondAgrees (Pure.right (Pure.right pure)) environment found branchEvaluates
  | argsNil | argsCons | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose
  | mem | vmap | force | recur => trivial

/-- The value of a pure value is its pure evaluation. `Pure` is a hypothesis:
a variable of type `.sum (.thunk _ _) .bool` has a value and no `Pure`
evidence. -/
@[trust_claim] theorem Phrase.value_sound {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Pure value) (environment : Env Finite.base context) (found : ty.denote Finite.base)
    (evaluates : Phrase.value value environment = some found) :
    value.eval Finite.base pure environment = found :=
  value_agrees value pure environment found evaluates

/-! ### Values are accepted -/

/-- A list of values each full at every certificate is full at every list of
certificates. -/
private theorem fullList_of {α β : Type} {full : α → β → Bool} (fallback : β) :
    (values : List α) → (∀ value ∈ values, ∀ cert, full value cert = true) →
      (certs : List β) → Finite.Cert.fullList full fallback values certs = true
  | [], _, _ => rfl
  | value :: values, everywhere, certs => by
      simp only [Finite.Cert.fullList, everywhere value (List.Mem.head _),
        fullList_of fallback values (fun inner member => everywhere inner (List.Mem.tail _ member)),
        Bool.and_self]

/-- A value of a type that holds no function is full at every certificate. -/
@[trust_claim] theorem Cert.full_of_firstOrder : (ty : Ty) → Finite.functional ty = false →
    (value : ty.denote Finite.base) → (cert : Finite.Cert ty) →
      Finite.Cert.full ty value cert = true
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _ | .real, _, _, _
  | .nnreal, _, _, _ | .positive, _, _, _ | .unitInterval, _, _, _ | .index _, _, _, _
  | .thunk _ _, _, _, _ => rfl
  | .arrow _ _, firstOrder, _, _ => by cases firstOrder
  | .product left right, firstOrder, value, cert => by
      obtain ⟨leftFirstOrder, rightFirstOrder⟩ := Bool.or_eq_false_iff.mp firstOrder
      simp only [Finite.Cert.full, Cert.full_of_firstOrder left leftFirstOrder value.1 cert.1,
        Cert.full_of_firstOrder right rightFirstOrder value.2 cert.2, Bool.and_self]
  | .sum left right, firstOrder, value, cert => by
      obtain ⟨leftFirstOrder, rightFirstOrder⟩ := Bool.or_eq_false_iff.mp firstOrder
      cases value with
      | inl value =>
          simp only [Finite.Cert.full]
          exact Cert.full_of_firstOrder left leftFirstOrder value cert.1
      | inr value =>
          simp only [Finite.Cert.full]
          exact Cert.full_of_firstOrder right rightFirstOrder value cert.2
  | .tensor _ element, firstOrder, _, _ => by
      simp only [Finite.Cert.full, show Finite.functional element = false from firstOrder,
        Bool.not_false, Bool.true_or]
  | .list element, firstOrder, _, _ => by
      simp only [Finite.Cert.full, show Finite.functional element = false from firstOrder,
        Bool.not_false, Bool.true_or]

/-- What a phrase's check gives where its value exists: an answer at every
certificate of the environment. -/
def CheckAgrees {context : Ctx} :
    (judgment : Judgment) → ValueResult context judgment → Finite.JCheck context judgment →
      Prop
  | .val _, value, checked => ∀ environment found certs, value environment = some found →
      (checked environment certs).isSome = true
  | .code _ _, _, _ => True
  | .args _, _, _ => True

private theorem check_agrees {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (pure : Pure phrase) :
    CheckAgrees judgment (Phrase.value phrase) (Finite.check phrase pure) := by
  induction phrase with
  | var | unit | bool | atom | nat | real | nnrat | positive | interval | literal | nullary
    | listNil =>
      intro environment found certs _
      simp only [Finite.check, Option.isSome_some]
  | atomEq | indexEq | indexArith | lam | app | thunk | listFold =>
      intro environment found certs evaluates
      cases evaluates
  | listCons head tail headChecks tailChecks =>
      intro environment found certs evaluates
      change ((Phrase.value head environment).bind fun first =>
        (Phrase.value tail environment).map (List.cons first)) = some found at evaluates
      obtain ⟨first, headEvaluates, restEvaluates⟩ := Option.bind_eq_some_iff.mp evaluates
      obtain ⟨rest, tailEvaluates, rfl⟩ := Option.map_eq_some_iff.mp restEvaluates
      obtain ⟨headCert, headFound⟩ := Option.isSome_iff_exists.mp
        (headChecks (Pure.left pure) environment first certs headEvaluates)
      obtain ⟨tailCert, tailFound⟩ := Option.isSome_iff_exists.mp
        (tailChecks (Pure.right pure) environment rest certs tailEvaluates)
      simp only [Finite.check, headFound, tailFound, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.isSome_some]
  | listView values valuesChecks =>
      intro environment found certs evaluates
      obtain ⟨list, evaluated, rfl⟩ := Option.map_eq_some_iff.mp evaluates
      obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp
        (valuesChecks pure environment list certs evaluated)
      simp only [Finite.check, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.isSome_some]
  | unary op child childChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, answered⟩ := evaluates
      have decided : Finite.UnaryOp.decided op value = true := by
        cases found : Finite.UnaryOp.decided op value
        · simp only [unaryValue?, found] at answered
          cases answered
        · rfl
      obtain ⟨cert, childFound⟩ := Option.isSome_iff_exists.mp
        (childChecks pure environment value certs childEvaluates)
      simp only [Finite.check, childFound, Option.bind_eq_bind, Option.bind_some,
        Phrase.value_sound child pure environment value childEvaluates,
        decided, ite_true, Option.isSome_some]
  | binary op left right leftChecks rightChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨leftValue, leftEvaluates, rightValue, rightEvaluates, answered⟩ := evaluates
      have decided : Finite.BinaryOp.decided op leftValue rightValue = true := by
        unfold binaryValue? at answered
        split at answered
        · assumption
        · cases answered
      obtain ⟨leftCert, leftFound⟩ := Option.isSome_iff_exists.mp
        (leftChecks (Pure.left pure) environment leftValue certs leftEvaluates)
      obtain ⟨rightCert, rightFound⟩ := Option.isSome_iff_exists.mp
        (rightChecks (Pure.right pure) environment rightValue certs rightEvaluates)
      simp only [Finite.check, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some,
        Phrase.value_sound left (Pure.left pure) environment leftValue leftEvaluates,
        Phrase.value_sound right (Pure.right pure) environment rightValue rightEvaluates,
        decided, ite_true, Option.isSome_some]
  | reduce op numeric tensor tensorChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, tensorEvaluates, answered⟩ := evaluates
      have decided : Finite.reduceDecided op numeric value = true := by
        unfold reduceValue? at answered
        split at answered
        · assumption
        · cases answered
      obtain ⟨cert, tensorFound⟩ := Option.isSome_iff_exists.mp
        (tensorChecks pure environment value certs tensorEvaluates)
      simp only [Finite.check, tensorFound, Option.bind_eq_bind, Option.bind_some,
        Phrase.value_sound tensor pure environment value tensorEvaluates, decided, ite_true,
        Option.isSome_some]
  | @tabulate _ shape _ body bodyChecks =>
      intro environment found certs evaluates
      have all : ((Shape.enumerate shape).all fun index =>
          (Finite.check body pure (index, environment) ((), certs)).isSome) =
            true :=
        List.all_eq_true.mpr fun index _ =>
          bodyChecks pure (index, environment) (found index) ((), certs)
            (Shape.product_eq_some shape evaluates index)
      simp only [Finite.check, all, ↓reduceIte, Option.isSome_some]
  | tensorIndex tensor index tensorChecks indexChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨table, tableEvaluates, position, positionEvaluates, ⟨⟩⟩ := evaluates
      obtain ⟨tensorCert, tensorFound⟩ := Option.isSome_iff_exists.mp
        (tensorChecks (Pure.left pure) environment table certs tableEvaluates)
      obtain ⟨indexCert, indexFound⟩ := Option.isSome_iff_exists.mp
        (indexChecks (Pure.right pure) environment position certs positionEvaluates)
      simp only [Finite.check, tensorFound, indexFound, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.isSome_some]
  | pair first second firstChecks secondChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨leftValue, leftEvaluates, rightValue, rightEvaluates, ⟨⟩⟩ := evaluates
      obtain ⟨leftCert, leftFound⟩ := Option.isSome_iff_exists.mp
        (firstChecks (Pure.left pure) environment leftValue certs leftEvaluates)
      obtain ⟨rightCert, rightFound⟩ := Option.isSome_iff_exists.mp
        (secondChecks (Pure.right pure) environment rightValue certs rightEvaluates)
      simp only [Finite.check, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.isSome_some]
  | projectFirst child childChecks | projectSecond child childChecks | inl child childChecks
    | inr child childChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨value, childEvaluates, _⟩ := evaluates
      obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp
        (childChecks (Pure.right (Pure.right pure)) environment value certs childEvaluates)
      simp only [Finite.check, found, Option.map_some, Option.isSome_some]
  | valueSumCases scrutinee first second scrutineeChecks firstChecks secondChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨selected, scrutineeEvaluates, branchEvaluates⟩ := evaluates
      obtain ⟨cert, scrutineeFound⟩ := Option.isSome_iff_exists.mp
        (scrutineeChecks (Pure.left pure) environment selected certs scrutineeEvaluates)
      simp only [Finite.check, scrutineeFound, Option.bind_eq_bind, Option.bind_some]
      rw [Phrase.value_sound scrutinee (Pure.left pure) environment selected scrutineeEvaluates]
      cases selected with
      | inl value =>
          exact firstChecks (Pure.left (Pure.right pure)) (value, environment) found
            (cert.1, certs) branchEvaluates
      | inr value =>
          exact secondChecks (Pure.right (Pure.right pure)) (value, environment) found
            (cert.2, certs) branchEvaluates
  | ite condition first second conditionChecks firstChecks secondChecks =>
      intro environment found certs evaluates
      simp only [Phrase.value, Option.bind_eq_some_iff] at evaluates
      obtain ⟨selected, conditionEvaluates, branchEvaluates⟩ := evaluates
      obtain ⟨cert, conditionFound⟩ := Option.isSome_iff_exists.mp
        (conditionChecks (Pure.left pure) environment selected certs conditionEvaluates)
      simp only [Finite.check, conditionFound, Option.bind_eq_bind, Option.bind_some]
      rw [Phrase.value_sound condition (Pure.left pure) environment selected conditionEvaluates]
      cases selected with
      | true =>
          exact firstChecks (Pure.left (Pure.right pure)) environment found certs branchEvaluates
      | false =>
          exact secondChecks (Pure.right (Pure.right pure)) environment found certs
            branchEvaluates
  | argsNil | argsCons | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose
  | mem | vmap | force | recur => trivial

/-- A pure value with a value is accepted where its type holds no function: its
check follows the branches its value takes, and every certificate is full at a
type without a function. -/
@[trust_claim] theorem Phrase.value_accepted {context : Ctx} {ty : Ty} (value : context ⊢ ty)
    (pure : Pure value) (environment : Env Finite.base context) (found : ty.denote Finite.base)
    (evaluates : Phrase.value value environment = some found)
    (firstOrder : Finite.functional ty = false) :
    Finite.accepts value pure environment = true := by
  obtain ⟨cert, checked⟩ := Option.isSome_iff_exists.mp
    (check_agrees value pure environment found (Finite.EnvCert.trusted context) evaluates)
  exact Finite.accepts_of_full checked (Cert.full_of_firstOrder ty firstOrder _ cert)

/-- A runner's value is the pure evaluation, and the evaluator accepts it. -/
@[trust_claim] theorem ValRun.sound {context : Ctx} {ty : Ty} {value : context ⊢ ty} (run : ValRun value)
    (pure : Pure value) (environment : Env Finite.base context) :
    value.eval Finite.base pure environment = run.run environment ∧
      Finite.accepts value pure environment = true :=
  ⟨Phrase.value_sound value pure environment _ (run.evaluates environment),
    Phrase.value_accepted value pure environment _ (run.evaluates environment) run.firstOrder⟩

/-! ### The evaluator as an Ag semantics -/

/-- Two tables with one law: they integrate every nonnegative weight to the
same real. -/
def TableLaw.setoid (α : Type) : Setoid (Finite.Table α) where
  r left right := ∀ weight, (left.integral weight).val.denote = (right.integral weight).val.denote
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun same weight => (same weight).symm
      trans := fun first second weight => (first weight).trans (second weight) }

/-- A table's law. -/
abbrev TableLaw (α : Type) := Quotient (TableLaw.setoid α)

/-- Traces are Church types, an output measure is the evaluator's table, and a
joint is the evaluator's answer at the source. -/
def finiteSemantics : Semantics where
  Trace := Ty
  Point trace := trace.denote Finite.base
  TraceMeasure trace := Finite.Table (trace.denote Finite.base)
  Value ty := ty.denote Finite.base
  Measure ty := Finite.Table (ty.denote Finite.base)
  push _ _ traceMeasure returnMap := traceMeasure.map returnMap
  Joint _ _ _ source environment _ traceMeasure returnMap :=
    PLift (Finite.Out source environment (traceMeasure.map returnMap))
  table _ rows := rows
  Law ty := TableLaw (ty.denote Finite.base)
  law _ measure := Quotient.mk _ measure

section Evaluations

variable {context : Ctx} {grade : Grade} {ty : Ty} {source : Ch.Code context grade ty}
  {environment : Env Finite.base context}

private theorem map_id {α : Type} (table : Finite.Table α) : table.map (fun value => value) = table := by
  obtain ⟨rows⟩ := table
  simp [Finite.Table.map]

/-- The evaluator's table at a source is an evaluation to it. -/
def Eval.ofOut {table : Finite.Table (ty.denote Finite.base)}
    (out : Finite.Out source environment table) :
    Eval finiteSemantics source environment table where
  trace := ty
  traceMeasure := table
  returnMap := fun value => value
  joint := ⟨(map_id table).symm ▸ out⟩
  pushforward := map_id table

/-- An evaluation's target is the evaluator's table at the source. -/
@[trust_claim] theorem Eval.out {target : finiteSemantics.Measure ty}
    (evaluation : Eval finiteSemantics source environment target) :
    Finite.Out source environment target :=
  evaluation.pushforward ▸ evaluation.joint.down

end Evaluations

/-! ### The twelve premises -/

def finiteSemantics.finiteReturn (context : Ctx) (ty : Ty) (value : context ⊢ ty)
    (run : ValRun value) (pure : Pure value) (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.ret value) environment
      (finiteSemantics.table ty (Finite.Table.dirac (run.run environment))) := by
  have out := Finite.Out.ret value pure environment (run.sound pure environment).2
  rw [(run.sound pure environment).1] at out
  exact Eval.ofOut out

def finiteSemantics.finiteScore (context : Ctx) (value : context ⊢ ℝ≥0) (run : ValRun value)
    (pure : Pure value) (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.score value) environment
      (finiteSemantics.table (ty% Unit) ((Finite.Table.dirac ()).scale (run.run environment))) := by
  have out := Finite.Out.score value pure environment (run.sound pure environment).2
  rw [(run.sound pure environment).1] at out
  exact Eval.ofOut out

def finiteSemantics.finiteLift (context : Ctx) (ty : Ty) (source : context ⊢ Prob ty)
    (representation : TableRep finiteSemantics source) (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.lift source) environment
      (finiteSemantics.table ty (representation.table environment)) :=
  Eval.ofOut (Finite.Out.lift (representation.evaluation environment).out)

def finiteSemantics.finiteBind (context : Ctx) (first result : Ty) (left right : Grade)
    (source : Ch.Code context left first) (body : Ch.Code (first :: context) right result)
    (sourceRep : TableRep finiteSemantics source) (bodyRep : TableRep finiteSemantics body)
    (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.bind source body) environment
      (finiteSemantics.table result
        ((sourceRep.table environment).bind fun value => bodyRep.table (value, environment))) :=
  Eval.ofOut (Finite.Out.bind (sourceRep.evaluation environment).out
    fun value => (bodyRep.evaluation (value, environment)).out)

def finiteSemantics.finiteCases (context : Ctx) (left right result : Ty) (grade : Grade)
    (value : context ⊢ left ⊕ right) (onLeft : Ch.Code (left :: context) grade result)
    (onRight : Ch.Code (right :: context) grade result) (run : ValRun value) (pure : Pure value)
    (leftRep : TableRep finiteSemantics onLeft) (rightRep : TableRep finiteSemantics onRight)
    (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.sumCases value onLeft onRight) environment
      (finiteSemantics.table result
        (Sum.elim (fun value => leftRep.table (value, environment))
          (fun value => rightRep.table (value, environment)) (run.run environment))) := by
  have out := Finite.Out.sumCases (onLeft := onLeft) (onRight := onRight) pure
    (run.sound pure environment).2
    (fun value => (leftRep.evaluation (value, environment)).out)
    (fun value => (rightRep.evaluation (value, environment)).out)
  rw [(run.sound pure environment).1] at out
  exact Eval.ofOut out

def finiteSemantics.uniformThreshold (context : Ctx) (threshold : IntervalLiteral)
    (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.flip threshold) environment
      (finiteSemantics.table (ty% 𝔹) (bernoulli (Finite.base.intervalLiteral threshold))) := by
  rw [bernoulli_literal]
  exact Eval.ofOut (Finite.Out.uniform_threshold threshold environment)

def finiteSemantics.normalization (source : ⊢ Measure 𝔹)
    (representation : TableRep finiteSemantics source)
    (positive : PositiveMass (representation.table ())) :
    Eval finiteSemantics (Ch.Code.normalize source) ()
      (finiteSemantics.table (ty% 𝔹) (normalized (representation.table ()))) :=
  Eval.ofOut (Finite.Out.normalize (representation.evaluation ()).out positive.normalize?)

@[trust_claim] theorem finiteSemantics.normalizedLaw (table : Finite.Table Bool)
    (positive : PositiveMass table) :
    finiteSemantics.law (ty% 𝔹) (finiteSemantics.table (ty% 𝔹) (normalized table)) =
      finiteSemantics.law (ty% 𝔹) (finiteSemantics.table (ty% 𝔹) (bernoulli (tableThreshold table))) :=
  Quotient.sound fun weight => normalized_bernoulli table positive weight

@[trust_claim] theorem finiteSemantics.functionality (context : Ctx) (grade : Grade) (ty : Ty)
    (source : Ch.Code context grade ty) (environment : Env Finite.base context)
    (left right : finiteSemantics.Measure ty) (leftEval : Eval finiteSemantics source environment left)
    (rightEval : Eval finiteSemantics source environment right) : left = right :=
  Finite.Out.functional leftEval.out rightEval.out

def finiteSemantics.finiteBoolSuperpose (context : Ctx) (ty : Ty)
    (body : (context, 𝔹) ⊢ Measure ty) (representation : TableRep finiteSemantics body)
    (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.superpose .bool body) environment
      (finiteSemantics.table ty
        (representation.table (false, environment) + representation.table (true, environment))) :=
  Eval.ofOut (Finite.Out.superpose_bool (representation.evaluation (false, environment)).out
    (representation.evaluation (true, environment)).out)

def finiteSemantics.finiteSuperpose (context : Ctx) (index result : Ty)
    (countable : Countable index) (body : (context, index) ⊢ Measure result)
    (values : List (index.denote Finite.base)) (listed : Finite.enumerate countable = some values)
    (representation : TableRep finiteSemantics body) (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.superpose countable body) environment
      (finiteSemantics.table result
        (Finite.superposeTable (fun value => representation.table (value, environment)) values)) :=
  Eval.ofOut (Finite.Out.superpose_finite listed
    fun value _ => (representation.evaluation (value, environment)).out)

def finiteSemantics.finiteVmap (context : Ctx) (shape : Shape) (argument result : Ty)
    (grade : Grade) (values : context ⊢ argument^shape)
    (body : Ch.Code (argument :: context) grade result) (run : ValRun values) (pure : Pure values)
    (bodyRep : TableRep finiteSemantics body) (environment : Env Finite.base context) :
    Eval finiteSemantics (Ch.Code.vmap values body) environment
      (finiteSemantics.table (ty% result^shape)
        (Finite.productTable shape fun index =>
          bodyRep.table (run.run environment index, environment))) :=
  Eval.ofOut (Finite.Out.vmap (kernel := fun index =>
      bodyRep.table (run.run environment index, environment)) pure
    (run.sound pure environment).2 fun index => by
      rw [(run.sound pure environment).1]
      exact (bodyRep.evaluation (run.run environment index, environment)).out)

/-- The evaluator meets all twelve mathematical premises. -/
@[trust_claim] def finiteMathPremises : MathPremises finiteSemantics where
  finiteReturn := finiteSemantics.finiteReturn
  finiteScore := finiteSemantics.finiteScore
  finiteLift := finiteSemantics.finiteLift
  finiteBind := finiteSemantics.finiteBind
  finiteCases := finiteSemantics.finiteCases
  uniformThreshold := finiteSemantics.uniformThreshold
  normalization := finiteSemantics.normalization
  normalizedLaw := finiteSemantics.normalizedLaw
  functionality := finiteSemantics.functionality
  finiteBoolSuperpose := finiteSemantics.finiteBoolSuperpose
  finiteSuperpose := finiteSemantics.finiteSuperpose
  finiteVmap := finiteSemantics.finiteVmap

end RePPL.Ag
