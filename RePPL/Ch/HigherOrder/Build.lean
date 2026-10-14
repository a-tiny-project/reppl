import RePPL.Ch.HigherOrder.Values
import RePPL.Ch.Semantics.FirstOrderDecision
import RePPL.Refinement
import Trust.Claim

/-! Reflecting a Church phrase into the evidence that its law exists.

`Interpretable p` is the domain of `denote p`, and `denote` is one structural
recursion over the phrase, so the domain is a conjunction read off the text.
`Interpretable.build?` walks the same text and returns that domain as an
`Refinement`: the conjuncts the text decides are solved, and the conditions
`denote` adds of its own are left as the premise. There are three:

- `normalize` asks its body's law to be normalizable at every point;
- `mem` asks `MemoResult` when its key is not finite and its result is not first
  order;
- `recur` asks `Recur.Holds` of its binder's position and, at the probability
  grade, `Recur.Ready`, mass one at every point.

A recursion's body is read by `recurRead`, and `readPlan` walks it in the same
way: a force of the binder asks that it names the binder, a case split asks
that its scrutinee is independent, and a phrase `recurRead` gives no reading has
no plan. No value asks for measurability. The law is a morphism of
quasi-Borel spaces, so every value the text builds is already one.

The module reads `denote` alone. It names no kernel interpretation.
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

namespace Interpretable

/-- A condition `denote` adds that the fold leaves to its caller. It is its own
type, not `PLift`, so `derive` exposes exactly these premises and no other
plan's. -/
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

/-- A Boolean the text decides: solved when it holds, and no plan otherwise. -/
def decided (value : Bool) : Refinement.{0, 1} (value = true) :=
  if holds : value = true then .solved holds else .unsupported

/-- `MemoResult` decided where the key is finite or the result first order. -/
@[trust_claim] def memoPlan {key : Ty} (keyEvidence : Key key) (result : Ty) :
    Refinement.{0, 1} (MemoResult keyEvidence result) :=
  match finite : finiteKey? keyEvidence, Semantics.firstOrder? result with
  | some _, _ => .solved (by simp only [MemoResult, finite])
  | none, some ⟨evidence⟩ => .solved (MemoResult.firstOrder keyEvidence evidence)
  | none, none => lifted _

variable {context : Ctx} {grade : Grade} {ty : Ty}

/-- A child of a recursive body: its own domain when it never names the binder,
its reading's otherwise, as `Recur.child` chooses. -/
noncomputable def childPlan {current : Ctx} (scope : Recur.Scope context grade ty current)
    {childGrade : Grade} {result : Ty} (phrase : Phrase current (.code childGrade result))
    (own : Refinement.{0, 1} (Interpretable phrase))
    (opened : Refinement.{0, 1} (recurRead phrase scope).Dom) :
    Refinement.{0, 1} (Recur.child scope phrase (denote phrase) (recurRead phrase scope)).Dom :=
  if omitted : scope.omits phrase = true then
    own.map fun held => by simp only [Recur.child, omitted, ↓reduceIte]; exact held
  else
    opened.map fun held => by simp only [Recur.child, omitted]; exact held

/-- A force's reading: the forced value is the binder itself. -/
noncomputable def forcePlan {current : Ctx} (scope : Recur.Scope context grade ty current)
    {callGrade : Grade} {callTy : Ty} :
    (child : Phrase current (.val (.thunk callGrade callTy))) →
      Refinement.{0, 1} (Recur.force scope child).Dom
  | .var _ => lifted _
  | _ => .unsupported

/-- A recursion's domain from its body's reading: the reading, the binder's
position, and the reading's readiness at that position. -/
noncomputable def recurPlan (reading : Denotation (Recur.Map context grade ty
      (.thunk grade ty :: context) ty))
    (plan : Refinement.{0, 1} reading.Dom) : Refinement.{0, 1} (Recur.meaning reading).Dom :=
  (plan.andThen (Next := fun read =>
      (holds : Recur.Holds grade ty context) ×' Recur.Ready grade (reading.get read) holds)
    fun read => (lifted (Recur.Holds grade ty context)).andThen fun holds =>
      lifted (Recur.Ready grade (reading.get read) holds)).map
    fun held => ⟨held.1, held.2.1, fun _ _ => held.2.2⟩

/-- What the reading's walk delivers at each judgment: a plan for the reading's
domain at a computation, and nothing elsewhere. -/
def ReadMotive {current : Ctx} (scope : Recur.Scope context grade ty current) :
    {judgment : Judgment} → Phrase current judgment → Type 1
  | .code _ _, phrase => Refinement.{0, 1} (recurRead phrase scope).Dom
  | .val _, _ => PUnit
  | .args _, _ => PUnit

mutual

/-- The domain of a phrase's law, with the conditions `denote` adds left as the
premise. -/
@[trust_claim] noncomputable def build? : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Refinement.{0, 1} (Interpretable phrase)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .atom _ | _, _, .nat _ | _, _, .real _
  | _, _, .nnrat _ | _, _, .positive _ | _, _, .interval _ | _, _, .literal _ _
  | _, _, .nullary _ | _, _, .listNil | _, _, .argsNil => .solved trivial
  | _, _, .atomEq left right => both (build? left) (build? right)
  | _, _, .indexEq left right => both (build? left) (build? right)
  | _, _, .indexArith _ left right => both (build? left) (build? right)
  | _, _, .unary _ child => build? child
  | _, _, .binary _ left right => both (build? left) (build? right)
  | _, _, .pair left right => both (build? left) (build? right)
  | _, _, .projectFirst child => build? child
  | _, _, .projectSecond child => build? child
  | _, _, .inl child => build? child
  | _, _, .inr child => build? child
  | _, _, .valueSumCases scrutinee left right =>
      three (build? scrutinee) (build? left) (build? right)
  | _, _, .lam body => build? body
  | _, _, .app function argument => both (build? function) (build? argument)
  | _, _, .ite condition left right => three (build? condition) (build? left) (build? right)
  | _, _, .reduce _ _ child => build? child
  | _, _, .tabulate body => build? body
  | _, _, .tensorIndex tensor index => both (build? tensor) (build? index)
  | _, _, .listCons head tail => both (build? head) (build? tail)
  | _, _, .listView child => build? child
  | _, _, .listFold step initial values => three (build? step) (build? initial) (build? values)
  | _, _, .argsCons first rest => both (build? first) (build? rest)
  | _, _, .thunk body => build? body
  | _, _, .ret value => build? value
  | _, _, .realFn _ argument => build? argument
  | _, _, .prim _ arguments => build? arguments
  | _, _, .lift body => build? body
  | _, _, .bind source body => both (build? source) (build? body)
  | _, _, .score weight => build? weight
  | _, _, .normalize body =>
      ((build? body).andThen fun interpretable =>
          lifted (∀ point,
            Problib.Measure.Measure.IsNormalizable (interpret body interpretable point).val)).map
        fun held => ⟨held.1, fun _ => held.2⟩
  | _, _, .sumCases scrutinee left right => three (build? scrutinee) (build? left) (build? right)
  | _, _, .superpose _ body => build? body
  | _, _, .mem (result := result) key body => both (build? body) (memoPlan key result)
  | _, _, .vmap values body => both (build? values) (build? body)
  | _, _, .force child => build? child
  | _, _, .recur body =>
      recurPlan _ (childPlan (Recur.Scope.root _ _ _) body (build? body)
        (readPlan body (Recur.Scope.root _ _ _)))
termination_by structural _ _ phrase => phrase

/-- The domain of a recursive body's reading, walked as `recurRead` reads it. -/
@[trust_claim] noncomputable def readPlan : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    {current : Ctx} → {judgment : Judgment} →
    (phrase : Phrase current judgment) → (scope : Recur.Scope context grade ty current) →
      ReadMotive scope phrase
  | _, _, _, _, _, .force child, scope => forcePlan scope child
  | _, _, _, _, _, .bind source body, scope =>
      both (childPlan scope source (build? source) (readPlan source scope))
        (childPlan (scope.cons _) body (build? body) (readPlan body (scope.cons _)))
  | _, _, _, _, _, .sumCases scrutinee first second, scope =>
      both (decided (scope.omits scrutinee))
        (three (build? scrutinee)
          (childPlan (scope.cons _) first (build? first) (readPlan first (scope.cons _)))
          (childPlan (scope.cons _) second (build? second) (readPlan second (scope.cons _))))
  | _, _, _, _, .code _ _, _, _ => .unsupported
  | _, _, _, _, .val _, _, _ => ⟨⟩
  | _, _, _, _, .args _, _, _ => ⟨⟩
termination_by structural _ _ _ _ _ phrase => phrase

end

/-- The evidence a plan reconstructs once its premise is supplied. -/
@[trust_claim] theorem built {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (premise : (build? phrase).Premise) :
    Interpretable phrase :=
  (build? phrase).reconstruct premise

end Interpretable

end RePPL.Ch.HigherOrder
