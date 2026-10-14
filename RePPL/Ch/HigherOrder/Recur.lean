import RePPL.Ch.HigherOrder.Monad
import RePPL.Ch.HigherOrder.Operations
import RePPL.Ch.Finite.Rename
import Problib.QuasiBorel.SFinite.Iteration
import Problib.QuasiBorel.SFinite.Probability.Normalized
import Trust.Claim

set_option autoImplicit false

/-!
# The positive reading of a recursive body

`recur body` binds a thunk of its own grade and type, and the body may force
it. Its meaning is the least law the body's positive reading reaches from the
empty law, through Problib's represented fixed point (`SFinite.least`).

The reading comes from the body's syntax, not from the body's ordinary meaning.
At the probability grade the ordinary meaning cannot tell how often a body
calls itself: `bind (force self) (fun _ => ret 0)` and `ret 0` give the same
law for every probability law of `self`, but the first has the empty law as
its least fixed point (each unfolding passes on the mass of the call) and the
second has the Dirac law at `0`. So `denote` reads the body together with the
meanings of its independent children, in one structural recursion.

A scope records where the recursive binder sits in the context of a child,
the partial renaming that erases it, and the projection back to the
recursion's own environment, at which a recursive call reads the current
approximant. The reading of a child is a positive map from the approximant to
the child's law family:
- a child that never names the binder contributes its own law (`leaf`);
- forcing the binder reads the approximant (`call`);
- bind composes two readings, and both may call (`bind`);
- a case split whose scrutinee never names the binder selects a branch's
  reading (`cases`).
-/

namespace RePPL.Ch.HigherOrder.Recur

open Problib Problib.QuasiBorel

/-- The recursion's own environment: its thunk binder, then its context. -/
noncomputable abbrev Outer (context : Ctx) (grade : Grade) (ty : Ty) : Space SFinite.realSource :=
  environment (.thunk grade ty :: context)

/-- The reading of a child in context `current` with result `result`: a
positive map from law families on the recursion's environment to law families
on the child's. -/
abbrev Map (context : Ctx) (grade : Grade) (ty : Ty) (current : Ctx) (result : Ty) :=
  SFinite.PositiveMap (Outer context grade ty) (space ty) (environment current) (space result)

/-- The recursive binder's place in a context under the body's binders: the
context with that binder erased, the partial renaming that erases it and the
renaming that puts the rest back, and the projection to the recursion's own
environment. -/
@[trust_claim] structure Scope (context : Ctx) (grade : Grade) (ty : Ty) (current : Ctx) where
  erased : Ctx
  drop : Finite.PartialRenaming current erased
  insert : Renaming erased current
  dropInsert : ∀ {value : Ty} (boundVar : Var erased value), drop (insert boundVar) = some boundVar
  insertDrop : ∀ {value : Ty} (boundVar : Var current value) (image : Var erased value),
    drop boundVar = some image → insert image = boundVar
  again : Var current (.thunk grade ty)
  dropAgain : drop again = none
  capture : Hom (environment current) (Outer context grade ty)

namespace Scope

variable {context : Ctx} {grade : Grade} {ty : Ty}

/-- The body's own context: the binder is the head, and the projection is the
identity. -/
@[implicit_reducible, trust_claim] noncomputable def root (context : Ctx) (grade : Grade) (ty : Ty) :
    Scope context grade ty (.thunk grade ty :: context) where
  erased := context
  drop := fun {_} boundVar => match boundVar with
    | .head => none
    | .tail outer => some outer
  insert := Renaming.weaken _
  dropInsert := fun _ => rfl
  insertDrop := by
    intro value boundVar image found
    cases boundVar with
    | head => cases found
    | tail outer =>
        cases found
        rfl
  again := .head
  dropAgain := rfl
  capture := Hom.identity _

/-- Under one more binder. -/
@[implicit_reducible, trust_claim] noncomputable def cons {current : Ctx}
    (scope : Scope context grade ty current) (first : Ty) :
    Scope context grade ty (first :: current) where
  erased := first :: scope.erased
  drop := Finite.PartialRenaming.lift scope.drop
  insert := Renaming.lift scope.insert
  dropInsert := by
    intro value boundVar
    cases boundVar with
    | head => rfl
    | tail outer =>
        change Var.tail <$> scope.drop (scope.insert outer) = some (.tail outer)
        rw [scope.dropInsert outer]
        rfl
  insertDrop := by
    intro value boundVar image found
    cases boundVar with
    | head =>
        cases found
        rfl
    | tail outer =>
        change Var.tail <$> scope.drop outer = some image at found
        cases foundValue : scope.drop outer with
        | none => simp [foundValue] at found
        | some previous =>
            simp only [foundValue] at found
            cases found
            exact congrArg Var.tail (scope.insertDrop outer previous foundValue)
  again := .tail scope.again
  dropAgain := by
    change Var.tail <$> scope.drop scope.again = none
    rw [scope.dropAgain]
    rfl
  capture := Hom.comp scope.capture (Space.second _ _)

/-- Whether a phrase never names the recursive binder. -/
@[trust_claim] def omits {current : Ctx} {judgment : Judgment}
    (scope : Scope context grade ty current) (phrase : Phrase current judgment) : Bool :=
  (Finite.renameOption phrase scope.drop).isSome

end Scope

variable {context : Ctx} {grade : Grade} {ty : Ty} {current : Ctx}

/-- An independent child contributes its law at depth zero. -/
@[trust_claim] noncomputable def leaf {childGrade : Grade} {result : Ty}
    (meaning : Hom (environment current) (laws childGrade (space result))) :
    Map context grade ty current result :=
  SFinite.PositiveMap.constant _ _ (Hom.comp (Laws.embed childGrade _) meaning)

/-- Forcing the recursive binder reads the approximant at the captured
environment. -/
@[trust_claim] noncomputable def call (scope : Scope context grade ty current) :
    Map context grade ty current ty :=
  SFinite.PositiveMap.call scope.capture

/-- Bind in context. The body reads the source's result at the head of its
environment, as `Laws.sequence` does. -/
@[trust_claim] noncomputable def bind {first result : Ty}
    (source : Map context grade ty current first)
    (body : Map context grade ty (first :: current) result) :
    Map context grade ty current result :=
  source.bindContext (body.precomp (Space.swap _ _))

/-- Case split on an independent scrutinee: each environment goes to the branch
its scrutinee selects. -/
@[trust_claim] noncomputable def cases {left right result : Ty}
    (scrutinee : Hom (environment current) (space (.sum left right)))
    (first : Map context grade ty (left :: current) result)
    (second : Map context grade ty (right :: current) result) :
    Map context grade ty current result :=
  (first.copair second).precomp (sumCases scrutinee (Space.inl _ _) (Space.inr _ _))

/-- Whether the recursive binder's position can hold a law of its grade at
every environment. An s-finite slot holds the empty law. A probability slot
needs an inhabited result type, or no environment at all. A probability
meaning has mass one at each environment, so it already implies this. -/
@[trust_claim] def Holds : Grade → Ty → Ctx → Prop
  | .sfin, _, _ => True
  | .prob, ty, context =>
      Nonempty (space ty).Carrier ∨ ((environment context).Carrier → False)

/-- No environment, so any target. -/
noncomputable def absurd {domain codomain : Space SFinite.realSource}
    (empty : domain.Carrier → False) : Hom domain codomain where
  toFun := fun point => (empty point).elim
  map_random := fun {random} _ => (empty (random Problib.Real.Construction.Dedekind.zero)).elim

open Classical in
/-- The law held in the recursive binder's position while independent children
are read. They never name that binder, and a call reads the approximant, so
the held law is a placeholder. -/
@[trust_claim] noncomputable def holder :
    (grade : Grade) → (ty : Ty) → (context : Ctx) → Holds grade ty context →
      Hom (environment context) (laws grade (space ty))
  | .sfin, ty, _, _ => Hom.constant _ _ (SFinite.zero (space ty))
  | .prob, ty, _, holds =>
      if inhabited : Nonempty (space ty).Carrier then
        Hom.constant _ _ (Probability.unit _ (Classical.choice inhabited))
      else absurd (holds.resolve_left inhabited)

/-- Every holder gives the same law wherever two of them are read. -/
@[trust_claim] theorem holder_congr {first second : Ctx}
    (firstHolds : Holds grade ty first) (secondHolds : Holds grade ty second)
    (firstPoint : (environment first).Carrier) (secondPoint : (environment second).Carrier) :
    holder grade ty first firstHolds firstPoint = holder grade ty second secondHolds secondPoint := by
  cases grade with
  | sfin => rfl
  | prob =>
      by_cases inhabited : Nonempty (space ty).Carrier
      · simp only [holder, inhabited, dite_true]
        rfl
      · exact ((firstHolds.resolve_left inhabited) firstPoint).elim

/-- The least law at each environment of the context, read with the binder's
position held. -/
@[trust_claim] noncomputable def least
    (reading : Map context grade ty (.thunk grade ty :: context) ty)
    (holds : Holds grade ty context) : SFinite.FamilyHom (environment context) (space ty) :=
  Hom.comp (SFinite.least reading) (Space.pair (holder grade ty context holds) (Hom.identity _))

/-- A probability recursion has mass one at every environment. -/
@[trust_claim] def Ready : (grade : Grade) →
    Map context grade ty (.thunk grade ty :: context) ty → Holds grade ty context → Prop
  | .sfin, _, _ => True
  | .prob, reading, holds => ∀ point, Measure.Measure.IsProbability (least reading holds point).val

/-- The law of a recursion at its grade: the least law itself, or at the
probability grade the same law as a probability law. -/
@[trust_claim] noncomputable def law : (grade : Grade) →
    (reading : Map context grade ty (.thunk grade ty :: context) ty) →
    (holds : Holds grade ty context) → Ready grade reading holds →
      Hom (environment context) (laws grade (space ty))
  | .sfin, reading, holds, _ => least reading holds
  | .prob, reading, holds, ready =>
      Hom.comp (SFinite.Normalized.toProbabilityHom _)
        ((least reading holds).subtypeLift _ ready)

/-- Read as an s-finite law, the recursion's law is the least law. -/
@[trust_claim] theorem embed_law (reading : Map context grade ty (.thunk grade ty :: context) ty)
    (holds : Holds grade ty context) (ready : Ready grade reading holds) :
    Hom.comp (Laws.embed grade _) (law grade reading holds ready) = least reading holds := by
  cases grade with
  | sfin => rfl
  | prob =>
      apply Hom.ext
      intro point
      exact congrArg Subtype.val (SFinite.Normalized.ofProbability_toProbability
        ⟨least reading holds point, ready point⟩)

/-- Two readings that agree at two points whenever their approximants do reach
the same least law there. -/
@[trust_claim] theorem least_congr_at {first second : Ctx}
    (firstReading : Map first grade ty (.thunk grade ty :: first) ty)
    (secondReading : Map second grade ty (.thunk grade ty :: second) ty)
    (firstPoint : (Outer first grade ty).Carrier) (secondPoint : (Outer second grade ty).Carrier)
    (agree : ∀ firstFamily secondFamily, firstFamily firstPoint = secondFamily secondPoint →
      firstReading.operator firstFamily firstPoint =
        secondReading.operator secondFamily secondPoint) :
    SFinite.least firstReading firstPoint = SFinite.least secondReading secondPoint := by
  have fuel : ∀ n, SFinite.unroll firstReading n firstPoint =
      SFinite.unroll secondReading n secondPoint := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact agree _ _ ih
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro set measurable
  rw [SFinite.least_apply firstReading firstPoint @measurable,
    SFinite.least_apply secondReading secondPoint @measurable]
  simp only [fuel]

end RePPL.Ch.HigherOrder.Recur
