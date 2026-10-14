import RePPL.Ch.HigherOrder.Renaming
import RePPL.Ch.Substitution
import Trust.Claim

set_option autoImplicit false

/-!
# A recursion's law does not read its held binder

A recursion's least law is read with a law held in the recursive binder's
position (`Recur.holder`). Nothing reads that law: an independent child never
names the binder, and a call reads the approximant at the captured
environment, not the binder. So the unrollings, and the least law, agree at
any two laws held there (`Recur.unroll_slot`, `Recur.least_slot`).

The public theorems about `recur` are stated at a law the caller holds there.
-/

namespace RePPL.Ch.HigherOrder

open Problib

/-- Put one more binder second in a context. -/
def Var.insertSecond {context : Ctx} {held skipped value : Ty} :
    Var (held :: context) value → Var (held :: skipped :: context) value
  | .head => .head
  | .tail outer => .tail (.tail outer)

/-- The renaming into a context with one more binder that sends `again` to the
new head and every other variable to its own place. -/
def Var.shiftAt : {context : Ctx} → {held : Ty} → Var context held → Renaming context (held :: context)
  | _, _, .head => fun boundVar => match boundVar with
    | .head => .head
    | .tail outer => .tail (.tail outer)
  | _, _, .tail again => fun boundVar => match boundVar with
    | .head => .tail .head
    | .tail outer => Var.insertSecond (Var.shiftAt again outer)

theorem Var.shiftAt_self {context : Ctx} {held : Ty} (again : Var context held) :
    Var.shiftAt again again = .head := by
  induction again with
  | head => rfl
  | tail again induction =>
      show Var.insertSecond (Var.shiftAt again again) = .head
      rw [induction] <;> rfl

theorem Var.shiftAt_other {context : Ctx} {held : Ty} (again : Var context held) :
    ∀ {value : Ty} (boundVar : Var context value),
      (⟨value, boundVar⟩ : Σ value, Var context value) ≠ ⟨held, again⟩ →
        Var.shiftAt again boundVar = .tail boundVar := by
  induction again with
  | head =>
      intro value boundVar different
      cases boundVar with
      | head => exact (different rfl).elim
      | tail outer => rfl
  | tail again induction =>
      intro value boundVar different
      cases boundVar with
      | head => rfl
      | tail outer =>
          show Var.insertSecond (Var.shiftAt again outer) = _
          rw [induction outer (fun same => different (by cases same; rfl))] <;> rfl

namespace Recur

variable {context : Ctx} {grade : Grade} {ty : Ty} {current : Ctx}

/-- Two environments of a scope that agree everywhere but the recursive
binder. -/
def Off (scope : Scope context grade ty current) (point other : (environment current).Carrier) :
    Prop :=
  ∀ {value : Ty} (boundVar : Var current value),
    (⟨value, boundVar⟩ : Σ value, Var current value) ≠ ⟨_, scope.again⟩ →
      lookup boundVar point = lookup boundVar other

theorem Off.cons {scope : Scope context grade ty current} {first : Ty}
    {point other : (environment current).Carrier} (off : Off scope point other)
    (head : (space first).Carrier) : Off (scope.cons first) (head, point) (head, other) := by
  intro value boundVar different
  cases boundVar with
  | head => rfl
  | tail outer => exact off outer (fun same => different (by cases same; rfl))

/-- A scope's erasing renaming never reaches the recursive binder. -/
theorem Scope.insert_ne (scope : Scope context grade ty current) {value : Ty}
    (boundVar : Var scope.erased value) :
    (⟨value, scope.insert boundVar⟩ : Σ value, Var current value) ≠ ⟨_, scope.again⟩ := by
  intro same
  injection same with sameType sameVar
  subst sameType
  have reached := scope.dropInsert boundVar
  rw [eq_of_heq sameVar, scope.dropAgain] at reached
  cases reached

private theorem interpret_eq_of_eq {source : Ctx} {judgment : Judgment}
    {first second : Phrase source judgment} (same : first = second)
    (firstInterpretable : Interpretable first) (secondInterpretable : Interpretable second) :
    interpret first firstInterpretable = interpret second secondInterpretable := by
  subst same
  rfl

/-- A phrase that never names the recursive binder has the same meaning at
two environments that agree off it. -/
@[trust_claim] theorem interpret_off (scope : Scope context grade ty current) {judgment : Judgment}
    (phrase : Phrase current judgment) (omitted : scope.omits phrase = true)
    (interpretable : Interpretable phrase) {point other : (environment current).Carrier}
    (off : Off scope point other) :
    interpret phrase interpretable point = interpret phrase interpretable other := by
  obtain ⟨erased, found⟩ := Option.isSome_iff_exists.mp omitted
  have shape := Finite.rename_of_renameOption phrase scope.drop scope.insert scope.insertDrop found
  have same : phrase.rename (Var.shiftAt scope.again) =
      phrase.rename (Renaming.weaken (.thunk grade ty)) := by
    rw [← shape, Phrase.rename_comp, Phrase.rename_comp]
    congr 1
    funext value boundVar
    exact Var.shiftAt_other scope.again _ (scope.insert_ne boundVar)
  let input : (environment (.thunk grade ty :: current)).Carrier :=
    (lookup scope.again point, other)
  refine (interpret_rename_at phrase interpretable (Var.shiftAt scope.again)
      (interpretable.rename _) input point ?_).symm.trans
    ((congrFun (congrArg QuasiBorel.Hom.toFun (interpret_eq_of_eq same
      (interpretable.rename _) (interpretable.rename _))) input).trans
    (interpret_rename_at phrase interpretable (Renaming.weaken _) (interpretable.rename _) input
      other fun _ => rfl))
  intro value boundVar
  by_cases reached : (⟨value, boundVar⟩ : Σ value, Var current value) = ⟨_, scope.again⟩
  · injection reached with sameType sameVar
    subst sameType
    cases eq_of_heq sameVar
    rw [Var.shiftAt_self]
    rfl
  · rw [Var.shiftAt_other scope.again boundVar reached]
    exact (off boundVar reached).symm

/-- A reading reads the held binder only through its approximant: at two
environments that agree off the binder, two approximants that agree at the
captured environments give the same law. -/
def SlotFree (scope : Scope context grade ty current) {result : Ty}
    (reading : Denotation (Map context grade ty current result)) : Prop :=
  ∀ (exists_ : reading.Dom) (first second : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (point other : (environment current).Carrier), Off scope point other →
      first (scope.capture point) = second (scope.capture other) →
        (reading.get exists_).operator first point = (reading.get exists_).operator second other

/-- What slot-freeness asks of a phrase: at code, its open reading at every
scope. -/
def SlotMotive : {current : Ctx} → {judgment : Judgment} → Phrase current judgment → Prop
  | current, .code _ _, phrase => ∀ (context : Ctx) (grade : Grade) (ty : Ty)
      (scope : Scope context grade ty current), SlotFree scope (recurRead phrase scope)
  | _, .val _, _ => True
  | _, .args _, _ => True

/-- A child reads the binder only through the approximant when its open
reading does. -/
theorem read_slotFree (scope : Scope context grade ty current) {childGrade : Grade} {result : Ty}
    (phrase : Phrase current (.code childGrade result))
    (opens : SlotFree scope (recurRead phrase scope)) : SlotFree scope (read scope phrase) := by
  intro exists_ first second point other off captured
  cases omitted : scope.omits phrase with
  | true =>
      obtain ⟨own, ownEqual⟩ := child_omitted scope phrase _ _ omitted exists_
      rw [ownEqual, leaf_operator, leaf_operator]
      exact congrArg (Laws.embed childGrade (space result))
        (interpret_off scope phrase omitted own off)
  | false =>
      obtain ⟨opened, openEqual⟩ := child_opened scope phrase _ _ omitted exists_
      rw [openEqual]
      exact opens opened first second point other off captured

theorem slot_motive {current : Ctx} {judgment : Judgment} (phrase : Phrase current judgment) :
    SlotMotive phrase := by
  induction phrase with
  | force child =>
      intro context grade ty scope exists_ first second point other off captured
      obtain ⟨boundVar, shape, same⟩ := force_dom scope exists_
      subst shape
      injection same with sameType sameVar
      cases Ty.thunk.inj sameType |>.1
      cases Ty.thunk.inj sameType |>.2
      cases eq_of_heq sameVar
      exact captured
  | bind source body sourceIH bodyIH =>
      intro context grade ty scope exists_ first second point other off captured
      change (Recur.bind ((read scope source).get exists_.1)
          ((read (scope.cons _) body).get exists_.2)).operator first point =
        (Recur.bind ((read scope source).get exists_.1)
          ((read (scope.cons _) body).get exists_.2)).operator second other
      rw [bind_operator, bind_operator]
      congr 1
      · exact read_slotFree scope source (sourceIH context grade ty scope) exists_.1 first second
          point other off captured
      · apply QuasiBorel.Hom.ext
        intro value
        exact read_slotFree (scope.cons _) body (bodyIH context grade ty (scope.cons _)) exists_.2
          first second (value, point) (value, other) (off.cons value) captured
  | sumCases scrutinee left right _ leftIH rightIH =>
      intro context grade ty scope exists_ first second point other off captured
      change (Recur.cases (interpret scrutinee exists_.2.1)
          ((read (scope.cons _) left).get exists_.2.2.1)
          ((read (scope.cons _) right).get exists_.2.2.2)).operator first point =
        (Recur.cases (interpret scrutinee exists_.2.1)
          ((read (scope.cons _) left).get exists_.2.2.1)
          ((read (scope.cons _) right).get exists_.2.2.2)).operator second other
      rw [cases_operator, cases_operator,
        interpret_off scope scrutinee exists_.1 exists_.2.1 off]
      cases interpret scrutinee exists_.2.1 other with
      | inl value =>
          exact read_slotFree (scope.cons _) left (leftIH context grade ty (scope.cons _))
            exists_.2.2.1 first second (value, point) (value, other) (off.cons value) captured
      | inr value =>
          exact read_slotFree (scope.cons _) right (rightIH context grade ty (scope.cons _))
            exists_.2.2.2 first second (value, point) (value, other) (off.cons value) captured
  | ret | realFn | prim | lift | score | normalize | superpose | mem | vmap | recur =>
      intro context grade ty scope exists_
      exact False.elim exists_
  | _ => trivial

/-- Two environments of the body that differ only in the held law agree off
the binder. -/
theorem off_root (slot slot' : (space (.thunk grade ty)).Carrier)
    (point : (environment context).Carrier) :
    Off (Scope.root context grade ty) (slot, point) (slot', point) := by
  intro value boundVar different
  cases boundVar with
  | head => exact (different rfl).elim
  | tail outer => rfl

/-- The zero-based unrollings of a recursion's reading do not read the held
law. -/
@[trust_claim] theorem unroll_slot {body : Phrase (.thunk grade ty :: context) (.code grade ty)}
    (reading : (bodyReading body).Dom) (count : Nat) (slot slot' : (space (.thunk grade ty)).Carrier)
    (point : (environment context).Carrier) :
    QuasiBorel.SFinite.unroll ((bodyReading body).get reading) count (slot, point) =
      QuasiBorel.SFinite.unroll ((bodyReading body).get reading) count (slot', point) := by
  induction count generalizing slot slot' with
  | zero => rfl
  | succ count induction =>
      exact read_slotFree (Scope.root context grade ty) body
        (slot_motive body context grade ty (Scope.root context grade ty)) reading _ _
        (slot, point) (slot', point) (off_root slot slot' point) (induction slot slot')

/-- Nor does the least law. -/
@[trust_claim] theorem least_slot {body : Phrase (.thunk grade ty :: context) (.code grade ty)}
    (reading : (bodyReading body).Dom) (slot slot' : (space (.thunk grade ty)).Carrier)
    (point : (environment context).Carrier) :
    QuasiBorel.SFinite.least ((bodyReading body).get reading) (slot, point) =
      QuasiBorel.SFinite.least ((bodyReading body).get reading) (slot', point) :=
  least_congr_at _ _ _ _ fun first second captured =>
    read_slotFree (Scope.root context grade ty) body
      (slot_motive body context grade ty (Scope.root context grade ty)) reading first second
      (slot, point) (slot', point) (off_root slot slot' point) captured

/-- A law held at every environment holds the binder's position: a
probability law presents a point of its type. -/
theorem holds_of_slot :
    (grade : Grade) → (slot : (environment context).Carrier → (space (.thunk grade ty)).Carrier) →
      Holds grade ty context
  | .sfin, _ => trivial
  | .prob, slot => by
      by_cases inhabited : Nonempty (environment context).Carrier
      · obtain ⟨point⟩ := inhabited
        exact Or.inl ⟨(slot point).presentation.random Real.Construction.Dedekind.zero⟩
      · exact Or.inr fun point => inhabited ⟨point⟩

end Recur

/-- `recur` is interpretable when its body has a positive reading and, at the
probability grade, the masses of the zero-based unfoldings reach one at every
environment. The unfoldings are read with a law the caller holds in the
binder's position; they do not depend on it (`Recur.unroll_slot`). The held
law is a function of the environment because at the probability grade it
must be a law of the result type, which need not exist: a recursion at an
uninhabited type is interpretable only where there are no environments, and
then no law is asked for. -/
@[trust_claim] theorem Interpretable.recur {context : Ctx} {grade : Grade} {ty : Ty}
    {body : Phrase (.thunk grade ty :: context) (.code grade ty)}
    (reading : (Recur.bodyReading body).Dom)
    (slot : (environment context).Carrier → (space (.thunk grade ty)).Carrier)
    (ready : grade = .prob → ∀ point,
      Real.ENNReal.iSup (fun n => (QuasiBorel.SFinite.unroll ((Recur.bodyReading body).get reading)
        n (slot point, point)).val Measure.Set.univ) = Real.ENNReal.one) :
    Interpretable (Phrase.recur body) := by
  refine And.intro reading (And.intro (Recur.holds_of_slot grade slot) (fun _ other => ?_))
  cases grade with
  | sfin => trivial
  | prob =>
      intro point
      change Measure.Measure.IsProbability
        (QuasiBorel.SFinite.least ((Recur.bodyReading body).get reading)
          (Recur.holder .prob ty context other point, point)).val
      rw [Recur.least_slot reading _ (slot point) point]
      exact (QuasiBorel.SFinite.least_probability_iff _ _).2 (ready rfl point)

/-- An interpretable recursion holds a law in its binder's position. -/
@[trust_claim] theorem Interpretable.recur_holds {context : Ctx} {grade : Grade} {ty : Ty}
    {body : Phrase (.thunk grade ty :: context) (.code grade ty)}
    (interpretable : Interpretable (Phrase.recur body)) : Recur.Holds grade ty context :=
  interpretable.2.1

/-- An interpretable recursion is ready at every reading of its body and every
law held in its binder's position. -/
@[trust_claim] theorem Interpretable.recur_ready {context : Ctx} {grade : Grade} {ty : Ty}
    {body : Phrase (.thunk grade ty :: context) (.code grade ty)}
    (interpretable : Interpretable (Phrase.recur body)) (reading : (Recur.bodyReading body).Dom)
    (holds : Recur.Holds grade ty context) :
    Recur.Ready grade ((Recur.bodyReading body).get reading) holds :=
  interpretable.2.2 reading holds

/-- On each measurable set, a recursion's law is the supremum of its
zero-based unfoldings, read with any law held in the binder's position. -/
@[trust_claim] theorem interpret_recur_apply {context : Ctx} {grade : Grade} {ty : Ty}
    (body : Phrase (.thunk grade ty :: context) (.code grade ty))
    (interpretable : Interpretable (Phrase.recur body)) (slot : (space (.thunk grade ty)).Carrier)
    (point : (environment context).Carrier)
    {set : Measure.Set (space ty).Carrier} (measurable : (space ty).toMeasurable.Measurable set) :
    (Laws.embed grade (space ty) (interpret (.recur body) interpretable point)).val set =
      Real.ENNReal.iSup (fun n => (QuasiBorel.SFinite.unroll
        ((Recur.bodyReading body).get (And.left interpretable)) n (slot, point)).val set) :=
  (congrArg (fun family : QuasiBorel.SFinite.FamilyHom (environment context) (space ty) =>
    (family point).val set) (interpret_recur_embed body interpretable)).trans
      ((congrArg (fun law : QuasiBorel.SFinite.Law (space ty) => law.val set)
        (Recur.least_slot (And.left interpretable) _ slot point)).trans
        (QuasiBorel.SFinite.least_apply _ _ @measurable))

/-- Every nonnegative test integrates to the supremum of its integrals against
the zero-based unfoldings, read with any law held in the binder's position. -/
@[trust_claim] theorem interpret_recur_lintegral {context : Ctx} {grade : Grade} {ty : Ty}
    (body : Phrase (.thunk grade ty :: context) (.code grade ty))
    (interpretable : Interpretable (Phrase.recur body)) (slot : (space (.thunk grade ty)).Carrier)
    (point : (environment context).Carrier) (test : (space ty).Carrier → Real.ENNReal) :
    Measure.lintegral (Laws.embed grade (space ty) (interpret (.recur body) interpretable point)).val test =
      Real.ENNReal.iSup (fun n => Measure.lintegral (QuasiBorel.SFinite.unroll
        ((Recur.bodyReading body).get (And.left interpretable)) n (slot, point)).val test) :=
  (congrArg (fun family : QuasiBorel.SFinite.FamilyHom (environment context) (space ty) =>
    Measure.lintegral (family point).val test) (interpret_recur_embed body interpretable)).trans
      ((congrArg (fun law : QuasiBorel.SFinite.Law (space ty) => Measure.lintegral law.val test)
        (Recur.least_slot (And.left interpretable) _ slot point)).trans
        (QuasiBorel.SFinite.least_lintegral _ _ test))

end RePPL.Ch.HigherOrder
