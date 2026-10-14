import RePPL.Choir.Law.Loop
import RePPL.Ch.HigherOrder.RecurKernel
import RePPL.Ch.HigherOrder.RecurLaw
import Trust.Claim

/-! A guarded loop's budgeted law and its least law.

`accepted law count` is the law a loop's module computes at `count` attempts
(`withinLaw_loop_retry`). At an attempt's own law it is the `count`-th
approximant, from the empty law, of the positive reading of the loop's body,
whatever law the binder's position holds (`accepted_unroll`). It rises with the
count (`accepted_below`) and with the attempt law (`accepted_mono`), for any
s-finite attempt law, and at an attempt's own law its supremum on each
measurable set is the loop's least law (`least_loop_apply`). So a loop has a
meaning exactly when its attempt has one, the binder's position can be held,
and the accepted mass rises to one at every environment
(`interpretable_loop_iff`). The loop's law is then that limit
(`interpret_loop_apply`).

The limit is for repeated attempts from one fixed attempt law. A lowered,
loop-free attempt composes exactly that law (`moduleLaw_loop`). A module whose
attempt holds another loop reads an attempt law that depends on the budget too,
and only the directly nested loop's rise is proved here
(`accepted_nested_below`). Nothing here bounds the rate of convergence, makes
it uniform over inputs, or speaks of the native runtime.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.QuasiBorel

variable {context : Ctx} {ty : Ty}

/-- An attempt's law read as an s-finite law: the law a lowered attempt
composes. -/
noncomputable abbrev attemptLaw {attempt : Code context .prob (.sum .unit ty)}
    (interpretable : Interpretable attempt) :
    Hom (environment context) (laws .sfin (space (.sum .unit ty))) :=
  Hom.comp (Laws.embed .prob _) (interpret attempt interpretable)

/-- A law family on a recursion's environment, read with `slot` in the binder's
position. -/
noncomputable abbrev heldFamily (family : SFinite.FamilyHom (Recur.Outer context .prob ty) (space ty))
    (slot : (space (.thunk .prob ty)).Carrier) :
    Hom (environment context) (laws .sfin (space ty)) :=
  Hom.comp family (Space.pair (Hom.constant _ _ slot) (Hom.identity _))

/-! ### The reading of the loop's body -/

/-- The loop's body names its binder: the rejection branch forces it. -/
theorem loopBody_named (attempt : Code context .prob (.sum .unit ty)) :
    (Recur.Scope.root context .prob ty).omits (Code.loopBody attempt) = false :=
  Recur.Scope.omits_bind _ _ _ rfl

/-- The loop's body has its positive reading whenever its attempt is
interpretable: the attempt is its one independent child, and the rest is a
case split, a call and a return. -/
@[trust_claim] theorem loopReading {attempt : Code context .prob (.sum .unit ty)}
    (interpretable : Interpretable attempt) :
    (Recur.bodyReading (Code.loopBody attempt)).Dom := by
  show (Recur.child _ _ _ _).Dom
  unfold Recur.child
  rw [ite_eq_right (by rw [loopBody_named]; decide)]
  refine And.intro ?_ ?_
  · unfold Recur.child
    rw [ite_eq_left (Recur.Scope.omits_weaken attempt)]
    exact interpretable.rename _
  · exact And.intro rfl (And.intro trivial (And.intro rfl trivial))

/-- The loop's body after the attempt: retry on a rejection, return the payload
on an acceptance. -/
abbrev retrySplit (ty : Ty) : Code (.sum .unit ty :: Code.loopThunk ty :: context) .prob ty :=
  .sumCases (.var .head) (.force (.var (.tail (.tail .head)))) (.ret (.var .head))

/-- One step of the body's operator is one more attempt: the attempt's law,
then the held family on a rejection and the payload on an acceptance. -/
@[trust_claim] theorem loopBody_operator {attempt : Code context .prob (.sum .unit ty)}
    (interpretable : Interpretable attempt)
    (reading : (Recur.bodyReading (Code.loopBody attempt)).Dom)
    (family : SFinite.FamilyHom (Recur.Outer context .prob ty) (space ty))
    (slot : (space (.thunk .prob ty)).Carrier) (point : (environment context).Carrier) :
    ((Recur.bodyReading (Code.loopBody attempt)).get reading).operator family (slot, point) =
      Laws.bindContext .sfin (attemptLaw interpretable) (retryKernel (heldFamily family slot))
        point := by
  obtain ⟨opened, openedEqual⟩ := Recur.child_opened (Recur.Scope.root context .prob ty)
    (Code.loopBody attempt) _ _ (loopBody_named attempt) reading
  obtain ⟨own, ownEqual⟩ := Recur.child_omitted (Recur.Scope.root context .prob ty)
    (attempt.weaken (Code.loopThunk ty)) _ _ (Recur.Scope.omits_weaken attempt) (And.left opened)
  obtain ⟨split, splitEqual⟩ := Recur.child_opened
    ((Recur.Scope.root context .prob ty).cons (.sum .unit ty)) (retrySplit ty) _ _ rfl
    (And.right opened)
  have body : (Recur.bodyReading (Code.loopBody attempt)).get reading =
      Recur.bind (Recur.leaf (childGrade := .prob) (result := .sum .unit ty)
          (interpret (attempt.weaken (Code.loopThunk ty)) own))
        ((recurRead (retrySplit ty)
          ((Recur.Scope.root context .prob ty).cons (.sum .unit ty))).get split) := by
    rw [openedEqual]
    show Recur.bind (Denotation.get _ (And.left opened)) (Denotation.get _ (And.right opened)) = _
    rw [ownEqual, splitEqual]
    rfl
  rw [body, Recur.bind_operator, Recur.leaf_operator, Laws.bindContext_apply]
  refine congr (congrArg SFinite.bind ?_) ?_
  · exact congrArg (Laws.embed .prob _)
      (interpret_rename_at attempt interpretable (Renaming.weaken _) own (slot, point) point
        fun _ => rfl)
  · apply Hom.ext
    intro outcome
    cases outcome with
    | inl blank =>
        rfl
    | inr value =>
        show ((recurRead (retrySplit ty) _).get split).operator family
          (Sum.inr value, (slot, point)) = _
        obtain ⟨payload, payloadEqual⟩ := Recur.child_omitted
          (((Recur.Scope.root context .prob ty).cons (.sum .unit ty)).cons ty)
          (.ret (.var .head) : Code (ty :: .sum .unit ty :: Code.loopThunk ty :: context) .prob ty)
          _ _ rfl (And.right (And.right (And.right split)))
        show (Recur.cases _ _ (Denotation.get _ (And.right (And.right (And.right split))))).operator
          family (Sum.inr value, (slot, point)) = _
        rw [Recur.cases_operator, payloadEqual]
        exact Laws.embed_unit .prob value

/-! ### The approximants -/

/-- At an attempt's own law, the accepted part of `count` attempts is the
`count`-th approximant of the body's reading from the empty law, read with any
law in the binder's position. -/
theorem accepted_held {attempt : Code context .prob (.sum .unit ty)}
    (interpretable : Interpretable attempt) (slot : (space (.thunk .prob ty)).Carrier) :
    (count : Nat) → accepted (attemptLaw interpretable) count =
      heldFamily (SFinite.unroll ((Recur.bodyReading (Code.loopBody attempt)).get
        (loopReading interpretable)) count) slot
  | 0 => Hom.ext fun _ => rfl
  | count + 1 => by
      apply Hom.ext
      intro point
      show Laws.bindContext .sfin (attemptLaw interpretable)
        (retryKernel (accepted (attemptLaw interpretable) count)) point = _
      rw [accepted_held interpretable slot count]
      exact (loopBody_operator interpretable (loopReading interpretable) _ slot point).symm

/-- A loop's budgeted law at `count` attempts is the `count`-th Kleene
approximant of its least law: the body's operator applied `count` times to the
empty law, at every law held in the binder's position. -/
@[trust_claim] theorem accepted_unroll {attempt : Code context .prob (.sum .unit ty)}
    (interpretable : Interpretable attempt) (count : Nat)
    (slot : (space (.thunk .prob ty)).Carrier) (point : (environment context).Carrier) :
    accepted (attemptLaw interpretable) count point =
      SFinite.unroll ((Recur.bodyReading (Code.loopBody attempt)).get
        (loopReading interpretable)) count (slot, point) :=
  congrArg (fun family : Hom (environment context) (laws .sfin (space ty)) => family point)
    (accepted_held interpretable slot count)

/-- One more attempt never loses mass, for any s-finite attempt law. -/
@[trust_claim] theorem accepted_below
    (law : Hom (environment context) (laws .sfin (space (.sum .unit ty)))) :
    (count : Nat) → SFinite.Below (accepted law count) (accepted law (count + 1))
  | 0 => SFinite.zeroFamily_below _
  | count + 1 => fun point set measurable => by
      show Real.ENNReal.le
        ((Laws.bindContext .sfin law (retryKernel (accepted law count)) point).val set)
        ((Laws.bindContext .sfin law (retryKernel (accepted law (count + 1))) point).val set)
      rw [Laws.bindContext_apply, Laws.bindContext_apply]
      show Real.ENNReal.le ((SFinite.bind _ _).val set) ((SFinite.bind _ _).val set)
      rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ @measurable,
        Measure.Measure.bind_apply _ _ @measurable]
      apply Measure.lintegral_mono
      intro outcome
      cases outcome with
      | inl blank =>
          exact accepted_below law count point set @measurable
      | inr value =>
          exact Real.ENNReal.le_refl _

/-- A larger attempt law accepts more at every count. -/
@[trust_claim] theorem accepted_mono
    {first second : Hom (environment context) (laws .sfin (space (.sum .unit ty)))}
    (below : SFinite.Below first second) :
    (count : Nat) → SFinite.Below (accepted first count) (accepted second count)
  | 0 => SFinite.below_refl _
  | count + 1 => fun point set measurable => by
      show Real.ENNReal.le
        ((Laws.bindContext .sfin first (retryKernel (accepted first count)) point).val set)
        ((Laws.bindContext .sfin second (retryKernel (accepted second count)) point).val set)
      rw [Laws.bindContext_apply, Laws.bindContext_apply]
      show Real.ENNReal.le ((SFinite.bind _ _).val set) ((SFinite.bind _ _).val set)
      rw [SFinite.bind_val, SFinite.bind_val, Measure.Measure.bind_apply _ _ @measurable,
        Measure.Measure.bind_apply _ _ @measurable]
      refine Real.ENNReal.le_trans (Measure.lintegral_mono _ fun outcome => ?_)
        (Measure.lintegral_mono_measure _ _ _ fun outcomes outcomesMeasurable =>
          below point outcomes @outcomesMeasurable)
      cases outcome with
      | inl blank =>
          exact accepted_mono below count point set @measurable
      | inr value =>
          exact Real.ENNReal.le_refl _

/-- A loop whose attempt is itself a loop composes `accepted (accepted inner
count) count`, and that law rises with the count as well. -/
@[trust_claim] theorem accepted_nested_below
    (inner : Hom (environment context) (laws .sfin (space (.sum .unit (.sum .unit ty)))))
    (count : Nat) :
    SFinite.Below (accepted (accepted inner count) count)
      (accepted (accepted inner (count + 1)) (count + 1)) :=
  SFinite.below_trans (accepted_mono (accepted_below inner count) count) (accepted_below _ count)

/-! ### The limit -/

/-- On each measurable set the loop's least law is the supremum of its budgeted
laws. -/
@[trust_claim] theorem least_loop_apply {attempt : Code context .prob (.sum .unit ty)}
    (interpretable : Interpretable attempt) (holds : Recur.Holds .prob ty context)
    (point : (environment context).Carrier) {set : Measure.Set (space ty).Carrier}
    (measurable : (space ty).toMeasurable.Measurable set) :
    (Recur.least ((Recur.bodyReading (Code.loopBody attempt)).get (loopReading interpretable))
        holds point).val set =
      Real.ENNReal.iSup fun count => (accepted (attemptLaw interpretable) count point).val set :=
  (SFinite.least_apply _ _ @measurable).trans
    (congrArg Real.ENNReal.iSup (funext fun count =>
      congrArg (fun law : SFinite.Law (space ty) => law.val set)
        (accepted_unroll interpretable count (Recur.holder .prob ty context holds point)
          point).symm))

/-- An interpretable loop's attempt is interpretable. The attempt is the body's
independent child, weakened past the binder, and instantiating the binder with
the loop itself recovers it. -/
@[trust_claim] theorem Interpretable.loop_attempt {attempt : Code context .prob (.sum .unit ty)}
    (loop : Interpretable (Code.loop attempt)) : Interpretable attempt := by
  obtain ⟨opened, _⟩ := Recur.child_opened (Recur.Scope.root context .prob ty)
    (Code.loopBody attempt) _ _ (loopBody_named attempt) (And.left loop)
  obtain ⟨weakened, _⟩ := Recur.child_omitted (Recur.Scope.root context .prob ty)
    (attempt.weaken (Code.loopThunk ty)) _ _ (Recur.Scope.omits_weaken attempt) (And.left opened)
  have instantiated : Interpretable
      ((attempt.weaken (Code.loopThunk ty)).instantiate (Val.thunk (Code.loop attempt))) :=
    Interpretable.subst weakened _
      (SubstitutionInterpretable.single (value := Val.thunk (Code.loop attempt)) loop)
  rw [Phrase.subst_single_rename] at instantiated
  exact instantiated

/-- A guarded loop has a meaning exactly when its attempt has one, the binder's
position can be held, and the chance of accepting within `count` attempts rises
to one at every environment. -/
@[trust_claim] theorem interpretable_loop_iff {attempt : Code context .prob (.sum .unit ty)} :
    Interpretable (Code.loop attempt) ↔
      ∃ interpretable : Interpretable attempt, Recur.Holds .prob ty context ∧
        ∀ point, Real.ENNReal.iSup (fun count =>
          (accepted (attemptLaw interpretable) count point).val Measure.Set.univ) =
            Real.ENNReal.one := by
  constructor
  · intro loop
    refine ⟨Interpretable.loop_attempt loop, And.left (And.right loop), fun point => ?_⟩
    have ready := And.right (And.right loop) (And.left loop) (And.left (And.right loop)) point
    rw [← least_loop_apply (Interpretable.loop_attempt loop) (And.left (And.right loop)) point
      (space ty).toMeasurable.univ]
    exact ready.univ_eq_one
  · intro ⟨interpretable, holds, mass⟩
    exact Interpretable.recur (loopReading interpretable)
      (fun point => Recur.holder .prob ty context holds point) fun _ point =>
        (congrArg Real.ENNReal.iSup (funext fun count =>
          congrArg (fun law : SFinite.Law (space ty) => law.val Measure.Set.univ)
            (accepted_unroll interpretable count _ point))).symm.trans (mass point)

/-- An interpretable loop's law is, on each measurable set, the supremum of its
budgeted laws. -/
@[trust_claim] theorem interpret_loop_apply {attempt : Code context .prob (.sum .unit ty)}
    (loop : Interpretable (Code.loop attempt)) (point : (environment context).Carrier)
    {set : Measure.Set (space ty).Carrier} (measurable : (space ty).toMeasurable.Measurable set) :
    (Laws.embed .prob (space ty) (interpret (Code.loop attempt) loop point)).val set =
      Real.ENNReal.iSup fun count =>
        (accepted (attemptLaw (Interpretable.loop_attempt loop)) count point).val set :=
  (interpret_recur_apply (Code.loopBody attempt) loop (interpret (Code.loop attempt) loop point)
      point @measurable).trans
    (congrArg Real.ENNReal.iSup (funext fun count =>
      congrArg (fun law : SFinite.Law (space ty) => law.val set)
        (accepted_unroll (Interpretable.loop_attempt loop) count _ point).symm))

/-! ### The module -/

/-- A closed loop around a lowered, loop-free attempt lowers at every budget,
and its module's law is the accepted part of that many attempts of the
attempt's own law, so the theorems above describe it. -/
@[trust_claim] theorem moduleLaw_loop {attempt : Code [] .prob (.sum .unit ty)}
    (lowered : attempt.lowered = true) (interpretable : Interpretable attempt)
    (total : ty.total = true) (budget : Nat) :
    lowerWithin budget (Code.loop attempt) = some (moduleOf budget (Code.loop attempt)) ∧
      Module.law ty (moduleOf budget (Code.loop attempt)) =
        some (accepted (attemptLaw interpretable) budget) := by
  have within := withinLaw_loop_retry (budget := budget) lowered interpretable total
  rw [← accepted_retry attempt interpretable budget] at within
  exact lowerWithin_law within

end RePPL.Choir.Law
