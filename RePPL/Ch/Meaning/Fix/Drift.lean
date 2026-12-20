module
public meta import Lean.Meta.Tactic.Apply
import RePPL.Ch.Meaning.Safe.Tactic
public meta import Lean.Meta.Tactic.Replace

public import RePPL.Ch.Meaning.Fix.Generator
public import RePPL.Ch.Meaning.Fix.StateLoop
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

/-!
# Drift for state loops, read from the step

`StateLoop.stateLoop_safe_of_drift` makes a state loop safe given a potential `V`
over states and a rate `ε > 0` with `E_step[V⁺] + ε ≤ V(s)` at every state, where
`V⁺` is `V` at the next state and zero at a result. This module reads that
expectation from the step's syntax, as `Generator` reads a generator's rows.

A potential is read in ℕ (`Potential`), for instance from a Ch value over the
state (`Potential.ofVal`). The judgment `Expects potential step scale bound` says
the step has mass one at every environment and `scale` times its expected
continued potential there is at most `bound`, a natural number of the
environment. The rules are theorems, one per form:
- `next`, a lifted return to the next state, charges the potential there;
- `done`, a return of a result, charges nothing;
- `own`, a source of mass one whose value is the result, charges nothing;
- `bindReturn` and `bindLiftReturn`, a return bound into a body, charge the
  body at its value;
- `bindFlip`, a literal flip of `num / den` bound into a body, charges both
  sides over `den` times the scale;
- `cases`, a case split, charges the selected branch, over the product of the
  branches' scales.

The bound composes in ℕ. `stateLoop_safe` asks `bound + scale·ε ≤ scale·V(s)`
at every environment and state, in ℕ, where the case splits and the potential
read as arithmetic over the state.

The tactics run the rules: `drift_spine` evaluates the step along its syntax,
`drift_expects` applies the rules by the step's form and closes the side
conditions by `safe`, and `drift_decrease` splits the cases and closes each
leaf by `omega`.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Drift

open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Probability.Real.ENNReal (natural)

variable {context current : Syntax.Core.Ctx} {state ty : Syntax.Type.Ty}

/-- A potential over states read in ℕ, with its measurable weight. -/
@[trust_claim] structure Potential (state : Syntax.Type.Ty) where
  value : (Space.Types.space state).Carrier → Nat
  weight : Hom (Space.Types.space state) SFinite.weightSpace
  reads : ∀ current, weight current = natural (value current)

/-- A natural number read as an extended weight. -/
noncomputable def natWeight : Hom (Space.Types.space .nat) SFinite.weightSpace :=
  Hom.ofMeasurable (Measure.MeasurableMap.from_discrete _ natural)

/-- A Ch value over the state, read as a potential. -/
@[trust_claim] noncomputable def Potential.ofVal (potential : Syntax.Core.Val [state] .nat)
    (safe : Safe potential Measure.Set.univ) : Potential state where
  value current := Safe.Meaning.meaning potential safe (current, ())
  weight := Hom.comp natWeight
    (Hom.comp (Safe.Meaning.meaning potential safe)
      (Space.pair (Hom.identity _) (Hom.constant _ (Space.Types.environment []) ())))
  reads _ := rfl

/-- The expected continued potential of a law over the next state or a result. -/
@[trust_claim] noncomputable def expected (potential : Potential state)
    (law : SFinite.Law (Space.Types.space (.sum state ty))) : ENNReal :=
  Measure.lintegral law.val (SFinite.continuedPotential (Space.Types.space ty) potential.weight)

/-- The phrase is safe in every environment. Its law has mass one and the
expected potential on continuation, multiplied by `scale`, is at most `bound`.
-/
@[trust_claim] def Expects (potential : Potential state) {grade : Syntax.Type.Grade}
    (phrase : Syntax.Core.Phrase current (.code grade (.sum state ty))) (scale : Nat)
    (bound : (Space.Types.environment current).Carrier → Nat) : Prop :=
  Safe phrase Measure.Set.univ ∧
    ∀ (safe : Safe phrase Measure.Set.univ) point,
      Measure.Measure.IsProbability
          (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
            (Safe.Meaning.meaning phrase safe point)).val ∧
        ENNReal.le
          (ENNReal.mul (natural scale)
            (expected potential
              (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
                (Safe.Meaning.meaning phrase safe point))))
          (natural (bound point))

/-! ### Laws by form -/

private theorem continued_measurable (potential : Potential state) :
    Measure.ENNRealMeasurable (Space.Types.space (.sum state ty)).toMeasurable
      (SFinite.continuedPotential (Space.Types.space ty) potential.weight) :=
  SFinite.weight_measurable _

/-- A point mass at the next state expects the potential there. -/
private theorem expected_next (potential : Potential state) (next : (Space.Types.space state).Carrier) :
    expected (ty := ty) potential (SFinite.pure _ (Sum.inl next)) = natural (potential.value next) := by
  exact (Measure.lintegral_dirac _ _ (continued_measurable potential)).trans (potential.reads next)

/-- A point mass at a result expects nothing. -/
private theorem expected_done (potential : Potential state) (done : (Space.Types.space ty).Carrier) :
    expected potential (SFinite.pure _ (Sum.inr done)) = ENNReal.zero := by
  exact Measure.lintegral_dirac _ _ (continued_measurable potential)

/-- A bound law's expectation integrates its fibers' expectations. -/
private theorem expected_bind {domain : QuasiBorel.Space SFinite.realSource}
    (potential : Potential state) (law : SFinite.Law domain)
    (kernel : Hom domain (SFinite.object (Space.Types.space (.sum state ty)))) :
    expected potential (SFinite.bind law kernel) =
      Measure.lintegral law.val fun value => expected potential (kernel value) := by
  unfold expected
  rw [SFinite.bind_val, Measure.Measure.lintegral_bind _ _ (continued_measurable potential)]
  rfl

variable {potential : Potential state}

/-- Continuing with a lifted return incurs the potential of the next state. -/
@[trust_claim] theorem next (value : Syntax.Core.Phrase current (.val state))
    (valueSafe : Safe value Measure.Set.univ) :
    Expects (ty := ty) potential
      (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.inl value))) 1
      (fun point => potential.value (Safe.Meaning.meaning value valueSafe point)) := by
  refine ⟨Safe.lift (Safe.ret (Safe.inl valueSafe)), fun safe point => ?_⟩
  show Measure.Measure.IsProbability
      (Safe.Meaning.meaning (Syntax.Core.Phrase.lift
        (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.inl value))) safe point).val ∧ _
  rw [Safe.Rules.lift_ret_apply _ safe (Safe.inl valueSafe), Safe.Rules.inl_apply _ _ valueSafe]
  refine ⟨SFinite.pure_probability _ _, ?_⟩
  show ENNReal.le (ENNReal.mul (natural 1)
    (expected potential (SFinite.pure _ (Sum.inl _)))) _
  rw [expected_next, ENNReal.natural_one, ENNReal.one_mul]
  exact ENNReal.le_refl _

/-- Returning a final result leaves no potential to account for. -/
@[trust_claim] theorem done (value : Syntax.Core.Phrase current (.val ty))
    (valueSafe : Safe value Measure.Set.univ) :
    Expects (state := state) potential
      (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.inr value)) 1 (fun _ => 0) := by
  refine ⟨Safe.ret (Safe.inr valueSafe), fun safe point => ?_⟩
  rw [Safe.Rules.ret_everywhere_of _ safe (Safe.inr valueSafe), Safe.Rules.inr_apply _ _ valueSafe]
  erw [Space.Laws.embed_unit]
  refine ⟨SFinite.pure_probability _ _, ?_⟩
  rw [expected_done, ENNReal.mul_zero, ENNReal.natural_zero]
  exact ENNReal.le_refl _

/-- A fiber's expectation, as a function of the source's value, is measurable. -/
private theorem fibers_measurable {domain : QuasiBorel.Space SFinite.realSource}
    (potential : Potential state)
    (kernel : Hom domain (SFinite.object (Space.Types.space (.sum state ty)))) :
    Measure.ENNRealMeasurable domain.toMeasurable fun value => expected potential (kernel value) :=
  Measure.Kernel.lintegral_measurable (SFinite.toKernel kernel) (continued_measurable potential)

/-- A source of mass one whose fibers each charge at most `bound`, over one scale,
charges at most `bound`. -/
private theorem bind_within {domain : QuasiBorel.Space SFinite.realSource}
    (potential : Potential state) (law : SFinite.Law domain)
    (kernel : Hom domain (SFinite.object (Space.Types.space (.sum state ty))))
    (source : Measure.Measure.IsProbability law.val) (scale : Nat) (bound : ENNReal)
    (fibers : ∀ value,
      ENNReal.le (ENNReal.mul (natural scale) (expected potential (kernel value))) bound) :
    ENNReal.le (ENNReal.mul (natural scale) (expected potential (SFinite.bind law kernel))) bound := by
  rw [expected_bind, ← Measure.lintegral_smul _ _ (fibers_measurable potential kernel)]
  refine ENNReal.le_trans (Measure.lintegral_mono _ fibers) ?_
  rw [Measure.lintegral_const, source.univ_eq_one, ENNReal.mul_one]
  exact ENNReal.le_refl _

variable {left right : Syntax.Type.Grade} {first : Syntax.Type.Ty}

/-- The body read at a source's value beside a point. -/
private noncomputable abbrev fiber (body : Syntax.Core.Phrase (first :: current) (.code right (.sum state ty)))
    (bodySafe : Safe body Measure.Set.univ) (point : (Space.Types.environment current).Carrier) :
    Hom (Space.Types.space first) (SFinite.object (Space.Types.space (.sum state ty))) :=
  Hom.comp (Space.Monad.Laws.embed right _)
    (Hom.comp (Safe.Meaning.meaning body bodySafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ point)))

/-- A source of mass one bound into a body whose bound ignores the source's value
charges the body's bound. -/
private theorem bindWhole (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right (.sum state ty)))
    (safe : Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ)
    (whole : ∀ point, Measure.Measure.IsProbability
      (Space.Monad.Laws.embed left (Space.Types.space first)
        (Safe.Meaning.meaning source sourceSafe point)).val)
    {scale : Nat} {bound : (Space.Types.environment current).Carrier → Nat}
    (bodyExpects : Expects potential body scale fun point => bound point.2) :
    Expects potential (Syntax.Core.Phrase.bind source body) scale bound := by
  obtain ⟨bodySafe, bodyReads⟩ := bodyExpects
  refine ⟨safe, fun safe point => ?_⟩
  rw [Safe.Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe point]
  exact ⟨SFinite.bind_probability _ (fiber body bodySafe point) (whole point)
      fun value => (bodyReads bodySafe (value, point)).1,
    bind_within potential _ (fiber body bodySafe point) (whole point) scale _
      fun value => (bodyReads bodySafe (value, point)).2⟩

/-- Binding a return to a continuation gives the bound for the continuation at
the returned value. -/
@[trust_claim] theorem bindReturn (value : Syntax.Core.Phrase current (.val first))
    (body : Syntax.Core.Phrase (first :: current) (.code right (.sum state ty)))
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ)
    {scale : Nat} {bound : (Space.Types.environment (first :: current)).Carrier → Nat}
    (bodyExpects : Expects potential body scale bound) :
    Expects potential (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) scale
      fun point => bound (Safe.Meaning.meaning value valueSafe point, point) := by
  obtain ⟨bodySafe, bodyReads⟩ := bodyExpects
  refine ⟨safe, fun safe point => ?_⟩
  rw [Safe.Meaning.bind_embed_everywhere _ body safe (Safe.ret valueSafe) bodySafe point,
    Safe.Rules.ret_everywhere_of _ _ valueSafe, Space.Laws.embed_unit]
  refine ⟨SFinite.bind_probability _ (fiber body bodySafe point) (SFinite.pure_probability _ _)
      fun value => (bodyReads bodySafe (value, point)).1, ?_⟩
  rw [expected_bind, SFinite.pure_val,
    Measure.lintegral_dirac _ _ (fibers_measurable potential (fiber body bodySafe point)),
  ]
  exact (bodyReads bodySafe (_, point)).2

/-- Returning the result of a child of mass one contributes zero to the
continued potential. -/
@[trust_claim] theorem own (source : Syntax.Core.Phrase current (.code .sfin ty))
    (sourceSafe : Safe source Measure.Set.univ) (whole : Generator.Whole source) :
    Expects (state := state) potential
      (Syntax.Core.Phrase.bind source
        (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.inr (Syntax.Core.Phrase.var .head))))
      1 fun _ => 0 :=
  bindWhole source _ (Safe.Meaning.bind_safe source _ sourceSafe (Safe.ret (Safe.inr (Safe.var _))))
    sourceSafe (fun point => by rw [Safe.Meaning.meaning_apply]; exact whole _ sourceSafe _)
    (done (Syntax.Core.Phrase.var .head) (Safe.var _))

/-- Binding a lifted return to a continuation gives the same bound as applying
the continuation to the returned value. -/
@[trust_claim] theorem bindLiftReturn (value : Syntax.Core.Phrase current (.val first))
    (body : Syntax.Core.Phrase (first :: current) (.code right (.sum state ty)))
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value))
      body) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ)
    {scale : Nat} {bound : (Space.Types.environment (first :: current)).Carrier → Nat}
    (bodyExpects : Expects potential body scale bound) :
    Expects potential
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) body) scale
      fun point => bound (Safe.Meaning.meaning value valueSafe point, point) := by
  obtain ⟨bodySafe, bodyReads⟩ := bodyExpects
  refine ⟨safe, fun safe point => ?_⟩
  rw [Safe.Meaning.bind_embed_everywhere _ body safe (Safe.lift (Safe.ret valueSafe)) bodySafe point,
    Safe.Rules.lift_ret_apply _ _ valueSafe]
  refine ⟨SFinite.bind_probability _ (fiber body bodySafe point) (SFinite.pure_probability _ _)
      fun value => (bodyReads bodySafe (value, point)).1, ?_⟩
  rw [expected_bind]
  show ENNReal.le (ENNReal.mul (natural scale)
    (Measure.lintegral (SFinite.pure _ _).val _)) _
  rw [SFinite.pure_val,
    Measure.lintegral_dirac _ _ (fibers_measurable potential (fiber body bodySafe point))]
  exact (bodyReads bodySafe (_, point)).2

/-- For a coin with probability `num / den`, weight the true branch by `num`
and the false branch by `den - num`. Multiply the common scale by `den`. -/
@[trust_claim] theorem bindFlip (num den : Nat) (positive : 1 ≤ den) (bounded : num ≤ den)
    (body : Syntax.Core.Phrase (.bool :: current) (.code right (.sum state ty)))
    (safe : Safe (Syntax.Core.Phrase.bind
      (Syntax.Core.Code.flip (Surface.Literal.interval num den positive bounded)) body)
      Measure.Set.univ)
    {scale : Nat} {bound : (Space.Types.environment (.bool :: current)).Carrier → Nat}
    (bodyExpects : Expects potential body scale bound) :
    Expects potential
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Code.flip (Surface.Literal.interval num den positive bounded)) body)
      (den * scale) fun point => num * bound (true, point) + (den - num) * bound (false, point) := by
  obtain ⟨bodySafe, bodyReads⟩ := bodyExpects
  have flipSafe : Safe (Syntax.Core.Code.flip (context := current)
      (Surface.Literal.interval num den positive bounded)) Measure.Set.univ := Generator.Safe.flip
  refine ⟨safe, fun safe point => ?_⟩
  rw [Safe.Meaning.bind_embed_everywhere _ body safe flipSafe bodySafe point]
  have whole : Measure.Measure.IsProbability
      (Space.Monad.Laws.embed .prob (Space.Types.space .bool)
        (Safe.Meaning.meaning (Syntax.Core.Code.flip
          (Surface.Literal.interval num den positive bounded)) flipSafe point)).val :=
    SFinite.ofProbability_probability _
  have atTrue : ENNReal.mul (natural den)
      ((Space.Monad.Laws.embed .prob (Space.Types.space .bool)
        (Safe.Meaning.meaning (Syntax.Core.Code.flip
          (Surface.Literal.interval num den positive bounded)) flipSafe point)).val
        (Measure.Set.singleton true)) = natural num := by
    rw [Safe.Meaning.meaning_apply]
    exact (congrArg (ENNReal.mul (natural den))
      (Generator.flip_true _ flipSafe ⟨point, trivial⟩)).trans
        (Generator.interval_share num den positive bounded)
  refine ⟨SFinite.bind_probability _ (fiber body bodySafe point) whole
      fun value => (bodyReads bodySafe (value, point)).1, ?_⟩
  rw [expected_bind, Generator.lintegral_draw]
  generalize (Space.Monad.Laws.embed .prob (Space.Types.space .bool)
    (Safe.Meaning.meaning (Syntax.Core.Code.flip
      (Surface.Literal.interval num den positive bounded)) flipSafe point)).val = measure
    at whole atTrue ⊢
  have parts : ENNReal.add (measure (Measure.Set.singleton false))
      (measure (Measure.Set.singleton true)) = ENNReal.one := by
    have weighed := (Generator.lintegral_draw measure fun _ => ENNReal.one).symm.trans
      (Measure.lintegral_const measure ENNReal.one)
    rw [whole.univ_eq_one, ENNReal.mul_one, ENNReal.mul_one, ENNReal.mul_one] at weighed
    exact weighed
  have atFalse : ENNReal.mul (natural den) (measure (Measure.Set.singleton false)) =
      natural (den - num) := by
    have weighed := congrArg (ENNReal.mul (natural den)) parts
    rw [ENNReal.mul_add, atTrue, ENNReal.mul_one] at weighed
    have both : ENNReal.add (ENNReal.mul (natural den) (measure (Measure.Set.singleton false)))
          (natural num) = ENNReal.add (natural (den - num)) (natural num) := by
      rw [weighed, ← ENNReal.natural_add, Nat.sub_add_cancel bounded]
    rw [← ENNReal.add_sub_cancel_right (ENNReal.natural_finite num)
        (left := ENNReal.mul (natural den) _),
      both, ENNReal.add_sub_cancel_right (ENNReal.natural_finite num)]
  rw [ENNReal.natural_mul den scale, ENNReal.mul_add,
    ENNReal.mul_mul_mul_comm (natural den) (natural scale) (measure (Measure.Set.singleton false)),
    ENNReal.mul_mul_mul_comm (natural den) (natural scale) (measure (Measure.Set.singleton true)), atTrue,
    atFalse, ENNReal.natural_add, ENNReal.natural_mul num, ENNReal.natural_mul (den - num),
    ENNReal.add_comm (ENNReal.mul (natural num) _)]
  exact ENNReal.add_le_add
    (ENNReal.mul_le_mul_left (bodyReads bodySafe (false, point)).2 _)
    (ENNReal.mul_le_mul_left (bodyReads bodySafe (true, point)).2 _)

/-- Only the selected branch contributes. Multiply each branch's bound by the
other branch's scale to give them a common denominator. -/
@[trust_claim] theorem cases {left' right' : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase current (.val (.sum left' right')))
    (onLeft : Syntax.Core.Phrase (left' :: current) (.code grade (.sum state ty)))
    (onRight : Syntax.Core.Phrase (right' :: current) (.code grade (.sum state ty)))
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee onLeft onRight) Measure.Set.univ)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    {leftScale rightScale : Nat}
    {leftBound : (Space.Types.environment (left' :: current)).Carrier → Nat}
    {rightBound : (Space.Types.environment (right' :: current)).Carrier → Nat}
    (leftExpects : Expects potential onLeft leftScale leftBound)
    (rightExpects : Expects potential onRight rightScale rightBound) :
    Expects potential (Syntax.Core.Phrase.sumCases scrutinee onLeft onRight)
      (leftScale * rightScale) fun point =>
        Sum.elim (fun value => rightScale * leftBound (value, point))
          (fun value => leftScale * rightBound (value, point))
          (Safe.Meaning.meaning scrutinee scrutineeSafe point) := by
  obtain ⟨leftSafe, leftReads⟩ := leftExpects
  obtain ⟨rightSafe, rightReads⟩ := rightExpects
  refine ⟨safe, fun safe point => ?_⟩
  rw [Safe.Meaning.sumCases_everywhere scrutinee onLeft onRight safe scrutineeSafe leftSafe rightSafe,
    Space.Operations.sumCases_apply]
  dsimp only
  cases Safe.Meaning.meaning scrutinee scrutineeSafe point with
  | inl value =>
      obtain ⟨mass, within⟩ := leftReads leftSafe (value, point)
      refine ⟨mass, ?_⟩
      show ENNReal.le _ (natural (rightScale * leftBound (value, point)))
      rw [Nat.mul_comm leftScale rightScale, ENNReal.natural_mul rightScale leftScale,
        ENNReal.mul_assoc, ENNReal.natural_mul rightScale]
      exact ENNReal.mul_le_mul_left within _
  | inr value =>
      obtain ⟨mass, within⟩ := rightReads rightSafe (value, point)
      refine ⟨mass, ?_⟩
      show ENNReal.le _ (natural (leftScale * rightBound (value, point)))
      rw [ENNReal.natural_mul leftScale rightScale, ENNReal.mul_assoc, ENNReal.natural_mul leftScale]
      exact ENNReal.mul_le_mul_left within _

/-! ### The loop -/

/-- If the expected potential decreases by at least the specified rate at
every state, the state loop is safe from any safe initial state. We express
the rate as a natural number divided by the scale. -/
@[trust_claim] theorem stateLoop_safe {grade : Syntax.Type.Grade}
    (init : Syntax.Core.Phrase context (.val state)) (initSafe : Safe init Measure.Set.univ)
    (step : Syntax.Core.Phrase (state :: context) (.code grade (.sum state ty)))
    (potential : Potential state) {scale : Nat}
    {bound : (Space.Types.environment (state :: context)).Carrier → Nat}
    (expects : Expects potential step scale bound) (rate : Nat) (scalePositive : 0 < scale)
    (ratePositive : 0 < rate)
    (decrease : ∀ point, bound point + scale * rate ≤ scale * potential.value point.1) :
    Safe (Syntax.Core.Code.stateLoop init step) Measure.Set.univ := by
  obtain ⟨everywhere, reads⟩ := expects
  have stepSafe : Safe step (Safe.Invariant.anyState state (Measure.Set.univ : Safe.Region context)) :=
    everywhere
  have measurable : (Safe.Invariant.anyState state (Measure.Set.univ : Safe.Region context)).MeasurableOver
      (Safe.Invariant.anyState state (Measure.Set.univ : Safe.Region context)).outer :=
    Safe.Invariant.anyState_measurable
  have at_meaning : ∀ point,
      Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.meaningOn step _ stepSafe point) =
        Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty))
          (Safe.Meaning.meaning step everywhere point.val) :=
    fun point => congrArg _ (Safe.Meaning.meaningOn_eq_meaning step everywhere stepSafe point)
  refine StateLoop.stateLoop_safe_of_drift init step initSafe _ measurable (fun _ => trivial)
    stepSafe (Safe.Invariant.anyState_stays stepSafe)
    (fun point => by
      rw [at_meaning point]
      exact (reads everywhere _).1.univ_eq_one)
    (fun point => StateLoop.stateStep step measurable stepSafe point.val)
    (fun point current member => StateLoop.stateStep_apply step measurable stepSafe point.val current member)
    (fun _ => potential.weight) (fun _ => natural rate)
    (fun _ => ENNReal.zero_lt_iff_ne_zero.mp (ENNReal.natural_positive ratePositive))
    (fun point current member => ?_)
    (fun point => by rw [potential.reads]; exact ENNReal.natural_finite _)
  rw [StateLoop.stateStep_apply step measurable stepSafe point.val current member]
  erw [at_meaning ⟨(current, point.val), member⟩]
  rw [potential.reads]
  have within := (reads everywhere (current, point.val)).2
  have scaled : ENNReal.le
      (ENNReal.mul (natural scale)
        (ENNReal.add (expected potential
          (Space.Monad.Laws.embed grade (Space.Types.space (.sum state ty)) (Safe.Meaning.meaning step everywhere (current, point.val))))
          (natural rate)))
      (ENNReal.mul (natural scale) (natural (potential.value current))) := by
    rw [ENNReal.mul_add, ← ENNReal.natural_mul, ← ENNReal.natural_mul]
    refine ENNReal.le_trans (ENNReal.add_le_add within (ENNReal.le_refl _)) ?_
    rw [← ENNReal.natural_add]
    exact ENNReal.natural_le (decrease (current, point.val))
  exact (ENNReal.mul_le_mul_left_iff (ENNReal.natural_finite scale)
    (ENNReal.natural_positive scalePositive)).mp scaled

/-! ### Tactics -/

/-- Mass one by form: probability code, a lift of it, and a bind of such. -/
syntax (name := driftWhole) "drift_whole" : tactic

macro_rules
  | `(tactic| drift_whole) => `(tactic| first
      | exact RePPL.Ch.Meaning.Fix.Generator.whole_prob _
      | exact RePPL.Ch.Meaning.Fix.Generator.whole_lift _
      | (refine RePPL.Ch.Meaning.Fix.Generator.whole_bind ?_ ?_ <;> drift_whole))

/-- A phrase evaluated along its spine: each `Phrase` and `Var` node to its
constructor, other arguments kept as they are, so a step computed by `tailStep`
shows its forms and keeps its literals. -/
meta partial def spine (phrase : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let reduced ← Lean.Meta.whnf phrase
  let .const name _ := reduced.getAppFn | return reduced
  unless (← Lean.getEnv).isConstructor name do return reduced
  let arguments ← reduced.getAppArgs.mapM fun argument => do
    let type ← Lean.Meta.whnfD (← Lean.Meta.inferType argument)
    if type.isAppOf ``Syntax.Core.Phrase || type.isAppOf ``Syntax.Core.Var then spine argument
    else Lean.instantiateMVars argument
  return Lean.mkAppN reduced.getAppFn arguments

/-- Evaluate the step of an `Expects` goal along its spine, and let the rules
choose its scale and bound where the goal names them as holes. -/
syntax (name := driftSpine) "drift_spine" : tactic

open Lean Elab Tactic in
@[tactic driftSpine] meta def evalDriftSpine : Tactic := fun _ => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← Lean.instantiateMVars (← goal.getType)
    unless target.isAppOf ``Expects do throwError "drift_spine: the goal is not `Expects`"
    let arguments := target.getAppArgs
    let position := arguments.size - 3
    let stepped ← spine arguments[position]!
    for open_ in [arguments[position + 1]!, arguments[position + 2]!] do
      if let .mvar hole := open_ then
        if (← hole.getKind).isSyntheticOpaque then
          hole.assign (← Lean.Meta.mkFreshExprMVar (← hole.getType))
    let target ← Lean.instantiateMVars target
    let arguments := target.getAppArgs
    replaceMainGoal [← goal.replaceTargetDefEq (mkAppN target.getAppFn (arguments.set! position stepped))]

/-- The rules, in the order the walk tries them. -/
meta def rules : List Lean.Name :=
  [``next, ``done, ``own, ``bindFlip, ``bindReturn, ``bindLiftReturn, ``cases]

open Lean Meta Elab Tactic in
/-- Close an `Expects` goal by the step's form: the first rule whose conclusion
matches, then its premises, `Expects` by the walk, safety by `safe`, and mass one
by `drift_whole`. Scales and bounds are left to the rules to choose. -/
meta partial def walkExpects (goal : MVarId) : TacticM Unit := do
  for rule in rules do
    let saved ← saveState
    try
      let premises ← goal.apply (← mkConstWithFreshMVarLevels rule)
        { newGoals := .nonDependentFirst }
      for premise in premises do
        unless ← premise.isAssigned do
          let type ← whnfR (← instantiateMVars (← premise.getType))
          if type.isAppOf ``Expects then walkExpects premise
          else if type.isAppOf ``LE.le then premise.assign (← mkDecideProof type)
          else
            setGoals [premise]
            evalTactic (← `(tactic| first | safe | drift_whole))
            unless (← getGoals).isEmpty do throwError "drift: a premise of {rule} is left open"
      return
    catch _ => saved.restore
  throwError "drift: no rule reads the step{indentExpr (← goal.getType)}"

/-- An `Expects` goal by the step's form, with every leaf at scale one. -/
syntax (name := driftExpects) "drift_expects" : tactic

open Lean Elab Tactic in
@[tactic driftExpects] meta def evalDriftExpects : Tactic := fun _ => do
  let goal ← getMainGoal
  walkExpects goal
  setGoals []

/-- The arithmetic of `stateLoop_safe`'s `decrease`: the potential, the bound's
values and the case splits read at the state, each split into its sides, and
each side closed by `omega`. -/
syntax (name := driftDecrease) "drift_decrease" : tactic

macro_rules
  | `(tactic| drift_decrease) => `(tactic| (
      intro ⟨_, _⟩
      simp (disch := safe) only [meaning_simps, RePPL.Ch.Meaning.Fix.Drift.Potential.ofVal,
        RePPL.Ch.Meaning.Space.Operations.binaryValue, RePPL.Ch.Syntax.Core.BinaryOp.eval,
        Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
      simp only [cond, Sum.elim_inl, Sum.elim_inr]
      repeat' (split <;> simp only [Sum.elim_inl, Sum.elim_inr])
      all_goals (try simp only [← Bool.not_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
        decide_eq_true_eq] at *)
      all_goals omega))

end RePPL.Ch.Meaning.Fix.Drift

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
