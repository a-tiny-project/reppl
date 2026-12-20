module
public import RePPL.Ch.Surface.Derived.Bool

public import RePPL.Ch.Meaning.Fix.Induction
public import RePPL.Ch.Meaning.Safe.Compare
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Safe.Rules
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Surface.Literal
public import RePPL.Ch.Carrier.Uniform
public import Probability.Analysis.Subcritical
public import Probability.QuasiBorel.SFinite.Shortfall
meta import Trust.Claim

/-!
# Mass one for recursive generators

A safe `fix` has mass one at every environment, so `promote` accepts it, given
a `Steps` derivation of its body at every sort whose rows are subcritical. The
derivation is what excludes a low count alone: every child that makes no call
must have mass one, so a body that scores zero and returns has no derivation,
though it makes no calls. The state sorts the body through a map onto finitely
many sorts (`Sorts`): `single` sends every state to one sort, and `lane` sends a
lane `Fin [K]` to its own index among K. A derivation reads the body at each sort and carries a
bound on the mean offspring matrix row by row, as natural calls over a scale
(`Row`).
`Subcritical.check` certifies the matrix against a positive witness `v` with
`M·v < v` in every row, in ℕ arithmetic, so the kernel checks it by
evaluation.

The proof reads fix's zero-based unfoldings and never invokes leastness. A step
judgment (`Steps`) bounds a child's mass by one and its scaled shortfall from
one by its row's calls against any bound on the approximant's shortfall by
sort. `promote_safe` runs the unfoldings through `Subcritical.certifies`: the
shortfalls decay geometrically, so the unfoldings' masses reach one.

The rules are theorems, one per form: a child that never names `again` and has
mass one on every region (`own`, from `Whole`), a call at a state of known sort
(`call`), a bind (`bind`), a case split decided at every pinned point
(`casesLeft`, `casesRight`), a case split bounded by a row both branches step
within, whatever it branches on (`casesEither`), and a Boolean draw (`split`,
`splitFlip`). Rows compose in ℕ.

Mass one is a fact about the program's denotation. It does not say that a
native run stays within its finite capacity, because a run with mass one can
draw unboundedly large values, and it says nothing about the normalizing
constant of a posterior that scores the generator's draws.

`promote_ranked` reads the same `Steps` derivation at two sorts, the states
ranked below a pinned rank and the rest, for a body whose calls all lower a
well-founded rank.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Generator

open Probability Probability.QuasiBorel
open Probability.Real (ENNReal)
open Probability.Real.ENNReal (natural)
open Probability.Algebra (AdditiveCommutativeMonoidLaws CommutativeSemiringLaws)

/-- A generator's state sorts: a map from states onto `count` sorts, of which
there is at least one. A derivation reads the body once per sort, so the body's
control may read the state only through its sort. -/
@[trust_claim] structure Sorts (state : Syntax.Type.Ty) (count : Nat) : Type where
  of : (Space.Types.space state).Carrier → Fin count
  positive : 0 < count

namespace Sorts

/-- One sort for every state: the body's control never reads the state. -/
@[trust_claim] def single (state : Syntax.Type.Ty) : Sorts state 1 :=
  ⟨fun _ => ⟨0, Nat.one_pos⟩, Nat.one_pos⟩

/-- A lane's sort is its index. -/
@[trust_claim] def lane (count : Nat) [NeZero count] : Sorts (.index [count]) count :=
  ⟨fun value => (value : Syntax.Type.Shape.Index [_]).1, Nat.pos_of_neZero _⟩

/-- A lane is its sort. -/
@[trust_claim] theorem lane_eq {count : Nat} [NeZero count]
    {value : (Space.Types.space (.index [count])).Carrier} {sort : Fin count}
    (pinned : (Sorts.lane count).of value = sort) :
    value = ((sort, ()) : Syntax.Type.Shape.Index [count]) :=
  Prod.ext (α := Fin count) (β := Unit) pinned rfl

end Sorts

/-- A literal flip is safe on every region: its one draw is the uniform. -/
@[trust_claim, safe_rule] theorem Safe.flip {context : Syntax.Core.Ctx}
    {region : Safe.Region context} {threshold : Syntax.Type.Domain.RatIn .unitInterval} :
    Safe (Syntax.Core.Code.flip threshold) region := by
  unfold Syntax.Core.Code.flip
  safe

/-- A bound on a step's calls, by sort, over one scale: `Steps` charges a step's
shortfall against `calls j / scale` calls of sort j. It need not be the calls a
step makes on average, since `weaken_row` admits any larger row. Only a positive
scale makes that a ratio. The rules admit scale zero, where the shortfall bound says
nothing, though `Within` still asks for mass at most one, and
`check` rejects it, so positivity is certification's requirement. -/
@[trust_claim] structure Row (count : Nat) where
  calls : Fin count → Nat
  scale : Nat

namespace Row

variable {count : Nat}

/-- A row's calls against a bound on the shortfall by sort. -/
@[trust_claim] noncomputable def charge (row : Row count) (bound : Fin count → ENNReal) : ENNReal :=
  ENNReal.additiveLaws.finSum count fun column =>
    ENNReal.mul (natural (row.calls column)) (bound column)

/-- No calls. -/
@[trust_claim] def none : Row count := ⟨fun _ => 0, 1⟩

/-- One call of one sort. -/
@[trust_claim] def single (target : Fin count) : Row count :=
  ⟨fun column => if column = target then 1 else 0, 1⟩

/-- One row's calls, then another's, over the product of their scales. -/
@[trust_claim] def andThen (first second : Row count) : Row count :=
  ⟨fun column => second.scale * first.calls column + first.scale * second.calls column,
    first.scale * second.scale⟩

@[trust_claim] theorem charge_none (bound : Fin count → ENNReal) :
    (none : Row count).charge bound = ENNReal.zero := by
  unfold charge none
  refine Eq.trans (AdditiveCommutativeMonoidLaws.finSum_congr _ count fun _ => ?_)
    (AdditiveCommutativeMonoidLaws.finSum_const_zero _ count)
  show ENNReal.mul (natural 0) _ = ENNReal.zero
  rw [ENNReal.natural_zero, ENNReal.zero_mul]

@[trust_claim] theorem charge_single (target : Fin count) (bound : Fin count → ENNReal) :
    (single target).charge bound = bound target := by
  unfold charge single
  rw [AdditiveCommutativeMonoidLaws.finSum_eq_single _ count _ target fun column other => by
    show ENNReal.mul (natural (if column = target then 1 else 0)) _ = ENNReal.zero
    rw [ite_eq_right other, ENNReal.natural_zero, ENNReal.zero_mul]]
  show ENNReal.mul (natural (if target = target then 1 else 0)) _ = _
  rw [ite_eq_left rfl, ENNReal.natural_one, ENNReal.one_mul]

/-- Weighted calls charge the weighted charges. -/
@[trust_claim] theorem charge_combine (firstWeight secondWeight : Nat) (first second : Row count)
    (scale : Nat) (bound : Fin count → ENNReal) :
    (⟨fun column => firstWeight * first.calls column + secondWeight * second.calls column, scale⟩ :
          Row count).charge
        bound =
      ENNReal.add (ENNReal.mul (natural firstWeight) (first.charge bound))
        (ENNReal.mul (natural secondWeight) (second.charge bound)) := by
  unfold charge
  refine Eq.trans ?_
    (congr
      (congrArg ENNReal.add (CommutativeSemiringLaws.finSum_mul_left ENNReal.semiring count _ _))
      (CommutativeSemiringLaws.finSum_mul_left ENNReal.semiring count _ _))
  refine Eq.trans (AdditiveCommutativeMonoidLaws.finSum_congr _ count fun column => ?_)
    (AdditiveCommutativeMonoidLaws.finSum_add _ count _ _)
  show ENNReal.mul (natural (_ + _)) _ =
    ENNReal.add (ENNReal.mul _ (ENNReal.mul _ _)) (ENNReal.mul _ (ENNReal.mul _ _))
  rw [ENNReal.natural_add, ENNReal.natural_mul, ENNReal.natural_mul, ENNReal.mul_comm,
    ENNReal.mul_add, ENNReal.mul_comm (bound column), ENNReal.mul_comm (bound column),
    ENNReal.mul_assoc, ENNReal.mul_assoc]

@[trust_claim] theorem charge_andThen (first second : Row count) (bound : Fin count → ENNReal) :
    (first.andThen second).charge bound =
      ENNReal.add (ENNReal.mul (natural second.scale) (first.charge bound))
        (ENNReal.mul (natural first.scale) (second.charge bound)) :=
  charge_combine second.scale first.scale first second _ bound

end Row

variable {context current : Syntax.Core.Ctx} {state result : Syntax.Type.Ty} {count : Nat}

/-- A law within a row against a bound: mass at most one, and scaled shortfall
at most the row's charge. -/
@[trust_claim] def Within {space : QuasiBorel.Space Space.Types.randomSource} (row : Row count)
    (bound : Fin count → ENNReal) (law : SFinite.Law space) : Prop :=
  ENNReal.le (law.val Measure.Set.univ) ENNReal.one ∧
    ENNReal.le
      (ENNReal.mul (natural row.scale) (ENNReal.sub ENNReal.one (law.val Measure.Set.univ)))
      (row.charge bound)

/-- An approximant whose mass at each invariant point is at most one and falls
short of one by at most the bound at the point's sort, where the sort may depend
on both the state and the outer environment. -/
@[trust_claim] def ShortBy {invariant : Safe.Invariant state context}
    (sortOf : invariant.space.Carrier → Fin count)
    (family : SFinite.FamilyHom invariant.space (Space.Types.space result))
    (bound : Fin count → ENNReal) : Prop :=
  ∀ point,
    ENNReal.le ((family point).val Measure.Set.univ) ENNReal.one ∧
      ENNReal.le (ENNReal.sub ENNReal.one ((family point).val Measure.Set.univ))
        (bound (sortOf point))

/-- An approximant whose mass at each invariant point is at most one and falls
short of one by at most the bound at the point's sort. -/
@[trust_claim] def Short (sorts : Sorts state count) {invariant : Safe.Invariant state context}
    (family : SFinite.FamilyHom invariant.space (Space.Types.space result))
    (bound : Fin count → ENNReal) : Prop :=
  ShortBy (fun point => sorts.of point.val.1) family bound

/-- STEP (environment-aware). A child's positive reading exists on a region, and
at every point the pins admit, it reads every short approximant within its row. -/
@[trust_claim] def StepsBy {invariant : Safe.Invariant state context}
    (sortOf : invariant.space.Carrier → Fin count)
    (scope : Safe.FixScope state result context current)
    (region : Safe.Region current) (pins : region.space.Carrier → Prop) {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase current (.code grade ty)) (row : Row count) :
    Prop :=
  ∃ reads : (Safe.fixChild scope phrase (Safe.denoteOn phrase region)
      (Safe.fixRead phrase scope invariant region)).Dom,
    ∀ bound family,
      ShortBy sortOf family bound →
        ∀ point,
          pins point →
            Within row bound
              (((Safe.fixChild scope phrase (Safe.denoteOn phrase region)
                    (Safe.fixRead phrase scope invariant region)).get
                  reads).operator
                family point)

/-- STEP. A child's positive reading exists on a region, and at every point
the pins admit, it reads every short approximant within its row. -/
@[trust_claim] def Steps (sorts : Sorts state count)
    (scope : Safe.FixScope state result context current) (invariant : Safe.Invariant state context)
    (region : Safe.Region current) (pins : region.space.Carrier → Prop) {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase current (.code grade ty)) (row : Row count) :
    Prop :=
  StepsBy (invariant := invariant) (fun point => sorts.of point.val.1) scope region pins phrase row

theorem Steps.unreachable {sorts : Sorts state count}
    {scope : Safe.FixScope state result context current} {invariant : Safe.Invariant state context}
    {region : Safe.Region current} {pins : region.space.Carrier → Prop} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {phrase : Syntax.Core.Phrase current (.code grade ty)} {row : Row count}
    (steps : Steps sorts scope invariant region pins phrase row) :
    Steps sorts scope invariant region (fun _ => False) phrase Row.none := by
  obtain ⟨reads, _⟩ := steps
  exact ⟨reads, fun _ _ _ _ impossible => impossible.elim⟩

/-- A phrase of mass one at every point of every region where it is safe. -/
@[trust_claim] def Whole {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty)) : Prop :=
  ∀ (region : Safe.Region current) (safe : Safe phrase region) point,
    Measure.Measure.IsProbability (Space.Monad.Laws.embed grade (Space.Types.space ty)
      (Safe.meaningOn phrase region safe point)).val

/-! ### Mass one, by form -/

/-- Probability code has mass one. -/
@[trust_claim] theorem whole_prob {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code .prob ty)) : Whole phrase :=
  fun _ _ _ => SFinite.ofProbability_probability _

/-- A lift of probability code has mass one. -/
@[trust_claim] theorem whole_lift {ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase current (.code .prob ty)) :
    Whole (Syntax.Core.Phrase.lift body) := by
  intro region safe point
  show Measure.Measure.IsProbability
    (Safe.meaningOn (Syntax.Core.Phrase.lift body) region safe point).val
  rw [Safe.lift_apply]
  exact SFinite.ofProbability_probability _

/-- A bind of mass-one code into mass-one code has mass one. -/
@[trust_claim] theorem whole_bind {left right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)} (sourceWhole : Whole source)
    (bodyWhole : Whole body) : Whole (Syntax.Core.Phrase.bind source body) := by
  intro region safe point
  rw [Safe.bindOn_apply, Safe.Compare.glueSequence_embed]
  exact SFinite.glue_probability _ _ _ (sourceWhole region safe.bind_source)
    (fun inside => bodyWhole _ _ _)
    ((Classical.choose_spec (Safe.bind_safe_witness safe).2).2.2 point)

/-! ### Literal flips -/

/-- A Boolean value's measurable sets are all of its sets. -/
theorem bool_discrete :
    (Space.Types.space .bool).toMeasurable = Measure.Space.discrete Bool :=
  QuasiBorel.Space.toMeasurable_of_standardBorel_real Syntax.FirstOrder.bool.standardBorel

/-- FLIP. A literal flip comes up true with the literal's probability, at every
point of every region where it is safe. -/
@[trust_claim] theorem flip_true (literal : Syntax.Type.Domain.RatIn .unitInterval)
    {region : Safe.Region current}
    (safe : Safe (Syntax.Core.Code.flip (context := current) literal) region)
    (point : region.space.Carrier) :
    (Safe.meaningOn (Syntax.Core.Code.flip literal) region safe point).val.val
        (Measure.Set.singleton true) =
      (RePPL.Ch.Carrier.Threshold.thresholdValue literal).toENNReal := by
  have everywhere : Safe (Syntax.Core.Code.flip (context := current) literal) Measure.Set.univ := by
    unfold Syntax.Core.Code.flip; safe
  have sourceSafe : Safe (Syntax.Core.Uniform (context := current)) Measure.Set.univ :=
    Safe.prim .uniform Safe.argsNil
  have valueSafe : Safe
      (Syntax.Core.Val.lt .unitInterval (Syntax.Core.Val.var .head)
        (Syntax.Core.Val.rat .unitInterval literal) :
        Syntax.Core.Val (.real .unitInterval :: current) .bool)
      Measure.Set.univ := by safe
  have bodySafe : Safe
      (Syntax.Core.Code.ret (Syntax.Core.Val.lt .unitInterval (Syntax.Core.Val.var .head)
        (Syntax.Core.Val.rat .unitInterval literal)) :
        Syntax.Core.Code (.real .unitInterval :: current) .prob .bool)
      Measure.Set.univ := by safe
  rw [Safe.Meaning.meaningOn_eq_meaning _ everywhere safe point]
  -- The continuation returns the threshold test at each draw, so the bind is
  -- the draw's pushforward under it.
  let test := Hom.comp (Safe.Meaning.meaning _ valueSafe)
    (Space.pair (Hom.identity (Space.Types.space (.real .unitInterval)))
      (Hom.constant _ _ point.val))
  have kernel : SFinite.toKernel (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space .bool))
        (Hom.comp (Safe.Meaning.meaning _ bodySafe)
          (Space.pair (Hom.identity (Space.Types.space (.real .unitInterval)))
            (Hom.constant _ _ point.val)))) =
      Probability.Measure.Kernel.deterministic test test.toMeasurable := by
    apply Probability.Measure.Kernel.ext
    intro value
    show (SFinite.ofProbability (Safe.Meaning.meaning _ bodySafe (value, point.val))).val = _
    rw [Safe.Rules.ret_everywhere_of _ bodySafe valueSafe]
    rfl
  have read := congrArg
    (fun law : SFinite.Law (Space.Types.space .bool) => law.val (Measure.Set.singleton true))
    (Safe.Meaning.bind_embed_everywhere _ _ everywhere sourceSafe bodySafe point.val)
  refine read.trans ?_
  have trueMeasurable : (Space.Types.space .bool).toMeasurable.Measurable
      (Measure.Set.singleton true) := by
    rw [bool_discrete]
    exact Measure.Space.discrete_measurable _
  rw [SFinite.bind_val, kernel, Measure.Measure.bind_deterministic,
    Measure.Measure.map_apply _ _ _ @trueMeasurable]
  -- The draw is the uniform law; the test reads `u < p` at the literal.
  have uniform : Safe.Meaning.meaning (Syntax.Core.Uniform (context := current)) sourceSafe
        point.val = Space.Primitive.uniformLaw :=
    Safe.Rules.prim_apply .uniform .argsNil _ Safe.argsNil _
  have tested : ∀ value,
      test value = Carrier.Base.base.lt value.val (Carrier.Base.base.rat literal.val) := by
    intro value
    show Safe.Meaning.meaning _ valueSafe (value, point.val) = _
    simp (disch := safe) only [meaning_simps]
    rfl
  have law := Carrier.Uniform.uniform_threshold literal
  have atTrue := congrArg (fun measure => measure (Measure.Set.singleton true)) law
  rw [Measure.Measure.map_apply _ _ _ (Measure.Space.discrete_measurable _),
    Probability.Discrete.FiniteMeasure.toMeasure_apply _ _
      (Measure.Space.discrete_measurable _)] at atTrue
  have counted : (RePPL.Ch.Carrier.Threshold.thresholdMeasure literal).integral (fun value =>
        if @decide (Measure.Set.singleton true value) (Classical.propDecidable _) then 1 else 0) =
      (RePPL.Ch.Carrier.Threshold.thresholdValue literal) := by
    change RePPL.Ch.Carrier.Threshold.thresholdComplement literal *
      (if @decide (false = true) (Classical.propDecidable _) then 1 else 0) +
      ((RePPL.Ch.Carrier.Threshold.thresholdValue literal) * (if @decide (true = true) (Classical.propDecidable _) then 1 else 0) + 0) =
        (RePPL.Ch.Carrier.Threshold.thresholdValue literal)
    simp
  rw [counted] at atTrue
  -- The uniform law read across the first-order comparison is `uniform01`.
  rw [← atTrue, uniform, ← Space.Primitive.uniformLaw_toGiry]
  show _ = ((SFinite.ofProbability Space.Primitive.uniformLaw).val.map
        (Space.Comparison.toAtomic (Syntax.FirstOrder.real .unitInterval))
        (FirstOrder.Values.toAtomic_measurable (Syntax.FirstOrder.real .unitInterval)))
      _
  refine Eq.trans ?_
    (Measure.Measure.map_apply _ _ _
      ((Carrier.Uniform.threshold_measurable literal) (Measure.Space.discrete_measurable _))).symm
  refine congrArg (SFinite.ofProbability Space.Primitive.uniformLaw).val (funext fun value => ?_)
  show Measure.Set.singleton true (test value) = Measure.Set.singleton true _
  rw [tested value]
  rfl

/-- A literal `num / den` read in ℕ: `den` times its probability is `num`. -/
@[trust_claim] theorem interval_share (num den : Nat) (positive : 1 ≤ den) (bounded : num ≤ den) :
    ENNReal.mul (natural den)
        (RePPL.Ch.Carrier.Threshold.thresholdValue
          (Surface.Literal.interval num den positive bounded)).toENNReal = natural num := by
  rw [ENNReal.mul_comm]
  exact ENNReal.ratio_mul num positive

/-! ### Rules -/

variable {sorts : Sorts state count} {scope : Safe.FixScope state result context current}
  {invariant : Safe.Invariant state context} {region : Safe.Region current}
  {pins : region.space.Carrier → Prop}

/-- OWN (environment-aware). A child that never names `again` and has mass one
makes no calls. -/
@[trust_claim] theorem ownBy {sortOf : invariant.space.Carrier → Fin count}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty)) (omitted : scope.omits phrase = true)
    (safe : Safe phrase region) (whole : Whole phrase) :
    StepsBy sortOf scope region pins phrase Row.none := by
  obtain ⟨reads, reading⟩ := Induction.fixChild_own_operator scope invariant phrase omitted safe
  refine ⟨reads, fun bound family _ point _ => ?_⟩
  rw [reading]
  unfold Within
  rw [(whole region safe point).univ_eq_one, ENNReal.sub_self, ENNReal.mul_zero, Row.charge_none]
  exact ⟨ENNReal.le_refl _, ENNReal.le_refl _⟩

/-- OWN. A child that never names `again` and has mass one makes no calls. -/
@[trust_claim] theorem own {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty)) (omitted : scope.omits phrase = true)
    (safe : Safe phrase region) (whole : Whole phrase) :
    Steps sorts scope invariant region pins phrase Row.none :=
  ownBy phrase omitted safe whole

/-- CALL (environment-aware). A call of `again` at a `(state, outer)` pair of
one sort at every pinned point makes one call of that sort. -/
@[trust_claim] theorem callBy {sortOf : invariant.space.Carrier → Fin count}
    (argument : Syntax.Core.Phrase current (.val state))
    (omitted : scope.omits argument = true) (safe : Safe argument region)
    (holds : ∀ point, invariant (Safe.meaningOn argument region safe point, scope.outer point.val))
    (target : Fin count)
    (sorted : ∀ point, pins point →
      sortOf ⟨(Safe.meaningOn argument region safe point, scope.outer point.val), holds point⟩ =
        target) :
    StepsBy sortOf scope region pins (.force (.app (.var scope.again) argument))
      (Row.single target) := by
  obtain ⟨reads, reading⟩ := Induction.fixChild_call_operator scope invariant argument omitted safe holds
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  rw [reading]
  unfold Within
  rw [Row.charge_single]
  obtain ⟨below, shortfall⟩ := short ⟨_, holds point⟩
  refine ⟨below, ?_⟩
  rw [show (Row.single target : Row count).scale = 1 from rfl, ENNReal.natural_one, ENNReal.one_mul,
    ← sorted point pinned]
  exact shortfall

/-- CALL. A call of `again` at a state of one sort at every pinned point makes
one call of that sort. -/
@[trust_claim] theorem call (argument : Syntax.Core.Phrase current (.val state))
    (omitted : scope.omits argument = true) (safe : Safe argument region)
    (holds : ∀ point, invariant (Safe.meaningOn argument region safe point, scope.outer point.val))
    (target : Fin count)
    (sorted : ∀ point, pins point → sorts.of (Safe.meaningOn argument region safe point) = target) :
    Steps sorts scope invariant region pins (.force (.app (.var scope.again) argument))
      (Row.single target) :=
  callBy argument omitted safe holds target sorted

/-- BIND (environment-aware). A bind that names `again` makes its source's
calls, then its body's on every drawn value, over the product of their scales. -/
@[trust_claim] theorem bindBy {sortOf : invariant.space.Carrier → Fin count}
    {left right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    {sourceRow bodyRow : Row count}
    (sourceSteps : StepsBy sortOf scope region pins source sourceRow)
    (bodySteps : StepsBy sortOf (scope.cons first) (region.extend first)
      (fun point => pins ⟨point.val.2, point.property⟩) body bodyRow) :
    StepsBy sortOf scope region pins (Syntax.Core.Phrase.bind source body)
      (sourceRow.andThen bodyRow) := by
  obtain ⟨sourceReads, sourceWithin⟩ := sourceSteps
  obtain ⟨bodyReads, bodyWithin⟩ := bodySteps
  obtain ⟨reads, reading⟩ :=
    Induction.fixChild_bind_operator scope invariant source body named sourceReads bodyReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  rw [reading]
  unfold Within
  obtain ⟨sourceBelow, sourceShortfall⟩ := sourceWithin bound family short point pinned
  let kernel := Hom.comp
    (((Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
          (Safe.fixRead body (scope.cons first) invariant (region.extend first))).get
        bodyReads).operator
      family)
    (Hom.comp (region.extendMap first) (Space.pair (Hom.identity _) (Hom.constant _ _ point)))
  have fibers : ∀ value, Within bodyRow bound (kernel value) := fun value =>
    bodyWithin bound family short ((region.extendMap first) (value, point)) pinned
  refine ⟨ENNReal.le_trans (SFinite.bind_mass_le _ kernel fun value => (fibers value).1)
      sourceBelow,
    ?_⟩
  show ENNReal.le (ENNReal.mul (natural (sourceRow.scale * bodyRow.scale)) _) _
  rw [ENNReal.natural_mul, ENNReal.mul_assoc, Row.charge_andThen]
  refine ENNReal.le_trans
    (ENNReal.mul_le_mul_left
      (SFinite.bind_shortfall _ kernel (ENNReal.natural_finite bodyRow.scale) fun value =>
        (fibers value).2)
      _)
    ?_
  rw [ENNReal.mul_add]
  refine ENNReal.add_le_add ?_ ?_
  · rw [← ENNReal.mul_assoc, ENNReal.mul_comm (natural sourceRow.scale), ENNReal.mul_assoc]
    exact ENNReal.mul_le_mul_left sourceShortfall _
  · refine ENNReal.mul_le_mul_left ?_ _
    have weighed := ENNReal.mul_le_mul_right sourceBelow (bodyRow.charge bound)
    rw [ENNReal.one_mul] at weighed
    exact weighed

/-- BIND. A bind that names `again` makes its source's calls, then its body's
on every drawn value, over the product of their scales. -/
@[trust_claim] theorem bind {left right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    {sourceRow bodyRow : Row count}
    (sourceSteps : Steps sorts scope invariant region pins source sourceRow)
    (bodySteps : Steps sorts (scope.cons first) invariant (region.extend first)
      (fun point => pins ⟨point.val.2, point.property⟩) body bodyRow) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.bind source body)
      (sourceRow.andThen bodyRow) :=
  bindBy source body named sourceSteps bodySteps

/-- BIND-RETURN (environment-aware). Binding a pure `ret` preserves the bound
value's equality in the continuation's pins without adding calls or scale. -/
@[trust_claim] theorem bindRetBy {sortOf : invariant.space.Carrier → Fin count}
    {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase current (.val first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind (.ret value) body) = false)
    (omitted : scope.omits (Syntax.Core.Phrase.ret value) = true)
    (safe : Safe value region)
    {bodyRow : Row count}
    (bodySteps : StepsBy sortOf (scope.cons first) (region.extend first)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧
        point.val.1 = Safe.meaningOn value region safe ⟨point.val.2, point.property⟩)
      body bodyRow) :
    StepsBy sortOf scope region pins (Syntax.Core.Phrase.bind (.ret value) body) bodyRow := by
  obtain ⟨sourceReads, sourceReading⟩ :=
    Induction.fixChild_own_operator scope invariant (.ret value) omitted (Safe.ret safe)
  obtain ⟨bodyReads, bodyWithin⟩ := bodySteps
  obtain ⟨reads, reading⟩ :=
    Induction.fixChild_bind_operator scope invariant (.ret value) body named sourceReads bodyReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  rw [reading, sourceReading, Safe.ret_apply, Space.Laws.embed_unit, SFinite.pure_bind]
  exact bodyWithin bound family short
    ((region.extendMap first) (Safe.meaningOn value region safe point, point))
    ⟨pinned, rfl⟩

/-- BIND-RETURN. Binding a pure `ret` preserves the bound value's equality in
the continuation's pins without adding calls or scale. -/
@[trust_claim] theorem bindRet {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase current (.val first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind (.ret value) body) = false)
    (omitted : scope.omits (Syntax.Core.Phrase.ret value) = true)
    (safe : Safe value region)
    {bodyRow : Row count}
    (bodySteps : Steps sorts (scope.cons first) invariant (region.extend first)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧
        point.val.1 = Safe.meaningOn value region safe ⟨point.val.2, point.property⟩)
      body bodyRow) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.bind (.ret value) body) bodyRow :=
  bindRetBy value body named omitted safe bodySteps

/-- BIND-LIFT-RETURN (environment-aware). Binding a lifted `ret` preserves the
bound value's equality in the continuation's pins without adding calls or scale. -/
@[trust_claim] theorem bindLiftRetBy {sortOf : invariant.space.Carrier → Fin count}
    {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase current (.val first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind (.lift (.ret value)) body) = false)
    (omitted : scope.omits (Syntax.Core.Phrase.lift (.ret value)) = true)
    (safe : Safe value region)
    {bodyRow : Row count}
    (bodySteps : StepsBy sortOf (scope.cons first) (region.extend first)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧
        point.val.1 = Safe.meaningOn value region safe ⟨point.val.2, point.property⟩)
      body bodyRow) :
    StepsBy sortOf scope region pins (Syntax.Core.Phrase.bind (.lift (.ret value)) body)
      bodyRow := by
  obtain ⟨sourceReads, sourceReading⟩ :=
    Induction.fixChild_own_operator scope invariant (.lift (.ret value)) omitted
      (Safe.lift (Safe.ret safe))
  obtain ⟨bodyReads, bodyWithin⟩ := bodySteps
  obtain ⟨reads, reading⟩ :=
    Induction.fixChild_bind_operator scope invariant (.lift (.ret value)) body named
      sourceReads bodyReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  rw [reading, sourceReading, Safe.lift_apply, Safe.ret_apply]
  change Within bodyRow bound
    (SFinite.bind
      (Space.Monad.Laws.embed .prob _
        (Space.Monad.Laws.unit .prob _ (Safe.meaningOn value region safe point)))
      _)
  rw [Space.Laws.embed_unit, SFinite.pure_bind]
  exact bodyWithin bound family short
    ((region.extendMap first) (Safe.meaningOn value region safe point, point))
    ⟨pinned, rfl⟩

/-- BIND-LIFT-RETURN. Binding a lifted `ret` preserves the bound value's
equality in the continuation's pins without adding calls or scale. -/
@[trust_claim] theorem bindLiftRet {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase current (.val first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind (.lift (.ret value)) body) = false)
    (omitted : scope.omits (Syntax.Core.Phrase.lift (.ret value)) = true)
    (safe : Safe value region)
    {bodyRow : Row count}
    (bodySteps : Steps sorts (scope.cons first) invariant (region.extend first)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧
        point.val.1 = Safe.meaningOn value region safe ⟨point.val.2, point.property⟩)
      body bodyRow) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.bind (.lift (.ret value)) body)
      bodyRow :=
  bindLiftRetBy value body named omitted safe bodySteps

/-- RESCALE. A row's calls and scale may grow by one factor. -/
@[trust_claim] theorem rescale {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {phrase : Syntax.Core.Phrase current (.code grade ty)} {row : Row count}
    (steps : Steps sorts scope invariant region pins phrase row) (factor : Nat) :
    Steps sorts scope invariant region pins phrase
      ⟨fun column => factor * row.calls column, factor * row.scale⟩ := by
  obtain ⟨reads, within⟩ := steps
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  obtain ⟨below, shortfall⟩ := within bound family short point pinned
  refine ⟨below, ?_⟩
  have scaled : (⟨fun column => factor * row.calls column, factor * row.scale⟩ : Row count).charge
        bound = ENNReal.mul (natural factor) (row.charge bound) := by
    unfold Row.charge
    refine Eq.trans ?_ (CommutativeSemiringLaws.finSum_mul_left ENNReal.semiring count _ _)
    refine AdditiveCommutativeMonoidLaws.finSum_congr _ count fun column => ?_
    show ENNReal.mul (natural (factor * _)) _ = ENNReal.mul _ (ENNReal.mul _ _)
    rw [ENNReal.natural_mul, ENNReal.mul_assoc]
  show ENNReal.le (ENNReal.mul (natural (factor * row.scale)) _) _
  rw [scaled, ENNReal.natural_mul, ENNReal.mul_assoc]
  exact ENNReal.mul_le_mul_left shortfall _

/-- CASES. A case split that names `again`, whose scrutinee takes its left side
at every pinned point, makes its left branch's calls. The right branch need
only read. -/
@[trust_claim] theorem casesLeft {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty))
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    (omitted : scope.omits scrutinee = true) (safe : Safe scrutinee region)
    (decided : ∀ point,
      pins point → ∃ value, Safe.meaningOn scrutinee region safe point = .inl value)
    {row otherRow : Row count}
    {otherPins : (region.rightCases (Safe.meaningOn scrutinee region safe)).space.Carrier → Prop}
    (firstSteps : Steps sorts (scope.cons left) invariant
      (region.leftCases (Safe.meaningOn scrutinee region safe))
      (fun point => pins ⟨point.val.2, point.property.1⟩) first row)
    (secondSteps : Steps sorts (scope.cons right) invariant
      (region.rightCases (Safe.meaningOn scrutinee region safe)) otherPins second otherRow) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.sumCases scrutinee first second)
      row := by
  obtain ⟨firstReads, firstWithin⟩ := firstSteps
  obtain ⟨secondReads, _⟩ := secondSteps
  obtain ⟨reads, reading⟩ := Induction.fixChild_cases_operator scope invariant scrutinee first second named
    omitted safe firstReads secondReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  obtain ⟨value, selected⟩ := decided point pinned
  rw [(reading family point).1 value selected]
  exact firstWithin bound family short _ pinned

/-- The right-hand counterpart of `casesLeft`. -/
@[trust_claim] theorem casesRight {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty))
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    (omitted : scope.omits scrutinee = true) (safe : Safe scrutinee region)
    (decided : ∀ point,
      pins point → ∃ value, Safe.meaningOn scrutinee region safe point = .inr value)
    {row otherRow : Row count}
    {otherPins : (region.leftCases (Safe.meaningOn scrutinee region safe)).space.Carrier → Prop}
    (firstSteps : Steps sorts (scope.cons left) invariant
      (region.leftCases (Safe.meaningOn scrutinee region safe)) otherPins first otherRow)
    (secondSteps : Steps sorts (scope.cons right) invariant
      (region.rightCases (Safe.meaningOn scrutinee region safe))
      (fun point => pins ⟨point.val.2, point.property.1⟩) second row) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.sumCases scrutinee first second)
      row := by
  obtain ⟨firstReads, _⟩ := firstSteps
  obtain ⟨secondReads, secondWithin⟩ := secondSteps
  obtain ⟨reads, reading⟩ := Induction.fixChild_cases_operator scope invariant scrutinee first second named
    omitted safe firstReads secondReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  obtain ⟨value, selected⟩ := decided point pinned
  rw [(reading family point).2 value selected]
  exact secondWithin bound family short _ pinned

/-- CASES, either side (environment-aware). A case split that names `again`,
whose scrutinee need not be decided at the pinned points, makes at most the
calls of a row both branches step within: at every point the selected branch is
within it. -/
@[trust_claim] theorem casesEitherBy {sortOf : invariant.space.Carrier → Fin count}
    {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty))
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    (omitted : scope.omits scrutinee = true) (safe : Safe scrutinee region) {row : Row count}
    (firstSteps : StepsBy sortOf (scope.cons left)
      (region.leftCases (Safe.meaningOn scrutinee region safe))
      (fun point => pins ⟨point.val.2, point.property.1⟩) first row)
    (secondSteps : StepsBy sortOf (scope.cons right)
      (region.rightCases (Safe.meaningOn scrutinee region safe))
      (fun point => pins ⟨point.val.2, point.property.1⟩) second row) :
    StepsBy sortOf scope region pins (Syntax.Core.Phrase.sumCases scrutinee first second) row := by
  obtain ⟨firstReads, firstWithin⟩ := firstSteps
  obtain ⟨secondReads, secondWithin⟩ := secondSteps
  obtain ⟨reads, reading⟩ := Induction.fixChild_cases_operator scope invariant scrutinee first second named
    omitted safe firstReads secondReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  cases selected : Safe.meaningOn scrutinee region safe point with
  | inl value =>
      rw [(reading family point).1 value selected]
      exact firstWithin bound family short _ pinned
  | inr value =>
      rw [(reading family point).2 value selected]
      exact secondWithin bound family short _ pinned

/-- CASES, either side. A case split that names `again`, whose scrutinee need
not be decided at the pinned points, makes at most the calls of a row both
branches step within: at every point the selected branch is within it. -/
@[trust_claim] theorem casesEither {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty))
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    (omitted : scope.omits scrutinee = true) (safe : Safe scrutinee region) {row : Row count}
    (firstSteps : Steps sorts (scope.cons left) invariant
      (region.leftCases (Safe.meaningOn scrutinee region safe))
      (fun point => pins ⟨point.val.2, point.property.1⟩) first row)
    (secondSteps : Steps sorts (scope.cons right) invariant
      (region.rightCases (Safe.meaningOn scrutinee region safe))
      (fun point => pins ⟨point.val.2, point.property.1⟩) second row) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.sumCases scrutinee first second)
      row :=
  casesEitherBy scrutinee first second named omitted safe firstSteps secondSteps

/-- A Boolean draw integrates as its two point masses' weighted sum. -/
theorem lintegral_draw (measure : Measure.Measure (Space.Types.space .bool).toMeasurable)
    (function : (Space.Types.space .bool).Carrier → ENNReal) :
    Measure.lintegral measure function =
      ENNReal.add (ENNReal.mul (measure (Measure.Set.singleton false)) (function false))
        (ENNReal.mul (measure (Measure.Set.singleton true)) (function true)) := by
  revert measure
  rw [bool_discrete]
  exact fun measure => Measure.lintegral_bool measure function

/-- SPLIT. A bind that names `again`, of a Boolean draw that never names it and
comes up true with probability `share / total` at every point, makes the true
body's calls with that weight and the false body's with the rest. Both bodies
share one scale. At a total of zero the law premise reads no probability, and
the row's scale of zero fails `check`. -/
@[trust_claim] theorem split {right : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase current (.code .prob .bool))
    (body : Syntax.Core.Phrase (.bool :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    (omitted : scope.omits source = true) (safe : Safe source region) (share total : Nat)
    (bounded : share ≤ total)
    (law : ∀ point,
      ENNReal.mul (natural total)
          ((Safe.meaningOn source region safe point).val.val (Measure.Set.singleton true)) =
        natural share)
    {trueCalls falseCalls : Fin count → Nat} {scale : Nat}
    (onTrue : Steps sorts (scope.cons .bool) invariant (region.extend .bool)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧ point.val.1 = true) body
      ⟨trueCalls, scale⟩)
    (onFalse : Steps sorts (scope.cons .bool) invariant (region.extend .bool)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧ point.val.1 = false) body
      ⟨falseCalls, scale⟩) :
    Steps sorts scope invariant region pins (Syntax.Core.Phrase.bind source body)
      ⟨fun column => share * trueCalls column + (total - share) * falseCalls column,
        total * scale⟩ := by
  obtain ⟨sourceReads, sourceReading⟩ := Induction.fixChild_own_operator scope invariant source omitted safe
  obtain ⟨bodyReads, trueWithin⟩ := onTrue
  obtain ⟨_, falseWithin⟩ := onFalse
  obtain ⟨reads, reading⟩ :=
    Induction.fixChild_bind_operator scope invariant source body named sourceReads bodyReads
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  rw [reading, sourceReading]
  unfold Within
  let drawn := (Safe.meaningOn source region safe point).val.val
  have whole : drawn Measure.Set.univ = ENNReal.one :=
    (Safe.meaningOn source region safe point).val.property.univ_eq_one
  have atTrue :=
    trueWithin bound family short ((region.extendMap .bool) (true, point)) ⟨pinned, rfl⟩
  have atFalse :=
    falseWithin bound family short ((region.extendMap .bool) (false, point)) ⟨pinned, rfl⟩
  -- The draw's two point masses: total·p = share and total·(1 − p) = total − share.
  have parts : ENNReal.add (drawn (Measure.Set.singleton false))
        (drawn (Measure.Set.singleton true)) = ENNReal.one := by
    have weighed := (lintegral_draw drawn fun _ => ENNReal.one).symm.trans
      (Measure.lintegral_const drawn ENNReal.one)
    rw [whole, ENNReal.mul_one, ENNReal.mul_one, ENNReal.mul_one] at weighed
    exact weighed
  have falseLaw : ENNReal.mul (natural total) (drawn (Measure.Set.singleton false)) =
      natural (total - share) := by
    have weighed := congrArg (ENNReal.mul (natural total)) parts
    rw [ENNReal.mul_add, law point, ENNReal.mul_one] at weighed
    have both : ENNReal.add (ENNReal.mul (natural total) (drawn (Measure.Set.singleton false)))
          (natural share) = ENNReal.add (natural (total - share)) (natural share) := by
      rw [weighed, ← ENNReal.natural_add, Nat.sub_add_cancel bounded]
    rw [← ENNReal.add_sub_cancel_right (ENNReal.natural_finite share)
        (left := ENNReal.mul (natural total) _),
      both, ENNReal.add_sub_cancel_right (ENNReal.natural_finite share)]
  -- The bind's mass weighs the two bodies' masses by the draw.
  have massed := SFinite.bind_univ (SFinite.ofProbability (Safe.meaningOn source region safe point))
    (Hom.comp
      (((Safe.fixChild (scope.cons .bool) body (Safe.denoteOn body (region.extend .bool))
            (Safe.fixRead body (scope.cons .bool) invariant (region.extend .bool))).get
          bodyReads).operator
        family)
      (Hom.comp (region.extendMap .bool) (Space.pair (Hom.identity _) (Hom.constant _ _ point))))
  rw [SFinite.ofProbability_val, lintegral_draw] at massed
  refine ⟨?_, ?_⟩
  · show ENNReal.le
      ((SFinite.bind (SFinite.ofProbability (Safe.meaningOn source region safe point)) _).val
        Measure.Set.univ)
      ENNReal.one
    rw [massed, ← parts]
    have onFalse := ENNReal.mul_le_mul_left atFalse.1 (drawn (Measure.Set.singleton false))
    have onTrue := ENNReal.mul_le_mul_left atTrue.1 (drawn (Measure.Set.singleton true))
    rw [ENNReal.mul_one] at onFalse onTrue
    exact ENNReal.add_le_add onFalse onTrue
  · show ENNReal.le
      (ENNReal.mul (natural (total * scale))
        (ENNReal.sub ENNReal.one
          ((SFinite.bind (SFinite.ofProbability (Safe.meaningOn source region safe point)) _).val
            Measure.Set.univ)))
      _
    rw [massed, Row.charge_combine share (total - share) ⟨trueCalls, scale⟩ ⟨falseCalls, scale⟩,
      ENNReal.add_comm (ENNReal.mul (natural share) _)]
    refine ENNReal.le_trans (ENNReal.mul_le_mul_left (ENNReal.sub_pair_le parts) _) ?_
    rw [ENNReal.mul_add, ENNReal.natural_mul]
    refine ENNReal.add_le_add ?_ ?_
    · rw [ENNReal.mul_mul_mul_comm, falseLaw]
      exact ENNReal.mul_le_mul_left atFalse.2 _
    · rw [ENNReal.mul_mul_mul_comm, law point]
      exact ENNReal.mul_le_mul_left atTrue.2 _

/-- SPLIT at a literal flip of `num / den`, whose share needs no law. -/
@[trust_claim] theorem splitFlip {right : Syntax.Type.Grade} {ty : Syntax.Type.Ty} (num den : Nat)
    (positive : 1 ≤ den) (bounded : num ≤ den)
    (body : Syntax.Core.Phrase (.bool :: current) (.code right ty))
    (named : scope.omits (Syntax.Core.Phrase.bind
        (Syntax.Core.Code.flip (Surface.Literal.interval num den positive bounded)) body) = false)
    (omitted : scope.omits
        (Syntax.Core.Code.flip (Surface.Literal.interval num den positive bounded)) = true)
    (safe : Safe
      (Syntax.Core.Code.flip (context := current)
        (Surface.Literal.interval num den positive bounded))
      region)
    {trueCalls falseCalls : Fin count → Nat} {scale : Nat}
    (onTrue : Steps sorts (scope.cons .bool) invariant (region.extend .bool)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧ point.val.1 = true) body
      ⟨trueCalls, scale⟩)
    (onFalse : Steps sorts (scope.cons .bool) invariant (region.extend .bool)
      (fun point => pins ⟨point.val.2, point.property⟩ ∧ point.val.1 = false) body
      ⟨falseCalls, scale⟩) :
    Steps sorts scope invariant region pins
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Code.flip (Surface.Literal.interval num den positive bounded)) body)
      ⟨fun column => num * trueCalls column + (den - num) * falseCalls column, den * scale⟩ :=
  split _ body named omitted safe num den bounded
    (fun point => by rw [flip_true]; exact interval_share num den positive bounded) onTrue onFalse

/-- WEAKEN (environment-aware). A row may grow to more calls at the same scale. -/
@[trust_claim] theorem weaken_rowBy {sortOf : invariant.space.Carrier → Fin count}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {phrase : Syntax.Core.Phrase current (.code grade ty)} {row larger : Row count}
    (steps : StepsBy sortOf scope region pins phrase row) (scaled : row.scale = larger.scale)
    (more : ∀ column, row.calls column ≤ larger.calls column) :
    StepsBy sortOf scope region pins phrase larger := by
  obtain ⟨reads, within⟩ := steps
  refine ⟨reads, fun bound family short point pinned => ?_⟩
  obtain ⟨below, shortfall⟩ := within bound family short point pinned
  refine ⟨below, ?_⟩
  rw [← scaled]
  exact ENNReal.le_trans shortfall
    (ENNReal.finSum_le count fun column =>
      ENNReal.mul_le_mul_right (ENNReal.natural_le (more column)) _)

/-- WEAKEN. A row may grow to more calls at the same scale. -/
@[trust_claim] theorem weaken_row {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {phrase : Syntax.Core.Phrase current (.code grade ty)} {row larger : Row count}
    (steps : Steps sorts scope invariant region pins phrase row) (scaled : row.scale = larger.scale)
    (more : ∀ column, row.calls column ≤ larger.calls column) :
    Steps sorts scope invariant region pins phrase larger :=
  weaken_rowBy steps scaled more

/-! ### Mass one -/

/-- MASS-ONE. A generator whose body steps at every sort within rows that
`Subcritical.check` certifies reaches mass one: `promote` accepts it on every
region where `fix` is safe. -/
@[trust_claim] theorem promote_safe (sorts : Sorts state count)
    {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {region : Safe.Region context} (rows : Fin count → Row count) (witness : Fin count → Nat)
    (certified : Analysis.Subcritical.check count (fun row => (rows row).calls)
        (fun row => (rows row).scale) witness = true)
    (stepsAt : ∀ sort,
      Steps sorts (Safe.FixScope.root state result context) (Safe.Invariant.anyState state region)
        (Safe.Invariant.anyState state region).body (fun point => sorts.of point.val.1 = sort) body
        (rows sort))
    (safe : Safe (.fix init body) region) :
    Safe (Syntax.Core.Code.promote (.fix init body)) region := by
  let invariant := Safe.Invariant.anyState state region
  obtain ⟨reads, _⟩ := stepsAt ⟨0, sorts.positive⟩
  let initSafe := Safe.fix_init safe
  have root : ∀ point,
      invariant ((Safe.denoteOn init region).get initSafe point, point.val) := fun point =>
        point.property
  let operator := Law.fixOperator body invariant reads
  let mass := fun steps point => (SFinite.unroll operator steps point).val Measure.Set.univ
  have within : ∀ steps bound,
      (∀ point,
          ENNReal.le (mass steps point) ENNReal.one ∧
            ENNReal.le (ENNReal.sub ENNReal.one (mass steps point))
              (bound (sorts.of point.val.1))) →
        ∀ point,
          Within (rows (sorts.of point.val.1)) bound
            (SFinite.unroll operator (steps + 1) point) := fun steps bound short point => by
    obtain ⟨_, step⟩ := stepsAt (sorts.of point.val.1)
    exact step bound (SFinite.unroll operator steps) short (invariant.entry point) rfl
  have below : ∀ steps point, ENNReal.le (mass steps point) ENNReal.one := by
    intro steps
    induction steps with
    | zero =>
        intro point
        show ENNReal.le ((SFinite.zero _).val Measure.Set.univ) ENNReal.one
        rw [SFinite.zero_val, Measure.Measure.zero_apply]
        exact ENNReal.zero_le _
    | succ steps previous =>
        exact fun point =>
          (within steps (fun _ => ENNReal.one)
            (fun other => ⟨previous other, ENNReal.sub_le_self _ _⟩) point).1
  refine Law.fix_promote_safe safe invariant initSafe root reads fun point => ?_
  exact Analysis.Subcritical.certifies certified (fun point => sorts.of point.val.1) mass below
    (fun steps bound short point =>
      (within steps bound (fun other => ⟨below steps other, short other⟩) point).2)
    _

/-! ### Ranked recursion -/

universe u v

/-- An `if`'s left case: its condition held. The meaning of `if c then inl x
else inr y` is a `cond`, so a case region's record of the scrutinee gives the
condition's value, as `PathFacts.left_condition` does for syntax. -/
@[trust_claim] theorem cond_left {α : Type u} {β : Type v} {condition : Bool} {first : α}
    {second : β} {value : α} (selected : cond condition (Sum.inl first) (Sum.inr second) = Sum.inl value) :
    condition = true := by
  cases condition
  · cases selected
  · rfl

/-- An `if`'s right case: its condition failed. -/
@[trust_claim] theorem cond_right {α : Type u} {β : Type v} {condition : Bool} {first : α}
    {second : β} {value : β} (selected : cond condition (Sum.inl first) (Sum.inr second) = Sum.inr value) :
    condition = false := by
  cases condition
  · rfl
  · cases selected

/-- The two sorts below a rank on a region: a `(state, environment)` pair ranked
under `top` is sort zero, any other sort one. -/
@[trust_claim] noncomputable def belowOn {α : Type} (lt : α → α → Prop)
    {region : Safe.Region context}
    (rank : (Safe.Invariant.anyState state region).space.Carrier → α) (top : α) :
    (Safe.Invariant.anyState state region).space.Carrier → Fin 2 :=
  fun point => @ite _ (lt (rank point) top) (Classical.propDecidable _) 0 1

/-- The two sorts below a rank: a state ranked under `top` is sort zero, any
other sort one. -/
@[trust_claim] noncomputable def Sorts.below {α : Type} (lt : α → α → Prop)
    (rank : (Space.Types.space state).Carrier → α) (top : α) : Sorts state 2 :=
  ⟨fun value => @ite _ (lt (rank value) top) (Classical.propDecidable _) 0 1, Nat.two_pos⟩

/-- RANKED ON A REGION (R3a). A generator whose body, pinned at each rank that
may depend on both the recursion state and the outer environment in `region`,
calls only pairs of lower rank in a well-founded order reaches mass one on
`region`: the least fixed point has mass one below each rank, so one more
unfolding at that rank has no shortfall. -/
@[trust_claim] theorem promote_ranked_on {α : Type} {lt : α → α → Prop}
    (wellFounded : WellFounded lt) {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {region : Safe.Region context}
    (rank : (Safe.Invariant.anyState state region).space.Carrier → α)
    (rows : α → Row 2) (lower : ∀ top, (rows top).calls 1 = 0)
    (scaled : ∀ top, 0 < (rows top).scale)
    (stepsAt : ∀ top,
      StepsBy (belowOn lt rank top) (Safe.FixScope.root state result context)
        (Safe.Invariant.anyState state region).body
        (fun point => rank ⟨(point.val.1, point.val.2.2), point.property⟩ = top) body (rows top))
    (safe : Safe (.fix init body) region) :
    Safe (Syntax.Core.Code.promote (.fix init body)) region := by
  let invariant := Safe.Invariant.anyState state region
  let initSafe := Safe.fix_init safe
  have root : ∀ point,
      invariant ((Safe.denoteOn init region).get initSafe point, point.val) := fun point =>
        point.property
  refine Safe.promoteOn safe fun point => ?_
  obtain ⟨reads, _⟩ := stepsAt (rank ⟨((Safe.denoteOn init region).get initSafe point, point.val), root point⟩)
  rw [Law.fix_get safe invariant initSafe root reads point]
  let operator := Law.fixOperator body invariant reads
  have read : ∀ top bound (family : SFinite.FamilyHom invariant.space (Space.Types.space result)),
      ShortBy (belowOn lt rank top) family bound →
        ∀ other : invariant.space.Carrier, rank other = top →
          Within (rows top) bound (operator.operator family other) :=
    fun top bound family short other pinned => by
      obtain ⟨_, step⟩ := stepsAt top
      exact step bound family short (invariant.entry other) pinned
  have below : ∀ steps other,
      ENNReal.le ((SFinite.unroll operator steps other).val Measure.Set.univ) ENNReal.one := by
    intro steps
    induction steps with
    | zero =>
        intro other
        show ENNReal.le ((SFinite.zero _).val Measure.Set.univ) ENNReal.one
        rw [SFinite.zero_val, Measure.Measure.zero_apply]
        exact ENNReal.zero_le _
    | succ steps previous =>
        exact fun other =>
          (read (rank other) (fun _ => ENNReal.one) (SFinite.unroll operator steps)
            (fun next => ⟨previous next, ENNReal.sub_le_self _ _⟩) other rfl).1
  have leastBelow : ∀ other,
      ENNReal.le ((SFinite.least operator other).val Measure.Set.univ) ENNReal.one := by
    intro other
    rw [SFinite.least_apply operator other (Space.Types.space result).toMeasurable.univ]
    exact ENNReal.iSup_le fun steps => below steps other
  let bound : Fin 2 → ENNReal := fun sort => if sort = 0 then ENNReal.zero else ENNReal.one
  have uncharged : ∀ top, (rows top).charge bound = ENNReal.zero := by
    intro top
    unfold Row.charge
    refine Eq.trans (AdditiveCommutativeMonoidLaws.finSum_congr _ 2 fun column => ?_)
      (AdditiveCommutativeMonoidLaws.finSum_const_zero _ 2)
    match column with
    | ⟨0, _⟩ =>
        exact (congrArg _ (ite_eq_left (rfl : (⟨0, _⟩ : Fin 2) = 0))).trans (ENNReal.mul_zero _)
    | ⟨1, _⟩ =>
        show ENNReal.mul (natural ((rows top).calls 1)) _ = ENNReal.zero
        rw [lower top, ENNReal.natural_zero, ENNReal.zero_mul]
  have whole : ∀ top, ∀ other : invariant.space.Carrier, rank other = top →
      (SFinite.least operator other).val Measure.Set.univ = ENNReal.one := fun top =>
    wellFounded.induction
      (C := fun top => ∀ other : invariant.space.Carrier, rank other = top →
        (SFinite.least operator other).val Measure.Set.univ = ENNReal.one)
      top fun top earlier other pinned => by
        have short : ShortBy (belowOn lt rank top) (SFinite.least operator) bound := by
          intro next
          refine ⟨leastBelow next, ?_⟩
          by_cases ranked : lt (rank next) top
          · rw [show belowOn lt rank top next = 0 from ite_eq_left ranked,
              earlier _ ranked next rfl, ENNReal.sub_self]
            exact ENNReal.zero_le _
          · rw [show belowOn lt rank top next = 1 from ite_eq_right ranked]
            exact ENNReal.sub_le_self _ _
        have within := read top bound (SFinite.least operator) short other pinned
        rw [SFinite.least_unfold operator] at within
        obtain ⟨atMost, shortfall⟩ := within
        rw [uncharged top, ENNReal.le_zero_iff, ENNReal.mul_eq_zero_iff] at shortfall
        rcases shortfall with flat | gap
        · have positive := ENNReal.natural_positive (scaled top)
          rw [flat] at positive
          exact absurd (ENNReal.le_refl _) positive.2
        · exact ENNReal.le_antisymm atMost (ENNReal.sub_eq_zero_iff_le.mp gap)
  exact ⟨whole _ _ rfl⟩

/-- RANKED. A generator whose body, pinned at each rank, calls only states of
lower rank in a well-founded order reaches mass one: the least fixed point has
mass one below each rank, so one more unfolding at that rank has no shortfall.
The calls may fan out without bound in number or mean, and the order may be
lexicographic. A drift rule cannot replace this one: a margin on the expected
potential bounds the expected number of steps, and a ranked recursion need not
have finitely many on average. On pairs ordered lexicographically, a step from
`(m, n + 1)` to `(m, n)` and from `(m + 1, 0)` to `(m, N)` with `N` of infinite
mean always stops, after infinitely many steps on average. -/
@[trust_claim] theorem promote_ranked {α : Type} {lt : α → α → Prop} (wellFounded : WellFounded lt)
    (rank : (Space.Types.space state).Carrier → α) {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {region : Safe.Region context} (rows : α → Row 2) (lower : ∀ top, (rows top).calls 1 = 0)
    (scaled : ∀ top, 0 < (rows top).scale)
    (stepsAt : ∀ top,
      Steps (Sorts.below lt rank top) (Safe.FixScope.root state result context)
        (Safe.Invariant.anyState state region) (Safe.Invariant.anyState state region).body
        (fun point => rank point.val.1 = top) body (rows top))
    (safe : Safe (.fix init body) region) :
    Safe (Syntax.Core.Code.promote (.fix init body)) region :=
  promote_ranked_on wellFounded (fun point => rank point.val.1) rows lower scaled stepsAt safe

theorem decided_var_ite_true {region : Safe.Region current}
    (boundVar : Syntax.Core.Var current .bool)
    (safe : Safe (Syntax.Core.Phrase.ite (.var boundVar) (.inl (right := .unit) .unit) (.inr .unit))
      region)
    (point : region.space.Carrier)
    (selected : (Space.Types.lookup boundVar).apply point.val = true) :
    ∃ value : (Space.Types.space .unit).Carrier,
      Safe.meaningOn (Syntax.Core.Phrase.ite (.var boundVar) (.inl .unit) (.inr .unit)) region
        safe point = .inl value := by
  refine ⟨(), ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning _
      (Safe.ite (Safe.var boundVar) (Safe.inl Safe.unit) (Safe.inr Safe.unit)) safe point,
    Safe.Values.ite_apply _ _ _ _ (Safe.var boundVar) (Safe.inl Safe.unit) (Safe.inr Safe.unit)
      point.val,
    Safe.Values.var_apply, Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply,
    Safe.Rules.inr_apply _ _ Safe.unit, Safe.Rules.unit_apply]
  change cond ((Space.Types.lookup boundVar).apply point.val) (Sum.inl ()) (Sum.inr ()) = Sum.inl ()
  rw [selected]
  rfl

theorem decided_var_ite_false {region : Safe.Region current}
    (boundVar : Syntax.Core.Var current .bool)
    (safe : Safe (Syntax.Core.Phrase.ite (.var boundVar) (.inl (right := .unit) .unit) (.inr .unit))
      region)
    (point : region.space.Carrier)
    (selected : (Space.Types.lookup boundVar).apply point.val = false) :
    ∃ value : (Space.Types.space .unit).Carrier,
      Safe.meaningOn (Syntax.Core.Phrase.ite (.var boundVar) (.inl .unit) (.inr .unit)) region
        safe point = .inr value := by
  refine ⟨(), ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning _
      (Safe.ite (Safe.var boundVar) (Safe.inl Safe.unit) (Safe.inr Safe.unit)) safe point,
    Safe.Values.ite_apply _ _ _ _ (Safe.var boundVar) (Safe.inl Safe.unit) (Safe.inr Safe.unit)
      point.val,
    Safe.Values.var_apply, Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply,
    Safe.Rules.inr_apply _ _ Safe.unit, Safe.Rules.unit_apply]
  change cond ((Space.Types.lookup boundVar).apply point.val) (Sum.inl ()) (Sum.inr ()) = Sum.inr ()
  rw [selected]
  rfl

theorem sort_of_var (sorts : Sorts state count) {region : Safe.Region current}
    (boundVar : Syntax.Core.Var current state)
    (safe : Safe (Syntax.Core.Phrase.var boundVar) region) (point : region.space.Carrier)
    {sort : Fin count}
    (pinned : sorts.of ((Space.Types.lookup boundVar).apply point.val) = sort) :
    sorts.of (Safe.meaningOn (.var boundVar) region safe point) = sort := by
  rw [Safe.Meaning.meaningOn_eq_meaning _ (Safe.var boundVar) safe point,
    Safe.Values.var_apply]
  exact pinned

theorem sort_of_literal (sorts : Sorts state count) {region : Safe.Region current}
    (form : Syntax.Core.LiteralForm .top state) (value : form.Carrier)
    (safe : Safe (Syntax.Core.Phrase.literal form value) region) (point : region.space.Carrier)
    {sort : Fin count} (eq : sorts.of (Space.Values.literalPoint form value) = sort) :
    sorts.of (Safe.meaningOn (.literal form value) region safe point) = sort := by
  rw [Safe.Meaning.meaningOn_eq_meaning _ (Safe.literal form value) safe point,
    Safe.Rules.literal_apply]
  exact eq

end RePPL.Ch.Meaning.Fix.Generator
