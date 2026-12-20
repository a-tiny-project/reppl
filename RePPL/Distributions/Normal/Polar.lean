module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Surface.Notation
import RePPL.Ch.Syntax.Type.WalkSimp
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.Normal.Polar.Geometry
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Meaning.Safe.Cast
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Promote
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.Values
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Normal.Polar

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Uniform Ch.Carrier.Base Ch.Syntax Ch.Meaning.Space Ch.Carrier.Scalar Ch.Carrier.Space
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

/-- The finite sampler writes its zero fallback explicitly. On the
punctured disk the classifier always selects the certified logarithm. -/
ch def logarithmValue (point : Proposal.pointType) ⊢ ℝ :=
  match toPositive? Proposal.squaredRadius with
  | inl origin => 0
  | inr radius => log radius

private theorem logarithmValue_eq :
    logarithmValue =
      .sumCases (.classify .positive Proposal.squaredRadius) (.rat .all ⟨0, rfl⟩)
        (.log (.var .head)) :=
  rfl

theorem logEnvironment : FirstOrderContext [.real .all, Proposal.pointType] :=
  ⟨.real .all, Proposal.pointOrder, True.intro⟩

theorem scaleEnvironment : FirstOrderContext [.real .all, .real .all, Proposal.pointType] :=
  ⟨.real .all, .real .all, Proposal.pointOrder, True.intro⟩

/-- Divide only on the positive-radius arm; the origin has explicit zero
scale. A successful polar proposal takes the classifier's right arm. -/
ch def scaleArgument (point : Proposal.pointType) (logarithm : ℝ) ⊢ ℝ :=
  match toPositive? (Proposal.squaredRadius point) with
  | inl origin => 0
  | inr radius => (-2 * logarithm) / radius

private theorem scaleArgument_eq :
    scaleArgument =
      .sumCases (.classify .positive (Proposal.squaredRadius.rename (Renaming.weaken (.real .all))))
        (.rat .all ⟨0, rfl⟩)
        (.binary (.div rfl) (.binary (.mul rfl) (.rat .all ⟨-2, rfl⟩) (.var (.tail .head)))
          (.var .head)) :=
  rfl

@[trust_claim] theorem scaleArgument_measurable :
    ValueMeasurable logEnvironment (.real .all) scaleArgument rfl :=
  ValueMeasurable.sumCases .unit (.real .positive)
    (ValueMeasurable.unary (.classify .positive)
      (Proposal.squaredRadius_measurable.rename logEnvironment (Renaming.weaken (.real .all))))
    (ValueMeasurable.literal _ (.real .all) ⟨0, rfl⟩)
    (ValueMeasurable.binary (.div rfl)
      (ValueMeasurable.binary (.mul rfl) (ValueMeasurable.literal _ (.real .all) ⟨-2, rfl⟩)
        (ValueMeasurable.var _ (.tail .head)))
      (ValueMeasurable.var _ .head))

ch def scaledPoint (point : Proposal.pointType) (logarithm : ℝ) (scale : ℝ) ⊢ Proposal.pointType :=
  (point.1 * scale, point.2 * scale)

/-- The polar transform uses certified value operations and an explicit zero
fallback at the origin. It is total for the finite sampler's outcome map. -/
ch def transform (point : Proposal.pointType) ⊢ Prob Proposal.pointType := do
  let logarithm ← pure logarithmValue
  let scale ← pure (toReal (sqrt (toNNReal scaleArgument)))
  return scaledPoint

@[trust_claim] theorem scaledPoint_measurable :
    ValueMeasurable scaleEnvironment Proposal.pointOrder scaledPoint rfl :=
  ValueMeasurable.pair (leftType := .real .all) (rightType := .real .all)
    (ValueMeasurable.binary (.mul rfl)
      (ValueMeasurable.fst (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var scaleEnvironment (.tail (.tail .head))))
      (ValueMeasurable.var scaleEnvironment .head))
    (ValueMeasurable.binary (.mul rfl)
      (ValueMeasurable.snd (leftType := .real .all) (rightType := .real .all)
        (ValueMeasurable.var scaleEnvironment (.tail (.tail .head))))
      (ValueMeasurable.var scaleEnvironment .head))

noncomputable def factor (point : Carrier × Carrier) : Carrier :=
  (Probability.Analysis.sqrt (NNReal.ofReal (div
    (mul (selection.ofRat (-2))
      (Probability.Analysis.Logarithm.logIntegral (Proposal.radius point)))
    (Proposal.radius point)))).val

noncomputable def transformPoint (point : Carrier × Carrier) : Carrier × Carrier :=
  (mul point.1 (factor point), mul point.2 (factor point))

@[trust_claim] theorem factor_measurable : MeasurableMap (Space.product borel borel) borel factor :=
  MeasurableMap.comp
    (monotone_measurable fun _ _ bound =>
      Probability.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))
    (measurable_div
      (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat (-2)))
        (MeasurableMap.comp Probability.Analysis.Logarithm.log_measurable
          Proposal.radius_measurable))
      Proposal.radius_measurable)

@[trust_claim] theorem transformPoint_measurable :
    MeasurableMap (Space.product borel borel) (Space.product borel borel) transformPoint :=
  Space.pair_measurable (measurable_mul (Space.first_measurable borel borel) factor_measurable)
    (measurable_mul (Space.second_measurable borel borel) factor_measurable)

theorem outcomeEnvironment : FirstOrderContext [.sum .unit Proposal.pointType] :=
  ⟨.sum .unit Proposal.pointOrder, True.intro⟩

theorem successEnvironment :
    FirstOrderContext [Proposal.pointType, .sum .unit Proposal.pointType] :=
  ⟨Proposal.pointOrder, .sum .unit Proposal.pointOrder, True.intro⟩

def transformParameters :
    Renaming [Proposal.pointType] [Proposal.pointType, .sum .unit Proposal.pointType]
  | _, .head => .head

/-- The point transform with the tagged outcome still in scope. -/
ch def transformCall (outcome : Option Proposal.pointType) (point : Proposal.pointType) ⊢ Prob Proposal.pointType :=
  transform point

/-- Transform a successful proposal, retaining exhaustion without calling log or root. -/
ch def finish (outcome : Option Proposal.pointType) ⊢ Prob (Option Proposal.pointType) :=
  match outcome with
  | inl exhausted => pure (inl () : Option Proposal.pointType)
  | inr point => do
      let transformed ← transformCall
      return inr transformed

section Bounded

variable (count : Nat)

/-- A finite polar sampler with explicit exhaustion and only Uniform randomness. -/
ch def sample : Prob (Option Proposal.pointType) := do
  let outcome ← Proposal.acceptedPoint count
  finish

end Bounded

/-! ### The proposalAttempt on the new core

One polar proposalAttempt carries its transform inside its accept arm, so the retry
around it needs no transform after the loop. The proposal `(x, y) = (2u - 1,
2v - 1)` and its squared radius `s = x·x + y·y` are values computed once each.
The classifier `toPositive s` rejects `s ≤ 0`, and `r < 1` rejects the
exterior and the unit circle, so the accept arm reads exactly the open
punctured disk, as `gate` does. There `-2·log r / r` is positive, and its one
cast `asPositive` succeeds: it loses no mass anywhere the arm is reached. -/

/-- The value the accept arm casts, with the positive classifyRadius read as nonzero. -/
@[reducible] ch def factorValue (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0)
    (accepted : Unit) ⊢ ℝ :=
  (-2 : ℝ) * log r / toNonzero r

/-- The cast of `-2·log r / r` to the positive reals, at the accepted classifyRadius
`r` beneath the arm's unit binder. -/
ch def scaleCast (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0)
    (accepted : Unit) ⊢ Measure ℝ>0 :=
  match toPositive? factorValue with
  | inl outside => fail
  | inr positive => lift (pure positive)

/-- The transformed point `(x·√q, y·√q)` at the cast `q`. -/
@[reducible] ch def scaled (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0) (accepted : Unit)
    (q : ℝ>0) ⊢ Proposal.pointType :=
  (x * toReal (sqrt q), y * toReal (sqrt q))

/-- Inside the disk: the cast, then the transformed point, accepted. -/
ch def inside (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0)
    (accepted : Unit) ⊢ Measure (Option Proposal.pointType) := do
  let q ← scaleCast
  lift (pure (inr scaled))

/-- At a positive squared classifyRadius `r`: accept below one, reject otherwise. -/
ch def radial (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0) ⊢
    Measure (Option Proposal.pointType) :=
  match (if toReal r < 1 then inr () else inl () : Unit ⊕ Unit) with
  | inl outside => lift (pure (inl () : Option Proposal.pointType))
  | inr accepted => inside

/-- The squared classifyRadius classified: reject `s ≤ 0`, else read its classifyRadius. -/
ch def classified (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) ⊢
    Measure (Option Proposal.pointType) :=
  match toPositive? s with
  | inl outside => lift (pure (inl () : Option Proposal.pointType))
  | inr r => radial

/-- One polar attempt: two uniform draws, the proposal coordinates and their
squared classifyRadius, then the classified accept arm with its transform. Each arm
has mass one, so the attempt promotes to a probability program. -/
@[trust_claim] ch def attempt : Prob (Option Proposal.pointType) :=
  promote (do
    let u ← Proposal.uniformRealSource
    let v ← Proposal.uniformRealSource
    let x ← pure (2 * u - 1)
    let y ← pure (2 * v - 1)
    let s ← pure (x * x + y * y)
    classified)

section Safety

open Probability
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (Region denoteOn)

/-! #### Safety

Every arm of the attempt has mass one: the two rejections and the accept arm
are returns, and the accept arm's cast succeeds because `-2·log r / r` is
positive for `0 < r < 1`. The returns between the draws carry mass one
through, and each draw is a probability, so the attempt promotes everywhere. -/

/-- A lifted probability law has mass one. -/
theorem mass_ofProbability {ty : Ty} (law : QuasiBorel.Probability.Law (Types.space ty)) :
    QuasiBorel.SFinite.mass (Types.space ty) (QuasiBorel.SFinite.ofProbability law) =
      Real.ENNReal.one :=
  (QuasiBorel.SFinite.ofProbability_probability law).univ_eq_one

/-- A probability source bound into a continuation of mass one everywhere has
mass one everywhere. -/
theorem mass_bind_one {context : Ctx} {first result : Ty} (source : Code context .prob first)
    (body : Code (first :: context) .sfin result)
    (safe : Safe (Code.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (one : ∀ point,
      QuasiBorel.SFinite.mass (Types.space result) (Safe.Meaning.meaning body bodySafe point) =
        Real.ENNReal.one)
    (input : (Types.environment context).Carrier) :
    QuasiBorel.SFinite.mass (Types.space result)
        (Safe.Meaning.meaning (Code.bind source body) safe input) = Real.ENNReal.one := by
  have constant : (fun value =>
        QuasiBorel.SFinite.mass (Types.space result)
          (Monad.Laws.embed .sfin (Types.space result)
            (Safe.Meaning.meaning body bodySafe (value, input)))) = fun _ => Real.ENNReal.one :=
    funext fun value => one (value, input)
  refine (Safe.Promote.bind_mass source body safe sourceSafe bodySafe input).trans ?_
  show Measure.lintegral
      (QuasiBorel.SFinite.ofProbability (Safe.Meaning.meaning source sourceSafe input)).val _ = _
  rw [constant, Measure.lintegral_const,
    (QuasiBorel.SFinite.ofProbability_probability _).univ_eq_one, Real.ENNReal.one_mul]

/-- The real uniform draw is safe everywhere. -/
theorem uniformReal_safe {context : Ctx} :
    Safe (Proposal.uniformRealSource (context := context)) Measure.Set.univ :=
  Safe.Meaning.bind_safe (Uniform (context := context)) _ (Safe.prim .uniform Safe.argsNil)
    (by safe)

/-- The accepted point. -/
@[reducible] ch def acceptedValue (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0)
    (accepted : Unit) (q : ℝ>0) ⊢ Option Proposal.pointType :=
  inr (x * toReal (sqrt q), y * toReal (sqrt q))

theorem factorValue_safe
    (region : Region
      [.unit, .real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]) :
    Safe (Val.classify .positive factorValue) region := (by safe)

theorem accepted_safe
    (region : Region [.real .positive, .unit, .real .positive, .real .all, .real .all, .real .all,
      .real .all, .real .all]) : Safe (Phrase.lift (Phrase.ret acceptedValue)) region := (by safe)

theorem inside_safe
    (region : Region
      [.unit, .real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]) :
    Safe inside region :=
  Safe.Cast.bind_cast_safe (Val.classify .positive factorValue) (.lift (.ret acceptedValue))
    (factorValue_safe region) (accepted_safe _)

/-- A rejection: the lifted return of the unit tag. -/
theorem rejected_safe {context : Ctx} (region : Region context) :
    Safe (Phrase.lift (Phrase.ret (.inl .unit : Val context (.sum .unit Proposal.pointType))))
      region := (by safe)

/-- The gate on `r < 1`. -/
@[reducible] ch def below (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) (r : ℝ>0) ⊢ Option Unit :=
  if toReal r < 1 then inr () else inl ()

theorem below_safe
    (region : Region
      [.real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]) :
    Safe below region := (by safe)

theorem radial_safe
    (region : Region
      [.real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]) :
    Safe radial region :=
  Safe.sumCases (below_safe region) (rejected_safe _) (inside_safe _)

/-- The classifier of the squared classifyRadius. -/
@[reducible] ch def classifyRadius (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) (s : ℝ) ⊢ Option (ℝ>0) :=
  toPositive? s

theorem classifyRadius_safe
    (region : Region [.real .all, .real .all, .real .all, .real .all, .real .all]) :
    Safe classifyRadius region := (by safe)

theorem classified_safe
    (region : Region [.real .all, .real .all, .real .all, .real .all, .real .all]) :
    Safe classified region :=
  Safe.sumCases (classifyRadius_safe region) (rejected_safe _) (radial_safe _)

/-- A rejection reads as the Dirac law at the unit tag. -/
private theorem rejected_apply {context : Ctx} (point : (Types.environment context).Carrier) :
    Safe.Meaning.meaning
        (Phrase.lift (Phrase.ret (.inl .unit : Val context (.sum .unit Proposal.pointType))))
        (rejected_safe _) point =
      QuasiBorel.SFinite.ofProbability (QuasiBorel.Probability.pure _ (Sum.inl ())) := by
  rw [Safe.Rules.lift_ret_apply _ _ (Safe.inl Safe.unit), Safe.Rules.inl_apply _ _ Safe.unit,
    Safe.Rules.unit_apply]
  exact (QuasiBorel.SFinite.ofProbability_pure _).symm

/-- The gate reads its comparison of the squared radius with one. -/
private theorem below_apply
    (point : (Types.environment
      [.real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]).Carrier) :
    Safe.Meaning.meaning below (below_safe _) point =
      bif base.lt point.1.val (base.rat 1) then Sum.inr () else Sum.inl () := by
  simp (disch := safe) only [meaning_simps]
  rfl

/-- The classifier reads the squared radius's positive cast. -/
private theorem classifyRadius_apply
    (point : (Types.environment
      [.real .all, .real .all, .real .all, .real .all, .real .all]).Carrier) :
    Safe.Meaning.meaning classifyRadius (classifyRadius_safe _) point =
      base.classify .positive point.1.val := by
  simp (disch := safe) only [meaning_simps]
  rfl

open Probability.Real.Construction.Dedekind in

/-- On `(0, 1)` the factor `-2·log r / r` is positive. -/
theorem factorValue_positive {value : selection.Carrier} (positive : lt zero value)
    (belowOne : lt value one) :
    lt zero
      (div (mul (selection.ofRat (-2)) (Probability.Analysis.Logarithm.logIntegral value))
        value) := by
  have strict := Probability.Analysis.Logarithm.log_strict value one positive belowOne
  rw [Probability.Analysis.Logarithm.log_one] at strict
  have negated : lt zero (neg (Probability.Analysis.Logarithm.logIntegral value)) := by
    rw [← neg_zero]
    exact neg_lt_neg_iff.mpr strict
  rw [ofRat_neg, neg_mul, ← mul_neg]
  exact div_positive (mul_positive ofRat_two_positive negated) positive

/-- Where the cast succeeds, the accept arm is the Dirac law at the accepted
value. -/
private theorem inside_accept
    (point : (Types.environment
      [.unit, .real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]).Carrier)
    (scale : (Types.space (.real .positive)).Carrier)
    (read : Safe.Meaning.meaning (Val.classify .positive factorValue) (factorValue_safe _) point =
      .inr scale) :
    Safe.Meaning.meaning inside (inside_safe _) point =
      QuasiBorel.SFinite.pure _ (Safe.Meaning.meaning acceptedValue (by safe) (scale, point)) := by
  have cast := Safe.Cast.bind_cast_get (Val.classify .positive factorValue)
    (.lift (.ret acceptedValue)) (factorValue_safe Measure.Set.univ) (accepted_safe _)
    ⟨point, trivial⟩
  have readOn : Safe.meaningOn (Val.classify .positive factorValue) Measure.Set.univ
        (factorValue_safe Measure.Set.univ) ⟨point, trivial⟩ = .inr scale :=
    (Safe.Meaning.meaning_apply _ _ _).symm.trans read
  simp only [← Safe.meaningOn_eq_get] at cast
  rw [readOn] at cast
  dsimp only at cast
  rw [Safe.Meaning.meaning_apply]
  refine cast.trans
    ((congrArg (fun law => Monad.Laws.embed Grade.sfin _ law)
        ((Safe.Meaning.meaningOn_eq_meaning _
            (by safe) _ _).trans (Safe.Rules.lift_ret_apply _ _ (by safe) _))).trans
      ?_)
  rfl

/-- Below one, the accept arm has mass one: its cast succeeds. -/
theorem inside_mass
    (point : (Types.environment
      [.unit, .real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]).Carrier)
    (belowOne : lt point.2.1.val one) :
    QuasiBorel.SFinite.mass (Types.space (.sum .unit Proposal.pointType))
        (Safe.Meaning.meaning inside (inside_safe _) point) = Real.ENNReal.one := by
  have positive := factorValue_positive point.2.1.property belowOne
  have read : Safe.Meaning.meaning (Val.classify .positive factorValue) (factorValue_safe _) point =
      .inr ⟨_, positive⟩ := by
    simp (disch := safe) only [meaning_simps]
    exact toPositive_of_positive positive
  rw [inside_accept point _ read, ← QuasiBorel.SFinite.ofProbability_pure]
  exact mass_ofProbability _

/-- At a positive squared classifyRadius the radial arm has mass one: it rejects at
`r ≥ 1` and accepts below one. -/
theorem radial_mass
    (point : (Types.environment
      [.real .positive, .real .all, .real .all, .real .all, .real .all, .real .all]).Carrier) :
    QuasiBorel.SFinite.mass (Types.space (.sum .unit Proposal.pointType))
        (Safe.Meaning.meaning radial (radial_safe _) point) = Real.ENNReal.one := by
  refine (congrArg (QuasiBorel.SFinite.mass _)
      (Safe.Meaning.sumCases_everywhere below _ inside (radial_safe _) (below_safe _)
        (rejected_safe _) (inside_safe _) point)).trans
    ?_
  rw [Operations.sumCases_apply, below_apply point]
  by_cases belowOne : lt point.1.val one
  · have holds : base.lt point.1.val (base.rat 1) = true := by
      show boolIndicator (fun value => lt value (selection.ofRat 1)) point.1.val = true
      simp only [boolIndicator, decide_eq_true_eq]
      rw [ofRat_one]
      exact belowOne
    rw [holds]
    exact inside_mass ((), point) belowOne
  · have fails : base.lt point.1.val (base.rat 1) = false := by
      show boolIndicator (fun value => lt value (selection.ofRat 1)) point.1.val = false
      simp only [boolIndicator, decide_eq_false_iff_not]
      rw [ofRat_one]
      exact belowOne
    rw [fails]
    exact (congrArg (QuasiBorel.SFinite.mass _) (rejected_apply _)).trans (mass_ofProbability _)

/-- The classified arm has mass one everywhere: it rejects at `s ≤ 0`. -/
theorem classified_mass
    (point : (Types.environment
      [.real .all, .real .all, .real .all, .real .all, .real .all]).Carrier) :
    QuasiBorel.SFinite.mass (Types.space (.sum .unit Proposal.pointType))
        (Safe.Meaning.meaning classified (classified_safe _) point) = Real.ENNReal.one := by
  refine (congrArg (QuasiBorel.SFinite.mass _)
      (Safe.Meaning.sumCases_everywhere classifyRadius _ radial (classified_safe _)
        (classifyRadius_safe _) (rejected_safe _) (radial_safe _) point)).trans
    ?_
  rw [Operations.sumCases_apply]
  by_cases positive : lt zero point.1.val
  · have read : Safe.Meaning.meaning classifyRadius (classifyRadius_safe _) point =
        .inr ⟨point.1.val, positive⟩ :=
      (classifyRadius_apply point).trans (toPositive_of_positive positive)
    rw [read]
    exact radial_mass (⟨point.1.val, positive⟩, point)
  · have read : Safe.Meaning.meaning classifyRadius (classifyRadius_safe _) point = .inl () :=
      (classifyRadius_apply point).trans (toPositive_of_not_positive positive)
    rw [read]
    exact (congrArg (QuasiBorel.SFinite.mass _) (rejected_apply _)).trans (mass_ofProbability _)

/-- The squared classifyRadius `x·x + y·y`. -/
@[reducible] ch def radiusValue (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) ⊢ ℝ := x * x + y * y

/-- The first proposal coordinate `2·u - 1`, at the first draw. -/
@[reducible] ch def firstCoordinate (u : ℝ) (v : ℝ) ⊢ ℝ := 2 * u - 1

/-- The second proposal coordinate `2·v - 1`, at the second draw. -/
@[reducible] ch def secondCoordinate (u : ℝ) (v : ℝ) (x : ℝ) ⊢ ℝ := 2 * v - 1

/-- The squared classifyRadius and the arm. -/
@[reducible] ch def radiusBody (u : ℝ) (v : ℝ) (x : ℝ) (y : ℝ) ⊢
    Measure (Option Proposal.pointType) := do
  let s ← pure radiusValue
  classified

/-- The second coordinate, then the rest. -/
@[reducible] ch def secondBody (u : ℝ) (v : ℝ) (x : ℝ) ⊢ Measure (Option Proposal.pointType) := do
  let y ← pure secondCoordinate
  radiusBody

/-- The first coordinate, then the rest. -/
@[reducible] ch def firstBody (u : ℝ) (v : ℝ) ⊢ Measure (Option Proposal.pointType) := do
  let x ← pure firstCoordinate
  secondBody

/-- The second draw, then the rest. -/
@[reducible] ch def drawnBody (u : ℝ) ⊢ Measure (Option Proposal.pointType) := do
  let v ← Proposal.uniformRealSource
  firstBody

/-- Both draws, then the rest. -/
@[reducible] ch def attemptBody : Measure (Option Proposal.pointType) := do
  let u ← Proposal.uniformRealSource
  drawnBody

theorem radiusValue_safe : Safe radiusValue Measure.Set.univ := (by safe)

theorem firstCoordinate_safe : Safe firstCoordinate Measure.Set.univ := (by safe)

theorem secondCoordinate_safe : Safe secondCoordinate Measure.Set.univ := (by safe)

theorem radiusBody_safe : Safe radiusBody Measure.Set.univ :=
  Safe.Meaning.bind_safe (.ret radiusValue) classified (Safe.ret radiusValue_safe)
    (classified_safe _)

theorem secondBody_safe : Safe secondBody Measure.Set.univ :=
  Safe.Meaning.bind_safe (.ret secondCoordinate) radiusBody (Safe.ret secondCoordinate_safe)
    (Safe.safe_restrict radiusBody (fun _ _ => trivial) radiusBody_safe)

theorem firstBody_safe : Safe firstBody Measure.Set.univ :=
  Safe.Meaning.bind_safe (.ret firstCoordinate) secondBody (Safe.ret firstCoordinate_safe)
    (Safe.safe_restrict secondBody (fun _ _ => trivial) secondBody_safe)

theorem drawnBody_safe : Safe drawnBody Measure.Set.univ :=
  Safe.Meaning.bind_safe Proposal.uniformRealSource firstBody uniformReal_safe
    (Safe.safe_restrict firstBody (fun _ _ => trivial) firstBody_safe)

theorem attemptBody_safe : Safe attemptBody Measure.Set.univ :=
  Safe.Meaning.bind_safe Proposal.uniformRealSource drawnBody uniformReal_safe
    (Safe.safe_restrict drawnBody (fun _ _ => trivial) drawnBody_safe)

/-- A return of a pure value carries its continuation's mass one through. -/
theorem ret_mass {context : Ctx} {bound : Ty} (value : Val context bound)
    (body : Code (bound :: context) .sfin (.sum .unit Proposal.pointType))
    (safe : Safe (Code.bind (Phrase.ret value) body) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (one : ∀ point,
      QuasiBorel.SFinite.mass (Types.space (.sum .unit Proposal.pointType))
          (Safe.Meaning.meaning body bodySafe point) = Real.ENNReal.one)
    (input : (Types.environment context).Carrier) :
    QuasiBorel.SFinite.mass (Types.space (.sum .unit Proposal.pointType))
        (Safe.Meaning.meaning (Code.bind (Phrase.ret value) body) safe input) = Real.ENNReal.one :=
  (congrArg (QuasiBorel.SFinite.mass _)
      (Safe.Equations.bind_ret_apply value body safe valueSafe bodySafe input)).trans
    (one _)

theorem attemptBody_mass (input : (Types.environment []).Carrier) :
    QuasiBorel.SFinite.mass (Types.space (.sum .unit Proposal.pointType))
        (Safe.Meaning.meaning attemptBody attemptBody_safe input) = Real.ENNReal.one :=
  mass_bind_one Proposal.uniformRealSource drawnBody attemptBody_safe uniformReal_safe
    drawnBody_safe
    (mass_bind_one Proposal.uniformRealSource firstBody drawnBody_safe uniformReal_safe
      firstBody_safe
      (ret_mass firstCoordinate secondBody firstBody_safe firstCoordinate_safe secondBody_safe
        (ret_mass secondCoordinate radiusBody secondBody_safe secondCoordinate_safe radiusBody_safe
          (ret_mass radiusValue classified radiusBody_safe radiusValue_safe (classified_safe _)
            classified_mass))))
    input

/-- One polar attempt is safe everywhere: every arm has mass one. -/
@[trust_claim] theorem attempt_safe : Safe attempt Measure.Set.univ :=
  Safe.promote attemptBody_safe fun input => ⟨attemptBody_mass input⟩

end Safety

/-- Extend the deterministic transform to an outcome, preserving the failure tag. -/
noncomputable def outcomeMap : Unit ⊕ (Carrier × Carrier) → Unit ⊕ (Carrier × Carrier) :=
  Sum.map id transformPoint

@[trust_claim] theorem outcomeMap_measurable :
    MeasurableMap (Space.sum (Space.discrete Unit) (Space.product borel borel))
      (Space.sum (Space.discrete Unit) (Space.product borel borel)) outcomeMap :=
  MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit)) transformPoint_measurable

def pointValue (point : Proposal.pointType.denote base) : Carrier × Carrier :=
  (point.1.val, point.2.val)

theorem pointValue_measurable :
    MeasurableMap Proposal.pointOrder.space (Space.product borel borel) pointValue :=
  Space.product_map (real_inclusion_measurable .all) (real_inclusion_measurable .all)

noncomputable def refinedTransform (point : Proposal.pointType.denote base) :
    Proposal.pointType.denote base :=
  Proposal.pointLift (transformPoint (pointValue point))

theorem refinedTransform_measurable :
    MeasurableMap Proposal.pointOrder.space Proposal.pointOrder.space refinedTransform :=
  MeasurableMap.comp Proposal.pointLift_measurable
    (MeasurableMap.comp transformPoint_measurable pointValue_measurable)

noncomputable def refinedOutcomeMap :
    (.sum .unit Proposal.pointType : Ty).denote base →
      (.sum .unit Proposal.pointType : Ty).denote base :=
  Sum.map id refinedTransform

theorem refinedOutcomeMap_measurable :
    MeasurableMap
      (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space
      (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space
      refinedOutcomeMap :=
  MeasurableMap.sum_map (MeasurableMap.identity _) refinedTransform_measurable

noncomputable def liftedOutcomeMap :
    Unit ⊕ (Carrier × Carrier) → (.sum .unit Proposal.pointType : Ty).denote base :=
  fun outcome => Proposal.attemptLift (outcomeMap outcome)

theorem liftedOutcomeMap_measurable :
    MeasurableMap (Space.sum (Space.discrete Unit) (Space.product borel borel))
      (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space
      liftedOutcomeMap :=
  MeasurableMap.comp Proposal.attemptLift_measurable outcomeMap_measurable

section Kernel

open Probability
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Safe (Region denoteOn)

/-! ### The new-core attempt's kernel

At every pair of draws the classified arm is the Dirac law at the old
attempt's outcome, the disk test followed by the transform
(`classified_apply`). So every reading of the attempt is the proposal law
tagged by the disk and transformed (`attempt_kernel`), the old attempt's
kernel pushed through `outcomeMap`. -/

/-- The disk test accepts a point inside the disk. -/
theorem select_inside {point : Carrier × Carrier} (inside : Proposal.disk point) :
    Proposal.select point = .inr point := by
  simp [Proposal.select, inside]

/-- The disk test rejects a point outside the disk. -/
theorem select_outside {point : Carrier × Carrier} (outside : ¬Proposal.disk point) :
    Proposal.select point = .inl () := by
  simp [Proposal.select, outside]

/-- Below one, the accept arm is the Dirac law at the transformed point. -/
theorem inside_apply (first second : Carrier)
    (rest : (Types.environment [.real .all, .real .all]).Carrier)
    (positive : lt zero (Proposal.radius (first, second)))
    (belowOne : lt (Proposal.radius (first, second)) one) :
    Safe.Meaning.meaning inside (inside_safe _)
        ((),
          (⟨_, positive⟩,
            (Carrier.Stock.Real.realLift (Proposal.radius (first, second)),
              (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, rest))))) =
      QuasiBorel.SFinite.pure _
        (Sum.inr (Proposal.pointLift (transformPoint (first, second))) :
          (.sum .unit Proposal.pointType : Ty).denote base) := by
  have factorPositive := factorValue_positive positive belowOne
  have read : Safe.Meaning.meaning (Val.classify .positive factorValue) (factorValue_safe _)
        ((),
          (⟨_, positive⟩,
            (Carrier.Stock.Real.realLift (Proposal.radius (first, second)),
              (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, rest))))) =
      .inr ⟨_, factorPositive⟩ := by
    simp (disch := safe) only [meaning_simps]
    exact toPositive_of_positive factorPositive
  rw [inside_accept _ _ read]
  refine congrArg (QuasiBorel.SFinite.pure _) ?_
  simp (disch := safe) only [meaning_simps]
  rfl

/-- At a squared classifyRadius, the classified arm is the Dirac law at the disk test
followed by the transform. -/
theorem classified_apply (first second : Carrier)
    (rest : (Types.environment [.real .all, .real .all]).Carrier) :
    Safe.Meaning.meaning classified (classified_safe _)
        (Carrier.Stock.Real.realLift (Proposal.radius (first, second)),
          (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, rest))) =
      QuasiBorel.SFinite.pure _ (liftedOutcomeMap (Proposal.select (first, second))) := by
  refine (Safe.Meaning.sumCases_everywhere classifyRadius _ radial (classified_safe _)
      (classifyRadius_safe _) (rejected_safe _) (radial_safe _) _).trans
    ?_
  rw [Operations.sumCases_apply]
  by_cases positive : lt zero (Proposal.radius (first, second))
  · have read : Safe.Meaning.meaning classifyRadius (classifyRadius_safe _)
          (Carrier.Stock.Real.realLift (Proposal.radius (first, second)),
            (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, rest))) =
        .inr ⟨_, positive⟩ := (classifyRadius_apply _).trans (toPositive_of_positive positive)
    rw [read]
    refine (Safe.Meaning.sumCases_everywhere below _ inside (radial_safe _) (below_safe _)
        (rejected_safe _) (inside_safe _) _).trans
      ?_
    rw [Operations.sumCases_apply,
      below_apply (⟨_, positive⟩,
        (Carrier.Stock.Real.realLift (Proposal.radius (first, second)),
          (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, rest))))]
    by_cases belowOne : lt (Proposal.radius (first, second)) one
    · have holds : base.lt (Proposal.radius (first, second)) (base.rat 1) = true := by
        show boolIndicator (fun value => lt value (selection.ofRat 1))
            (Proposal.radius (first, second)) = true
        simp only [boolIndicator, decide_eq_true_eq]
        rw [ofRat_one]
        exact belowOne
      rw [holds, select_inside (And.intro positive belowOne)]
      exact inside_apply first second rest positive belowOne
    · have fails : base.lt (Proposal.radius (first, second)) (base.rat 1) = false := by
        show boolIndicator (fun value => lt value (selection.ofRat 1))
            (Proposal.radius (first, second)) = false
        simp only [boolIndicator, decide_eq_false_iff_not]
        rw [ofRat_one]
        exact belowOne
      rw [fails, select_outside fun inside => belowOne (And.right inside)]
      exact (rejected_apply _).trans (QuasiBorel.SFinite.ofProbability_pure _)
  · have read : Safe.Meaning.meaning classifyRadius (classifyRadius_safe _)
          (Carrier.Stock.Real.realLift (Proposal.radius (first, second)),
            (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, rest))) =
        .inl () := (classifyRadius_apply _).trans (toPositive_of_not_positive positive)
    rw [read, select_outside fun inside => positive (And.left inside)]
    exact (rejected_apply _).trans (QuasiBorel.SFinite.ofProbability_pure _)

/-- An outcome read on the first-order carrier is itself. -/
theorem toAtomic_outcome (outcome : (.sum .unit Proposal.pointType : Ty).denote base) :
    Comparison.toAtomic (FirstOrder.sum .unit Proposal.pointOrder) outcome = outcome := by
  rcases outcome with _ | ⟨_, _⟩ <;> rfl

/-- After both draws, every reading of the rest is the Dirac law at the old
attempt's outcome, transformed. -/
theorem firstBody_kernel (first second : Carrier) :
    (⟨firstBody_safe⟩ : Safe.FirstOrder.FirstOrderInterpretation Proposal.twoRealEnvironment
          (.sum .unit Proposal.pointOrder) firstBody).kernel
        (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, ())) =
      Measure.dirac _
        (liftedOutcomeMap (Proposal.select (Proposal.squareMap (first, second)))) := by
  let toSecond : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.real .all) Proposal.twoRealEnvironment)
      (.sum .unit Proposal.pointOrder) secondBody := ⟨secondBody_safe⟩
  let toRadius : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.real .all)
        (FirstOrderContext.cons (FirstOrder.real .all) Proposal.twoRealEnvironment))
      (.sum .unit Proposal.pointOrder) radiusBody := ⟨radiusBody_safe⟩
  let toArm : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.real .all)
        (FirstOrderContext.cons (FirstOrder.real .all)
          (FirstOrderContext.cons (FirstOrder.real .all) Proposal.twoRealEnvironment)))
      (.sum .unit Proposal.pointOrder) classified := ⟨classified_safe _⟩
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind (FirstOrder.real .all) rfl _
      toSecond _).trans
    ?_
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind (FirstOrder.real .all) rfl
      toSecond toRadius _).trans
    ?_
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind (FirstOrder.real .all) rfl
      toRadius toArm _).trans
    ?_
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply]
  simp only [phrase_eval, Var.get, BinaryOp.eval]
  refine (congrArg
      (Meaning.FirstOrder.Values.lawMeasure .sfin (FirstOrder.sum .unit Proposal.pointOrder))
      (classified_apply (sub (mul (selection.ofRat 2) first) (selection.ofRat 1))
        (sub (mul (selection.ofRat 2) second) (selection.ofRat 1))
        (Carrier.Stock.Real.realLift second, (Carrier.Stock.Real.realLift first, ())))).trans
    ?_
  rw [Meaning.FirstOrder.Values.lawMeasure_eq]
  refine (Measure.map_dirac _ _ _).trans ?_
  refine congrArg (Measure.dirac _) ((toAtomic_outcome _).trans ?_)
  rw [ofRat_one]
  rfl

/-- Every reading of the attempt is the proposal law tagged by the disk and
transformed: the old attempt's kernel pushed through `outcomeMap`. -/
@[trust_claim] theorem attempt_kernel
    (a : Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) attempt) :
    a.kernel () =
      (Proposal.proposalLaw.map Proposal.select Proposal.select_measurable).map liftedOutcomeMap
        liftedOutcomeMap_measurable := by
  let body : Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) attemptBody := ⟨attemptBody_safe⟩
  let drawn : Safe.FirstOrder.FirstOrderInterpretation Proposal.realEnvironment
      (.sum .unit Proposal.pointOrder) drawnBody := ⟨drawnBody_safe⟩
  let rest : Safe.FirstOrder.FirstOrderInterpretation Proposal.twoRealEnvironment
      (.sum .unit Proposal.pointOrder) firstBody := ⟨firstBody_safe⟩
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_promote_apply a body ()).trans ?_
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (FirstOrder.real .all) body drawn
      (),
    Proposal.uniformReal_lift]
  erw [Measure.bind_map]
  rw [Proposal.proposalLaw, Measure.map_comp, Measure.map_comp, Proposal.unitSquare, Measure.prod,
    Measure.semiproduct, Measure.map_bind]
  refine congrArg (Measure.bind restrictedUnit) (Kernel.ext fun first => ?_)
  simp only [Kernel.precomp_apply]
  rw [Kernel.map_apply, Kernel.attach_apply, Kernel.const_apply, Measure.map_comp,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (FirstOrder.real .all) drawn rest
      (Carrier.Stock.Real.realLift first, ()),
    Proposal.uniformReal_lift]
  erw [Measure.bind_map]
  refine Eq.trans ?_ (Measure.bind_deterministic _ _ _)
  refine congrArg (Measure.bind restrictedUnit) (Kernel.ext fun second => ?_)
  simp only [Kernel.precomp_apply, Kernel.deterministic_apply]
  exact firstBody_kernel first second

end Kernel

private theorem mapped_failure
    (measure : Measure
      (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space) :
    (measure.map refinedOutcomeMap refinedOutcomeMap_measurable)
        (Sum.elim Set.univ (fun _ => False)) = measure (Sum.elim Set.univ (fun _ => False)) := by
  rw [Measure.map_apply _ _ _
      (show (.sum .unit Proposal.pointOrder : FirstOrder
          (.sum .unit Proposal.pointType)).space.Measurable
        (Sum.elim Set.univ (fun _ => False))
        from ⟨(Space.discrete Unit).univ, Proposal.pointOrder.space.empty⟩)]
  apply congrArg measure
  funext outcome
  cases outcome <;> rfl

private theorem mapped_success
    (measure : Measure
      (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space) :
    (measure.map refinedOutcomeMap refinedOutcomeMap_measurable).comap
        (MeasurableEmbedding.inr (Space.discrete Unit) Proposal.pointOrder.space) =
      (measure.comap (MeasurableEmbedding.inr (Space.discrete Unit) Proposal.pointOrder.space)).map
        refinedTransform refinedTransform_measurable := by
  apply Measure.ext
  intro region measurable
  erw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit)
      Proposal.pointOrder.space).image_measurable region measurable),
    Measure.map_apply _ _ _ measurable,
    Measure.comap_apply _ _ (refinedTransform_measurable measurable)]
  apply congrArg measure
  apply Set.ext
  intro outcome
  cases outcome with
  | inl value => simp [Set.preimage, Set.image, refinedOutcomeMap]
  | inr point =>
      simp [Set.preimage, Set.image, refinedOutcomeMap]
      constructor
      · intro member
        exact ⟨point, member, rfl⟩
      · rintro ⟨input, member, same⟩
        cases Sum.inr.inj same
        exact member

/-- Every reading of the new-core proposalAttempt accepts the proposal law on the
disk, pushed through the polar transform. -/
@[trust_claim] theorem attempt_acceptedLaw
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) attempt) :
    Kernel.accepted a.kernel () =
      ((Proposal.proposalLaw.restrict Proposal.disk).map transformPoint
          transformPoint_measurable).map
        Proposal.pointLift Proposal.pointLift_measurable := by
  unfold Kernel.accepted
  rw [Kernel.comap_apply, attempt_kernel a]
  apply Measure.ext
  intro region measurable
  erw [Measure.comap_apply _ _ measurable,
    Measure.map_apply _ _ _ ((MeasurableEmbedding.inr (Space.discrete Unit)
      Proposal.pointOrder.space).image_measurable region measurable),
    Measure.map_apply _ _ _ (liftedOutcomeMap_measurable
      ((MeasurableEmbedding.inr (Space.discrete Unit) Proposal.pointOrder.space).image_measurable region measurable)),
    Measure.map_apply _ _ _ measurable,
    Measure.map_apply _ _ _ (Proposal.pointLift_measurable measurable),
    Measure.restrict_apply _ _ (transformPoint_measurable (Proposal.pointLift_measurable measurable))]
  apply congrArg Proposal.proposalLaw
  apply Set.ext
  intro point
  classical
  by_cases inside : Proposal.disk point <;>
    simp [Set.preimage, Set.image, Set.inter, Proposal.select, inside, liftedOutcomeMap, outcomeMap, Proposal.attemptLift]

/-- Every reading of the new-core proposalAttempt accepts the proposal law's mass of
the disk. -/
@[trust_claim] theorem attempt_acceptedMass
    (a : Meaning.Safe.FirstOrder.FirstOrderInterpretation Proposal.emptyEnvironment
      (.sum .unit Proposal.pointOrder) attempt) :
    Kernel.accepted a.kernel () Set.univ = Proposal.proposalLaw Proposal.disk := by
  refine (congrArg (fun measure : Measure Proposal.pointOrder.space => measure Set.univ)
      (attempt_acceptedLaw a)).trans
    ?_
  rw [Measure.map_apply _ _ _ Proposal.pointOrder.space.univ, Set.preimage_univ,
    Measure.map_apply _ _ _ (Space.product borel borel).univ, Set.preimage_univ]
  exact Measure.restrict_apply_univ _ _

/-- The exact ideal limiting output law of accepted polar transformations. -/
@[trust_claim] noncomputable def limitingLaw : Measure (Space.product borel borel) :=
  Acceptance.acceptedLimit.map transformPoint transformPoint_measurable

@[trust_claim] theorem limitingLaw_probability : Measure.IsProbability limitingLaw :=
  Acceptance.acceptedLimit_probability.map transformPoint transformPoint_measurable

/-- The limiting output is the polar transform of normalized planar volume on the punctured disk. -/
@[trust_claim] theorem limitingLaw_volume :
    limitingLaw =
      (Measure.normalize (Geometry.planeVolume.restrict Proposal.disk)
          Geometry.disk_normalizable).map
        transformPoint transformPoint_measurable :=
  congrArg
    (fun measure : Measure (Space.product borel borel) =>
      measure.map transformPoint transformPoint_measurable)
    Geometry.acceptedLimit_volume

section Law

open Meaning (Safe)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-! ### The law side

A reading of the finite source runs the bounded retry, then transforms an
accepted point and keeps exhaustion. Its accepted part is the retry's finite
prefix pushed through the transform, and its exhaustion mass is the rejection
mass to the budget. Conditioned on success at a positive budget it draws the
limiting law. -/

/-- The deterministic transform is safe at every point, using the total
classifier fallback forms in its values. -/
@[trust_claim] theorem transform_safe : Safe transform Set.univ :=
  Safe.build transform Proposal.pointOrder

/-- Both branches of the finite sampler's finish are safe everywhere. -/
@[trust_claim] theorem finish_safe : Safe finish Set.univ :=
  Safe.build finish (.sum .unit Proposal.pointOrder)

private theorem logarithmValue_eval (point : Carrier × Carrier) :
    logarithmValue.eval base rfl (Proposal.pointLift point, ()) =
      Carrier.Stock.Real.realLift
        (Probability.Analysis.Logarithm.logIntegral (Proposal.radius point)) := by
  apply Subtype.ext
  classical
  dsimp only [Proposal.radius]
  simp only [logarithmValue_eq, Proposal.squaredRadius, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, Var.get, base, Proposal.pointLift, Carrier.Stock.Real.realLift]
  by_cases positive : lt zero (add (mul point.1 point.1) (mul point.2 point.2))
  · erw [classify_of_holds positive]
  · erw [classify_of_not_holds positive,
      Probability.Analysis.Logarithm.log_of_nonpositive _ (not_lt_iff_le.mp positive), ofRat_zero]

private theorem scaleArgument_eval (point : Carrier × Carrier) (logarithm : Carrier) :
    scaleArgument.eval base rfl
        (Carrier.Stock.Real.realLift logarithm, (Proposal.pointLift point, ())) =
      Carrier.Stock.Real.realLift (div (mul (selection.ofRat (-2)) logarithm)
        (add (mul point.1 point.1) (mul point.2 point.2))) := by
  apply Subtype.ext
  classical
  simp only [scaleArgument_eq, Proposal.squaredRadius, phrase_walk, Renaming.weaken, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, Var.get, base, Proposal.pointLift, Carrier.Stock.Real.realLift]
  by_cases positive : lt zero (add (mul point.1 point.1) (mul point.2 point.2))
  · erw [classify_of_holds positive]
  · have nonnegative : le zero (add (mul point.1 point.1) (mul point.2 point.2)) := by
      have right := (add_le_add_left_iff (shift := mul point.1 point.1)).mpr (mul_self_nonnegative point.2)
      simp only [add_zero] at right
      exact le_trans (mul_self_nonnegative point.1) right
    have zeroRadius : (add (mul point.1 point.1) (mul point.2 point.2)) = zero := le_antisymm (not_lt_iff_le.mp positive) nonnegative
    erw [classify_of_not_holds positive, zeroRadius, div_eq_mul_inverse, inverse_zero,
      mul_zero, ofRat_zero]

/-- Every reading of the transform is the Dirac law at the exact polar function. -/
@[trust_claim] theorem transform_kernel
    (t : FirstOrderInterpretation Proposal.pointEnvironment Proposal.pointOrder transform)
    (point : Carrier × Carrier) :
    t.kernel (Proposal.pointLift point, ()) =
      Measure.dirac Proposal.pointOrder.space (Proposal.pointLift (transformPoint point)) := by
  refine (FirstOrderInterpretation.kernel_bind_point (.real .all) t
      (FirstOrderInterpretation.ret rfl) ⟨Safe.build _ Proposal.pointOrder⟩
      (FirstOrderInterpretation.kernel_ret_eval (value := logarithmValue) rfl _ _)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_bind_point (.real .all) _
      (FirstOrderInterpretation.ret rfl) (FirstOrderInterpretation.ret rfl)
      (FirstOrderInterpretation.kernel_ret_eval
        (value := .widen rfl (.sqrt rfl (.clamp scaleArgument))) rfl _ _)).trans
    ?_
  refine (FirstOrderInterpretation.kernel_ret_eval (value := scaledPoint) rfl _ _).trans ?_
  rw [logarithmValue_eval]
  simp only [scaledPoint, phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval]
  apply congrArg (Measure.dirac Proposal.pointOrder.space)
  apply Prod.ext <;> apply Subtype.ext
  · change mul point.1 (Probability.Analysis.sqrt (NNReal.ofReal (NNReal.ofReal
      (scaleArgument.eval base rfl (Carrier.Stock.Real.realLift (Probability.Analysis.Logarithm.logIntegral (Proposal.radius point)),
        (Proposal.pointLift point, ()))).val).toReal)).val = mul point.1 (factor point)
    rw [NNReal.ofReal_toReal, scaleArgument_eval]
    rfl
  · change mul point.2 (Probability.Analysis.sqrt (NNReal.ofReal (NNReal.ofReal
      (scaleArgument.eval base rfl (Carrier.Stock.Real.realLift (Probability.Analysis.Logarithm.logIntegral (Proposal.radius point)),
        (Proposal.pointLift point, ()))).val).toReal)).val = mul point.2 (factor point)
    rw [NNReal.ofReal_toReal, scaleArgument_eval]
    rfl

/-- Every reading of the finish keeps exhaustion and transforms exactly the accepted payload. -/
@[trust_claim] theorem finish_kernel
    (f : FirstOrderInterpretation outcomeEnvironment (.sum .unit Proposal.pointOrder) finish)
    (outcome : (.sum .unit Proposal.pointType : Ty).denote base) :
    f.kernel (outcome, ()) =
      Measure.dirac
        (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space
        (refinedOutcomeMap outcome) := by
  let succeeded : FirstOrderInterpretation successEnvironment (.sum .unit Proposal.pointOrder)
      (.bind (transform.rename transformParameters) (.ret (.inr (.var .head)))) :=
    ⟨Safe.Meaning.bind_safe _ _ (Safe.rename transform transformParameters transform_safe)
        (by safe)⟩
  refine (FirstOrderInterpretation.kernel_sumCases_apply .unit Proposal.pointOrder f
      (FirstOrderInterpretation.ret rfl) succeeded (by exact rfl) (outcome, ())).trans
    ?_
  simp only [phrase_eval, Var.get]
  cases outcome with
  | inl value =>
      cases value
      refine (FirstOrderInterpretation.kernel_ret_eval (by exact rfl) _ _).trans ?_
      simp only [phrase_eval] <;> rfl
  | inr point =>
      obtain ⟨⟨first, firstProperty⟩, ⟨second, secondProperty⟩⟩ := point
      change succeeded.kernel (Proposal.pointLift (first, second), (Sum.inr (Proposal.pointLift (first, second)), ())) = _
      let point := Proposal.pointLift (first, second)
      let t : FirstOrderInterpretation Proposal.pointEnvironment Proposal.pointOrder transform :=
        ⟨transform_safe⟩
      change succeeded.kernel (point, (Sum.inr point, ())) = _
      refine (FirstOrderInterpretation.kernel_bind_ret
          (Γ := [Proposal.pointType, .sum .unit Proposal.pointType]) Proposal.pointOrder
          (pure := by exact rfl) (i := succeeded) (k := FirstOrderInterpretation.ret rfl)
          (ρ := (point, (Sum.inr point, ()))) (measurable := by
            simp only [phrase_eval, Var.get]
            exact MeasurableMap.inr (Space.discrete Unit) Proposal.pointOrder.space)).trans ?_
      erw [FirstOrderInterpretation.kernel_rename_apply _ t]
      change (t.kernel (point, ())).map _ _ = _
      rw [transform_kernel]
      refine (Measure.map_dirac _ _ _).trans ?_
      simp only [phrase_eval, Var.get] <;> rfl

/-- The finite source is safe at every supplied budget, including zero. -/
@[trust_claim] theorem sample_safe (count : Nat) : Safe (sample count) Set.univ :=
  Safe.Meaning.bind_safe _ _ (Proposal.acceptedPoint_safe count) finish_safe

/-- Every reading of the finite source pushes every reading of its bounded retry
through the deterministic stage. -/
@[trust_claim] theorem sample_kernel {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample count))
    (r : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Proposal.acceptedPoint count)) :
    s.kernel () = (r.kernel ()).map refinedOutcomeMap refinedOutcomeMap_measurable := by
  refine (FirstOrderInterpretation.kernel_bind_apply (.sum .unit Proposal.pointOrder) s
      ⟨finish_safe⟩ ()).trans
    ?_
  refine Eq.trans ?_ (Measure.bind_deterministic _ refinedOutcomeMap refinedOutcomeMap_measurable)
  refine congrArg (Measure.bind _) (Kernel.ext fun outcome => ?_)
  rw [Kernel.precomp_apply, finish_kernel]
  rfl

/-- At zero source budget, the whole finite sampler is the exhausted point
mass. No transform branch or proposal draw is needed. -/
@[trust_claim] theorem sample_zero
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample 0)) :
    s.kernel () =
      Measure.dirac
        (.sum .unit Proposal.pointOrder : FirstOrder (.sum .unit Proposal.pointType)).space
        (Sum.inl ()) := by
  let a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt := ⟨Proposal.proposalAttempt_safe⟩
  let r : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Proposal.acceptedPoint 0) := ⟨Proposal.acceptedPoint_safe 0⟩
  rw [sample_kernel s r, Proposal.acceptedPoint_kernel r a,
    FirstOrderInterpretation.kernel_retryWithinAt_zero (o := Proposal.pointOrder) a ()]
  exact Measure.map_dirac _ _ _

/-- The successful output submeasure of every reading is the polar pushforward
of the accepted retry points of every reading of the bounded retry. -/
@[trust_claim] theorem sample_acceptedRetry {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample count))
    (r : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Proposal.acceptedPoint count)) :
    Kernel.accepted s.kernel () =
      (Kernel.accepted r.kernel ()).map refinedTransform refinedTransform_measurable := by
  unfold Kernel.accepted
  rw [Kernel.comap_apply, Kernel.comap_apply, sample_kernel s r]
  exact mapped_success _

/-- Every reading of the finite source accepts the retry's finite prefix, pushed
through the polar transform. -/
@[trust_claim] theorem sample_acceptedLaw {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample count))
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    Kernel.accepted s.kernel () =
      (Kernel.prefixApproximant
          (Kernel.score (Kernel.rejection a.kernel) (Kernel.rejection_measurable a.kernel))
          (Kernel.accepted a.kernel) count ()).map
        refinedTransform refinedTransform_measurable := by
  let r : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Proposal.acceptedPoint count) := ⟨Proposal.acceptedPoint_safe count⟩
  rw [sample_acceptedRetry s r, Proposal.acceptedPoint_accepted r a]

/-- Every reading of the finite source exhausts with the rejection mass to the
budget: the transform keeps the failure tag. -/
@[trust_claim] theorem sample_exhaustedLaw {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample count))
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    s.kernel () (Sum.elim Set.univ (fun _ => False)) =
      ENNReal.pow (Kernel.rejection a.kernel ()) count := by
  let r : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (Proposal.acceptedPoint count) := ⟨Proposal.acceptedPoint_safe count⟩
  rw [sample_kernel s r]
  exact (mapped_failure _).trans (Proposal.acceptedPoint_exhaustedLaw r a)

/-- At every reading, the observable failure probability is at most (15/16)^count. -/
@[trust_claim] theorem sample_exhaustion_lawBound {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample count))
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    ENNReal.le (s.kernel () (Sum.elim Set.univ (fun _ => False)))
      (ENNReal.pow (ENNReal.ofReal (selection.ofRat (Rat.divInt 15 16))) count) :=
  (sample_exhaustedLaw s a).symm ▸ Acceptance.rawExhaustion_lawBound a count

/-- At a positive budget every reading's accepted part is normalizable. -/
@[trust_claim] theorem sample_lawNormalizable {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample (count + 1))) : Measure.IsNormalizable (Kernel.accepted s.kernel ()) := by
  let a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt := ⟨Proposal.proposalAttempt_safe⟩
  rw [sample_acceptedLaw s a]
  exact (Kernel.retry_prefix_normalizable _ _ _
      (FirstOrderInterpretation.retry_conservative (o := Proposal.pointOrder) a) count ()
      (Acceptance.rawAttempt_lawAccepts a ())).map
    refinedTransform refinedTransform_measurable

/-- Conditioned on success at a positive budget, every reading of the finite
source draws the limiting law. -/
@[trust_claim] theorem sample_normalize_limit {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample (count + 1))) :
    Measure.normalize (Kernel.accepted s.kernel ()) (sample_lawNormalizable s) =
      limitingLaw.map Proposal.pointLift Proposal.pointLift_measurable := by
  let a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt := ⟨Proposal.proposalAttempt_safe⟩
  have defined := Kernel.retry_prefix_normalizable (Kernel.rejection a.kernel)
    (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
    (FirstOrderInterpretation.retry_conservative (o := Proposal.pointOrder) a) count ()
    (Acceptance.rawAttempt_lawAccepts a ())
  have limit : Measure.normalize _ defined =
      Acceptance.acceptedLimit.map Proposal.pointLift Proposal.pointLift_measurable :=
    (Kernel.normalize_retry_prefix_eq_normalize_exit (Kernel.rejection a.kernel)
        (Kernel.rejection_measurable a.kernel) (Kernel.accepted a.kernel)
        (FirstOrderInterpretation.retry_conservative (o := Proposal.pointOrder) a) count ()
        (Acceptance.rawAttempt_lawAccepts a ())).trans
      (Acceptance.acceptedLimit_attemptLaw a).symm
  refine (Measure.normalize_congr (sample_acceptedLaw s a) _
      (defined.map refinedTransform refinedTransform_measurable)).trans
    ?_
  rw [Measure.normalize_map _ defined, limit, Measure.map_comp, limitingLaw, Measure.map_comp]
  rfl

/-- At every reading, conditional successful output is the exact polar pushforward
of the normalized acceptance law of every reading of one proposalAttempt. -/
@[trust_claim] theorem sample_normalize_attemptLaw {count : Nat}
    (s : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      (sample (count + 1)))
    (a : FirstOrderInterpretation Proposal.emptyEnvironment (.sum .unit Proposal.pointOrder)
      Proposal.proposalAttempt) :
    Measure.normalize (Kernel.accepted s.kernel ()) (sample_lawNormalizable s) =
      (Measure.normalize (Kernel.accepted a.kernel ())
          (Acceptance.rawAttempt_lawNormalizable a)).map
        refinedTransform refinedTransform_measurable := (sample_normalize_limit s).trans (by
  rw [← Acceptance.acceptedLimit_attemptLaw a, Measure.map_comp, limitingLaw, Measure.map_comp]
  rfl)

end Law

end RePPL.Distributions.Normal.Polar
