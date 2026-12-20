module

public import RePPL.Ch.Meaning.FirstOrder.Weight
public import RePPL.Inference.Weighted.Observable
public import RePPL.Inference.Weighted.Law
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Weighted

open Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Meaning.Space.Types
open Ch.Meaning.Law Ch.Meaning.Safe.Meaning
open Probability Probability.QuasiBorel
open Probability.Measure (lintegral)
open Probability.Real (ENNReal)
open Core.Law Exact Exact.Encoded.Observable
open Exact.Law.Continuous.Law (IntegralAnswer)
open ComposeQBS

variable {Γ : Ctx} {A B : Ty} {g h : Grade}
  {first : Code Γ g B} {next : Code (B :: Γ) h A}
  {X : QSpace} {encode : Hom X (environment Γ)}

@[trust_claim] theorem samplingLaw_bind
    (initial : LawAnswer (Exact.Law.weightedSamplerAt encode B) first)
    (continuation : LawAnswer (Exact.Law.weightedSamplerAt (Law.extendEncoding B encode) A) next)
    {read : (SFinite.Lane (space A)).Carrier → ENNReal}
    (measurable : Measure.ENNRealMeasurable (SFinite.Lane (space A)).toMeasurable read)
    (x : X.Carrier) :
    lintegral (samplingLaw (Law.bindAt initial continuation) (encode x)).val read =
    lintegral (samplingLaw initial (encode x)).val fun state =>
      lintegral (samplingLaw continuation (state.1, encode x)).val fun draw =>
        read (draw.1, Real.NNReal.mul state.2 draw.2) := by
  obtain ⟨firstSafe, _⟩ := initial.realization
  obtain ⟨nextSafe, _⟩ := continuation.realization
  rw [samplingLaw_eq initial firstSafe, samplingLaw_eq continuation nextSafe,
    samplingLaw_eq _ (weightedBind_safe firstSafe nextSafe)]
  let steps := weightedSteps nextSafe (encode x)
  change lintegral (SFinite.ofProbability (meaning (Compose.weightedBind initial.exhibit continuation.exhibit)
    (weightedBind_safe firstSafe nextSafe) (encode x))).val read = _
  erw [weightedBind_law firstSafe nextSafe, SFinite.ofProbability_bind, SFinite.bind_val,
    Measure.Measure.lintegral_bind _ _ measurable]
  refine Measure.lintegral_congr _ fun lane => ?_
  let attach := Space.pairLeft SFinite.finiteWeightSpace (SFinite.Lane (space A)) lane.2
  let reweight := SFinite.reweightLane (space A)
  change lintegral (SFinite.ofProbability
    ((Hom.comp (Probability.map reweight) (Probability.map attach)) (steps lane.1))).val read = _
  rw [← Probability.map_comp, SFinite.ofProbability_map, SFinite.map_val,
    Measure.lintegral_map _ _ _ measurable]
  rfl

@[trust_claim] theorem samplingLaw_score {weight : Val Γ (.real .nonneg)}
    (safe : Safe weight Measure.Set.univ) (input : (environment Γ).Carrier) :
    samplingLaw (Law.scoreAt (encode := encode) safe) input =
      SFinite.pure (SFinite.Lane (space .unit)) ((), meaning weight safe input) := by
  have weakened : Safe (weight.weaken .unit) Measure.Set.univ := Safe.rename _ _ safe
  let unit : Val Γ .unit := .unit
  let proposal : Code Γ .prob .unit := .ret unit
  have proposalSafe : Safe proposal Measure.Set.univ := Safe.ret Safe.unit
  rw [samplingLaw_eq _ (weightedProgram_safe proposalSafe weakened)]
  change SFinite.ofProbability (meaning (Exact.Tools.weightedProgram proposal (weight.weaken .unit))
    (weightedProgram_safe proposalSafe weakened) input) = _
  erw [weightedProgram_law proposalSafe weakened input, SFinite.ofProbability_map]
  have point : meaning proposal proposalSafe input = Probability.pure (space .unit) () := by
    unfold proposal unit
    rw [Safe.Rules.ret_everywhere_of _ _ Safe.unit, Safe.Rules.unit_apply]
    rfl
  rw [point, SFinite.ofProbability_pure, SFinite.map_pure, densityPair_apply]
  have same : meaning (weight.weaken .unit) weakened ((), input) = meaning weight safe input :=
    Ch.Meaning.Safe.Meaning.rename_at weight safe _ weakened _ _ (fun _ => rfl)
  rw [same]
  rfl

@[trust_claim] theorem samplingLaw_bind_score
    (initial : LawAnswer (Exact.Law.weightedSamplerAt encode B) first)
    {weight : Val (B :: Γ) (.real .nonneg)} (safe : Safe weight Measure.Set.univ)
    {read : (SFinite.Lane (space .unit)).Carrier → ENNReal}
    (measurable : Measure.ENNRealMeasurable (SFinite.Lane (space .unit)).toMeasurable read)
    (x : X.Carrier) :
    lintegral (samplingLaw (Law.bindAt initial (Law.scoreAt safe)) (encode x)).val read =
      lintegral (samplingLaw initial (encode x)).val fun state =>
        read ((), Real.NNReal.mul state.2 (meaning weight safe (state.1, encode x))) := by
  rw [samplingLaw_bind initial (Law.scoreAt safe) measurable]
  apply Measure.lintegral_congr
  intro lane
  rw [samplingLaw_score, SFinite.pure_val]
  let attach := Space.pairLeft SFinite.finiteWeightSpace (SFinite.Lane (space .unit)) lane.2
  exact Measure.lintegral_dirac _ _ (measurable.comp
    (Hom.comp (SFinite.reweightLane (space .unit)) attach).toMeasurable)

@[trust_claim] theorem bind_score_congr
    (initial : LawAnswer (Exact.Law.weightedSamplerAt encode B) first)
    {w v : Val (B :: Γ) (.real .nonneg)}
    (left : Safe w Measure.Set.univ) (right : Safe v Measure.Set.univ)
    (x : X.Carrier) (eq : ∀ b, meaning w left (b, encode x) = meaning v right (b, encode x)) :
    samplingLaw (Law.bindAt initial (Law.scoreAt left)) (encode x) =
      samplingLaw (Law.bindAt initial (Law.scoreAt right)) (encode x) := by
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region measurable
  let domain := (SFinite.Lane (space .unit)).toMeasurable
  have hm := Measure.ENNRealMeasurable.indicator
    (source := domain) (region := region) measurable
    (Measure.ENNRealMeasurable.constant _ ENNReal.one)
  rw [Measure.apply_eq_lintegral_indicator (space := domain) (region := region) _ measurable,
    Measure.apply_eq_lintegral_indicator (space := domain) (region := region) _ measurable,
    samplingLaw_bind_score initial left hm, samplingLaw_bind_score initial right hm]
  exact Measure.lintegral_congr _ fun state => by rw [eq]

@[trust_claim] theorem bind_integral_congr
    {Y : QSpace} {i : Hom Y (environment (B :: Γ))} {f : (space A).Carrier → ENNReal}
    (initial : LawAnswer (Exact.Law.weightedSamplerAt encode B) first)
    (left right : IntegralAnswer i next f) (x : X.Carrier)
    (covers : ∀ b, ∃ y, i y = (b, encode x)) :
    samplingLaw (Law.bindAt initial (Law.scoreAt left.exhibit.safe)) (encode x) =
      samplingLaw (Law.bindAt initial (Law.scoreAt right.exhibit.safe)) (encode x) := by
  apply bind_score_congr
  intro b
  obtain ⟨y, eq⟩ := covers b
  rw [← eq]
  have safe := ((sem_churchLaw_iff next _).mp left.denotation).choose
  exact ENNReal.finite.inj ((IntegralAnswer.integral left safe y).trans
    (IntegralAnswer.integral right safe y).symm)

private theorem reweight {A : Ty} (test : Hom (space A) SFinite.weightSpace)
    (weight : Real.NNReal) (draw : (SFinite.Lane (space A)).Carrier) :
    SFinite.laneTest test (draw.1, Real.NNReal.mul weight draw.2) =
      ENNReal.mul (.finite weight) (SFinite.laneTest test draw) := by
  change ENNReal.mul (.finite (Real.NNReal.mul weight draw.2)) (test draw.1) =
    ENNReal.mul (.finite weight) (ENNReal.mul (.finite draw.2) (test draw.1))
  rw [← ENNReal.finite_mul_finite, ENNReal.mul_assoc]

@[trust_claim] theorem integrateMoments
    (initial : LawAnswer (Exact.Law.weightedSamplerAt encode B) first)
    (continuation : LawAnswer (Exact.Law.weightedSamplerAt (Law.extendEncoding B encode) A) next)
    {weight : Val (B :: Γ) (.real .nonneg)} (safe : Safe weight Measure.Set.univ)
    (test : Hom (space A) SFinite.weightSpace) (x : X.Carrier)
    (mean : ∀ state, ENNReal.finite (meaning weight safe (state, encode x)) =
      lintegral (continuation.target (state, encode x)).val test) :
    let integrated := (samplingLaw (Law.bindAt initial (Law.scoreAt safe)) (encode x)).val
    let full := (samplingLaw (Law.bindAt initial continuation) (encode x)).val
    let score := SFinite.laneTest test
    lintegral integrated (fun draw => ENNReal.finite draw.2) = lintegral full score ∧
    ENNReal.le (lintegral integrated (fun draw => ENNReal.mul (.finite draw.2) (.finite draw.2)))
      (lintegral full (fun draw => ENNReal.mul (score draw) (score draw))) := by
  have hm := SFinite.weight_measurable (SFinite.laneTest test)
  have hw := SFinite.weight_measurable
    (Hom.comp finiteWeight (Space.second (space .unit) (space (.real .nonneg))))
  change Measure.ENNRealMeasurable (SFinite.Lane (space .unit)).toMeasurable
    (fun draw => ENNReal.finite draw.2) at hw
  dsimp only
  constructor
  · rw [samplingLaw_bind_score initial safe hw, samplingLaw_bind initial continuation hm]
    apply Measure.lintegral_congr
    intro lane
    simp only [reweight, ← ENNReal.finite_mul_finite, mean]
    rw [Measure.lintegral_smul _ _ hm]
    exact congrArg (ENNReal.mul _) (expectedTest continuation test (lane.1, x)).symm
  · rw [samplingLaw_bind_score initial safe (hw.mul hw), samplingLaw_bind initial continuation (hm.mul hm)]
    apply Measure.lintegral_mono
    intro lane
    simp only [reweight, ← ENNReal.finite_mul_finite, mean]
    exact conditionalSquare_le continuation test (lane.1, x) (.finite lane.2)

@[trust_claim] theorem integralMean
    {Y : QSpace} {atState : Hom Y (environment (B :: Γ))} {test : Val [A] (.real .nonneg)} {pure : Pure test}
    (continuation : LawAnswer (Exact.Law.weightedSamplerAt (Law.extendEncoding B encode) A) next)
    (answer : IntegralAnswer atState next (lawIntegrand test pure))
    (x : X.Carrier) (covers : ∀ state, ∃ y, atState y = (state, encode x)) :
    ∀ state, ENNReal.finite (answer.exhibit.eval (state, encode x)) =
      lintegral (continuation.target (state, encode x)).val (lawTest test pure) := by
  obtain ⟨safe, _⟩ := (sem_churchLaw_iff next _).mp answer.denotation
  intro state
  obtain ⟨y, eq⟩ := covers state
  rw [continuation.target_of (lawDenotation _ safe), ← eq]
  exact Exact.Law.Continuous.Law.IntegralAnswer.integral answer safe y

end RePPL.Inference.Weighted
