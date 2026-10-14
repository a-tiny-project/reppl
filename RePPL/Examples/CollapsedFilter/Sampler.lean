import RePPL.Examples.CollapsedFilter.Mixture
import RePPL.Ag.Memo.Collapse

set_option autoImplicit false

/-! # The collapsed filter

Appendix D's mixture is the table of means after the urn (`mixture_joint`), so
Unit A's collapse answers it. The urn weighed by the used keys' masses is a
weighted sampler of the collapsed allocation (`urnAnswer`): importance sampling
with the urn as the proposal. `memReconstruct` then draws the occupied tables'
posterior means, and the view reads the seating and those means off the draw
(`viewAnswer`). `collapsedFilter` is the assembled weighted sampler of the
mixture.
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag RePPL.Ag.Templates
open Problib Problib.QuasiBorel

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-- A weighted point is the Dirac law at the point scaled by the weight. -/
theorem weightedLane_apply {space : QSpace} (point : space.Carrier) (weight : SFinite.finiteWeightSpace.Carrier) :
    SFinite.weightedLane space (point, weight) =
      SFinite.scale space (Real.ENNReal.finite weight, SFinite.pure space point) :=
  (SFinite.pure_bind point (Hom.comp (SFinite.weightedLane space)
    (Space.pair (Hom.identity space) (Hom.constant space _ weight)))).symm.trans
    (bind_weightedLane (SFinite.pure space point) weight)

/-! ### The urn as probability code -/

section Draw

variable {context : Ctx} {n : Nat} (draw : Code (.list .nat :: context) .prob (.product .nat .unit))

/-- One item's seat as probability code. -/
def drawStep (item : Fin n) : Code (Assignment n :: context) .prob (Assignment n) :=
  Phrase.bind (left := .prob) (right := .prob) (draw.subst (seatingSubst item)) (.ret (seated item))

/-- The urn over the first `count` items as probability code. -/
def drawUpTo : Nat → Code context .prob (Assignment n)
  | 0 => .ret (.tabulate (.nat 0))
  | count + 1 => if below : count < n then
      Phrase.bind (left := .prob) (right := .prob) (drawUpTo count) (drawStep draw ⟨count, below⟩)
    else drawUpTo count

variable {draw} (drawI : Interpretable draw)

include drawI in
theorem drawUpTo_interpretable : ∀ count, Interpretable (drawUpTo draw (n := n) count)
  | 0 => by parts
  | count + 1 => by
    rw [drawUpTo]
    split
    · exact ⟨drawUpTo_interpretable count, drawI.subst _ (seatingSubst_images _), seated_interpretable _⟩
    · exact drawUpTo_interpretable count

include drawI in
/-- The urn as probability code has the urn's law, when its chooser lifts the draw. -/
theorem drawUpTo_law {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)}
    (chooserI : Interpretable chooser) (lifted : chooser = .lift draw) (outer : (environment context).Carrier) :
    ∀ count, count ≤ n →
      Laws.embed .prob _ (interpret (drawUpTo draw (n := n) count) (drawUpTo_interpretable drawI count) outer) =
        Laws.embed .sfin _ (interpret (urnUpTo chooser count) (urnUpTo_interpretable chooserI count) outer)
  | 0, _ => by subst lifted; rfl
  | count + 1, fits => by
    subst lifted
    have below : count < n := fits
    let item : Fin n := ⟨count, below⟩
    have drawn : drawUpTo draw (count + 1) =
        Phrase.bind (left := .prob) (right := .prob) (drawUpTo draw count) (drawStep draw item) := by
      rw [drawUpTo]
      split <;> first | rfl | contradiction
    have urnStep : urnUpTo (.lift draw) (count + 1) =
        Phrase.bind (left := .sfin) (right := .sfin) (urnUpTo (.lift draw) count) (seatStep (.lift draw) item) := by
      unfold urnUpTo
      rw [take_finRange_succ below]
      exact chainCode_append _ _ _ _
    have stepI : Interpretable (drawStep draw item) :=
      ⟨drawI.subst _ (seatingSubst_images item), seated_interpretable item⟩
    have drawnI : Interpretable (Phrase.bind (left := .prob) (right := .prob) (drawUpTo draw count)
      (drawStep draw item)) := ⟨drawUpTo_interpretable drawI count, stepI⟩
    have seatedI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) (urnUpTo (.lift draw) count)
      (seatStep (.lift draw) item)) := ⟨urnUpTo_interpretable chooserI count, seatStep_interpretable chooserI item⟩
    refine (congrArg (fun law => Laws.embed .prob _ (law outer)) (interpret_eq_of drawn _ drawnI)).trans
      (Eq.trans ?_ (congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of urnStep _ seatedI)).symm)
    rw [show Laws.embed .prob _ (interpret _ drawnI outer) = _ from
        interpret_bind_embed (left := .prob) (right := .prob) _ _ drawnI outer,
      show Laws.embed .sfin _ (interpret _ seatedI outer) = _ from
        interpret_bind_embed (left := .sfin) (right := .sfin) _ _ seatedI outer,
      drawUpTo_law chooserI rfl outer count (Nat.le_of_lt below)]
    refine SFinite.bind_congr rfl fun assignment => ?_
    change Laws.embed .prob _ (interpret (drawStep draw item) stepI (assignment, outer)) =
      Laws.embed .sfin _ (interpret (seatStep (.lift draw) item) seatedI.2 (assignment, outer))
    exact congrArg (fun law => Laws.embed .sfin _ (law (assignment, outer)))
      (interpret_lift_bind (draw.subst (seatingSubst item)) (.ret (seated item)) stepI)

end Draw

/-! ### Importance sampling the collapsed allocation -/

section Urn

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context n result}
  {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)} (chooserI : Interpretable chooser)
  {draw : Code (.list .nat :: context) .prob (.product .nat .unit)} (drawI : Interpretable draw)
  (lifted : chooser = .lift draw)
  (mass : Continuous.Law.IntegralAnswer (Hom.identity _) b.localScored fun _ => Real.ENNReal.one)

/-- Seat every item by the urn, then weigh the seating by the used keys' masses. -/
def urnSampler (draw : Code (.list .nat :: context) .prob (.product .nat .unit))
    (massValue : Val (.nat :: Assignment n :: context) .nnreal) : Code context .prob (.product (Assignment n) .nnreal) :=
  Phrase.bind (left := .prob) (right := .prob) (drawUpTo draw n)
    (.ret (.pair (.var .head) (MemoBlock.collapsedWeight massValue)))

include chooserI drawI lifted in
/-- The urn weighed by the used keys' masses is a weighted sampler of the
collapsed allocation: importance sampling with the urn as the proposal. -/
noncomputable def urnAnswer : Answer (churchLawSubject context .sfin (Assignment n))
    (weightedSamplerRequest context (Assignment n)) (collapsedSource (allocation := urnUpTo chooser n) mass) where
  exhibit := urnSampler draw mass.exhibit.value
  ledger := mass.ledger
  holds := by
    have massI := Interpretable.of_pure mass.exhibit.executable
    have weighI : Interpretable (Phrase.ret (context := Assignment n :: context)
      (.pair (.var .head) (MemoBlock.collapsedWeight mass.exhibit.value))) :=
      ⟨True.intro, MemoBlock.collapsedWeight_interpretable massI⟩
    have samplerI : Interpretable (urnSampler draw mass.exhibit.value) :=
      ⟨drawUpTo_interpretable drawI n, weighI⟩
    have blockI := MemoBlock.collapsedBlock_interpretable massI
    have liftI : Interpretable (Phrase.lift (Phrase.ret (Phrase.var (context := Assignment n :: context) .head))) :=
      True.intro
    have sourceI : Interpretable (collapsedSource (allocation := urnUpTo chooser n) mass) :=
      ⟨urnUpTo_interpretable chooserI n, blockI⟩
    refine ⟨_, _, lawDenotation _ sourceI, fun input => ?_, ⟨samplerI, rfl⟩⟩
    change SFinite.bind (Laws.embed .prob _ (interpret _ samplerI input)) (SFinite.weightedLane _) =
      Laws.embed .sfin _ (interpret _ sourceI input)
    rw [show Laws.embed .prob _ (interpret _ samplerI input) = _ from
        interpret_bind_embed (left := .prob) (right := .prob) _ _ samplerI input,
      show Laws.embed .sfin _ (interpret _ sourceI input) = _ from
        interpret_bind_embed (left := .sfin) (right := .sfin) _ _ sourceI input,
      drawUpTo_law drawI chooserI lifted input n (Nat.le_refl n), SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun assignment => ?_
    change SFinite.bind (Laws.embed .prob _ (interpret _ weighI (assignment, input))) (SFinite.weightedLane _) =
      Laws.embed .sfin _ (interpret (MemoBlock.collapsedBlock mass.exhibit.value) blockI (assignment, input))
    rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind,
      show Laws.embed .sfin _ (interpret _ blockI (assignment, input)) = _ from interpret_score_bind _ _ blockI _,
      show interpret ((Phrase.lift (Phrase.ret (Phrase.var .head))).weaken .unit) blockI.2 ((), (assignment, input)) =
        interpret _ liftI (assignment, input) from interpret_rename_at _ liftI _ _ _ _ (fun _ => rfl),
      interpret_lift_ret]
    exact weightedLane_apply _ _

end Urn

/-! ### Viewing a weighted sampler -/

section View

variable {context : Ctx} {source target : Ty}

/-- The view reads the first component of a weighted point. -/
def weightedSubst : Substitution (source :: context) (.product source .nnreal :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail boundVar => .var (.tail boundVar)

/-- Draw from a weighted sampler and view the point, keeping the weight. -/
def viewSampler (sampler : Code context .prob (.product source .nnreal)) (view : Val (source :: context) target) :
    Code context .prob (.product target .nnreal) :=
  Phrase.bind (left := .prob) (right := .prob) sampler
    (.ret (.pair (view.subst weightedSubst) (.projectSecond (.var .head))))

/-- A weighted sampler of code, viewed, is a weighted sampler of code whose law
is the first code's viewed. -/
noncomputable def viewAnswer {code : Code context .sfin source} {viewed : Code context .sfin target}
    {view : Val (source :: context) target} (viewI : Interpretable view) (codeI : Interpretable code)
    (codeViewI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) code (.lift (.ret view))))
    (viewedI : Interpretable viewed)
    (same : ∀ input, Laws.embed .sfin _ (interpret viewed viewedI input) =
      Laws.embed .sfin _ (interpret _ codeViewI input))
    (answer : Answer (churchLawSubject context .sfin source) (weightedSamplerRequest context source) code) :
    Answer (churchLawSubject context .sfin target) (weightedSamplerRequest context target) viewed where
  exhibit := viewSampler answer.exhibit view
  ledger := answer.ledger
  holds := by
    obtain ⟨samplerI, sampled⟩ := answer.realization
    have satisfied := answer.satisfaction
    rw [answer.target_of (lawDenotation _ codeI), sampled] at satisfied
    have retI : Interpretable (Phrase.ret (.pair (view.subst (weightedSubst (context := context)))
      (.projectSecond (.var .head)))) := ⟨viewI.subst _ fun boundVar => by cases boundVar <;> parts, True.intro⟩
    have viewSamplerI : Interpretable (viewSampler answer.exhibit view) := ⟨samplerI, retI⟩
    have liftI : Interpretable (Phrase.lift (Phrase.ret view)) := viewI
    refine ⟨_, _, lawDenotation _ viewedI, fun input => ?_, ⟨viewSamplerI, rfl⟩⟩
    change SFinite.bind (Laws.embed .prob _ (interpret _ viewSamplerI input)) (SFinite.weightedLane _) =
      Laws.embed .sfin _ (interpret viewed viewedI input)
    rw [same, show Laws.embed .prob _ (interpret _ viewSamplerI input) = _ from
        interpret_bind_embed (left := .prob) (right := .prob) _ _ viewSamplerI input,
      show Laws.embed .sfin _ (interpret _ codeViewI input) = _ from
        interpret_bind_embed (left := .sfin) (right := .sfin) _ _ codeViewI input]
    refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law _) (satisfied input))
    rw [SFinite.bind_assoc, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun ⟨point, weight⟩ => ?_
    change SFinite.bind (Laws.embed .prob _ (interpret _ retI ((point, weight), input))) (SFinite.weightedLane _) =
      SFinite.bind (SFinite.weightedLane _ (point, weight))
        (Hom.comp (Laws.embed .sfin _) (Hom.comp (interpret _ liftI) (Space.pair (Hom.identity _)
          (Hom.constant _ _ input))))
    rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind,
      show interpret (Phrase.pair (view.subst weightedSubst) (Phrase.projectSecond (Phrase.var .head))) retI
        ((point, weight), input) = (interpret _ retI.1 ((point, weight), input), weight) from rfl,
      weightedLane_apply, weightedLane_apply, ← SFinite.scale_bind, SFinite.pure_bind]
    change _ = SFinite.scale _ (_, Laws.embed .sfin _ (interpret _ liftI (point, input)))
    rw [interpret_lift_ret]
    exact congrArg (fun value => SFinite.scale _ (_, SFinite.pure _ value))
      (interpret_subst_at view viewI _ (fun boundVar => by cases boundVar <;> parts) retI.1 ((point, weight), input)
        (point, input) fun boundVar => by cases boundVar <;> rfl)

end View

/-! ### Fearnhead's weights telescope -/

section Telescoping

open Problib.Real Problib.Measure
open RePPL.Distributions

variable {n : Nat} (variance : (space .positive).Carrier) (observations : Fin n → (space .real).Carrier)
  (keys : Fin n → Nat) (prior : (space State).Carrier)

/-- An item's predictive weight: the evidence its observation adds to its
key's state after the items before it. This is Fearnhead's per-step weight. -/
noncomputable def stepWeight (item : Fin n) : ENNReal :=
  ENNReal.finite (Normal.Conjugate.evidence (problem (foldAt variance observations keys (keys item)
    ((List.finRange n).take item.val) prior).1 variance (observations item)))

/-- A key's evidence after the first `count` items is the prior's evidence
times the predictive weights of those of them at the key. -/
theorem evidence_take (key : Nat) : ∀ count, count ≤ n →
    ENNReal.finite (foldAt variance observations keys key ((List.finRange n).take count) prior).2 =
      ENNReal.mul (ENNReal.finite prior.2) (Pi.massProduct ((List.finRange n).take count) fun item =>
        if keys item = key then stepWeight variance observations keys prior item else ENNReal.one)
  | 0, _ => (ENNReal.mul_one _).symm
  | count + 1, fits => by
    have below : count < n := fits
    have earlier := evidence_take key count (Nat.le_of_lt below)
    rw [take_finRange_succ below, Pi.massProduct_append, Pi.massProduct_cons, Pi.massProduct_nil,
      ENNReal.mul_one, ← ENNReal.mul_assoc, ← earlier]
    unfold foldAt
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases same : keys ⟨count, below⟩ = key
    · rw [updateAt, ite_eq_left same, update, ite_eq_left same]
      refine (ENNReal.finite_mul_finite _ _).symm.trans ?_
      subst same
      rfl
    · rw [updateAt, ite_eq_right same, ite_eq_right same, ENNReal.mul_one]

/-- Fearnhead's weights telescope: from a prior of evidence one at every key,
the product of every item's predictive weight is the product, over the used
keys, of each key's evidence after every item. -/
theorem stepWeights_product (unit : ENNReal.finite prior.2 = ENNReal.one) :
    Pi.massProduct (List.finRange n) (stepWeight variance observations keys prior) =
      Pi.massProduct (Pi.distinct ((List.finRange n).map keys)) fun key =>
        ENNReal.finite (foldAt variance observations keys key (List.finRange n) prior).2 := by
  rw [Pi.massProduct_group (List.finRange n) keys fun item _ => stepWeight variance observations keys prior item]
  refine Pi.massProduct_congr fun key _ => ?_
  have whole := evidence_take variance observations keys prior key n (Nat.le_refl n)
  rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl n), unit, ENNReal.one_mul] at whole
  exact whole.symm

end Telescoping

/-! ### The collapsed filter for Appendix D's mixture -/

section Mixture

variable {context : Ctx} {n : Nat} (horizon : Nat)

/-- The seat weights' draw as probability code: `PitmanYor.choose` lifts it. -/
def seatDraw : Code (.list .nat :: context) .prob (.product .nat .unit) :=
  Phrase.bind (left := .prob) (right := .prob)
    (Distributions.Categorical.code (horizon + 1) ((PitmanYor.seatWeights horizon).rename PitmanYor.seatingScope))
    (.ret (.pair (.tensorIndex (PitmanYor.laneLabels horizon) (.var .head)) .unit))

variable {priorVariance likelihoodVariance : Val context .positive} {observations : Fin n → Val context .real}
  (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
  (observationsP : ∀ item, Pure (observations item))

variable (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include priorI likelihoodI observationsI in
/-- Fearnhead's per-step weights telescope to the collapsed allocation's
weight: at every assignment, the product of the items' predictive weights is
the product of the used keys' masses. -/
theorem telescoping (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    Measure.Pi.massProduct (List.finRange n) (stepWeight (interpret likelihoodVariance likelihoodI outer)
        (fun item => interpret (observations item) (observationsI item) outer) (fun item => assignment (item, ()))
        (interpret (priorState priorVariance) (priorState_interpretable priorI) ((0 : Nat), (assignment, outer)))) =
      Real.ENNReal.finite (interpret (MemoBlock.collapsedWeight (keyMass priorVariance likelihoodVariance observations))
        (MemoBlock.collapsedWeight_interpretable (keyMass_interpretable priorI likelihoodI observationsI))
        (assignment, outer)) := by
  rw [MemoBlock.finite_collapsedWeight (keyMass_interpretable priorI likelihoodI observationsI) assignment outer (fun item => assignment (item, ())) fun _ => rfl,
    stepWeights_product _ _ _ _
      (MemoBlock.finite_one (current := .nat :: Assignment n :: context) ((0 : Nat), (assignment, outer)))]
  refine Measure.Pi.massProduct_congr fun key _ => congrArg (fun (state : (space State).Carrier) => Real.ENNReal.finite state.2) ?_
  have read := interpret_rename_at priorVariance priorI (beneathValue (n := n) (head := .nat)) (priorI.rename _)
  refine Eq.trans ?_ (stateAfter_apply likelihoodI observationsI _ (priorState_interpretable priorI)
    (finalState_interpretable priorI likelihoodI observationsI) key assignment outer).symm
  exact congrArg _ (Prod.ext (Prod.ext rfl (((read _ outer fun _ => rfl).trans
    (read _ outer fun _ => rfl).symm))) rfl)

/-- The collapsed filter: seat every item by the urn, weigh the seating by the
used keys' masses, draw the occupied tables' posterior means, and read the
seating and those means. It is a weighted sampler of Appendix D's mixture. -/
noncomputable def collapsedFilter :
    Answer (churchLawSubject context .sfin _) (weightedSamplerRequest context _)
      (PitmanYor.mixture horizon priorVariance likelihoodVariance (List.ofFn observations)) :=
  have priorI := Interpretable.of_pure priorP
  have likelihoodI := Interpretable.of_pure likelihoodP
  have observationsI := fun item => Interpretable.of_pure (observationsP item)
  have ready := block_ready priorI likelihoodI observationsI
  have drawI : Interpretable (seatDraw (context := context) horizon) :=
    ⟨Distributions.Categorical.code_interpretable ((Interpretable.of_pure (PitmanYor.seatWeights_pure horizon)).rename
      PitmanYor.seatingScope), by parts⟩
  have chooserI := PitmanYor.choose_interpretable (context := context) horizon
  have urnI := urnUpTo_interpretable chooserI (n := n) n
  have jointI : Interpretable ((block priorVariance likelihoodVariance observations).joint
    (urnUpTo (PitmanYor.choose horizon) n)) := ⟨urnI, MemoBlock.source_interpretable ready⟩
  let answers := keyAnswers priorI likelihoodI observationsI priorP likelihoodP observationsP
  viewAnswer view_interpretable jointI (viewed_interpretable horizon priorI likelihoodI observationsI)
    (mixture_interpretable horizon priorI likelihoodI observationsI)
    (mixture_joint horizon priorI likelihoodI observationsI)
    (memReconstruct ready urnI answers.1 answers.2 (lawDenotation _ jointI) (urnAnswer chooserI drawI rfl answers.1))

end Mixture

end RePPL.Examples.CollapsedFilter
