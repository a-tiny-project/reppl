module

public import Examples.Papers.TheoryFormation2010.Model
public import Examples.Papers.IRM2006.Inference
public import RePPL.Inference.Exact.Sampling.RuntimeBoolean
public import RePPL.Inference.Exact.Enumerate.Threshold
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Substituted
meta import RePPL.Inference.Core.Tactic.Options
meta import Trust.Claim

/-! # Checked inference for Theory Formation (Kemp et al., 2010)

Provides checked inference exhibits directly on the unmodified models in
`Examples/Papers/TheoryFormation2010/Model.lean`:

- `nullModelExactMass`: exact `O(count)` collapsed Beta-Bernoulli marginal
  likelihood (`Mass`) on unmodified `TheoryFormation2010.Model.nullModel`.
- `experimentExactMass`: exact collapsed Bell-partition marginal likelihood
  (`Mass`) on unmodified `TheoryFormation2010.Model.experiment`.
- `modelChoiceExactMass` and `modelChoicePosterior`: exact Figure-16 model
  evidence (`Mass`) and exact normalized posterior sampler
  (`Encoded.NormalizedAnswer`) on unmodified `TheoryFormation2010.Model.modelChoice`.
- `experimentGibbs` and `experimentIbis`: scalable checked collapsed CRP Gibbs
  (`InvariantSampler`) and sequential collapsed IBIS (`WeightedSampler`) for
  arbitrary entity counts, with `canonExperiment_eq_experiment_map` tying the
  collapsed partition posterior to unmodified `TheoryFormation2010.Model.experiment`. -/

set_option autoImplicit false
set_option reppl.derive.production true

@[expose] public section

namespace Examples.Papers.TheoryFormation2010.Inference

open RePPL RePPL.Ch
open RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space
open RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Ch.Meaning.Safe.Meaning
open Probability Probability.Measure Probability.QuasiBorel
open Probability.Real Probability.Real.Construction
open Probability.Measure.Stick
open Probability.Measure.Exchangeable
open Probability.Measure.Exchangeable.PitmanYor (InfinitePY)
open RePPL.Inference.Marginal.TableVMap
open RePPL.Inference.Marginal.Distributions.BetaBernoulli
open RePPL.Inference.MCMC.CRP
open RePPL.Inference.MCMC.Invariant.Law
open RePPL.Inference.SMC.CollapsedIBIS
open RePPL.Inference.SMC.Population.Law
open RePPL.Inference.Exact
open RePPL.Inference.Exact.Sampling
open Examples.Domains.Cognition.Relational.Source
open Examples.Domains.Cognition.Relational.Safe
open Examples.Papers.IRM2006.Inference
open Examples.Papers.TheoryFormation2010.Model

attribute [local instance] Classical.propDecidable

/-- Input context of `TheoryFormation2010.Model.{experiment, nullModel, modelChoice}`. -/
abbrev ExperimentCtx (items count : Nat) : Ctx :=
  [.tensor [count] .bool, .tensor [count] .bool,
   .tensor [count] (.tensor [2] (.index [items]))]

/-- First-order environment witness for `ExperimentCtx`. -/
theorem experimentFirstOrder (items count : Nat) :
    Carrier.Space.FirstOrderContext (ExperimentCtx items count) :=
  ⟨.tensor [count] .bool,
    ⟨.tensor [count] .bool,
      ⟨.tensor [count] (.tensor [2] (.index [items])), True.intro⟩⟩⟩

/-- Positive literal `1 : ℝ>0` in any λCh context. -/
@[reducible] def onePosVal {context : Ctx} : Val context (.real .positive) := ch% 1

/-- The semantic value `1 : ℝ>0` in `space (.real .positive)`. -/
noncomputable abbrev onePosPt : (space (.real .positive)).Carrier :=
  Space.Values.literalPoint (place := .top) (.real .positive) ⟨1, rfl⟩

/-- Nonnegative rational `1/2 : ℝ≥0`. -/
@[reducible] def halfNonnegRat : Domain.RatIn .nonneg :=
  ⟨1 / 2, by decide +kernel⟩

/-- Nonnegative literal `1/2 : ℝ≥0` in any λCh context. -/
@[reducible] def halfNonnegVal {context : Ctx} : Val context (.real .nonneg) := ch% halfNonnegRat

/-- Unit-interval literal `1/2 : 𝕀` used by `modelChoice`. -/
@[reducible] def halfUnitRat : Domain.RatIn .unitInterval :=
  ⟨1 / 2, by decide +kernel⟩

theorem onePosVal_pure {context : Ctx} : Pure (@onePosVal context) := rfl

theorem halfNonnegVal_pure {context : Ctx} : Pure (@halfNonnegVal context) := rfl

theorem singletonLabels_pure {context : Ctx} {items : Nat} :
    Pure (@singletonLabels context items) := by
  unfold singletonLabels
  rfl

theorem singletonLabels_safe {context : Ctx} {items : Nat} :
    Safe (@singletonLabels context items) Measure.Set.univ :=
  Safe.of_pure singletonLabels_pure _

theorem onePosVal_apply {context : Ctx} (input : (environment context).Carrier) :
    meaning (@onePosVal context) (Safe.of_pure onePosVal_pure _) input = onePosPt := by
  exact Safe.Rules.literal_apply _ _ (Safe.of_pure onePosVal_pure _) input

private theorem unit_law_eq_scale_pure (law : SFinite.Law (space .unit)) :
    law = SFinite.scale (space .unit) (SFinite.mass (space .unit) law, SFinite.pure (space .unit) ()) := by
  have round : Hom.comp (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (Space.terminate (space .unit)) = Hom.identity (space .unit) :=
    Hom.ext fun () => rfl
  have hId : (SFinite.map (Hom.identity (space .unit))).apply law = law :=
    congrArg (fun f => Hom.apply f law) (SFinite.map_id (space .unit))
  have hComp : (SFinite.map (Hom.comp (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (Space.terminate (space .unit)))).apply law =
      (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())).apply
        ((SFinite.map (Space.terminate (space .unit))).apply law) :=
    congrArg (fun f => Hom.apply f law)
      (SFinite.map_comp (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
        (Space.terminate (space .unit)))
  calc law
    _ = (SFinite.map (Hom.identity (space .unit))).apply law := hId.symm
    _ = (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())).apply
          ((SFinite.map (Space.terminate (space .unit))).apply law) := by
          rw [← round]; exact hComp
    _ = (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())).apply
          (SFinite.score (SFinite.mass (space .unit) law)) := by
          rw [SFinite.discard]
    _ = SFinite.scale (space .unit) (SFinite.mass (space .unit) law, SFinite.pure (space .unit) ()) :=
          (SFinite.scale_pure _ _).symm

private theorem lintegral_pitmanYorPartition_local (θ : Dedekind.selection.Carrier)
    (hPos : Dedekind.lt Dedekind.zero θ) (items : Nat) (f : List Nat → ENNReal) :
    lintegral (Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero items) f =
      (bellPartitions items).foldr
        (fun z acc => ENNReal.add (ENNReal.mul (ENNReal.ofReal (PitmanYor.eppf θ Dedekind.zero z)) (f z)) acc)
        ENNReal.zero := by
  let μ := Probability.Measure.Stick.pitmanYorPartition θ Dedekind.zero items
  have hListSum : ∀ (zs : List (List Nat)), zs.Nodup →
      lintegral μ (fun z => if z ∈ zs then f z else ENNReal.zero) =
        zs.foldr (fun z acc => ENNReal.add (ENNReal.mul (μ (Set.singleton z)) (f z)) acc) ENNReal.zero := by
    intro zs
    induction zs with
    | nil =>
        intro _
        simp only [List.not_mem_nil, ↓reduceIte, List.foldr_nil]
        exact lintegral_zero μ
    | cons z rest ih =>
        intro hNo
        obtain ⟨hNotIn, hRestNo⟩ := List.nodup_cons.mp hNo
        have hSplit : (fun w => if w ∈ z :: rest then f w else ENNReal.zero) =
            fun w => ENNReal.add (if w = z then f w else ENNReal.zero)
              (if w ∈ rest then f w else ENNReal.zero) := by
          funext w
          by_cases hw : w = z
          · subst hw; simp [hNotIn, ENNReal.add_zero]
          · simp [hw, ENNReal.zero_add]
        rw [hSplit, lintegral_add _ (fun _ => Space.discrete_measurable _)
          (fun _ => Space.discrete_measurable _), ih hRestNo]
        simp only [List.foldr_cons]
        congr 1
        have hInd : (fun w => if w = z then f w else ENNReal.zero) =
            fun w => ENNReal.mul (f z) (ennrealIndicator (Set.singleton z) (fun _ => ENNReal.one) w) := by
          funext w
          unfold ennrealIndicator ennrealPiecewise
          by_cases hw : w = z
          · subst hw; simp [Set.singleton, ENNReal.mul_one]
          · simp [Set.singleton, hw, ENNReal.mul_zero]
        rw [hInd, lintegral_smul _ _ (fun _ => Space.discrete_measurable _),
          lintegral_indicator _ _ trivial, lintegral_const, ENNReal.one_mul,
          Measure.restrict_apply_univ, ENNReal.mul_comm]
  have hAe : μ.AEEq f (fun z => if z ∈ bellPartitions items then f z else ENNReal.zero) := by
    have hNull : μ (fun z => ¬ (z ∈ bellPartitions items)) = ENNReal.zero := by
      have hSet : (fun z => ¬ (z ∈ bellPartitions items)) =
          fun z => ¬ (PitmanYor.Valid z ∧ z.length = items) := by
        funext z; exact propext (not_congr mem_bellPartitions)
      rw [hSet]
      unfold μ Probability.Measure.Stick.pitmanYorPartition
      rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
      have hZero : ennrealIndicator (fun z => ¬ (PitmanYor.Valid z ∧ z.length = items))
          (fun seating => if PitmanYor.Valid seating ∧ seating.length = items then
            ENNReal.ofReal (PitmanYor.seatingMass θ Dedekind.zero seating)
          else ENNReal.zero) = fun _ => ENNReal.zero := by
        funext z
        unfold ennrealIndicator ennrealPiecewise
        by_cases h : PitmanYor.Valid z ∧ z.length = items <;> simp [h]
      rw [hZero, lintegral_zero]
    have hAeIn : μ.AE fun z => z ∈ bellPartitions items := hNull
    exact hAeIn.mono fun z hz => by simp [hz]
  rw [lintegral_congr_ae hAe, hListSum (bellPartitions items) (bellPartitions_nodup items)]
  have hReg := crp_infinitePY hPos
  have hFoldCongr : ∀ (zs : List (List Nat)), (∀ z ∈ zs, PitmanYor.Valid z ∧ z.length = items) →
      zs.foldr (fun z acc => ENNReal.add (ENNReal.mul (μ (Set.singleton z)) (f z)) acc) ENNReal.zero =
      zs.foldr (fun z acc => ENNReal.add (ENNReal.mul (ENNReal.ofReal (PitmanYor.eppf θ Dedekind.zero z)) (f z)) acc) ENNReal.zero := by
    intro zs
    induction zs with
    | nil => intro _; rfl
    | cons z rest ih =>
        intro hAll
        simp only [List.foldr_cons]
        have hHz := hAll z (List.mem_cons_self ..)
        rw [Probability.Measure.Stick.pitmanYorPartition_singleton_eppf hReg.1 hReg.2.1 hReg.2.2,
          ite_eq_left hHz]
        exact congrArg (ENNReal.add _) (ih fun w hw => hAll w (List.mem_cons_of_mem _ hw))
  exact hFoldCongr (bellPartitions items) fun z hz => mem_bellPartitions.mp hz

section NullModel

private abbrev nullModelArgs {items count : Nat} :
    Assignment (ExperimentCtx items count) (RelationCtx items 2 count) :=
  .cons (ch% mask ⊢ mask)
    (.cons (ch% values, _ ⊢ values)
      (.cons (ch% tuples, _, _ ⊢ tuples)
        (.cons (@singletonLabels (ExperimentCtx items count) items)
          (.cons onePosVal .nil))))

private theorem nullModelArgs_safe {items count : Nat} :
    AssignmentSafe (nullModelArgs (items := items) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.var _)
    (AssignmentSafe.cons (Safe.var _)
      (AssignmentSafe.cons (Safe.var _)
        (AssignmentSafe.cons singletonLabels_safe
          (AssignmentSafe.cons (Safe.of_pure onePosVal_pure _) AssignmentSafe.nil))))

@[trust_claim] theorem nullModel_safe {items count : Nat} :
    Safe (@nullModel items count) Measure.Set.univ := by
  unfold nullModel
  exact Safe.Substituted.phraseCall_safe relation_safe (fun v => nullModelArgs_safe v)

/-- Pure `O(count)` collapsed Beta-Bernoulli marginal likelihood of `nullModel`. -/
def nullModelExactMassVal {items count : Nat} :
    Val (ExperimentCtx items count) (.real .nonneg) :=
  ch% tuples, values, mask ⊢
    relationEvidence 1 (singletonLabels (items := items)) tuples values mask

theorem nullModelExactMassVal_pure {items count : Nat} :
    Pure (@nullModelExactMassVal items count) :=
  relationEvidence_pure onePosVal_pure singletonLabels_pure
    (var_pure' _ (tensor_total (tensor_total rfl)))
    (var_pure' _ (tensor_total rfl))
    (var_pure' _ (tensor_total rfl))

@[trust_claim] theorem nullModel_mass {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) :
    SFinite.mass (space .unit) (meaning (@nullModel items count) nullModel_safe input) =
      ENNReal.finite (meaning (@nullModelExactMassVal items count)
        (Safe.of_pure nullModelExactMassVal_pure _) input) := by
  have hSub : meaning (@nullModel items count) nullModel_safe input =
      meaning (@relation items 2 count) relation_safe
        (input.1, input.2.1, input.2.2.1,
          meaning (@singletonLabels (ExperimentCtx items count) items) singletonLabels_safe input,
          onePosPt, ()) := by
    refine subst_at (@relation items 2 count) relation_safe
      (nullModelArgs (items := items) (count := count)).substitution
      (fun v => nullModelArgs_safe v)
      (Safe.Substituted.phraseCall_safe relation_safe (fun v => nullModelArgs_safe v)) input _ fun {_} v => ?_
    cases v with
    | head => exact Safe.Values.var_apply _ _ _
    | tail v =>
        cases v with
        | head => exact Safe.Values.var_apply _ _ _
        | tail v =>
            cases v with
            | head => exact Safe.Values.var_apply _ _ _
            | tail v =>
                cases v with
                | head => rfl
                | tail v =>
                    cases v with
                    | head => exact onePosVal_apply input
                    | tail v => nomatch v
  rw [hSub, relation_mass]
  dsimp only
  have hEv := relationEvidence_apply (context := ExperimentCtx items count)
    (Safe.of_pure onePosVal_pure _) singletonLabels_safe
    (Safe.var (.tail (.tail .head))) (Safe.var (.tail .head)) (Safe.var .head) input
  rw [onePosVal_apply] at hEv
  simp only [Safe.Values.var_apply] at hEv
  exact hEv.symm

@[trust_claim] theorem nullModel_unit_law {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) :
    meaning (@nullModel items count) nullModel_safe input =
      SFinite.scale (space .unit)
        (ENNReal.finite (meaning (@nullModelExactMassVal items count)
          (Safe.of_pure nullModelExactMassVal_pure _) input),
         SFinite.pure (space .unit) ()) := by
  rw [← nullModel_mass input]
  exact unit_law_eq_scale_pure _

/-- Exact `O(count)` total mass (`Mass`) on unmodified `TheoryFormation2010.Model.nullModel`. -/
@[macro_inline, trust_claim] def nullModelExactMass {items count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (ExperimentCtx items count))} :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer encode
      (@nullModel items count) (fun _ => ENNReal.one) :=
  massOfScalar (@nullModel items count) nullModel_safe
    (@nullModelExactMassVal items count) nullModelExactMassVal_pure
    fun x => nullModel_mass (encode x)

end NullModel

section ExperimentModel

private abbrev expConcVal {context : Ctx} : Val context (.tensor [1] (.real .positive)) :=
  ch% ([1] : ℝ>0^[1])

private abbrev expSortOfVal {context : Ctx} {items : Nat} :
    Val context (.tensor [items] (.index [1])) :=
  ch% ⟨(entity : Fin [items]) ↦ (0 : Fin [1])⟩

private theorem expConcVal_pure {context : Ctx} : Pure (@expConcVal context) := rfl

private theorem expSortOfVal_pure {context : Ctx} {items : Nat} :
    Pure (@expSortOfVal context items) := by
  unfold expSortOfVal
  rfl

private theorem expConcVal_sort0 {context : Ctx} (input : (environment context).Carrier) :
    ((meaning (@expConcVal context) (Safe.of_pure expConcVal_pure _) input).toFun
      (⟨0, Nat.zero_lt_one⟩, ())).val = onePosPt.val := by
  rw [Safe.Rules.literal_apply]
  rfl

private abbrev expLabelsArgs {items count : Nat} :
    Assignment (ExperimentCtx items count) (Params 1 items) :=
  .cons (@expSortOfVal (ExperimentCtx items count) items)
    (.cons (@expConcVal (ExperimentCtx items count)) .nil)

private abbrev expRelationArgs {items count : Nat} :
    Assignment (.tensor [items] .nat :: ExperimentCtx items count) (RelationCtx items 2 count) :=
  .cons (ch% mask, _ ⊢ mask)
    (.cons (ch% values, _, _ ⊢ values)
      (.cons (ch% tuples, _, _, _ ⊢ tuples)
        (.cons (ch% partition ⊢ partition)
          (.cons onePosVal .nil))))

private theorem expLabelsArgs_safe {items count : Nat} :
    AssignmentSafe (expLabelsArgs (items := items) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.of_pure expSortOfVal_pure _)
    (AssignmentSafe.cons (Safe.of_pure expConcVal_pure _) AssignmentSafe.nil)

private theorem expRelationArgs_safe {items count : Nat} :
    AssignmentSafe (expRelationArgs (items := items) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.var _)
    (AssignmentSafe.cons (Safe.var _)
      (AssignmentSafe.cons (Safe.var _)
        (AssignmentSafe.cons (Safe.var _)
          (AssignmentSafe.cons (Safe.of_pure onePosVal_pure _) AssignmentSafe.nil))))

@[trust_claim] theorem experiment_safe {items count : Nat} :
    Safe (@experiment items count) Measure.Set.univ := by
  unfold experiment
  refine Safe.bind
    (Safe.Substituted.phraseCall_safe labels_safe (fun v => expLabelsArgs_safe v))
    (Safe.bind
      (Safe.Substituted.phraseCall_safe relation_safe (fun v => expRelationArgs_safe v))
      (Safe.ret (Safe.var _)))

/-- Pushforward of unmodified `TheoryFormation2010.Model.experiment` under
`PitmanYor.canon ∘ toListTensor` equals `pitmanYorPartition 1 0 items` weighted
by `relationEvidenceVal 1`. -/
@[trust_claim] theorem experiment_canon_law {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) :
    ((meaning (@experiment items count) experiment_safe input).val.map
        (toListTensor (items := items)) toListTensor_measurable).map
      PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) =
      (Probability.Measure.Stick.pitmanYorPartition onePosPt.val Dedekind.zero items).withDensity
        fun z => relationEvidenceVal onePosPt (listToTensor items z) input.2.2.1 input.2.1 input.1 := by
  let sortOfPt := meaning (@expSortOfVal (ExperimentCtx items count) items)
    (Safe.of_pure expSortOfVal_pure _) input
  let concPt := meaning (@expConcVal (ExperimentCtx items count))
    (Safe.of_pure expConcVal_pure _) input
  have hLabSafe : Safe ((@labels 1 items).call (expLabelsArgs (items := items) (count := count)))
      Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe labels_safe (fun v => expLabelsArgs_safe v)
  have hRelSafe : Safe ((@relation items 2 count).call (expRelationArgs (items := items) (count := count)))
      Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe relation_safe (fun v => expRelationArgs_safe v)
  have hTailSafe : Safe (Code.bind ((@relation items 2 count).call
      (expRelationArgs (items := items) (count := count))) (Code.ret (.var (.tail .head))))
      Measure.Set.univ :=
    Safe.bind hRelSafe (Safe.ret (Safe.var _))
  have hLabInput : meaning ((@labels 1 items).call (expLabelsArgs (items := items) (count := count)))
      hLabSafe input = meaning (@labels 1 items) labels_safe (sortOfPt, concPt, ()) := by
    refine subst_at (@labels 1 items) labels_safe
      (expLabelsArgs (items := items) (count := count)).substitution
      (fun v => expLabelsArgs_safe v) hLabSafe input _ fun {_} v => ?_
    cases v with
    | head => rfl
    | tail v =>
        cases v with
        | head => rfl
        | tail v => nomatch v
  have hTailLaw : ∀ p : (space (.tensor [items] .nat)).Carrier,
      meaning (Code.bind ((@relation items 2 count).call
          (expRelationArgs (items := items) (count := count))) (Code.ret (.var (.tail .head))))
        hTailSafe (p, input) =
      SFinite.scale (space (.tensor [items] .nat))
        (relationEvidenceVal onePosPt p input.2.2.1 input.2.1 input.1,
         SFinite.pure (space (.tensor [items] .nat)) p) := by
    intro p
    change Laws.embed (Grade.join .sfin .prob) (space (.tensor [items] .nat))
      (meaning _ hTailSafe (p, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hTailSafe hRelSafe
      (Safe.ret (Safe.var _)) (p, input)]
    have hRelSub : meaning ((@relation items 2 count).call
        (expRelationArgs (items := items) (count := count))) hRelSafe (p, input) =
        meaning (@relation items 2 count) relation_safe
          (input.1, input.2.1, input.2.2.1, p, onePosPt, ()) := by
      refine subst_at (@relation items 2 count) relation_safe
        (expRelationArgs (items := items) (count := count)).substitution
        (fun v => expRelationArgs_safe v) hRelSafe (p, input) _ fun {_} v => ?_
      cases v with
      | head => exact Safe.Values.var_apply _ _ _
      | tail v =>
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail v =>
              cases v with
              | head => exact Safe.Values.var_apply _ _ _
              | tail v =>
                  cases v with
                  | head => exact Safe.Values.var_apply _ _ _
                  | tail v =>
                      cases v with
                      | head => exact onePosVal_apply (context := .tensor [items] .nat :: ExperimentCtx items count) (p, input)
                      | tail v => nomatch v
    rw [hRelSub, relation_unit_law]
    change SFinite.bind (SFinite.scale (space .unit)
      (relationEvidenceVal onePosPt p input.2.2.1 input.2.1 input.1, SFinite.pure (space .unit) ())) _ = _
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    apply congrArg (SFinite.scale (space (.tensor [items] .nat)))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space (.tensor [items] .nat))
      (meaning (Code.ret (context := .unit :: .tensor [items] .nat :: ExperimentCtx items count)
        (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), p, input)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Space.Laws.embed_unit .prob,
      Safe.Values.var_apply]
    rfl
  have hBind := Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin)
    ((@labels 1 items).call (expLabelsArgs (items := items) (count := count)))
    (Code.bind ((@relation items 2 count).call (expRelationArgs (items := items) (count := count)))
      (Code.ret (.var (.tail .head))))
    experiment_safe hLabSafe hTailSafe input
  change meaning (@experiment items count) experiment_safe input = _ at hBind
  apply Measure.ext
  intro set _
  have hPreCanon : (Space.discrete (List Nat)).Measurable (Set.preimage PitmanYor.canon set) :=
    Space.discrete_measurable _
  have hPreTen : (space (.tensor [items] .nat)).toMeasurable.Measurable
      (Set.preimage (toListTensor (items := items)) (Set.preimage PitmanYor.canon set)) :=
    toListTensor_measurable hPreCanon
  rw [Measure.map_apply _ _ _ trivial, Measure.map_apply _ _ _ hPreCanon,
    hBind, hLabInput, SFinite.bind_val, Measure.bind_apply _ _ @hPreTen]
  have hIntegrand : ∀ p : (space (.tensor [items] .nat)).Carrier,
      (SFinite.toKernel (Hom.comp (Laws.embed .sfin _)
        (Hom.comp (meaning _ hTailSafe) (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) p)
        (Set.preimage (toListTensor (items := items)) (Set.preimage PitmanYor.canon set)) =
      ENNReal.mul (relationEvidenceVal onePosPt (listToTensor items (PitmanYor.canon (toListTensor p)))
          input.2.2.1 input.2.1 input.1)
        (if set (PitmanYor.canon (toListTensor p)) then ENNReal.one else ENNReal.zero) := by
    intro p
    change (meaning _ hTailSafe (p, input)).val _ = _
    rw [hTailLaw p, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ @hPreTen,
      Measure.dirac_apply _ _ @hPreTen,
      relationEvidence_canon onePosPt (toListTensor p) (toListTensor_length p) input.2.2.1 input.2.1 input.1,
      listToTensor_toListTensor p]
    rfl
  rw [lintegral_congr _ hIntegrand]
  have hPush := labels_singleSort_canon (items := items) (sortOfPt, concPt, ())
  dsimp only at hPush
  have hConcOne : (concPt.toFun (⟨0, Nat.zero_lt_one⟩, ())).val = onePosPt.val :=
    expConcVal_sort0 input
  rw [hConcOne] at hPush
  have hLhsMap :
      lintegral (SFinite.ofProbability (meaning (@labels 1 items) labels_safe (sortOfPt, concPt, ()))).val
        (fun p => ENNReal.mul
          (relationEvidenceVal onePosPt (listToTensor items (PitmanYor.canon (toListTensor p)))
            input.2.2.1 input.2.1 input.1)
          (if set (PitmanYor.canon (toListTensor p)) then ENNReal.one else ENNReal.zero)) =
      lintegral
        (((SFinite.ofProbability (meaning (@labels 1 items) labels_safe (sortOfPt, concPt, ()))).val.map
          (toListTensor (items := items)) toListTensor_measurable).map
          PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _))
        (fun z => ENNReal.mul (relationEvidenceVal onePosPt (listToTensor items z) input.2.2.1 input.2.1 input.1)
          (if set z then ENNReal.one else ENNReal.zero)) := by
    rw [lintegral_map _ PitmanYor.canon (MeasurableMap.from_discrete _ _)
        (fun _ => Space.discrete_measurable _),
      lintegral_map _ (toListTensor (items := items)) toListTensor_measurable
        (fun _ => Space.discrete_measurable _)]
  change lintegral (SFinite.ofProbability (meaning (@labels 1 items) labels_safe (sortOfPt, concPt, ()))).val _ = _
  rw [hLhsMap, hPush, Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr _ fun z => ?_
  unfold ennrealIndicator ennrealPiecewise
  by_cases hMem : set z
  · simp [hMem, ENNReal.mul_one]
  · simp [hMem, ENNReal.mul_zero]

/-- Pure collapsed Bell-partition marginal likelihood of `experiment`. -/
def experimentExactMassVal {items count : Nat} :
    Val (ExperimentCtx items count) (.real .nonneg) :=
  ch% tuples, values, mask ⊢ singleSortExactMassVal 1 1 tuples values mask

theorem experimentExactMassVal_pure {items count : Nat} :
    Pure (@experimentExactMassVal items count) :=
  singleSortExactMassVal_pure onePosVal_pure onePosVal_pure
    (var_pure' _ (tensor_total (tensor_total rfl)))
    (var_pure' _ (tensor_total rfl))
    (var_pure' _ (tensor_total rfl))

@[trust_claim] theorem experiment_mass {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) :
    SFinite.mass (space (.tensor [items] .nat))
        (meaning (@experiment items count) experiment_safe input) =
      ENNReal.finite (meaning (@experimentExactMassVal items count)
        (Safe.of_pure experimentExactMassVal_pure _) input) := by
  have hMassMap :
      SFinite.mass (space (.tensor [items] .nat))
          (meaning (@experiment items count) experiment_safe input) =
        (((meaning (@experiment items count) experiment_safe input).val.map
            (toListTensor (items := items)) toListTensor_measurable).map
          PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _)) Set.univ := by
    rw [Measure.map_apply _ _ _ trivial, Measure.map_apply _ _ _ trivial, SFinite.mass_apply]
    rfl
  rw [hMassMap, experiment_canon_law input, Measure.withDensity_apply _ _ trivial,
    Measure.restrict_univ,
    lintegral_pitmanYorPartition_local onePosPt.val onePosPt.property items]
  change _ = ENNReal.finite (meaning (singleSortExactMassVal onePosVal onePosVal
      (.var (.tail (.tail .head))) (.var (.tail .head)) (.var .head))
      (Safe.of_pure experimentExactMassVal_pure _) input)
  rw [singleSortExactMassVal_apply onePosVal_pure onePosVal_pure
      (var_pure' _ (tensor_total (tensor_total rfl)))
      (var_pure' _ (tensor_total rfl)) (var_pure' _ (tensor_total rfl)) input,
    onePosVal_apply]
  simp only [Safe.Values.var_apply]
  rfl

/-- Exact total mass (`Mass`) on unmodified `TheoryFormation2010.Model.experiment`. -/
@[macro_inline, trust_claim] def experimentExactMass {items count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (ExperimentCtx items count))} :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer encode
      (@experiment items count) (fun _ => ENNReal.one) :=
  massOfScalar (@experiment items count) experiment_safe
    (@experimentExactMassVal items count) experimentExactMassVal_pure
    fun x => experiment_mass (encode x)

end ExperimentModel

section ModelChoice

private abbrev mcExpArgs {items count : Nat} :
    Assignment (.unit :: .bool :: .real .unitInterval :: ExperimentCtx items count)
      (ExperimentCtx items count) :=
  .cons (ch% mask, _, _, _ ⊢ mask)
    (.cons (ch% values, _, _, _, _ ⊢ values)
      (.cons (ch% tuples, _, _, _, _, _ ⊢ tuples) .nil))

private theorem mcExpArgs_safe {items count : Nat} :
    AssignmentSafe (mcExpArgs (items := items) (count := count)) Measure.Set.univ :=
  AssignmentSafe.cons (Safe.var _)
    (AssignmentSafe.cons (Safe.var _)
      (AssignmentSafe.cons (Safe.var _) AssignmentSafe.nil))

private theorem mcLt_pure {items count : Nat} :
    Pure (Val.lt .unitInterval (.var .head) (.literal (.real .unitInterval) halfUnitRat) :
      Val (.real .unitInterval :: ExperimentCtx items count) .bool) := rfl

@[trust_claim] theorem modelChoice_safe {items count : Nat} :
    Safe (@modelChoice items count) Measure.Set.univ := by
  unfold modelChoice
  refine Safe.bind Safe.uniform
    (Safe.bind (Safe.ret (Safe.of_pure mcLt_pure _))
      (Safe.sumCases (Safe.ite (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit))
        (safe_restrict _ (fun _ _ => trivial)
          (Safe.bind (Safe.Substituted.phraseCall_safe experiment_safe (fun v => mcExpArgs_safe v))
            (Safe.ret (Safe.bool true))))
        (safe_restrict _ (fun _ _ => trivial)
          (Safe.bind (Safe.Substituted.phraseCall_safe nullModel_safe (fun v => mcExpArgs_safe v))
            (Safe.ret (Safe.bool false))))))

/-- Pure exact unnormalized `(nullWeight, structuredWeight)` pair for Figure-16 `modelChoice`:
`(1/2 * Z_null, 1/2 * Z_structured)`. The exact Bayes factor is `pair.2 / pair.1`, and the
exact posterior probability of the relational model is `pair.2 / (pair.1 + pair.2)`. -/
def modelChoiceMassesVal {items count : Nat} :
    Val (ExperimentCtx items count) RuntimeBoolean.Masses :=
  let nullMass := @nullModelExactMassVal items count
  let structuredMass := @experimentExactMassVal items count
  ch% (halfNonnegVal * nullMass, halfNonnegVal * structuredMass)

theorem modelChoiceMassesVal_pure {items count : Nat} :
    Pure (@modelChoiceMassesVal items count) :=
  pair_pure'
    (binary_pure' (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
      halfNonnegVal_pure nullModelExactMassVal_pure)
    (binary_pure' (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
      halfNonnegVal_pure experimentExactMassVal_pure)

/-- Pure exact total mass `(1/2 * Z_null + 1/2 * Z_structured)` of `modelChoice`. -/
def modelChoiceTotalMassVal {items count : Nat} :
    Val (ExperimentCtx items count) (.real .nonneg) :=
  let masses := @modelChoiceMassesVal items count
  ch% masses.1 + masses.2

theorem modelChoiceTotalMassVal_pure {items count : Nat} :
    Pure (@modelChoiceTotalMassVal items count) :=
  binary_pure' (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
    (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, modelChoiceMassesVal_pure⟩⟩)
    (Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr ⟨rfl, modelChoiceMassesVal_pure⟩⟩)

private theorem half_threshold_true :
    Probability.Measure.Real.uniform01
        (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
            Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val))
          (Set.singleton true)) =
      ENNReal.finite (Space.Values.literalPoint (place := .top) (.real .nonneg) halfNonnegRat) := by
  have hMap := RePPL.Ch.Carrier.Uniform.uniform_threshold halfUnitRat
  have hAt := congrArg (fun m : Measure (Space.discrete Bool) => m (Set.singleton true)) hMap
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _)] at hAt
  refine hAt.trans ?_
  rw [Probability.Discrete.FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
  have hInt : (RePPL.Ch.Carrier.Threshold.thresholdMeasure halfUnitRat).integral (fun value =>
        if @decide ((Set.singleton true) value) (Classical.propDecidable _) then 1 else 0) =
      RePPL.Ch.Carrier.Threshold.thresholdValue halfUnitRat := by
    change RePPL.Ch.Carrier.Threshold.thresholdComplement halfUnitRat *
        (if @decide (false = true) (Classical.propDecidable _) then 1 else 0) +
      (RePPL.Ch.Carrier.Threshold.thresholdValue halfUnitRat *
        (if @decide (true = true) (Classical.propDecidable _) then 1 else 0) + 0) = _
    simp
  rw [hInt]
  change ENNReal.finite (NNReal.ofRat (RePPL.Ch.Carrier.Threshold.thresholdValue halfUnitRat).val _) = _
  apply congrArg ENNReal.finite
  apply Subtype.ext
  change Dedekind.selection.ofRat _ = Dedekind.selection.ofRat (1 / 2)
  rfl

private theorem half_threshold_false :
    Probability.Measure.Real.uniform01
        (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
            Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val))
          (Set.singleton false)) =
      ENNReal.finite (Space.Values.literalPoint (place := .top) (.real .nonneg) halfNonnegRat) := by
  have hMap := RePPL.Ch.Carrier.Uniform.uniform_threshold halfUnitRat
  have hAt := congrArg (fun m : Measure (Space.discrete Bool) => m (Set.singleton false)) hMap
  rw [Measure.map_apply _ _ _ (Space.discrete_measurable _)] at hAt
  refine hAt.trans ?_
  rw [Probability.Discrete.FiniteMeasure.toMeasure_apply _ _ (Space.discrete_measurable _)]
  have hInt : (RePPL.Ch.Carrier.Threshold.thresholdMeasure halfUnitRat).integral (fun value =>
        if @decide ((Set.singleton false) value) (Classical.propDecidable _) then 1 else 0) =
      RePPL.Ch.Carrier.Threshold.thresholdComplement halfUnitRat := by
    change RePPL.Ch.Carrier.Threshold.thresholdComplement halfUnitRat *
        (if @decide (false = false) (Classical.propDecidable _) then 1 else 0) +
      (RePPL.Ch.Carrier.Threshold.thresholdValue halfUnitRat *
        (if @decide (true = false) (Classical.propDecidable _) then 1 else 0) + 0) = _
    simp
  rw [hInt]
  change ENNReal.finite (NNReal.ofRat (RePPL.Ch.Carrier.Threshold.thresholdComplement halfUnitRat).val _) = _
  apply congrArg ENNReal.finite
  apply Subtype.ext
  change Dedekind.selection.ofRat _ = Dedekind.selection.ofRat (1 / 2)
  congr 1
  decide +kernel

/-- Exact unnormalized measure of unmodified `TheoryFormation2010.Model.modelChoice`
matches `RuntimeBoolean.measure` on `modelChoiceMassesVal` at every set of Booleans. -/
@[trust_claim] theorem modelChoice_measure {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) (s : Set Bool) :
    (meaning (@modelChoice items count) modelChoice_safe input).val s =
      RuntimeBoolean.measure
        (meaning (@modelChoiceMassesVal items count)
          (Safe.of_pure modelChoiceMassesVal_pure _) input) s := by
  let leftBranch : Code (.unit :: .bool :: .real .unitInterval :: ExperimentCtx items count) .sfin .bool :=
    ch% tuples, values, mask, _, _, _ ⊢ do
      let partition ← experiment tuples values mask
      return true
  let rightBranch : Code (.unit :: .bool :: .real .unitInterval :: ExperimentCtx items count) .sfin .bool :=
    ch% tuples, values, mask, _, _, _ ⊢ do
      nullModel tuples values mask
      return false
  let scrut : Val (.bool :: .real .unitInterval :: ExperimentCtx items count) (.sum .unit .unit) :=
    ch% structured ⊢ if structured then inl () else inr ()
  let sumBody : Code (.bool :: .real .unitInterval :: ExperimentCtx items count) .sfin .bool :=
    Code.sumCases scrut leftBranch rightBranch
  let ltVal : Val (.real .unitInterval :: ExperimentCtx items count) .bool :=
    ch% draw ⊢ draw < halfUnitRat
  let innerBind : Code (.real .unitInterval :: ExperimentCtx items count) .sfin .bool :=
    Code.bind (Code.ret ltVal) sumBody
  have hExpCallSafe : Safe ((@experiment items count).call (mcExpArgs (items := items) (count := count)))
      Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe experiment_safe (fun v => mcExpArgs_safe v)
  have hNullCallSafe : Safe ((@nullModel items count).call (mcExpArgs (items := items) (count := count)))
      Measure.Set.univ :=
    Safe.Substituted.phraseCall_safe nullModel_safe (fun v => mcExpArgs_safe v)
  have hLeftSafe : Safe leftBranch Measure.Set.univ :=
    Safe.bind hExpCallSafe (Safe.ret (Safe.bool true))
  have hRightSafe : Safe rightBranch Measure.Set.univ :=
    Safe.bind hNullCallSafe (Safe.ret (Safe.bool false))
  have hScrutSafe : Safe scrut Measure.Set.univ :=
    Safe.ite (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit)
  have hSumSafe : Safe sumBody Measure.Set.univ :=
    Safe.sumCases hScrutSafe (safe_restrict _ (fun _ _ => trivial) hLeftSafe)
      (safe_restrict _ (fun _ _ => trivial) hRightSafe)
  have hInnerSafe : Safe innerBind Measure.Set.univ :=
    Safe.bind (Safe.ret (Safe.of_pure mcLt_pure _)) hSumSafe
  have hLeftLaw : ∀ (u : Unit) (b : Bool) (d : (space (.real .unitInterval)).Carrier),
      meaning leftBranch hLeftSafe (u, b, d, input) =
        SFinite.scale (space .bool)
          (ENNReal.finite (meaning (@experimentExactMassVal items count)
            (Safe.of_pure experimentExactMassVal_pure _) input),
           SFinite.pure (space .bool) true) := by
    intro u b d
    change Laws.embed (Grade.join .sfin .prob) (space .bool) (meaning leftBranch hLeftSafe (u, b, d, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hLeftSafe hExpCallSafe
      (Safe.ret (Safe.bool true)) (u, b, d, input)]
    have hSub : meaning ((@experiment items count).call (mcExpArgs (items := items) (count := count)))
        hExpCallSafe (u, b, d, input) = meaning (@experiment items count) experiment_safe input := by
      refine subst_at (@experiment items count) experiment_safe
        (mcExpArgs (items := items) (count := count)).substitution
        (fun v => mcExpArgs_safe v) hExpCallSafe (u, b, d, input) input fun {_} v => ?_
      cases v with
      | head => exact Safe.Values.var_apply _ _ _
      | tail v =>
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail v =>
              cases v with
              | head => exact Safe.Values.var_apply _ _ _
              | tail v => nomatch v
    rw [hSub]
    have hConst : Hom.comp (Laws.embed .prob (space .bool))
        (Hom.comp (meaning (Code.ret (context := .tensor [items] .nat :: .unit :: .bool :: .real .unitInterval :: ExperimentCtx items count) (.bool true)) (Safe.ret (Safe.bool true)))
          (Space.pair (Hom.identity _) (Hom.constant _ _ (u, b, d, input)))) =
        Hom.constant _ _ (SFinite.pure (space .bool) true) := by
      refine Hom.ext fun _ => ?_
      change Laws.embed .prob (space .bool)
        (meaning (Code.ret (context := .tensor [items] .nat :: .unit :: .bool :: .real .unitInterval :: ExperimentCtx items count) (.bool true)) (Safe.ret (Safe.bool true)) _) = _
      rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.bool true)) (Safe.bool true),
        Space.Laws.embed_unit .prob, Safe.Rules.bool_apply]
      rfl
    rw [hConst, SFinite.bind_const]
    change SFinite.scale (space .bool)
      (SFinite.mass (space (.tensor [items] .nat)) (meaning (@experiment items count) experiment_safe input),
       SFinite.pure (space .bool) true) = _
    rw [experiment_mass input]
  have hRightLaw : ∀ (u : Unit) (b : Bool) (d : (space (.real .unitInterval)).Carrier),
      meaning rightBranch hRightSafe (u, b, d, input) =
        SFinite.scale (space .bool)
          (ENNReal.finite (meaning (@nullModelExactMassVal items count)
            (Safe.of_pure nullModelExactMassVal_pure _) input),
           SFinite.pure (space .bool) false) := by
    intro u b d
    change Laws.embed (Grade.join .sfin .prob) (space .bool) (meaning rightBranch hRightSafe (u, b, d, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hRightSafe hNullCallSafe
      (Safe.ret (Safe.bool false)) (u, b, d, input)]
    have hSub : meaning ((@nullModel items count).call (mcExpArgs (items := items) (count := count)))
        hNullCallSafe (u, b, d, input) = meaning (@nullModel items count) nullModel_safe input := by
      refine subst_at (@nullModel items count) nullModel_safe
        (mcExpArgs (items := items) (count := count)).substitution
        (fun v => mcExpArgs_safe v) hNullCallSafe (u, b, d, input) input fun {_} v => ?_
      cases v with
      | head => exact Safe.Values.var_apply _ _ _
      | tail v =>
          cases v with
          | head => exact Safe.Values.var_apply _ _ _
          | tail v =>
              cases v with
              | head => exact Safe.Values.var_apply _ _ _
              | tail v => nomatch v
    rw [hSub, nullModel_unit_law input]
    change SFinite.bind (SFinite.scale (space .unit) (_, SFinite.pure (space .unit) ())) _ = _
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    apply congrArg (SFinite.scale (space .bool))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space .bool)
      (meaning (Code.ret (context := .unit :: .unit :: .bool :: .real .unitInterval :: ExperimentCtx items count) (.bool false)) (Safe.ret (Safe.bool false)) _) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.bool false)) (Safe.bool false),
      Space.Laws.embed_unit .prob, Safe.Rules.bool_apply]
  have hInnerLaw : ∀ d : (space (.real .unitInterval)).Carrier,
      meaning innerBind hInnerSafe (d, input) =
        if Carrier.Base.base.lt d.val (Carrier.Base.base.rat halfUnitRat.val) = true then
          SFinite.scale (space .bool)
            (ENNReal.finite (meaning (@experimentExactMassVal items count)
              (Safe.of_pure experimentExactMassVal_pure _) input),
             SFinite.pure (space .bool) true)
        else
          SFinite.scale (space .bool)
            (ENNReal.finite (meaning (@nullModelExactMassVal items count)
              (Safe.of_pure nullModelExactMassVal_pure _) input),
             SFinite.pure (space .bool) false) := by
    intro d
    change Laws.embed (Grade.join .prob .sfin) (space .bool) (meaning innerBind hInnerSafe (d, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin) _ _ hInnerSafe
      (Safe.ret (Safe.of_pure mcLt_pure _)) hSumSafe (d, input),
      Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.of_pure mcLt_pure _)) (Safe.of_pure mcLt_pure _),
      Space.Laws.embed_unit .prob, SFinite.pure_bind]
    change meaning sumBody hSumSafe (meaning ltVal (Safe.of_pure mcLt_pure _) (d, input), d, input) = _
    have hLtEval : meaning ltVal (Safe.of_pure mcLt_pure _) (d, input) =
        Carrier.Base.base.lt d.val (Carrier.Base.base.rat halfUnitRat.val) := by
      rw [Safe.Values.binary_apply _ _ _ (Safe.binary _ (Safe.var _) (Safe.literal _ _)) (Safe.var _) (Safe.literal _ _),
        Safe.Values.var_apply, Safe.Rules.literal_apply]
      rfl
    rw [hLtEval, Safe.Meaning.sumCases_everywhere _ _ _ hSumSafe hScrutSafe hLeftSafe hRightSafe,
      Space.Operations.sumCases_apply]
    have hScrutTrue : meaning scrut hScrutSafe (true, d, input) =
        (Sum.inl () : (space (.sum .unit .unit)).Carrier) := by
      rw [Safe.Values.ite_apply _ _ _ hScrutSafe (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit),
        Safe.Values.var_apply]
      change (bif true then meaning (Phrase.inl (context := .bool :: .real .unitInterval :: ExperimentCtx items count) .unit) (Safe.inl Safe.unit) (true, d, input) else _) = _
      rw [Bool.cond_true, Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply]
    have hScrutFalse : meaning scrut hScrutSafe (false, d, input) =
        (Sum.inr () : (space (.sum .unit .unit)).Carrier) := by
      rw [Safe.Values.ite_apply _ _ _ hScrutSafe (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit),
        Safe.Values.var_apply]
      change (bif false then _ else meaning (Phrase.inr (context := .bool :: .real .unitInterval :: ExperimentCtx items count) .unit) (Safe.inr Safe.unit) (false, d, input)) = _
      rw [Bool.cond_false, Safe.Rules.inr_apply _ _ Safe.unit, Safe.Rules.unit_apply]
    cases hb : Carrier.Base.base.lt d.val (Carrier.Base.base.rat halfUnitRat.val) with
    | false =>
        rw [hScrutFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hRightLaw () false d
    | true =>
        rw [hScrutTrue]
        simp only [↓reduceIte]
        exact hLeftLaw () true d
  have hPairEval :
      meaning (@modelChoiceMassesVal items count) (Safe.of_pure modelChoiceMassesVal_pure _) input =
        (Space.Operations.binaryValue (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          (Space.Values.literalPoint (place := .top) (.real .nonneg) halfNonnegRat,
           meaning (@nullModelExactMassVal items count) (Safe.of_pure nullModelExactMassVal_pure _) input),
         Space.Operations.binaryValue (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          (Space.Values.literalPoint (place := .top) (.real .nonneg) halfNonnegRat,
           meaning (@experimentExactMassVal items count) (Safe.of_pure experimentExactMassVal_pure _) input)) := by
    have hFstS : Safe (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
        halfNonnegVal (@nullModelExactMassVal items count)) Measure.Set.univ :=
      Safe.binary _ (Safe.literal _ _) (Safe.of_pure nullModelExactMassVal_pure _)
    have hSndS : Safe (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
        halfNonnegVal (@experimentExactMassVal items count)) Measure.Set.univ :=
      Safe.binary _ (Safe.literal _ _) (Safe.of_pure experimentExactMassVal_pure _)
    change meaning (Phrase.pair
        (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) halfNonnegVal (@nullModelExactMassVal items count))
        (Phrase.binary (.mul (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl) halfNonnegVal (@experimentExactMassVal items count)))
      (Safe.pair hFstS hSndS) input = _
    rw [Safe.Rules.pair_apply _ _ (Safe.pair hFstS hSndS) hFstS hSndS,
      Safe.Values.binary_apply _ _ _ hFstS (Safe.literal _ _) (Safe.of_pure nullModelExactMassVal_pure _),
      Safe.Values.binary_apply _ _ _ hSndS (Safe.literal _ _) (Safe.of_pure experimentExactMassVal_pure _),
      Safe.Rules.literal_apply]
  have hOuter : meaning (@modelChoice items count) modelChoice_safe input =
      SFinite.bind (SFinite.ofProbability Space.Primitive.uniformLaw)
        (Hom.comp (Laws.embed .sfin (space .bool))
          (Hom.comp (meaning innerBind hInnerSafe)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) := by
    have hB := Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin)
      (Code.prim (context := ExperimentCtx items count) .uniform .argsNil)
      innerBind modelChoice_safe Safe.uniform hInnerSafe input
    refine hB.trans ?_
    have hP : meaning (Code.prim (context := ExperimentCtx items count) .uniform .argsNil) Safe.uniform input =
        Space.Primitive.uniformLaw :=
      Safe.Rules.prim_apply .uniform .argsNil Safe.uniform Safe.argsNil input
    rw [hP]
    rfl
  have hUnifEqual : Measure.map (SFinite.ofProbability Space.Primitive.uniformLaw).val
      (fun draw => draw)
      (Probability.StandardBorel.correspondence Measure.StandardBorel.unitInterval).forward_measurable =
        Probability.Measure.Real.uniform01 :=
    Ch.Carrier.Law.Function.uniformQBSLaw_measure
  have hUnifAt : ∀ (A : Set (space (.real .unitInterval)).Carrier),
      Probability.Measure.Real.unitBorel.Measurable A →
      (SFinite.ofProbability Space.Primitive.uniformLaw).val A =
        Probability.Measure.Real.uniform01 A := by
    intro A hA
    rw [← hUnifEqual]
    exact (Measure.map_apply _ _ _ hA).symm
  have hBoolM : ∀ A : Set Bool, (space .bool).toMeasurable.Measurable A := fun A => by
    rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real Ch.Syntax.FirstOrder.bool.standardBorel]
    trivial
  have hBoolAtoms : ∀ pt : Bool,
      (meaning (@modelChoice items count) modelChoice_safe input).val (Set.singleton pt) =
        RuntimeBoolean.measure
          (meaning (@modelChoiceMassesVal items count)
            (Safe.of_pure modelChoiceMassesVal_pure _) input) (Set.singleton pt) := by
    intro pt
    rw [hOuter, SFinite.bind_val, Measure.bind_apply _ _ (@hBoolM (Set.singleton pt))]
    cases pt with
    | false =>
        rw [RuntimeBoolean.pairMeasure_false, hPairEval]
        have hInt : ∀ d : (space (.real .unitInterval)).Carrier,
            (SFinite.toKernel (Hom.comp (Laws.embed .sfin (space .bool))
              (Hom.comp (meaning innerBind hInnerSafe)
                (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) d) (Set.singleton false) =
              ennrealIndicator
                (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
                  Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val)) (Set.singleton false))
                (fun _ => ENNReal.finite (meaning (@nullModelExactMassVal items count)
                  (Safe.of_pure nullModelExactMassVal_pure _) input)) d := by
          intro d
          change (meaning innerBind hInnerSafe (d, input)).val (Set.singleton false) = _
          rw [hInnerLaw d]
          unfold ennrealIndicator ennrealPiecewise Set.preimage
          cases hb : Carrier.Base.base.lt d.val (Carrier.Base.base.rat halfUnitRat.val) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [SFinite.scale_val, SFinite.pure_val,
                Measure.smul_apply_measurable _ _ (@hBoolM (Set.singleton false)),
                Measure.dirac_apply _ _ (@hBoolM (Set.singleton false))]
              have hb' : Carrier.Base.base.lt d.val (Carrier.Base.base.rat (1 / 2)) = false := hb
              simp only [Set.singleton, hb', ↓reduceIte, ENNReal.mul_one]
          | true =>
              simp only [↓reduceIte]
              rw [SFinite.scale_val, SFinite.pure_val,
                Measure.smul_apply_measurable _ _ (@hBoolM (Set.singleton false)),
                Measure.dirac_apply _ _ (@hBoolM (Set.singleton false))]
              have hb' : Carrier.Base.base.lt d.val (Carrier.Base.base.rat (1 / 2)) = true := hb
              simp only [Set.singleton, hb', Bool.true_eq_false, ↓reduceIte, ENNReal.mul_zero]
        have hBorel : Probability.Measure.Real.unitBorel.Measurable
            (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
              Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val)) (Set.singleton false)) :=
          RePPL.Ch.Carrier.Uniform.threshold_measurable halfUnitRat (Space.discrete_measurable _)
        have hQbs : (space (.real .unitInterval)).toMeasurable.Measurable
            (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
              Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val)) (Set.singleton false)) :=
          (Probability.StandardBorel.correspondence Measure.StandardBorel.unitInterval).forward_measurable hBorel
        rw [lintegral_congr _ hInt, lintegral_indicator _ _ @hQbs, lintegral_const,
          Measure.restrict_apply_univ, hUnifAt _ hBorel, half_threshold_false, ENNReal.mul_comm]
        rfl
    | true =>
        rw [RuntimeBoolean.pairMeasure_true, hPairEval]
        have hInt : ∀ d : (space (.real .unitInterval)).Carrier,
            (SFinite.toKernel (Hom.comp (Laws.embed .sfin (space .bool))
              (Hom.comp (meaning innerBind hInnerSafe)
                (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) d) (Set.singleton true) =
              ennrealIndicator
                (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
                  Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val)) (Set.singleton true))
                (fun _ => ENNReal.finite (meaning (@experimentExactMassVal items count)
                  (Safe.of_pure experimentExactMassVal_pure _) input)) d := by
          intro d
          change (meaning innerBind hInnerSafe (d, input)).val (Set.singleton true) = _
          rw [hInnerLaw d]
          unfold ennrealIndicator ennrealPiecewise Set.preimage
          cases hb : Carrier.Base.base.lt d.val (Carrier.Base.base.rat halfUnitRat.val) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [SFinite.scale_val, SFinite.pure_val,
                Measure.smul_apply_measurable _ _ (@hBoolM (Set.singleton true)),
                Measure.dirac_apply _ _ (@hBoolM (Set.singleton true))]
              have hb' : Carrier.Base.base.lt d.val (Carrier.Base.base.rat (1 / 2)) = false := hb
              simp only [Set.singleton, hb', Bool.false_eq_true, ↓reduceIte, ENNReal.mul_zero]
          | true =>
              simp only [↓reduceIte]
              rw [SFinite.scale_val, SFinite.pure_val,
                Measure.smul_apply_measurable _ _ (@hBoolM (Set.singleton true)),
                Measure.dirac_apply _ _ (@hBoolM (Set.singleton true))]
              have hb' : Carrier.Base.base.lt d.val (Carrier.Base.base.rat (1 / 2)) = true := hb
              simp only [Set.singleton, hb', ↓reduceIte, ENNReal.mul_one]
        have hBorel : Probability.Measure.Real.unitBorel.Measurable
            (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
              Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val)) (Set.singleton true)) :=
          RePPL.Ch.Carrier.Uniform.threshold_measurable halfUnitRat (Space.discrete_measurable _)
        have hQbs : (space (.real .unitInterval)).toMeasurable.Measurable
            (Set.preimage (fun u : (space (.real .unitInterval)).Carrier =>
              Carrier.Base.base.lt u.val (Carrier.Base.base.rat halfUnitRat.val)) (Set.singleton true)) :=
          (Probability.StandardBorel.correspondence Measure.StandardBorel.unitInterval).forward_measurable hBorel
        rw [lintegral_congr _ hInt, lintegral_indicator _ _ @hQbs, lintegral_const,
          Measure.restrict_apply_univ, hUnifAt _ hBorel, half_threshold_true, ENNReal.mul_comm]
        rfl
  by_cases hf : s false <;> by_cases ht : s true
  · have hEq : s = Set.union (Set.singleton false) (Set.singleton true) := by
      funext b; cases b <;> simp [Set.union, Set.singleton, hf, ht]
    have hDisj : Set.Disjoint (Set.singleton false) (Set.singleton true) := by
      intro b h1 h2
      exact Bool.false_ne_true (h1.symm.trans h2)
    rw [hEq, Measure.union_disjoint _ (@hBoolM (Set.singleton false)) (@hBoolM (Set.singleton true)) hDisj,
      Measure.union_disjoint _ (Space.discrete_measurable _) (Space.discrete_measurable _) hDisj,
      hBoolAtoms false, hBoolAtoms true]
  · have hEq : s = Set.singleton false := by
      funext b; cases b <;> simp [Set.singleton, hf, ht]
    rw [hEq, hBoolAtoms false]
  · have hEq : s = Set.singleton true := by
      funext b; cases b <;> simp [Set.singleton, hf, ht]
    rw [hEq, hBoolAtoms true]
  · have hEq : s = Set.empty := by
      funext b; cases b <;> simp [Set.empty, hf, ht]
    rw [hEq]
    exact ((meaning (@modelChoice items count) modelChoice_safe input).val.toOuterMeasure.empty).trans
      (RuntimeBoolean.measure (meaning (@modelChoiceMassesVal items count)
        (Safe.of_pure modelChoiceMassesVal_pure _) input)).toOuterMeasure.empty.symm

/-- Exact total mass (`Mass`) on unmodified `TheoryFormation2010.Model.modelChoice`. -/
@[macro_inline, trust_claim] def modelChoiceExactMass {items count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (ExperimentCtx items count))} :
    Inference.Exact.Law.Continuous.Law.IntegralAnswer encode
      (@modelChoice items count) (fun _ => ENNReal.one) :=
  massOfScalar (@modelChoice items count) modelChoice_safe
    (@modelChoiceTotalMassVal items count) modelChoiceTotalMassVal_pure fun x => by
      let inp := encode x
      change (meaning (@modelChoice items count) modelChoice_safe inp).val Set.univ = _
      rw [modelChoice_measure inp Set.univ, RuntimeBoolean.measure_univ]
      have hFstS : Safe (Phrase.projectFirst (@modelChoiceMassesVal items count)) Measure.Set.univ :=
        Safe.projectFirst (Safe.of_pure modelChoiceMassesVal_pure _)
      have hSndS : Safe (Phrase.projectSecond (@modelChoiceMassesVal items count)) Measure.Set.univ :=
        Safe.projectSecond (Safe.of_pure modelChoiceMassesVal_pure _)
      change ENNReal.finite (NNReal.add _ _) =
        ENNReal.finite (meaning (Phrase.binary (.add (d := .nonneg) (e := .nonneg) (r := .nonneg) rfl)
          (.projectFirst (@modelChoiceMassesVal items count))
          (.projectSecond (@modelChoiceMassesVal items count)))
          (Safe.binary _ hFstS hSndS) inp)
      rw [Safe.Values.binary_apply _ _ _ (Safe.binary _ hFstS hSndS) hFstS hSndS,
        Safe.Rules.projectFirst_apply _ hFstS (Safe.of_pure modelChoiceMassesVal_pure _),
        Safe.Rules.projectSecond_apply _ hSndS (Safe.of_pure modelChoiceMassesVal_pure _)]
      rfl

/-- Exact posterior sampler code for Figure-16 `modelChoice`: computes exact collapsed
`(1/2 * Z_null, 1/2 * Z_structured)` and draws from `RuntimeBoolean.drawBody`. -/
def modelChoiceSamplerCode {items count : Nat} :
    Code (ExperimentCtx items count) .prob .bool :=
  ch% do
    let masses := @modelChoiceMassesVal items count
    RuntimeBoolean.drawBody

/-- Checked exact normalized posterior sampler (`Encoded.NormalizedAnswer`) on unmodified
`TheoryFormation2010.Model.modelChoice` (Figure 16). -/
@[macro_inline, trust_claim] def modelChoicePosterior {items count : Nat}
    {α : Type} {parameters : Measure.Space α}
    (encoding : RePPL.Inference.Exact.Encoded.Encoding parameters (experimentFirstOrder items count)) :
    RePPL.Inference.Exact.Blocks.ExactBlock.Encoded.NormalizedAnswer parameters (experimentFirstOrder items count)
      (@modelChoice items count) encoding where
  exhibit := (@modelChoiceSamplerCode items count).weaken (.real .nonneg)
  holds := by
    let env := experimentFirstOrder items count
    have hSourceInterp : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation env .bool
        (@modelChoice items count) := ⟨modelChoice_safe⟩
    have hSamplerInterp : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation env .bool
        (@modelChoiceSamplerCode items count) :=
      (Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret
        (o := .product (.real .nonneg) (.real .nonneg))
        modelChoiceMassesVal_pure).bind
        (RuntimeBoolean.drawBodyMeaning (environment := env))
    have hCorrect : ∀ input (defined : Measure.IsNormalizable (hSourceInterp.kernel input)),
        hSamplerInterp.kernel input = Measure.normalize (hSourceInterp.kernel input) defined := by
      intro input defined
      have hEntered := Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_bind
        (.product (.real .nonneg) (.real .nonneg)) modelChoiceMassesVal_pure
        hSamplerInterp (RuntimeBoolean.drawBodyMeaning (environment := env)) input
      refine hEntered.trans ?_
      have hPairEq : (@modelChoiceMassesVal items count).eval Carrier.Base.base modelChoiceMassesVal_pure input =
          meaning (@modelChoiceMassesVal items count) (Safe.of_pure modelChoiceMassesVal_pure _)
            (FirstOrder.Values.ofAtomicEnvironmentHom env input) := by
        have h := Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic env
          (.product (.real .nonneg) (.real .nonneg)) (@modelChoiceMassesVal items count)
          modelChoiceMassesVal_pure (Safe.of_pure modelChoiceMassesVal_pure _) input
        exact h.symm
      have hSame : hSourceInterp.kernel input =
          RuntimeBoolean.measure ((@modelChoiceMassesVal items count).eval Carrier.Base.base
            modelChoiceMassesVal_pure input) := by
        rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
          FirstOrder.Values.lawMeasure_eq .sfin .bool, hPairEq]
        apply Measure.ext
        intro s _
        rw [Measure.map_apply _ _ _ trivial]
        exact modelChoice_measure (FirstOrder.Values.ofAtomicEnvironmentHom env input) s
      have hTabDefined : Measure.IsNormalizable
          (RuntimeBoolean.measure ((@modelChoiceMassesVal items count).eval Carrier.Base.base
            modelChoiceMassesVal_pure input)) := hSame ▸ defined
      exact (Measure.normalize_eq_of_smul_eq _ hTabDefined _
          (RuntimeBoolean.drawBody_kernel env _ input)).symm.trans
        (Measure.normalize_congr hSame.symm _ _)
    refine (RePPL.Inference.Exact.Blocks.ExactBlock.Law.toLaw (result := Ch.Syntax.FirstOrder.bool) (encoding := encoding) ⟨_, ?_⟩).holds
    let outer := Carrier.Space.FirstOrderContext.cons (.real .nonneg) env
    let source := hSourceInterp.rename (Renaming.weaken (.real .nonneg)) outer
    let delivered := hSamplerInterp.rename (Renaming.weaken (.real .nonneg)) outer
    refine RePPL.Inference.Exact.Plan.law_view_of
      (measurable := (RePPL.Inference.Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).measurable) source
      ⟨delivered.kernel.precomp (RePPL.Inference.Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).encode
          (RePPL.Inference.Exact.Encoded.Encoding.extend (.real .nonneg) (inner := encoding)).measurable,
        fun point _ defined => ?_, ⟨delivered, rfl⟩⟩
    obtain ⟨parameter, normalizer⟩ := point
    change delivered.kernel (normalizer, encoding.encode parameter) =
      Measure.normalize (source.kernel (normalizer, encoding.encode parameter)) defined
    rw [Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply delivered hSamplerInterp,
      Renaming.eval_weaken]
    have hSame := Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply source
      hSourceInterp (normalizer, encoding.encode parameter)
    rw [Renaming.eval_weaken] at hSame
    exact (hCorrect (encoding.encode parameter) (hSame ▸ defined)).trans
      (Measure.normalize_congr hSame.symm _ _)

end ModelChoice

section ScalableExperiment

/-- Canonical collapsed single-sort IRM target matching `TheoryFormation2010.Model.experiment`
(`θ = 1`, `Beta(1, 1)` block rates) for scalable collapsed MCMC / IBIS inference. -/
def canonExperiment {items count : Nat} :
    Code (ExperimentCtx items count) .sfin (.list .nat) :=
  ch% tuples, values, mask ⊢ do
    let labels ← lift (crpPriorCode 1 0 (rangePositionsCode items))
    score (relationEvidence 1 (listToTensorCode items labels) tuples values mask)
    return labels

@[trust_claim] theorem canonExperiment_safe {items count : Nat} :
    Safe (@canonExperiment items count) Measure.Set.univ :=
  Safe.bind (Safe.lift (crpPriorCode_safe rfl rfl (Safe.of_pure (rangePositionsCode_pure items) _)))
    (Safe.bind (Safe.score (relationEvidence_safe (Safe.of_pure onePosVal_pure _)
        (listToTensorCode_safe items (Safe.var _)) (Safe.var _) (Safe.var _) (Safe.var _)))
      (Safe.ret (Safe.var _)))

theorem lit_one_all_val {context : Ctx} (input : (environment context).Carrier) :
    (meaning (Val.literal (context := context) (.real .all) ⟨1, rfl⟩)
      (Safe.of_pure rfl _) input).val = onePosPt.val := by
  rw [Safe.Rules.literal_apply]
  rfl

theorem lit_zero_all_val' {context : Ctx} (input : (environment context).Carrier) :
    (meaning (Val.literal (context := context) (.real .all) ⟨0, rfl⟩)
      (Safe.of_pure rfl _) input).val = Dedekind.zero := by
  rw [Safe.Rules.literal_apply]
  exact Dedekind.ofRat_zero

theorem lit_one_infinitePY {context : Ctx} (input : (environment context).Carrier) :
    InfinitePY (meaning (Val.literal (context := context) (.real .all) ⟨1, rfl⟩)
      (Safe.of_pure rfl _) input).val
      (meaning (Val.literal (context := context) (.real .all) ⟨0, rfl⟩)
      (Safe.of_pure rfl _) input).val := by
  rw [lit_one_all_val, lit_zero_all_val']
  exact crp_infinitePY onePosPt.property

theorem canonExperiment_posterior {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) :
    let reg : InfinitePY onePosPt.val Dedekind.zero := crp_infinitePY onePosPt.property
    decodeListMeasure (meaning (@canonExperiment items count) canonExperiment_safe input) =
      (pyPriorMeasure onePosPt.val Dedekind.zero reg items).withDensity fun z =>
        relationEvidenceVal onePosPt (listToTensor items z) input.2.2.1 input.2.1 input.1 := by
  intro reg
  let θOne : Val (ExperimentCtx items count) (.real .all) := ch% 1
  let dZero : Val (ExperimentCtx items count) (.real .all) := ch% 0
  let ev : Val (.list .nat :: ExperimentCtx items count) (.real .nonneg) :=
    ch% tuples, values, mask, labels ⊢
      relationEvidence 1 (listToTensorCode items labels) tuples values mask
  have hPriorSafe : Safe (crpPriorCode θOne dZero (rangePositionsCode items)) Measure.Set.univ :=
    crpPriorCode_safe rfl rfl (Safe.of_pure (rangePositionsCode_pure items) _)
  have hEvSafe : Safe ev Measure.Set.univ :=
    relationEvidence_safe (Safe.of_pure onePosVal_pure _) (listToTensorCode_safe items (Safe.var _))
      (Safe.var _) (Safe.var _) (Safe.var _)
  have hTailSafe : Safe (Code.bind (.score ev) (.ret (.var (.tail .head)))) Measure.Set.univ :=
    Safe.bind (Safe.score hEvSafe) (Safe.ret (Safe.var _))
  have hPriorLaw := crpPriorCode_decodeListMeasure (experimentFirstOrder items count)
    (θ := θOne) (d := dZero) (items := rangePositionsCode items) rfl rfl
    (rangePositionsCode_pure items) (fun inp => lit_one_infinitePY inp) input
  rw [rangePositionsCode_apply, List.length_range] at hPriorLaw
  simp only [θOne, dZero, lit_one_all_val, lit_zero_all_val'] at hPriorLaw
  have hBind := Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := Grade.join .sfin .prob)
    (.lift (crpPriorCode θOne dZero (rangePositionsCode items)))
    (Code.bind (.score ev) (.ret (.var (.tail .head)))) (Safe.bind (Safe.lift hPriorSafe) hTailSafe)
    (Safe.lift hPriorSafe) hTailSafe input
  have hTailVal : ∀ zEnc : (space (.list .nat)).Carrier,
      meaning (Code.bind (.score ev) (.ret (.var (.tail .head)))) hTailSafe (zEnc, input) =
        SFinite.scale (space (.list .nat))
          (ENNReal.finite (meaning ev hEvSafe (zEnc, input)), SFinite.pure (space (.list .nat)) zEnc) := by
    intro zEnc
    change Laws.embed (Grade.join .sfin .prob) (space (.list .nat))
      (meaning (Code.bind (.score ev) (.ret (.var (.tail .head)))) hTailSafe (zEnc, input)) = _
    rw [Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ hTailSafe
      (Safe.score hEvSafe) (Safe.ret (Safe.var _)) (zEnc, input),
      Safe.Rules.score_apply _ (Safe.score hEvSafe) hEvSafe (zEnc, input),
      Space.Primitive.scoreValue_apply]
    change SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
      (SFinite.score (ENNReal.finite (meaning ev hEvSafe (zEnc, input))))) _ = _
    rw [SFinite.bind_map, SFinite.score_bind]
    apply congrArg (SFinite.scale (space (.list .nat)))
    refine Prod.ext rfl ?_
    change Laws.embed .prob (space (.list .nat))
      (meaning (Code.ret (context := .unit :: .list .nat :: ExperimentCtx items count)
        (.var (.tail .head))) (Safe.ret (Safe.var _)) ((), zEnc, input)) = _
    rw [Safe.Rules.ret_everywhere_of _ (Safe.ret (Safe.var _)) (Safe.var _), Space.Laws.embed_unit .prob,
      Safe.Values.var_apply]
    rfl
  apply Measure.ext
  intro set _
  unfold decodeListMeasure
  have hModelEq : meaning (@canonExperiment items count) canonExperiment_safe input =
      Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space (.list .nat))
        (meaning (Code.bind (.lift (crpPriorCode θOne dZero (rangePositionsCode items)))
          (Code.bind (.score ev) (.ret (.var (.tail .head)))))
          (Safe.bind (Safe.lift hPriorSafe) hTailSafe) input) := rfl
  rw [Measure.map_apply _ _ _ trivial, hModelEq, hBind, SFinite.bind_val,
    Measure.bind_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial)]
  change lintegral ((Laws.embed .sfin (space (.list .nat))).apply
    (meaning (.lift (crpPriorCode θOne dZero (rangePositionsCode items))) (Safe.lift hPriorSafe) input)).val _ = _
  rw [meaning_lift _ hPriorSafe input]
  change lintegral (Laws.embed .prob (space (.list .nat))
    (meaning (crpPriorCode θOne dZero (rangePositionsCode items)) hPriorSafe input)).val _ = _
  have hIntegrand : ∀ zEnc : (space (.list .nat)).Carrier,
      (SFinite.toKernel (Hom.comp (Laws.embed (Grade.join .sfin .prob) (space (.list .nat)))
        (Hom.comp (meaning (Code.bind (.score ev) (.ret (.var (.tail .head)))) hTailSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) zEnc)
        (Set.preimage (FirstOrder.List.decode (element := .nat)) set) =
      ENNReal.mul (ENNReal.finite (meaning ev hEvSafe (zEnc, input)))
        (if set (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero) := by
    intro zEnc
    change (meaning _ hTailSafe (zEnc, input)).val _ = _
    rw [hTailVal zEnc, SFinite.scale_val, SFinite.pure_val,
      Measure.smul_apply_measurable _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial),
      Measure.dirac_apply _ _ (@RePPL.Distributions.Stick.History.history_discrete_measurable set trivial)]
    rfl
  rw [lintegral_congr _ hIntegrand]
  have hMapEq :
      lintegral (Laws.embed .prob (space (.list .nat))
          (meaning (crpPriorCode θOne dZero (rangePositionsCode items)) hPriorSafe input)).val
        (fun zEnc => ENNReal.mul (ENNReal.finite (meaning ev hEvSafe (zEnc, input)))
          (if set (FirstOrder.List.decode (element := .nat) zEnc) then ENNReal.one else ENNReal.zero)) =
      lintegral (decodeListMeasure (Laws.embed .prob (space (.list .nat))
          (meaning (crpPriorCode θOne dZero (rangePositionsCode items)) hPriorSafe input)))
        (fun z => ENNReal.mul
          (ENNReal.finite (meaning ev hEvSafe (FirstOrder.List.encode (element := .nat) z, input)))
          (if set z then ENNReal.one else ENNReal.zero)) := by
    unfold decodeListMeasure
    rw [lintegral_map _ (FirstOrder.List.decode (element := .nat))
      RePPL.Distributions.Stick.History.history_discrete_measurable
      (fun _ => Space.discrete_measurable _)]
    refine lintegral_congr _ fun zEnc => by rw [FirstOrder.List.encode_decode]
  rw [hMapEq, hPriorLaw]
  have hLenAe : (pyPriorMeasure onePosPt.val Dedekind.zero reg items).AE fun z => z.length = items := by
    have hNull : pyPriorMeasure onePosPt.val Dedekind.zero reg items (fun z => ¬ (z.length = items)) =
        ENNReal.zero := by
      rw [← pitmanYorPartition_eq_pyPrior onePosPt.property items]
      unfold Probability.Measure.Stick.pitmanYorPartition
      rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
      have hZero : ennrealIndicator (fun z => ¬ (z.length = items))
          (fun seating => if PitmanYor.Valid seating ∧ seating.length = items then
            ENNReal.ofReal (PitmanYor.seatingMass onePosPt.val Dedekind.zero seating)
           else ENNReal.zero) = fun _ => ENNReal.zero := by
        funext z
        unfold ennrealIndicator ennrealPiecewise
        by_cases h : z.length = items <;> simp [h]
      rw [hZero, lintegral_zero]
    exact hNull
  rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
  refine lintegral_congr_ae (hLenAe.mono fun z hLen => ?_)
  have hEvEq : ENNReal.finite (meaning ev hEvSafe (FirstOrder.List.encode (element := .nat) z, input)) =
      relationEvidenceVal onePosPt (listToTensor items z) input.2.2.1 input.2.1 input.1 := by
    refine (relationEvidence_apply (context := .list .nat :: ExperimentCtx items count)
      (Safe.of_pure onePosVal_pure _) (listToTensorCode_safe items (Safe.var _))
      (Safe.var _) (Safe.var _) (Safe.var _)
      (FirstOrder.List.encode (element := .nat) z, input)).trans ?_
    rw [onePosVal_apply,
      listToTensorCode_apply (context := .list .nat :: ExperimentCtx items count)
        items (Safe.var _) (FirstOrder.List.encode (element := .nat) z, input)
        (by rw [Safe.Values.var_apply]; exact (congrArg List.length (FirstOrder.List.decode_encode (element := .nat) z)).trans hLen)]
    simp only [Safe.Values.var_apply]
    change relationEvidenceVal _ (listToTensor items (FirstOrder.List.decode (element := .nat) (FirstOrder.List.encode (element := .nat) z))) _ _ _ = _
    rw [FirstOrder.List.decode_encode]
    rfl
  dsimp only
  rw [hEvEq]
  unfold ennrealIndicator ennrealPiecewise
  by_cases hMem : set z
  · simp [hMem, ENNReal.mul_one]
  · simp [hMem, ENNReal.mul_zero]

/-- Canonicalized unmodified `TheoryFormation2010.Model.experiment` equals `canonExperiment`. -/
@[trust_claim] theorem canonExperiment_eq_experiment_map {items count : Nat}
    (input : (environment (ExperimentCtx items count)).Carrier) :
    decodeListMeasure (meaning (@canonExperiment items count) canonExperiment_safe input) =
      ((meaning (@experiment items count) experiment_safe input).val.map
        (toListTensor (items := items)) toListTensor_measurable).map
      PitmanYor.canon (MeasurableMap.from_discrete (Space.discrete (List Nat)) _) := by
  rw [canonExperiment_posterior input, experiment_canon_law input,
    pitmanYorPartition_eq_pyPrior onePosPt.property items]

/-- Checked collapsed CRP Gibbs sweep (`InvariantSampler`) for `TheoryFormation2010.Model.experiment`. -/
@[macro_inline, trust_claim] def experimentGibbs {items count : Nat}
    {X : Inference.Core.Law.QSpace.{0}}
    {encode : Hom X (environment (ExperimentCtx items count))} :
    Inference.Core.Law.LawAnswer (invariantAt encode (.list .nat))
      (@canonExperiment items count) :=
  let θOne : Val (ExperimentCtx items count) (.real .all) := ch% 1
  let dZero : Val (ExperimentCtx items count) (.real .all) := ch% 0
  let logLik : Val (.list .nat :: ExperimentCtx items count) LogWeight :=
    ch% tuples, values, mask, labels ⊢
      relationLogLik 1 (listToTensorCode items labels) tuples values mask
  have hLogSafe : Safe logLik Measure.Set.univ :=
    relationLogLik_safe (Safe.of_pure onePosVal_pure _) (listToTensorCode_safe items (Safe.var _))
      (Safe.var _) (Safe.var _) (Safe.var _)
  crpSweep canonExperiment_safe (rangePositionsCode items)
    (Safe.of_pure (rangePositionsCode_pure items) _)
    θOne dZero rfl rfl logLik hLogSafe (fun _ => items)
    (fun x => lit_one_infinitePY (encode x))
    (fun x => by
      change decodeListMeasure (meaning (@canonExperiment items count) canonExperiment_safe (encode x)) = _
      rw [canonExperiment_posterior (encode x)]
      have hPriorCongr :
          pyPriorMeasure (meaning θOne (Safe.of_pure rfl _) (encode x)).val
            (meaning dZero (Safe.of_pure rfl _) (encode x)).val
            (lit_one_infinitePY (encode x)) items =
          pyPriorMeasure onePosPt.val Dedekind.zero (crp_infinitePY onePosPt.property) items := by
        simp only [θOne, dZero, lit_one_all_val, lit_zero_all_val']
      rw [hPriorCongr]
      have hLenAe : (pyPriorMeasure onePosPt.val Dedekind.zero (crp_infinitePY onePosPt.property) items).AE
          fun z => z.length = items := by
        have hNull : pyPriorMeasure onePosPt.val Dedekind.zero (crp_infinitePY onePosPt.property) items
            (fun z => ¬ (z.length = items)) = ENNReal.zero := by
          rw [← pitmanYorPartition_eq_pyPrior onePosPt.property items]
          unfold Probability.Measure.Stick.pitmanYorPartition
          rw [Measure.withDensity_apply _ _ trivial, ← lintegral_indicator _ _ trivial]
          have hZero : ennrealIndicator (fun z => ¬ (z.length = items))
              (fun seating => if PitmanYor.Valid seating ∧ seating.length = items then
                ENNReal.ofReal (PitmanYor.seatingMass onePosPt.val Dedekind.zero seating)
               else ENNReal.zero) = fun _ => ENNReal.zero := by
            funext z
            unfold ennrealIndicator ennrealPiecewise
            by_cases h : z.length = items <;> simp [h]
          rw [hZero, lintegral_zero]
        exact hNull
      apply Measure.ext
      intro s _
      rw [Measure.withDensity_apply _ _ trivial, Measure.withDensity_apply _ _ trivial,
        ← lintegral_indicator _ _ trivial, ← lintegral_indicator _ _ trivial]
      refine lintegral_congr_ae (hLenAe.mono fun z hLen => ?_)
      have hLogEq : ENNReal.finite (decodeLog (meaning logLik hLogSafe
            (FirstOrder.List.encode (element := .nat) z, encode x))) =
          relationEvidenceVal onePosPt (listToTensor items z)
            (encode x).2.2.1 (encode x).2.1 (encode x).1 := by
        refine (relationLogLik_apply (context := .list .nat :: ExperimentCtx items count)
          (Safe.of_pure onePosVal_pure _) (listToTensorCode_safe items (Safe.var _))
          (Safe.var _) (Safe.var _) (Safe.var _)
          (FirstOrder.List.encode (element := .nat) z, encode x)).trans ?_
        rw [onePosVal_apply,
          listToTensorCode_apply (context := .list .nat :: ExperimentCtx items count)
            items (Safe.var _) (FirstOrder.List.encode (element := .nat) z, encode x)
            (by rw [Safe.Values.var_apply]; exact (congrArg List.length (FirstOrder.List.decode_encode (element := .nat) z)).trans hLen)]
        simp only [Safe.Values.var_apply]
        change relationEvidenceVal _ (listToTensor items (FirstOrder.List.decode (element := .nat) (FirstOrder.List.encode (element := .nat) z))) _ _ _ = _
        rw [FirstOrder.List.decode_encode]
        rfl
      unfold ennrealIndicator ennrealPiecewise
      by_cases hS : s z
      · simp only [hS, ↓reduceIte, hLogEq]
      · simp only [hS, ↓reduceIte])

/-- Checked sequential collapsed IBIS (`WeightedSampler`) for streaming `TheoryFormation2010`
binary-relation batches (specialization of `IRM2006.Inference.singleSortIbis` at `arity = 2`,
`shape = 1`, `θ = 1`). -/
@[macro_inline, trust_claim] def experimentIbis {items particleCount : Nat} [NeZero particleCount]
    {X : Inference.Core.Law.QSpace.{0}}
    {encodeBatches : Hom X (space (.list (.list (RawObsTy items 2))))}
    (threshold : Discrete.NNRat) :
    Inference.Core.Law.LawAnswer
      (weightedPopulationAt
        (Space.pair encodeBatches
          (Space.pair (Hom.constant X (space (.real .positive)) onePosPt)
            (Space.pair (Hom.constant X (space (.real .positive)) onePosPt)
              (Hom.constant X (environment []) ()))))
        (IbisStateTy items 2) particleCount)
      (@canonSingleSortIbisModel items 2) :=
  singleSortIbis (items := items) (arity := 2) (particleCount := particleCount) threshold

end ScalableExperiment

end Examples.Papers.TheoryFormation2010.Inference
