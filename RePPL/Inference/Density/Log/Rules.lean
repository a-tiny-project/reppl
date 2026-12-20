module

public import RePPL.Api
public import RePPL.Inference.Core.Rules
public import RePPL.Inference.Density.Log.Request
public import RePPL.Inference.Density.Combinators
public import RePPL.Ch.Carrier.Stock.Discrete
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import Probability.QuasiBorel.SFinite.Product
public import Probability.QuasiBorel.SFinite.Weight
public import Probability.Measure.Additive.Atom
public import Probability.Measure.Integral.Density.Atoms
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Log.Rules

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)
open Probability.Real.Construction
open Probability.Analysis (exp exp_positive exp_add exp_zero exp_log log_exp)
open Probability.Analysis.Logarithm (logIntegral)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Density.Law (densityWith densityAt sectionWeight programLaw)
open Density.Log (expPos expLog expPos_apply expPos_zero expPos_add expLog_inl expLog_inr
  RealScalar LogScalar positiveLogDensityAt logDensityAt logOfWeightVal logOfWeightVal_pure
  expLog_logOfWeightVal logAddVal logAddVal_pure expLog_logAddVal logAddPosVal logAddPosVal_pure
  expLog_logAddPosVal toLogDensity)

/-- Rank for own-law constant zero log-density rules. -/
def ownLawLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1900 }

/-- Rank for conditioning against the proposal's own law. -/
def conditionRefLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1800 }

/-- Rank for direct exp-score conditioning rules summing in `ℝ`. -/
def conditionExpLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1400 }

/-- Rank for general conditioning rules in log-space. -/
def conditionLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1200 }

/-- Rank for product and joint pair log-density rules summing in `ℝ`. -/
def jointLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1200 }

/-- Rank for stripping trailing `return x` in log-space. -/
def bindReturnLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1150 }

/-- Rank for discrete `ret` counting-measure log-density rules. -/
def retDiscreteLogRank : Core.Rules.PolicyRank := { category := .exact, value := 1300 }

section OwnLawAndRet

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade : Grade} {ty : Ty}

/-- Every safe program has constant strictly-positive log-density `0` against
its own law at any encoding. -/
@[api rules, algorithm ownLawLogRank, macro_inline, trust_claim] def samePosAt
    {program : Code context grade ty}
    (safe : Safe program Set.univ := by assumption) :
    Core.Law.LawAnswer (positiveLogDensityAt encode ty (programLaw encode program safe)) program where
  exhibit := ⟨ch% 0, rfl⟩
  holds := by
    refine ⟨_, Hom.constant (Space.product (space ty) X) SFinite.weightSpace ENNReal.one,
      Core.Law.lawDenotation program safe, fun x => ?_, fun x value => ?_⟩
    · have sec : sectionWeight
          (Hom.constant (Space.product (space ty) X) SFinite.weightSpace ENNReal.one) x =
          Hom.constant (space ty) SFinite.weightSpace ENNReal.one :=
        Hom.ext fun _ => rfl
      rw [sec, SFinite.weight_one]
      rfl
    · change expPos (Safe.Meaning.meaning (.rat .all ⟨0, rfl⟩ : Val (ty :: context) (.real .all))
          (Safe.of_pure rfl _) (value, encode x)) = ENNReal.one
      rw [Safe.Rules.literal_apply]
      change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = ENNReal.one
      rw [Dedekind.ofRat_zero]
      exact expPos_zero

/-- Every safe program has constant log-density `inr 0` against its own law. -/
@[api rules, algorithm ownLawLogRank, macro_inline, trust_claim] def sameLogAt
    {program : Code context grade ty}
    (safe : Safe program Set.univ := by assumption) :
    Core.Law.LawAnswer (logDensityAt encode ty (programLaw encode program safe)) program :=
  toLogDensity (samePosAt safe)

/-- A deterministic `ret v` has constant strictly-positive log-density `0`
against the Dirac law `pure (meaning v)`. -/
@[api rules, algorithm ownLawLogRank, macro_inline, trust_claim] def retDiracPosAt
    {value : Val context ty} (valuePure : Core.Pure value := by rfl) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode ty
        fun x => SFinite.pure (space ty)
          (Safe.Meaning.meaning value (Safe.of_pure valuePure Set.univ) (encode x)))
      (.ret value) := by
  have retSafe : Safe (.ret value) Set.univ := Safe.ret (Safe.of_pure valuePure Set.univ)
  refine Density.Law.congrRef (fun x => ?_) (samePosAt (encode := encode) retSafe)
  change Space.Monad.Laws.embed .prob (space ty)
      (Safe.Meaning.meaning (.ret value) retSafe (encode x)) = _
  rw [Safe.Rules.ret_everywhere_of value retSafe (Safe.of_pure valuePure Set.univ) (encode x),
    Space.Laws.embed_unit]

/-- A deterministic `ret v` has constant log-density `inr 0` against the Dirac
law `pure (meaning v)`. -/
@[macro_inline, trust_claim] def retDiracLogAt
    {value : Val context ty} (valuePure : Core.Pure value := by rfl) :
    Core.Law.LawAnswer
      (logDensityAt encode ty
        fun x => SFinite.pure (space ty)
          (Safe.Meaning.meaning value (Safe.of_pure valuePure Set.univ) (encode x)))
      (.ret value) :=
  toLogDensity (retDiracPosAt valuePure)

/-- Stock counting reference law on `𝔹`. -/
noncomputable abbrev boolCountingLaw : SFinite.Law (space .bool) :=
  ofMeasure .bool
    (Ch.Carrier.Stock.Discrete.discrete Ch.Syntax.Countable.Enumeration.bool).measure
    (Ch.Carrier.Stock.Discrete.discrete Ch.Syntax.Countable.Enumeration.bool).finite

/-- Stock counting reference law on `ℕ`. -/
noncomputable abbrev natCountingLaw : SFinite.Law (space .nat) :=
  ofMeasure .nat
    (Ch.Carrier.Stock.Discrete.discrete Ch.Syntax.Countable.Enumeration.nat).measure
    (Ch.Carrier.Stock.Discrete.discrete Ch.Syntax.Countable.Enumeration.nat).finite

/-- Stock counting reference law on `String` (atoms). -/
noncomputable abbrev atomCountingLaw : SFinite.Law (space .atom) :=
  ofMeasure .atom
    (Ch.Carrier.Stock.Discrete.discrete Ch.Syntax.Countable.Enumeration.string).measure
    (Ch.Carrier.Stock.Discrete.discrete Ch.Syntax.Countable.Enumeration.string).finite

/-- Stock counting reference law on finite indices `Fin shape`. -/
noncomputable abbrev indexCountingLaw (shape : Shape) : SFinite.Law (space (.index shape)) :=
  ofMeasure (.index shape)
    (Ch.Carrier.Stock.Discrete.discrete (Ch.Syntax.Countable.Enumeration.shapeIndex shape)).measure
    (Ch.Carrier.Stock.Discrete.discrete (Ch.Syntax.Countable.Enumeration.shapeIndex shape)).finite

/-- On any countable discrete first-order space, a Dirac law has the indicator
of its point as its density against counting measure. -/
private theorem pure_eq_weight_discrete {τ : Ty} (order : Syntax.FirstOrder τ)
    (enum : Ch.Syntax.Countable.Enumeration (τ.denote base))
    (refMeasure : Measure order.space) (refFinite : Measure.SFinite refMeasure)
    (allMeas : ∀ region : Set (τ.denote base), order.space.Measurable region)
    (singletonOne : ∀ atom : τ.denote base, refMeasure (fun v => v = atom) = ENNReal.one)
    (point : (space τ).Carrier)
    (weight : Hom (space τ) SFinite.weightSpace)
    (onHit : weight point = ENNReal.one)
    (onMiss : ∀ y : (space τ).Carrier, y ≠ point → weight y = ENNReal.zero) :
    SFinite.pure (space τ) point =
      SFinite.weight weight (ofMeasure order refMeasure refFinite) := by
  apply lawMeasure_injective .sfin order
  apply Measure.ext_of_atoms enum.encode enum.encode_injective (fun _ => allMeas _)
  intro atom
  let atomSet : Set (τ.denote base) := fun v => v = atom
  let preSet : Set (space τ).Carrier := Set.preimage (Space.Comparison.toAtomic order) atomSet
  have atomMeas : order.space.Measurable atomSet := allMeas atomSet
  have preMeas : (space τ).toMeasurable.Measurable preSet :=
    toAtomic_measurable order atomMeas
  rw [lawMeasure_eq, lawMeasure_eq]
  let refLaw := ofMeasure order refMeasure refFinite
  have lhsMap := Measure.map_apply (SFinite.pure (space τ) point).val
    (Space.Comparison.toAtomic order) (toAtomic_measurable order) atomMeas
  have rhsMap := Measure.map_apply (SFinite.weight weight refLaw).val
    (Space.Comparison.toAtomic order) (toAtomic_measurable order) atomMeas
  classical
  have lhsEq : (SFinite.pure (space τ) point).val preSet =
      if Space.Comparison.toAtomic order point = atom then ENNReal.one else ENNReal.zero := by
    rw [SFinite.pure_val]
    by_cases h : Space.Comparison.toAtomic order point = atom
    · exact (Measure.dirac_apply_of_mem (space τ).toMeasurable point @preMeas h).trans
        (ite_eq_left h).symm
    · exact (Measure.dirac_apply_of_not_mem (space τ).toMeasurable point @preMeas h).trans
        (ite_eq_right h).symm
  have rhsDens : (SFinite.weight weight refLaw).val preSet =
      lintegral refLaw.val (ennrealIndicator preSet (fun y => weight y)) := by
    rw [SFinite.weight_val]
    exact (Measure.withDensity_apply refLaw.val (fun y => weight y) @preMeas).trans
      (lintegral_indicator refLaw.val preSet @preMeas (fun y => weight y)).symm
  have rhsEq : lintegral refLaw.val
      (ennrealIndicator preSet (fun y => weight y)) =
      weight (Space.Comparison.ofAtomic order atom) := by
    have pushEq : lintegral refLaw.val
        (ennrealIndicator preSet (fun y => weight y)) =
        lintegral refMeasure
          (ennrealIndicator atomSet
            (fun a => weight (Space.Comparison.ofAtomic order a))) := by
      let g : τ.denote base → ENNReal :=
        ennrealIndicator atomSet (fun a => weight (Space.Comparison.ofAtomic order a))
      have gMeas : ENNRealMeasurable order.space g :=
        ENNRealMeasurable.of_measurableMap (fun {_} _ => allMeas _)
      have mapped := Measure.lintegral_map refLaw.val (Space.Comparison.toAtomic order)
        (toAtomic_measurable order) gMeas
      have lawM : refLaw.val.map (Space.Comparison.toAtomic order) (toAtomic_measurable order) =
          refMeasure :=
        (lawMeasure_eq .sfin order refLaw).symm.trans (lawMeasure_ofMeasure order refMeasure refFinite)
      rw [lawM] at mapped
      refine Eq.trans ?_ mapped.symm
      apply lintegral_congr
      intro y
      change ennrealIndicator preSet (fun y => weight y) y =
        ennrealIndicator atomSet (fun a => weight (Space.Comparison.ofAtomic order a))
          (Space.Comparison.toAtomic order y)
      by_cases h : Space.Comparison.toAtomic order y = atom
      · rw [ennrealIndicator_of_mem (region := preSet) h,
          ennrealIndicator_of_mem (region := atomSet) h,
          Space.Comparison.ofAtomic_toAtomic order y]
      · rw [ennrealIndicator_of_not_mem (region := preSet) h,
          ennrealIndicator_of_not_mem (region := atomSet) h]
    rw [pushEq, lintegral_indicator refMeasure atomSet atomMeas]
    have constEq : lintegral (refMeasure.restrict atomSet)
        (fun a => weight (Space.Comparison.ofAtomic order a)) =
        lintegral (refMeasure.restrict atomSet)
        (fun _ => weight (Space.Comparison.ofAtomic order atom)) := by
      apply lintegral_congr_ae
      have nullComp : (refMeasure.restrict atomSet)
          (Set.complement atomSet) = ENNReal.zero := by
        rw [Measure.restrict_apply _ _ (allMeas _)]
        have emptyInter : Set.inter (Set.complement atomSet) atomSet = Set.empty := by
          apply Set.ext
          intro _
          exact ⟨fun h => h.1 h.2, False.elim⟩
        rw [emptyInter, Measure.empty_apply]
      exact Measure.NullSet.mono nullComp fun a ne => fun eq =>
        ne (congrArg (fun v => weight (Space.Comparison.ofAtomic order v)) eq)
    rw [constEq, lintegral_const, Measure.restrict_apply_univ, singletonOne atom, ENNReal.mul_one]
  refine lhsMap.trans (lhsEq.trans (Eq.trans ?_ (rhsMap.trans (rhsDens.trans rhsEq)).symm))
  classical
  by_cases h : Space.Comparison.toAtomic order point = atom
  · have ptEq : Space.Comparison.ofAtomic order atom = point := by
      rw [← h, Space.Comparison.ofAtomic_toAtomic order point]
    rw [ite_eq_left h, ptEq, onHit]
  · have ptNe : Space.Comparison.ofAtomic order atom ≠ point := fun eq => by
      apply h
      rw [← eq, Space.Comparison.toAtomic_ofAtomic order atom]
    rw [ite_eq_right h, onMiss _ ptNe]

@[reducible] def logMassBool {value : Val context .bool}
    (valuePure : Core.Pure value) : LogScalar (.bool :: context) where
  value := ch% point ⊢ if value then (if point then some 0 else none)
    else (if point then none else some 0)
  executable := by
    have weakPure : Core.Pure (value.weaken .bool) :=
      (Phrase.admitted_rename _ _).trans valuePure
    simp [Core.Pure, Phrase.admitted, weakPure, total_reads]

/-- Log-density of deterministic `ret b` (`b : Val context 𝔹`) against Boolean
counting measure: `inr 0` at `x = b` and `inl ()` otherwise. -/
@[api rules, algorithm retDiscreteLogRank, macro_inline, trust_claim] def retBoolLogAt
    {value : Val context .bool} (valuePure : Core.Pure value := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode .bool (fun _ => boolCountingLaw)) (.ret value) where
  exhibit := logMassBool valuePure
  holds := by
    have valSafe : Safe value Set.univ := Safe.of_pure valuePure Set.univ
    have retSafe : Safe (.ret value) Set.univ := Safe.ret valSafe
    let exh := logMassBool valuePure
    let weight : Hom (Space.product (space .bool) X) SFinite.weightSpace :=
      Hom.comp expLog (Hom.comp exh.eval (Space.productMap (Hom.identity (space .bool)) encode))
    refine ⟨_, weight, Core.Law.lawDenotation (.ret value) retSafe, fun x => ?_, fun _ _ => rfl⟩
    change Space.Monad.Laws.embed .prob (space .bool)
        (Safe.Meaning.meaning (.ret value) retSafe (encode x)) = _
    rw [Safe.Rules.ret_everywhere_of value retSafe valSafe (encode x), Space.Laws.embed_unit]
    have evalAt : ∀ b : (space .bool).Carrier,
        (b = Safe.Meaning.meaning value valSafe (encode x) → sectionWeight weight x b = ENNReal.one) ∧
        (b ≠ Safe.Meaning.meaning value valSafe (encode x) → sectionWeight weight x b = ENNReal.zero) := by
      intro b
      have weakSafe : Safe (value.weaken .bool) Set.univ := Safe.rename value _ valSafe
      have tBranchSafe : Safe (.ite (.var .head) (.inr (.rat .all ⟨0, rfl⟩)) (.inl .unit) :
          Val (.bool :: context) (.sum .unit (.real .all))) Set.univ :=
        Safe.ite (Safe.var _) (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit)
      have fBranchSafe : Safe (.ite (.var .head) (.inl .unit) (.inr (.rat .all ⟨0, rfl⟩)) :
          Val (.bool :: context) (.sum .unit (.real .all))) Set.univ :=
        Safe.ite (Safe.var _) (Safe.inl Safe.unit) (Safe.inr (Safe.literal _ _))
      have step : sectionWeight weight x b =
          expLog (cond (Safe.Meaning.meaning value valSafe (encode x))
            (Safe.Meaning.meaning _ tBranchSafe (b, encode x))
            (Safe.Meaning.meaning _ fBranchSafe (b, encode x))) := by
        change expLog (Safe.Meaning.meaning _ exh.safe (b, encode x)) = _
        rw [Safe.Values.ite_apply _ _ _ exh.safe weakSafe tBranchSafe fBranchSafe (b, encode x),
          Safe.Meaning.weaken value valSafe weakSafe b (encode x)]
      cases h : Safe.Meaning.meaning value valSafe (encode x) with
      | true =>
          rw [step, h]
          dsimp only [cond]
          rw [Safe.Values.ite_apply _ _ _ tBranchSafe (Safe.var _)
              (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (b, encode x),
            Safe.Values.var_apply]
          cases b with
          | true =>
              refine ⟨fun _ => ?_, fun ne => False.elim (ne rfl)⟩
              change expLog (Safe.Meaning.meaning (.inr (.rat .all ⟨0, rfl⟩) :
                  Val (.bool :: context) (.sum .unit (.real .all)))
                  (Safe.inr (Safe.literal _ _)) (true, encode x)) = ENNReal.one
              rw [Safe.Rules.inr_apply _ _ (Safe.literal _ _), Safe.Rules.literal_apply, expLog_inr]
              change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = _
              rw [Dedekind.ofRat_zero, expPos_zero]
          | false =>
              refine ⟨fun eq => False.elim (Bool.noConfusion eq), fun _ => ?_⟩
              change expLog (Safe.Meaning.meaning (.inl .unit :
                  Val (.bool :: context) (.sum .unit (.real .all)))
                  (Safe.inl Safe.unit) (false, encode x)) = ENNReal.zero
              rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, expLog_inl]
      | false =>
          rw [step, h]
          dsimp only [cond]
          rw [Safe.Values.ite_apply _ _ _ fBranchSafe (Safe.var _)
              (Safe.inl Safe.unit) (Safe.inr (Safe.literal _ _)) (b, encode x),
            Safe.Values.var_apply]
          cases b with
          | true =>
              refine ⟨fun eq => False.elim (Bool.noConfusion eq), fun _ => ?_⟩
              change expLog (Safe.Meaning.meaning (.inl .unit :
                  Val (.bool :: context) (.sum .unit (.real .all)))
                  (Safe.inl Safe.unit) (true, encode x)) = ENNReal.zero
              rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, expLog_inl]
          | false =>
              refine ⟨fun _ => ?_, fun ne => False.elim (ne rfl)⟩
              change expLog (Safe.Meaning.meaning (.inr (.rat .all ⟨0, rfl⟩) :
                  Val (.bool :: context) (.sum .unit (.real .all)))
                  (Safe.inr (Safe.literal _ _)) (false, encode x)) = ENNReal.one
              rw [Safe.Rules.inr_apply _ _ (Safe.literal _ _), Safe.Rules.literal_apply, expLog_inr]
              change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = _
              rw [Dedekind.ofRat_zero, expPos_zero]
    exact pure_eq_weight_discrete .bool Ch.Syntax.Countable.Enumeration.bool _ _
      Measure.Space.discrete_measurable (Ch.Carrier.Stock.Discrete.discrete_singleton _) _ _
      ((evalAt _).1 rfl) (fun b ne => (evalAt b).2 ne)

@[reducible] def logMassNat {value : Val context .nat}
    (valuePure : Core.Pure value) : LogScalar (.nat :: context) where
  value := ch% point ⊢ if point == value then some 0 else none
  executable := by
    have weakPure : Core.Pure (value.weaken .nat) :=
      (Phrase.admitted_rename _ _).trans valuePure
    simp [Core.Pure, Phrase.admitted, weakPure, total_reads]

/-- Log-density of deterministic `ret n` (`n : Val context ℕ`) against natural
counting measure: `inr 0` at `x = n` and `inl ()` otherwise. -/
@[api rules, algorithm retDiscreteLogRank, macro_inline, trust_claim] def retNatLogAt
    {value : Val context .nat} (valuePure : Core.Pure value := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode .nat (fun _ => natCountingLaw)) (.ret value) where
  exhibit := logMassNat valuePure
  holds := by
    have valSafe : Safe value Set.univ := Safe.of_pure valuePure Set.univ
    have retSafe : Safe (.ret value) Set.univ := Safe.ret valSafe
    let exh := logMassNat valuePure
    let weight : Hom (Space.product (space .nat) X) SFinite.weightSpace :=
      Hom.comp expLog (Hom.comp exh.eval (Space.productMap (Hom.identity (space .nat)) encode))
    refine ⟨_, weight, Core.Law.lawDenotation (.ret value) retSafe, fun x => ?_, fun _ _ => rfl⟩
    change Space.Monad.Laws.embed .prob (space .nat)
        (Safe.Meaning.meaning (.ret value) retSafe (encode x)) = _
    rw [Safe.Rules.ret_everywhere_of value retSafe valSafe (encode x), Space.Laws.embed_unit]
    have evalAt : ∀ n : (space .nat).Carrier,
        (n = Safe.Meaning.meaning value valSafe (encode x) → sectionWeight weight x n = ENNReal.one) ∧
        (n ≠ Safe.Meaning.meaning value valSafe (encode x) → sectionWeight weight x n = ENNReal.zero) := by
      intro n
      have weakSafe : Safe (value.weaken .nat) Set.univ := Safe.rename value _ valSafe
      have eqSafe : Safe (.binary .natEq (.var .head) (value.weaken .nat)) Set.univ :=
        Safe.binary .natEq (Safe.var _) weakSafe
      let nVal : Nat := n
      let vVal : Nat := Safe.Meaning.meaning value valSafe (encode x)
      constructor
      · intro h
        change expLog (Safe.Meaning.meaning _ exh.safe (n, encode x)) = ENNReal.one
        rw [Safe.Values.ite_apply _ _ _ exh.safe eqSafe
            (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (n, encode x),
          Safe.Values.binary_apply .natEq _ _ eqSafe (Safe.var _) weakSafe (n, encode x),
          Safe.Values.var_apply, Safe.Meaning.weaken value valSafe weakSafe n (encode x)]
        have beq : Space.Operations.binaryValue .natEq (nVal, vVal) = true := by
          show Nat.beq nVal vVal = true
          have hNat : nVal = vVal := h
          rw [hNat]
          exact Nat.beq_refl vVal
        change expLog (cond (Space.Operations.binaryValue .natEq (nVal, vVal)) _ _) = _
        rw [beq]
        dsimp only [cond]
        rw [Safe.Rules.inr_apply _ _ (Safe.literal _ _), Safe.Rules.literal_apply, expLog_inr]
        change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = _
        rw [Dedekind.ofRat_zero, expPos_zero]
      · intro h
        change expLog (Safe.Meaning.meaning _ exh.safe (n, encode x)) = ENNReal.zero
        rw [Safe.Values.ite_apply _ _ _ exh.safe eqSafe
            (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (n, encode x),
          Safe.Values.binary_apply .natEq _ _ eqSafe (Safe.var _) weakSafe (n, encode x),
          Safe.Values.var_apply, Safe.Meaning.weaken value valSafe weakSafe n (encode x)]
        have bne : Space.Operations.binaryValue .natEq (nVal, vVal) = false := by
          show Nat.beq nVal vVal = false
          cases hb : Nat.beq nVal vVal with
          | false => rfl
          | true => exact False.elim (h (Nat.eq_of_beq_eq_true hb))
        change expLog (cond (Space.Operations.binaryValue .natEq (nVal, vVal)) _ _) = _
        rw [bne]
        dsimp only [cond]
        rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, expLog_inl]
    exact pure_eq_weight_discrete .nat Ch.Syntax.Countable.Enumeration.nat _ _
      Measure.Space.discrete_measurable (Ch.Carrier.Stock.Discrete.discrete_singleton _) _ _
      ((evalAt _).1 rfl) (fun n ne => (evalAt n).2 ne)

@[reducible] def logMassAtom {value : Val context .atom}
    (valuePure : Core.Pure value) : LogScalar (.atom :: context) where
  value := ch% point ⊢ if point == value then some 0 else none
  executable := by
    have weakPure : Core.Pure (value.weaken .atom) :=
      (Phrase.admitted_rename _ _).trans valuePure
    simp [Core.Pure, Phrase.admitted, weakPure, total_reads]

/-- Log-density of deterministic `ret s` (`s : Val context String`) against
atom counting measure: `inr 0` at `x = s` and `inl ()` otherwise. -/
@[api rules, algorithm retDiscreteLogRank, macro_inline, trust_claim] def retAtomLogAt
    {value : Val context .atom} (valuePure : Core.Pure value := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode .atom (fun _ => atomCountingLaw)) (.ret value) where
  exhibit := logMassAtom valuePure
  holds := by
    have valSafe : Safe value Set.univ := Safe.of_pure valuePure Set.univ
    have retSafe : Safe (.ret value) Set.univ := Safe.ret valSafe
    let exh := logMassAtom valuePure
    let weight : Hom (Space.product (space .atom) X) SFinite.weightSpace :=
      Hom.comp expLog (Hom.comp exh.eval (Space.productMap (Hom.identity (space .atom)) encode))
    refine ⟨_, weight, Core.Law.lawDenotation (.ret value) retSafe, fun x => ?_, fun _ _ => rfl⟩
    change Space.Monad.Laws.embed .prob (space .atom)
        (Safe.Meaning.meaning (.ret value) retSafe (encode x)) = _
    rw [Safe.Rules.ret_everywhere_of value retSafe valSafe (encode x), Space.Laws.embed_unit]
    have evalAt : ∀ s : (space .atom).Carrier,
        (s = Safe.Meaning.meaning value valSafe (encode x) → sectionWeight weight x s = ENNReal.one) ∧
        (s ≠ Safe.Meaning.meaning value valSafe (encode x) → sectionWeight weight x s = ENNReal.zero) := by
      intro s
      have weakSafe : Safe (value.weaken .atom) Set.univ := Safe.rename value _ valSafe
      have eqSafe : Safe (.atomEq (.var .head) (value.weaken .atom)) Set.univ :=
        Safe.atomEq (Safe.var _) weakSafe
      let sVal : String := s
      let vVal : String := Safe.Meaning.meaning value valSafe (encode x)
      constructor
      · intro h
        change expLog (Safe.Meaning.meaning _ exh.safe (s, encode x)) = ENNReal.one
        rw [Safe.Values.ite_apply _ _ _ exh.safe eqSafe
            (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (s, encode x),
          Safe.Rules.atomEq_apply _ _ eqSafe (Safe.var _) weakSafe (s, encode x),
          Safe.Values.var_apply, Safe.Meaning.weaken value valSafe weakSafe s (encode x)]
        have beq : Space.Atoms.atomEq (sVal, vVal) = true := by
          show (String.decEq sVal vVal).decide = true
          cases eq : String.decEq sVal vVal with
          | isTrue _ => rfl
          | isFalse ne => exact False.elim (ne h)
        change expLog (cond (Space.Atoms.atomEq (sVal, vVal)) _ _) = _
        rw [beq]
        dsimp only [cond]
        rw [Safe.Rules.inr_apply _ _ (Safe.literal _ _), Safe.Rules.literal_apply, expLog_inr]
        change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = _
        rw [Dedekind.ofRat_zero, expPos_zero]
      · intro h
        change expLog (Safe.Meaning.meaning _ exh.safe (s, encode x)) = ENNReal.zero
        rw [Safe.Values.ite_apply _ _ _ exh.safe eqSafe
            (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (s, encode x),
          Safe.Rules.atomEq_apply _ _ eqSafe (Safe.var _) weakSafe (s, encode x),
          Safe.Values.var_apply, Safe.Meaning.weaken value valSafe weakSafe s (encode x)]
        have bne : Space.Atoms.atomEq (sVal, vVal) = false := by
          show (String.decEq sVal vVal).decide = false
          cases eq : String.decEq sVal vVal with
          | isTrue eqH => exact False.elim (h eqH)
          | isFalse _ => rfl
        change expLog (cond (Space.Atoms.atomEq (sVal, vVal)) _ _) = _
        rw [bne]
        dsimp only [cond]
        rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, expLog_inl]
    exact pure_eq_weight_discrete .atom Ch.Syntax.Countable.Enumeration.string _ _
      Measure.Space.discrete_measurable (Ch.Carrier.Stock.Discrete.discrete_singleton _) _ _
      ((evalAt _).1 rfl) (fun s ne => (evalAt s).2 ne)

@[reducible] def logMassIndex {shape : Shape} {value : Val context (.index shape)}
    (valuePure : Core.Pure value) : LogScalar (.index shape :: context) where
  value := ch% point ⊢ if point == value then some 0 else none
  executable := by
    have weakPure : Core.Pure (value.weaken (.index shape)) :=
      (Phrase.admitted_rename _ _).trans valuePure
    simp [Core.Pure, Phrase.admitted, weakPure, total_reads]

/-- Log-density of deterministic `ret i` (`i : Val context (Fin shape)`) against
finite-index counting measure: `inr 0` at `x = i` and `inl ()` otherwise. -/
@[api rules, algorithm retDiscreteLogRank, macro_inline, trust_claim] def retIndexLogAt
    {shape : Shape} {value : Val context (.index shape)}
    (valuePure : Core.Pure value := by rfl) :
    Core.Law.LawAnswer (logDensityAt encode (.index shape) (fun _ => indexCountingLaw shape))
      (.ret value) where
  exhibit := logMassIndex valuePure
  holds := by
    have valSafe : Safe value Set.univ := Safe.of_pure valuePure Set.univ
    have retSafe : Safe (.ret value) Set.univ := Safe.ret valSafe
    let exh := logMassIndex valuePure
    let weight : Hom (Space.product (space (.index shape)) X) SFinite.weightSpace :=
      Hom.comp expLog
        (Hom.comp exh.eval (Space.productMap (Hom.identity (space (.index shape))) encode))
    refine ⟨_, weight, Core.Law.lawDenotation (.ret value) retSafe, fun x => ?_, fun _ _ => rfl⟩
    change Space.Monad.Laws.embed .prob (space (.index shape))
        (Safe.Meaning.meaning (.ret value) retSafe (encode x)) = _
    rw [Safe.Rules.ret_everywhere_of value retSafe valSafe (encode x), Space.Laws.embed_unit]
    have evalAt : ∀ idx : (space (.index shape)).Carrier,
        (idx = Safe.Meaning.meaning value valSafe (encode x) →
          sectionWeight weight x idx = ENNReal.one) ∧
        (idx ≠ Safe.Meaning.meaning value valSafe (encode x) →
          sectionWeight weight x idx = ENNReal.zero) := by
      intro idx
      have weakSafe : Safe (value.weaken (.index shape)) Set.univ := Safe.rename value _ valSafe
      have eqSafe : Safe (.indexEq (.var .head) (value.weaken (.index shape))) Set.univ :=
        Safe.indexEq (Safe.var _) weakSafe
      let iVal : Shape.Index shape := idx
      let vVal : Shape.Index shape := Safe.Meaning.meaning value valSafe (encode x)
      constructor
      · intro h
        change expLog (Safe.Meaning.meaning _ exh.safe (idx, encode x)) = ENNReal.one
        rw [Safe.Values.ite_apply _ _ _ exh.safe eqSafe
            (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (idx, encode x),
          Safe.Rules.indexEq_apply _ _ eqSafe (Safe.var _) weakSafe (idx, encode x),
          Safe.Values.var_apply, Safe.Meaning.weaken value valSafe weakSafe idx (encode x)]
        have beq : Space.Atoms.indexEq shape (iVal, vVal) = true :=
          Shape.indexEqual_iff.mpr h
        change expLog (cond (Space.Atoms.indexEq shape (iVal, vVal)) _ _) = _
        rw [beq]
        dsimp only [cond]
        rw [Safe.Rules.inr_apply _ _ (Safe.literal _ _), Safe.Rules.literal_apply, expLog_inr]
        change expPos ⟨Dedekind.selection.ofRat 0, True.intro⟩ = _
        rw [Dedekind.ofRat_zero, expPos_zero]
      · intro h
        change expLog (Safe.Meaning.meaning _ exh.safe (idx, encode x)) = ENNReal.zero
        rw [Safe.Values.ite_apply _ _ _ exh.safe eqSafe
            (Safe.inr (Safe.literal _ _)) (Safe.inl Safe.unit) (idx, encode x),
          Safe.Rules.indexEq_apply _ _ eqSafe (Safe.var _) weakSafe (idx, encode x),
          Safe.Values.var_apply, Safe.Meaning.weaken value valSafe weakSafe idx (encode x)]
        have bne : Space.Atoms.indexEq shape (iVal, vVal) = false :=
          Bool.eq_false_iff.mpr fun eq => h (Shape.indexEqual_iff.mp eq)
        change expLog (cond (Space.Atoms.indexEq shape (iVal, vVal)) _ _) = _
        rw [bne]
        dsimp only [cond]
        rw [Safe.Rules.inl_apply _ _ Safe.unit, Safe.Rules.unit_apply, expLog_inl]
    exact pure_eq_weight_discrete (.index shape) (Ch.Syntax.Countable.Enumeration.shapeIndex shape)
      _ _ Measure.Space.discrete_measurable (Ch.Carrier.Stock.Discrete.discrete_singleton _) _ _
      ((evalAt _).1 rfl) (fun idx ne => (evalAt idx).2 ne)

end OwnLawAndRet

section ScoreAndCondition

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade : Grade} {ty : Ty}

/-- Scoring a proposal by `toNNReal (exp l)` gives exact strictly positive
log-density `l` against the proposal's own law without any `log(exp(...))`
round-trip. -/
@[api rules, algorithm conditionRefLogRank, macro_inline, trust_claim] def conditionExpRefPosAt
    {proposal : Code context grade ty}
    {logLik : Val (ty :: context) (.real .all)}
    (logLikPure : Core.Pure logLik := by rfl)
    (proposalSafe : Safe proposal Set.univ := by assumption) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode ty (programLaw encode proposal proposalSafe))
      (.bind proposal
        (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp logLik)))
          (.ret (.var (.tail .head))))) where
  exhibit := ⟨logLik, logLikPure⟩
  holds := by
    have likPure : Core.Pure
        (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp logLik)) := logLikPure
    have likSafe := Safe.of_pure likPure Set.univ
    have logSafe := Safe.of_pure logLikPure Set.univ
    have innerSafe : Safe (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl)
        (.unary .exp logLik))) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let weight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp expPos
        (Hom.comp (Safe.Meaning.meaning logLik logSafe)
          (Space.productMap (Hom.identity (space ty)) encode))
    refine ⟨_, weight, Core.Law.lawDenotation _ safe, fun x => ?_, fun _ _ => rfl⟩
    refine (Density.Combinators.condition_law proposalSafe likSafe safe (encode x)).trans ?_
    apply congrArg (fun w => SFinite.weight w _)
    apply Hom.ext
    intro value
    change ENNReal.finite (Safe.Meaning.meaning _ likSafe (value, encode x)) =
      expPos (Safe.Meaning.meaning logLik logSafe (value, encode x))
    rw [Safe.Values.unary_apply _ _ likSafe (Safe.unary .exp logSafe),
      Safe.Values.unary_apply _ _ (Safe.unary .exp logSafe) logSafe]
    rfl

/-- Scoring a proposal by a strictly-positive `w : Val (ty :: context) ℝ>0`
has strictly-positive log-density `log w` against the proposal's own law. -/
@[api rules, algorithm conditionRefLogRank, macro_inline, trust_claim] def conditionPosRefPosAt
    {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .positive)}
    (likelihoodPure : Core.Pure likelihood := by rfl)
    (proposalSafe : Safe proposal Set.univ := by assumption) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode ty (programLaw encode proposal proposalSafe))
      (.bind proposal
        (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl) likelihood))
          (.ret (.var (.tail .head))))) where
  exhibit := ⟨ch% log likelihood, likelihoodPure⟩
  holds := by
    have likSafe := Safe.of_pure likelihoodPure Set.univ
    have widenSafe : Safe (.unary (.widen (d := .positive) (e := .nonneg) rfl) likelihood)
        Set.univ := Safe.unary _ likSafe
    have innerSafe : Safe (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl)
        likelihood)) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score widenSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let weight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp (Safe.Meaning.meaning (.unary (.widen (d := .positive) (e := .nonneg) rfl)
            likelihood) widenSafe)
          (Space.productMap (Hom.identity (space ty)) encode))
    refine ⟨_, weight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · exact Density.Combinators.condition_law proposalSafe widenSafe safe (encode x)
    · change expPos (Safe.Meaning.meaning (.unary .log likelihood)
          (Safe.unary .log likSafe) (value, encode x)) =
        ENNReal.finite (Safe.Meaning.meaning (.unary (.widen (d := .positive) (e := .nonneg) rfl)
          likelihood) widenSafe (value, encode x))
      rw [Safe.Values.unary_apply _ _ (Safe.unary .log likSafe) likSafe,
        Safe.Values.unary_apply _ _ widenSafe likSafe, expPos_apply]
      let p := Safe.Meaning.meaning likelihood likSafe (value, encode x)
      change ENNReal.ofReal (exp (logIntegral p.val)) = ENNReal.finite ⟨p.val, p.property.1⟩
      rw [exp_log p.val p.property]
      exact ENNReal.ofReal_of_nonnegative p.property.1

/-- Scoring a proposal by any nonnegative weight `w : Val (ty :: context) ℝ≥0`
has extended log-density `logOfWeightVal w` against the proposal's own law. -/
@[api rules, algorithm conditionRefLogRank, macro_inline, trust_claim] def conditionRefLogAt
    {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .nonneg)}
    (likelihoodPure : Core.Pure likelihood := by rfl)
    (proposalSafe : Safe proposal Set.univ := by assumption) :
    Core.Law.LawAnswer (logDensityAt encode ty (programLaw encode proposal proposalSafe))
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) :=
  Density.Log.ofDensityAt (Density.Combinators.conditionRefAt likelihood likelihoodPure proposalSafe)

/-- Additive log-space chain rule: scoring a proposal having strictly-positive
log-density `logP` by `toNNReal (exp l)` sums directly in `ℝ`: `l + logP`
(zero `log(exp(...))`). -/
@[api rules, algorithm conditionExpLogRank, macro_inline, trust_claim] def conditionExpPosAt
    {proposal : Code context grade ty}
    {logLik : Val (ty :: context) (.real .all)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (logLikPure : Core.Pure logLik := by rfl)
    (proposalAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (positiveLogDensityAt encode ty reference)
      (.bind proposal
        (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp logLik)))
          (.ret (.var (.tail .head))))) where
  exhibit :=
    ⟨ch% logLik + proposalAnswer.exhibit.value, by
      simp [Core.Pure, Phrase.admitted, logLikPure, proposalAnswer.exhibit.executable]⟩
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    have logSafe := Safe.of_pure logLikPure Set.univ
    have likSafe : Safe (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp logLik))
        Set.univ := Safe.unary _ (Safe.unary .exp logSafe)
    have innerSafe : Safe (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl)
        (.unary .exp logLik))) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp expPos
        (Hom.comp (Safe.Meaning.meaning logLik logSafe)
          (Space.productMap (Hom.identity (space ty)) encode))
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair likWeight proposalAnswer.witness)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [Density.Combinators.condition_law proposalSafe likSafe safe (encode x), propSat,
        SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (reference x))
      apply Hom.ext
      intro value
      change ENNReal.mul (Hom.apply proposalAnswer.witness (value, x))
          (ENNReal.finite (Safe.Meaning.meaning _ likSafe (value, encode x))) =
        ENNReal.mul (expPos (Safe.Meaning.meaning logLik logSafe (value, encode x)))
          (Hom.apply proposalAnswer.witness (value, x))
      rw [Safe.Values.unary_apply _ _ likSafe (Safe.unary .exp logSafe),
        Safe.Values.unary_apply _ _ (Safe.unary .exp logSafe) logSafe]
      exact ENNReal.mul_comm _ _
    · change expPos (Safe.Meaning.meaning (.binary (.add rfl) logLik proposalAnswer.exhibit.value)
          (Safe.binary (.add rfl) logSafe proposalAnswer.exhibit.safe) (value, encode x)) =
        ENNReal.mul (expPos (Safe.Meaning.meaning logLik logSafe (value, encode x)))
          (Hom.apply proposalAnswer.witness (value, x))
      rw [Safe.Values.binary_apply (.add rfl) _ _ _ logSafe proposalAnswer.exhibit.safe
          (value, encode x)]
      exact (expPos_add _ _).trans (congrArg (ENNReal.mul _) (proposalAnswer.realization x value))

/-- Additive log-space chain rule: scoring a proposal having strictly-positive
log-density `logP` by a strictly-positive `w : ℝ>0` sums directly in `ℝ`:
`log w + logP`. -/
@[api rules, algorithm conditionExpLogRank, macro_inline, trust_claim] def conditionPosPosAt
    {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .positive)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (likelihoodPure : Core.Pure likelihood := by rfl)
    (proposalAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (positiveLogDensityAt encode ty reference)
      (.bind proposal
        (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl) likelihood))
          (.ret (.var (.tail .head))))) where
  exhibit :=
    ⟨ch% log likelihood + proposalAnswer.exhibit.value, by
      simp [Core.Pure, Phrase.admitted, likelihoodPure, proposalAnswer.exhibit.executable]⟩
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    have likSafe := Safe.of_pure likelihoodPure Set.univ
    have widenSafe : Safe (.unary (.widen (d := .positive) (e := .nonneg) rfl) likelihood)
        Set.univ := Safe.unary _ likSafe
    have innerSafe : Safe (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl)
        likelihood)) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score widenSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp finiteWeight
        (Hom.comp (Safe.Meaning.meaning (.unary (.widen (d := .positive) (e := .nonneg) rfl)
            likelihood) widenSafe)
          (Space.productMap (Hom.identity (space ty)) encode))
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair likWeight proposalAnswer.witness)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [Density.Combinators.condition_law proposalSafe widenSafe safe (encode x), propSat,
        SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (reference x))
      apply Hom.ext
      intro value
      exact ENNReal.mul_comm _ _
    · let propExh : RealScalar (ty :: context) := proposalAnswer.exhibit
      let propWit : Hom (Space.product (space ty) X) SFinite.weightSpace := proposalAnswer.witness
      change expPos (Safe.Meaning.meaning
          (.binary (.add rfl) (.unary .log likelihood) propExh.value)
          (Safe.binary (.add rfl) (Safe.unary .log likSafe) propExh.safe)
          (value, encode x)) =
        ENNReal.mul (likWeight (value, x)) (propWit (value, x))
      rw [Safe.Values.binary_apply (.add rfl) _ _ _ (Safe.unary .log likSafe)
          propExh.safe (value, encode x)]
      have addEq : expPos (Space.Operations.binaryValue (.add rfl)
            (Safe.Meaning.meaning (.unary .log likelihood) (Safe.unary .log likSafe) (value, encode x),
              Safe.Meaning.meaning propExh.value propExh.safe (value, encode x))) =
          ENNReal.mul
            (expPos (Safe.Meaning.meaning (.unary .log likelihood) (Safe.unary .log likSafe)
              (value, encode x)))
            (expPos (propExh.eval (value, encode x))) :=
        expPos_add _ _
      rw [addEq, Safe.Values.unary_apply _ _ (Safe.unary .log likSafe) likSafe]
      have propReal : expPos (propExh.eval (value, encode x)) = propWit (value, x) :=
        proposalAnswer.realization x value
      rw [propReal]
      apply congrArg (fun w => ENNReal.mul w _)
      rw [expPos_apply]
      let p := Safe.Meaning.meaning likelihood likSafe (value, encode x)
      change ENNReal.ofReal (exp (logIntegral p.val)) =
        ENNReal.finite (Safe.Meaning.meaning _ widenSafe (value, encode x))
      rw [Safe.Values.unary_apply _ _ widenSafe likSafe, exp_log p.val p.property]
      exact ENNReal.ofReal_of_nonnegative p.property.1

/-- Additive log-space chain rule for extended `LogDensity`: scoring a proposal
having `LogDensity` `logP` by `toNNReal (exp l)` adds `l` directly in `ℝ` on
the support of `logP` without introducing `log(exp(...))`. -/
@[api rules, algorithm conditionExpLogRank, macro_inline, trust_claim] def conditionExpLogAt
    {proposal : Code context grade ty}
    {logLik : Val (ty :: context) (.real .all)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (logLikPure : Core.Pure logLik := by rfl)
    (proposalAnswer : Core.Law.LawAnswer (logDensityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (logDensityAt encode ty reference)
      (.bind proposal
        (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp logLik)))
          (.ret (.var (.tail .head))))) where
  exhibit := ⟨logAddPosVal logLik proposalAnswer.exhibit.value,
    logAddPosVal_pure logLikPure proposalAnswer.exhibit.executable⟩
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    have logSafe := Safe.of_pure logLikPure Set.univ
    have likSafe : Safe (.unary (.widen (d := .positive) (e := .nonneg) rfl) (.unary .exp logLik))
        Set.univ := Safe.unary _ (Safe.unary .exp logSafe)
    have innerSafe : Safe (.bind (.score (.unary (.widen (d := .positive) (e := .nonneg) rfl)
        (.unary .exp logLik))) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp expPos
        (Hom.comp (Safe.Meaning.meaning logLik logSafe)
          (Space.productMap (Hom.identity (space ty)) encode))
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair likWeight proposalAnswer.witness)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [Density.Combinators.condition_law proposalSafe likSafe safe (encode x), propSat,
        SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (reference x))
      apply Hom.ext
      intro value
      change ENNReal.mul (Hom.apply proposalAnswer.witness (value, x))
          (ENNReal.finite (Safe.Meaning.meaning _ likSafe (value, encode x))) =
        ENNReal.mul (expPos (Safe.Meaning.meaning logLik logSafe (value, encode x)))
          (Hom.apply proposalAnswer.witness (value, x))
      rw [Safe.Values.unary_apply _ _ likSafe (Safe.unary .exp logSafe),
        Safe.Values.unary_apply _ _ (Safe.unary .exp logSafe) logSafe]
      exact ENNReal.mul_comm _ _
    · exact (expLog_logAddPosVal logLik proposalAnswer.exhibit.value logSafe
        proposalAnswer.exhibit.safe _ (value, encode x)).trans
        (congrArg (ENNReal.mul _) (proposalAnswer.realization x value))

/-- General log-space chain rule for conditioning: scoring a proposal having
`LogDensity` `logP` by any nonnegative weight `w : ℝ≥0` yields
`logAddVal (logOfWeightVal w) logP`. -/
@[api rules, algorithm conditionLogRank, macro_inline, trust_claim] def conditionLogAt
    {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .nonneg)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (likelihoodPure : Core.Pure likelihood := by rfl)
    (proposalAnswer : Core.Law.LawAnswer (logDensityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (logDensityAt encode ty reference)
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) where
  exhibit :=
    ⟨logAddVal (logOfWeightVal likelihood) proposalAnswer.exhibit.value,
      logAddVal_pure (logOfWeightVal_pure likelihoodPure) proposalAnswer.exhibit.executable⟩
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    have likSafe := Safe.of_pure likelihoodPure Set.univ
    have innerSafe : Safe (.bind (.score likelihood) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (Density.Law.scalarWeight ⟨likelihood, likelihoodPure⟩)
        (Space.productMap (Hom.identity (space ty)) encode)
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair likWeight proposalAnswer.witness)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [Density.Combinators.condition_law proposalSafe likSafe safe (encode x), propSat,
        SFinite.weight_weight]
      apply congrArg (fun w => SFinite.weight w (reference x))
      apply Hom.ext
      intro value
      exact ENNReal.mul_comm _ _
    · let propExh : LogScalar (ty :: context) := proposalAnswer.exhibit
      have logWSafe : Safe (logOfWeightVal likelihood) Set.univ :=
        Safe.of_pure (logOfWeightVal_pure likelihoodPure) Set.univ
      refine (expLog_logAddVal (logOfWeightVal likelihood) propExh.value logWSafe
          propExh.safe _ (value, encode x)).trans ?_
      rw [expLog_logOfWeightVal likelihood likSafe logWSafe (value, encode x)]
      exact congrArg (ENNReal.mul _) (proposalAnswer.realization x value)

/-- Scoring a strictly-positive proposal by a nonnegative weight `w : ℝ≥0`
adds the proposal's real log-density directly to `logOfWeightVal w` without a
double sum match. -/
@[macro_inline, trust_claim] def conditionLogPosAt
    {proposal : Code context grade ty}
    {likelihood : Val (ty :: context) (.real .nonneg)}
    {reference : X.Carrier → SFinite.Law (space ty)}
    (likelihoodPure : Core.Pure likelihood := by rfl)
    (proposalAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode ty reference) proposal) :
    Core.Law.LawAnswer (logDensityAt encode ty reference)
      (.bind proposal (.bind (.score likelihood) (.ret (.var (.tail .head))))) where
  exhibit :=
    ⟨logAddPosVal proposalAnswer.exhibit.value (logOfWeightVal likelihood),
      logAddPosVal_pure proposalAnswer.exhibit.executable (logOfWeightVal_pure likelihoodPure)⟩
  holds := by
    obtain ⟨proposalSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff proposal proposalAnswer.target).mp proposalAnswer.denotation
    have likSafe := Safe.of_pure likelihoodPure Set.univ
    have innerSafe : Safe (.bind (.score likelihood) (.ret (.var (.tail .head)))) Set.univ :=
      Safe.Meaning.bind_safe _ _ (Safe.score likSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.ret (Safe.var _)))
    have safe := Safe.Meaning.bind_safe proposal _ proposalSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    let likWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp (Density.Law.scalarWeight ⟨likelihood, likelihoodPure⟩)
        (Space.productMap (Hom.identity (space ty)) encode)
    let prodWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul (Space.pair proposalAnswer.witness likWeight)
    refine ⟨_, prodWeight, Core.Law.lawDenotation _ safe, fun x => ?_, fun x value => ?_⟩
    · have propSat := proposalAnswer.satisfaction x
      rw [denotes] at propSat
      change Space.Monad.Laws.embed grade (space ty)
          (Safe.Meaning.meaning proposal proposalSafe (encode x)) = _ at propSat
      change Space.Monad.Laws.embed (Grade.join grade .sfin) (space ty) _ = _
      rw [Density.Combinators.condition_law proposalSafe likSafe safe (encode x), propSat,
        SFinite.weight_weight]
      rfl
    · let propExh : RealScalar (ty :: context) := proposalAnswer.exhibit
      have logWSafe : Safe (logOfWeightVal likelihood) Set.univ :=
        Safe.of_pure (logOfWeightVal_pure likelihoodPure) Set.univ
      refine (expLog_logAddPosVal propExh.value (logOfWeightVal likelihood)
          propExh.safe logWSafe _ (value, encode x)).trans ?_
      rw [expLog_logOfWeightVal likelihood likSafe logWSafe (value, encode x)]
      exact congrArg (fun w => ENNReal.mul w _) (proposalAnswer.realization x value)

/-- Stripping a trailing `return x` preserves a strictly-positive log-density
answer unchanged. -/
@[api rules, algorithm bindReturnLogRank, macro_inline, trust_claim] def bindReturnPosAt
    {program : Code context grade ty} {reference : X.Carrier → SFinite.Law (space ty)}
    (answer : Core.Law.LawAnswer (positiveLogDensityAt encode ty reference) program) :
    Core.Law.LawAnswer (positiveLogDensityAt encode ty reference)
      (.bind program (.ret (.var .head))) where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨progSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    have retSafe : Safe (.ret (.var .head) : Code (ty :: context) .prob ty) Set.univ :=
      Safe.ret (Safe.var _)
    have safe := Safe.Meaning.bind_safe program _ progSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retSafe)
    refine ⟨_, answer.witness, Core.Law.lawDenotation _ safe, fun x => ?_, answer.realization⟩
    have same : Space.Monad.Laws.embed (Grade.join grade .prob) (space ty)
        (Safe.Meaning.meaning (.bind program (.ret (.var .head))) safe (encode x)) =
        Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning program progSafe (encode x)) := by
      rw [Safe.Meaning.bind_embed_everywhere program _ safe progSafe retSafe (encode x)]
      have contEq :
          Hom.comp (Space.Monad.Laws.embed .prob (space ty))
            (Hom.comp (Safe.Meaning.meaning (.ret (.var .head)) retSafe)
              (Space.pair (Hom.identity (space ty))
                (Hom.constant (space ty) (environment context) (encode x)))) =
          SFinite.unit (space ty) := by
        apply Hom.ext
        intro value
        change Space.Monad.Laws.embed .prob (space ty)
            (Safe.Meaning.meaning (.ret (.var .head)) retSafe (value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ retSafe (Safe.var _), Space.Laws.embed_unit,
          Safe.Values.var_apply]
        rfl
      rw [contEq, SFinite.bind_unit]
    have sat := answer.satisfaction x
    rw [denotes] at sat
    exact same.trans sat

/-- Stripping a trailing `return x` preserves an extended log-density answer
unchanged. -/
@[api rules, algorithm bindReturnLogRank, macro_inline, trust_claim] def bindReturnLogAt
    {program : Code context grade ty} {reference : X.Carrier → SFinite.Law (space ty)}
    (answer : Core.Law.LawAnswer (logDensityAt encode ty reference) program) :
    Core.Law.LawAnswer (logDensityAt encode ty reference)
      (.bind program (.ret (.var .head))) where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨progSafe, denotes⟩ :=
      (Core.Law.sem_churchLaw_iff program answer.target).mp answer.denotation
    have retSafe : Safe (.ret (.var .head) : Code (ty :: context) .prob ty) Set.univ :=
      Safe.ret (Safe.var _)
    have safe := Safe.Meaning.bind_safe program _ progSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retSafe)
    refine ⟨_, answer.witness, Core.Law.lawDenotation _ safe, fun x => ?_, answer.realization⟩
    have same : Space.Monad.Laws.embed (Grade.join grade .prob) (space ty)
        (Safe.Meaning.meaning (.bind program (.ret (.var .head))) safe (encode x)) =
        Space.Monad.Laws.embed grade (space ty) (Safe.Meaning.meaning program progSafe (encode x)) := by
      rw [Safe.Meaning.bind_embed_everywhere program _ safe progSafe retSafe (encode x)]
      have contEq :
          Hom.comp (Space.Monad.Laws.embed .prob (space ty))
            (Hom.comp (Safe.Meaning.meaning (.ret (.var .head)) retSafe)
              (Space.pair (Hom.identity (space ty))
                (Hom.constant (space ty) (environment context) (encode x)))) =
          SFinite.unit (space ty) := by
        apply Hom.ext
        intro value
        change Space.Monad.Laws.embed .prob (space ty)
            (Safe.Meaning.meaning (.ret (.var .head)) retSafe (value, encode x)) = _
        rw [Safe.Rules.ret_everywhere_of _ retSafe (Safe.var _), Space.Laws.embed_unit,
          Safe.Values.var_apply]
        rfl
      rw [contEq, SFinite.bind_unit]
    have sat := answer.satisfaction x
    rw [denotes] at sat
    exact same.trans sat

end ScoreAndCondition

section ProductsAndJoint

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {first second : Ty} {left right : Grade}

/-- Pure substitution projecting the first coordinate of a pair at the head of
the context. -/
def firstCoordSubst {first second : Ty} {context : Ctx} :
    Substitution (first :: context) (.product first second :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail rest => .var (.tail rest)

/-- Purity admission for `firstCoordSubst` when both product factors are total. -/
@[trust_claim] theorem firstCoordSubst_admits {first second : Ty} {context : Ctx}
    (firstTotal : first.total = true) (secondTotal : second.total = true) :
    Substitution.Admits (firstCoordSubst (first := first) (second := second) (context := context))
  | _, .head, _ => by
      simp [firstCoordSubst, Phrase.admitted, firstTotal, secondTotal, total_reads]
  | _, .tail _, h => h

private theorem firstCoordSubst_safe {first second : Ty} {context : Ctx} :
    ∀ {t : Ty} (v : Var (first :: context) t),
      Safe (firstCoordSubst (first := first) (second := second) (context := context) v) Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail _ => Safe.var _

/-- Pure substitution projecting `(point.2, point.1)` from a pair at the head
of the context. -/
def pairCoordsSubst {first second : Ty} {context : Ctx} :
    Substitution (second :: first :: context) (.product first second :: context)
  | _, .head => .projectSecond (.var .head)
  | _, .tail .head => .projectFirst (.var .head)
  | _, .tail (.tail rest) => .var (.tail rest)

/-- Purity admission for `pairCoordsSubst` when both product factors are total. -/
@[trust_claim] theorem pairCoordsSubst_admits {first second : Ty} {context : Ctx}
    (firstTotal : first.total = true) (secondTotal : second.total = true) :
    Substitution.Admits (pairCoordsSubst (first := first) (second := second) (context := context))
  | _, .head, _ => by
      simp [pairCoordsSubst, Phrase.admitted, firstTotal, secondTotal, total_reads]
  | _, .tail .head, _ => by
      simp [pairCoordsSubst, Phrase.admitted, firstTotal, secondTotal, total_reads]
  | _, .tail (.tail _), h => h

private theorem pairCoordsSubst_safe {first second : Ty} {context : Ctx} :
    ∀ {t : Ty} (v : Var (second :: first :: context) t),
      Safe (pairCoordsSubst (first := first) (second := second) (context := context) v) Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

private noncomputable def jointLogWeight
    (firstDensity : Hom (Space.product (space first) X) SFinite.weightSpace)
    (secondDensity : Hom (Space.product (space second) (Space.product (space first) X))
      SFinite.weightSpace) :
    Hom (Space.product (space (.product first second)) X) SFinite.weightSpace :=
  Hom.comp SFinite.weightMul
    (Space.pair
      (Hom.comp firstDensity
        (Space.pair
          (Hom.comp (Space.first (space first) (space second)) (Space.first _ _))
          (Space.second _ _)))
      (Hom.comp secondDensity
        (Space.pair
          (Hom.comp (Space.second (space first) (space second)) (Space.first _ _))
          (Space.pair
            (Hom.comp (Space.first (space first) (space second)) (Space.first _ _))
            (Space.second _ _)))))

private theorem joint_log_law_eq {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    (firstSafe : Safe firstProgram Set.univ) (secondSafe : Safe secondProgram Set.univ)
    (safe : Safe (.bind firstProgram
      (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) Set.univ)
    {firstRef : SFinite.Law (space first)} {secondRef : SFinite.Law (space second)}
    {firstDensity : Hom (Space.product (space first) X) SFinite.weightSpace}
    {secondDensity : Hom (Space.product (space second) (Space.product (space first) X))
      SFinite.weightSpace}
    (x : X.Carrier)
    (firstSat : Space.Monad.Laws.embed left (space first)
        (Safe.Meaning.meaning firstProgram firstSafe (encode x)) =
      SFinite.weight (sectionWeight firstDensity x) firstRef)
    (secondSat : ∀ a : (space first).Carrier,
      Space.Monad.Laws.embed right (space second)
          (Safe.Meaning.meaning secondProgram secondSafe (a, encode x)) =
        SFinite.weight (sectionWeight secondDensity (a, x)) secondRef) :
    Space.Monad.Laws.embed (Grade.join left (Grade.join right .prob))
        (space (.product first second))
        (Safe.Meaning.meaning (.bind firstProgram
          (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) safe
          (encode x)) =
      SFinite.weight (sectionWeight (jointLogWeight firstDensity secondDensity) x)
        (SFinite.product (space first) (space second) (firstRef, secondRef)) := by
  have pairRetSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
      Code (second :: first :: context) .prob (.product first second)) Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have innerSafe := Safe.Meaning.bind_safe secondProgram _ secondSafe
    (Safe.safe_restrict _ (fun _ _ => trivial) pairRetSafe)
  rw [Safe.Meaning.bind_embed_everywhere firstProgram _ safe firstSafe innerSafe (encode x),
    firstSat, SFinite.bind_weight, SFinite.weight_apply, SFinite.product_bind]
  apply congrArg (SFinite.bind firstRef)
  apply Hom.ext
  intro a
  change SFinite.scale (space (.product first second))
      (sectionWeight firstDensity x a,
        Space.Monad.Laws.embed (Grade.join right .prob) (space (.product first second))
          (Safe.Meaning.meaning (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))
            innerSafe (a, encode x))) = _
  rw [Safe.Meaning.bind_embed_everywhere secondProgram _ innerSafe secondSafe pairRetSafe
      (a, encode x),
    secondSat a, SFinite.bind_weight, SFinite.scale_bind, SFinite.bindContext_apply]
  apply SFinite.Law.ext
  rw [SFinite.bind_val, SFinite.bind_val, SFinite.scale_val, Measure.smul_bind]
  apply Measure.ext
  intro region measurable
  rw [Measure.smul_apply_measurable _ _ @measurable,
    Measure.bind_apply _ _ @measurable, Measure.bind_apply _ _ @measurable,
    ← lintegral_smul _ _ ((SFinite.toKernel _).measurable @measurable)]
  apply lintegral_congr
  intro b
  change ENNReal.mul (sectionWeight firstDensity x a)
      ((SFinite.scale (space (.product first second))
        (sectionWeight secondDensity (a, x) b,
          Space.Monad.Laws.embed .prob (space (.product first second))
            (Safe.Meaning.meaning (.ret (.pair (.var (.tail .head)) (.var .head)))
              pairRetSafe (b, a, encode x)))).val region) =
    (SFinite.weightedPoint (space (.product first second))
      (ENNReal.mul (sectionWeight firstDensity x a) (sectionWeight secondDensity (a, x) b),
        (a, b))).val region
  rw [Safe.Rules.ret_everywhere_of _ pairRetSafe (Safe.pair (Safe.var _) (Safe.var _)),
    Space.Laws.embed_unit, SFinite.scale_val, SFinite.pure_val, SFinite.weightedPoint_val,
    Measure.smul_apply_measurable _ _ @measurable, Measure.smul_apply_measurable _ _ @measurable,
    ← ENNReal.mul_assoc,
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- Dependent pair strictly-positive log-density rule: sums `logP₁(z.1) + logP₂(z.2, z.1)`
directly in `ℝ` against `SFinite.product firstRef secondRef`. -/
@[api rules, algorithm jointLogRank, macro_inline, trust_claim] def jointPosAt
    {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    {secondRef : X.Carrier → SFinite.Law (space second)}
    (firstAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode first firstRef) firstProgram)
    (secondAnswer : Core.Law.LawAnswer
      (positiveLogDensityAt (Space.productMap (Hom.identity (space first)) encode) second
        fun point : (Space.product (space first) X).Carrier => secondRef point.2)
      secondProgram)
    (firstTotal : first.total = true := by rfl)
    (secondTotal : second.total = true := by rfl) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode (.product first second)
        fun x => SFinite.product (space first) (space second) (firstRef x, secondRef x))
      (.bind firstProgram
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) where
  exhibit :=
    let left := firstAnswer.exhibit.value.subst (firstCoordSubst (second := second))
    let right := secondAnswer.exhibit.value.subst pairCoordsSubst
    ⟨ch% left + right,
      by
        have p1 : Core.Pure (firstAnswer.exhibit.value.subst (firstCoordSubst (second := second))) :=
          Phrase.admitted_subst _ (firstCoordSubst_admits (second := second) firstTotal secondTotal)
            firstAnswer.exhibit.executable
        have p2 : Core.Pure (secondAnswer.exhibit.value.subst pairCoordsSubst) :=
          Phrase.admitted_subst _ (pairCoordsSubst_admits firstTotal secondTotal)
            secondAnswer.exhibit.executable
        simp [left, right, Core.Pure, Phrase.admitted, p1, p2]⟩
  holds := by
    obtain ⟨firstSafe, firstDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff firstProgram firstAnswer.target).mp firstAnswer.denotation
    obtain ⟨secondSafe, secondDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff secondProgram secondAnswer.target).mp secondAnswer.denotation
    have pairRetSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
        Code (second :: first :: context) .prob (.product first second)) Set.univ :=
      Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
    have innerSafe := Safe.Meaning.bind_safe secondProgram _ secondSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) pairRetSafe)
    have safe := Safe.Meaning.bind_safe firstProgram _ firstSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    refine ⟨_, jointLogWeight firstAnswer.witness secondAnswer.witness,
      Core.Law.lawDenotation _ safe, fun x => ?_, fun x point => ?_⟩
    · have fSat := firstAnswer.satisfaction x
      rw [firstDenotes] at fSat
      refine joint_log_law_eq firstSafe secondSafe safe x fSat fun a => ?_
      have sSat := secondAnswer.satisfaction (a, x)
      rw [secondDenotes] at sSat
      exact sSat
    · let firstExh : RealScalar (first :: context) := firstAnswer.exhibit
      let secondExh : RealScalar (second :: first :: context) := secondAnswer.exhibit
      let firstWit : Hom (Space.product (space first) X) SFinite.weightSpace := firstAnswer.witness
      let secondWit : Hom (Space.product (space second) (Space.product (space first) X))
        SFinite.weightSpace := secondAnswer.witness
      have s1 : Safe (firstExh.value.subst (firstCoordSubst (second := second))) Set.univ :=
        Safe.subst firstExh.value (firstCoordSubst (second := second))
          (firstCoordSubst_safe (second := second)) firstExh.safe
      have s2 : Safe (secondExh.value.subst pairCoordsSubst) Set.univ :=
        Safe.subst secondExh.value pairCoordsSubst pairCoordsSubst_safe secondExh.safe
      change expPos (Safe.Meaning.meaning _ (Safe.binary (.add rfl) s1 s2) (point, encode x)) =
        ENNReal.mul (firstWit (point.1, x)) (secondWit (point.2, point.1, x))
      rw [Safe.Values.binary_apply (.add rfl) _ _ _ s1 s2 (point, encode x)]
      have addEq : expPos (Space.Operations.binaryValue (.add rfl)
            (Safe.Meaning.meaning (firstExh.value.subst (firstCoordSubst (second := second))) s1
                (point, encode x),
              Safe.Meaning.meaning (secondExh.value.subst pairCoordsSubst) s2 (point, encode x))) =
          ENNReal.mul
            (expPos (Safe.Meaning.meaning (firstExh.value.subst (firstCoordSubst (second := second)))
              s1 (point, encode x)))
            (expPos (Safe.Meaning.meaning (secondExh.value.subst pairCoordsSubst) s2
              (point, encode x))) :=
        expPos_add _ _
      rw [addEq]
      have eq1 : Safe.Meaning.meaning (firstExh.value.subst (firstCoordSubst (second := second))) s1
          (point, encode x) = firstExh.eval (point.1, encode x) :=
        Safe.Meaning.subst_at firstExh.value firstExh.safe (firstCoordSubst (second := second))
          (firstCoordSubst_safe (second := second)) s1 (point, encode x) (point.1, encode x) fun v => by
            cases v with
            | head =>
                change Safe.Meaning.meaning
                    (.projectFirst (.var .head : Val (.product first second :: context)
                      (.product first second)))
                    (Safe.projectFirst (Safe.var _)) (point, encode x) = point.1
                rw [Safe.Rules.projectFirst_apply
                    (.var .head : Val (.product first second :: context) (.product first second))
                    _ (Safe.var _), Safe.Values.var_apply]
                rfl
            | tail rest =>
                exact Safe.Values.var_apply (context := .product first second :: context)
                  (.tail rest) (Safe.var _) (point, encode x)
      have eq2 : Safe.Meaning.meaning (secondExh.value.subst pairCoordsSubst) s2
          (point, encode x) = secondExh.eval (point.2, point.1, encode x) :=
        Safe.Meaning.subst_at secondExh.value secondExh.safe pairCoordsSubst
          pairCoordsSubst_safe s2 (point, encode x) (point.2, point.1, encode x) fun v => by
            cases v with
            | head =>
                change Safe.Meaning.meaning
                    (.projectSecond (.var .head : Val (.product first second :: context)
                      (.product first second)))
                    (Safe.projectSecond (Safe.var _)) (point, encode x) = point.2
                rw [Safe.Rules.projectSecond_apply
                    (.var .head : Val (.product first second :: context) (.product first second))
                    _ (Safe.var _), Safe.Values.var_apply]
                rfl
            | tail rest =>
                cases rest with
                | head =>
                    change Safe.Meaning.meaning
                        (.projectFirst (.var .head : Val (.product first second :: context)
                          (.product first second)))
                        (Safe.projectFirst (Safe.var _)) (point, encode x) = point.1
                    rw [Safe.Rules.projectFirst_apply
                        (.var .head : Val (.product first second :: context) (.product first second))
                        _ (Safe.var _), Safe.Values.var_apply]
                    rfl
                | tail deeper =>
                    exact Safe.Values.var_apply (context := .product first second :: context)
                      (.tail deeper) (Safe.var _) (point, encode x)
      have r1 : expPos (firstExh.eval (point.1, encode x)) = firstWit (point.1, x) :=
        firstAnswer.realization x point.1
      have r2 : expPos (secondExh.eval (point.2, point.1, encode x)) =
          secondWit (point.2, point.1, x) :=
        secondAnswer.realization (point.1, x) point.2
      rw [eq1, eq2, r1, r2]

/-- Dependent pair extended log-density rule: sums `logP₁(z.1)` and `logP₂(z.2, z.1)`
in `Unit ⊕ ℝ` against `SFinite.product firstRef secondRef`. -/
@[api rules, algorithm jointLogRank, macro_inline, trust_claim] def jointLogAt
    {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    {secondRef : X.Carrier → SFinite.Law (space second)}
    (firstAnswer : Core.Law.LawAnswer (logDensityAt encode first firstRef) firstProgram)
    (secondAnswer : Core.Law.LawAnswer
      (logDensityAt (Space.productMap (Hom.identity (space first)) encode) second
        fun point : (Space.product (space first) X).Carrier => secondRef point.2)
      secondProgram)
    (firstTotal : first.total = true := by rfl)
    (secondTotal : second.total = true := by rfl) :
    Core.Law.LawAnswer
      (logDensityAt encode (.product first second)
        fun x => SFinite.product (space first) (space second) (firstRef x, secondRef x))
      (.bind firstProgram
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) where
  exhibit :=
    ⟨logAddVal
        (firstAnswer.exhibit.value.subst (firstCoordSubst (second := second)))
        (secondAnswer.exhibit.value.subst pairCoordsSubst),
      logAddVal_pure
        (Phrase.admitted_subst _ (firstCoordSubst_admits (second := second) firstTotal secondTotal)
          firstAnswer.exhibit.executable)
        (Phrase.admitted_subst _ (pairCoordsSubst_admits firstTotal secondTotal)
          secondAnswer.exhibit.executable)⟩
  holds := by
    obtain ⟨firstSafe, firstDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff firstProgram firstAnswer.target).mp firstAnswer.denotation
    obtain ⟨secondSafe, secondDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff secondProgram secondAnswer.target).mp secondAnswer.denotation
    have pairRetSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
        Code (second :: first :: context) .prob (.product first second)) Set.univ :=
      Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
    have innerSafe := Safe.Meaning.bind_safe secondProgram _ secondSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) pairRetSafe)
    have safe := Safe.Meaning.bind_safe firstProgram _ firstSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
    refine ⟨_, jointLogWeight firstAnswer.witness secondAnswer.witness,
      Core.Law.lawDenotation _ safe, fun x => ?_, fun x point => ?_⟩
    · have fSat := firstAnswer.satisfaction x
      rw [firstDenotes] at fSat
      refine joint_log_law_eq firstSafe secondSafe safe x fSat fun a => ?_
      have sSat := secondAnswer.satisfaction (a, x)
      rw [secondDenotes] at sSat
      exact sSat
    · let firstExh : LogScalar (first :: context) := firstAnswer.exhibit
      let secondExh : LogScalar (second :: first :: context) := secondAnswer.exhibit
      let firstWit : Hom (Space.product (space first) X) SFinite.weightSpace := firstAnswer.witness
      let secondWit : Hom (Space.product (space second) (Space.product (space first) X))
        SFinite.weightSpace := secondAnswer.witness
      have s1 : Safe (firstExh.value.subst (firstCoordSubst (second := second))) Set.univ :=
        Safe.subst firstExh.value (firstCoordSubst (second := second))
          (firstCoordSubst_safe (second := second)) firstExh.safe
      have s2 : Safe (secondExh.value.subst pairCoordsSubst) Set.univ :=
        Safe.subst secondExh.value pairCoordsSubst pairCoordsSubst_safe secondExh.safe
      refine (expLog_logAddVal _ _ s1 s2 _ (point, encode x)).trans ?_
      have eq1 : Safe.Meaning.meaning (firstExh.value.subst (firstCoordSubst (second := second))) s1
          (point, encode x) = firstExh.eval (point.1, encode x) :=
        Safe.Meaning.subst_at firstExh.value firstExh.safe (firstCoordSubst (second := second))
          (firstCoordSubst_safe (second := second)) s1 (point, encode x) (point.1, encode x) fun v => by
            cases v with
            | head =>
                change Safe.Meaning.meaning
                    (.projectFirst (.var .head : Val (.product first second :: context)
                      (.product first second)))
                    (Safe.projectFirst (Safe.var _)) (point, encode x) = point.1
                rw [Safe.Rules.projectFirst_apply
                    (.var .head : Val (.product first second :: context) (.product first second))
                    _ (Safe.var _), Safe.Values.var_apply]
                rfl
            | tail rest =>
                exact Safe.Values.var_apply (context := .product first second :: context)
                  (.tail rest) (Safe.var _) (point, encode x)
      have eq2 : Safe.Meaning.meaning (secondExh.value.subst pairCoordsSubst) s2
          (point, encode x) = secondExh.eval (point.2, point.1, encode x) :=
        Safe.Meaning.subst_at secondExh.value secondExh.safe pairCoordsSubst
          pairCoordsSubst_safe s2 (point, encode x) (point.2, point.1, encode x) fun v => by
            cases v with
            | head =>
                change Safe.Meaning.meaning
                    (.projectSecond (.var .head : Val (.product first second :: context)
                      (.product first second)))
                    (Safe.projectSecond (Safe.var _)) (point, encode x) = point.2
                rw [Safe.Rules.projectSecond_apply
                    (.var .head : Val (.product first second :: context) (.product first second))
                    _ (Safe.var _), Safe.Values.var_apply]
                rfl
            | tail rest =>
                cases rest with
                | head =>
                    change Safe.Meaning.meaning
                        (.projectFirst (.var .head : Val (.product first second :: context)
                          (.product first second)))
                        (Safe.projectFirst (Safe.var _)) (point, encode x) = point.1
                    rw [Safe.Rules.projectFirst_apply
                        (.var .head : Val (.product first second :: context) (.product first second))
                        _ (Safe.var _), Safe.Values.var_apply]
                    rfl
                | tail deeper =>
                    exact Safe.Values.var_apply (context := .product first second :: context)
                      (.tail deeper) (Safe.var _) (point, encode x)
      have r1 : expLog (firstExh.eval (point.1, encode x)) = firstWit (point.1, x) :=
        firstAnswer.realization x point.1
      have r2 : expLog (secondExh.eval (point.2, point.1, encode x)) =
          secondWit (point.2, point.1, x) :=
        secondAnswer.realization (point.1, x) point.2
      change ENNReal.mul _ _ = ENNReal.mul (firstWit (point.1, x)) (secondWit (point.2, point.1, x))
      rw [eq1, eq2, r1, r2]

/-- Dependent pair strictly-positive log-density against any first-order stock
product measure `Measure.prod`. -/
@[api rules, algorithm jointLogRank, macro_inline, trust_claim] def jointProductPosAt
    {firstOrder : Syntax.FirstOrder first} {secondOrder : Syntax.FirstOrder second}
    {firstMeasure : Measure firstOrder.space} {firstFinite : Measure.SFinite firstMeasure}
    {secondMeasure : Measure secondOrder.space} {secondFinite : Measure.SFinite secondMeasure}
    {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    (firstAnswer : Core.Law.LawAnswer
      (positiveLogDensityAt encode first fun _ => ofMeasure firstOrder firstMeasure firstFinite)
      firstProgram)
    (secondAnswer : Core.Law.LawAnswer
      (positiveLogDensityAt (Space.productMap (Hom.identity (space first)) encode) second
        fun _ => ofMeasure secondOrder secondMeasure secondFinite)
      secondProgram)
    (firstTotal : first.total = true := by rfl)
    (secondTotal : second.total = true := by rfl) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode (.product first second)
        fun _ => ofMeasure (.product firstOrder secondOrder)
          (Measure.prod firstMeasure secondMeasure secondFinite)
          (Measure.SFinite.prod firstFinite secondFinite))
      (.bind firstProgram
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  Density.Law.congrRef
    (fun _ => Density.Combinators.ofMeasure_prod firstOrder secondOrder firstMeasure firstFinite
      secondMeasure secondFinite)
    (jointPosAt firstAnswer secondAnswer firstTotal secondTotal)

/-- Dependent pair extended log-density against any first-order stock product
measure `Measure.prod`. -/
@[api rules, algorithm jointLogRank, macro_inline, trust_claim] def jointProductLogAt
    {firstOrder : Syntax.FirstOrder first} {secondOrder : Syntax.FirstOrder second}
    {firstMeasure : Measure firstOrder.space} {firstFinite : Measure.SFinite firstMeasure}
    {secondMeasure : Measure secondOrder.space} {secondFinite : Measure.SFinite secondMeasure}
    {firstProgram : Code context left first}
    {secondProgram : Code (first :: context) right second}
    (firstAnswer : Core.Law.LawAnswer
      (logDensityAt encode first fun _ => ofMeasure firstOrder firstMeasure firstFinite)
      firstProgram)
    (secondAnswer : Core.Law.LawAnswer
      (logDensityAt (Space.productMap (Hom.identity (space first)) encode) second
        fun _ => ofMeasure secondOrder secondMeasure secondFinite)
      secondProgram)
    (firstTotal : first.total = true := by rfl)
    (secondTotal : second.total = true := by rfl) :
    Core.Law.LawAnswer
      (logDensityAt encode (.product first second)
        fun _ => ofMeasure (.product firstOrder secondOrder)
          (Measure.prod firstMeasure secondMeasure secondFinite)
          (Measure.SFinite.prod firstFinite secondFinite))
      (.bind firstProgram
        (.bind secondProgram (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  Density.Law.congrRef
    (fun _ => Density.Combinators.ofMeasure_prod firstOrder secondOrder firstMeasure firstFinite
      secondMeasure secondFinite)
    (jointLogAt firstAnswer secondAnswer firstTotal secondTotal)

/-- Independent product strictly-positive log-density rule: for two independent
programs `firstProgram` and `secondProgram` in the same context, sums their
real log-densities directly in `ℝ`. -/
@[macro_inline, trust_claim] def indepProductPosAt
    {firstProgram : Code context left first}
    {secondProgram : Code context right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    {secondRef : X.Carrier → SFinite.Law (space second)}
    (firstAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode first firstRef) firstProgram)
    (secondAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode second secondRef) secondProgram)
    (firstTotal : first.total = true := by rfl)
    (secondTotal : second.total = true := by rfl) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode (.product first second)
        fun x => SFinite.product (space first) (space second) (firstRef x, secondRef x))
      (.bind firstProgram
        (.bind (secondProgram.weaken first) (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  jointPosAt firstAnswer (Density.Log.posWeaken first secondAnswer) firstTotal secondTotal

/-- Independent product extended log-density rule for two independent programs
in the same context. -/
@[macro_inline, trust_claim] def indepProductLogAt
    {firstProgram : Code context left first}
    {secondProgram : Code context right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    {secondRef : X.Carrier → SFinite.Law (space second)}
    (firstAnswer : Core.Law.LawAnswer (logDensityAt encode first firstRef) firstProgram)
    (secondAnswer : Core.Law.LawAnswer (logDensityAt encode second secondRef) secondProgram)
    (firstTotal : first.total = true := by rfl)
    (secondTotal : second.total = true := by rfl) :
    Core.Law.LawAnswer
      (logDensityAt encode (.product first second)
        fun x => SFinite.product (space first) (space second) (firstRef x, secondRef x))
      (.bind firstProgram
        (.bind (secondProgram.weaken first) (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  jointLogAt firstAnswer (Density.Log.logWeaken first secondAnswer) firstTotal secondTotal

end ProductsAndJoint

section RetainedBind

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {first second : Ty} {left right : Grade}

/-- Pure substitution replacing the bound `first` variable with `recover` evaluated
on the retained `second` output. -/
def recoverSubst {first second : Ty} {context : Ctx} (recover : Val (second :: context) first) :
    Substitution (first :: context) (second :: context)
  | _, .head => recover
  | _, .tail rest => .var (.tail rest)

/-- Purity admission for `recoverSubst`. -/
@[trust_claim] theorem recoverSubst_admits {first second : Ty} {context : Ctx}
    {recover : Val (second :: context) first} (recoverPure : Core.Pure recover) :
    Substitution.Admits (recoverSubst recover)
  | _, .head, _ => recoverPure
  | _, .tail _, h => h

private theorem recoverSubst_safe {first second : Ty} {context : Ctx}
    {recover : Val (second :: context) first} (recoverSafe : Safe recover Set.univ) :
    ∀ {t : Ty} (v : Var (first :: context) t), Safe (recoverSubst recover v) Set.univ
  | _, .head => recoverSafe
  | _, .tail _ => Safe.var _

/-- Pure substitution placing `(z₂, recover z₂)` into `(second :: first :: context)`. -/
def recoverPairSubst {first second : Ty} {context : Ctx}
    (recover : Val (second :: context) first) :
    Substitution (second :: first :: context) (second :: context)
  | _, .head => .var .head
  | _, .tail .head => recover
  | _, .tail (.tail rest) => .var (.tail rest)

/-- Purity admission for `recoverPairSubst`. -/
@[trust_claim] theorem recoverPairSubst_admits {first second : Ty} {context : Ctx}
    {recover : Val (second :: context) first} (recoverPure : Core.Pure recover) :
    Substitution.Admits (recoverPairSubst recover)
  | _, .head, h => h
  | _, .tail .head, _ => recoverPure
  | _, .tail (.tail _), h => h

private theorem recoverPairSubst_safe {first second : Ty} {context : Ctx}
    {recover : Val (second :: context) first} (recoverSafe : Safe recover Set.univ) :
    ∀ {t : Ty} (v : Var (second :: first :: context) t), Safe (recoverPairSubst recover v) Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => recoverSafe
  | _, .tail (.tail _) => Safe.var _

/-- QBS chain rule for retained binds: if `bodyRef z₁` is concentrated on
`{z₂ | recover z₂ = z₁}` for `firstRef`-concentrated `z₁`, then reweighting
`firstRef` by `w₁` and `bodyRef z₁` by `w₂(·, z₁)` equals reweighting
`bind firstRef bodyRef` by `z₂ ↦ w₁(recover z₂) * w₂(z₂, recover z₂)`. -/
@[trust_claim] theorem bind_retained_weight.{u}
    {A B : QuasiBorel.Space.{0, u} SFinite.realSource}
    (firstRef : SFinite.Law A) (bodyRef : Hom A (SFinite.object B))
    (w₁ : Hom A SFinite.weightSpace) (w₂ : Hom (Space.product B A) SFinite.weightSpace)
    (recover : Hom B A)
    (retained : SFinite.Concentrated firstRef fun z₁ =>
      SFinite.Concentrated (bodyRef z₁) fun z₂ => recover z₂ = z₁) :
    SFinite.bind (SFinite.weight w₁ firstRef)
        (Hom.comp (SFinite.weightValue B)
          (Space.pair (Space.curry (Hom.comp w₂ (Space.swap A B))) bodyRef)) =
      SFinite.weight
        (Hom.comp SFinite.weightMul
          (Space.pair (Hom.comp w₁ recover)
            (Hom.comp w₂ (Space.pair (Hom.identity B) recover))))
        (SFinite.bind firstRef bodyRef) := by
  let combinedW : Hom B SFinite.weightSpace :=
    Hom.comp SFinite.weightMul
      (Space.pair (Hom.comp w₁ recover)
        (Hom.comp w₂ (Space.pair (Hom.identity B) recover)))
  rw [SFinite.bind_weight, SFinite.weight_apply, SFinite.bind_assoc]
  apply retained
  intro z₁ bodyConc
  change SFinite.scale B (w₁ z₁, SFinite.weightValue B (Space.curry (Hom.comp w₂ (Space.swap A B)) z₁, bodyRef z₁)) =
    SFinite.bind (bodyRef z₁)
      (Hom.comp (SFinite.weightedPoint B) (Space.pair combinedW (Hom.identity B)))
  rw [SFinite.weightValue_apply, SFinite.weight_apply]
  have pushScale :
      SFinite.scale B
          (w₁ z₁, SFinite.bind (bodyRef z₁)
            (Hom.comp (SFinite.weightedPoint B)
              (Space.pair (Space.curry (Hom.comp w₂ (Space.swap A B)) z₁) (Hom.identity B)))) =
        SFinite.bind (bodyRef z₁)
          (Hom.comp (SFinite.scale B)
            (Space.pair (Hom.constant B SFinite.weightSpace (w₁ z₁))
              (Hom.comp (SFinite.weightedPoint B)
                (Space.pair (Space.curry (Hom.comp w₂ (Space.swap A B)) z₁) (Hom.identity B))))) := by
    apply SFinite.Law.ext
    rw [SFinite.scale_val, SFinite.bind_val, SFinite.bind_val]
    apply Measure.ext
    intro region measurable
    rw [Measure.smul_apply_measurable _ _ @measurable,
      Measure.bind_apply _ _ @measurable, Measure.bind_apply _ _ @measurable,
      ← lintegral_smul _ _ ((SFinite.toKernel _).measurable @measurable)]
    apply lintegral_congr
    intro z₂
    change ENNReal.mul (w₁ z₁) ((SFinite.weightedPoint B (w₂ (z₂, z₁), z₂)).val region) =
      (SFinite.scale B (w₁ z₁, SFinite.weightedPoint B (w₂ (z₂, z₁), z₂))).val region
    rw [SFinite.scale_val, Measure.smul_apply_measurable _ _ @measurable]
  rw [pushScale]
  apply bodyConc
  intro z₂ eqZ₁
  change SFinite.scale B (w₁ z₁, SFinite.weightedPoint B (w₂ (z₂, z₁), z₂)) =
    SFinite.weightedPoint B (ENNReal.mul (w₁ (recover z₂)) (w₂ (z₂, recover z₂)), z₂)
  rw [eqZ₁]
  apply SFinite.Law.ext
  rw [SFinite.scale_val, SFinite.weightedPoint_val, SFinite.weightedPoint_val, Measure.smul_smul]

/-- General retained-`bind` chain rule for strictly-positive log-densities:
when `z₁` is recoverable from the output `z₂` via pure `recover`, sums
`logFirst(recover z₂) + logBody(z₂, recover z₂)` directly in `ℝ`. -/
@[macro_inline, trust_claim] def bindRetainedPosAt
    {firstProgram : Code context left first}
    {body : Code (first :: context) right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    (bodyRef : Hom (Space.product (space first) X) (SFinite.object (space second)))
    (firstAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode first firstRef) firstProgram)
    (bodyAnswer : Core.Law.LawAnswer
      (positiveLogDensityAt (Space.productMap (Hom.identity (space first)) encode) second
        fun point => bodyRef point)
      body)
    (recover : Val (second :: context) first)
    (recoverPure : Core.Pure recover := by rfl)
    (retained : ∀ x,
      SFinite.Concentrated (firstRef x) fun z₁ =>
        SFinite.Concentrated (bodyRef (z₁, x)) fun z₂ =>
          Safe.Meaning.meaning recover (Safe.of_pure recoverPure Set.univ) (z₂, encode x) = z₁) :
    Core.Law.LawAnswer
      (positiveLogDensityAt encode second
        fun x => SFinite.bind (firstRef x)
          (Hom.comp bodyRef
            (Space.pair (Hom.identity (space first)) (Hom.constant (space first) X x))))
      (.bind firstProgram body) where
  exhibit :=
    let left := firstAnswer.exhibit.value.subst (recoverSubst recover)
    let right := bodyAnswer.exhibit.value.subst (recoverPairSubst recover)
    ⟨ch% left + right,
      by
        have p1 := Phrase.admitted_subst _ (recoverSubst_admits recoverPure)
          firstAnswer.exhibit.executable
        have p2 := Phrase.admitted_subst _ (recoverPairSubst_admits recoverPure)
          bodyAnswer.exhibit.executable
        simp [left, right, Core.Pure, Phrase.admitted, p1, p2]⟩
  holds := by
    obtain ⟨firstSafe, firstDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff firstProgram firstAnswer.target).mp firstAnswer.denotation
    obtain ⟨bodySafe, bodyDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff body bodyAnswer.target).mp bodyAnswer.denotation
    have safe := Safe.Meaning.bind_safe firstProgram body firstSafe
      (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have recoverSafe : Safe recover Set.univ := Safe.of_pure recoverPure Set.univ
    let recHom : Hom (Space.product (space second) X) (space first) :=
      Hom.comp (Safe.Meaning.meaning recover recoverSafe)
        (Space.productMap (Hom.identity (space second)) encode)
    let weight : Hom (Space.product (space second) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul
        (Space.pair
          (Hom.comp firstAnswer.witness (Space.pair recHom (Space.second _ _)))
          (Hom.comp bodyAnswer.witness
            (Space.pair (Space.first _ _) (Space.pair recHom (Space.second _ _)))))
    refine ⟨_, weight, Core.Law.lawDenotation (.bind firstProgram body) safe, fun x => ?_,
      fun x z₂ => ?_⟩
    · change Space.Monad.Laws.embed (Grade.join left right) (space second)
          (Safe.Meaning.meaning (.bind firstProgram body) safe (encode x)) = _
      rw [Safe.Meaning.bind_embed_everywhere firstProgram body safe firstSafe bodySafe (encode x)]
      have fSat := firstAnswer.satisfaction x
      rw [firstDenotes] at fSat
      change Space.Monad.Laws.embed left (space first)
          (Safe.Meaning.meaning firstProgram firstSafe (encode x)) = _ at fSat
      rw [fSat]
      let bodyRefX : Hom (space first) (SFinite.object (space second)) :=
        Hom.comp bodyRef (Space.pair (Hom.identity (space first)) (Hom.constant (space first) X x))
      let w₂X : Hom (Space.product (space second) (space first)) SFinite.weightSpace :=
        Hom.comp bodyAnswer.witness
          (Space.pair (Space.first _ _)
            (Space.pair (Space.second _ _)
              (Hom.constant (Space.product (space second) (space first)) X x)))
      have bodyContEq :
          Hom.comp (Space.Monad.Laws.embed right (space second))
            (Hom.comp (Safe.Meaning.meaning body bodySafe)
              (Space.pair (Hom.identity (space first))
                (Hom.constant (space first) (environment context) (encode x)))) =
          Hom.comp (SFinite.weightValue (space second))
            (Space.pair (Space.curry (Hom.comp w₂X (Space.swap (space first) (space second))))
              bodyRefX) := by
        apply Hom.ext
        intro z₁
        have bSat := bodyAnswer.satisfaction (z₁, x)
        rw [bodyDenotes] at bSat
        exact bSat.trans (SFinite.weightValue_apply _ _).symm
      rw [bodyContEq]
      let recX : Hom (space second) (space first) :=
        Hom.comp (Safe.Meaning.meaning recover recoverSafe)
          (Space.pair (Hom.identity (space second))
            (Hom.constant (space second) (environment context) (encode x)))
      exact bind_retained_weight (firstRef x) bodyRefX (sectionWeight firstAnswer.witness x)
        w₂X recX (retained x)
    · let firstExh : RealScalar (first :: context) := firstAnswer.exhibit
      let bodyExh : RealScalar (second :: first :: context) := bodyAnswer.exhibit
      let firstWit : Hom (Space.product (space first) X) SFinite.weightSpace := firstAnswer.witness
      let bodyWit : Hom (Space.product (space second) (Space.product (space first) X))
        SFinite.weightSpace := bodyAnswer.witness
      have s1 := Safe.subst firstExh.value (recoverSubst recover)
        (recoverSubst_safe recoverSafe) firstExh.safe
      have s2 := Safe.subst bodyExh.value (recoverPairSubst recover)
        (recoverPairSubst_safe recoverSafe) bodyExh.safe
      let z₁ := Safe.Meaning.meaning recover recoverSafe (z₂, encode x)
      change expPos (Safe.Meaning.meaning _ (Safe.binary (.add rfl) s1 s2) (z₂, encode x)) =
        ENNReal.mul (firstWit (z₁, x)) (bodyWit (z₂, z₁, x))
      rw [Safe.Values.binary_apply (.add rfl) _ _ _ s1 s2 (z₂, encode x)]
      have addEq : expPos (Space.Operations.binaryValue (.add rfl)
            (Safe.Meaning.meaning (firstExh.value.subst (recoverSubst recover)) s1 (z₂, encode x),
              Safe.Meaning.meaning (bodyExh.value.subst (recoverPairSubst recover)) s2
                (z₂, encode x))) =
          ENNReal.mul
            (expPos (Safe.Meaning.meaning (firstExh.value.subst (recoverSubst recover)) s1
              (z₂, encode x)))
            (expPos (Safe.Meaning.meaning (bodyExh.value.subst (recoverPairSubst recover)) s2
              (z₂, encode x))) :=
        expPos_add _ _
      rw [addEq]
      have eq1 : Safe.Meaning.meaning (firstExh.value.subst (recoverSubst recover)) s1
          (z₂, encode x) = firstExh.eval (z₁, encode x) :=
        Safe.Meaning.subst_at firstExh.value firstExh.safe
          (recoverSubst recover) (recoverSubst_safe recoverSafe) s1 (z₂, encode x) (z₁, encode x)
          fun v => by
            cases v with
            | head => rfl
            | tail rest =>
                exact Safe.Values.var_apply (context := second :: context) (.tail rest)
                  (Safe.var _) (z₂, encode x)
      have eq2 : Safe.Meaning.meaning (bodyExh.value.subst (recoverPairSubst recover)) s2
          (z₂, encode x) = bodyExh.eval (z₂, z₁, encode x) :=
        Safe.Meaning.subst_at bodyExh.value bodyExh.safe
          (recoverPairSubst recover) (recoverPairSubst_safe recoverSafe) s2
          (z₂, encode x) (z₂, z₁, encode x) fun v => by
            cases v with
            | head =>
                exact Safe.Values.var_apply (context := second :: context) .head
                  (Safe.var _) (z₂, encode x)
            | tail rest =>
                cases rest with
                | head => rfl
                | tail deeper =>
                    exact Safe.Values.var_apply (context := second :: context) (.tail deeper)
                      (Safe.var _) (z₂, encode x)
      have r1 : expPos (firstExh.eval (z₁, encode x)) = firstWit (z₁, x) :=
        firstAnswer.realization x z₁
      have r2 : expPos (bodyExh.eval (z₂, z₁, encode x)) = bodyWit (z₂, z₁, x) :=
        bodyAnswer.realization (z₁, x) z₂
      rw [eq1, eq2, r1, r2]

/-- General retained-`bind` chain rule for extended `LogDensity` (`Unit ⊕ ℝ`):
when `z₁` is recoverable from `z₂` via pure `recover`, sums
`logFirst(recover z₂)` and `logBody(z₂, recover z₂)` via `logAddVal`. -/
@[macro_inline, trust_claim] def bindRetainedLogAt
    {firstProgram : Code context left first}
    {body : Code (first :: context) right second}
    {firstRef : X.Carrier → SFinite.Law (space first)}
    (bodyRef : Hom (Space.product (space first) X) (SFinite.object (space second)))
    (firstAnswer : Core.Law.LawAnswer (logDensityAt encode first firstRef) firstProgram)
    (bodyAnswer : Core.Law.LawAnswer
      (logDensityAt (Space.productMap (Hom.identity (space first)) encode) second
        fun point => bodyRef point)
      body)
    (recover : Val (second :: context) first)
    (recoverPure : Core.Pure recover := by rfl)
    (retained : ∀ x,
      SFinite.Concentrated (firstRef x) fun z₁ =>
        SFinite.Concentrated (bodyRef (z₁, x)) fun z₂ =>
          Safe.Meaning.meaning recover (Safe.of_pure recoverPure Set.univ) (z₂, encode x) = z₁) :
    Core.Law.LawAnswer
      (logDensityAt encode second
        fun x => SFinite.bind (firstRef x)
          (Hom.comp bodyRef
            (Space.pair (Hom.identity (space first)) (Hom.constant (space first) X x))))
      (.bind firstProgram body) where
  exhibit :=
    ⟨logAddVal
        (firstAnswer.exhibit.value.subst (recoverSubst recover))
        (bodyAnswer.exhibit.value.subst (recoverPairSubst recover)),
      logAddVal_pure
        (Phrase.admitted_subst _ (recoverSubst_admits recoverPure) firstAnswer.exhibit.executable)
        (Phrase.admitted_subst _ (recoverPairSubst_admits recoverPure)
          bodyAnswer.exhibit.executable)⟩
  holds := by
    obtain ⟨firstSafe, firstDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff firstProgram firstAnswer.target).mp firstAnswer.denotation
    obtain ⟨bodySafe, bodyDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff body bodyAnswer.target).mp bodyAnswer.denotation
    have safe := Safe.Meaning.bind_safe firstProgram body firstSafe
      (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
    have recoverSafe : Safe recover Set.univ := Safe.of_pure recoverPure Set.univ
    let recHom : Hom (Space.product (space second) X) (space first) :=
      Hom.comp (Safe.Meaning.meaning recover recoverSafe)
        (Space.productMap (Hom.identity (space second)) encode)
    let weight : Hom (Space.product (space second) X) SFinite.weightSpace :=
      Hom.comp SFinite.weightMul
        (Space.pair
          (Hom.comp firstAnswer.witness (Space.pair recHom (Space.second _ _)))
          (Hom.comp bodyAnswer.witness
            (Space.pair (Space.first _ _) (Space.pair recHom (Space.second _ _)))))
    refine ⟨_, weight, Core.Law.lawDenotation (.bind firstProgram body) safe, fun x => ?_,
      fun x z₂ => ?_⟩
    · change Space.Monad.Laws.embed (Grade.join left right) (space second)
          (Safe.Meaning.meaning (.bind firstProgram body) safe (encode x)) = _
      rw [Safe.Meaning.bind_embed_everywhere firstProgram body safe firstSafe bodySafe (encode x)]
      have fSat := firstAnswer.satisfaction x
      rw [firstDenotes] at fSat
      change Space.Monad.Laws.embed left (space first)
          (Safe.Meaning.meaning firstProgram firstSafe (encode x)) = _ at fSat
      rw [fSat]
      let bodyRefX : Hom (space first) (SFinite.object (space second)) :=
        Hom.comp bodyRef (Space.pair (Hom.identity (space first)) (Hom.constant (space first) X x))
      let w₂X : Hom (Space.product (space second) (space first)) SFinite.weightSpace :=
        Hom.comp bodyAnswer.witness
          (Space.pair (Space.first _ _)
            (Space.pair (Space.second _ _)
              (Hom.constant (Space.product (space second) (space first)) X x)))
      have bodyContEq :
          Hom.comp (Space.Monad.Laws.embed right (space second))
            (Hom.comp (Safe.Meaning.meaning body bodySafe)
              (Space.pair (Hom.identity (space first))
                (Hom.constant (space first) (environment context) (encode x)))) =
          Hom.comp (SFinite.weightValue (space second))
            (Space.pair (Space.curry (Hom.comp w₂X (Space.swap (space first) (space second))))
              bodyRefX) := by
        apply Hom.ext
        intro z₁
        have bSat := bodyAnswer.satisfaction (z₁, x)
        rw [bodyDenotes] at bSat
        exact bSat.trans (SFinite.weightValue_apply _ _).symm
      rw [bodyContEq]
      let recX : Hom (space second) (space first) :=
        Hom.comp (Safe.Meaning.meaning recover recoverSafe)
          (Space.pair (Hom.identity (space second))
            (Hom.constant (space second) (environment context) (encode x)))
      exact bind_retained_weight (firstRef x) bodyRefX (sectionWeight firstAnswer.witness x)
        w₂X recX (retained x)
    · let firstExh : LogScalar (first :: context) := firstAnswer.exhibit
      let bodyExh : LogScalar (second :: first :: context) := bodyAnswer.exhibit
      have s1 := Safe.subst firstExh.value (recoverSubst recover)
        (recoverSubst_safe recoverSafe) firstExh.safe
      have s2 := Safe.subst bodyExh.value (recoverPairSubst recover)
        (recoverPairSubst_safe recoverSafe) bodyExh.safe
      refine (expLog_logAddVal _ _ s1 s2 _ (z₂, encode x)).trans ?_
      let z₁ := Safe.Meaning.meaning recover recoverSafe (z₂, encode x)
      have eq1 : Safe.Meaning.meaning (firstExh.value.subst (recoverSubst recover)) s1
          (z₂, encode x) = firstExh.eval (z₁, encode x) :=
        Safe.Meaning.subst_at firstExh.value firstExh.safe
          (recoverSubst recover) (recoverSubst_safe recoverSafe) s1 (z₂, encode x) (z₁, encode x)
          fun v => by
            cases v with
            | head => rfl
            | tail rest =>
                exact Safe.Values.var_apply (context := second :: context) (.tail rest)
                  (Safe.var _) (z₂, encode x)
      have eq2 : Safe.Meaning.meaning (bodyExh.value.subst (recoverPairSubst recover)) s2
          (z₂, encode x) = bodyExh.eval (z₂, z₁, encode x) :=
        Safe.Meaning.subst_at bodyExh.value bodyExh.safe
          (recoverPairSubst recover) (recoverPairSubst_safe recoverSafe) s2
          (z₂, encode x) (z₂, z₁, encode x) fun v => by
            cases v with
            | head =>
                exact Safe.Values.var_apply (context := second :: context) .head
                  (Safe.var _) (z₂, encode x)
            | tail rest =>
                cases rest with
                | head => rfl
                | tail deeper =>
                    exact Safe.Values.var_apply (context := second :: context) (.tail deeper)
                      (Safe.var _) (z₂, encode x)
      let firstWit : Hom (Space.product (space first) X) SFinite.weightSpace := firstAnswer.witness
      let bodyWit : Hom (Space.product (space second) (Space.product (space first) X))
        SFinite.weightSpace := bodyAnswer.witness
      have r1 : expLog (firstExh.eval (z₁, encode x)) = firstWit (z₁, x) :=
        firstAnswer.realization x z₁
      have r2 : expLog (bodyExh.eval (z₂, z₁, encode x)) = bodyWit (z₂, z₁, x) :=
        bodyAnswer.realization (z₁, x) z₂
      change ENNReal.mul _ _ = ENNReal.mul (firstWit (z₁, x)) (bodyWit (z₂, z₁, x))
      rw [eq1, eq2, r1, r2]

end RetainedBind

section LogRatio

variable {context : Ctx} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {grade refGrade : Grade} {ty : Ty}

/-- Log-density ratio rule: if `program` and `refProgram` both have
strictly-positive log-densities `logP` and `logQ` against a common base
reference `baseRef`, then `program` has strictly-positive log-density
`logP - logQ` directly in `ℝ` against `refProgram`'s law. -/
@[macro_inline, trust_claim] def logRatioPosAt {program : Code context grade ty}
    {refProgram : Code context refGrade ty}
    {baseRef : X.Carrier → SFinite.Law (space ty)}
    (numAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode ty baseRef) program)
    (denAnswer : Core.Law.LawAnswer (positiveLogDensityAt encode ty baseRef) refProgram)
    (refSafe : Safe refProgram Set.univ) :
    Core.Law.LawAnswer (positiveLogDensityAt encode ty (programLaw encode refProgram refSafe))
      program where
  exhibit :=
    ⟨ch% numAnswer.exhibit.value - denAnswer.exhibit.value, by
      simp [Core.Pure, Phrase.admitted, numAnswer.exhibit.executable, denAnswer.exhibit.executable]⟩
  holds := by
    obtain ⟨progSafe, numDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff program numAnswer.target).mp numAnswer.denotation
    obtain ⟨_, denDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff refProgram denAnswer.target).mp denAnswer.denotation
    let diffScalar : RealScalar (ty :: context) :=
      ⟨ch% numAnswer.exhibit.value - denAnswer.exhibit.value, by
        simp [Core.Pure, Phrase.admitted, numAnswer.exhibit.executable, denAnswer.exhibit.executable]⟩
    let ratioWeight : Hom (Space.product (space ty) X) SFinite.weightSpace :=
      Hom.comp expPos (Hom.comp diffScalar.eval (Space.productMap (Hom.identity (space ty)) encode))
    refine ⟨_, ratioWeight, Core.Law.lawDenotation program progSafe, fun x => ?_, fun _ _ => rfl⟩
    have numSat := numAnswer.satisfaction x
    have denSat := denAnswer.satisfaction x
    rw [numDenotes] at numSat
    rw [denDenotes] at denSat
    change Space.Monad.Laws.embed grade (space ty)
        (Safe.Meaning.meaning program progSafe (encode x)) = _ at numSat
    change Space.Monad.Laws.embed grade (space ty)
        (Safe.Meaning.meaning program progSafe (encode x)) = _
    rw [numSat, show programLaw encode refProgram refSafe x =
        SFinite.weight (sectionWeight denAnswer.witness x) (baseRef x) from denSat,
      SFinite.weight_weight]
    apply congrArg (fun w => SFinite.weight w (baseRef x))
    apply Hom.ext
    intro value
    change Hom.apply numAnswer.witness (value, x) =
      ENNReal.mul (Hom.apply denAnswer.witness (value, x))
        (expPos (diffScalar.eval (value, encode x)))
    rw [← numAnswer.realization x value, ← denAnswer.realization x value]
    change expPos (numAnswer.exhibit.eval (value, encode x)) =
      ENNReal.mul (expPos (denAnswer.exhibit.eval (value, encode x)))
        (expPos (Safe.Meaning.meaning _ diffScalar.safe (value, encode x)))
    rw [Safe.Values.binary_apply .sub _ _ diffScalar.safe numAnswer.exhibit.safe
        denAnswer.exhibit.safe (value, encode x),
      ← expPos_add]
    apply congrArg expPos
    apply Subtype.ext
    show (numAnswer.exhibit.eval (value, encode x)).val =
      Dedekind.add (denAnswer.exhibit.eval (value, encode x)).val
        (Dedekind.sub (numAnswer.exhibit.eval (value, encode x)).val
          (denAnswer.exhibit.eval (value, encode x)).val)
    rw [Dedekind.add_comm, Dedekind.sub_add_cancel]

end LogRatio

end RePPL.Inference.Density.Log.Rules
