module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Constructs
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Space.Fold
public import RePPL.Ch.Surface.Derived.Index
public import RePPL.Ch.Carrier.Kernel.Rows
public import RePPL.Inference.Core.Answer
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.Density.Condition
public import RePPL.Inference.Exact.Blocks.Normalized
public import Probability.Inference.Exchangeability
public import Probability.Statistics.SimultaneousECDF
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Calibration

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.FirstOrder
open RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Kernel
open Probability Probability.Real Probability.Real.Construction.Dedekind
open Probability.Measure Probability.Measure.Real
open Probability.Measure.Exchangeable
open Probability.Inference
open Probability.Statistics.SimultaneousECDF

private theorem listSum_ones_finRange_eq_ofReal (n : Nat) :
    NNReal.additiveLaws.listSum ((List.finRange n).map fun _ => NNReal.one) =
      NNReal.ofReal (selection.ofRat (n : Rat)) := by
  have hlen : ∀ (k : Nat) (l : List (Fin n)), l.length = k →
      NNReal.additiveLaws.listSum (l.map fun _ => NNReal.one) =
        NNReal.ofReal (selection.ofRat (k : Rat)) := by
    intro k
    induction k with
    | zero =>
        intro l hl
        cases l with
        | nil =>
            apply Subtype.ext
            have h0 : le zero (selection.ofRat (0 : Rat)) := by
              rw [ofRat_zero]; exact le_refl zero
            change zero = NNReal.toReal (NNReal.ofReal (selection.ofRat (0 : Rat)))
            rw [NNReal.toReal_ofReal h0, ofRat_zero]
        | cons _ _ => cases hl
    | succ k ih =>
        intro l hl
        cases l with
        | nil => cases hl
        | cons _ tail =>
            simp only [List.length_cons] at hl
            have htail : tail.length = k := Nat.succ.inj hl
            change NNReal.add NNReal.one
              (NNReal.additiveLaws.listSum (tail.map fun _ => NNReal.one)) = _
            rw [ih tail htail]
            apply Subtype.ext
            have hk : le zero (selection.ofRat (k : Rat)) := by
              rw [← ofRat_zero]
              exact (ofRat_le_iff 0 (k : Rat)).mpr Rat.natCast_nonneg
            have hk1 : le zero (selection.ofRat (((k + 1 : Nat) : Rat))) := by
              rw [← ofRat_zero]
              exact (ofRat_le_iff 0 (((k + 1 : Nat) : Rat))).mpr Rat.natCast_nonneg
            change add one (NNReal.toReal (NNReal.ofReal (selection.ofRat (k : Rat)))) =
              NNReal.toReal (NNReal.ofReal (selection.ofRat (((k + 1 : Nat) : Rat))))
            rw [NNReal.toReal_ofReal hk, NNReal.toReal_ofReal hk1]
            have hrat : (((k + 1 : Nat) : Rat)) = (1 : Rat) + (k : Rat) := by
              rw [Rat.natCast_add, Rat.add_comm]
              rfl
            rw [hrat, ofRat_add, ofRat_one]
  exact hlen n (List.finRange n) List.length_finRange

/-- `Exchangeability.discreteUniform (L + 1)` coincides with
`SimultaneousECDF.uniformFin (L + 1)` on every measurable event. -/
@[trust_claim] theorem discreteUniform_eq_uniformFin (L : Nat) :
    discreteUniform (L + 1) = uniformFin (L + 1) := by
  refine Measure.ext_of_atoms (fun r : Fin (L + 1) => r.val) (fun _ _ h => Fin.ext h)
    (fun _ => Space.discrete_measurable _) (fun r => ?_)
  have hs : discreteUniform (L + 1) (fun other => other = r) =
      ENNReal.finite (NNReal.div NNReal.one
        (NNReal.additiveLaws.listSum ((List.finRange (L + 1)).map fun _ => NNReal.one))) :=
    discreteUniform_singleton L r
  have hu : uniformFin (L + 1) (Set.singleton r) = Measure.uniformWeight (L + 1) :=
    uniformFin_singleton (L + 1) r
  change discreteUniform (L + 1) (fun other => other = r) =
    uniformFin (L + 1) (Set.singleton r)
  rw [hs, hu, listSum_ones_finRange_eq_ofReal (L + 1)]
  rfl

/-- A probability-graded `GradedKernel.finProduct` over `Fin n` satisfies
`Pi.IsProduct` at every environment. -/
@[trust_claim] theorem finProduct_isProduct {carrier result : Type}
    {source : Space carrier} {target : Space result} :
    ∀ {n : Nat} (family : Fin n → GradedKernel source target .prob) (input : carrier),
      Measure.Pi.IsProduct ((GradedKernel.finProduct n family).kernel input)
        (fun i => (family i).kernel input)
  | 0, family, input => by
      intro keys _ sets _
      cases keys with
      | nil =>
          rw [GradedKernel.finProduct_zero_apply, Measure.Pi.cylinder_nil,
            Measure.dirac_apply_univ, Measure.Pi.massProduct]
          rfl
      | cons key _ => exact key.elim0
  | n + 1, family, input => by
      rw [GradedKernel.finProduct_succ_apply]
      have ih := finProduct_isProduct (fun i : Fin n => family i.succ) input
      have headProb : Measure.IsProbability ((family 0).kernel input) :=
        (family 0).probability rfl input
      have tailSFin : Measure.SFinite
          ((GradedKernel.finProduct n fun i : Fin n => family i.succ).kernel input) :=
        (GradedKernel.finProduct n fun i : Fin n => family i.succ).sfinite.measure input
      refine (Measure.Pi.IsProduct.cons ih ((family 0).kernel input) headProb tailSFin
        (GradedKernel.cons_measurable target n)).congr_laws ?_
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

/-- Project a rank-one tensor index function `Shape.Index [n] → α` to `Fin n → α`. -/
def unshapeRank1 {n : Nat} {α : Type} (table : Shape.Index [n] → α) : Fin n → α :=
  fun i => table (i, ())

/-- `unshapeRank1` is measurable between product spaces. -/
@[trust_claim] theorem unshapeRank1_measurable {n : Nat} {α : Type} (target : Space α) :
    MeasurableMap (Space.pi fun _ : Shape.Index [n] => target)
      (Space.pi fun _ : Fin n => target) (unshapeRank1 (n := n) (α := α)) :=
  Space.pi_measurable fun i =>
    Space.coordinate_measurable (fun _ : Shape.Index [n] => target) (i, ())

/-- Pushing a rank-one `GradedKernel.product [n]` along `unshapeRank1` recovers
`GradedKernel.finProduct n`. -/
@[trust_claim] theorem product_rank1_map_unshape {carrier result : Type}
    {source : Space carrier} {target : Space result} {grade : Grade}
    (n : Nat) (family : Shape.Index [n] → GradedKernel source target grade) (input : carrier) :
    ((GradedKernel.product [n] family).kernel input).map unshapeRank1
        (unshapeRank1_measurable target) =
      (GradedKernel.finProduct n fun i => family (i, ())).kernel input := by
  rw [GradedKernel.product_cons_apply]
  erw [Measure.map_comp]
  have hnil : ∀ i : Fin n,
      (GradedKernel.product [] fun u => family (i, u)).kernel input =
        ((family (i, ())).map (fun v (_ : Shape.Index []) => v)
          (Space.pi_measurable fun _ => MeasurableMap.identity target)).kernel input := fun i =>
    (GradedKernel.product_nil_apply _ input).trans
      (GradedKernel.map_kernel_apply _ _ _ input).symm
  rw [GradedKernel.finProduct_congr_at n _ _ input input hnil, GradedKernel.finProduct_map]
  erw [Measure.map_comp]
  have hid : (fun (f : Fin n → result) =>
      unshapeRank1 (fun idx : Shape.Index [n] =>
        (fun (g : Fin n → result) (i : Fin n) (_ : Shape.Index []) => g i) f idx.1 idx.2)) = id := by
    funext f i
    rfl
  exact (Measure.map_congr_function _ _ (MeasurableMap.identity _) hid).trans (Measure.map_id _)

/-- Pushing a constant rank-one probability `GradedKernel.product [n]` along
`unshapeRank1` yields `Exchangeable.power` of its fiber law. -/
@[trust_claim] theorem product_rank1_const_map_unshape_eq_power {carrier result : Type}
    {source : Space carrier} {target : Space result}
    (n : Nat) (single : GradedKernel source target .prob) (input : carrier) :
    ((GradedKernel.product [n] fun _ => single).kernel input).map unshapeRank1
        (unshapeRank1_measurable target) =
      power (single.kernel input) (single.sfinite.measure input) n := by
  rw [product_rank1_map_unshape, power_eq_finProduct]
  have hcongr : (GradedKernel.finProduct n fun _ : Fin n => single).kernel input =
      Kernel.finProduct n (fun _ : Fin n => single.kernel) (fun _ => single.sfinite) input := by
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [GradedKernel.finProduct_succ_apply, Kernel.finProduct_succ_apply]
        congr 1
        exact Measure.prod_congr_right _ _ _ ih
  rw [hcongr]
  exact Kernel.finProduct_congr_at n _ _ _ _ input () (fun _ => rfl)

/-- A pure real-valued `λCh` score function `s(z, x, γ)` used to rank a true draw
`z₀` against `L` candidate draws `z₁..z_L` given context `x` and parameters `γ`. -/
structure CalibrationScore (context : Ctx) (X Z : Ty) where
  value : Val (Z :: X :: context) (.real .all)
  pure : Syntax.Core.Pure value

/-- Evaluate a `CalibrationScore` at parameters `γ`, context `x`, and latent `z`. -/
noncomputable def CalibrationScore.eval {context : Ctx} {X Z : Ty}
    (score : CalibrationScore context X Z) (γ : Env Carrier.Base.base context)
    (x : X.denote Carrier.Base.base) (z : Z.denote Carrier.Base.base) : Carrier :=
  (score.value.eval Carrier.Base.base score.pure (z, (x, γ))).val

/-- Every pure `CalibrationScore` is jointly measurable in `(x, z)` at every
first-order parameter environment `γ`. -/
@[trust_claim] theorem CalibrationScore.measurable {context : Ctx} {X Z : Ty}
    (e : FirstOrderContext context) (xFO : Syntax.FirstOrder X) (zFO : Syntax.FirstOrder Z)
    (score : CalibrationScore context X Z) (γ : Env Carrier.Base.base context) :
    MeasurableMap (Space.product xFO.space zFO.space) borel
      (fun pair => score.eval γ pair.1 pair.2) := by
  let extCtx := FirstOrderContext.cons zFO (FirstOrderContext.cons xFO e)
  have hsafe : Safe score.value Measure.Set.univ := Safe.of_pure score.pure _
  have hread : (fun pair : X.denote Carrier.Base.base × Z.denote Carrier.Base.base =>
      score.eval γ pair.1 pair.2) =
      fun pair : X.denote Carrier.Base.base × Z.denote Carrier.Base.base =>
        (Ch.Meaning.Space.Comparison.toAtomic (Syntax.FirstOrder.real .all)
          (Ch.Meaning.Safe.Meaning.meaning score.value hsafe
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom extCtx
              (pair.2, (pair.1, γ))))).val := by
    funext pair
    exact congrArg Subtype.val
      (toAtomic_meaning_ofAtomic extCtx (.real .all) score.value score.pure hsafe
        (pair.2, (pair.1, γ))).symm
  rw [hread]
  have hvalMeas : MeasurableMap (Syntax.FirstOrder.real .all).space borel
      (fun r : Subtype (fun _ : Carrier => True) => r.val) :=
    fun {set} hset => (Space.comap_measurable_iff Subtype.val borel _).mpr ⟨set, hset, rfl⟩
  have hpairEnv : MeasurableMap (Space.product xFO.space zFO.space) extCtx.space
      (fun pair => (pair.2, (pair.1, γ))) :=
    Space.pair_measurable (Space.second_measurable xFO.space zFO.space)
      (Space.pair_measurable (Space.first_measurable xFO.space zFO.space)
        (MeasurableMap.constant _ e.space γ))
  intro region hregion
  exact MeasurableMap.comp hvalMeas
    (MeasurableMap.comp (Ch.Meaning.FirstOrder.Values.toAtomic_measurable (.real .all))
      (MeasurableMap.comp (Ch.Meaning.Safe.Meaning.meaning score.value hsafe).toMeasurable
        (MeasurableMap.comp (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironment_measurable extCtx)
          hpairEnv))) hregion

/-- Pure `λCh` strict lexicographic comparison on `(score, tieBreaker)` pairs:
`sLeft < sRight ∨ (sLeft = sRight ∧ uLeft < uRight)`, encoded without floating
equality using `ite (sLeft < sRight) true (ite (sRight < sLeft) false (uLeft < uRight))`. -/
def lexLtBool {context : Ctx}
    (sLeft : Val context (.real .all)) (uLeft : Val context (.real .unitInterval))
    (sRight : Val context (.real .all)) (uRight : Val context (.real .unitInterval)) :
    Val context .bool :=
  ch% if sLeft < sRight then true else if sRight < sLeft then false else uLeft < uRight

@[trust_claim] theorem lexLtBool_pure {context : Ctx}
    {sLeft : Val context (.real .all)} {uLeft : Val context (.real .unitInterval)}
    {sRight : Val context (.real .all)} {uRight : Val context (.real .unitInterval)}
    (hsL : Syntax.Core.Pure sLeft) (huL : Syntax.Core.Pure uLeft)
    (hsR : Syntax.Core.Pure sRight) (huR : Syntax.Core.Pure uRight) :
    Syntax.Core.Pure (lexLtBool sLeft uLeft sRight uRight) := by
  simp only [lexLtBool, Syntax.Core.Pure, Phrase.admitted, hsL, huL, hsR, huR, Bool.and_self]

/-- `lexLtBool` evaluates to `true` if and only if `Exchangeability.lexLt` holds. -/
@[trust_claim] theorem lexLtBool_eval_eq_true_iff {context : Ctx}
    (sLeft : Val context (.real .all)) (uLeft : Val context (.real .unitInterval))
    (sRight : Val context (.real .all)) (uRight : Val context (.real .unitInterval))
    (hsL : Syntax.Core.Pure sLeft) (huL : Syntax.Core.Pure uLeft)
    (hsR : Syntax.Core.Pure sRight) (huR : Syntax.Core.Pure uRight)
    (ρ : Env Carrier.Base.base context) :
    (lexLtBool sLeft uLeft sRight uRight).eval Carrier.Base.base
        (lexLtBool_pure hsL huL hsR huR) ρ = true ↔
      lexLt ((sLeft.eval Carrier.Base.base hsL ρ).val, uLeft.eval Carrier.Base.base huL ρ)
        ((sRight.eval Carrier.Base.base hsR ρ).val, uRight.eval Carrier.Base.base huR ρ) := by
  simp only [lexLtBool, phrase_eval, BinaryOp.eval, LiteralForm.denote]
  generalize (sLeft.eval Carrier.Base.base hsL ρ).val = a
  generalize (sRight.eval Carrier.Base.base hsR ρ).val = b
  generalize uLeft.eval Carrier.Base.base huL ρ = u
  generalize uRight.eval Carrier.Base.base huR ρ = v
  have hlt_iff : ∀ x y : Carrier, Carrier.Base.base.lt x y = true ↔ lt x y := fun x y => by
    classical
    change decide (lt x y) = true ↔ lt x y
    exact decide_eq_true_iff
  by_cases hab : lt a b
  · have h1 : Carrier.Base.base.lt a b = true := (hlt_iff a b).mpr hab
    rw [h1]
    simp [lexLt, hab]
  · have h1 : Carrier.Base.base.lt a b = false := by
      cases h : Carrier.Base.base.lt a b
      · rfl
      · exact False.elim (hab ((hlt_iff a b).mp h))
    rw [h1]
    by_cases hba : lt b a
    · have h2 : Carrier.Base.base.lt b a = true := (hlt_iff b a).mpr hba
      rw [h2]
      simp only [lexLt, hab, false_or]
      constructor
      · intro h; cases h
      · rintro ⟨heq, _⟩
        rw [heq] at hba
        exact False.elim (hba.2 (le_refl b))
    · have h2 : Carrier.Base.base.lt b a = false := by
        cases h : Carrier.Base.base.lt b a
        · rfl
        · exact False.elim (hba ((hlt_iff b a).mp h))
      rw [h2]
      have heq : a = b := by
        rcases le_total a b with hle | hge
        · by_cases eq : a = b
          · exact eq
          · exact False.elim (hab ⟨hle, fun rev => eq (le_antisymm hle rev)⟩)
        · by_cases eq : b = a
          · exact eq.symm
          · exact False.elim (hba ⟨hge, fun rev => eq (le_antisymm hge rev)⟩)
      simp only [lexLt, heq, lt_irrefl, false_or, true_and]
      exact hlt_iff u.val v.val

/-- The zero rank literal `(0 : Fin (L + 1), ())` in `λCh`. -/
def zeroRankIndex {context : Ctx} (L : Nat) : Val context (.index [L + 1]) :=
  ch% (show Fin (L + 1) from ⟨0, Nat.succ_pos L⟩ : Fin [L + 1])

/-- The unit increment index literal `(1 : Fin 2, ())` in `λCh`. -/
def oneStepIndex {context : Ctx} : Val context (.index [2]) :=
  ch% (show Fin 2 from ⟨1, by decide⟩ : Fin [2])

/-- Increment a rank index in `Fin (L + 1)` by `1` when `hit` is `true`. -/
def incrementRank {context : Ctx} {L : Nat}
    (hit : Val context .bool) (acc : Val context (.index [L + 1])) :
    Val context (.index [L + 1]) := ch% if hit then clamp (acc + oneStepIndex) else acc

@[trust_claim] theorem incrementRank_pure {context : Ctx} {L : Nat}
    {hit : Val context .bool} {acc : Val context (.index [L + 1])}
    (hhit : Syntax.Core.Pure hit) (hacc : Syntax.Core.Pure acc) :
    Syntax.Core.Pure (incrementRank hit acc) := by
  have hclamp : Syntax.Core.Pure (Val.clampIndex (.indexArith .add acc (oneStepIndex (context := context)))) :=
    Val.clampIndex_pure (Bool.and_eq_true_iff.mpr ⟨hacc, rfl⟩)
  simp only [incrementRank, Syntax.Core.Pure, Phrase.admitted, hhit, hclamp, hacc, Bool.and_self]

/-- Count `true` entries in a rank-one Boolean tensor `hits : Bool^[L]` into
`Fin (L + 1)` using `Code.foldM` over `positions [L]` (lowering to `church.shape_chain`
with no data arena). -/
def countHitsCode {context : Ctx} (L : Nat) (hits : Val context (.tensor [L] .bool)) :
    Code context .prob (.index [L + 1]) :=
  ch% do
    let mut rank ← pure (zeroRankIndex L)
    for lane in range L do
      rank := incrementRank hits[lane] rank
    return rank

private theorem countHitsStep_pure {context : Ctx} (L : Nat) :
    Syntax.Core.Pure (incrementRank (L := L)
      (.tensorIndex
        ((Val.var (context := .tensor [L] .bool :: context) .head).rename
          (Renaming.skip (.index [L]) (Renaming.weaken (.index [L + 1]))))
        (.var .head))
      (.var (.tail .head))) :=
  incrementRank_pure
    (by simp [Syntax.Core.Pure, Phrase.admitted, Phrase.admitted_rename, total_reads])
    (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])

private theorem rest_ret_foldl {parameter state : QuasiBorel.Space Ch.Meaning.Space.Types.randomSource}
    {element : Ty}
    (stepFn : QuasiBorel.Hom (QuasiBorel.Space.product (Ch.Meaning.Space.Types.space element)
      (QuasiBorel.Space.product state parameter)) state)
    (point : parameter.Carrier) :
    ∀ (values : List (Ch.Meaning.Space.Types.space element).Carrier) (current : state.Carrier),
      (values.foldr
          (fun head tail =>
            Ch.Meaning.Space.Fold.cons .prob
              (QuasiBorel.Hom.comp (Ch.Meaning.Space.Monad.Laws.unit .prob state) stepFn)
              (head, (tail, point)))
          (Ch.Meaning.Space.Fold.done .prob point)) current =
        Ch.Meaning.Space.Monad.Laws.unit .prob state
          (values.foldl (fun acc head => stepFn (head, (acc, point))) current)
  | [], current => rfl
  | head :: tail, current => by
      rw [List.foldr_cons, Ch.Meaning.Space.Fold.cons_apply, QuasiBorel.Hom.comp_apply,
        Ch.Meaning.Space.Monad.Laws.pure_bind, List.foldl_cons]
      exact rest_ret_foldl stepFn point tail (stepFn (head, (current, point)))

private theorem decode_positions_meaning {context : Ctx} (shape : Shape)
    (safe : Safe (Phrase.nullary (context := context) (.positions shape)) Measure.Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    Ch.Meaning.FirstOrder.List.decode (element := .index shape)
        (Ch.Meaning.Safe.Meaning.meaning (.nullary (.positions shape)) safe input) =
      Shape.enumerate shape := by
  rw [Ch.Meaning.Safe.Rules.nullary_apply (.positions shape) safe input]
  exact Ch.Meaning.FirstOrder.List.decode_encode (element := .index shape) (Shape.enumerate shape)

/-- First-order safety of a pure `Code.foldM` over `positions shape`. -/
@[trust_claim] theorem firstOrder_foldM_ret_positions {context : Ctx} {state : Ty}
    (e : FirstOrderContext context) (stateFO : Syntax.FirstOrder state) (shape : Shape)
    (init : Val context state) (stepVal : Val (.index shape :: state :: context) state)
    (initPure : Syntax.Core.Pure init) (stepPure : Syntax.Core.Pure stepVal) :
    FirstOrderInterpretation e stateFO
      (.foldM (.ret init) (.ret stepVal) (.nullary (.positions shape))) :=
  ⟨Safe.foldM (Safe.ret (Safe.of_pure initPure _))
    (Safe.ret (Safe.of_pure stepPure _))
    (Safe.of_pure (by rfl) _)⟩

/-- A deterministic `Code.foldM` with pure `ret` initial and step over
`positions shape` denotes the Dirac law at the left fold over `Shape.enumerate shape`. -/
@[trust_claim] theorem kernel_foldM_ret_positions {context : Ctx} {state : Ty}
    (e : FirstOrderContext context) (stateFO : Syntax.FirstOrder state) (shape : Shape)
    (init : Val context state) (stepVal : Val (.index shape :: state :: context) state)
    (initPure : Syntax.Core.Pure init) (stepPure : Syntax.Core.Pure stepVal)
    (i : FirstOrderInterpretation e stateFO
      (.foldM (.ret init) (.ret stepVal) (.nullary (.positions shape))))
    (ρ : Env Carrier.Base.base context) :
    i.kernel ρ =
      Measure.dirac stateFO.space
        ((Shape.enumerate shape).foldl
          (fun acc idx => stepVal.eval Carrier.Base.base stepPure (idx, (acc, ρ)))
          (init.eval Carrier.Base.base initPure ρ)) := by
  let envIn := Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e ρ
  have initSafe : Safe init Measure.Set.univ := Safe.of_pure initPure _
  have stepSafe : Safe stepVal Measure.Set.univ := Safe.of_pure stepPure _
  have rowsSafe : Safe (Phrase.nullary (context := context) (.positions shape)) Measure.Set.univ :=
    Safe.of_pure (by rfl) _
  have hfold : Ch.Meaning.Safe.Meaning.meaning
        (.foldM (.ret init) (.ret stepVal) (.nullary (.positions shape))) i.safe envIn =
      Ch.Meaning.Space.Monad.Laws.unit .prob (Ch.Meaning.Space.Types.space state)
        ((Shape.enumerate shape).foldl
          (fun acc idx =>
            Ch.Meaning.Safe.Meaning.meaning stepVal stepSafe (idx, (acc, envIn)))
          (Ch.Meaning.Safe.Meaning.meaning init initSafe envIn)) := by
    let pt : (Safe.Region.space (Measure.Set.univ : Safe.Region context)).Carrier :=
      Safe.Region.everywhere context envIn
    refine (Ch.Meaning.Safe.Meaning.meaning_apply _ i.safe envIn).trans ?_
    refine (Safe.foldMOn_apply _ _ _ i.safe pt).trans ?_
    rw [Ch.Meaning.Space.Fold.foldM_apply]
    have hinit : Safe.meaningOn (.ret init) Measure.Set.univ i.safe.foldM_initial pt =
        Ch.Meaning.Space.Monad.Laws.unit .prob (Ch.Meaning.Space.Types.space state)
          (Ch.Meaning.Safe.Meaning.meaning init initSafe envIn) :=
      (Ch.Meaning.Safe.Meaning.meaning_apply (.ret init) i.safe.foldM_initial envIn).symm.trans
        (Ch.Meaning.Safe.Rules.ret_everywhere_of init i.safe.foldM_initial initSafe envIn)
    have hrows : Safe.meaningOn (.nullary (.positions shape)) Measure.Set.univ
        i.safe.foldM_rows pt =
        Ch.Meaning.Safe.Meaning.meaning (.nullary (.positions shape)) rowsSafe envIn :=
      (Ch.Meaning.Safe.Meaning.meaning_apply (.nullary (.positions shape)) i.safe.foldM_rows envIn).symm
    let stepRegSafe : Safe stepVal ((Safe.Region.extend (Measure.Set.univ : Safe.Region context) state).extend (.index shape)) :=
      Safe.safe_restrict stepVal (fun _ _ => trivial) stepSafe
    let stepHom : QuasiBorel.Hom
        (QuasiBorel.Space.product (Ch.Meaning.Space.Types.space (.index shape))
          (QuasiBorel.Space.product (Ch.Meaning.Space.Types.space state)
            (Safe.Region.space (Measure.Set.univ : Safe.Region context))))
        (Ch.Meaning.Space.Types.space state) :=
      QuasiBorel.Hom.comp (Safe.meaningOn stepVal _ stepRegSafe)
        (Safe.Region.foldMap (Measure.Set.univ : Safe.Region context) state (.index shape))
    have hstepEq :
        QuasiBorel.Hom.comp
          (Safe.meaningOn (.ret stepVal) _ i.safe.foldM_step)
          (Safe.Region.foldMap (Measure.Set.univ : Safe.Region context) state (.index shape)) =
        QuasiBorel.Hom.comp (Ch.Meaning.Space.Monad.Laws.unit .prob (Ch.Meaning.Space.Types.space state))
          stepHom := by
      apply QuasiBorel.Hom.ext
      rintro ⟨idx, ⟨acc, ⟨envPt, hmem⟩⟩⟩
      change Safe.meaningOn (.ret stepVal) _ i.safe.foldM_step ⟨(idx, (acc, envPt)), trivial⟩ =
        Ch.Meaning.Space.Monad.Laws.unit .prob (Ch.Meaning.Space.Types.space state)
          (Safe.meaningOn stepVal _ stepRegSafe ⟨(idx, (acc, envPt)), trivial⟩)
      have h1 := Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning (.ret stepVal)
        (Safe.ret stepSafe) i.safe.foldM_step ⟨(idx, (acc, envPt)), trivial⟩
      have h2 := Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning stepVal
        stepSafe stepRegSafe ⟨(idx, (acc, envPt)), trivial⟩
      rw [h1, h2]
      exact Ch.Meaning.Safe.Rules.ret_everywhere_of stepVal (Safe.ret stepSafe) stepSafe
        (idx, (acc, envPt))
    rw [hinit, hrows, hstepEq, Ch.Meaning.Space.Monad.Laws.pure_bind,
      Ch.Meaning.Space.Fold.rest_apply, decode_positions_meaning shape rowsSafe envIn]
    refine (rest_ret_foldl stepHom pt (Shape.enumerate shape)
      (Ch.Meaning.Safe.Meaning.meaning init initSafe envIn)).trans ?_
    apply congrArg (Ch.Meaning.Space.Monad.Laws.unit .prob (Ch.Meaning.Space.Types.space state))
    have hfoldEq : ∀ (xs : List (Shape.Index shape)) (a : (Ch.Meaning.Space.Types.space state).Carrier),
        xs.foldl (fun acc idx => stepHom (idx, (acc, pt))) a =
          xs.foldl (fun acc idx => Ch.Meaning.Safe.Meaning.meaning stepVal stepSafe (idx, (acc, envIn))) a := by
      intro xs
      induction xs with
      | nil => intro a; rfl
      | cons idx tail ih =>
          intro a
          simp only [List.foldl_cons]
          have hstepPt : stepHom (idx, (a, pt)) =
              Ch.Meaning.Safe.Meaning.meaning stepVal stepSafe (idx, (a, envIn)) :=
            Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning stepVal stepSafe stepRegSafe
              ⟨(idx, (a, envIn)), trivial⟩
          rw [hstepPt]
          exact ih _
    exact hfoldEq (Shape.enumerate shape) _
  rw [FirstOrderInterpretation.kernel_apply, Ch.Meaning.FirstOrder.Values.lawMeasure_eq, hfold,
    Ch.Meaning.Space.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.map_dirac]
  apply congrArg (Measure.dirac stateFO.space)
  have hacc : ∀ (xs : List (Shape.Index shape)) (a : (Ch.Meaning.Space.Types.space state).Carrier),
      Ch.Meaning.Space.Comparison.toAtomic stateFO
        (xs.foldl (fun acc idx =>
          Ch.Meaning.Safe.Meaning.meaning stepVal stepSafe (idx, (acc, envIn))) a) =
      xs.foldl (fun acc idx => stepVal.eval Carrier.Base.base stepPure (idx, (acc, ρ)))
        (Ch.Meaning.Space.Comparison.toAtomic stateFO a) := by
    intro xs
    induction xs with
    | nil => intro a; rfl
    | cons idx tail ih =>
        intro a
        simp only [List.foldl_cons]
        rw [ih]
        congr 1
        let stepCtx := FirstOrderContext.cons (.index shape) (FirstOrderContext.cons stateFO e)
        have hstepAtomic := toAtomic_meaning_ofAtomic stepCtx stateFO stepVal stepPure stepSafe
          (idx, (Ch.Meaning.Space.Comparison.toAtomic stateFO a, ρ))
        have hof : Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom stepCtx
            (idx, (Ch.Meaning.Space.Comparison.toAtomic stateFO a, ρ)) =
            (idx, (a, envIn)) := by
          change (idx, (Ch.Meaning.Space.Comparison.ofAtomic stateFO
            (Ch.Meaning.Space.Comparison.toAtomic stateFO a), envIn)) = (idx, (a, envIn))
          rw [Ch.Meaning.Space.Comparison.ofAtomic_toAtomic]
        rw [hof] at hstepAtomic
        exact hstepAtomic
  rw [hacc (Shape.enumerate shape) (Ch.Meaning.Safe.Meaning.meaning init initSafe envIn),
    toAtomic_meaning_ofAtomic e stateFO init initPure initSafe ρ]

private theorem enumerate_rank1 (L : Nat) :
    Shape.enumerate [L] = (List.finRange L).map fun j => (j, ()) := by
  have hflat : ∀ (xs : List (Fin L)),
      xs.flatMap (fun coordinate => [(coordinate, ())]) = xs.map (fun j => (j, ())) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons head tail ih =>
        simp only [List.flatMap_cons, List.map_cons, List.singleton_append, ih]
  simpa only [Shape.enumerate, List.map_singleton] using hflat (List.finRange L)

private theorem foldl_increment_val {L : Nat} (hits : Shape.Index [L] → Bool) :
    ∀ (xs : List (Fin L)) (acc : Shape.Index [L + 1]),
      acc.1.val + xs.length ≤ L →
      (xs.foldl (fun (a : Shape.Index [L + 1]) (j : Fin L) =>
        if hits (j, ()) = true then
          Checked.clamp (IndexArith.add.eval a ((⟨1, by decide⟩ : Fin 2), ()))
        else a) acc).1.val =
      acc.1.val + (xs.filter fun j => hits (j, ())).length
  | [], acc, _ => by simp
  | j :: rest, acc, hbound => by
      simp only [List.foldl_cons, List.filter_cons, List.length_cons] at hbound ⊢
      cases h : hits (j, ()) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact foldl_increment_val hits rest acc (by omega)
      | true =>
          simp only [↓reduceIte, List.length_cons]
          have hlt : acc.1.val + 1 < L + 1 := by omega
          have hadd : Checked.clamp (IndexArith.add.eval acc ((⟨1, by decide⟩ : Fin 2), ())) =
              (⟨acc.1.val + 1, hlt⟩, ()) := by
            rw [IndexArith.add_inside acc ((⟨1, by decide⟩ : Fin 2), ()) hlt]
            rfl
          rw [hadd]
          have ih := foldl_increment_val hits rest (⟨acc.1.val + 1, hlt⟩, ()) (by dsimp only; omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem filter_finRange_succ_eq_tail {L : Nat} (p : Fin (L + 1) → Bool)
    (hp0 : p 0 = false) :
    ((List.finRange (L + 1)).filter p).length =
      ((List.finRange L).filter fun j => p j.succ).length := by
  rw [List.finRange_succ, List.filter_cons, hp0]
  simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map, List.length_map]
  rfl

private theorem lexRank_eq_countHits {α : Type} {L : Nat} (s : α → Carrier)
    (z₀ : α) (u₀ : UnitInterval) (rest : Fin L → α × UnitInterval)
    (hits : Shape.Index [L] → Bool)
    (hhits : ∀ j : Fin L, hits (j, ()) = true ↔
      lexLt (s (rest j).1, (rest j).2) (s z₀, u₀)) :
    ((Shape.enumerate [L]).foldl (fun (a : Shape.Index [L + 1]) (idx : Shape.Index [L]) =>
      if hits idx = true then
        Checked.clamp (IndexArith.add.eval a ((⟨1, by decide⟩ : Fin 2), ()))
      else a) (⟨0, Nat.succ_pos L⟩, ())) =
      (lexRank s (Fin.cases (z₀, u₀) rest), ()) := by
  classical
  have hfold : (Shape.enumerate [L]).foldl
      (fun (a : Shape.Index [L + 1]) (idx : Shape.Index [L]) =>
        if hits idx = true then
          Checked.clamp (IndexArith.add.eval a ((⟨1, by decide⟩ : Fin 2), ()))
        else a) (⟨0, Nat.succ_pos L⟩, ()) =
      (List.finRange L).foldl
        (fun (a : Shape.Index [L + 1]) (j : Fin L) =>
          if hits (j, ()) = true then
            Checked.clamp (IndexArith.add.eval a ((⟨1, by decide⟩ : Fin 2), ()))
          else a) (⟨0, Nat.succ_pos L⟩, ()) := by
    rw [enumerate_rank1, List.foldl_map]
  apply Prod.ext
  · apply Fin.ext
    rw [hfold, foldl_increment_val hits (List.finRange L) (⟨0, Nat.succ_pos L⟩, ())
      (by simp [List.length_finRange]), Nat.zero_add]
    change ((List.finRange L).filter fun j => hits (j, ())).length =
      lexRankNat s (Fin.cases (z₀, u₀) rest) 0
    unfold lexRankNat
    rw [filter_finRange_succ_eq_tail _ (decide_eq_false (lexLt_irrefl _))]
    congr 1
    apply List.filter_congr
    intro j _
    change hits (j, ()) =
      decide (lexLt (s (rest j).1, (rest j).2) (s z₀, u₀))
    by_cases h : lexLt (s (rest j).1, (rest j).2) (s z₀, u₀)
    · rw [decide_eq_true h, (hhits j).mpr h]
    · rw [decide_eq_false h]
      cases hb : hits (j, ())
      · rfl
      · exact False.elim (h ((hhits j).mp hb))
  · rfl

/-- Substitution placing `x = snd zx` at the head of `X :: context` inside the
per-candidate lane context `.unit :: 𝕀 :: (Z × X) :: context`. -/
def candidateSub {context : Ctx} {Z X : Ty} :
    Substitution (X :: context) (.unit :: .real .unitInterval :: .product Z X :: context) :=
  Assignment.substitution (.cons (.snd (.var (.tail (.tail .head))))
    (.base (Substitution.ofRenaming (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _))))))

@[trust_claim] theorem candidateSub_pure {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (X :: context) ty),
      Syntax.Core.Pure (candidateSub (context := context) (Z := Z) (X := X) v)
  | _, .head => by
      simp [candidateSub, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total, xFO.total,
        (Syntax.FirstOrder.product zFO xFO).total]
  | _, .tail v => by
      simp [candidateSub, Assignment.substitution, Assignment.get,
        Syntax.Core.Pure, Phrase.admitted, Substitution.ofRenaming, (FirstOrderContext.lookup e v).total]

@[trust_claim] theorem candidateSub_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (X :: context) ty),
      Safe (candidateSub (context := context) (Z := Z) (X := X) v) Measure.Set.univ :=
  fun v => Safe.of_pure (candidateSub_pure e zFO xFO v) _

def scoreInputs {context : Ctx} {Z X : Ty} :
    Assignment (.real .unitInterval :: Z :: .unit :: .real .unitInterval :: .product Z X :: context)
      (X :: context) :=
  .cons (ch% sample, truthTie, lane, draw, drawTie ⊢ sample.2)
    (.base (Substitution.ofRenaming
      (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _)))))))

/-- Substitution evaluating `score : Val (Z :: X :: context) (.real .all)` on a
candidate `z` inside context `𝕀 :: Z :: .unit :: 𝕀 :: (Z × X) :: context`. -/
def candScoreSub {context : Ctx} {Z X : Ty} :
    Substitution (Z :: X :: context)
      (.real .unitInterval :: Z :: .unit :: .real .unitInterval :: .product Z X :: context) :=
  Assignment.substitution (.cons (.var (.tail .head)) scoreInputs)

@[trust_claim] theorem candScoreSub_pure {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (Z :: X :: context) ty),
      Syntax.Core.Pure (candScoreSub (context := context) (Z := Z) (X := X) v)
  | _, .head => by
      simp [candScoreSub, scoreInputs, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total]
  | _, .tail .head => by
      simp [candScoreSub, scoreInputs, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total, xFO.total,
        (Syntax.FirstOrder.product zFO xFO).total]
  | _, .tail (.tail v) => by
      simp [candScoreSub, scoreInputs, Assignment.substitution, Assignment.get,
        Syntax.Core.Pure, Phrase.admitted, Substitution.ofRenaming, (FirstOrderContext.lookup e v).total]

/-- Substitution evaluating `score : Val (Z :: X :: context) (.real .all)` on the
true draw `z₀ = fst zx` inside context `𝕀 :: Z :: .unit :: 𝕀 :: (Z × X) :: context`. -/
def truthScoreSub {context : Ctx} {Z X : Ty} :
    Substitution (Z :: X :: context)
      (.real .unitInterval :: Z :: .unit :: .real .unitInterval :: .product Z X :: context) :=
  let truth : Val (.real .unitInterval :: Z :: .unit :: .real .unitInterval :: .product Z X :: context) Z :=
    ch% sample, truthTie, lane, draw, drawTie ⊢ sample.1
  Assignment.substitution (.cons truth scoreInputs)

@[trust_claim] theorem truthScoreSub_pure {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    ∀ {ty : Ty} (v : Var (Z :: X :: context) ty),
      Syntax.Core.Pure (truthScoreSub (context := context) (Z := Z) (X := X) v)
  | _, .head => by
      simp [truthScoreSub, scoreInputs, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total, xFO.total,
        (Syntax.FirstOrder.product zFO xFO).total]
  | _, .tail .head => by
      simp [truthScoreSub, scoreInputs, Assignment.substitution, Syntax.Core.Pure,
        Phrase.admitted, zFO.total, xFO.total,
        (Syntax.FirstOrder.product zFO xFO).total]
  | _, .tail (.tail v) => by
      simp [truthScoreSub, scoreInputs, Assignment.substitution, Assignment.get,
        Syntax.Core.Pure, Phrase.admitted, Substitution.ofRenaming, (FirstOrderContext.lookup e v).total]

/-- Executable single-draw lexicographic rank program (`Γ ⊢ Prob (Fin [L + 1])`):
draws `(z₀, x) ← joint`, draws a tie-breaker `u₀ ← Uniform`, draws `L` i.i.d.
candidates `(z_j, u_j) ← candidate(x) ⊗ Uniform` via `vmap`, compares each
candidate against `(z₀, u₀)` under `score`, and counts the strict beats in
`Fin (L + 1)` via `foldM` over `positions [L]`. -/
def pivotalSingleDraw {context : Ctx} {Z X : Ty} (L : Nat)
    (joint : Code context .prob (.product Z X))
    (candidate : Code (X :: context) .prob Z)
    (score : CalibrationScore context X Z) :
    Code context .prob (.index [L + 1]) :=
  let evaluate := score.value
  ch% do
    let sample ← joint
    let truthTie ← Uniform
    let hits ← vmap ⟨(lane : Fin [L]) ↦ ()⟩ fun _ => do
      let draw ← candidate sample.2
      let drawTie ← Uniform
      return lexLtBool (evaluate sample.2 draw) drawTie (evaluate sample.2 sample.1) truthTie
    countHitsCode L hits

/-- Executable `replicates`-trial rank experiment (`Γ ⊢ Prob ((Fin [L + 1])^[replicates])`)
obtained by lifting `pivotalSingleDraw` across `replicates` independent lanes via `vmap`. -/
def pivotalReplicates {context : Ctx} {Z X : Ty} (L replicates : Nat)
    (joint : Code context .prob (.product Z X))
    (candidate : Code (X :: context) .prob Z)
    (score : CalibrationScore context X Z) :
    Code context .prob (.tensor [replicates] (.index [L + 1])) :=
  let rank := pivotalSingleDraw L joint candidate score
  ch% vmap ⟨(lane : Fin [replicates]) ↦ ()⟩ fun _ => rank

private theorem subst_pure {Γ Δ : Ctx} {τ : Ty} {v : Val Γ τ} (hv : Syntax.Core.Pure v)
    (sub : Substitution Γ Δ) (hsub : ∀ {ty : Ty} (w : Var Γ ty), Syntax.Core.Pure (sub w)) :
    Syntax.Core.Pure (v.subst sub) :=
  Phrase.admitted_subst v (fun w _ => hsub w) hv

/-- Safety of `pivotalSingleDraw` from first-order safety of `joint` and `candidate`. -/
@[trust_claim] theorem pivotalSingleDraw_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L : Nat)
    {joint : Code context .prob (.product Z X)}
    {candidate : Code (X :: context) .prob Z}
    (score : CalibrationScore context X Z)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate) :
    FirstOrderInterpretation e (.index [L + 1]) (pivotalSingleDraw L joint candidate score) := by
  let eZX := FirstOrderContext.cons (Syntax.FirstOrder.product zFO xFO) e
  let eU0 := FirstOrderContext.cons (Syntax.FirstOrder.real .unitInterval) eZX
  let eLane := FirstOrderContext.cons Syntax.FirstOrder.unit eU0
  let eHits := FirstOrderContext.cons (Syntax.FirstOrder.tensor [L] .bool) eU0
  have hCandSub : FirstOrderInterpretation eLane zFO (candidate.subst candidateSub) :=
    candSafe.subst eLane candidateSub (candidateSub_safe e zFO xFO)
  have hCmpPure : Syntax.Core.Pure (lexLtBool
      (score.value.subst candScoreSub)
      (.var .head)
      (score.value.subst truthScoreSub)
      (.var (.tail (.tail (.tail .head))))) :=
    lexLtBool_pure (subst_pure score.pure candScoreSub (candScoreSub_pure e zFO xFO))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])
      (subst_pure score.pure truthScoreSub (truthScoreSub_pure e zFO xFO))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])
  have hLaneBody : FirstOrderInterpretation eLane .bool
      (.bind (candidate.subst candidateSub)
        (.bind Uniform
          (.ret (lexLtBool
            (score.value.subst candScoreSub)
            (.var .head)
            (score.value.subst truthScoreSub)
            (.var (.tail (.tail (.tail .head)))))))) :=
    hCandSub.bind
      ((FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind
        (FirstOrderInterpretation.ret hCmpPure))
  have hVmap : FirstOrderInterpretation eU0 (.tensor [L] .bool)
      (.vmap
        (.tabulate (.unit : Val (.index [L] :: .real .unitInterval :: .product Z X :: context) .unit))
        (.bind (candidate.subst candidateSub)
          (.bind Uniform
            (.ret (lexLtBool
              (score.value.subst candScoreSub)
              (.var .head)
              (score.value.subst truthScoreSub)
              (.var (.tail (.tail (.tail .head))))))))) :=
    FirstOrderInterpretation.vmap .unit (by simp [Syntax.Core.Pure, Phrase.admitted]) hLaneBody
  have hCount : FirstOrderInterpretation eHits (.index [L + 1]) (countHitsCode L (.var .head)) :=
    firstOrder_foldM_ret_positions eHits (.index [L + 1]) [L]
      (zeroRankIndex L) _ (by simp [zeroRankIndex, Syntax.Core.Pure, Phrase.admitted])
      (countHitsStep_pure L)
  exact jointSafe.bind
    ((FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind (hVmap.bind hCount))

/-- Safety of `pivotalReplicates` from first-order safety of `joint` and `candidate`. -/
@[trust_claim] theorem pivotalReplicates_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat)
    {joint : Code context .prob (.product Z X)}
    {candidate : Code (X :: context) .prob Z}
    (score : CalibrationScore context X Z)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate) :
    FirstOrderInterpretation e (.tensor [replicates] (.index [L + 1]))
      (pivotalReplicates L replicates joint candidate score) := by
  have hSingle := pivotalSingleDraw_safe e zFO xFO L score jointSafe candSafe
  exact FirstOrderInterpretation.vmap .unit (by simp [Syntax.Core.Pure, Phrase.admitted])
    (hSingle.rename (Renaming.weaken .unit) (.cons .unit e))

/-- Measurability of `Prod.fst : Shape.Index [L + 1] → Fin (L + 1)`. -/
@[trust_claim] theorem rankIndexFst_measurable (L : Nat) :
    MeasurableMap (Syntax.FirstOrder.index [L + 1]).space (Space.discrete (Fin (L + 1)))
      (Prod.fst : Shape.Index [L + 1] → Fin (L + 1)) :=
  fun {_} _ => Space.discrete_measurable _

/-- Exact unconditional semantics of `pivotalSingleDraw`: at every parameter `ρ`,
the kernel of `pivotalSingleDraw` pushed along `Prod.fst : Shape.Index [L + 1] → Fin (L + 1)`
equals `Exchangeability.jointDrawRankMeasure` of the joint and candidate kernels. -/
@[trust_claim] theorem pivotalSingleDraw_kernel_map_fst {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L : Nat)
    {joint : Code context .prob (.product Z X)}
    {candidate : Code (X :: context) .prob Z}
    (score : CalibrationScore context X Z)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (ρ : Env Carrier.Base.base context) :
    ((pivotalSingleDraw_safe e zFO xFO L score jointSafe candSafe).kernel ρ).map
        (Prod.fst : Shape.Index [L + 1] → Fin (L + 1)) (rankIndexFst_measurable L) =
      jointDrawRankMeasure
        (jointSafe.kernel ρ)
        (candSafe.kernel.precomp (fun x => (x, ρ))
          (Space.pair_measurable (MeasurableMap.identity xFO.space)
            (MeasurableMap.constant xFO.space e.space ρ)))
        (fun x => candSafe.kernel_isProbability (x, ρ))
        (score.measurable e xFO zFO ρ)
        L := by
  let eZX := FirstOrderContext.cons (Syntax.FirstOrder.product zFO xFO) e
  let eU0 := FirstOrderContext.cons (Syntax.FirstOrder.real .unitInterval) eZX
  let eLane := FirstOrderContext.cons Syntax.FirstOrder.unit eU0
  let eHits := FirstOrderContext.cons (Syntax.FirstOrder.tensor [L] .bool) eU0
  let propKern : Kernel xFO.space zFO.space :=
    candSafe.kernel.precomp (fun x => (x, ρ))
      (Space.pair_measurable (MeasurableMap.identity xFO.space)
        (MeasurableMap.constant xFO.space e.space ρ))
  let hProp : ∀ x, Measure.IsProbability (propKern x) :=
    fun x => candSafe.kernel_isProbability (x, ρ)
  have sMeas : MeasurableMap (Space.product xFO.space zFO.space) borel
      (fun pair => score.eval ρ pair.1 pair.2) :=
    score.measurable e xFO zFO ρ
  let restFam : Fin L → Kernel xFO.space (Space.product zFO.space unitBorel) :=
    fun _ => augmentUniformKernel propKern hProp
  let restSFin : ∀ j, Kernel.IsSFinite (restFam j) :=
    fun _ => Kernel.IsSFinite.ofMarkov (augmentUniformKernel_markov propKern hProp)
  let restProd : Kernel xFO.space (Space.pi fun _ : Fin L => Space.product zFO.space unitBorel) :=
    Kernel.finProduct L restFam restSFin
  have hCmpPure : Syntax.Core.Pure (lexLtBool
      (score.value.subst candScoreSub)
      (.var .head)
      (score.value.subst truthScoreSub)
      (.var (.tail (.tail (.tail .head))))) :=
    lexLtBool_pure (subst_pure score.pure candScoreSub (candScoreSub_pure e zFO xFO))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])
      (subst_pure score.pure truthScoreSub (truthScoreSub_pure e zFO xFO))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])
  let cmpCode : Code (.unit :: .real .unitInterval :: .product Z X :: context) .prob .bool :=
    .bind (candidate.subst candidateSub)
      (.bind Uniform
        (.ret (lexLtBool
          (score.value.subst candScoreSub)
          (.var .head)
          (score.value.subst truthScoreSub)
          (.var (.tail (.tail (.tail .head)))))))
  have hCandSub : FirstOrderInterpretation eLane zFO (candidate.subst candidateSub) :=
    candSafe.subst eLane candidateSub (candidateSub_safe e zFO xFO)
  have hLaneBody : FirstOrderInterpretation eLane .bool cmpCode :=
    hCandSub.bind
      ((FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind
        (FirstOrderInterpretation.ret hCmpPure))
  have hTabUnitPure : Syntax.Core.Pure
      (Val.tabulate (.unit : Val (.index [L] :: .real .unitInterval :: .product Z X :: context) .unit)) := by
    simp [Syntax.Core.Pure, Phrase.admitted]
  have hVmap : FirstOrderInterpretation eU0 (.tensor [L] .bool)
      (.vmap
        (.tabulate (.unit : Val (.index [L] :: .real .unitInterval :: .product Z X :: context) .unit))
        cmpCode) :=
    FirstOrderInterpretation.vmap .unit hTabUnitPure hLaneBody
  have hZeroPure : Syntax.Core.Pure (zeroRankIndex (context := .tensor [L] .bool :: .real .unitInterval :: .product Z X :: context) L) := by
    simp [zeroRankIndex, Syntax.Core.Pure, Phrase.admitted]
  have hCount : FirstOrderInterpretation eHits (.index [L + 1]) (countHitsCode L (.var .head)) :=
    firstOrder_foldM_ret_positions eHits (.index [L + 1]) [L]
      (zeroRankIndex L) _ hZeroPure (countHitsStep_pure L)
  let hitFn : (Z.denote Carrier.Base.base × X.denote Carrier.Base.base) → UnitInterval →
      (Z.denote Carrier.Base.base × UnitInterval) → Bool :=
    fun zx u₀ zu =>
      (lexLtBool (score.value.subst candScoreSub) (.var .head)
        (score.value.subst truthScoreSub) (.var (.tail (.tail (.tail .head))))).eval
        Carrier.Base.base hCmpPure (zu.2, (zu.1, ((), (u₀, (zx, ρ)))))
  have hitFn_iff : ∀ (zx : Z.denote Carrier.Base.base × X.denote Carrier.Base.base)
      (u₀ : UnitInterval) (zu : Z.denote Carrier.Base.base × UnitInterval),
      hitFn zx u₀ zu = true ↔
        lexLt (score.eval ρ zx.2 zu.1, zu.2) (score.eval ρ zx.2 zx.1, u₀) := by
    intro zx u₀ zu
    have h1 := lexLtBool_eval_eq_true_iff
      (score.value.subst candScoreSub) (.var .head)
      (score.value.subst truthScoreSub) (.var (.tail (.tail (.tail .head))))
      (subst_pure score.pure candScoreSub (candScoreSub_pure e zFO xFO))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])
      (subst_pure score.pure truthScoreSub (truthScoreSub_pure e zFO xFO))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads])
      (zu.2, (zu.1, ((), (u₀, (zx, ρ)))))
    have hcandAgrees : candScoreSub.Agrees Carrier.Base.base (zu.1, (zx.2, ρ))
        (zu.2, (zu.1, ((), (u₀, (zx, ρ))))) := by
      intro ty v _
      cases v with
      | head =>
          change Phrase.eval Carrier.Base.base (Val.var (.tail .head)) _ _ = zu.1
          simp [phrase_eval, Var.get]
      | tail v =>
          cases v with
          | head =>
              change Phrase.eval Carrier.Base.base (Val.snd (Val.var (.tail (.tail (.tail (.tail .head)))))) _ _ = zx.2
              simp [phrase_eval, Var.get]
          | tail v =>
              change Phrase.eval Carrier.Base.base (Val.var (.tail (.tail (.tail (.tail (.tail v)))))) _ _ =
                Var.get Carrier.Base.base v ρ
              simp [phrase_eval, Var.get]
    have hcandEval : ((score.value.subst candScoreSub).eval Carrier.Base.base
        (subst_pure score.pure candScoreSub (candScoreSub_pure e zFO xFO))
        (zu.2, (zu.1, ((), (u₀, (zx, ρ)))))).val = score.eval ρ zx.2 zu.1 :=
      congrArg Subtype.val (Phrase.eval_subst Carrier.Base.base score.value candScoreSub
        (zu.1, (zx.2, ρ)) (zu.2, (zu.1, ((), (u₀, (zx, ρ))))) hcandAgrees score.pure
        (subst_pure score.pure candScoreSub (candScoreSub_pure e zFO xFO)))
    have htruthAgrees : truthScoreSub.Agrees Carrier.Base.base (zx.1, (zx.2, ρ))
        (zu.2, (zu.1, ((), (u₀, (zx, ρ))))) := by
      intro ty v _
      cases v with
      | head =>
          change Phrase.eval Carrier.Base.base (Val.fst (Val.var (.tail (.tail (.tail (.tail .head)))))) _ _ = zx.1
          simp [phrase_eval, Var.get]
      | tail v =>
          cases v with
          | head =>
              change Phrase.eval Carrier.Base.base (Val.snd (Val.var (.tail (.tail (.tail (.tail .head)))))) _ _ = zx.2
              simp [phrase_eval, Var.get]
          | tail v =>
              change Phrase.eval Carrier.Base.base (Val.var (.tail (.tail (.tail (.tail (.tail v)))))) _ _ =
                Var.get Carrier.Base.base v ρ
              simp [phrase_eval, Var.get]
    have htruthEval : ((score.value.subst truthScoreSub).eval Carrier.Base.base
        (subst_pure score.pure truthScoreSub (truthScoreSub_pure e zFO xFO))
        (zu.2, (zu.1, ((), (u₀, (zx, ρ)))))).val = score.eval ρ zx.2 zx.1 :=
      congrArg Subtype.val (Phrase.eval_subst Carrier.Base.base score.value truthScoreSub
        (zx.1, (zx.2, ρ)) (zu.2, (zu.1, ((), (u₀, (zx, ρ))))) htruthAgrees score.pure
        (subst_pure score.pure truthScoreSub (truthScoreSub_pure e zFO xFO)))
    simpa [hitFn, hcandEval, htruthEval, phrase_eval, Var.get] using h1
  have hitFn_meas : ∀ zx u₀,
      MeasurableMap (Space.product zFO.space unitBorel) (Syntax.FirstOrder.bool.space)
        (hitFn zx u₀) := by
    intro zx u₀
    let f : Z.denote Carrier.Base.base × UnitInterval → Carrier × UnitInterval :=
      fun zu => (score.eval ρ zx.2 zu.1, zu.2)
    have hfMeas : MeasurableMap (Space.product zFO.space unitBorel)
        (Space.product borel unitBorel) f :=
      Space.pair_measurable
        (MeasurableMap.comp sMeas
          (Space.pair_measurable (MeasurableMap.constant _ xFO.space zx.2)
            (Space.first_measurable zFO.space unitBorel)))
        (Space.second_measurable zFO.space unitBorel)
    have hset : (Space.product borel unitBorel).Measurable
        (fun p => lexLt p (score.eval ρ zx.2 zx.1, u₀)) := by
      have hlt1 : (Space.product borel unitBorel).Measurable
          (fun p => lt p.1 (score.eval ρ zx.2 zx.1)) :=
        Measure.Real.measurable_lt (Space.first_measurable borel unitBorel)
          (MeasurableMap.constant _ borel (score.eval ρ zx.2 zx.1))
      have heq1 : (Space.product borel unitBorel).Measurable
          (fun p => p.1 = score.eval ρ zx.2 zx.1) :=
        Space.first_measurable borel unitBorel
          (Measure.Real.measurable_singleton (score.eval ρ zx.2 zx.1))
      have hlt2 : (Space.product borel unitBorel).Measurable
          (fun p => lt p.2.val u₀.val) :=
        Measure.Real.measurable_lt
          (fun {set} hset =>
            Space.second_measurable borel unitBorel
              ((Space.comap_measurable_iff Subtype.val borel _).mpr ⟨set, hset, rfl⟩))
          (MeasurableMap.constant _ borel u₀.val)
      exact (Space.product borel unitBorel).union hlt1
        ((Space.product borel unitBorel).inter heq1 hlt2)
    have hpreTrue : (Space.product zFO.space unitBorel).Measurable
        (fun zu => hitFn zx u₀ zu = true) := by
      have hEq : (fun zu => hitFn zx u₀ zu = true) =
          Set.preimage f (fun p => lexLt p (score.eval ρ zx.2 zx.1, u₀)) := by
        funext zu
        exact propext (hitFn_iff zx u₀ zu)
      rw [hEq]
      exact hfMeas hset
    intro E _
    have hcases : E = Set.empty ∨ E = Set.univ ∨
        E = (fun b => b = true) ∨ E = (fun b => b = false) := by
      by_cases hT : E true <;> by_cases hF : E false
      · right; left; funext b; cases b <;> simp [hT, hF, Set.univ]
      · right; right; left; funext b; cases b <;> simp [hT, hF]
      · right; right; right; funext b; cases b <;> simp [hT, hF]
      · left; funext b; cases b <;> simp [hT, hF, Set.empty]
    rcases hcases with rfl | rfl | rfl | rfl
    · exact (Space.product zFO.space unitBorel).empty
    · exact (Space.product zFO.space unitBorel).univ
    · exact hpreTrue
    · have hcomp : Set.preimage (hitFn zx u₀) (fun b => b = false) =
          Set.complement (fun zu => hitFn zx u₀ zu = true) := by
        funext zu
        cases hitFn zx u₀ zu <;> simp [Set.complement, Set.preimage]
      rw [hcomp]
      exact (Space.product zFO.space unitBorel).complement hpreTrue
  have hLaneKernel : ∀ (zx : Z.denote Carrier.Base.base × X.denote Carrier.Base.base)
      (u₀ : UnitInterval),
      hLaneBody.kernel ((), (u₀, (zx, ρ))) =
        (augmentUniformKernel propKern hProp zx.2).map (hitFn zx u₀) (hitFn_meas zx u₀) := by
    intro zx u₀
    rw [FirstOrderInterpretation.kernel_bind hCandSub
      ((FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind
        (FirstOrderInterpretation.ret hCmpPure))]
    have hcand : hCandSub.kernel ((), (u₀, (zx, ρ))) = propKern zx.2 := by
      rw [FirstOrderInterpretation.kernel_subst_apply hCandSub candSafe
        (candidateSub_pure e zFO xFO) (candidateSub_safe e zFO xFO)]
      have henv : candidateSub.eval Carrier.Base.base (candidateSub_pure e zFO xFO) ((), (u₀, (zx, ρ))) =
          (zx.2, ρ) := by
        let envLane : Env Carrier.Base.base (.unit :: .real .unitInterval :: .product Z X :: context) :=
          ((), (u₀, (zx, ρ)))
        change (Phrase.eval Carrier.Base.base (Val.snd (Val.var (.tail (.tail .head)))) _ envLane,
          Env.tabulate Carrier.Base.base fun v =>
            Phrase.eval Carrier.Base.base (Val.var (.tail (.tail (.tail v)))) _ envLane) =
          (zx.2, ρ)
        simp only [phrase_eval, Var.get, envLane]
        exact congrArg (Prod.mk zx.2) (Env.tabulate_get Carrier.Base.base ρ)
      rw [henv]
      rfl
    rw [hcand, augmentUniformKernel_apply propKern hProp zx.2]
    apply Measure.ext
    intro E hE
    rw [Measure.bind_apply _ _ hE, Measure.map_apply _ _ (hitFn_meas zx u₀) hE,
      Measure.prod_apply _ _ _ (hitFn_meas zx u₀ hE)]
    apply lintegral_congr
    intro z
    rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_bind
        (FirstOrderInterpretation.uniform (o := .real .unitInterval))
        (FirstOrderInterpretation.ret hCmpPure),
      Measure.bind_apply _ _ hE, FirstOrderInterpretation.kernel_uniform_apply,
      Measure.apply_eq_lintegral_indicator _
        (Kernel.pair_left_measurable z (hitFn_meas zx u₀ hE))]
    apply lintegral_congr
    intro u
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval hCmpPure]
    by_cases hmem : E (hitFn zx u₀ (z, u))
    · rw [Measure.dirac_apply_of_mem _ _ hE hmem,
        ennrealIndicator_of_mem
          (show Set.preimage (fun value => (z, value)) (Set.preimage (hitFn zx u₀) E) u from hmem)]
    · rw [Measure.dirac_apply_of_not_mem _ _ hE hmem,
        ennrealIndicator_of_not_mem
          (show ¬ Set.preimage (fun value => (z, value)) (Set.preimage (hitFn zx u₀) E) u from hmem)]
  let countFn : (Shape.Index [L] → Bool) → Fin (L + 1) := fun hits =>
    ((Shape.enumerate [L]).foldl (fun (a : Shape.Index [L + 1]) (idx : Shape.Index [L]) =>
      if hits idx = true then
        Checked.clamp (IndexArith.add.eval a ((⟨1, by decide⟩ : Fin 2), ()))
      else a) (⟨0, Nat.succ_pos L⟩, ())).1
  have hCountMeas : MeasurableMap (Syntax.FirstOrder.tensor [L] .bool).space
      (Space.discrete (Fin (L + 1))) countFn := by
    intro E _
    let codeHits : (Shape.Index [L] → Bool) → Nat := fun hits =>
      (List.finRange L).foldr (fun j acc => 2 * acc + if hits (j, ()) then 1 else 0) 0
    have hCodeInj : Function.Injective codeHits := by
      have hstep : ∀ (xs : List (Fin L)) (h₁ h₂ : Shape.Index [L] → Bool),
          xs.foldr (fun j acc => 2 * acc + if h₁ (j, ()) then 1 else 0) 0 =
          xs.foldr (fun j acc => 2 * acc + if h₂ (j, ()) then 1 else 0) 0 →
          ∀ j ∈ xs, h₁ (j, ()) = h₂ (j, ()) := by
        intro xs
        induction xs with
        | nil => intro _ _ _ _ hm; cases hm
        | cons a tl ih =>
            intro h₁ h₂ eq
            simp only [List.foldr_cons] at eq
            have hhead : h₁ (a, ()) = h₂ (a, ()) := by
              revert eq
              cases h₁ (a, ()) <;> cases h₂ (a, ()) <;> intro eq <;> simp at eq ⊢ <;> omega
            have htail : tl.foldr (fun j acc => 2 * acc + if h₁ (j, ()) then 1 else 0) 0 =
                tl.foldr (fun j acc => 2 * acc + if h₂ (j, ()) then 1 else 0) 0 := by
              revert eq
              cases h₁ (a, ()) <;> cases h₂ (a, ()) <;> intro eq <;> simp at eq ⊢ <;> omega
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hmem
            · exact hhead
            · exact ih h₁ h₂ htail j hmem
      intro h₁ h₂ eq
      funext idx
      rcases idx with ⟨j, ⟨⟩⟩
      exact hstep (List.finRange L) h₁ h₂ eq j (List.mem_finRange j)
    have hsingMeas : ∀ hits : Shape.Index [L] → Bool,
        (Space.pi fun _ : Shape.Index [L] => Space.discrete Bool).Measurable
          (fun g => g = hits) := by
      intro hits
      have heq : (fun g : Shape.Index [L] → Bool => g = hits) =
          Measure.Pi.cylinder (Shape.enumerate [L]) (fun idx => fun b => b = hits idx) := by
        apply Set.ext
        intro g
        constructor
        · intro hg; subst hg; intro idx _; rfl
        · intro hc
          funext idx
          rcases idx with ⟨j, ⟨⟩⟩
          exact hc (j, ()) (by rw [enumerate_rank1]; exact List.mem_map_of_mem (List.mem_finRange j))
      rw [heq]
      exact Measure.Pi.cylinder_measurable (fun _ _ => Space.discrete_measurable _)
    have hunion := Space.i_union_of_nat_injection
      (Space.pi fun _ : Shape.Index [L] => Space.discrete Bool)
      codeHits hCodeInj
      (fun hits g => g = hits ∧ E (countFn hits))
      (fun hits => by
        by_cases hE : E (countFn hits)
        · have : (fun g => g = hits ∧ E (countFn hits)) = (fun g => g = hits) := by
            funext g; exact propext ⟨fun h => h.1, fun h => ⟨h, hE⟩⟩
          rw [this]; exact hsingMeas hits
        · have : (fun g => g = hits ∧ E (countFn hits)) = Set.empty := by
            funext g; exact propext ⟨fun h => hE h.2, False.elim⟩
          rw [this]; exact (Space.pi _).empty)
    have heq : Set.preimage countFn E =
        (fun g => ∃ hits, g = hits ∧ E (countFn hits)) := by
      funext g; exact propext ⟨fun hg => ⟨g, rfl, hg⟩, fun ⟨_, hg, he⟩ => hg ▸ he⟩
    rwa [← heq] at hunion
  have hInnerEq : ∀ (zx : Z.denote Carrier.Base.base × X.denote Carrier.Base.base)
      (u₀ : UnitInterval),
      ((hVmap.bind hCount).kernel (u₀, (zx, ρ))).map Prod.fst (rankIndexFst_measurable L) =
        (restProd zx.2).map (fun rest =>
          lexRank (fun z => score.eval ρ zx.2 z) (Fin.cases (zx.1, u₀) rest))
          (MeasurableMap.comp
            (lexRank_measurable (MeasurableMap.comp sMeas (Kernel.pair_left_measurable zx.2)))
            (MeasurableMap.comp (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product zFO.space unitBorel))
              (Space.pair_measurable (MeasurableMap.constant _ _ (zx.1, u₀))
                (MeasurableMap.identity _)))) := by
    intro zx u₀
    rw [FirstOrderInterpretation.kernel_bind hVmap hCount, Measure.map_bind]
    have hCountDirac : ∀ hits : Shape.Index [L] → Bool,
        ((hCount.kernel.precomp (fun v => (v, (u₀, (zx, ρ))))
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))
          hits).map Prod.fst (rankIndexFst_measurable L) =
        Measure.dirac (Space.discrete (Fin (L + 1))) (countFn hits) := by
      intro hits
      have hCountFold := kernel_foldM_ret_positions eHits (.index [L + 1]) [L]
        (zeroRankIndex L) _ hZeroPure (countHitsStep_pure L)
        hCount (hits, (u₀, (zx, ρ)))
      rw [Kernel.precomp_apply]
      erw [hCountFold, Measure.map_dirac]
      apply congrArg (Measure.dirac (Space.discrete (Fin (L + 1))))
      apply congrArg Prod.fst
      have hInit : Phrase.eval Carrier.Base.base (zeroRankIndex L) hZeroPure (hits, (u₀, (zx, ρ))) =
          ((⟨0, Nat.succ_pos L⟩ : Fin (L + 1)), ()) := by
        simp [zeroRankIndex, phrase_eval, LiteralForm.denote]
      rw [hInit]
      apply congrArg (fun f => (Shape.enumerate [L]).foldl f ((⟨0, Nat.succ_pos L⟩ : Fin (L + 1)), ()))
      funext acc idx
      simp only [incrementRank, oneStepIndex, phrase_eval, Phrase.rename,
        Renaming.skip, Renaming.weaken, Var.get]
      cases hits idx with
      | true =>
          let envStep : Env Carrier.Base.base
              (.index [L] :: .index [L + 1] :: .tensor [L] .bool :: .real .unitInterval :: .product Z X :: context) :=
            (idx, (acc, (hits, (u₀, (zx, ρ)))))
          let addVal : Val
              (.index [L] :: .index [L + 1] :: .tensor [L] .bool :: .real .unitInterval :: .product Z X :: context)
              (Syntax.Core.Checked (L + 1)) :=
            .indexArith .add (.var (.tail .head)) (.literal (.index [2]) ((⟨1, by decide⟩ : Fin 2), ()))
          have hAddPure : Syntax.Core.Pure addVal := by
            simp [addVal, Syntax.Core.Pure, Phrase.admitted, total_reads]
          have hStep := Val.clampIndex_eval Carrier.Base.base addVal hAddPure envStep
          change Phrase.eval Carrier.Base.base addVal.clampIndex _ envStep = _
          rw [hStep]
          simp [addVal, envStep, phrase_eval, Var.get, LiteralForm.denote]
      | false => rfl
    have hBindMap :
        (hVmap.kernel (u₀, (zx, ρ))).bind
          (Kernel.map (hCount.kernel.precomp (fun v => (v, (u₀, (zx, ρ))))
              (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))
            Prod.fst (rankIndexFst_measurable L)) =
        (hVmap.kernel (u₀, (zx, ρ))).map countFn hCountMeas := by
      have hKernEq :
          Kernel.map (hCount.kernel.precomp (fun v => (v, (u₀, (zx, ρ))))
              (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)))
            Prod.fst (rankIndexFst_measurable L) =
          Kernel.deterministic countFn hCountMeas :=
        Kernel.ext fun hits => (Kernel.map_apply _ _ _ hits).trans (hCountDirac hits)
      rw [hKernEq]
      exact Measure.bind_deterministic _ countFn hCountMeas
    rw [hBindMap, FirstOrderInterpretation.kernel_vmap_apply .unit hVmap hLaneBody hTabUnitPure]
    have hProdEq :
        ((GradedKernel.product [L] fun idx =>
            hLaneBody.graded.precomp
              (fun env => (Val.tabulate (.unit : Val (.index [L] :: .real .unitInterval :: .product Z X :: context) .unit) |>.eval Carrier.Base.base hTabUnitPure env idx, env))
              (FirstOrderInterpretation.entry_measurable (e := eU0) .unit hTabUnitPure
                (FirstOrderInterpretation.vmap_values_safe hVmap.safe) idx)).kernel
          (u₀, (zx, ρ))).map countFn hCountMeas =
        ((GradedKernel.finProduct L fun _ : Fin L =>
            hLaneBody.graded.precomp (fun env => ((), env))
              (Space.pair_measurable (MeasurableMap.constant _ _ ()) (MeasurableMap.identity _))).kernel
          (u₀, (zx, ρ))).map (fun g : Fin L → Bool => countFn (fun idx => g idx.1))
          (MeasurableMap.comp hCountMeas
            (Space.pi_measurable fun idx : Shape.Index [L] =>
              Space.coordinate_measurable (fun _ : Fin L => Space.discrete Bool) idx.1)) := by
      have hshape := product_rank1_map_unshape L
        (fun idx => hLaneBody.graded.precomp
          (fun env => (Val.tabulate (.unit : Val (.index [L] :: .real .unitInterval :: .product Z X :: context) .unit) |>.eval Carrier.Base.base hTabUnitPure env idx, env))
          (FirstOrderInterpretation.entry_measurable (e := eU0) .unit hTabUnitPure
            (FirstOrderInterpretation.vmap_values_safe hVmap.safe) idx))
        (u₀, (zx, ρ))
      let postCount : (Fin L → Bool) → Fin (L + 1) := fun g => countFn (fun idx => g idx.1)
      have hPostMeas : MeasurableMap (Space.pi fun _ : Fin L => Space.discrete Bool)
          (Space.discrete (Fin (L + 1))) postCount :=
        MeasurableMap.comp hCountMeas
          (Space.pi_measurable fun idx : Shape.Index [L] =>
            Space.coordinate_measurable (fun _ : Fin L => Space.discrete Bool) idx.1)
      have hcongrFn : countFn = fun hits => postCount (unshapeRank1 hits) := by
        funext hits
        apply congrArg countFn
        funext idx
        rcases idx with ⟨j, ⟨⟩⟩
        rfl
      refine (Measure.map_congr_function _ hCountMeas
          (MeasurableMap.comp hPostMeas (unshapeRank1_measurable (Space.discrete Bool))) hcongrFn).trans ?_
      refine (Measure.map_comp _ unshapeRank1 postCount
          (unshapeRank1_measurable Syntax.FirstOrder.bool.space) hPostMeas).symm.trans ?_
      rw [hshape]
      exact congrArg (fun m => m.map postCount hPostMeas)
        (GradedKernel.finProduct_congr_at L _ _ (u₀, (zx, ρ)) (u₀, (zx, ρ)) fun _ => rfl)
    rw [hProdEq]
    have hFinProd :
        (GradedKernel.finProduct L fun _ : Fin L =>
            hLaneBody.graded.precomp (fun env => ((), env))
              (Space.pair_measurable (MeasurableMap.constant _ _ ()) (MeasurableMap.identity _))).kernel
          (u₀, (zx, ρ)) =
        (restProd zx.2).map (fun rest j => hitFn zx u₀ (rest j))
          (Space.pi_map fun _ => hitFn_meas zx u₀) := by
      let laneConst : GradedKernel (Space.discrete Unit) (Space.discrete Bool) .prob :=
        { kernel := Kernel.const (Space.discrete Unit)
            ((augmentUniformKernel propKern hProp zx.2).map (hitFn zx u₀) (hitFn_meas zx u₀))
          sfinite := Kernel.IsSFinite.const _
            ((Measure.SFinite.ofFinite (augmentUniformKernel_markov propKern hProp zx.2).to_finite).map
              (hitFn zx u₀) (hitFn_meas zx u₀))
          probability := fun _ _ =>
            (augmentUniformKernel_markov propKern hProp zx.2).map (hitFn zx u₀) (hitFn_meas zx u₀) }
      let rawConst : GradedKernel (Space.discrete Unit) (Space.product zFO.space unitBorel) .prob :=
        { kernel := Kernel.const (Space.discrete Unit) (augmentUniformKernel propKern hProp zx.2)
          sfinite := Kernel.IsSFinite.const _
            (Measure.SFinite.ofFinite (augmentUniformKernel_markov propKern hProp zx.2).to_finite)
          probability := fun _ _ => augmentUniformKernel_markov propKern hProp zx.2 }
      have h1 : (GradedKernel.finProduct L fun _ : Fin L =>
            hLaneBody.graded.precomp (fun env => ((), env))
              (Space.pair_measurable (MeasurableMap.constant _ _ ()) (MeasurableMap.identity _))).kernel
          (u₀, (zx, ρ)) =
          (GradedKernel.finProduct L fun _ : Fin L => laneConst).kernel () :=
        GradedKernel.finProduct_congr_at L _ _ (u₀, (zx, ρ)) () (fun _ => hLaneKernel zx u₀)
      have h2 : (GradedKernel.finProduct L fun _ : Fin L => laneConst).kernel () =
          ((GradedKernel.finProduct L fun _ : Fin L => rawConst).kernel ()).map
            (fun rest j => hitFn zx u₀ (rest j))
            (Space.pi_map fun _ => hitFn_meas zx u₀) := by
        have hstep : (GradedKernel.finProduct L fun _ : Fin L => laneConst).kernel () =
            (GradedKernel.finProduct L fun _ : Fin L => rawConst.map (hitFn zx u₀) (hitFn_meas zx u₀)).kernel () :=
          GradedKernel.finProduct_congr_at L _ _ () () (fun _ => rfl)
        rw [hstep, GradedKernel.finProduct_map]
      have h3 : (GradedKernel.finProduct L fun _ : Fin L => rawConst).kernel () = restProd zx.2 := by
        have hcongr : ∀ k : Nat,
            (GradedKernel.finProduct k fun _ : Fin k => rawConst).kernel () =
            Kernel.finProduct k (fun _ : Fin k => augmentUniformKernel propKern hProp)
              (fun _ => Kernel.IsSFinite.ofMarkov (augmentUniformKernel_markov propKern hProp)) zx.2 := by
          intro k
          induction k with
          | zero => rfl
          | succ m ih =>
              rw [GradedKernel.finProduct_succ_apply, Kernel.finProduct_succ_apply]
              congr 1
              exact Measure.prod_congr_right _ _ _ ih
        exact hcongr L
      rw [h1, h2, h3]
    rw [hFinProd]
    erw [Measure.map_comp]
    refine Measure.map_congr_function _ _ _ (funext fun rest => ?_)
    exact congrArg Prod.fst (lexRank_eq_countHits (fun z => score.eval ρ zx.2 z) zx.1 u₀ rest
      (fun idx => hitFn zx u₀ (rest idx.1)) (fun j => hitFn_iff zx u₀ (rest j)))
  apply Measure.ext
  intro E hE
  have hSingleBind := FirstOrderInterpretation.kernel_bind jointSafe
    ((FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind (hVmap.bind hCount)) ρ
  rw [Measure.map_apply _ _ (rankIndexFst_measurable L) hE]
  erw [hSingleBind]
  rw [Measure.bind_apply _ _ (Space.discrete_measurable _)]
  have hRhs : jointDrawRankMeasure (jointSafe.kernel ρ) propKern hProp sMeas L E =
      lintegral (jointSafe.kernel ρ) (fun zx =>
        lintegral uniform01 (fun u₀ =>
          ((restProd zx.2).map (fun rest =>
              lexRank (fun z => score.eval ρ zx.2 z) (Fin.cases (zx.1, u₀) rest))
            (MeasurableMap.comp
              (lexRank_measurable (MeasurableMap.comp sMeas (Kernel.pair_left_measurable zx.2)))
              (MeasurableMap.comp
                (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product zFO.space unitBorel))
                (Space.pair_measurable (MeasurableMap.constant _ _ (zx.1, u₀))
                  (MeasurableMap.identity _))))) E)) := by
    let indE : Fin (L + 1) → ENNReal := ennrealIndicator E (fun _ => ENNReal.one)
    have indEMeas : ENNRealMeasurable (Space.discrete (Fin (L + 1))) indE :=
      ENNRealMeasurable.indicator hE (ENNRealMeasurable.constant _ ENNReal.one)
    let restKernel : Kernel (Space.product zFO.space xFO.space)
        (Space.pi fun _ : Fin L => Space.product zFO.space unitBorel) :=
      restProd.precomp Prod.snd (Space.second_measurable zFO.space xFO.space)
    let restKernelSFin : Kernel.IsSFinite restKernel :=
      (Kernel.IsSFinite.finProduct L restFam restSFin).precomp Prod.snd
        (Space.second_measurable zFO.space xFO.space)
    let tieKernel : Kernel (Space.product zFO.space xFO.space) unitBorel :=
      Kernel.const (Space.product zFO.space xFO.space) uniform01
    let tieKernelSFin : Kernel.IsSFinite tieKernel :=
      Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)
    let auxKernel := Kernel.pair tieKernel tieKernelSFin restKernel restKernelSFin
    let auxSFin := tieKernelSFin.pair restKernelSFin
    let pairToTable :
        ((Z.denote Carrier.Base.base × X.denote Carrier.Base.base) ×
          (UnitInterval × (Fin L → Z.denote Carrier.Base.base × UnitInterval))) →
          X.denote Carrier.Base.base × (Fin (L + 1) → Z.denote Carrier.Base.base × UnitInterval) :=
      fun draw => (draw.1.2, Fin.cases (draw.1.1, draw.2.1) draw.2.2)
    let pairToTableMeas : MeasurableMap
        (Space.product (Space.product zFO.space xFO.space)
          (Space.product unitBorel (Space.pi fun _ : Fin L => Space.product zFO.space unitBorel)))
        (Space.product xFO.space (Space.pi fun _ : Fin (L + 1) => Space.product zFO.space unitBorel))
        pairToTable :=
      Space.pair_measurable
        (MeasurableMap.comp (Space.second_measurable zFO.space xFO.space)
          (Space.first_measurable _ _))
        (MeasurableMap.comp
          (Kernel.cons_measurable (fun _ : Fin (L + 1) => Space.product zFO.space unitBorel))
          (Space.pair_measurable
            (Space.pair_measurable
              (MeasurableMap.comp (Space.first_measurable zFO.space xFO.space)
                (Space.first_measurable _ _))
              (MeasurableMap.comp (Space.first_measurable unitBorel _)
                (Space.second_measurable _ _)))
            (MeasurableMap.comp (Space.second_measurable unitBorel _)
              (Space.second_measurable _ _))))
    let mapFn :
        ((Z.denote Carrier.Base.base × X.denote Carrier.Base.base) ×
          (UnitInterval × (Fin L → Z.denote Carrier.Base.base × UnitInterval))) →
        Fin (L + 1) :=
      fun draw => lexRank (fun z => score.eval ρ draw.1.2 z)
        (Fin.cases (draw.1.1, draw.2.1) draw.2.2)
    have mapMeas : MeasurableMap _ (Space.discrete (Fin (L + 1))) mapFn :=
      MeasurableMap.comp (jointLexRank_measurable sMeas) pairToTableMeas
    change (((jointSafe.kernel ρ).semiproduct auxKernel auxSFin).map mapFn mapMeas) E = _
    refine (Measure.apply_eq_lintegral_indicator _ hE).trans ?_
    refine (lintegral_map _ _ mapMeas indEMeas).trans ?_
    refine (lintegral_semiproduct (jointSafe.kernel ρ) auxKernel auxSFin
      (ENNRealMeasurable.comp indEMeas mapMeas)).trans ?_
    apply lintegral_congr
    intro zx
    have haux : auxKernel zx =
        Measure.prod uniform01 (restProd zx.2) (restKernelSFin.measure zx) :=
      Kernel.pair_apply tieKernel tieKernelSFin restKernel restKernelSFin zx
    rw [haux, lintegral_prod uniform01 (restProd zx.2) (restKernelSFin.measure zx)
      (ENNRealMeasurable.comp (before := fun aux => (zx, aux))
        (ENNRealMeasurable.comp indEMeas mapMeas) (Kernel.pair_left_measurable zx))]
    apply lintegral_congr
    intro u₀
    rw [Measure.apply_eq_lintegral_indicator _ hE, lintegral_map _ _ _ indEMeas]
  rw [hRhs]
  apply lintegral_congr
  intro zx
  rw [Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind
      (FirstOrderInterpretation.uniform (o := .real .unitInterval)) (hVmap.bind hCount),
    Measure.bind_apply _ _ (Space.discrete_measurable _),
    FirstOrderInterpretation.kernel_uniform_apply]
  apply lintegral_congr
  intro u₀
  rw [Kernel.precomp_apply, ← Measure.map_apply _ Prod.fst (rankIndexFst_measurable L) hE,
    hInnerEq zx u₀]

/-- Posterior agreement at a joint measure `joint` on `Z × X` and candidate
kernel `proposal : X → Prob Z`: there exists a Markov disintegration `conditional`
of `joint` along its observation marginal such that `proposal` equals `conditional`
almost everywhere under `secondMarginal joint`. -/
def PosteriorAgreementAt {α β : Type} {Y : Space β} {C : Space α}
    (joint : Measure (Space.product Y C)) (proposal : Kernel C Y) : Prop :=
  ∃ (conditional : Kernel C Y)
    (hCond : ∀ x, Measure.IsProbability (conditional x)),
    Measure.Disintegrates joint conditional (Kernel.IsSFinite.ofMarkov hCond) ∧
      (Measure.secondMarginal joint).AE (fun x => proposal x = conditional x)

/-- Soundness-implication theorem for a single draw (`rankExchangeability_single`):
whenever `PosteriorAgreementAt` holds at parameter `ρ`, `pivotalSingleDraw`
delivers exact `discreteUniform (L + 1)` (= `uniformFin (L + 1)`) ranks for ANY
pure `CalibrationScore`. -/
@[trust_claim] theorem rankExchangeability_single {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L : Nat)
    {joint : Code context .prob (.product Z X)}
    {candidate : Code (X :: context) .prob Z}
    (score : CalibrationScore context X Z)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ)))) :
    ((pivotalSingleDraw_safe e zFO xFO L score jointSafe candSafe).kernel ρ).map
        (Prod.fst : Shape.Index [L + 1] → Fin (L + 1)) (rankIndexFst_measurable L) =
      discreteUniform (L + 1) := by
  obtain ⟨conditional, hCond, disint, agreeAE⟩ := agree
  rw [pivotalSingleDraw_kernel_map_fst e zFO xFO L score jointSafe candSafe ρ]
  exact disintegration_rank_uniform
    (jointSafe.kernel_isProbability ρ) hCond
    (fun x => candSafe.kernel_isProbability (x, ρ))
    disint agreeAE (score.measurable e xFO zFO ρ) L

/-- Extract the rank vector `Fin replicates → Fin (L + 1)` from a delivered
`λCh` rank tensor `Shape.Index [replicates] → Shape.Index [L + 1]`. -/
def rankTensorToFin {replicates L : Nat}
    (tensor : Shape.Index [replicates] → Shape.Index [L + 1]) :
    Fin replicates → Fin (L + 1) :=
  fun i => (tensor (i, ())).1

@[trust_claim] theorem rankTensorToFin_measurable (replicates L : Nat) :
    MeasurableMap (Syntax.FirstOrder.tensor [replicates] (.index [L + 1])).space
      (Space.pi fun _ : Fin replicates => Space.discrete (Fin (L + 1)))
      (rankTensorToFin (replicates := replicates) (L := L)) :=
  Space.pi_measurable fun i =>
    MeasurableMap.comp (rankIndexFst_measurable L)
      (Space.coordinate_measurable
        (fun _ : Shape.Index [replicates] => (Syntax.FirstOrder.index [L + 1]).space) (i, ()))

/-- Extract the rank list `List (Fin (L + 1))` directly compatible with
`SimultaneousECDF.inBand` and `SimultaneousECDF.uniformFinPower`. -/
def rankTensorToList {replicates L : Nat}
    (tensor : Shape.Index [replicates] → Shape.Index [L + 1]) :
    List (Fin (L + 1)) :=
  toRankList (rankTensorToFin tensor)

@[trust_claim] theorem rankTensorToList_measurable (replicates L : Nat) :
    MeasurableMap (Syntax.FirstOrder.tensor [replicates] (.index [L + 1])).space
      (Space.list (Space.discrete (Fin (L + 1))))
      (rankTensorToList (replicates := replicates) (L := L)) :=
  MeasurableMap.comp (toRankList_measurable replicates (L + 1))
    (rankTensorToFin_measurable replicates L)

/-- Extract the native `Array Nat` rank array directly compatible with
`SimultaneousECDF.empiricalCounts`, `SimultaneousECDF.insideBands`,
`Plot.rankHistogram`, and `Plot.rankECDF`. -/
def rankTensorToArray {replicates L : Nat}
    (tensor : Shape.Index [replicates] → Shape.Index [L + 1]) : Array Nat :=
  (Array.range replicates).map fun i =>
    if h : i < replicates then (tensor (⟨i, h⟩, ())).1.val else 0

/-- Unconditional product structure of `pivotalReplicates`: at every parameter `ρ`,
the delivered rank tensor pushes along `rankTensorToFin` to the `replicates`-fold
i.i.d. product of the single-draw rank law. -/
@[trust_claim] theorem pivotalReplicates_kernel_isProduct {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat)
    {joint : Code context .prob (.product Z X)}
    {candidate : Code (X :: context) .prob Z}
    (score : CalibrationScore context X Z)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (ρ : Env Carrier.Base.base context) :
    Measure.Pi.IsProduct
      (((pivotalReplicates_safe e zFO xFO L replicates score jointSafe candSafe).kernel ρ).map
        rankTensorToFin (rankTensorToFin_measurable replicates L))
      (fun _ : Fin replicates =>
        ((pivotalSingleDraw_safe e zFO xFO L score jointSafe candSafe).kernel ρ).map
          (Prod.fst : Shape.Index [L + 1] → Fin (L + 1)) (rankIndexFst_measurable L)) := by
  let singleSafe := pivotalSingleDraw_safe e zFO xFO L score jointSafe candSafe
  let bodySafe := singleSafe.rename (Renaming.weaken .unit) (.cons .unit e)
  have hTabPure : Syntax.Core.Pure
      (Val.tabulate (.unit : Val (.index [replicates] :: context) .unit)) := by
    simp [Syntax.Core.Pure, Phrase.admitted]
  have hvmap := FirstOrderInterpretation.kernel_vmap_apply .unit
    (pivotalReplicates_safe e zFO xFO L replicates score jointSafe candSafe) bodySafe
    hTabPure ρ
  erw [hvmap]
  have hcomp :
      (((GradedKernel.product [replicates] fun idx =>
            bodySafe.graded.precomp
              (fun env => (Val.tabulate (.unit : Val (.index [replicates] :: context) .unit) |>.eval Carrier.Base.base hTabPure env idx, env))
              (FirstOrderInterpretation.entry_measurable (e := e) .unit hTabPure
                (FirstOrderInterpretation.vmap_values_safe
                  (pivotalReplicates_safe e zFO xFO L replicates score jointSafe candSafe).safe) idx)).kernel
          ρ).map rankTensorToFin (rankTensorToFin_measurable replicates L)) =
      (((GradedKernel.product [replicates] fun idx =>
            bodySafe.graded.precomp
              (fun env => (Val.tabulate (.unit : Val (.index [replicates] :: context) .unit) |>.eval Carrier.Base.base hTabPure env idx, env))
              (FirstOrderInterpretation.entry_measurable (e := e) .unit hTabPure
                (FirstOrderInterpretation.vmap_values_safe
                  (pivotalReplicates_safe e zFO xFO L replicates score jointSafe candSafe).safe) idx)).kernel
          ρ).map unshapeRank1 (unshapeRank1_measurable (Syntax.FirstOrder.index [L + 1]).space)).map
        (fun f i => (f i).1) (Space.pi_map fun _ => rankIndexFst_measurable L) := by
    rw [Measure.map_comp]
    rfl
  rw [hcomp, product_rank1_map_unshape]
  have hprod := finProduct_isProduct
    (fun i : Fin replicates =>
      bodySafe.graded.precomp
        (fun env => (Val.tabulate (.unit : Val (.index [replicates] :: context) .unit) |>.eval Carrier.Base.base hTabPure env (i, ()), env))
        (FirstOrderInterpretation.entry_measurable (e := e) .unit hTabPure
          (FirstOrderInterpretation.vmap_values_safe
            (pivotalReplicates_safe e zFO xFO L replicates score jointSafe candSafe).safe) (i, ()))) ρ
  refine (hprod.map (fun _ x => x.1) (fun _ => rankIndexFst_measurable L)).congr_laws ?_
  intro i
  change ((bodySafe.kernel
    (Val.tabulate (.unit : Val (.index [replicates] :: context) .unit) |>.eval Carrier.Base.base hTabPure ρ (i, ()), ρ)).map
    Prod.fst (rankIndexFst_measurable L)) = _
  rw [FirstOrderInterpretation.kernel_rename singleSafe (Renaming.weaken .unit) (.cons .unit e)]
  have hren : Renaming.eval Carrier.Base.base (Renaming.weaken Ty.unit)
      (Val.tabulate (.unit : Val (.index [replicates] :: context) .unit) |>.eval Carrier.Base.base hTabPure ρ (i, ()), ρ) = ρ :=
    Env.tabulate_get Carrier.Base.base ρ
  rw [hren]

/-- Inspectable syntax source for `PivotalUniform`: a generative joint program
`P`, a candidate conditional sampler `Q`, and a pure `CalibrationScore`. -/
structure PivotalSource (context : Ctx) (Z X : Ty) where
  joint : Code context .prob (.product Z X)
  candidate : Code (X :: context) .prob Z
  score : CalibrationScore context X Z

/-- Mathematical target for `PivotalUniform`: Markov kernels for the joint and
candidate samplers together with a jointly measurable score function. -/
structure PivotalTarget (context : Ctx) (Z X : Ty)
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) where
  joint : Kernel e.space (Space.product zFO.space xFO.space)
  jointProb : ∀ ρ, Measure.IsProbability (joint ρ)
  candidate : Kernel (Space.product xFO.space e.space) zFO.space
  candidateProb : ∀ xρ, Measure.IsProbability (candidate xρ)
  score : Env Carrier.Base.base context → X.denote Carrier.Base.base → Z.denote Carrier.Base.base → Carrier
  scoreMeas : ∀ ρ, MeasurableMap (Space.product xFO.space zFO.space) borel
    (fun pair => score ρ pair.1 pair.2)

/-- Semantic subject connecting `PivotalSource` syntax to its unique
`PivotalTarget` kernel semantics. -/
@[trust_claim, implicit_reducible] def pivotalSubject {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X) :
    Core.Answer.Subject (PivotalTarget context Z X e zFO xFO) where
  Source := PivotalSource context Z X
  denotes source target :=
    ∃ (jointSafe : FirstOrderInterpretation e (.product zFO xFO) source.joint)
      (candSafe : FirstOrderInterpretation (.cons xFO e) zFO source.candidate),
      jointSafe.kernel = target.joint ∧
      candSafe.kernel = target.candidate ∧
      (∀ ρ x z, source.score.eval ρ x z = target.score ρ x z)
  functional := by
    intro source left right hL hR
    obtain ⟨jL, cL, hjL, hcL, hsL⟩ := hL
    obtain ⟨jR, cR, hjR, hcR, hsR⟩ := hR
    have hj : left.joint = right.joint :=
      hjL.symm.trans ((FirstOrderInterpretation.kernel_congr jL jR rfl).trans hjR)
    have hc : left.candidate = right.candidate :=
      hcL.symm.trans ((FirstOrderInterpretation.kernel_congr cL cR rfl).trans hcR)
    have hs : left.score = right.score := by
      funext ρ x z
      exact (hsL ρ x z).symm.trans (hsR ρ x z)
    cases left
    cases right
    cases hj
    cases hc
    cases hs
    rfl

/-- Semantic witness of a `PivotalUniform` request: a kernel producing rank
tensors whose pushforward along `rankTensorToFin` is `Uniform(Fin (L + 1))^⊗replicates`
at every parameter where `PosteriorAgreementAt` holds. -/
abbrev PivotalWitness (context : Ctx) (L replicates : Nat) (e : FirstOrderContext context) : Type :=
  Kernel e.space (Syntax.FirstOrder.tensor [replicates] (.index [L + 1])).space

/-- Delivery interface for `PivotalUniform`: an executable `λCh` probability
program returning `(Fin [L + 1])^[replicates]` whose first-order kernel realizes
the semantic witness. -/
@[implicit_reducible] def pivotalDelivery (context : Ctx) (L replicates : Nat)
    (e : FirstOrderContext context) :
    Core.Request.Interface (PivotalWitness context L replicates e) where
  Exhibit := Code context .prob (.tensor [replicates] (.index [L + 1]))
  realizes exhibit witness :=
    ∃ safe : FirstOrderInterpretation e (.tensor [replicates] (.index [L + 1])) exhibit,
      safe.kernel = witness

/-- The `PivotalUniform` request: asks for an executable `λCh` diagnostic rank
sampler `Γ ⊢ Prob ((Fin [L + 1])^[replicates])` satisfying the conditional
exchangeability soundness-implication contract: at every parameter `ρ` where
`PosteriorAgreementAt` holds, the delivered rank vector follows the exact
product law `Uniform(Fin (L + 1))^⊗replicates`. -/
@[trust_claim, implicit_reducible] def pivotalUniformRequest {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat) :
    Core.Request (PivotalTarget context Z X e zFO xFO) :=
  Core.Request.request (pivotalDelivery context L replicates e) fun target witness =>
    (∀ ρ, Measure.Pi.IsProduct
        ((witness ρ).map rankTensorToFin (rankTensorToFin_measurable replicates L))
        (fun _ : Fin replicates =>
          jointDrawRankMeasure
            (target.joint ρ)
            (target.candidate.precomp (fun x => (x, ρ))
              (Space.pair_measurable (MeasurableMap.identity xFO.space)
                (MeasurableMap.constant xFO.space e.space ρ)))
            (fun x => target.candidateProb (x, ρ))
            (target.scoreMeas ρ)
            L)) ∧
    (∀ ρ,
      PosteriorAgreementAt (target.joint ρ)
        (target.candidate.precomp (fun x => (x, ρ))
          (Space.pair_measurable (MeasurableMap.identity xFO.space)
            (MeasurableMap.constant xFO.space e.space ρ))) →
      Measure.Pi.IsProduct
        ((witness ρ).map rankTensorToFin (rankTensorToFin_measurable replicates L))
        (fun _ : Fin replicates => uniformFin (L + 1)))

/-- Answer type for `PivotalUniform`: a `Core.Answer` carrying an executable
`λCh` exhibit directly compatible with `#deliver`. -/
abbrev PivotalUniformAnswer {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat) (source : PivotalSource context Z X) : Type :=
  Core.Answer (pivotalSubject e zFO xFO) (pivotalUniformRequest e zFO xFO L replicates) source

request_reading {
  key := ``pivotalUniformRequest
  answer := ``PivotalUniformAnswer
  constant := ``PivotalUniformAnswer
  programs := #[]
  explanation := "Simulation-based calibration (SBC) diagnostic rank sampler whose replicates are i.i.d. uniform on `{0, ..., L}` whenever the candidate posterior sampler agrees with the exact posterior."
  reading := {
    noun := "a simulation-based calibration rank sampler"
    run := "each run simulates replicates of latent-observation draws and ranks the true latent against candidate posterior draws"
    returns := "a vector of discrete rank statistics in `{0, ..., L}`"
    gloss := "Whenever the candidate posterior sampler agrees with the exact posterior of the \
      joint model, every rank statistic drawn by `{answer}` is independent and uniformly \
      distributed on `{0, ..., L}`. Any statistically significant departure from uniformity \
      detected by simultaneous ECDF bands therefore refutes posterior agreement." } }

/-- The `rankExchangeability` inference rule: for ANY safe joint `P`, ANY safe
candidate conditional sampler `Q`, and ANY pure `CalibrationScore`, delivers
`pivotalReplicates L replicates P Q score` as a certified `PivotalUniformAnswer`. -/
@[trust_claim] def rankExchangeability {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    (L replicates : Nat) (source : PivotalSource context Z X)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) source.joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO source.candidate) :
    PivotalUniformAnswer e zFO xFO L replicates source :=
  { exhibit := pivotalReplicates L replicates source.joint source.candidate source.score
    holds := by
      let safe := pivotalReplicates_safe e zFO xFO L replicates source.score jointSafe candSafe
      let target : PivotalTarget context Z X e zFO xFO :=
        { joint := jointSafe.kernel
          jointProb := fun ρ => jointSafe.kernel_isProbability ρ
          candidate := candSafe.kernel
          candidateProb := fun xρ => candSafe.kernel_isProbability xρ
          score := source.score.eval
          scoreMeas := fun ρ => source.score.measurable e xFO zFO ρ }
      refine ⟨target, safe.kernel, ⟨jointSafe, candSafe, rfl, rfl, fun _ _ _ => rfl⟩,
        ⟨fun ρ => ?_, fun ρ agree => ?_⟩, ⟨safe, rfl⟩⟩
      · refine (pivotalReplicates_kernel_isProduct e zFO xFO L replicates source.score
            jointSafe candSafe ρ).congr_laws fun _ => ?_
        exact pivotalSingleDraw_kernel_map_fst e zFO xFO L source.score jointSafe candSafe ρ
      · refine (pivotalReplicates_kernel_isProduct e zFO xFO L replicates source.score
            jointSafe candSafe ρ).congr_laws fun _ => ?_
        rw [rankExchangeability_single e zFO xFO L source.score jointSafe candSafe ρ agree,
          discreteUniform_eq_uniformFin L] }

/-- Extract the delivered exhibit's first-order safety certificate from a
`PivotalUniformAnswer`. -/
@[trust_claim] theorem PivotalUniformAnswer.exhibitSafe {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z} {xFO : Syntax.FirstOrder X}
    {L replicates : Nat} {source : PivotalSource context Z X}
    (answer : PivotalUniformAnswer e zFO xFO L replicates source) :
    FirstOrderInterpretation e (.tensor [replicates] (.index [L + 1])) answer.exhibit :=
  ⟨(Classical.choose (Classical.choose_spec (Classical.choose_spec answer.holds)).2.2).safe⟩

/-- Under `PosteriorAgreementAt`, a `PivotalUniformAnswer`'s exhibit pushes
along `rankTensorToFin` to `Pi.IsProduct ... (fun _ => uniformFin (L + 1))`. -/
@[trust_claim] theorem PivotalUniformAnswer.isProduct_uniform {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z} {xFO : Syntax.FirstOrder X}
    {L replicates : Nat} {source : PivotalSource context Z X}
    (answer : PivotalUniformAnswer e zFO xFO L replicates source)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) source.joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO source.candidate)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ)))) :
    Measure.Pi.IsProduct
      ((answer.exhibitSafe.kernel ρ).map rankTensorToFin (rankTensorToFin_measurable replicates L))
      (fun _ : Fin replicates => uniformFin (L + 1)) := by
  obtain ⟨target, witness, ⟨jS, cS, hj, hc, _⟩, hsat, ⟨exSafe, hEx⟩⟩ := answer.holds
  have hExEq : answer.exhibitSafe.kernel = witness :=
    (FirstOrderInterpretation.kernel_congr answer.exhibitSafe exSafe rfl).trans hEx
  have hjEq : jointSafe.kernel = target.joint :=
    (FirstOrderInterpretation.kernel_congr jointSafe jS rfl).trans hj
  have hcEq : candSafe.kernel = target.candidate :=
    (FirstOrderInterpretation.kernel_congr candSafe cS rfl).trans hc
  rw [hExEq]
  refine hsat.2 ρ ?_
  rwa [← hjEq, ← hcEq]

/-- Under `PosteriorAgreementAt`, a `PivotalUniformAnswer`'s exhibit pushes
along `rankTensorToList` to `SimultaneousECDF.uniformFinPower replicates (L + 1)`. -/
@[trust_claim] theorem PivotalUniformAnswer.map_rankTensorToList_eq_uniformFinPower
    {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z} {xFO : Syntax.FirstOrder X}
    {L replicates : Nat} {source : PivotalSource context Z X}
    (answer : PivotalUniformAnswer e zFO xFO L replicates source)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) source.joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO source.candidate)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ)))) :
    (answer.exhibitSafe.kernel ρ).map rankTensorToList (rankTensorToList_measurable replicates L) =
      uniformFinPower replicates (L + 1) := by
  have hcomp :
      (answer.exhibitSafe.kernel ρ).map rankTensorToList (rankTensorToList_measurable replicates L) =
      ((answer.exhibitSafe.kernel ρ).map rankTensorToFin (rankTensorToFin_measurable replicates L)).map
        toRankList (toRankList_measurable replicates (L + 1)) := by
    rw [Measure.map_comp]
    rfl
  rw [hcomp]
  exact pi_map_toRankList_eq_uniformFinPower (Nat.succ_pos L)
    (answer.isProduct_uniform jointSafe candSafe ρ agree)

/-- Stage-2 certified ECDF refutation theorem: if `PosteriorAgreementAt` holds
at parameter `ρ`, the probability that a delivered `PivotalUniformAnswer` rank
tensor falls outside `(lo, hi)` certified at coverage `≥ 1 - α` is at most `α`.
Observing a sample outside the band therefore refutes `PosteriorAgreementAt` at
exact finite-sample Type-I error `≤ α`. -/
@[trust_claim] theorem pivotal_ecdf_refutation_typeI_error_le
    {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z} {xFO : Syntax.FirstOrder X}
    {L replicates : Nat} {source : PivotalSource context Z X}
    (answer : PivotalUniformAnswer e zFO xFO L replicates source)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) source.joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO source.candidate)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ))))
    (lo hi : Nat → Nat) {α : Rat} (hα : 0 ≤ α)
    (hcal : 1 - α ≤ coverage lo hi replicates (L + 1)) :
    ENNReal.le
      ((answer.exhibitSafe.kernel ρ)
        (fun tensor => inBand lo hi (rankTensorToList tensor) = false))
      (ENNReal.ofRat α hα) := by
  have hpre :
      (answer.exhibitSafe.kernel ρ)
        (fun tensor => inBand lo hi (rankTensorToList tensor) = false) =
      ((answer.exhibitSafe.kernel ρ).map rankTensorToFin (rankTensorToFin_measurable replicates L))
        (fun f => inBand lo hi (toRankList f) = false) :=
    (Measure.map_apply (answer.exhibitSafe.kernel ρ) rankTensorToFin
      (rankTensorToFin_measurable replicates L)
      (set := fun f => inBand lo hi (toRankList f) = false)
      (toRankList_measurable replicates (L + 1)
        (finList_measurable (fun xs => inBand lo hi xs = false)))).symm
  rw [hpre]
  exact pi_simultaneous_ecdf_typeI_error_le lo hi replicates (L + 1) (Nat.succ_pos L)
    (answer.isProduct_uniform jointSafe candSafe ρ agree) hα hcal

/-- Stage-2 certified refutation theorem specialized directly to `coverageBands`
tables (e.g. calibrated via `calibrateGamma`). -/
@[trust_claim] theorem pivotal_ecdf_bands_typeI_error_le
    {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z} {xFO : Syntax.FirstOrder X}
    {L replicates : Nat} {source : PivotalSource context Z X}
    (answer : PivotalUniformAnswer e zFO xFO L replicates source)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) source.joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO source.candidate)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ))))
    (bands : Array (Nat × Nat)) {α : Rat} (hα : 0 ≤ α)
    (hcal : 1 - α ≤ coverageBands bands replicates (L + 1)) :
    ENNReal.le
      ((answer.exhibitSafe.kernel ρ)
        (fun tensor => inBand (bandLower bands) (bandUpper bands) (rankTensorToList tensor) = false))
      (ENNReal.ofRat α hα) := by
  rw [coverageBands_eq_coverage bands replicates (L + 1) (Nat.succ_pos L)] at hcal
  exact pivotal_ecdf_refutation_typeI_error_le answer jointSafe candSafe ρ agree
    (bandLower bands) (bandUpper bands) hα hcal

/-- Stage-2 Bonferroni multi-score refutation theorem: across `S > 0`
arbitrarily coupled rank observables on a shared space `Ω` whose marginals each
match a `PivotalUniformAnswer` under shared `PosteriorAgreementAt`, calibrating
each band at `α / S` bounds the familywise Type-I error across all `S` test
quantities by `α`. -/
@[trust_claim] theorem pivotal_bonferroni_ecdf_typeI_error_le
    {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {L replicates S : Nat} (hS : 0 < S)
    {joint : Code context .prob (.product Z X)}
    {candidate : Code (X :: context) .prob Z}
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (scores : Fin S → CalibrationScore context X Z)
    (answers : ∀ s : Fin S,
      PivotalUniformAnswer e zFO xFO L replicates ⟨joint, candidate, scores s⟩)
    (ρ : Env Carrier.Base.base context)
    (agree : PosteriorAgreementAt (jointSafe.kernel ρ)
      (candSafe.kernel.precomp (fun x => (x, ρ))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space ρ))))
    {Ω : Type} {space : Space Ω} (P : Measure space)
    (rankTensorOf : Fin S → Ω → (Shape.Index [replicates] → Shape.Index [L + 1]))
    (hmeas : ∀ s : Fin S,
      MeasurableMap space (Syntax.FirstOrder.tensor [replicates] (.index [L + 1])).space
        (rankTensorOf s))
    (hmarg : ∀ s : Fin S,
      P.map (rankTensorOf s) (hmeas s) = (answers s).exhibitSafe.kernel ρ)
    (lo hi : Fin S → Nat → Nat) {α : Rat} (hα : 0 ≤ α)
    (hcal : ∀ s : Fin S, 1 - α / (S : Rat) ≤ coverage (lo s) (hi s) replicates (L + 1)) :
    ENNReal.le
      (P (fun ω => ∃ s : Fin S, inBand (lo s) (hi s) (rankTensorToList (rankTensorOf s ω)) = false))
      (ENNReal.ofRat α hα) := by
  let ranksOf : Fin S → Ω → List (Fin (L + 1)) := fun s ω => rankTensorToList (rankTensorOf s ω)
  have hlistMeas : ∀ s : Fin S,
      MeasurableMap space (Space.list (Space.discrete (Fin (L + 1)))) (ranksOf s) :=
    fun s => MeasurableMap.comp (rankTensorToList_measurable replicates L) (hmeas s)
  have hunif : ∀ s : Fin S, P.map (ranksOf s) (hlistMeas s) = uniformFinPower replicates (L + 1) := by
    intro s
    have hcomp : P.map (ranksOf s) (hlistMeas s) =
        (P.map (rankTensorOf s) (hmeas s)).map rankTensorToList
          (rankTensorToList_measurable replicates L) := by
      rw [Measure.map_comp]
    rw [hcomp, hmarg s]
    exact (answers s).map_rankTensorToList_eq_uniformFinPower jointSafe candSafe ρ agree
  exact simultaneous_ecdf_bonferroni_typeI_error_le P hS (Nat.succ_pos L)
    ranksOf hlistMeas hunif lo hi hα hcal

/-- Two-sample joint wrapper `(z ← P; pure (z, ()))` embedding a marginal
sampler `P : Γ ⊢ Prob Z` into the conditional `PivotalUniform` interface with
trivial observation `X = Unit` (for two-sample SRS). -/
def twoSampleJoint {context : Ctx} {Z : Ty} (P : Code context .prob Z) :
    Code context .prob (.product Z .unit) :=
  ch% do
    let draw ← P
    return (draw, ())

/-- Lift a parameter-only candidate sampler `Q : Γ ⊢ Prob Z` across `Unit`. -/
def twoSampleCandidate {context : Ctx} {Z : Ty} (Q : Code context .prob Z) :
    Code (.unit :: context) .prob Z :=
  Q.weaken .unit

/-- Lift a parameter-only score `Val (Z :: context) (.real .all)` across `Unit`. -/
def twoSampleScore {context : Ctx} {Z : Ty}
    (value : Val (Z :: context) (.real .all)) (hpure : Syntax.Core.Pure value) :
    CalibrationScore context .unit Z where
  value := value.rename (Renaming.lift (bound := Z) (Renaming.weaken .unit))
  pure := by
    change (value.rename _).admitted = true
    rw [Phrase.admitted_rename]
    exact hpure

/-- Executable single-draw two-sample SRS rank sampler comparing `P` against `Q`. -/
def twoSampleSingleDraw {context : Ctx} {Z : Ty} (L : Nat)
    (P Q : Code context .prob Z)
    (value : Val (Z :: context) (.real .all)) (hpure : Syntax.Core.Pure value) :
    Code context .prob (.index [L + 1]) :=
  pivotalSingleDraw L (twoSampleJoint P) (twoSampleCandidate Q) (twoSampleScore value hpure)

/-- Executable `replicates`-trial two-sample SRS rank sampler comparing `P` against `Q`. -/
def twoSampleReplicates {context : Ctx} {Z : Ty} (L replicates : Nat)
    (P Q : Code context .prob Z)
    (value : Val (Z :: context) (.real .all)) (hpure : Syntax.Core.Pure value) :
    Code context .prob (.tensor [replicates] (.index [L + 1])) :=
  pivotalReplicates L replicates (twoSampleJoint P) (twoSampleCandidate Q)
    (twoSampleScore value hpure)

private theorem pairHeadUnit_pure {context : Ctx} {Z : Ty} (zFO : Syntax.FirstOrder Z) :
    Syntax.Core.Pure (Val.pair (Val.var (context := Z :: context) .head) .unit) := by
  simp [Syntax.Core.Pure, Phrase.admitted, zFO.total]

/-- Safety of `twoSampleJoint`. -/
@[trust_claim] theorem twoSampleJoint_safe {context : Ctx} {Z : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z}
    {P : Code context .prob Z} (pSafe : FirstOrderInterpretation e zFO P) :
    FirstOrderInterpretation e (.product zFO .unit) (twoSampleJoint P) :=
  pSafe.bind (FirstOrderInterpretation.ret (pairHeadUnit_pure zFO))

/-- Safety of `twoSampleCandidate`. -/
@[trust_claim] theorem twoSampleCandidate_safe {context : Ctx} {Z : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z}
    {Q : Code context .prob Z} (qSafe : FirstOrderInterpretation e zFO Q) :
    FirstOrderInterpretation (.cons .unit e) zFO (twoSampleCandidate Q) :=
  qSafe.rename (Renaming.weaken .unit) (.cons .unit e)

/-- Two-sample equality `P(ρ) = Q(ρ)` implies `PosteriorAgreementAt` for
`(twoSampleJoint P, twoSampleCandidate Q)`. -/
@[trust_claim] theorem twoSample_posteriorAgreement {context : Ctx} {Z : Ty}
    {e : FirstOrderContext context} {zFO : Syntax.FirstOrder Z}
    {P Q : Code context .prob Z}
    (pSafe : FirstOrderInterpretation e zFO P)
    (qSafe : FirstOrderInterpretation e zFO Q)
    (ρ : Env Carrier.Base.base context)
    (hEq : pSafe.kernel ρ = qSafe.kernel ρ) :
    PosteriorAgreementAt ((twoSampleJoint_safe pSafe).kernel ρ)
      ((twoSampleCandidate_safe qSafe).kernel.precomp (fun u => (u, ρ))
        (Space.pair_measurable (MeasurableMap.identity Syntax.FirstOrder.unit.space)
          (MeasurableMap.constant Syntax.FirstOrder.unit.space e.space ρ))) := by
  let cond : Kernel Syntax.FirstOrder.unit.space zFO.space :=
    Kernel.const Syntax.FirstOrder.unit.space (pSafe.kernel ρ)
  have hCond : ∀ u, Measure.IsProbability (cond u) := fun _ => pSafe.kernel_isProbability ρ
  refine ⟨cond, hCond, ?_, ?_⟩
  · have hpairMeas : MeasurableMap zFO.space (Syntax.FirstOrder.product zFO .unit).space
        (fun z : Z.denote Carrier.Base.base => (z, ())) :=
      Space.pair_measurable (MeasurableMap.identity zFO.space)
        (MeasurableMap.constant zFO.space Syntax.FirstOrder.unit.space ())
    have hPairEval : (fun point : Z.denote Carrier.Base.base =>
        (Val.pair (Val.var .head) .unit).eval Carrier.Base.base (pairHeadUnit_pure zFO) (point, ρ)) =
        fun z => (z, ()) := by
      funext z
      simp only [phrase_eval]
      rfl
    have hJointEq : (twoSampleJoint_safe pSafe).kernel ρ =
        (pSafe.kernel ρ).map (fun z => (z, ())) hpairMeas := by
      have hbind := FirstOrderInterpretation.kernel_bind_ret zFO (pairHeadUnit_pure zFO)
        (twoSampleJoint_safe pSafe) (FirstOrderInterpretation.ret (pairHeadUnit_pure zFO)) ρ
        (hPairEval.symm ▸ hpairMeas)
      exact hbind.trans (Measure.map_congr_function _ _ hpairMeas hPairEval)
    have hMarg : Measure.secondMarginal ((twoSampleJoint_safe pSafe).kernel ρ) =
        Measure.dirac Syntax.FirstOrder.unit.space () := by
      apply Measure.ext
      intro F hF
      rw [Measure.secondMarginal, Measure.map_apply _ _ (Space.second_measurable _ _) hF,
        hJointEq]
      erw [Measure.map_apply _ _ hpairMeas (Space.second_measurable _ _ hF)]
      by_cases h : F ()
      · have huniv : Set.preimage (fun z : Z.denote Carrier.Base.base => (z, ()))
            (Set.preimage Prod.snd F) = Set.univ := by
          funext z; exact propext ⟨fun _ => trivial, fun _ => h⟩
        erw [huniv, (pSafe.kernel_isProbability ρ).univ_eq_one,
          Measure.dirac_apply_of_mem _ _ hF h]
      · have hempty : Set.preimage (fun z : Z.denote Carrier.Base.base => (z, ()))
            (Set.preimage Prod.snd F) = Set.empty := by
          funext z; exact propext ⟨fun hz => h hz, False.elim⟩
        erw [hempty, Measure.empty_apply, Measure.dirac_apply_of_not_mem _ _ hF h]
    apply Measure.ext
    intro E hE
    rw [Measure.reverseSemiproduct_apply _ _ _ hE, hMarg,
      lintegral_dirac Syntax.FirstOrder.unit.space () (fun _ => Space.discrete_measurable _),
      hJointEq]
    erw [Measure.map_apply _ _ hpairMeas hE]
    rfl
  · refine Measure.ae_of_forall fun u => ?_
    change (twoSampleCandidate_safe qSafe).kernel (u, ρ) = pSafe.kernel ρ
    have hRen : (twoSampleCandidate_safe qSafe).kernel (u, ρ) = qSafe.kernel ρ := by
      have h1 := FirstOrderInterpretation.kernel_rename qSafe (Renaming.weaken .unit)
        (.cons .unit e) (u, ρ)
      have henv : Renaming.eval Carrier.Base.base (Renaming.weaken Ty.unit) (u, ρ) = ρ :=
        Env.tabulate_get Carrier.Base.base ρ
      rw [henv] at h1
      exact h1
    rw [hRen, hEq]

/-- Two-sample SRS rule: packages `(twoSampleJoint P, twoSampleCandidate Q)` as
a certified `PivotalUniformAnswer`. -/
@[trust_claim] def rankExchangeability_twoSample {context : Ctx} {Z : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z)
    (L replicates : Nat)
    {P Q : Code context .prob Z}
    (pSafe : FirstOrderInterpretation e zFO P)
    (qSafe : FirstOrderInterpretation e zFO Q)
    (value : Val (Z :: context) (.real .all)) (hpure : Syntax.Core.Pure value) :
    PivotalUniformAnswer e zFO Syntax.FirstOrder.unit L replicates
      ⟨twoSampleJoint P, twoSampleCandidate Q, twoSampleScore value hpure⟩ :=
  rankExchangeability e zFO Syntax.FirstOrder.unit L replicates
    ⟨twoSampleJoint P, twoSampleCandidate Q, twoSampleScore value hpure⟩
    (twoSampleJoint_safe pSafe) (twoSampleCandidate_safe qSafe)

/-- A first-order `ConditionsKernel` implies `PosteriorAgreementAt` for any
candidate kernel agreeing with `Measure.normalize` of the conditioned slice
almost everywhere under the observation marginal `secondMarginal (joint a)`. -/
@[trust_claim] theorem PosteriorAgreementAt.ofConditionsKernel {α β γ : Type}
    {source : Space α} {latent : Space β} {obs : Space γ}
    {joint : Kernel source (Space.product latent obs)}
    {obsRef : Kernel source obs}
    {slice : Kernel (Space.product source obs) latent}
    {sliceFinite : Kernel.IsSFinite slice}
    (cond : Condition.ConditionsKernel joint obsRef slice sliceFinite)
    (a : α) (jointProb : Measure.IsProbability (joint a))
    (proposal : Kernel obs latent)
    (hAgree : (Measure.secondMarginal (joint a)).AE (fun x =>
      ∀ ready : Measure.IsNormalizable (slice (a, x)),
        proposal x = Measure.normalize (slice (a, x)) ready)) :
    PosteriorAgreementAt (joint a) proposal := by
  obtain ⟨⟨fallback, _⟩⟩ := jointProb.nonempty
  let disint := cond.disintegration a jointProb.to_finite fallback
  have hProb : ∀ x, Measure.IsProbability (Condition.kernelNormalizedAt slice a fallback x) :=
    Condition.kernelNormalizedAt_isProbability slice a fallback
  refine ⟨Condition.kernelNormalizedAt slice a fallback, hProb, ?_, ?_⟩
  · refine (Measure.ext fun E hE => ?_).trans disint.reconstruction
    rw [Measure.reverseSemiproduct_apply _ _ _ hE, Measure.reverseSemiproduct_apply _ _ _ hE]
    rfl
  · exact ((cond.ae_normalizable a jointProb.to_finite).and hAgree).mono fun x h =>
      (h.2 h.1).trans (Condition.kernelNormalizedAt_of_normalizable slice a fallback x h.1).symm

/-- A `ConditionsAnswer` implies `PosteriorAgreementAt` at any encoded parameter
`a` whenever the candidate sampler agrees with `Measure.normalize` of the
conditioned slice almost everywhere under the observation marginal. -/
@[trust_claim] theorem PosteriorAgreementAt.ofConditionsAnswer {α : Type}
    {source : Space α} {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context}
    (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {encode : α → Env Carrier.Base.base context}
    (encMeas : MeasurableMap source e.space encode)
    {obsRef : Kernel source xFO.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {joint : Code context .prob (.product Z X)}
    (condAns : Core.Law.LawAnswer
      (Condition.conditionsAt (RePPL.Inference.Exact.Encoded.lawEncoding encMeas) Z X
        (RePPL.Inference.Density.Kernel.lawReference xFO obsRef obsRefFinite))
      joint)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    {candidate : Code (X :: context) .prob Z}
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (a : α)
    (hAgree : (Measure.secondMarginal (jointSafe.kernel (encode a))).AE (fun x =>
      ∀ ready : Measure.IsNormalizable
          ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
            ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a)),
        candSafe.kernel (x, encode a) =
          Measure.normalize
            ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
              ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a))
            ready)) :
    PosteriorAgreementAt (jointSafe.kernel (encode a))
      (candSafe.kernel.precomp (fun x => (x, encode a))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space (encode a)))) := by
  let sliceSafe : FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit :=
    ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩
  have hCK := Condition.ConditionsAnswer.toConditionsKernel zFO xFO encMeas obsRefFinite
    condAns jointSafe sliceSafe
  exact PosteriorAgreementAt.ofConditionsKernel hCK a
    (jointSafe.kernel_isProbability (encode a))
    (candSafe.kernel.precomp (fun x => (x, encode a))
      (Space.pair_measurable (MeasurableMap.identity xFO.space)
        (MeasurableMap.constant xFO.space e.space (encode a))))
    hAgree

/-- Soundness-implication corollary connecting `Density.Condition` directly to
`rankExchangeability`: whenever `condAns` certifies `Conditions P ν_X M_slice`
and `candidate` realizes `normalize(M_slice)` a.e. under `P_X`, the delivered
`replicates`-trial rank tensor has exact law `Uniform(Fin (L + 1))^⊗replicates`. -/
@[trust_claim] theorem rankExchangeability_of_conditions {α : Type}
    {source : Space α} {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context}
    (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {encode : α → Env Carrier.Base.base context}
    (encMeas : MeasurableMap source e.space encode)
    {obsRef : Kernel source xFO.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {L replicates : Nat}
    {joint : Code context .prob (.product Z X)}
    (condAns : Core.Law.LawAnswer
      (Condition.conditionsAt (RePPL.Inference.Exact.Encoded.lawEncoding encMeas) Z X
        (RePPL.Inference.Density.Kernel.lawReference xFO obsRef obsRefFinite))
      joint)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    {candidate : Code (X :: context) .prob Z}
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (score : CalibrationScore context X Z)
    (a : α)
    (hAgree : (Measure.secondMarginal (jointSafe.kernel (encode a))).AE (fun x =>
      ∀ ready : Measure.IsNormalizable
          ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
            ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a)),
        candSafe.kernel (x, encode a) =
          Measure.normalize
            ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
              ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a))
            ready)) :
    Measure.Pi.IsProduct
      (((rankExchangeability e zFO xFO L replicates ⟨joint, candidate, score⟩
          jointSafe candSafe).exhibitSafe.kernel (encode a)).map
        rankTensorToFin (rankTensorToFin_measurable replicates L))
      (fun _ : Fin replicates => uniformFin (L + 1)) :=
  (rankExchangeability e zFO xFO L replicates ⟨joint, candidate, score⟩
    jointSafe candSafe).isProduct_uniform jointSafe candSafe (encode a)
    (PosteriorAgreementAt.ofConditionsAnswer zFO xFO encMeas obsRefFinite condAns
      jointSafe candSafe a hAgree)

/-- Stage-2 certified refutation theorem for `Density.Condition`: whenever
`condAns` certifies `Conditions P ν_X M_slice` and `candidate` realizes
`normalize(M_slice)` a.e. under `P_X`, the probability that the delivered rank
vector falls outside simultaneous ECDF bands `(lo, hi)` certified at coverage
`≥ 1 - α` is at most `α`. -/
@[trust_claim] theorem pivotal_ecdf_refutation_of_conditions {α : Type}
    {source : Space α} {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context}
    (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {encode : α → Env Carrier.Base.base context}
    (encMeas : MeasurableMap source e.space encode)
    {obsRef : Kernel source xFO.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {L replicates : Nat}
    {joint : Code context .prob (.product Z X)}
    (condAns : Core.Law.LawAnswer
      (Condition.conditionsAt (RePPL.Inference.Exact.Encoded.lawEncoding encMeas) Z X
        (RePPL.Inference.Density.Kernel.lawReference xFO obsRef obsRefFinite))
      joint)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    {candidate : Code (X :: context) .prob Z}
    (candSafe : FirstOrderInterpretation (.cons xFO e) zFO candidate)
    (score : CalibrationScore context X Z)
    (a : α)
    (hAgree : (Measure.secondMarginal (jointSafe.kernel (encode a))).AE (fun x =>
      ∀ ready : Measure.IsNormalizable
          ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
            ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a)),
        candSafe.kernel (x, encode a) =
          Measure.normalize
            ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
              ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a))
            ready))
    (lo hi : Nat → Nat) {level : Rat} (hLevel : 0 ≤ level)
    (hcal : 1 - level ≤ coverage lo hi replicates (L + 1)) :
    ENNReal.le
      (((rankExchangeability e zFO xFO L replicates ⟨joint, candidate, score⟩
          jointSafe candSafe).exhibitSafe.kernel (encode a))
        (fun tensor => inBand lo hi (rankTensorToList tensor) = false))
      (ENNReal.ofRat level hLevel) :=
  pivotal_ecdf_refutation_typeI_error_le
    (rankExchangeability e zFO xFO L replicates ⟨joint, candidate, score⟩ jointSafe candSafe)
    jointSafe candSafe (encode a)
    (PosteriorAgreementAt.ofConditionsAnswer zFO xFO encMeas obsRefFinite condAns
      jointSafe candSafe a hAgree)
    lo hi hLevel hcal

/-- Substitution plugging a pure nonnegative mass expression
`mass : Val (X :: context) ℝ≥0` into the head normalizer slot of a
`NormalizedSampler` exhibit. -/
def plugMassSub {context : Ctx} {X : Ty} (mass : Val (X :: context) (.real .nonneg)) :
    Substitution (.real .nonneg :: X :: context) (X :: context)
  | _, .head => mass
  | _, .tail v => .var v

@[trust_claim] theorem plugMassSub_pure {context : Ctx} {X : Ty}
    (e : FirstOrderContext context) (xFO : Syntax.FirstOrder X)
    {mass : Val (X :: context) (.real .nonneg)} (massPure : Syntax.Core.Pure mass) :
    ∀ {t : Ty} (v : Var (.real .nonneg :: X :: context) t),
      Syntax.Core.Pure (plugMassSub mass v)
  | _, .head => massPure
  | _, .tail .head => by simp [plugMassSub, Syntax.Core.Pure, Phrase.admitted, xFO.total]
  | _, .tail (.tail v) => by simp [plugMassSub, Syntax.Core.Pure, Phrase.admitted, (e.lookup v).total]

@[trust_claim] theorem plugMassSub_safe {context : Ctx} {X : Ty}
    (e : FirstOrderContext context) (xFO : Syntax.FirstOrder X)
    {mass : Val (X :: context) (.real .nonneg)} (massPure : Syntax.Core.Pure mass) :
    ∀ {t : Ty} (v : Var (.real .nonneg :: X :: context) t),
      Safe (plugMassSub mass v) Set.univ :=
  fun v => Safe.of_pure (plugMassSub_pure e xFO massPure v) Set.univ

/-- Instantiate a `NormalizedSampler` exhibit
`sampler : (.real .nonneg :: X :: context) ⊢ Prob Z` at a pure normalizer
expression `mass : Val (X :: context) ℝ≥0` to produce a conditional candidate
sampler `(X :: context) ⊢ Prob Z`. -/
def candidateOfNormalizedSampler {context : Ctx} {Z X : Ty}
    (sampler : Code (.real .nonneg :: X :: context) .prob Z)
    (mass : Val (X :: context) (.real .nonneg)) :
    Code (X :: context) .prob Z :=
  sampler.subst (plugMassSub mass)

/-- First-order safety of `candidateOfNormalizedSampler`. -/
@[trust_claim] theorem candidateOfNormalizedSampler_safe {context : Ctx} {Z X : Ty}
    (e : FirstOrderContext context) (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {sampler : Code (.real .nonneg :: X :: context) .prob Z}
    (samplerSafe : FirstOrderInterpretation (.cons (.real .nonneg) (.cons xFO e)) zFO sampler)
    {mass : Val (X :: context) (.real .nonneg)} (massPure : Syntax.Core.Pure mass) :
    FirstOrderInterpretation (.cons xFO e) zFO (candidateOfNormalizedSampler sampler mass) :=
  samplerSafe.subst (.cons xFO e) (plugMassSub mass) (plugMassSub_safe e xFO massPure)

/-- Exact posterior agreement discharged automatically from a `ConditionsAnswer`,
a `NormalizedSampler` answer (`Exact.Normalized.Law.normalizedAt`) for its
conditioned slice, and a pure normalizer expression matching the slice mass
almost everywhere under `P_X`. -/
@[trust_claim] theorem PosteriorAgreementAt.ofConditionsAndNormalizedSampler {α : Type}
    {source : Space α} {context : Ctx} {Z X : Ty}
    {e : FirstOrderContext context}
    (zFO : Syntax.FirstOrder Z) (xFO : Syntax.FirstOrder X)
    {encode : α → Env Carrier.Base.base context}
    (encMeas : MeasurableMap source e.space encode)
    {obsRef : Kernel source xFO.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {joint : Code context .prob (.product Z X)}
    (condAns : Core.Law.LawAnswer
      (Condition.conditionsAt (RePPL.Inference.Exact.Encoded.lawEncoding encMeas) Z X
        (RePPL.Inference.Density.Kernel.lawReference xFO obsRef obsRefFinite))
      joint)
    (jointSafe : FirstOrderInterpretation e (.product zFO xFO) joint)
    (normAns : Core.Law.LawAnswer
      (RePPL.Inference.Exact.Normalized.Law.normalizedAt
        (RePPL.Inference.Exact.Encoded.lawEncoding (e := FirstOrderContext.cons xFO e)
          (Space.pair_measurable (Space.second_measurable source xFO.space)
            (MeasurableMap.comp encMeas (Space.first_measurable source xFO.space)) :
            MeasurableMap (Space.product source xFO.space) (FirstOrderContext.cons xFO e).space
              (fun p : α × X.denote Carrier.Base.base => (p.2, encode p.1))))
        Z)
      (condAns.exhibit.weaken (.real .nonneg)))
    {mass : Val (X :: context) (.real .nonneg)} (massPure : Syntax.Core.Pure mass)
    (a : α)
    (hMass : (Measure.secondMarginal (jointSafe.kernel (encode a))).AE (fun x =>
      ((show FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit from
          ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩).kernel (x, encode a)) Set.univ =
        ENNReal.finite (mass.eval Carrier.Base.base massPure (x, encode a)))) :
    let samplerSafe : FirstOrderInterpretation (.cons (.real .nonneg) (.cons xFO e)) zFO
        normAns.exhibit := ⟨normAns.realization.1⟩
    let candSafe := candidateOfNormalizedSampler_safe e zFO xFO samplerSafe massPure
    PosteriorAgreementAt (jointSafe.kernel (encode a))
      (candSafe.kernel.precomp (fun x => (x, encode a))
        (Space.pair_measurable (MeasurableMap.identity xFO.space)
          (MeasurableMap.constant xFO.space e.space (encode a)))) := by
  let extEnc : α × X.denote Carrier.Base.base → Env Carrier.Base.base (X :: context) :=
    fun p => (p.2, encode p.1)
  let extMeas : MeasurableMap (Space.product source xFO.space) (FirstOrderContext.cons xFO e).space
      extEnc :=
    Space.pair_measurable (Space.second_measurable source xFO.space)
      (MeasurableMap.comp encMeas (Space.first_measurable source xFO.space))
  let sliceSafe : FirstOrderInterpretation (.cons xFO e) zFO condAns.exhibit :=
    ⟨Condition.ConditionsAnswer.sliceSafe condAns⟩
  let samplerSafe : FirstOrderInterpretation (.cons (.real .nonneg) (.cons xFO e)) zFO
      normAns.exhibit := ⟨normAns.realization.1⟩
  let candSafe := candidateOfNormalizedSampler_safe e zFO xFO samplerSafe massPure
  refine PosteriorAgreementAt.ofConditionsAnswer zFO xFO encMeas obsRefFinite condAns
    jointSafe candSafe a ?_
  obtain ⟨sourceSafe, targetEq⟩ :=
    (Core.Law.sem_churchLaw_iff (condAns.exhibit.weaken (.real .nonneg)) normAns.target).mp
      normAns.denotation
  obtain ⟨_, samplerEq⟩ := normAns.realization
  have hSat := normAns.satisfaction
  rw [targetEq, samplerEq] at hSat
  let weakSlice : FirstOrderInterpretation (.cons (.real .nonneg) (.cons xFO e)) zFO
      (condAns.exhibit.weaken (.real .nonneg)) := ⟨sourceSafe⟩
  refine hMass.mono fun x hx ready => ?_
  let m : NNReal := mass.eval Carrier.Base.base massPure (x, encode a)
  let envX : Env Carrier.Base.base (X :: context) := (x, encode a)
  have hSubKern : candSafe.kernel envX = samplerSafe.kernel (m, envX) := by
    have hSub := FirstOrderInterpretation.kernel_subst_apply candSafe samplerSafe
      (plugMassSub_pure e xFO massPure) (plugMassSub_safe e xFO massPure) envX
    have henv : Substitution.eval Carrier.Base.base (plugMassSub mass) (plugMassSub_pure e xFO massPure)
        envX = (m, envX) := by
      change (Phrase.eval Carrier.Base.base mass massPure envX,
        Env.tabulate Carrier.Base.base fun v =>
          Phrase.eval Carrier.Base.base (Val.var v) _ envX) = (m, envX)
      simp only [phrase_eval]
      exact congrArg (Prod.mk m) (Env.tabulate_get Carrier.Base.base envX)
    rw [henv] at hSub
    exact hSub
  have hWeakEq : weakSlice.kernel (m, envX) = sliceSafe.kernel envX := by
    have hRen := FirstOrderInterpretation.kernel_rename sliceSafe (Renaming.weaken (.real .nonneg))
      (.cons (.real .nonneg) (.cons xFO e)) (m, envX)
    have hEnv : Renaming.eval Carrier.Base.base (Renaming.weaken (.real .nonneg)) (m, envX) =
        envX := Env.tabulate_get Carrier.Base.base envX
    rw [hEnv] at hRen
    exact hRen
  have reading : weakSlice.kernel (m, (x, encode a)) =
      Ch.Meaning.FirstOrder.Values.lawMeasure .sfin zFO
        (Ch.Meaning.Space.Monad.Laws.embed .sfin (Ch.Meaning.Space.Types.space Z)
          (Ch.Meaning.Safe.Meaning.meaning (condAns.exhibit.weaken (.real .nonneg)) sourceSafe
            (m, RePPL.Inference.Exact.Encoded.lawEncoding extMeas (a, x)))) := by
    rw [FirstOrderInterpretation.kernel_apply,
      ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
    rfl
  have drawn : samplerSafe.kernel (m, (x, encode a)) =
      Ch.Meaning.FirstOrder.Values.lawMeasure .sfin zFO
        (Ch.Meaning.Space.Monad.Laws.embed .prob (Ch.Meaning.Space.Types.space Z)
          (Ch.Meaning.Safe.Meaning.meaning normAns.exhibit samplerSafe.safe
            (m, RePPL.Inference.Exact.Encoded.lawEncoding extMeas (a, x)))) :=
    (FirstOrderInterpretation.kernel_apply samplerSafe _).trans
      (Ch.Meaning.FirstOrder.Values.lawMeasure_embed .prob zFO _).symm
  have weakReady : Measure.IsNormalizable (weakSlice.kernel (m, (x, encode a))) :=
    hWeakEq.symm ▸ ready
  have viewed : Measure.IsNormalizable
      (Ch.Meaning.FirstOrder.Values.lawMeasure .sfin zFO
        (Ch.Meaning.Space.Monad.Laws.embed .sfin (Ch.Meaning.Space.Types.space Z)
          (Ch.Meaning.Safe.Meaning.meaning (condAns.exhibit.weaken (.real .nonneg)) sourceSafe
            (m, RePPL.Inference.Exact.Encoded.lawEncoding extMeas (a, x))))) :=
    reading ▸ weakReady
  have hMassWeak : weakSlice.kernel (m, (x, encode a)) Set.univ = ENNReal.finite m :=
    (congrArg (fun μ => μ Set.univ) hWeakEq).trans hx
  have held : _ = QuasiBorel.SFinite.rescale _ _ :=
    hSat (m, (a, x))
      ⟨(RePPL.Inference.Exact.Normalized.Kernel.lawMeasure_univ zFO _).symm.trans
          ((congrArg (fun μ => μ Set.univ) reading).symm.trans hMassWeak),
        (RePPL.Inference.Exact.Normalized.Kernel.normalizable_iff zFO _).mp viewed⟩
  have hSamplerNorm : samplerSafe.kernel (m, (x, encode a)) =
      Measure.normalize (weakSlice.kernel (m, (x, encode a))) weakReady :=
    drawn.trans ((congrArg (Ch.Meaning.FirstOrder.Values.lawMeasure .sfin zFO) held).trans
      ((RePPL.Inference.Exact.Normalized.Kernel.lawMeasure_rescale zFO _ viewed).trans
        (Measure.normalize_congr reading.symm _ _)))
  exact hSubKern.trans (hSamplerNorm.trans (Measure.normalize_congr hWeakEq _ _))

end RePPL.Inference.Density.Calibration
