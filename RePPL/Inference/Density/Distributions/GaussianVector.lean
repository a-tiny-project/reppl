module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Measurable.Evidence
public import RePPL.Distributions.GaussianVector.NetworkLaw
public import RePPL.Inference.Exact.Deterministic
import RePPL.Inference.Density.Registry
public import RePPL.Inference.Density.Densities.Gaussian
public import Probability.Analysis.Gaussian.Network.LogDensity
import Probability.Discrete.Nat
meta import Trust.Claim
meta import RePPL.Inference.Density.Registry
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The density of the Gaussian network block

The block's law is the checked law (`value_toGiry`), and the checked law has a
density against the stock reference on `ℕ ⊕ List ℝ` (Probability's
`checkedLaw_eq_withDensity`): one at the failure's position, and the network's
density `∏ᵢ N(xᵢ; μᵢ + ⟨Bᵢ, x⟩, dᵢ)` on a draw of the network's length.

`networkDensity` is that density as Church code over the point and the
block's lists. It folds over the rows the shape pass zips, reading node `i` of
the point from the unread suffix, and calls the Gaussian density formula the
continuous realizers deliver (`GaussianCode.quotient`). Its value is the
checked density (`networkDensity_eval`), and it is jointly measurable because
it is a pure first-order value (`valueMeasurable`).

At a call the density is a Radon-Nikodym certificate over the call's
first-order kernel (`gaussianNetworkCallCertificate`), read from
`gaussianNetwork_call_kernel`. It registers under `@[church]` keyed by
`gaussianNetwork`, since the registry reads a certificate stated over a
`FirstOrderInterpretation`'s kernel, and `derive` answers a call's density
request with it.

The log density is `-(n log 2π + Σᵢ log dᵢ)/2 - Σᵢ rᵢ²/(2dᵢ)` with residuals
`rᵢ = xᵢ - μᵢ - ⟨Bᵢ, x⟩` (Probability's `Network.log_density`).
`networkLogDensity` is that Church code, a tagged claim with no registry kind.
-/

set_option autoImplicit false

namespace RePPL.Inference.Density.Distributions.GaussianVector

open RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Carrier RePPL.Ch.Syntax.Countable RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.Space.Comparison (toAtomic)
open RePPL.Ch.Meaning.FirstOrder.Values (toAtomic_measurable)
open RePPL.Ch.Meaning.Space.Types (space)
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation toAtomic_meaning_ofAtomic)
open RePPL.Ch.Meaning.Measurable.Evidence (valueMeasurable)
open RePPL.Inference.Core.Request RePPL.Inference.Density.Densities.Gaussian RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Deterministic
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Gaussian (Row Network triangularFailure rowsOf checkedLaw checkedDensity
  checkedReference listVolume listVolumeSFinite conditionals sumBelow sumBelow_succ_left sumBelow_congr)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode denoteEncode_decode)
open RePPL.Distributions.Functions.List (realList reals reals_realList realList_reals reals_length dotFn_reals
  snocFn_reals rowsReals variances variances_length lengthFn_decode)

-- The block's domain, registered at its head, answers every call to it.
attribute [church] NetworkLaw.gaussianNetwork_safe

/-! ### Measurability of pure first-order values -/

section Measurable

variable {context : Ctx}

/-- A substitution of pure first-order values evaluates measurably. -/
theorem arguments_measurable (environment : FirstOrderContext context) :
    {source : Ctx} →
      (sourceEnvironment : FirstOrderContext source) →
      (substitution : RePPL.Ch.Syntax.Binding.Substitution source context) →
      (pure : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar)) →
      MeasurableMap environment.space sourceEnvironment.space (substitution.eval base pure)
  | [], _, _, _ => MeasurableMap.constant _ _ ()
  | _ :: _, sourceEnvironment, substitution, pure =>
      Space.pair_measurable
        (valueMeasurable environment sourceEnvironment.1 (substitution .head) (pure .head))
        (arguments_measurable environment sourceEnvironment.2
          (fun boundVar => substitution (.tail boundVar)) (fun boundVar => pure (.tail boundVar)))

end Measurable

/-! ### The stock reference -/

/-- The stock list measure at one length is the list volume there, read into
real values. -/
theorem listLength_real (count : Nat) :
    (Stock.Discrete.MeasureData.listLength Stock.Real.real count).measure =
      (listVolume count).map (List.map Stock.Real.realLift)
        (Stock.List.listMap_measurable Stock.Real.realLift_measurable) := by
  induction count with
  | zero =>
      show Measure.dirac _ [] = (Measure.dirac _ []).map _ _
      rw [Measure.map_dirac]
      rfl
  | succ count holds =>
      show (Measure.prod Stock.Real.real.measure
            (Stock.Discrete.MeasureData.listLength Stock.Real.real count).measure
            (Stock.Discrete.MeasureData.listLength Stock.Real.real count).finite).map
          _ _ = (Measure.listPower volume volumeSFinite (count + 1)).map _ _
      rw [Measure.listPower_succ,
        Measure.prod_congr_right _ _
          ((listVolumeSFinite count).map _
            (Stock.List.listMap_measurable Stock.Real.realLift_measurable))
          holds,
        Stock.Real.real_eq_map,
        ← Measure.prod_map volume (listVolume count) (listVolumeSFinite count) Stock.Real.realLift
          (List.map Stock.Real.realLift) Stock.Real.realLift_measurable
          (Stock.List.listMap_measurable Stock.Real.realLift_measurable),
        Measure.map_comp, Measure.map_comp]
      rfl

/-- The stock reference on lists of reals is the list volume of every length,
read into list values. -/
theorem stock_list :
    ((Stock.infer (.list (.real .all))).get rfl).stock.measure =
      (Measure.sum listVolume).map realList NetworkLaw.realList_measurable := by
  have decoded :=
    Stock.List.infer_list_decode (element := .real .all) ⟨.real .all, Stock.Real.refined .all⟩ rfl
  have recovered : ((Stock.infer (.list (.real .all))).get rfl).stock.measure =
      (((Stock.infer (.list (.real .all))).get rfl).stock.measure.map
          (denoteDecode base (.real .all))
          (Stock.List.infer_list_decode_measurable ⟨.real .all, Stock.Real.refined .all⟩ rfl)).map
        (denoteEncode base (.real .all))
        (Stock.List.infer_list_encode_measurable ⟨.real .all, Stock.Real.refined .all⟩) := by
    rw [Measure.map_comp]
    refine (Measure.map_id _).symm.trans (Measure.map_congr_function _ _ _ ?_)
    exact funext fun values => (denoteEncode_decode base (.real .all) values).symm
  rw [recovered, decoded]
  show (Measure.sum fun length =>
        (Stock.Discrete.MeasureData.listLength Stock.Real.real length).measure).map
      _ _ = _
  simp only [listLength_real]
  rw [← Measure.map_sum, Measure.map_comp]
  rfl

/-- The stock reference on the block's answers is the checked reference at
the stock counting measure, read into answer values. -/
theorem stock_result :
    ((Stock.infer RePPL.Distributions.GaussianVector.Network.ResultTy).get rfl).stock.measure =
      (checkedReference (Stock.Discrete.discrete Enumeration.nat).measure).map NetworkLaw.resultList
        NetworkLaw.resultList_measurable := by
  show Measure.add
      ((Stock.Discrete.discrete Enumeration.nat).measure.map Sum.inl (MeasurableMap.inl _ _))
      ((((Stock.infer (.list (.real .all))).get rfl).stock.measure).map Sum.inr
        (MeasurableMap.inr _ _)) = _
  rw [stock_list]
  unfold checkedReference
  simp only [Measure.map_add, Measure.map_comp]
  rfl

/-! ### The density as Church code -/

section Code

open RePPL.Distributions.Functions.List

variable {c : Ctx}

/-- The Gaussian density formula at a point, a mean and a positive variance. -/
def gaussianAt (point mean : Val c (.real .all)) (variance : Val c (.real .positive)) :
    Val c (.real .nonneg) :=
  ch% toNNReal ((fun observation center spread => GaussianCode.quotient : ℝ → ℝ → ℝ>0 → ℝ>0) point mean variance)

/-- `∏ᵢ N(xᵢ; μᵢ + ⟨Bᵢ, x⟩, dᵢ)` over rows, reading node `i` from the unread
suffix of `x`. -/
ch def conditionalsFn over c ⊢ List RePPL.Distributions.GaussianVector.Network.RowTy → List ℝ → ℝ≥0 :=
  fun rows values =>
    (foldr (fun row rest unread =>
      gaussianAt (headOf unread) (row.1 + dotFn row.2.1 values) row.2.2 * rest (tailOf unread))
      (fun unread => (1 : ℝ≥0)) rows : List ℝ → ℝ≥0) values

theorem gaussianAt_eval (point mean : Val c (.real .all)) (variance : Val c (.real .positive))
    (pure : Pure (gaussianAt point mean variance)) (env : Env base c) :
    ((gaussianAt point mean variance).eval base pure env) =
      Analysis.Gaussian.density (mean.eval base (Pure.right (Pure.left pure)) env).val
        (variance.eval base (Pure.right pure) env).val
        (point.eval base (Pure.right (Pure.left (Pure.left pure))) env).val := by
  revert pure
  unfold gaussianAt
  intro pure
  simp only [phrase_eval]
  exact GaussianCode.quotient_eval _ _ _ env

/-- A fold whose step multiplies node `i`'s conditional, read from the unread
suffix, into the rest is the product of the conditionals from row `i` on. -/
private theorem conditionals_fold (values : List Carrier)
    (step : RePPL.Distributions.GaussianVector.Network.RowTy.denote base →
      ((Ty.list (.real .all)).denote base → base.Refined .nonneg) →
      (Ty.list (.real .all)).denote base →
      base.Refined .nonneg)
    (init : (Ty.list (.real .all)).denote base → base.Refined .nonneg)
    (initial : ∀ unread, (init unread) = NNReal.one)
    (stepping : ∀ row rest (suffix : List Carrier),
      (step row rest (realList suffix)) =
        NNReal.mul
          (Analysis.Gaussian.density ((NetworkLaw.toRow row).mean values)
            (NetworkLaw.toRow row).variance (suffix.headD zero))
          ((rest (realList suffix.tail)))) :
    ∀ (rows : List (RePPL.Distributions.GaussianVector.Network.RowTy.denote base)) (index : Nat),
      (rows.foldr step init (realList (values.drop index))) =
        conditionals (rows.map NetworkLaw.toRow) index values
  | [], _ => initial _
  | row :: rows, index => by
      rw [List.foldr_cons, stepping, List.tail_drop,
        conditionals_fold values step init initial stepping rows (index + 1), List.map_cons,
        conditionals]
      congr 1
      unfold Row.density
      rw [entry_eq_headD]

theorem conditionalsFn_eval (pure : Pure (conditionalsFn (c := c))) (env : Env base c)
    (rows : (Ty.list RePPL.Distributions.GaussianVector.Network.RowTy).denote base) (values : (Ty.list (.real .all)).denote base) :
    ((conditionalsFn (c := c)).eval base pure env rows values) =
      conditionals ((denoteDecode base RePPL.Distributions.GaussianVector.Network.RowTy rows).map NetworkLaw.toRow) 0
        (reals values) := by
  obtain ⟨list, rfl⟩ : ∃ list, values = realList list := ⟨_, (realList_reals values).symm⟩
  obtain ⟨rowList, rfl⟩ : ∃ rowList, rows = denoteEncode base RePPL.Distributions.GaussianVector.Network.RowTy rowList :=
    ⟨_, (denoteEncode_decode base RePPL.Distributions.GaussianVector.Network.RowTy rows).symm⟩
  revert pure
  unfold conditionalsFn
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode, reals_realList]
  refine conditionals_fold list _ _ (fun _ => NNReal.ofRat_one) (fun row rest suffix => ?_) rowList
    0
  rw [nonnegative_mul_eval, gaussianAt_eval]
  simp only [phrase_eval, Var.get, BinaryOp.eval, headOf_eval, tailOf_eval, decode_realList,
    List.map_map, dotFn_reals, reals_realList]
  rw [show (Subtype.val ∘ Stock.Real.realLift : Carrier → Carrier) = id from rfl, List.map_id,
    ← List.map_tail, encode_realLift]
  rfl

end Code

/-! ### The checked density as Church code -/

open RePPL.Distributions.Functions.List in
/-- The checked density over the point and the block's lists: one at the
failure's position, and the network's density on a draw of its length. -/
@[trust_claim] ch def networkDensity (mean : List ℝ) (coefficients : List (List ℝ))
    (variances : List ℝ>0) (point : RePPL.Distributions.GaussianVector.Network.ResultTy) ⊢ ℝ≥0 :=
  match Network.networkRows? with
  | inl position =>
      match point with
      | inl index => if index == position then 1 else 0
      | inr values => 0
  | inr rows =>
      match point with
      | inl index => 0
      | inr values =>
          if lengthFn values == lengthFn rows then conditionalsFn rows values else 0

theorem networkRows?_pure : Pure Network.networkRows? := rfl

theorem networkRows?_weaken_eval {bound : Ty} (pure : Pure (Network.networkRows?.weaken bound))
    (point : bound.denote base) (raw : Env base Network.NetworkCtx) :
    (Network.networkRows?.weaken bound).eval base pure (point, raw) =
      Network.networkRows?.eval base networkRows?_pure raw := by
  show (Network.networkRows?.rename (Renaming.weaken bound)).eval base pure (point, raw) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken]

/-- The Church density is the checked density at the lists the raw values
read as. -/
@[trust_claim] theorem networkDensity_eval (pure : Pure networkDensity)
    (point : RePPL.Distributions.GaussianVector.Network.ResultTy.denote base) (raw : Env base Network.NetworkCtx) :
    ENNReal.finite (networkDensity.eval base pure (point, raw)) =
      checkedDensity (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1)
        (NetworkLaw.variances_positive _) (Sum.map id reals point) := by
  revert pure
  unfold networkDensity
  intro pure
  simp only [phrase_eval, Var.get, networkRows?_weaken_eval]
  unfold checkedDensity
  cases found : triangularFailure (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) with
  | some position =>
      rw [NetworkLaw.networkRows?_failure networkRows?_pure raw found,
        Probability.Analysis.Gaussian.Network.check_failure _ found]
      cases point with
      | inl index =>
          simp only [BinaryOp.eval, Sum.elim_inl, Sum.map_inl, id_eq, Probability.Discrete.Nat.beq_decide]
          by_cases same : index = position
          · simp only [same, decide_true, ↓reduceIte]
            exact congrArg ENNReal.finite NNReal.ofRat_one
          · simp only [same, decide_false, ↓reduceIte]
            exact congrArg ENNReal.finite NNReal.ofRat_zero
      | inr values =>
          simp only [Sum.elim_inr, Sum.map_inr]
          exact congrArg ENNReal.finite NNReal.ofRat_zero
  | none =>
      have shaped := Probability.Analysis.Gaussian.triangularFailure_none.mp found
      obtain ⟨rows, evaluated, zipped⟩ := NetworkLaw.networkRows?_shaped networkRows?_pure raw shaped
      rw [evaluated, Probability.Analysis.Gaussian.Network.check_shaped _ shaped]
      cases point with
      | inl index =>
          simp only [Sum.elim_inl, Sum.map_inl]
          exact congrArg ENNReal.finite NNReal.ofRat_zero
      | inr values =>
          simp only [Sum.elim_inr, Sum.map_inr, BinaryOp.eval, Probability.Discrete.Nat.beq_decide, lengthFn_decode]
          have rowsEqual : (Network.ofLists (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1)
                shaped (NetworkLaw.variances_positive _)).rows =
              (denoteDecode base RePPL.Distributions.GaussianVector.Network.RowTy rows).map NetworkLaw.toRow := zipped.symm
          unfold Network.density Network.length
          rw [rowsEqual, List.length_map, reals_length]
          by_cases counted : (denoteDecode base (.real .all) values).length =
              (denoteDecode base RePPL.Distributions.GaussianVector.Network.RowTy rows).length
          · simp only [counted, decide_true, ↓reduceIte]
            exact congrArg ENNReal.finite (conditionalsFn_eval _ _ _ _)
          · simp only [counted, decide_false, ↓reduceIte]
            exact congrArg ENNReal.finite NNReal.ofRat_zero

/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The checked density at the lists a call's arguments evaluate to. -/
noncomputable def callDensity
    (substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context)
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar))
    (encode : α → Env base context) : α → RePPL.Distributions.GaussianVector.Network.ResultTy.denote base → ENNReal :=
  fun parameter point =>
    ENNReal.finite
      (networkDensity.eval base rfl (point, substitution.eval base pure (encode parameter)))

/-- A call's density is jointly measurable: it is a pure first-order value at
measurably evaluated arguments. -/
theorem callDensity_measurable
    (substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context)
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source NetworkLaw.resultCarrier.space)
      (fun pair => callDensity substitution pure encode pair.1 pair.2) := by
  have code : ValueMeasurable
      (FirstOrderContext.cons NetworkLaw.resultCarrier NetworkLaw.networkCarrier) (.real .nonneg)
      networkDensity rfl :=
    valueMeasurable (FirstOrderContext.cons NetworkLaw.resultCarrier NetworkLaw.networkCarrier)
      (.real .nonneg) networkDensity rfl
  have arguments :=
    @arguments_measurable _ environment _ NetworkLaw.networkCarrier substitution pure
  have inputs : MeasurableMap (Space.product source NetworkLaw.resultCarrier.space)
      (FirstOrderContext.cons NetworkLaw.resultCarrier NetworkLaw.networkCarrier).space
      (fun pair => (pair.2, substitution.eval base pure (encode pair.1))) :=
    Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp arguments (MeasurableMap.comp measurable (Space.first_measurable _ _)))
  refine ENNRealMeasurable.of_measurableMap ?_
  intro set measurableSet
  exact inputs
    (code ((MeasurableMap.identity _) (Probability.Measure.Real.finite_measurable measurableSet)))

/-- The density of `gaussianNetwork` at a call against the stock reference on
`ℕ ⊕ List ℝ`, at every encoded point. It reads the call's kernel through
`gaussianNetwork_call_kernel`. -/
@[church, trust_claim] noncomputable def gaussianNetworkCallCertificate
    {substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar))
    (meaning : FirstOrderInterpretation environment NetworkLaw.resultCarrier
      (RePPL.Distributions.GaussianVector.Network.gaussianNetwork.subst substitution))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (meaning.kernel.precomp encode measurable)
      (Stock.stockReference source NetworkLaw.resultCarrier rfl) where
  density := callDensity substitution pure encode
  density_measurable := callDensity_measurable substitution pure encode measurable
  reconstruct parameter := by
    show meaning.kernel (encode parameter) =
      (((Stock.infer RePPL.Distributions.GaussianVector.Network.ResultTy).get rfl).stock.measure).withDensity
        (callDensity substitution pure encode parameter)
    have densityMeasurable : ENNRealMeasurable NetworkLaw.resultCarrier.space
        (callDensity substitution pure encode parameter) :=
      have pairing : MeasurableMap NetworkLaw.resultCarrier.space
          (Space.product source NetworkLaw.resultCarrier.space) (fun point => (parameter, point)) :=
        Space.pair_measurable (MeasurableMap.constant _ _ parameter) (MeasurableMap.identity _)
      fun threshold =>
        pairing (callDensity_measurable substitution pure encode measurable threshold)
    have pointwise : checkedDensity (reals (substitution.eval base pure (encode parameter)).2.2.1)
          (rowsReals (substitution.eval base pure (encode parameter)).2.1)
          (variances (substitution.eval base pure (encode parameter)).1)
          (NetworkLaw.variances_positive _) =
        fun point =>
          callDensity substitution pure encode parameter (NetworkLaw.resultList point) := by
      funext point
      unfold callDensity
      rw [networkDensity_eval rfl]
      cases point with
      | inl index => rfl
      | inr values => simp only [NetworkLaw.resultList, Sum.map_inr, reals_realList]
    rw [NetworkLaw.gaussianNetwork_call_kernel pure meaning, stock_result]
    unfold NetworkLaw.checkedAt
    rw [Probability.Analysis.Gaussian.checkedLaw_eq_withDensity _
        (Stock.Discrete.discrete_singleton Enumeration.nat),
      pointwise]
    exact Measure.map_withDensity _ NetworkLaw.resultList NetworkLaw.resultList_measurable
      densityMeasurable

/-- Each entry of a call's substitution, lifted past the point, is pure. -/
theorem lift_pure {substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar)) :
    ∀ {ty : Ty} (boundVar : Var (RePPL.Distributions.GaussianVector.Network.ResultTy :: Network.NetworkCtx) ty),
      Pure
        ((substitution.lift : RePPL.Ch.Syntax.Binding.Substitution
            (RePPL.Distributions.GaussianVector.Network.ResultTy :: Network.NetworkCtx) (RePPL.Distributions.GaussianVector.Network.ResultTy :: context))
          boundVar)
  | _, .head => rfl
  | _, .tail boundVar => ((substitution boundVar).admitted_rename _).trans (pure boundVar)

/-- The density at a call as a delivered value: `networkDensity` with the
call's arguments substituted beneath the point. -/
@[trust_claim] noncomputable def callDensityValue
    {substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar)) :
    ChurchValue (FirstOrderContext.cons NetworkLaw.resultCarrier environment) (.real .nonneg) where
  value := networkDensity.subst substitution.lift
  evidence := ⟨subst_pure rfl _ (lift_pure pure), valueMeasurable _ _ _ _⟩

/-- A call's density as Church code: `callDensityValue`, returned. -/
@[church, macro_inline, trust_claim]
noncomputable def gaussianNetworkCallRealizer
    {substitution : RePPL.Ch.Syntax.Binding.Substitution Network.NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var Network.NetworkCtx ty), Pure (substitution boundVar))
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment NetworkLaw.resultCarrier encode)
      (callDensity substitution pure encode) :=
  densityCodeRealizer (callDensityValue (environment := environment) pure).toCode
    (fun pair =>
      (callDensityValue (environment := environment) pure).eval (densityEncode encode pair))
    ((callDensityValue pure).toCode_realizes fun _ => rfl) (fun parameter point => by
      have read := eval_subst_pure (value := networkDensity) rfl substitution.lift (lift_pure pure)
        (subst_pure rfl _ (lift_pure pure)) (point, encode parameter)
      rw [RePPL.Ch.Syntax.Binding.Substitution.eval_lift base substitution pure] at read
      exact congrArg ENNReal.finite read)

end Call

/-! ### The log density -/

section Log

open RePPL.Distributions.Functions.List

variable {c : Ctx}

/-- Node `i`'s share of the log density, `-(rᵢ²/dᵢ)/2 - (log 2π + log dᵢ)/2`,
with the residual `rᵢ = xᵢ - μᵢ - ⟨Bᵢ, x⟩` read from the unread suffix.
Context: unread, rest, row, x. -/
def logTerm {rest : Ty} :
    Val (.list (.real .all) :: rest :: RePPL.Distributions.GaussianVector.Network.RowTy :: .list (.real .all) :: c) (.real .all) :=
  let row : Val (.list (.real .all) :: rest :: RePPL.Distributions.GaussianVector.Network.RowTy :: .list (.real .all) :: c)
      RePPL.Distributions.GaussianVector.Network.RowTy := ch% values, row, rest, unread ⊢ row
  let residual : Val (.list (.real .all) :: rest :: RePPL.Distributions.GaussianVector.Network.RowTy :: .list (.real .all) :: c)
      (.real .all) := ch% values, row, rest, unread ⊢ headOf unread - (row.1 + dotFn row.2.1 values)
  ch% -(residual * residual / row.2.2 / (2 : ℝ>0)) -
    (log ((2 : ℝ>0) * π) + log row.2.2) / (2 : ℝ>0)

/-- The sum of the nodes' shares over rows, reading node `i` of `x` from the
unread suffix. -/
ch def logTermsFn over c ⊢ List RePPL.Distributions.GaussianVector.Network.RowTy → List ℝ → ℝ :=
  fun rows values =>
    (foldr (fun row rest unread => logTerm + rest (tailOf unread))
      (fun unread => (0 : ℝ)) rows : List ℝ → ℝ) values

/-- Node `i`'s share of the log density at its row and value. -/
noncomputable def logShare (row : Row) (values : List Carrier) (value : Carrier) : Carrier :=
  sub
    (neg (div (div (mul (sub value (row.mean values)) (sub value (row.mean values))) row.variance)
      (selection.ofRat 2)))
    (div
      (add (Analysis.Logarithm.logIntegral (mul (selection.ofRat 2) Analysis.pi))
        (Analysis.Logarithm.logIntegral row.variance))
      (selection.ofRat 2))

/-- The shares of rows `0, 1, …` at nodes `start, start + 1, …` of `x`. -/
noncomputable def shares (rows : List Row) (values : List Carrier) (start : Nat) : Carrier :=
  sumBelow rows.length fun index =>
    match rows[index]? with
    | some row => logShare row values (Analysis.Gaussian.entry values (start + index))
    | none => zero

/-- A fold whose step adds node `i`'s share, read from the unread suffix, to
the rest sums the shares from row `i` on. -/
private theorem shares_fold (values : List Carrier)
    (step : RePPL.Distributions.GaussianVector.Network.RowTy.denote base →
      ((Ty.list (.real .all)).denote base → base.Refined .all) →
      (Ty.list (.real .all)).denote base →
      base.Refined .all)
    (init : (Ty.list (.real .all)).denote base → base.Refined .all)
    (initial : ∀ unread, (init unread).val = zero)
    (stepping : ∀ row rest (suffix : List Carrier),
      (step row rest (realList suffix)).val =
        add (logShare (NetworkLaw.toRow row) values (suffix.headD zero))
          (rest (realList suffix.tail)).val) :
    ∀ (rows : List (RePPL.Distributions.GaussianVector.Network.RowTy.denote base)) (start : Nat),
      (rows.foldr step init (realList (values.drop start))).val =
        shares (rows.map NetworkLaw.toRow) values start
  | [], _ => initial _
  | row :: rows, start => by
      rw [List.foldr_cons, stepping, List.tail_drop,
        shares_fold values step init initial stepping rows (start + 1)]
      simp only [shares, List.map_cons, List.length_cons]
      rw [sumBelow_succ_left]
      congr 1
      · simp only [List.getElem?_cons_zero, Nat.add_zero, entry_eq_headD]
      · apply sumBelow_congr
        intro index _
        simp only [List.getElem?_cons_succ]
        rw [show start + 1 + index = start + (index + 1) by omega]

theorem logTermsFn_eval (pure : Pure (logTermsFn (c := c))) (env : Env base c)
    (rows : (Ty.list RePPL.Distributions.GaussianVector.Network.RowTy).denote base) (values : (Ty.list (.real .all)).denote base) :
    ((logTermsFn (c := c)).eval base pure env rows values).val =
      shares ((denoteDecode base RePPL.Distributions.GaussianVector.Network.RowTy rows).map NetworkLaw.toRow) (reals values) 0 := by
  obtain ⟨list, rfl⟩ : ∃ list, values = realList list := ⟨_, (realList_reals values).symm⟩
  obtain ⟨rowList, rfl⟩ : ∃ rowList, rows = denoteEncode base RePPL.Distributions.GaussianVector.Network.RowTy rowList :=
    ⟨_, (denoteEncode_decode base RePPL.Distributions.GaussianVector.Network.RowTy rows).symm⟩
  revert pure
  unfold logTermsFn logTerm
  intro pure
  have parts := (Surface.Derived.List.foldValue_pure_iff _ _ _).mp
    (Pure.left (Pure.right (Pure.right (Pure.right (Pure.right pure)))))
  simp only [phrase_eval, Ty.share]
  rw [Surface.Derived.ListLaw.eval_foldValue base parts.1 parts.2.1 parts.2.2]
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode, reals_realList]
  refine shares_fold list _ _ (fun _ => rat_zero) (fun row rest suffix => ?_) rowList 0
  simp only [phrase_eval, Var.get, BinaryOp.eval, headOf_eval, tailOf_eval, decode_realList,
    List.map_map, dotFn_reals, reals_realList]
  rw [show (Subtype.val ∘ Stock.Real.realLift : Carrier → Carrier) = id from rfl, List.map_id,
    ← List.map_tail, encode_realLift]
  rfl

/-- At a list of its length, the shares from node zero sum to a network's log
density. -/
theorem shares_log_density (network : Network) (values : List Carrier)
    (length : values.length = network.length) :
    shares network.rows values 0 =
      Analysis.Logarithm.logIntegral (network.density values).toReal := by
  rw [Network.log_density network values length, Network.logNormalizer,
    ← Analysis.Gaussian.sumBelow_halves]
  apply sumBelow_congr
  intro index below
  have found : network.rows[index]? = some network.rows[index] := List.getElem?_eq_getElem below
  have variance : Analysis.Gaussian.entry network.variance index =
      network.rows[index].variance := by
    simp [Analysis.Gaussian.entry, Network.variance, List.getD_eq_getElem?_getD, found]
  have residual : network.residual values index =
      sub (Analysis.Gaussian.entry values index) (network.rows[index].mean values) := by
    unfold Network.residual
    rw [found]
  simp only [found, Nat.zero_add]
  rw [variance, residual]
  rfl

end Log

open RePPL.Distributions.Functions.List in
/-- The log density over a point `x` and the block's lists: the shares of the
zipped rows, and zero on lists that are not a network. -/
@[trust_claim] ch def networkLogDensity (mean : List ℝ) (coefficients : List (List ℝ))
    (variances : List ℝ>0) (values : List ℝ) ⊢ ℝ :=
  match Network.networkRows? with
  | inl failure => 0
  | inr rows => logTermsFn rows values

/-- On a network, the Church log density at a list of the network's length is
the logarithm of its density. -/
@[trust_claim] theorem networkLogDensity_eval (pure : Pure networkLogDensity)
    (values : (Ty.list (.real .all)).denote base) (raw : Env base Network.NetworkCtx)
    (shaped : Probability.Analysis.Gaussian.Shaped (reals raw.2.2.1) (rowsReals raw.2.1)
      (variances raw.1))
    (length : (reals values).length =
      (Network.ofLists (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) shaped
        (NetworkLaw.variances_positive _)).length) :
    (networkLogDensity.eval base pure (values, raw)).val =
      Analysis.Logarithm.logIntegral
        ((Network.ofLists (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) shaped
            (NetworkLaw.variances_positive _)).density
          (reals values)).toReal := by
  revert pure
  unfold networkLogDensity
  intro pure
  simp only [phrase_eval, Var.get, networkRows?_weaken_eval]
  obtain ⟨rows, evaluated, zipped⟩ := NetworkLaw.networkRows?_shaped networkRows?_pure raw shaped
  rw [evaluated]
  simp only [logTermsFn_eval]
  have rowsEqual : (Network.ofLists (reals raw.2.2.1) (rowsReals raw.2.1) (variances raw.1) shaped
        (NetworkLaw.variances_positive _)).rows =
      (denoteDecode base RePPL.Distributions.GaussianVector.Network.RowTy rows).map NetworkLaw.toRow := zipped.symm
  rw [← rowsEqual]
  exact shares_log_density _ _ length

end RePPL.Inference.Density.Distributions.GaussianVector

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
