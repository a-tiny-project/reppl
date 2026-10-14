import RePPL.Distributions.GaussianVector.NetworkLaw
import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Registry
import RePPL.Ag.Continuous.Gaussian
import RePPL.Ch.Stock
import Problib.Analysis.Gaussian.Network.LogDensity
import Trust.Claim

/-! # The density of the Gaussian network block

The block's law is the checked law (`value_toGiry`), and the checked law has a
density against the stock reference on `ℕ ⊕ List ℝ` (Problib's
`checkedLaw_eq_withDensity`): one at the failure's position, and the network's
density `∏ᵢ N(xᵢ; μᵢ + ⟨Bᵢ, x⟩, dᵢ)` on a draw of the network's length.

`networkDensity` is that density as Church code over the point and the
block's lists. It folds over the rows the shape pass zips, reading node `i` of
the point from the unread suffix, and calls the Gaussian density formula the
continuous realizers deliver (`GaussianCode.quotient`). Its value is the
checked density (`networkDensity_eval`), and it is jointly measurable because
it is a pure first-order value (`eval_measurable`).

At a call the density is a Radon-Nikodym certificate over the call's
first-order kernel (`gaussianNetworkCallCertificate`), read from
`gaussianNetwork_call_kernel`. It registers under `@[church]` keyed by
`gaussianNetwork`, since the registry reads a certificate stated over a
`FirstOrderInterpretation`'s kernel, and `derive` answers a call's density
request with it.

The log density is `-(n log 2π + Σᵢ log dᵢ)/2 - Σᵢ rᵢ²/(2dᵢ)` with residuals
`rᵢ = xᵢ - μᵢ - ⟨Bᵢ, x⟩` (Problib's `Network.log_density`).
`networkLogDensity` is that Church code, a tagged claim with no registry kind.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable FirstOrderInterpretation toAtomic
  toAtomic_measurable toAtomic_interpret_ofAtomic space)
open RePPL.Ag RePPL.Ag.Continuous
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind
open Problib.Analysis.Gaussian (Row Network triangularFailure rowsOf checkedLaw checkedDensity
  checkedReference listVolume conditionals sumBelow sumBelow_succ_left sumBelow_congr)

-- The block's domain, registered at its head, answers every call to it.
attribute [church] gaussianNetwork_interpretable

/-! ### Measurability of pure first-order values -/

section Measurable

variable {context : Ctx}

/-- The raw environment carries measurably to its quasi-Borel environment. -/
private theorem ofAtomicEnvironment_measurable (environment : FirstOrderContext context) :
    MeasurableMap environment.space (QuasiBorel.Space.toMeasurable (HigherOrder.environment context))
      (HigherOrder.ofAtomicEnvironmentHom environment) := by
  intro region measurable
  have measured : (QuasiBorel.Space.ofMeasurable Measure.Real.borel environment.space).toMeasurable.Measurable
      (Set.preimage (HigherOrder.ofAtomicEnvironmentHom environment) region) :=
    (HigherOrder.ofAtomicEnvironmentHom environment).toMeasurable measurable
  rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real
    (HigherOrder.context_standardBorel environment)] at measured
  exact measured

/-- A pure first-order value evaluates measurably: its raw evaluation is its
quasi-Borel meaning between the carried environments. -/
theorem eval_measurable {ty : Ty} (environment : FirstOrderContext context) (result : FirstOrder ty)
    (value : context ⊢ ty) (pure : Pure value) :
    ValueMeasurable environment result value pure := by
  have interpretable : Interpretable value := Interpretable.of_pure pure
  have equal : value.eval base pure = fun raw =>
      toAtomic result (interpret value interpretable (HigherOrder.ofAtomicEnvironmentHom environment raw)) := by
    funext raw
    exact (toAtomic_interpret_ofAtomic environment result value pure interpretable raw).symm
  unfold ValueMeasurable
  rw [equal]
  intro set measurable
  exact ofAtomicEnvironment_measurable environment
    ((interpret value interpretable).toMeasurable (toAtomic_measurable result measurable))

/-- A substitution of pure first-order values evaluates measurably. -/
theorem arguments_measurable (environment : FirstOrderContext context) :
    {source : Ctx} → (sourceEnvironment : FirstOrderContext source) →
    (substitution : RePPL.Ch.Substitution source context) →
    (pure : ∀ {ty : Ty} (boundVar : Var source ty), Pure (substitution boundVar)) →
    MeasurableMap environment.space sourceEnvironment.space (substitution.eval base pure)
  | [], _, _, _ => MeasurableMap.constant _ _ ()
  | _ :: _, sourceEnvironment, substitution, pure =>
      Space.pair_measurable
        (eval_measurable environment sourceEnvironment.1 (substitution .head) (pure .head))
        (arguments_measurable environment sourceEnvironment.2
          (fun boundVar => substitution (.tail boundVar)) (fun boundVar => pure (.tail boundVar)))

end Measurable

/-! ### The stock reference -/

/-- The stock list measure at one length is the list volume there. -/
theorem listLength_real (count : Nat) :
    Stock.MeasureData.listLength Stock.real count =
      ⟨listVolume count, (Measure.listPowerWithFinite volume volumeSFinite count).2⟩ := by
  induction count with
  | zero => rfl
  | succ count holds =>
      show (Stock.real.product (Stock.MeasureData.listLength Stock.real count)).map _ _ = _
      rw [holds]
      rfl

/-- The stock reference on the block's answers is the checked reference at
the stock counting measure. -/
theorem stock_result :
    ((Stock.infer ResultTy).get rfl).stock.measure =
      checkedReference (Stock.discrete Enumeration.nat).measure := by
  show Measure.add _ _ = _
  unfold checkedReference
  congr 1
  show (Measure.sum fun length => (Stock.MeasureData.listLength Stock.real length).measure).map _ _ = _
  simp only [listLength_real]


/-! ### The density as Church code -/

section Code

open RePPL.Functions

variable {c : Ctx}

/-- The Gaussian density formula at a point, a mean and a positive variance. -/
def gaussianAt (point mean : Val c .real) (variance : Val c .positive) : Val c .nnreal :=
  .positiveToNNReal
    (.app (.app (.app (.lam (.lam (.lam GaussianCode.quotient))) point) mean) variance)

/-- `∏ᵢ N(xᵢ; μᵢ + ⟨Bᵢ, x⟩, dᵢ)` over rows, reading node `i` from the unread
suffix of `x`. -/
def conditionalsFn : Val c (.arrow (.list RowTy) (.arrow (.list .real) .nnreal)) :=
  .lam (.lam
    -- context: x, rows
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: unread, rest, row, x, rows
        (.nnrealMul
          (gaussianAt (headOf (.var .head))
            (.realAdd (.projectFirst (.var (.tail (.tail .head))))
              (.app (.app dotFn (.projectFirst (.projectSecond (.var (.tail (.tail .head))))))
                (.var (.tail (.tail (.tail .head))))))
            (.projectSecond (.projectSecond (.var (.tail (.tail .head))))))
          (.app (.var (.tail .head)) (tailOf (.var .head)))))))
      (.lam (.nnrat 1)) (.var (.tail .head))) (.var .head)))

theorem gaussianAt_eval (point mean : Val c .real) (variance : Val c .positive)
    (pure : Pure (gaussianAt point mean variance)) (env : Env base c) :
    (gaussianAt point mean variance).eval base pure env =
      Analysis.Gaussian.density (mean.eval base (Pure.right (Pure.left pure)) env)
        (variance.eval base (Pure.right pure) env).val
        (point.eval base (Pure.right (Pure.left (Pure.left pure))) env) := by
  revert pure
  unfold gaussianAt
  intro pure
  simp only [Phrase.eval]
  exact GaussianCode.quotient_eval _ _ _ env

theorem nnrealLiteral_one : base.nnrealLiteral 1 = NNReal.one := NNReal.ofRat_one

theorem nnrealLiteral_zero : base.nnrealLiteral 0 = NNReal.zero := NNReal.ofRat_zero

/-- Reading node `i` from the suffix of `x` after `i` nodes is the product of
the conditionals from row `i` on. -/
private theorem conditionals_along (values : List Carrier) :
    ∀ (rows : List (RowTy.denote base)) (index : Nat),
      rows.foldr (fun row rest unread => NNReal.mul
          (Analysis.Gaussian.density (add row.1 (Analysis.Gaussian.dot row.2.1 values)) row.2.2.val
            (unread.headD zero))
          (rest unread.tail))
        (fun _ => NNReal.one) (values.drop index) =
      conditionals (rows.map toRow) index values
  | [], _ => rfl
  | row :: rows, index => by
      simp only [List.foldr_cons, List.map_cons, conditionals]
      rw [List.tail_drop, conditionals_along values rows (index + 1)]
      congr 1
      unfold Row.density Row.mean
      rw [entry_eq_headD]
      rfl

theorem conditionalsFn_eval (pure : Pure (conditionalsFn (c := c))) (env : Env base c)
    (rows : List (RowTy.denote base)) (values : List Carrier) :
    (conditionalsFn (c := c)).eval base pure env rows values =
      conditionals (rows.map toRow) 0 values := by
  revert pure
  unfold conditionalsFn
  intro pure
  simp only [Phrase.eval, Var.get, headOf_eval, tailOf_eval, gaussianAt_eval, dotFn_eval,
    nnrealLiteral_one]
  exact conditionals_along values rows 0

end Code


/-! ### The checked density as Church code -/

open RePPL.Functions in
/-- The checked density over the point and the block's lists: one at the
failure's position, and the network's density on a draw of its length. -/
@[trust_claim] def networkDensity : Val (ResultTy :: NetworkCtx) .nnreal :=
  .valueSumCases (networkRows?.weaken ResultTy)
    -- context: position, point, d, B, μ
    (.valueSumCases (.var (.tail .head))
      (.ite (.natEq (.var .head) (.var (.tail .head))) (.nnrat 1) (.nnrat 0))
      (.nnrat 0))
    -- context: rows, point, d, B, μ
    (.valueSumCases (.var (.tail .head))
      (.nnrat 0)
      -- context: x, rows, point, d, B, μ
      (.ite (.natEq (.app lengthFn (.var .head)) (.app lengthFn (.var (.tail .head))))
        (.app (.app conditionalsFn (.var (.tail .head))) (.var .head))
        (.nnrat 0)))

theorem networkRows?_pure : Pure networkRows? := rfl

theorem networkRows?_weaken_eval {bound : Ty} (pure : Pure (networkRows?.weaken bound))
    (point : bound.denote base) (raw : Env base NetworkCtx) :
    (networkRows?.weaken bound).eval base pure (point, raw) =
      networkRows?.eval base networkRows?_pure raw := by
  show (networkRows?.rename (Renaming.weaken bound)).eval base pure (point, raw) = _
  rw [Phrase.eval_rename]
  simp only [JDen.comap, Renaming.eval_weaken]

/-- The Church density is the checked density at the raw lists. -/
@[trust_claim] theorem networkDensity_eval (pure : Pure networkDensity)
    (point : ResultTy.denote base) (raw : Env base NetworkCtx) :
    ENNReal.finite (networkDensity.eval base pure (point, raw)) =
      checkedDensity raw.2.2.1 raw.2.1 (variances raw.1) (variances_positive _) point := by
  revert pure
  unfold networkDensity
  intro pure
  simp only [Phrase.eval, Var.get, networkRows?_weaken_eval]
  unfold checkedDensity
  cases found : triangularFailure raw.2.2.1 raw.2.1 (variances raw.1) with
  | some position =>
      rw [networkRows?_failure networkRows?_pure raw found,
        Problib.Analysis.Gaussian.Network.check_failure _ found]
      cases point with
      | inl index =>
          simp only [BinaryOp.eval, Sum.elim_inl, natBeq]
          by_cases same : index = position
          · simp only [same, decide_true, ↓reduceIte, nnrealLiteral_one]
            rfl
          · simp only [same, decide_false, ↓reduceIte, nnrealLiteral_zero]
            rfl
      | inr values =>
          simp only [Sum.elim_inr, nnrealLiteral_zero]
          rfl
  | none =>
      have shaped := Problib.Analysis.Gaussian.triangularFailure_none.mp found
      obtain ⟨rows, evaluated, zipped⟩ := networkRows?_shaped networkRows?_pure raw shaped
      rw [evaluated, Problib.Analysis.Gaussian.Network.check_shaped _ shaped]
      cases point with
      | inl index =>
          simp only [Sum.elim_inl, nnrealLiteral_zero]
          rfl
      | inr values =>
          simp only [Sum.elim_inr, BinaryOp.eval, natBeq, Functions.lengthFn_eval, conditionalsFn_eval]
          have rowsEqual : (Network.ofLists raw.2.2.1 raw.2.1 (variances raw.1) shaped
              (variances_positive _)).rows = rows.map toRow := zipped.symm
          unfold Network.density Network.length
          rw [rowsEqual, List.length_map]
          by_cases counted : values.length = rows.length
          · simp only [counted, decide_true, ↓reduceIte]
          · simp only [counted, decide_false, ↓reduceIte, nnrealLiteral_zero]


/-! ### At a call -/

section Call

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}

/-- The checked density at the lists a call's arguments evaluate to. -/
noncomputable def callDensity (substitution : RePPL.Ch.Substitution NetworkCtx context)
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar))
    (encode : α → Env base context) : α → ResultTy.denote base → ENNReal :=
  fun parameter point =>
    ENNReal.finite (networkDensity.eval base rfl (point, substitution.eval base pure (encode parameter)))

/-- A call's density is jointly measurable: it is a pure first-order value at
measurably evaluated arguments. -/
theorem callDensity_measurable (substitution : RePPL.Ch.Substitution NetworkCtx context)
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    ENNRealMeasurable (Space.product source resultCarrier.space)
      (fun pair => callDensity substitution pure encode pair.1 pair.2) := by
  have code : ValueMeasurable (FirstOrderContext.cons resultCarrier networkCarrier) .nnreal
      networkDensity rfl :=
    eval_measurable (FirstOrderContext.cons resultCarrier networkCarrier) .nnreal networkDensity rfl
  have arguments := @arguments_measurable _ environment _ networkCarrier substitution pure
  have inputs : MeasurableMap (Space.product source resultCarrier.space)
      (FirstOrderContext.cons resultCarrier networkCarrier).space
      (fun pair => (pair.2, substitution.eval base pure (encode pair.1))) :=
    Space.pair_measurable (Space.second_measurable _ _)
      (MeasurableMap.comp arguments (MeasurableMap.comp measurable (Space.first_measurable _ _)))
  refine ENNRealMeasurable.of_measurableMap ?_
  intro set measurableSet
  exact inputs (code (Space.comap_map ENNReal.finite ennrealBorel measurableSet))

/-- The density of `gaussianNetwork` at a call against the stock reference on
`ℕ ⊕ List ℝ`, at every encoded point. It reads the call's kernel through
`gaussianNetwork_call_kernel`. -/
@[church, trust_claim] noncomputable def gaussianNetworkCallCertificate
    {substitution : RePPL.Ch.Substitution NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar))
    (meaning : FirstOrderInterpretation environment resultCarrier (gaussianNetwork.subst substitution))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Kernel.RadonNikodymDerivative (meaning.kernel.precomp encode measurable)
      (Stock.stockReference source resultCarrier rfl) where
  density := callDensity substitution pure encode
  density_measurable := callDensity_measurable substitution pure encode measurable
  reconstruct parameter := by
    show meaning.kernel (encode parameter) =
      (((Stock.infer ResultTy).get rfl).stock.measure).withDensity _
    rw [gaussianNetwork_call_kernel pure meaning, stock_result]
    unfold checkedAt
    rw [Problib.Analysis.Gaussian.checkedLaw_eq_withDensity _ (Stock.discrete_singleton Enumeration.nat)]
    congr 1
    funext point
    exact (networkDensity_eval rfl point _).symm

/-- Each entry of a call's substitution, lifted past the point, is pure. -/
theorem lift_pure {substitution : RePPL.Ch.Substitution NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar)) :
    ∀ {ty : Ty} (boundVar : Var (ResultTy :: NetworkCtx) ty),
      Pure ((substitution.lift : RePPL.Ch.Substitution (ResultTy :: NetworkCtx) (ResultTy :: context))
        boundVar)
  | _, .head => rfl
  | _, .tail boundVar => ((substitution boundVar).admitted_rename _).trans (pure boundVar)

/-- The density at a call as a delivered value: `networkDensity` with the
call's arguments substituted beneath the point. -/
@[trust_claim] noncomputable def callDensityValue {substitution : RePPL.Ch.Substitution NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar)) :
    ChurchValue (FirstOrderContext.cons resultCarrier environment) .nnreal where
  value := networkDensity.subst substitution.lift
  evidence := ⟨subst_pure rfl _ (lift_pure pure), eval_measurable _ _ _ _⟩

/-- A call's density as Church code: `callDensityValue`, returned. -/
@[church, macro_inline, trust_claim]
noncomputable def gaussianNetworkCallRealizer {substitution : RePPL.Ch.Substitution NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar))
    {encode : α → Env base context} :
    Realizer (churchDensityCode environment resultCarrier encode) (callDensity substitution pure encode) :=
  densityCodeRealizer (callDensityValue (environment := environment) pure).toCode
    (fun pair => (callDensityValue (environment := environment) pure).eval (densityEncode encode pair))
    ((callDensityValue pure).toCode_realizes fun _ => rfl)
    (fun parameter point => by
      have read := eval_subst_pure (value := networkDensity) rfl substitution.lift (lift_pure pure)
        (subst_pure rfl _ (lift_pure pure)) (point, encode parameter)
      rw [RePPL.Ch.Substitution.eval_lift base substitution pure] at read
      exact congrArg ENNReal.finite read)

end Call


/-! ### The log density -/

section Log

open RePPL.Functions

variable {c : Ctx}

/-- Node `i`'s share of the log density, `-(rᵢ²/dᵢ)/2 - (log 2π + log dᵢ)/2`,
with the residual `rᵢ = xᵢ - μᵢ - ⟨Bᵢ, x⟩` read from the unread suffix.
Context: unread, rest, row, x. -/
def logTerm {rest : Ty} : Val (.list .real :: rest :: RowTy :: .list .real :: c) .real :=
  let row : Val (.list .real :: rest :: RowTy :: .list .real :: c) RowTy := .var (.tail (.tail .head))
  let residual : Val (.list .real :: rest :: RowTy :: .list .real :: c) .real :=
    .realSub (headOf (.var .head))
      (.realAdd (.projectFirst row)
        (.app (.app dotFn (.projectFirst (.projectSecond row))) (.var (.tail (.tail (.tail .head))))))
  .realSub
    (.realNeg (.realDiv (.realDivPositive (.realMul residual residual) (.projectSecond (.projectSecond row)))
      (.real 2)))
    (.realDiv
      (.realAdd (.logPositive (.positiveMul (.positive GaussianCode.two) .positivePi))
        (.logPositive (.projectSecond (.projectSecond row))))
      (.real 2))

/-- The sum of the nodes' shares over rows, reading node `i` of `x` from the
unread suffix. -/
def logTermsFn : Val c (.arrow (.list RowTy) (.arrow (.list .real) .real)) :=
  .lam (.lam
    -- context: x, rows
    (.app (.listFold
      (.lam (.lam (.lam
        -- context: unread, rest, row, x, rows
        (.realAdd (logTerm (c := .list RowTy :: c))
          (.app (.var (.tail .head)) (tailOf (.var .head)))))))
      (.lam (.real 0)) (.var (.tail .head))) (.var .head)))

/-- Node `i`'s share of the log density at its row and value. -/
noncomputable def logShare (row : Row) (values : List Carrier) (value : Carrier) : Carrier :=
  sub (neg (div (div (mul (sub value (row.mean values)) (sub value (row.mean values))) row.variance)
      (selection.ofRat 2)))
    (div (add (Analysis.Logarithm.logIntegral (mul (selection.ofRat 2) Analysis.pi))
      (Analysis.Logarithm.logIntegral row.variance)) (selection.ofRat 2))

/-- The shares of rows `0, 1, …` at nodes `start, start + 1, …` of `x`. -/
noncomputable def shares (rows : List Row) (values : List Carrier) (start : Nat) : Carrier :=
  sumBelow rows.length fun index =>
    match rows[index]? with
    | some row => logShare row values (Analysis.Gaussian.entry values (start + index))
    | none => zero

/-- Reading node `i` from the suffix of `x` after `i` nodes sums the shares
from row `i` on. -/
private theorem shares_along (values : List Carrier) :
    ∀ (rows : List (RowTy.denote base)) (start : Nat),
      rows.foldr (fun row rest unread => add (logShare (toRow row) values (unread.headD zero))
          (rest unread.tail))
        (fun _ => zero) (values.drop start) =
      shares (rows.map toRow) values start
  | [], _ => rfl
  | row :: rows, start => by
      simp only [List.foldr_cons, shares, List.map_cons, List.length_cons]
      rw [sumBelow_succ_left, List.tail_drop, shares_along values rows (start + 1)]
      congr 1
      · simp only [List.getElem?_cons_zero, Nat.add_zero, entry_eq_headD]
      · apply sumBelow_congr
        intro index _
        simp only [List.getElem?_cons_succ]
        rw [show start + 1 + index = start + (index + 1) by omega]

theorem logTermsFn_eval (pure : Pure (logTermsFn (c := c))) (env : Env base c)
    (rows : List (RowTy.denote base)) (values : List Carrier) :
    (logTermsFn (c := c)).eval base pure env rows values = shares (rows.map toRow) values 0 := by
  revert pure
  unfold logTermsFn logTerm
  intro pure
  simp only [Phrase.eval, Var.get, headOf_eval, tailOf_eval, dotFn_eval]
  exact shares_along values rows 0

/-- At a list of its length, the shares from node zero sum to a network's log
density. -/
theorem shares_log_density (network : Network) (values : List Carrier)
    (length : values.length = network.length) :
    shares network.rows values 0 = Analysis.Logarithm.logIntegral (network.density values).toReal := by
  rw [Network.log_density network values length, Network.logNormalizer,
    ← Analysis.Gaussian.sumBelow_halves]
  apply sumBelow_congr
  intro index below
  have found : network.rows[index]? = some network.rows[index] :=
    List.getElem?_eq_getElem below
  have variance : Analysis.Gaussian.entry network.variance index = network.rows[index].variance := by
    simp [Analysis.Gaussian.entry, Network.variance, List.getD_eq_getElem?_getD, found]
  have residual : network.residual values index =
      sub (Analysis.Gaussian.entry values index) (network.rows[index].mean values) := by
    unfold Network.residual
    rw [found]
  simp only [found, Nat.zero_add]
  rw [variance, residual]
  rfl

end Log

open RePPL.Functions in
/-- The log density over a point `x` and the block's lists: the shares of the
zipped rows, and zero on lists that are not a network. -/
@[trust_claim] def networkLogDensity : Val (.list .real :: NetworkCtx) .real :=
  .valueSumCases (networkRows?.weaken (.list .real))
    (.real 0)
    -- context: rows, x, d, B, μ
    (.app (.app logTermsFn (.var .head)) (.var (.tail .head)))

/-- On a network, the Church log density at a list of the network's length is
the logarithm of its density. -/
@[trust_claim] theorem networkLogDensity_eval (pure : Pure networkLogDensity)
    (values : List Carrier) (raw : Env base NetworkCtx)
    (shaped : Problib.Analysis.Gaussian.Shaped raw.2.2.1 raw.2.1 (variances raw.1))
    (length : values.length =
      (Network.ofLists raw.2.2.1 raw.2.1 (variances raw.1) shaped (variances_positive _)).length) :
    networkLogDensity.eval base pure (values, raw) =
      Analysis.Logarithm.logIntegral
        ((Network.ofLists raw.2.2.1 raw.2.1 (variances raw.1) shaped
          (variances_positive _)).density values).toReal := by
  revert pure
  unfold networkLogDensity
  intro pure
  simp only [Phrase.eval, Var.get, networkRows?_weaken_eval]
  obtain ⟨rows, evaluated, zipped⟩ := networkRows?_shaped networkRows?_pure raw shaped
  rw [evaluated]
  simp only [logTermsFn_eval]
  have rowsEqual : (Network.ofLists raw.2.2.1 raw.2.1 (variances raw.1) shaped
      (variances_positive _)).rows = rows.map toRow := zipped.symm
  rw [← rowsEqual]
  exact shares_log_density _ values length


end RePPL.Distributions.GaussianVector
