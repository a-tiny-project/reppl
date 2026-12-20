module
public import RePPL.Api
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Distributions.GaussianVector.NetworkLaw
public import RePPL.Distributions.GaussianVector.Factor
meta import Trust.Claim

@[expose] public section

/-! # A Gaussian field from a mean and a covariance

`gaussianField m Σ` factors the runtime mean and covariance, then draws from
the network the factorization answers. Its answer is `inl failure` when the
factorization fails, and `inr x` with `x` drawn from the network otherwise. A
failure is the factorization's own, in its order:

- `inl k`: `shape k`, row `k` is ragged, or `k = n` and the mean is.
- `inr (inl (i, j))`: `asymmetric i j`, `Σᵢⱼ ≠ Σⱼᵢ` with `j < i`.
- `inr (inr (inl (k, v)))`: `pivot k v`, the first Schur complement `v ≤ 0`.
- `inr (inr (inr k))`: `numerical k`. Only native execution answers it, and a
  consumer reads it as no answer.

The program cases on the value form of the factorization (`factorValue`), then
calls `networkDraw` on the network's rows. Its law is `fieldLaw`
(`fieldValue_toGiry`): the point mass at a failure, and the network's law in
`inr` on `network N`. `fieldLaw_network` reads that case through
`factor_sound`: `N`'s mean is `m` and its covariance is `Σ`, so the draw is
`N(m, Σ)`.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector.Field

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Meaning (Safe)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure toAtomic_measurable toAtomicEnvironment)
open RePPL.Ch.Meaning.Space.Comparison (toAtomic)
open RePPL.Ch.Meaning.Space.Types (space)
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation toAtomic_meaning)
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Analysis.Gaussian (Network FieldResult appendLaw)
open Factor (FactorCtx factorEnvironment)
open Surface.Derived.ListLaw (denoteEncode denoteDecode denoteDecode_encode)
open RePPL.Distributions.Functions.List (realList reals rowsReals reals_realList)

/-! ### The program -/

/-- The factorization's failures, in its order: `shape`, `asymmetric`,
`pivot` and `numerical`. -/
abbrev FailureTy : Ty :=
  .sum .nat (.sum (.product .nat .nat) (.sum (.product .nat (.real .all)) .nat))

/-- A failure, or a draw from the network. -/
abbrev FieldTy : Ty := .sum FailureTy (.list (.real .all))

/-- The factorization's answer, split into its failure or its network's rows.
Context: the covariance, then the mean. -/
ch def fieldSplit (mean : List ℝ) (covariance : List (List ℝ)) ⊢ FailureTy ⊕ List Network.RowTy :=
  match Factor.factorValue with
  | inl row => inl (inl row)
  | inr remaining =>
      match remaining with
      | inl pair => inl (inr (inl pair))
      | inr remaining =>
          match remaining with
          | inl pair => inl (inr (inr (inl pair)))
          | inr remaining =>
              match remaining with
              | inl row => inl (inr (inr (inr row)))
              | inr rows => inr rows

/-- Draws a correlated vector of continuous variables from a multivariate
Gaussian distribution parameterized directly by its `mean` vector and
`covariance` matrix (for example, correlated spatial locations, multi-trait
priors, or joint Gaussian process values).

Returns `Prob FieldTy`, factoring `covariance` into sequential regression rows
via `Factor.factor` and sampling via `Network.networkDraw`.

**Obligations.** Returns `inr sample` when `covariance` is symmetric positive
definite and matches `mean.length`, and `inl failure` on shape or
non-positive-definite inputs.

**Surface spelling.**
`let res ← RePPL.Distributions.GaussianVector.Field.gaussianField mean cov`. -/
@[api distributions]
ch def gaussianField (mean : List ℝ) (covariance : List (List ℝ)) ⊢ Prob FieldTy :=
  match fieldSplit with
  | inl failure => do return inl failure
  | inr rows => do
      let drawn ← Network.networkDraw rows
      return inr drawn

/-! ### The split, evaluated -/

/-- The factorization's answer as a failure or its rows. -/
def splitAnswer :
    Factor.ResultTy.denote base → FailureTy.denote base ⊕ (Ty.list Network.RowTy).denote base
  | .inl row => .inl (.inl row)
  | .inr (.inl pair) => .inl (.inr (.inl pair))
  | .inr (.inr (.inl pair)) => .inl (.inr (.inr (.inl pair)))
  | .inr (.inr (.inr (.inl row))) => .inl (.inr (.inr (.inr row)))
  | .inr (.inr (.inr (.inr rows))) => .inr rows

theorem fieldSplit_eval (pure : Pure fieldSplit) (raw : Env base FactorCtx) :
    fieldSplit.eval base pure raw =
      splitAnswer (Factor.encode (Analysis.Gaussian.factor (reals raw.2.1) (rowsReals raw.1))) := by
  revert pure
  unfold fieldSplit
  intro pure
  simp only [phrase_eval, Var.get, Factor.factorValue_eval]
  generalize Factor.encode (Analysis.Gaussian.factor (reals raw.2.1) (rowsReals raw.1)) = answer
  rcases answer with row | pair | pair | row | rows <;> simp only [splitAnswer]

/-! ### The law -/

section Law

/-- A failure, a first-order carrier. -/
abbrev failureCarrier : Syntax.FirstOrder FailureTy :=
  .sum .nat (.sum (.product .nat .nat) (.sum (.product .nat (.real .all)) .nat))

/-- The field's answer, a first-order carrier. -/
abbrev fieldCarrier : Syntax.FirstOrder FieldTy := .sum failureCarrier (.list (.real .all))

/-- The field's law at a mean and a covariance: the point mass at the
factorization's failure, or the network's law in `inr`. -/
noncomputable def fieldLaw (mean : List Carrier) (covariance : List (List Carrier)) :
    Measure fieldCarrier.space :=
  match Analysis.Gaussian.factor mean covariance with
  | .shape row => Measure.dirac _ (.inl (.inl row))
  | .asymmetric row column => Measure.dirac _ (.inl (.inr (.inl (row, column))))
  | .pivot row value =>
      Measure.dirac _ (.inl (.inr (.inr (.inl (row, Carrier.Stock.Real.realLift value)))))
  | .numerical row => Measure.dirac _ (.inl (.inr (.inr (.inr row))))
  | .network network =>
      (network.law.map realList NetworkLaw.realList_measurable).map Sum.inr (MeasurableMap.inr _ _)

/-- The field's law at the lists the raw values read as. -/
noncomputable def fieldAt (raw : Env base FactorCtx) : Measure fieldCarrier.space :=
  fieldLaw (reals raw.2.1) (rowsReals raw.1)

/-- On `network N`, the field draws from `N`, whose mean and covariance are
the field's own. -/
@[trust_claim] theorem fieldLaw_network {mean : List Carrier} {covariance : List (List Carrier)}
    {network : Network} (answered : Analysis.Gaussian.factor mean covariance = .network network) :
    fieldLaw mean covariance =
        (network.law.map realList NetworkLaw.realList_measurable).map Sum.inr
          (MeasurableMap.inr _ _) ∧
      network.mean = mean ∧
      network.covariance = covariance := by
  obtain ⟨_, _, _, meanEqual, covarianceEqual⟩ := Analysis.Gaussian.factor_sound answered
  refine ⟨?_, meanEqual, covarianceEqual⟩
  unfold fieldLaw
  rw [answered]

theorem fieldSplit_pure : Pure fieldSplit :=
  Bool.and_eq_true_iff.mpr ⟨Factor.factorValue_pure, rfl⟩

theorem fieldSplit_safe : Safe fieldSplit Set.univ := Safe.of_pure fieldSplit_pure _

theorem fieldSuccess_safe :
    Safe (ch% mean, covariance, rows ⊢ do
      let drawn ← Network.networkDraw rows
      return inr drawn : Code (.list Network.RowTy :: FactorCtx) .prob FieldTy) Set.univ :=
  Safe.bind (NetworkLaw.networkDraw_safe (Safe.var _)) (Safe.ret (Safe.of_pure rfl _))

@[trust_claim] theorem gaussianField_safe : Safe gaussianField Set.univ :=
  Meaning.Fold.Laws.sumCases_safe_everywhere (scrutinee := fieldSplit)
    (first := (ch% failure ⊢ do return inl failure : Code (FailureTy :: FactorCtx) .prob FieldTy))
    (second := (ch% mean, covariance, rows ⊢ do
      let drawn ← Network.networkDraw rows
      return inr drawn : Code (.list Network.RowTy :: FactorCtx) .prob FieldTy)) fieldSplit_safe
    (Safe.ret (Safe.of_pure rfl _)) fieldSuccess_safe

/-- The field's law at its lists. -/
@[trust_claim] noncomputable def fieldValue :
    QuasiBorel.Hom (Meaning.Space.Types.environment FactorCtx)
      (Meaning.Space.Monad.laws .prob (space FieldTy)) :=
  meaning gaussianField gaussianField_safe

/-- The field's meaning is `fieldValue`. It holds by definition: `fieldValue`
is the field's own interpretation, and its content is `fieldValue_toGiry`. -/
@[trust_claim] theorem gaussianField_law (safe : Safe gaussianField Set.univ)
    (input : (Meaning.Space.Types.environment FactorCtx).Carrier) :
    meaning gaussianField safe input = fieldValue input :=
  congrArg (fun reading => reading input) (Safe.Meaning.meaning_congr safe gaussianField_safe rfl)

/-- Rows encoded from a network read back as its rows. -/
theorem encoded_rows (network : Network) :
    (network.rows.attach.map fun (row : { row // row ∈ network.rows }) =>
          ((Carrier.Stock.Real.realLift row.1.intercept, realList row.1.coefficients,
            (⟨row.1.variance, network.positive row.1 row.2⟩ : (Ty.real .positive).denote base)) :
            Network.RowTy.denote base)).map
        NetworkLaw.toRow = network.rows := by
  rw [List.map_map]
  refine (List.map_congr_left fun row _ => ?_).trans (List.attach_map_subtype_val network.rows)
  show (⟨row.1.intercept, reals (realList row.1.coefficients), row.1.variance⟩ :
      Analysis.Gaussian.Row) = row.1
  rw [reals_realList]

/-- The measure `fieldValue` stands for is the field's law at the lists it
reads. -/
@[trust_claim] theorem fieldValue_toGiry
    (input : (Meaning.Space.Types.environment FactorCtx).Carrier) :
    lawMeasure .prob fieldCarrier (fieldValue input) =
      fieldAt (toAtomicEnvironment factorEnvironment input) := by
  have pointLaw (point : (space FieldTy).Carrier) :
      (Meaning.Space.Monad.Laws.embed .prob (space FieldTy)
              (Meaning.Space.Monad.Laws.unit .prob _ point)).val.map
            (toAtomic fieldCarrier) (toAtomic_measurable fieldCarrier) =
          Measure.dirac fieldCarrier.space (toAtomic fieldCarrier point) := by
    rw [Meaning.Space.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.map_dirac]
  let failureProgram : Code (FailureTy :: FactorCtx) .prob FieldTy :=
    ch% mean, covariance, failure ⊢ do return inl failure
  let successProgram : Code (.list Network.RowTy :: FactorCtx) .prob FieldTy :=
    ch% mean, covariance, rows ⊢ do
      let drawn ← Network.networkDraw rows
      return inr drawn
  have selectedSafe : Safe (ch% mean, covariance ⊢ match fieldSplit with
      | inl failure => failureProgram
      | inr rows => successProgram : Code FactorCtx .prob FieldTy) Set.univ :=
    Meaning.Fold.Laws.sumCases_safe_everywhere fieldSplit_safe (Safe.ret (Safe.of_pure rfl _))
      fieldSuccess_safe
  have selected := Safe.Meaning.meaning_congr gaussianField_safe selectedSafe (by rfl)
  change lawMeasure .prob fieldCarrier (meaning gaussianField gaussianField_safe input) = _
  rw [selected,
    Safe.Meaning.sumCases_everywhere fieldSplit failureProgram successProgram selectedSafe
      fieldSplit_safe (Safe.ret (Safe.of_pure rfl _)) fieldSuccess_safe,
    Meaning.Space.Operations.sumCases_apply]
  have related := toAtomic_meaning factorEnvironment
    (.sum failureCarrier (.list NetworkLaw.rowCarrier)) fieldSplit fieldSplit_pure fieldSplit_safe input
  replace related := related.trans (fieldSplit_eval _ _)
  generalize meaning fieldSplit fieldSplit_safe input = answer at related ⊢
  unfold fieldAt fieldLaw
  cases found : Analysis.Gaussian.factor (reals (toAtomicEnvironment factorEnvironment input).2.1)
      (rowsReals (toAtomicEnvironment factorEnvironment input).1) <;>
    rw [found] at related <;>
    simp only [Factor.encode, splitAnswer] at related
  case network network =>
    cases answer with
    | inl failure => cases related
    | inr rows =>
        have carried : NetworkLaw.toRows (Meaning.FirstOrder.List.decode rows) = network.rows := by
          have mapped : toAtomic (Syntax.FirstOrder.list NetworkLaw.rowCarrier) rows = _ :=
            Sum.inr.inj related
          have decoded := FirstOrderInterpretation.toAtomic_list_decode NetworkLaw.rowCarrier rows
          rw [mapped, denoteDecode_encode] at decoded
          exact ((List.map_map ..).symm.trans (congrArg (List.map NetworkLaw.toRow) decoded.symm)).trans
            (encoded_rows network)
        dsimp only
        have inner := Safe.Meaning.bind_embed_everywhere
          (Network.networkDraw (ch% rows ⊢ rows : Val (.list Network.RowTy :: FactorCtx) (.list Network.RowTy)))
          (ch% drawn ⊢ do return inr drawn :
            Code (.list (.real .all) :: .list Network.RowTy :: FactorCtx) .prob FieldTy) fieldSuccess_safe
          (NetworkLaw.networkDraw_safe (Safe.var _))
          (Safe.ret (Safe.of_pure rfl _)) (rows, input)
        rw [Meaning.FirstOrder.Values.lawMeasure_eq]
        erw [inner]
        rw [QuasiBorel.SFinite.bind_val]
        refine (NetworkLaw.map_bind_pointwise _ _ _ _ (fun drawn => Sum.inr (toAtomic NetworkLaw.listCarrier drawn))
          (MeasurableMap.comp (MeasurableMap.inr _ _) (toAtomic_measurable NetworkLaw.listCarrier))
          fun drawn => ?_).trans ?_
        · show (Meaning.Space.Monad.Laws.embed .prob (space FieldTy)
              (meaning (ch% drawn ⊢ do return inr drawn :
                Code (.list (.real .all) :: .list Network.RowTy :: FactorCtx) .prob FieldTy) _
                (drawn, rows, input))).val.map
                _ _ = _
          rw [Safe.Rules.ret_everywhere_of _ _ (Safe.of_pure rfl _)]
          simp (disch := safe) only [meaning_simps]
          exact pointLaw (.inr drawn)
        rw [← Measure.map_comp _ (toAtomic NetworkLaw.listCarrier) Sum.inr (toAtomic_measurable NetworkLaw.listCarrier)
          (MeasurableMap.inr _ _), ← Meaning.FirstOrder.Values.lawMeasure_eq .prob NetworkLaw.listCarrier,
          NetworkLaw.networkDraw_law (Carrier.Space.FirstOrderContext.cons (.list NetworkLaw.rowCarrier) factorEnvironment)
            (ch% rows ⊢ rows) (Safe.var _)]
        simp only [Safe.Values.var_apply, Safe.Tactic.lookup_head]
        rw [carried]
        rfl
  all_goals
    cases answer with
    | inr rows => cases related
    | inl failure =>
        dsimp only [failureProgram, successProgram]
        simp (disch := safe) only [meaning_simps]
        refine (Meaning.FirstOrder.Values.lawMeasure_eq .prob fieldCarrier _).trans
          ((pointLaw (.inl failure)).trans ?_)
        exact congrArg (fun failure => Measure.dirac fieldCarrier.space (Sum.inl failure))
          (Sum.inl.inj related)

/-- The field's first-order kernel is the field's law at the raw lists. -/
@[trust_claim] theorem gaussianField_kernel
    (meaning : FirstOrderInterpretation factorEnvironment fieldCarrier gaussianField)
    (raw : Env base FactorCtx) : meaning.kernel raw = fieldAt raw := by
  rw [FirstOrderInterpretation.kernel_apply, gaussianField_law]
  exact (fieldValue_toGiry _).trans (congrArg fieldAt
    (Meaning.FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment factorEnvironment raw))

/-- A call's first-order kernel is the field's law at the lists its arguments
evaluate to. -/
@[trust_claim] theorem gaussianField_call_kernel {context : Ctx}
    {environment : Carrier.Space.FirstOrderContext context}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution FactorCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var FactorCtx ty), Pure (substitution boundVar))
    (meaning : FirstOrderInterpretation environment fieldCarrier (gaussianField.subst substitution))
    (raw : Env base context) : meaning.kernel raw = fieldAt (substitution.eval base pure raw) := by
  rw [FirstOrderInterpretation.kernel_subst_apply meaning ⟨gaussianField_safe⟩ pure
      (fun boundVar => Safe.of_pure (pure boundVar) _)]
  exact gaussianField_kernel _ _

end Law

end RePPL.Distributions.GaussianVector.Field
