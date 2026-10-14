import RePPL.Distributions.GaussianVector.Density
import RePPL.Distributions.GaussianVector.Factor
import Trust.Claim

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

namespace RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable FirstOrderInterpretation lawMeasure toAtomic toAtomic_interpret
  toAtomic_measurable toAtomicEnvironment space)
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Analysis.Gaussian (Network FieldResult appendLaw)
open Factor (FactorCtx factorEnvironment)

/-! ### The program -/

/-- The factorization's failures, in its order: `shape`, `asymmetric`,
`pivot` and `numerical`. -/
abbrev FailureTy : Ty := .sum .nat (.sum (.product .nat .nat) (.sum (.product .nat .real) .nat))

/-- A failure, or a draw from the network. -/
abbrev FieldTy : Ty := .sum FailureTy (.list .real)

/-- The factorization's answer, split into its failure or its network's rows.
Context: the covariance, then the mean. -/
def fieldSplit : Val FactorCtx (.sum FailureTy (.list RowTy)) :=
  .valueSumCases Factor.factorValue (.inl (.inl (.var .head)))
    (.valueSumCases (.var .head) (.inl (.inr (.inl (.var .head))))
      (.valueSumCases (.var .head) (.inl (.inr (.inr (.inl (.var .head)))))
        (.valueSumCases (.var .head) (.inl (.inr (.inr (.inr (.var .head))))) (.inr (.var .head)))))

/-- Factor the mean and covariance in context, then draw from the network. -/
def gaussianField : Code FactorCtx .prob FieldTy :=
  .sumCases fieldSplit (.ret (.inl (.var .head)))
    (.bind (networkDraw (.var .head)) (.ret (.inr (.var .head))))

/-! ### The split, evaluated -/

/-- The factorization's answer as a failure or its rows. -/
def splitAnswer : Factor.ResultTy.denote base → FailureTy.denote base ⊕ (Ty.list RowTy).denote base
  | .inl row => .inl (.inl row)
  | .inr (.inl pair) => .inl (.inr (.inl pair))
  | .inr (.inr (.inl pair)) => .inl (.inr (.inr (.inl pair)))
  | .inr (.inr (.inr (.inl row))) => .inl (.inr (.inr (.inr row)))
  | .inr (.inr (.inr (.inr rows))) => .inr rows

theorem fieldSplit_eval (pure : Pure fieldSplit) (raw : Env base FactorCtx) :
    fieldSplit.eval base pure raw =
      splitAnswer (Factor.encode (Analysis.Gaussian.factor raw.2.1 raw.1)) := by
  revert pure
  unfold fieldSplit
  intro pure
  simp only [Phrase.eval, Var.get, Factor.factorValue_eval]
  generalize Factor.encode (Analysis.Gaussian.factor raw.2.1 raw.1) = answer
  rcases answer with row | pair | pair | row | rows <;> simp only [splitAnswer]

/-! ### The law -/

section Law

/-- A failure, a first-order carrier. -/
abbrev failureCarrier : Semantics.FirstOrder FailureTy :=
  .sum .nat (.sum (.product .nat .nat) (.sum (.product .nat .real) .nat))

/-- The field's answer, a first-order carrier. -/
abbrev fieldCarrier : Semantics.FirstOrder FieldTy := .sum failureCarrier (.list .real)

/-- The field's law at a mean and a covariance: the point mass at the
factorization's failure, or the network's law in `inr`. -/
noncomputable def fieldLaw (mean : List Carrier) (covariance : List (List Carrier)) :
    Measure fieldCarrier.space :=
  match Analysis.Gaussian.factor mean covariance with
  | .shape row => Measure.dirac _ (.inl (.inl row))
  | .asymmetric row column => Measure.dirac _ (.inl (.inr (.inl (row, column))))
  | .pivot row value => Measure.dirac _ (.inl (.inr (.inr (.inl (row, value)))))
  | .numerical row => Measure.dirac _ (.inl (.inr (.inr (.inr row))))
  | .network network => network.law.map Sum.inr (MeasurableMap.inr _ _)

/-- The field's law at raw lists. -/
noncomputable def fieldAt (raw : Env base FactorCtx) : Measure fieldCarrier.space :=
  fieldLaw raw.2.1 raw.1

/-- On `network N`, the field draws from `N`, whose mean and covariance are
the field's own. -/
@[trust_claim] theorem fieldLaw_network {mean : List Carrier} {covariance : List (List Carrier)}
    {network : Network} (answered : Analysis.Gaussian.factor mean covariance = .network network) :
    fieldLaw mean covariance = network.law.map Sum.inr (MeasurableMap.inr _ _) ∧
      network.mean = mean ∧ network.covariance = covariance := by
  obtain ⟨_, _, _, meanEqual, covarianceEqual⟩ := Analysis.Gaussian.factor_sound answered
  refine ⟨?_, meanEqual, covarianceEqual⟩
  unfold fieldLaw
  rw [answered]

@[church] theorem gaussianField_interpretable : Interpretable gaussianField :=
  ⟨(Interpretable.of_pure rfl : Interpretable fieldSplit),
    (Interpretable.of_pure rfl : Interpretable (Val.inl (Val.var .head) : Val (FailureTy :: FactorCtx) FieldTy)),
    networkDraw_interpretable (Interpretable.of_pure rfl),
    (Interpretable.of_pure rfl :
      Interpretable (Val.inr (Val.var .head) : Val (.list .real :: .list RowTy :: FactorCtx) FieldTy))⟩

/-- The field's law at its lists. -/
@[trust_claim] noncomputable def fieldValue :
    QuasiBorel.Hom (HigherOrder.environment FactorCtx) (HigherOrder.laws .prob (space FieldTy)) :=
  interpret gaussianField gaussianField_interpretable

/-- The field's meaning is `fieldValue`. It holds by definition: `fieldValue`
is the field's own interpretation, and its content is `fieldValue_toGiry`. -/
@[trust_claim] theorem gaussianField_law (interpretable : Interpretable gaussianField)
    (input : (HigherOrder.environment FactorCtx).Carrier) :
    interpret gaussianField interpretable input = fieldValue input :=
  rfl

/-- A failure returned as is has the point mass at it as its law. -/
theorem failure_law (failure : (space FailureTy).Carrier)
    (input : (HigherOrder.environment FactorCtx).Carrier)
    (interpretable : Interpretable
      (Phrase.ret (Val.inl (Val.var .head)) : Code (FailureTy :: FactorCtx) .prob FieldTy)) :
    lawMeasure .prob fieldCarrier (interpret (Phrase.ret (Val.inl (Val.var .head))) interpretable
        (failure, input)) =
      Measure.dirac fieldCarrier.space (.inl (toAtomic failureCarrier failure)) := by
  have value := toAtomic_interpret (Semantics.FirstOrderContext.cons failureCarrier factorEnvironment)
    fieldCarrier (Val.inl (Val.var .head) : Val (FailureTy :: FactorCtx) FieldTy) rfl
    interpretable (failure, input)
  rw [HigherOrder.lawMeasure_eq, HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit,
    QuasiBorel.SFinite.pure_val, Measure.map_dirac, value]
  rfl

/-- Rows encoded from a network read back as its rows. -/
theorem encoded_rows (network : Network) :
    (network.rows.attach.map fun row =>
        ((row.1.intercept, row.1.coefficients, ⟨row.1.variance, network.positive row.1 row.2⟩) :
          RowTy.denote base)).map toRow = network.rows := by
  rw [List.map_map]
  exact List.attach_map_subtype_val network.rows

/-- The measure `fieldValue` stands for is the field's law at the lists it
reads. -/
@[trust_claim] theorem fieldValue_toGiry (input : (HigherOrder.environment FactorCtx).Carrier) :
    lawMeasure .prob fieldCarrier (fieldValue input) =
      fieldAt (toAtomicEnvironment factorEnvironment input) := by
  have interpretable := gaussianField_interpretable
  show lawMeasure .prob fieldCarrier (interpret gaussianField interpretable input) = _
  change lawMeasure .prob fieldCarrier (HigherOrder.sumCases (interpret fieldSplit interpretable.1)
    (interpret _ interpretable.2.1) (interpret _ interpretable.2.2) input) = _
  rw [HigherOrder.sumCases_apply]
  have related := toAtomic_interpret factorEnvironment (.sum failureCarrier (.list rowCarrier))
    fieldSplit rfl interpretable.1 input
  replace related := related.trans (fieldSplit_eval _ _)
  generalize interpret fieldSplit interpretable.1 input = answer at related ⊢
  unfold fieldAt fieldLaw
  cases found : Analysis.Gaussian.factor (toAtomicEnvironment factorEnvironment input).2.1
      (toAtomicEnvironment factorEnvironment input).1 <;>
    rw [found] at related <;> simp only [Factor.encode, splitAnswer] at related
  case network network =>
    cases answer with
    | inl failure => cases related
    | inr rows =>
        have carried : toRows rows = network.rows := by
          have mapped : List.map (toAtomic rowCarrier) (rows : List (space RowTy).Carrier) =
              network.rows.attach.map fun row =>
                (row.1.intercept, row.1.coefficients, ⟨row.1.variance, network.positive row.1 row.2⟩) :=
            Sum.inr.inj related
          exact ((List.map_map ..).symm.trans (congrArg (List.map toRow) mapped)).trans
            (encoded_rows network)
        dsimp only
        have inner := HigherOrder.interpret_bind_embed (networkDraw (.var .head))
          (Phrase.ret (Val.inr (Val.var .head))) interpretable.2.2 (rows, input)
        rw [HigherOrder.lawMeasure_eq]
        erw [inner]
        rw [QuasiBorel.SFinite.bind_val]
        refine (map_bind_pointwise _ _ _ _ (fun drawn => Sum.inr (toAtomic listCarrier drawn))
          (MeasurableMap.comp (MeasurableMap.inr _ _) (toAtomic_measurable listCarrier))
          fun drawn => ?_).trans ?_
        · rw [QuasiBorel.Hom.comp_apply, QuasiBorel.Hom.comp_apply, HigherOrder.interpret_ret_apply,
            HigherOrder.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.map_dirac]
          rfl
        rw [← Measure.map_comp _ (toAtomic listCarrier) Sum.inr (toAtomic_measurable listCarrier)
          (MeasurableMap.inr _ _), ← HigherOrder.lawMeasure_eq .prob listCarrier,
          networkDraw_law (Semantics.FirstOrderContext.cons (.list rowCarrier) factorEnvironment)
            (.var .head) trivial]
        show (List.foldl appendLaw _ (toRows rows)).map _ _ = _
        rw [carried]
        rfl
  all_goals
    cases answer with
    | inr rows => cases related
    | inl failure =>
        rw [failure_law]
        exact congrArg (fun failure => Measure.dirac fieldCarrier.space (Sum.inl failure))
          (Sum.inl.inj related)

/-- The field's first-order kernel is the field's law at the raw lists. -/
@[trust_claim] theorem gaussianField_kernel
    (meaning : FirstOrderInterpretation factorEnvironment fieldCarrier gaussianField)
    (raw : Env base FactorCtx) :
    meaning.kernel raw = fieldAt raw := by
  rw [FirstOrderInterpretation.kernel_apply]
  exact (fieldValue_toGiry _).trans
    (congrArg fieldAt (HigherOrder.toAtomicEnvironment_ofAtomicEnvironment factorEnvironment raw))

/-- A call's first-order kernel is the field's law at the lists its arguments
evaluate to. -/
@[trust_claim] theorem gaussianField_call_kernel {context : Ctx}
    {environment : Semantics.FirstOrderContext context}
    {substitution : RePPL.Ch.Substitution FactorCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var FactorCtx ty), Pure (substitution boundVar))
    (meaning : FirstOrderInterpretation environment fieldCarrier (gaussianField.subst substitution))
    (raw : Env base context) :
    meaning.kernel raw = fieldAt (substitution.eval base pure raw) := by
  rw [FirstOrderInterpretation.kernel_subst_apply meaning ⟨gaussianField_interpretable⟩ pure]
  exact gaussianField_kernel _ _

end Law

end RePPL.Distributions.GaussianVector
