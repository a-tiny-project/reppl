import RePPL.Distributions.GaussianVector.Network
import RePPL.Ch.HigherOrder.Conservativity
import Trust.Claim

/-! # The law of the Gaussian network block

`gaussianNetwork μ B d` has the checked law (`value_toGiry`): the point mass at
`inl k` when the lists first fail to be shaped at `k`, and the network's law in
`inr` otherwise (`Problib…checkedLaw`). On shaped lists that is
`(ofLists μ B d).law.map inr` (`checkedLaw_shaped`), the plain form the Kalman
blocks lift.

The proof reads the block's own code. `networkDraw` is a `foldM`, and its law
over host rows is the left fold of the rows' Gaussian kernels from the empty
list, which is `Network.law` (`networkDraw_law`). Each step binds `gaussian`'s
law, read law-natively from its proved interpretation (`gaussian_lawMeasure`),
against the append.
-/

set_option autoImplicit false

namespace RePPL.Distributions.GaussianVector

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Ch.HigherOrder (interpret Interpretable FirstOrderInterpretation lawMeasure toAtomic toAtomic_interpret
  toAtomic_measurable toAtomicEnvironment space)
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Analysis.Gaussian (Row Network appendLaw)
open Normal.Polar (parameterType)

/-! ### `gaussian`, read law-natively -/

/-- `gaussian` has a meaning: its proved interpretation is one. -/
@[trust_claim] theorem gaussian_interpretable : Interpretable Normal.Polar.Family.gaussian :=
  (FirstOrderInterpretation.ofInterpretation Normal.Polar.Family.gaussianMeaning).interpretable

/-- The measure `gaussian`'s law stands for at a mean and a positive variance is
the Gaussian law there. It is read from `gaussianMeaning` through
conservativity, as `gamma_law` is read from `gammaMeaning`. M6's law-native
migration of Normal (VX) supersedes it, and this block then cites that. -/
@[trust_claim] theorem gaussian_lawMeasure (interpretable : Interpretable Normal.Polar.Family.gaussian)
    (input : (HigherOrder.environment [parameterType]).Carrier) :
    lawMeasure .prob FirstOrder.real (interpret Normal.Polar.Family.gaussian interpretable input) =
      Problib.Analysis.Gaussian.law
        (toAtomicEnvironment Normal.Polar.Family.parameterEnvironment input).1.1
        (toAtomicEnvironment Normal.Polar.Family.parameterEnvironment input).1.2.val := by
  let g : FirstOrderInterpretation Normal.Polar.Family.parameterEnvironment .real
      Normal.Polar.Family.gaussian := ⟨interpretable⟩
  have read := FirstOrderInterpretation.kernel_apply g
    (toAtomicEnvironment Normal.Polar.Family.parameterEnvironment input)
  rw [HigherOrder.ofAtomicEnvironment_toAtomicEnvironment] at read
  rw [← read]
  have same : g = FirstOrderInterpretation.ofInterpretation Normal.Polar.Family.gaussianMeaning := rfl
  rw [same, HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
  generalize toAtomicEnvironment Normal.Polar.Family.parameterEnvironment input = point
  obtain ⟨argument, ⟨⟩⟩ := point
  exact Normal.Polar.Family.gaussian_law_at argument


/-! ### One node -/

section Step

variable {c : Ctx}

/-- Lists of reals, a first-order carrier. -/
abbrev listCarrier : Semantics.FirstOrder (.list .real) := .list .real

/-- Regression rows, a first-order carrier. -/
abbrev rowCarrier : Semantics.FirstOrder RowTy := .product .real (.product (.list .real) .positive)

/-- A row value, read as a Problib row. -/
def toRow (row : RowTy.denote Semantics.base) : Row := ⟨row.1, row.2.1, row.2.2.val⟩

theorem appendAt_measurable (values : List Carrier) :
    MeasurableMap borel (Space.list borel) (fun value => Problib.Analysis.Gaussian.snoc (values, value)) :=
  MeasurableMap.comp Problib.Analysis.Gaussian.snoc_measurable
    (Kernel.pair_left_measurable (source := Space.list borel) (target := borel) values)

/-- The step's parameters carry to the row's conditional mean and variance. -/
theorem stepParameters_carried (evidence : Semantics.FirstOrderContext c)
    (interpretable : Interpretable (stepParameters (c := c)))
    (row : (space RowTy).Carrier) (values : (space (.list .real)).Carrier)
    (input : (HigherOrder.environment c).Carrier) :
    toAtomic Normal.Polar.parameterOrder (interpret stepParameters interpretable (row, values, input)) =
      ((toRow (toAtomic rowCarrier row)).mean (toAtomic listCarrier values),
        (toAtomic rowCarrier row).2.2) := by
  have pure : Pure (stepParameters (c := c)) := rfl
  rw [toAtomic_interpret (context := RowTy :: .list .real :: c)
    ⟨rowCarrier, listCarrier, evidence⟩ Normal.Polar.parameterOrder stepParameters pure interpretable]
  simp only [stepParameters, Phrase.eval, Var.get, toAtomicEnvironment]
  rw [Functions.dotFn_eval]
  rfl

/-- The appended prefix carries to the carried prefix with the carried node
appended. -/
theorem appendDrawn_carried (evidence : Semantics.FirstOrderContext c)
    (interpretable : Interpretable (appendDrawn (c := c)))
    (value : (space .real).Carrier) (parameters : (space parameterType).Carrier)
    (row : (space RowTy).Carrier) (values : (space (.list .real)).Carrier)
    (input : (HigherOrder.environment c).Carrier) :
    toAtomic listCarrier (interpret appendDrawn interpretable (value, parameters, row, values, input)) =
      Problib.Analysis.Gaussian.snoc (toAtomic listCarrier values, toAtomic .real value) := by
  have pure : Pure (appendDrawn (c := c)) := rfl
  rw [toAtomic_interpret (context := .real :: parameterType :: RowTy :: .list .real :: c)
    ⟨.real, Normal.Polar.parameterOrder, rowCarrier, listCarrier, evidence⟩ listCarrier appendDrawn
    pure interpretable]
  simp only [appendDrawn, Phrase.eval, Var.get, toAtomicEnvironment]
  rw [Functions.snocFn_eval]
  rfl

/-- Pushing a bind forward, when every continuation pushes forward to a point
mass, is pushing the bound law forward along those points. -/
theorem map_bind_pointwise {domain codomain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    {β : Type} {target : Measure.Space β} (law : Measure domain.toMeasurable)
    (kernel : QuasiBorel.Hom domain (QuasiBorel.SFinite.object codomain))
    (read : codomain.Carrier → β) (readMeasurable : MeasurableMap codomain.toMeasurable target read)
    (point : domain.Carrier → β) (pointMeasurable : MeasurableMap domain.toMeasurable target point)
    (pointwise : ∀ input, (kernel input).val.map read readMeasurable = Measure.dirac target (point input)) :
    (law.bind (QuasiBorel.SFinite.toKernel kernel)).map read readMeasurable =
      law.map point pointMeasurable := by
  rw [Measure.map_bind, ← Measure.bind_deterministic law point pointMeasurable]
  exact congrArg law.bind (Kernel.ext fun input => pointwise input)

/-- One node's law: a Gaussian draw at the row's conditional mean and variance,
appended to the prefix. -/
theorem drawStep_law (evidence : Semantics.FirstOrderContext c)
    (stepI : Interpretable (drawStep (c := c)))
    (row : (space RowTy).Carrier) (values : (space (.list .real)).Carrier)
    (input : (HigherOrder.environment c).Carrier) :
    (HigherOrder.Laws.embed .prob (space (.list .real)) (interpret drawStep stepI (row, values, input))).val.map
        (toAtomic listCarrier) (toAtomic_measurable listCarrier) =
      ((toRow (toAtomic rowCarrier row)).kernel (toAtomic listCarrier values)).map
        (fun value => Problib.Analysis.Gaussian.snoc (toAtomic listCarrier values, value))
        (appendAt_measurable (toAtomic listCarrier values)) := by
  let parameters := interpret stepParameters stepI.1 (row, values, input)
  have outer : HigherOrder.Laws.embed .prob (space (.list .real)) (interpret drawStep stepI (row, values, input)) =
      HigherOrder.Laws.embed .prob (space (.list .real))
        (interpret (Phrase.bind (Normal.Polar.Family.gaussian.rename parameterPlace)
          (Phrase.ret appendDrawn)) stepI.2 (parameters, row, values, input)) := by
    refine (HigherOrder.interpret_bind_embed (Phrase.ret stepParameters) _ stepI (row, values, input)).trans ?_
    rw [HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit, QuasiBorel.SFinite.pure_bind]
    simp only [QuasiBorel.Hom.comp_apply]
    congr 2
  have inner := HigherOrder.interpret_bind_embed (Normal.Polar.Family.gaussian.rename parameterPlace)
    (Phrase.ret appendDrawn) stepI.2 (parameters, row, values, input)
  rw [outer]
  erw [inner]
  rw [QuasiBorel.SFinite.bind_val]
  refine (map_bind_pointwise _ _ _ _
    (fun value => Problib.Analysis.Gaussian.snoc (toAtomic listCarrier values, toAtomic .real value))
    (MeasurableMap.comp (appendAt_measurable _) (toAtomic_measurable .real)) fun value => ?_).trans ?_
  · show (HigherOrder.Laws.embed .prob (space (.list .real)) (HigherOrder.Laws.unit .prob _
        (interpret appendDrawn stepI.2.2 (value, parameters, row, values, input)))).val.map _ _ = _
    rw [HigherOrder.Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.map_dirac]
    exact congrArg (Measure.dirac _)
      (appendDrawn_carried evidence stepI.2.2 value parameters row values input)
  rw [← Measure.map_comp _ (toAtomic .real) _ (toAtomic_measurable .real)
    (appendAt_measurable (toAtomic listCarrier values)), ← HigherOrder.lawMeasure_eq .prob,
    HigherOrder.interpret_rename_at Normal.Polar.Family.gaussian gaussian_interpretable parameterPlace _ _ (parameters, ())
      (fun boundVar => by cases boundVar with | head => rfl | tail boundVar => cases boundVar),
    gaussian_lawMeasure]
  have carried : (toAtomicEnvironment Normal.Polar.Family.parameterEnvironment (parameters, ())).1 =
      ((toRow (toAtomic rowCarrier row)).mean (toAtomic listCarrier values), (toAtomic rowCarrier row).2.2) :=
    stepParameters_carried evidence stepI.1 row values input
  rw [carried]
  rfl

end Step


/-! ### The fold -/

section Fold

variable {c : Ctx}

/-- Host rows, read as Problib rows. -/
noncomputable def toRows (rows : List (space RowTy).Carrier) : List Row :=
  rows.map fun row => toRow (toAtomic rowCarrier row)

/-- One row's continuation, pushed to lists of reals, is the network's append
step at the row. -/
theorem drawStep_append (evidence : Semantics.FirstOrderContext c)
    (stepI : Interpretable (drawStep (c := c))) (input : (HigherOrder.environment c).Carrier)
    (row : (space RowTy).Carrier) (law : QuasiBorel.SFinite.Law (space (.list .real))) :
    (QuasiBorel.SFinite.bind law (HigherOrder.Fold.stepKernel drawStep stepI input row)).val.map
        (toAtomic listCarrier) (toAtomic_measurable listCarrier) =
      appendLaw (law.val.map (toAtomic listCarrier) (toAtomic_measurable listCarrier))
        (toRow (toAtomic rowCarrier row)) := by
  unfold appendLaw Measure.semiproduct HigherOrder.Fold.stepKernel
  rw [QuasiBorel.SFinite.bind_val, Measure.map_bind, Measure.map_bind, Measure.bind_map]
  refine congrArg law.val.bind (Kernel.ext fun values => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply, Kernel.map_apply, Kernel.attach_apply,
    Measure.map_comp]
  exact drawStep_law evidence stepI row values input

/-- The rest of the draw over host rows, pushed to lists of reals, is the left
fold of the rows' append steps. -/
theorem rest_law (evidence : Semantics.FirstOrderContext c)
    (stepI : Interpretable (drawStep (c := c))) (input : (HigherOrder.environment c).Carrier) :
    ∀ (rows : List (space RowTy).Carrier) (law : QuasiBorel.SFinite.Law (space (.list .real))),
      (QuasiBorel.SFinite.bind law (HigherOrder.Fold.rest drawStep stepI input rows)).val.map
          (toAtomic listCarrier) (toAtomic_measurable listCarrier) =
        (toRows rows).foldl appendLaw
          (law.val.map (toAtomic listCarrier) (toAtomic_measurable listCarrier))
  | [], law => by
      show (QuasiBorel.SFinite.bind law (QuasiBorel.SFinite.unit _)).val.map _ _ = _
      rw [QuasiBorel.SFinite.bind_unit]
      rfl
  | row :: rows, law => by
      show (QuasiBorel.SFinite.bind law (QuasiBorel.Hom.comp
          (QuasiBorel.SFinite.extend (HigherOrder.Fold.rest drawStep stepI input rows)) _)).val.map _ _ = _
      rw [← QuasiBorel.SFinite.bind_assoc, rest_law evidence stepI input rows,
        drawStep_append evidence stepI input row law]
      rfl

theorem drawStep_interpretable : Interpretable (drawStep (c := c)) :=
  ⟨(Interpretable.of_pure rfl : Interpretable (stepParameters (c := c))),
    gaussian_interpretable.rename parameterPlace,
    (Interpretable.of_pure rfl : Interpretable (appendDrawn (c := c)))⟩

theorem empty_interpretable : Interpretable (Phrase.ret (.listNil : Val c (.list .real))) :=
  (Interpretable.of_pure rfl : Interpretable (.listNil : Val c (.list .real)))

theorem networkDraw_interpretable {rows : Val c (.list RowTy)} (rowsI : Interpretable rows) :
    Interpretable (networkDraw rows) :=
  HigherOrder.Fold.foldM_interpretable empty_interpretable drawStep_interpretable rowsI

/-- The draw over rows has the left fold of the rows' append steps from the
empty list as its law. At a network's rows that is the network's law
(`Network.law`). -/
theorem networkDraw_law (evidence : Semantics.FirstOrderContext c) (rows : Val c (.list RowTy))
    (rowsI : Interpretable rows) (interpretable : Interpretable (networkDraw rows))
    (input : (HigherOrder.environment c).Carrier) :
    lawMeasure .prob listCarrier (interpret (networkDraw rows) interpretable input) =
      (toRows (interpret rows rowsI input)).foldl appendLaw (Measure.dirac _ []) := by
  rw [HigherOrder.lawMeasure_eq]
  have folded := HigherOrder.interpret_foldM (Phrase.ret .listNil) drawStep rows
    empty_interpretable drawStep_interpretable rowsI interpretable input
  unfold networkDraw at interpretable ⊢
  rw [folded]
  refine (rest_law evidence drawStep_interpretable input _ _).trans ?_
  rw [HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit, QuasiBorel.SFinite.pure_val,
    Measure.map_dirac]
  rfl

end Fold


/-! ### The shape pass, evaluated -/

section Shape

open Problib.Analysis.Gaussian (triangularFrom triangularFailure rowsOf)

variable {c : Ctx} (env : Env Semantics.base c)

/-- A failure position as the shape pass's answer. -/
def failureSum : Option Nat → Unit ⊕ Nat
  | none => .inl ()
  | some position => .inr position

theorem raggedFn_eval (pure : Pure (raggedFn (c := c))) (coefficients : List (List Carrier)) :
    (raggedFn (c := c)).eval Semantics.base pure env coefficients =
      failureSum (triangularFrom 0 coefficients) := by
  revert pure
  unfold raggedFn
  intro pure
  simp only [Phrase.eval, Var.get, Functions.lengthFn_eval, Functions.next_head_eval]
  generalize (0 : Nat) = start
  induction coefficients generalizing start with
  | nil => rfl
  | cons row rows holds =>
      simp only [BinaryOp.eval] at holds ⊢
      simp only [List.foldr_cons, triangularFrom]
      by_cases counted : row.length = start
      · subst counted
        simp only [Nat.beq_refl, ↓reduceIte]
        exact holds _
      · have different : Nat.beq row.length start = false := by
          cases found : Nat.beq row.length start
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true found) counted
        simp only [different, counted, ↓reduceIte]
        rfl

theorem natBeq (left right : Nat) : Nat.beq left right = decide (left = right) := by
  by_cases equal : left = right
  · subst equal
    simp [Nat.beq_refl]
  · cases found : Nat.beq left right
    · simp [equal]
    · exact absurd (Nat.eq_of_beq_eq_true found) equal

/-- The positive variances, read as reals. -/
def variances (variance : List (Ty.positive.denote Semantics.base)) : List Carrier :=
  variance.map Subtype.val

theorem failureFn_eval (pure : Pure (failureFn (c := c))) (intercept : List Carrier)
    (coefficients : List (List Carrier)) (variance : List (Ty.positive.denote Semantics.base)) :
    (failureFn (c := c)).eval Semantics.base pure env intercept coefficients variance =
      failureSum (triangularFailure intercept coefficients (variances variance)) := by
  revert pure
  unfold failureFn
  intro pure
  simp only [Phrase.eval, Var.get, Functions.lengthFn_eval]
  rw [raggedFn_eval]
  unfold triangularFailure
  cases triangularFrom 0 coefficients with
  | some position => rfl
  | none =>
      simp only [failureSum, BinaryOp.eval, natBeq, variances, List.length_map]
      by_cases interceptCounted : intercept.length = coefficients.length <;>
        by_cases varianceCounted : variance.length = coefficients.length <;>
        simp [interceptCounted, varianceCounted]

private theorem zip_rows (fallback : Ty.positive.denote Semantics.base) :
    ∀ (coefficients : List (List Carrier)) (intercept : List Carrier)
      (variance : List (Ty.positive.denote Semantics.base)),
      coefficients.length ≤ intercept.length → coefficients.length ≤ variance.length →
      (coefficients.foldr (fun row rest unread =>
          (unread.1.headD Construction.Dedekind.zero, row, unread.2.headD fallback) :: rest (unread.1.tail, unread.2.tail))
        (fun _ => []) (intercept, variance)).map toRow =
        rowsOf intercept coefficients (variances variance)
  | [], intercept, variance, _, _ => by cases intercept <;> cases variance <;> rfl
  | _ :: _, [], _, interceptLength, _ => absurd interceptLength (by simp)
  | _ :: _, _ :: _, [], _, varianceLength => absurd varianceLength (by simp)
  | row :: rows, first :: intercept, last :: variance, interceptLength, varianceLength => by
      simp only [List.foldr_cons, List.map_cons, List.headD_cons, List.tail_cons]
      exact congrArg (List.cons _) (zip_rows fallback rows intercept variance
        (Nat.le_of_succ_le_succ interceptLength) (Nat.le_of_succ_le_succ varianceLength))

theorem zipRowsFn_eval (pure : Pure (zipRowsFn (c := c))) (intercept : List Carrier)
    (coefficients : List (List Carrier)) (variance : List (Ty.positive.denote Semantics.base))
    (interceptLength : coefficients.length ≤ intercept.length)
    (varianceLength : coefficients.length ≤ variance.length) :
    ((zipRowsFn (c := c)).eval Semantics.base pure env intercept coefficients variance).map toRow =
      rowsOf intercept coefficients (variances variance) := by
  revert pure
  unfold zipRowsFn
  intro pure
  simp only [Phrase.eval, Var.get, Functions.headOf_eval, Functions.headOr_eval,
    Functions.tailOf_eval]
  simp only [positiveOne, Phrase.eval]
  exact zip_rows _ coefficients intercept variance interceptLength varianceLength

end Shape


/-! ### The block -/

section Block

open Problib.Analysis.Gaussian (triangularFailure rowsOf Shaped checkedLaw checkedLaw_failure
  checkedLaw_shaped triangularFailure_none)

/-- The block's context is first order. -/
theorem networkCarrier : Semantics.FirstOrderContext NetworkCtx :=
  ⟨.list .positive, .list (.list .real), .list .real, trivial⟩

/-- The block's answer is first order. -/
abbrev resultCarrier : Semantics.FirstOrder ResultTy := .sum .nat (.list .real)

theorem variances_positive (variance : List (Ty.positive.denote Semantics.base)) :
    ∀ value ∈ variances variance, Construction.Dedekind.lt Construction.Dedekind.zero value := by
  intro value member
  obtain ⟨positive, _, rfl⟩ := List.mem_map.mp member
  exact positive.property

/-- The intercepts, the coefficient rows and the variances an input carries. -/
noncomputable def intercepts (input : (HigherOrder.environment NetworkCtx).Carrier) : List Carrier :=
  (toAtomicEnvironment networkCarrier input).2.2.1

noncomputable def coefficientRows (input : (HigherOrder.environment NetworkCtx).Carrier) :
    List (List Carrier) :=
  (toAtomicEnvironment networkCarrier input).2.1

noncomputable def varianceList (input : (HigherOrder.environment NetworkCtx).Carrier) :
    List (Ty.positive.denote Semantics.base) :=
  (toAtomicEnvironment networkCarrier input).1

theorem networkRows?_failure (pure : Pure networkRows?) (raw : Env Semantics.base NetworkCtx)
    {position : Nat} (found : triangularFailure raw.2.2.1 raw.2.1 (variances raw.1) = some position) :
    networkRows?.eval Semantics.base pure raw = .inl position := by
  revert pure
  unfold networkRows?
  intro pure
  simp only [Phrase.eval, Var.get]
  rw [failureFn_eval, found]
  rfl

theorem networkRows?_shaped (pure : Pure networkRows?) (raw : Env Semantics.base NetworkCtx)
    (shaped : Shaped raw.2.2.1 raw.2.1 (variances raw.1)) :
    ∃ rows, networkRows?.eval Semantics.base pure raw = .inr rows ∧
      rows.map toRow = rowsOf raw.2.2.1 raw.2.1 (variances raw.1) := by
  revert pure
  unfold networkRows?
  intro pure
  simp only [Phrase.eval, Var.get]
  rw [failureFn_eval, triangularFailure_none.mpr shaped]
  refine ⟨_, rfl, zipRowsFn_eval _ _ _ _ _ (Nat.le_of_eq shaped.1.symm) ?_⟩
  have counted := shaped.2.1
  simp only [variances, List.length_map] at counted
  exact Nat.le_of_eq counted.symm

theorem gaussianNetwork_interpretable : Interpretable gaussianNetwork :=
  ⟨(Interpretable.of_pure rfl : Interpretable networkRows?),
    (Interpretable.of_pure rfl : Interpretable (Val.inl (Val.var .head) : Val (.nat :: NetworkCtx) ResultTy)),
    networkDraw_interpretable (Interpretable.of_pure rfl),
    (Interpretable.of_pure rfl :
      Interpretable (Val.inr (Val.var .head) : Val (.list .real :: .list RowTy :: NetworkCtx) ResultTy))⟩

/-- The checked law at raw lists: the point mass at `inl k` at the first
failure `k`, and the network's law in `inr` on shaped lists. -/
noncomputable def checkedAt (raw : Env Semantics.base NetworkCtx) :
    Measure Problib.Analysis.Gaussian.checkedSpace :=
  checkedLaw raw.2.2.1 raw.2.1 (variances raw.1) (variances_positive _)

/-- The block's law at its lists. -/
@[trust_claim] noncomputable def value :
    QuasiBorel.Hom (HigherOrder.environment NetworkCtx) (HigherOrder.laws .prob (space ResultTy)) :=
  interpret gaussianNetwork gaussianNetwork_interpretable

/-- The block's meaning is `value`. It holds by definition: `value` is the
block's own interpretation, and its content is `value_toGiry`. -/
@[trust_claim] theorem gaussianNetwork_law (interpretable : Interpretable gaussianNetwork)
    (input : (HigherOrder.environment NetworkCtx).Carrier) :
    interpret gaussianNetwork interpretable input = value input :=
  rfl

/-- The measure `value` stands for is the checked law of the lists it reads. -/
@[trust_claim] theorem value_toGiry (input : (HigherOrder.environment NetworkCtx).Carrier) :
    lawMeasure .prob resultCarrier (value input) =
      checkedAt (toAtomicEnvironment networkCarrier input) := by
  have interpretable := gaussianNetwork_interpretable
  show lawMeasure .prob resultCarrier (interpret gaussianNetwork interpretable input) =
    checkedLaw (intercepts input) (coefficientRows input) (variances (varianceList input))
      (variances_positive _)
  have pure : Pure networkRows? := rfl
  change lawMeasure .prob resultCarrier (HigherOrder.sumCases (interpret networkRows? interpretable.1)
    (interpret _ interpretable.2.1) (interpret _ interpretable.2.2) input) = _
  rw [HigherOrder.sumCases_apply]
  have related := toAtomic_interpret networkCarrier (.sum .nat (.list rowCarrier)) networkRows? pure
    interpretable.1 input
  generalize interpret networkRows? interpretable.1 input = value at related ⊢
  cases found : triangularFailure (intercepts input) (coefficientRows input)
      (variances (varianceList input)) with
  | some position =>
      rw [checkedLaw_failure _ found]
      rw [networkRows?_failure pure _ found] at related
      cases value with
      | inr rows => cases related
      | inl index =>
          show lawMeasure .prob resultCarrier
            (interpret (Phrase.ret (Val.inl (Val.var .head))) interpretable.2.1 (index, input)) = _
          have value := toAtomic_interpret (Semantics.FirstOrderContext.cons .nat networkCarrier)
            resultCarrier (Val.inl (Val.var .head) : Val (.nat :: NetworkCtx) ResultTy) rfl
            interpretable.2.1 (index, input)
          rw [HigherOrder.lawMeasure_eq, HigherOrder.interpret_ret_apply, HigherOrder.Laws.embed_unit,
            QuasiBorel.SFinite.pure_val, Measure.map_dirac, value]
          have carried : (Sum.inl (toAtomic .nat index) : Nat ⊕ (Ty.list RowTy).denote Semantics.base) =
              Sum.inl position := related
          simp only [Phrase.eval, Var.get, toAtomicEnvironment]
          exact congrArg (fun position => Measure.dirac Problib.Analysis.Gaussian.checkedSpace (Sum.inl position))
            (Sum.inl.inj carried)
  | none =>
      have shaped := triangularFailure_none.mp found
      rw [checkedLaw_shaped _ shaped]
      obtain ⟨rawRows, evaluated, zipped⟩ := networkRows?_shaped pure _ shaped
      rw [evaluated] at related
      cases value with
      | inl index => cases related
      | inr rows =>
          have carried : toRows rows = rowsOf (intercepts input) (coefficientRows input)
              (variances (varianceList input)) := by
            have mapped : List.map (toAtomic rowCarrier) (rows : List (space RowTy).Carrier) = rawRows :=
              Sum.inr.inj related
            exact ((List.map_map ..).symm.trans (congrArg (List.map toRow) mapped)).trans zipped
          show lawMeasure .prob resultCarrier
            (interpret (Phrase.bind (networkDraw (.var .head)) (Phrase.ret (Val.inr (Val.var .head))))
              interpretable.2.2 (rows, input)) = _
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
            networkDraw_law (Semantics.FirstOrderContext.cons (.list rowCarrier) networkCarrier)
              (.var .head) trivial]
          show (List.foldl appendLaw _ (toRows rows)).map _ _ = _
          rw [carried]
          rfl


/-- The block's first-order kernel is the checked law at the raw lists. -/
@[trust_claim] theorem gaussianNetwork_kernel
    (meaning : FirstOrderInterpretation networkCarrier resultCarrier gaussianNetwork)
    (raw : Env Semantics.base NetworkCtx) :
    meaning.kernel raw = checkedAt raw := by
  rw [FirstOrderInterpretation.kernel_apply]
  exact (value_toGiry _).trans
    (congrArg checkedAt (HigherOrder.toAtomicEnvironment_ofAtomicEnvironment networkCarrier raw))

/-- A call's first-order kernel is the checked law at the lists its arguments
evaluate to. -/
@[trust_claim] theorem gaussianNetwork_call_kernel {context : Ctx}
    {environment : Semantics.FirstOrderContext context}
    {substitution : RePPL.Ch.Substitution NetworkCtx context}
    (pure : ∀ {ty : Ty} (boundVar : Var NetworkCtx ty), Pure (substitution boundVar))
    (meaning : FirstOrderInterpretation environment resultCarrier (gaussianNetwork.subst substitution))
    (raw : Env Semantics.base context) :
    meaning.kernel raw = checkedAt (substitution.eval Semantics.base pure raw) := by
  rw [FirstOrderInterpretation.kernel_subst_apply meaning ⟨gaussianNetwork_interpretable⟩ pure]
  exact gaussianNetwork_kernel _ _

end Block

end RePPL.Distributions.GaussianVector
