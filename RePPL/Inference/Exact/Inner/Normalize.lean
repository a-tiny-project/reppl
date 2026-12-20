module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Inner.Runtime
public import RePPL.Ch.Meaning.Safe.Normalize
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Inner.Normalize

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning.Space.Comparison Ch.Meaning.FirstOrder.Values Ch.Meaning Ch.Meaning.Safe.Normalize Ch.Meaning.Safe.Meaning Probability.Measure Probability.Real
open _root_.RePPL.Inference.Exact.Enumerate.Universe (letIn letIn_pure eval_letIn)

variable (ops : Enumerate.ListOps.Carrier) {context : Ctx} {ty : Ty}

def prependCode (rows : Val context (ops.Rows ty)) : Val context (Enumerate.Walk.Accum ops ty) :=
  let folded : Val (ops.Rows ty :: (.real .nonneg) :: ops.Rows ty :: context) (ops.Rows ty) :=
    ops.fold (Enumerate.Walk.prependStep ops (.tail .head)) (ch% sourceRows, weight, rest ⊢ rest)
      (ch% sourceRows, weight, rest ⊢ sourceRows)
  ch% (fun (sourceRows : ops.Rows ty) (weight : ℝ≥0) (rest : ops.Rows ty) => folded) rows

theorem prependCode_pure {rows : Val context (ops.Rows ty)} (total : ty.total = true)
    (pure : Core.Pure rows) : Core.Pure (prependCode ops rows) := by
  have rowsTotal := ops.total total
  have folded :=
    ops.fold_pure (context := ops.Rows ty :: (.real .nonneg) :: ops.Rows ty :: context) total
      rowsTotal (Enumerate.Walk.prependStep_pure ops total (weight := .tail .head))
      (start := .var .head) (rows := .var (.tail (.tail .head)))
      (by simp [Core.Pure, Phrase.admitted, rowsTotal])
      (by simp [Core.Pure, Phrase.admitted, rowsTotal])
  simp only [Core.Pure] at pure folded
  simp [prependCode, Core.Pure, Phrase.admitted, total_reads, rowsTotal, pure, folded]

theorem read_prependCode {rows : Val context (ops.Rows ty)} (total : ty.total = true)
    (pure : Core.Pure rows) (input : Env base context) (weight : NNReal)
    (rest : (ops.Rows ty).denote base) :
    ops.read
        ((prependCode ops rows).eval base (prependCode_pure ops total pure) input weight rest) =
      Enumerate.Walk.scaled weight (ops.read (rows.eval base pure input)) (ops.read rest) := by
  have rowsTotal := ops.total total
  simp only [prependCode, phrase_eval, Ty.share]
  refine (congrArg ops.read
      (ops.eval_fold total rowsTotal (Enumerate.Walk.prependStep_pure ops total)
        (by simp [Core.Pure, Phrase.admitted, rowsTotal])
        (by simp [Core.Pure, Phrase.admitted, rowsTotal]) _)).trans
    ?_
  refine (Enumerate.Walk.read_foldr_prepend ops total _ _ _).trans ?_
  simp only [phrase_eval, Var.get]

def normalizeCode (code : Val context (Enumerate.Walk.Accum ops ty)) :
    Val context (Enumerate.Walk.Accum ops ty) :=
  let mass : Val (ops.Rows ty :: context) (.real .nonneg) :=
    Enumerate.Walk.carrierExpect ops (ch% 1)
  let prepended : Val
      ((.real .nonneg) ::
        ops.Rows ty ::
        (.sum .unit (.real .nonneg)) ::
        (.real .nonneg) ::
        (.sum .unit (.real .nonneg)) ::
        (.real .nonneg) ::
        ops.Rows ty ::
        context)
      (Enumerate.Walk.Accum ops ty) :=
    prependCode ops (ch% sourceRows, total, reciprocal, weight, scaled, rest, factor ⊢ sourceRows)
  ch% let sourceRows := Enumerate.Walk.startCode ops code
      let total := mass
      let reciprocal : Unit ⊕ ℝ≥0 := match toNonzero? (toReal total) with
        | inl absent => inl ()
        | inr nonzero => inr (toNNReal (toReal (1 : ℝ≥0) / nonzero))
      fun weight =>
        let scaled : Unit ⊕ ℝ≥0 := match reciprocal with
          | inl absent => inl ()
          | inr factor => inr (weight * factor)
        fun rest => match scaled with
          | inl absent => rest
          | inr factor => (prepended : ℝ≥0 → ops.Rows ty → ops.Rows ty) factor rest

theorem normalizeCode_pure {code : Val context (Enumerate.Walk.Accum ops ty)}
    (total : ty.total = true) (pure : Core.Pure code) : Core.Pure (normalizeCode ops code) := by
  have rowsTotal := ops.total total
  have prepended :=
    prependCode_pure ops
      (context := (.real .nonneg) ::
        ops.Rows ty ::
        (.sum .unit (.real .nonneg)) ::
        (.real .nonneg) ::
        (.sum .unit (.real .nonneg)) ::
        (.real .nonneg) ::
        ops.Rows ty ::
        context)
      total (rows := .var (.tail (.tail (.tail (.tail (.tail (.tail .head)))))))
      (by simp [Core.Pure, Phrase.admitted, rowsTotal])
  apply letIn_pure rowsTotal
    (by simp [total_reads, rowsTotal]) (Enumerate.Walk.startCode_pure ops total pure)
  apply letIn_pure rfl
    (by simp [total_reads, rowsTotal]) (Enumerate.Walk.carrierExpect_pure ops total rfl)
  simp only [Core.Pure] at prepended
  simp [Core.Pure, Phrase.admitted, total_reads, rowsTotal, prepended]

open Classical in
theorem read_normalizeCode {code : Val context (Enumerate.Walk.Accum ops ty)}
    (total : ty.total = true) (pure : Core.Pure code) (input : Env base context) (weight : NNReal)
    (rest : (ops.Rows ty).denote base) :
    ops.read
        ((normalizeCode ops code).eval base (normalizeCode_pure ops total pure) input weight rest) =
      if (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure) input =
          NNReal.zero then
        ops.read rest
      else
        Enumerate.Walk.scaled
          (NNReal.mul weight
            (NNReal.div NNReal.one
              ((Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure)
                input)))
          (ops.read ((Enumerate.Walk.startCode ops code).eval base
            (Enumerate.Walk.startCode_pure ops total pure) input))
          (ops.read rest) := by
  have massRead := eval_letIn base (Runtime.totalCode_pure ops total pure)
    (Enumerate.Walk.startCode_pure ops total pure) (Enumerate.Walk.carrierExpect_pure ops total rfl)
    input
  change (Runtime.totalCode ops code).eval base _ input = _ at massRead
  by_cases zero : (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure) input = NNReal.zero
  · have classified : base.classify .nonzero
          ((Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure)
            input).val = .inl () :=
      classify_of_not_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero))
        fun nonzero => nonzero (by rw [zero]; exact NNReal.toReal_zero)
    simp only [normalizeCode, phrase_eval, Ty.share, Var.get, ← massRead, classified,
      ite_eq_left zero]
  · have nonzero := NNReal.toReal_ne_zero zero
    have classified : base.classify .nonzero
          ((Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure)
            input).val = .inr ⟨NNReal.toReal _, nonzero⟩ :=
      classify_of_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero)) nonzero
    simp only [normalizeCode, phrase_eval, Ty.share, Var.get, ← massRead, classified,
      ite_eq_right zero]
    refine (read_prependCode ops total
        (by simp [Core.Pure, Phrase.admitted, ops.total total]) _ _ _).trans
      ?_
    simp only [phrase_eval, Var.get, BinaryOp.eval, UnaryOp.eval]
    have reciprocal : NNReal.ofReal (Probability.Real.Construction.Dedekind.div
          (NNReal.toReal (NNReal.ofRat 1
            (by decide)))
          (NNReal.toReal ((Runtime.totalCode ops code).eval base
            (Runtime.totalCode_pure ops total pure) input))) =
        NNReal.div NNReal.one
          ((Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure)
            input) := by rw [NNReal.ofRat_one, ← NNReal.toReal_div, NNReal.ofReal_toReal]
    change Enumerate.Walk.scaled (NNReal.mul weight (NNReal.ofReal (Probability.Real.Construction.Dedekind.div
        (NNReal.toReal (NNReal.ofRat 1 (by decide))) (NNReal.toReal ((Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total pure) input)))))
      (ops.read ((Enumerate.Walk.startCode ops code).eval base (Enumerate.Walk.startCode_pure ops total pure) input))
      (ops.read rest) = _
    rw [reciprocal]

@[trust_claim] theorem kernel_normalizeOk_normalized {source : Code context .sfin ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (sourceMeaning : FirstOrderInterpretation environment result source) (input : Env base context)
    (ready : Measure.IsNormalizable (sourceMeaning.kernel input)) :
    (⟨Safe.normalizeOk sourceMeaning.safe⟩ : FirstOrderInterpretation environment result
          (Code.normalizeOk source)).kernel
        input = Measure.normalize (sourceMeaning.kernel input) ready := by
  have lawReady := sourceMeaning.meaning_normalizable input ready
  have measureEqual :
      (meaning source sourceMeaning.safe (ofAtomicEnvironmentHom environment input)).val.map
            (toAtomic result) (toAtomic_measurable result) = sourceMeaning.kernel input :=
    (lawMeasure_eq .sfin result _).symm.trans (sourceMeaning.kernel_apply input).symm
  rw [FirstOrderInterpretation.kernel_apply, lawMeasure_eq]
  change (meaning (Code.normalizeOk source) (Safe.normalizeOk sourceMeaning.safe)
    (ofAtomicEnvironmentHom environment input)).val.map _ _ = _
  rw [normalizeOk_normalized source _ sourceMeaning.safe _ lawReady, ← Measure.normalize_map]
  exact Measure.normalize_congr measureEqual _ _

@[trust_claim] theorem kernel_normalizeOk_zero {source : Code context .sfin ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    (sourceMeaning : FirstOrderInterpretation environment result source) (input : Env base context)
    (zero : sourceMeaning.kernel input Set.univ = ENNReal.zero) :
    (⟨Safe.normalizeOk sourceMeaning.safe⟩ : FirstOrderInterpretation environment result
          (Code.normalizeOk source)).kernel
        input = Measure.zero result.space := by
  have massZero : (meaning source sourceMeaning.safe (ofAtomicEnvironmentHom environment input)).val
        Set.univ = ENNReal.zero := by
    rw [FirstOrderInterpretation.kernel_apply, lawMeasure_eq] at zero
    change ((meaning source sourceMeaning.safe (ofAtomicEnvironmentHom environment input)).val.map
      (toAtomic result) (toAtomic_measurable result)) Set.univ = ENNReal.zero at zero
    have mapped := Measure.map_apply
      (meaning source sourceMeaning.safe (ofAtomicEnvironmentHom environment input)).val
      (toAtomic result) (toAtomic_measurable result) result.space.univ
    exact (by simpa only [Set.preimage_univ] using mapped.symm.trans zero)
  rw [FirstOrderInterpretation.kernel_apply, lawMeasure_eq]
  change (meaning (Code.normalizeOk source) (Safe.normalizeOk sourceMeaning.safe)
    (ofAtomicEnvironmentHom environment input)).val.map _ _ = _
  rw [normalizeOk_zeroMass source _ sourceMeaning.safe _ massZero,
    Probability.QuasiBorel.SFinite.zero_val, Measure.map_zero]

@[trust_claim] theorem emits_normalizeOk {source : Code context .sfin ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)} (total : ty.total = true)
    (emits : Enumerate.Walk.Emits ops source code) :
    Enumerate.Walk.Emits ops (Code.normalizeOk source) (normalizeCode ops code) := by
  refine ⟨normalizeCode_pure ops total emits.pure, fun environment result => ?_⟩
  obtain ⟨sourceMeaning, law⟩ := emits.sound environment result
  obtain ⟨_, totalLaw⟩ := Runtime.totalCode_correct ops emits environment result
  refine ⟨⟨Safe.normalizeOk sourceMeaning.safe⟩, fun input weight rest => ?_⟩
  rw [read_normalizeCode ops total emits.pure input weight rest]
  by_cases zero : (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total emits.pure) input = NNReal.zero
  · rw [ite_eq_left zero,
      kernel_normalizeOk_zero sourceMeaning input
        (by rw [← totalLaw input, zero]; rfl), Enumerate.Walk.smul_zero, Measure.zero_add]
  · have ready := Measure.IsNormalizable.of_finite_mass (totalLaw input).symm zero
    rw [ite_eq_right zero, Enumerate.Walk.measure_scaled,
      Enumerate.Walk.measure_start ops result.total emits.pure input (law input),
      kernel_normalizeOk_normalized sourceMeaning input ready,
      Measure.normalize_eq_of_total_eq _ ready (totalLaw input).symm, Measure.smul_smul,
      ← ENNReal.finite_mul_finite]

@[trust_claim] theorem promotionReady {source : Code context .sfin ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)}
    (emits : Enumerate.Walk.Emits ops source code) (environment : FirstOrderContext context)
    (result : FirstOrder ty)
    (nonzero : ∀ input,
      (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops result.total emits.pure)
          input ≠ NNReal.zero) :
    ∃ sourceMeaning : FirstOrderInterpretation environment result source,
      ∀ input, Measure.IsNormalizable (sourceMeaning.kernel input) := by
  obtain ⟨sourceMeaning, law⟩ := Runtime.totalCode_correct ops emits environment result
  exact ⟨sourceMeaning,
    fun input => Measure.IsNormalizable.of_finite_mass (law input).symm (nonzero input)⟩

@[trust_claim] theorem emits_promoteNormalizeOk {source : Code context .sfin ty}
    {code : Val context (Enumerate.Walk.Accum ops ty)} (total : ty.total = true)
    (emits : Enumerate.Walk.Emits ops source code)
    (nonzero : ∀ input,
      (Runtime.totalCode ops code).eval base (Runtime.totalCode_pure ops total emits.pure) input ≠
        NNReal.zero) :
    Enumerate.Walk.Emits ops (.promote (Code.normalizeOk source)) (normalizeCode ops code) := by
  have normalized := emits_normalizeOk ops total emits
  refine ⟨normalized.pure, fun environment result => ?_⟩
  obtain ⟨sourceMeaning, ready⟩ := promotionReady ops emits environment result nonzero
  obtain ⟨_, law⟩ := normalized.sound environment result
  refine ⟨sourceMeaning.promoteNormalizeOk ready, fun input weight rest => ?_⟩
  rw [FirstOrderInterpretation.kernel_promoteNormalizeOk_apply _ sourceMeaning input (ready input)]
  rw [← kernel_normalizeOk_normalized sourceMeaning input (ready input)]
  exact law input weight rest

def rowsNormalizeOk {source : Code context .sfin ty} (emitted : Enumerate.Walk.Result ops source) :
    Enumerate.Walk.Result ops (Code.normalizeOk source) := do
  let ⟨_, emits⟩ ← emitted
  if total : ty.total = true then return ⟨_, emits_normalizeOk ops total emits⟩
  else .error (.notTotal "normalizeOk" ty)

instance {source : Code context .sfin ty} [emitted : Enumerate.Walk.Emitted ops source] :
    Enumerate.Walk.Emitted ops (Code.normalizeOk source) :=
  ⟨rowsNormalizeOk ops emitted.result⟩

end RePPL.Inference.Exact.Inner.Normalize

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
