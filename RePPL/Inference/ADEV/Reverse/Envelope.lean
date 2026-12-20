module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Carrier.Points
import Probability.Real.Grind

public import RePPL.Inference.ADEV.Reverse.Regular
public import RePPL.Inference.ADEV.Distributions.Normal.Quadratic
public import RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes
public import RePPL.Inference.ADEV.Distributions.Categorical
public import RePPL.Inference.ADEV.Rules.Integrability
public import Probability.Analysis.Real.Increment
meta import Trust.Claim

@[expose] public section

/-! Compositional integrability, quadratic/neural envelopes, and stochastic
`Request.Regular` certificates for reverse-mode ADEV (`ret`, `categorical`,
`gaussian`, `diagonalNormal`, multi-site `ELBO`, and neural activations). -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Envelope

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Analysis (categorical categoricalShare)
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Analysis (exp exp_positive)
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Scalar RePPL.Ch.Syntax
open RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Code
open RePPL.Inference.ADEV.Dual.Core
open RePPL.Inference.ADEV.Dual.Relation
open RePPL.Inference.ADEV.Dual.Admissibility
open RePPL.Inference.ADEV.Dual
open RePPL.Inference.ADEV.Rules
open RePPL.Inference.ADEV.Rules.Integrability
open RePPL.Inference.ADEV.Rules.Score
open RePPL.Inference.ADEV.Reverse.Request
open RePPL.Inference.ADEV.Reverse.Regular

/-! ### `BindIntegrable` for pure `ret` and discrete `categorical` binds -/

/-- The unit weight jet `(1, 0)` acts as the identity on any weight jet under
product-rule multiplication. -/
private theorem mul_unitJet_left (w : Jet.denote base) :
    (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) w.1.val),
      Carrier.Stock.Real.realLift (add (mul (selection.ofRat 0) w.1.val)
        (mul (selection.ofRat 1) w.2.val))) = w := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · show mul (selection.ofRat 1) w.1.val = w.1.val
    rw [ofRat_one, one_mul]
  · show add (mul (selection.ofRat 0) w.1.val) (mul (selection.ofRat 1) w.2.val) = w.2.val
    rw [ofRat_zero, ofRat_one, zero_mul, one_mul, zero_add]

/-- For `bind (.ret value) continuation`, admissibility of `value` and
soundness of the continuation suffice to prove `BindIntegrable`. Even a
continuation with several random draws needs no additional envelope here. -/
@[trust_claim] theorem bindIntegrable_of_ret {context : Ctx} {first ty : Ty} {right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty} {value : Val context first} (valuePure : Pure value)
    {continuationCode : Code (first :: context) right ty}
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) result
      continuationCode)
    (continuationGenerated : Generated (FirstOrderContext.cons firstType environment) result)
    (loss : Loss context result .two)
    (valueAdmissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two value valuePure (curve zero))
    (continuationSound : Sound continuation continuationGenerated (loss.weaken first)) :
    AlongRelated context loss.domain fun curve dualInput =>
      BindIntegrable
        (FirstOrderInterpretation.ret (e := environment) (o := firstType) (value := value) valuePure)
        continuation
        (Generated.ret (environment := environment) (result := firstType) value valuePure)
        continuationGenerated loss.toLossData curve dualInput .two := by
  intro curve dualInput related inside
  have admits := valueAdmissible curve dualInput related inside
  have valRelated := dualValue_related value valuePure related admits
  let dualVal := (dualValue value).eval base (dualValue_pure valuePure) dualInput
  obtain ⟨objective, slope, hSourceNear, _, hEst⟩ :=
    continuationSound (fun step => (value.eval base valuePure (curve step), curve step))
      (dualVal, dualInput) ⟨valRelated, related⟩ inside
  have hGenBind : ∀ {integrand : (Ty.product (dualTy ty) Jet).denote base → ENNReal},
      ENNRealMeasurable
        (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder)) integrand →
      lintegral
        (((Generated.bind (Generated.ret (environment := environment) (result := firstType) value valuePure)
            continuationGenerated).interpretation).kernel dualInput)
        integrand =
      lintegral ((continuationGenerated.interpretation).kernel (dualVal, dualInput)) integrand := by
    intro integrand meas
    let run := Generated.pointRun (environment := environment) (firstType := firstType)
      continuationGenerated
    dsimp only [Generated.bind]
    erw [FirstOrderInterpretation.kernel_bind_apply (entry_firstOrder firstType) _
      ((FirstOrderInterpretation.ret (o := dual_firstOrder firstType)
        (Generated.entryDual_pure (dual_firstOrder firstType).total)).bind run)]
    rw [Generated.ret_kernel, Measure.dirac_bind]
    rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder firstType)
        (by simp [Core.Pure, Phrase.admitted, Ty.total, (dual_firstOrder firstType).total]) _ run,
      bind_return_apply (entry_firstOrder result) _
        (by simp [Core.Pure, Phrase.admitted, Body.mul, Ty.total,
          (dual_firstOrder firstType).total, (dual_firstOrder result).total]),
      FirstOrderInterpretation.kernel_rename_apply _ continuationGenerated.interpretation,
      skipPair_eval, lintegral_map _ _ _ meas]
    simp only [phrase_eval, Var.get]
    refine lintegral_congr _ fun entry => ?_
    simp only [Body.mul, phrase_eval, Var.get, BinaryOp.eval, widenValue_eval_val]
    have hW := mul_unitJet_left entry.2
    exact congrArg (fun w => integrand (entry.1, w)) hW
  have hEstWeak := loss.toLossData.weaken_estimates first hEst
  refine
    { source_size := hSourceNear.mono fun step hInt => by
        rw [FirstOrderInterpretation.kernel_ret_bind firstType valuePure (k := continuation)]
        exact hInt.elim fun parts _ => parts.lintegral_abs_finite
      primal_size := by
        rw [hGenBind (abs_measurable (loss.toLossData.primalReadout_measurable dualInput))]
        exact hEstWeak.1.elim fun parts _ => parts.lintegral_abs_finite
      tangent_size := by
        rw [hGenBind (abs_measurable (loss.toLossData.tangentReadout_measurable dualInput))]
        exact hEstWeak.2.elim fun parts _ => parts.lintegral_abs_finite
      primal_fibers := by
        rw [Generated.ret_kernel]
        exact (ae_dirac ((entry_firstOrder firstType).singleton_measurable _) rfl).mono
          fun _ hEq => by subst hEq; exact ⟨_, hEstWeak.1⟩
      tangent_fibers := by
        rw [Generated.ret_kernel]
        exact (ae_dirac ((entry_firstOrder firstType).singleton_measurable _) rfl).mono
          fun _ hEq => by subst hEq; exact ⟨_, hEstWeak.2⟩ }

/-- Finite intersection of `NearZeroOn` predicates indexed by a list. -/
theorem nearZeroOn_forall_list {ι : Type} {side : Side} {P : ι → selection.Carrier → Prop} :
    (xs : List ι) → (∀ x, x ∈ xs → NearZeroOn side (P x)) →
    NearZeroOn side fun step => ∀ x, x ∈ xs → P x step
  | [], _ => NearZeroOn.of_forall fun _ _ mem => nomatch mem
  | x :: xs, each =>
      ((each x List.mem_cons_self).and
        (nearZeroOn_forall_list xs fun y mem => each y (List.mem_cons_of_mem x mem))).mono
        fun _ both y mem => by
          rcases List.mem_cons.mp mem with same | inRest
          · subst same; exact both.1
          · exact both.2 y inRest

/-- Finite-list bind of `Measure.listSum` distributes over `listSum`. -/
theorem listSum_bind {α β : Type} {s1 : Space α} {s2 : Space β}
    (kernel : Kernel s1 s2) :
    (ms : List (Measure s1)) →
    (Measure.listSum ms).bind kernel = Measure.listSum (ms.map fun m => m.bind kernel)
  | [] => Measure.zero_bind kernel
  | m :: ms => by
      show (Measure.add m (Measure.listSum ms)).bind kernel =
        Measure.add (m.bind kernel) (Measure.listSum (ms.map fun m => m.bind kernel))
      rw [Measure.add_bind, listSum_bind kernel ms]

/-- `lintegral` against a `Measure.listSum` is finite whenever each summand's `lintegral` is finite. -/
theorem lintegral_listSum_finite {α : Type} {space : Space α} {f : α → ENNReal} :
    (ms : List (Measure space)) → (∀ m, m ∈ ms → ENNReal.Finite (lintegral m f)) →
    ENNReal.Finite (lintegral (Measure.listSum ms) f)
  | [], _ => by
      show ENNReal.Finite (lintegral (Measure.zero space) f)
      rw [lintegral_zero_measure]
      exact True.intro
  | m :: ms, each => by
      show ENNReal.Finite (lintegral (Measure.add m (Measure.listSum ms)) f)
      rw [lintegral_add_measure]
      exact ENNReal.add_finite (each m List.mem_cons_self)
        (lintegral_listSum_finite ms fun m' mem => each m' (List.mem_cons_of_mem m mem))

/-- `HasRealIntegral` against a `Measure.listSum` sums the certified integrals. -/
theorem listSum_hasRealIntegral {α : Type} {space : Space α} {f : α → selection.Carrier}
    (meas : MeasurableMap space borel f) {ι : Type} (m : ι → Measure space)
    (v : ι → selection.Carrier) (each : ∀ i, HasRealIntegral (m i) f (v i)) :
    (xs : List ι) →
      HasRealIntegral (Measure.listSum (xs.map m)) f
        (xs.foldr (fun i acc => Dedekind.add (v i) acc) zero)
  | [] => zero_hasRealIntegral meas
  | x :: xs => add_hasRealIntegral (each x) (listSum_hasRealIntegral meas m v each xs)

/-- A categorical draw has finite support. Once we establish `Sound` for the
continuation, we can prove `BindIntegrable` without a separate envelope, even
when the continuation makes further random choices. -/
@[trust_claim] theorem bindIntegrable_of_categorical {context : Ctx} {count : Nat} [NeZero count]
    {ty : Ty} {right : Grade} {environment : FirstOrderContext context} {result : FirstOrder ty}
    {weights : context ⊢ ℝ≥0^[count]} (weightsPure : Pure weights)
    {continuationCode : Code (.index [count] :: context) right ty}
    (continuation : FirstOrderInterpretation (FirstOrderContext.cons (.index [count]) environment)
      result continuationCode)
    (continuationGenerated : Generated (FirstOrderContext.cons (.index [count]) environment) result)
    (loss : Loss context result .two)
    (continuationSound : Sound continuation continuationGenerated (loss.weaken (.index [count]))) :
    AlongRelated context loss.domain fun curve dualInput =>
      BindIntegrable
        (RePPL.Distributions.Categorical.Call.callInterpretation count
          ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩)
        continuation
        (Generated.categoricalScore (environment := environment) weights weightsPure)
        continuationGenerated loss.toLossData curve dualInput .two := by
  intro curve dualInput related inside
  have laneSound : ∀ lane : Shape.Index [count],
      (NearZeroOn .two fun step => ENNReal.Finite
        (lintegral (continuation.kernel (lane, curve step))
          fun outcome => ENNReal.ofReal (abs (loss.value (curve step) outcome)))) ∧
      (∃ v, HasRealIntegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
        (loss.toLossData.primalReadout dualInput) v) ∧
      (∃ s, HasRealIntegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
        (loss.toLossData.tangentReadout dualInput) s) := by
    intro lane
    obtain ⟨obj, sl, hNear, _, hEst⟩ :=
      continuationSound (fun step => (lane, curve step)) (lane, dualInput)
        ⟨⟨LocallyConstant.const lane, rfl⟩, related⟩ inside
    have hEstWeak := loss.toLossData.weaken_estimates (.index [count]) hEst
    exact ⟨hNear.mono fun _ hInt => hInt.elim fun parts _ => parts.lintegral_abs_finite,
      ⟨_, hEstWeak.1⟩, ⟨_, hEstWeak.2⟩⟩
  have hAllSourceNear :=
    nearZeroOn_forall_list (Shape.enumerate [count]) fun lane _ => (laneSound lane).1
  have hLaneDrawFinite : ∀ {β : Type} {sp : Space β}
      (w : Shape.Index [count] → NNReal) (k : Kernel (Space.discrete (Shape.Index [count])) sp)
      (f : β → ENNReal),
      (∀ lane, ENNReal.Finite (lintegral (k lane) f)) →
      ENNReal.Finite (lintegral ((laneDraw count w).bind k) f) := by
    intro β sp w k f hEach
    by_cases hTot : laneTotal count w = NNReal.zero
    · rw [laneDraw_zero count w hTot]
      unfold categorical
      rw [listSum_bind]
      refine lintegral_listSum_finite _ fun m mem => ?_
      rcases List.mem_map.mp mem with ⟨m0, mem0, rfl⟩
      rcases List.mem_map.mp mem0 with ⟨lane, _, rfl⟩
      rw [Measure.smul_bind, Measure.dirac_bind, lintegral_smul_measure]
      exact ENNReal.mul_finite True.intro (hEach lane)
    · rw [laneDraw_positive count w hTot]
      unfold categorical
      rw [listSum_bind]
      refine lintegral_listSum_finite _ fun m mem => ?_
      rcases List.mem_map.mp mem with ⟨m0, mem0, rfl⟩
      rcases List.mem_map.mp mem0 with ⟨lane, _, rfl⟩
      rw [Measure.smul_bind, Measure.dirac_bind, lintegral_smul_measure]
      exact ENNReal.mul_finite True.intro (hEach lane)
  have hGenKernel : ∀ (integrand : (Ty.product (dualTy ty) Jet).denote base → ENNReal),
      ENNRealMeasurable
        (FirstOrder.space (.product (dual_firstOrder result) jetFirstOrder)) integrand →
      (∀ lane,
        ENNReal.Finite (lintegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
          fun entry =>
            let s := ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
            integrand (entry.1,
              (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
               Carrier.Stock.Real.realLift (add (mul s entry.2.1.val) (mul (selection.ofRat 1) entry.2.2.val)))))) →
      ENNReal.Finite (lintegral
        (((Generated.bind (Generated.categoricalScore (environment := environment) weights weightsPure)
            continuationGenerated).interpretation).kernel dualInput)
        integrand) := by
    intro integrand meas hLaneFin
    let run := Generated.pointRun (environment := environment) (firstType := .index [count])
      continuationGenerated
    let catGen := Generated.categoricalScore (environment := environment) weights weightsPure
    let stepInterp :=
      (FirstOrderInterpretation.ret
        (e := FirstOrderContext.cons (entry_firstOrder (.index [count])) (dual_firstOrderContext environment))
        (o := dual_firstOrder (.index [count]))
        (Generated.entryDual_pure (dual_firstOrder (.index [count])).total)).bind run
    have hOuter :
        (((Generated.bind catGen continuationGenerated).interpretation).kernel dualInput) =
        (catGen.interpretation.kernel dualInput).bind
          (stepInterp.kernel.precomp
            (fun entry => (entry, dualInput))
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ dualInput))) := by
      exact FirstOrderInterpretation.kernel_bind_apply (entry_firstOrder (.index [count]))
        (FirstOrderInterpretation.bind catGen.interpretation stepInterp)
        stepInterp dualInput
    rw [hOuter]
    let retVal : Val (.index [count] :: dualCtx context) (entryTy (.index [count])) :=
      .pair (.var .head) (.pair (.rat .all ⟨1, rfl⟩) (laneScore weights))
    let retPure : Pure retVal :=
      Bool.and_eq_true_iff.mpr ⟨(FirstOrder.index [count]).total, Bool.and_eq_true_iff.mpr ⟨rfl, laneScore_pure weightsPure⟩⟩
    let catEntry : Shape.Index [count] → (entryTy (.index [count])).denote base := fun lane =>
      (lane,
        (Carrier.Stock.Real.realLift (selection.ofRat 1),
         (laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)))
    have hCatEntryEq : (fun lane => retVal.eval base retPure (lane, dualInput)) = catEntry := by
      funext lane
      simp only [catEntry, retVal, phrase_eval, Var.get, LiteralForm.denote]
      rfl
    have hCatEntryMeas : MeasurableMap (Space.discrete (Shape.Index [count]))
        (FirstOrder.space (entry_firstOrder (.index [count]))) catEntry := by
      rw [← hCatEntryEq]
      exact MeasurableMap.comp
        (Evidence.valueMeasurable
          (FirstOrderContext.cons (.index [count]) (dual_firstOrderContext environment))
          (entry_firstOrder (.index [count])) retVal retPure)
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ dualInput))
    have hCatLaw : catGen.interpretation.kernel dualInput =
        (laneDraw count ((scoreWeights weights).eval base (scoreWeights_pure weightsPure) dualInput)).map
          catEntry hCatEntryMeas := by
      dsimp only [catGen, Generated.categoricalScore, Generated.drawScore]
      erw [bind_return_apply (.index [count]) retVal retPure,
        RePPL.Distributions.Categorical.Law.code_reading
          (environment := dual_firstOrderContext environment)
          (scoreWeights_pure weightsPure) _ dualInput]
      exact Measure.map_congr_function _ _ _ hCatEntryEq
    rw [hCatLaw]
    erw [Measure.bind_map]
    refine hLaneDrawFinite _ _ integrand fun lane => ?_
    rw [Kernel.precomp_apply, Kernel.precomp_apply]
    dsimp only [stepInterp, catEntry]
    rw [FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder (.index [count]))
        (by simp [Core.Pure, Phrase.admitted, Ty.total]) (k := run),
      bind_return_apply (entry_firstOrder result) _
        (by simp [Core.Pure, Phrase.admitted, Body.mul, Ty.total, (dual_firstOrder result).total]),
      FirstOrderInterpretation.kernel_rename_apply _ continuationGenerated.interpretation,
      skipPair_eval, lintegral_map _ _ _ meas]
    simp only [Body.mul, phrase_eval, Var.get, BinaryOp.eval, widenValue_eval_val]
    exact hLaneFin lane
  have hMulPrimal : ∀ lane (entry : (Ty.product (dualTy ty) Jet).denote base),
      let s := ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
      loss.toLossData.primalReadout dualInput
        (entry.1,
          (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
           Carrier.Stock.Real.realLift (add (mul s entry.2.1.val) (mul (selection.ofRat 1) entry.2.2.val)))) =
      loss.toLossData.primalReadout dualInput entry := by
    intro lane entry
    show mul (loss.dual dualInput entry.1).1 (mul (selection.ofRat 1) entry.2.1.val) =
      mul (loss.dual dualInput entry.1).1 entry.2.1.val
    rw [ofRat_one, one_mul]
  have hMulTangent : ∀ lane (entry : (Ty.product (dualTy ty) Jet).denote base),
      let s := ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
      loss.toLossData.tangentReadout dualInput
        (entry.1,
          (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
           Carrier.Stock.Real.realLift (add (mul s entry.2.1.val) (mul (selection.ofRat 1) entry.2.2.val)))) =
      add (loss.toLossData.tangentReadout dualInput entry)
        (mul s (loss.toLossData.primalReadout dualInput entry)) := by
    intro lane entry
    show add (mul (loss.dual dualInput entry.1).2 (mul (selection.ofRat 1) entry.2.1.val))
      (mul (loss.dual dualInput entry.1).1
        (add (mul ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val entry.2.1.val)
          (mul (selection.ofRat 1) entry.2.2.val))) =
      add (add (mul (loss.dual dualInput entry.1).2 entry.2.1.val)
        (mul (loss.dual dualInput entry.1).1 entry.2.2.val))
      (mul ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
        (mul (loss.dual dualInput entry.1).1 entry.2.1.val))
    rw [ofRat_one]
    real_grind
  let catInterp := RePPL.Distributions.Categorical.Call.callInterpretation (environment := environment)
    count ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩
  refine
    { source_size := hAllSourceNear.mono fun step hAll => by
        rw [FirstOrderInterpretation.kernel_bind_apply (.index [count])
          (FirstOrderInterpretation.bind catInterp continuation) continuation]
        have hSrcEq :
            FirstOrderInterpretation.source (a := .index [count])
              (FirstOrderInterpretation.bind catInterp continuation) = catInterp := rfl
        rw [hSrcEq, RePPL.Distributions.Categorical.Call.call_law count
          ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩ catInterp]
        exact hLaneDrawFinite _ _ _ fun lane =>
          hAll lane (Shape.mem_enumerate [count] lane)
      primal_size := hGenKernel _ (abs_measurable (loss.toLossData.primalReadout_measurable dualInput)) fun lane => by
        have hCongr :
            lintegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
              (fun entry =>
                let s := ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
                ENNReal.ofReal (abs (loss.toLossData.primalReadout dualInput
                  (entry.1,
                    (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
                     Carrier.Stock.Real.realLift (add (mul s entry.2.1.val) (mul (selection.ofRat 1) entry.2.2.val))))))) =
            lintegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
              (fun entry => ENNReal.ofReal (abs (loss.toLossData.primalReadout dualInput entry))) :=
          lintegral_congr _ fun entry => congrArg (fun x => ENNReal.ofReal (abs x)) (hMulPrimal lane entry)
        rw [hCongr]
        exact (laneSound lane).2.1.elim fun _ hInt => hInt.elim fun parts _ => parts.lintegral_abs_finite
      tangent_size := hGenKernel _ (abs_measurable (loss.toLossData.tangentReadout_measurable dualInput)) fun lane => by
        obtain ⟨_, hP⟩ := (laneSound lane).2.1
        obtain ⟨_, hT⟩ := (laneSound lane).2.2
        let s := ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
        have hComb := hT.add (hP.smul s)
        have hCongr :
            lintegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
              (fun entry =>
                let s' := ((laneScore weights).eval base (laneScore_pure weightsPure) (lane, dualInput)).val
                ENNReal.ofReal (abs (loss.toLossData.tangentReadout dualInput
                  (entry.1,
                    (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
                     Carrier.Stock.Real.realLift (add (mul s' entry.2.1.val) (mul (selection.ofRat 1) entry.2.2.val))))))) =
            lintegral ((continuationGenerated.interpretation).kernel (lane, dualInput))
              (fun entry => ENNReal.ofReal (abs (add (loss.toLossData.tangentReadout dualInput entry)
                (mul s (loss.toLossData.primalReadout dualInput entry))))) :=
          lintegral_congr _ fun entry => congrArg (fun x => ENNReal.ofReal (abs x)) (hMulTangent lane entry)
        rw [hCongr]
        exact hComb.elim fun parts _ => parts.lintegral_abs_finite
      primal_fibers := Measure.ae_of_forall fun entry => (laneSound entry.1).2.1
      tangent_fibers := Measure.ae_of_forall fun entry => (laneSound entry.1).2.2 }

/-! ### Compositional `Normal.Quadratic` algebra -/

namespace Quadratic

theorem const (c : selection.Carrier) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun _ => c) :=
  ⟨c, zero, zero, fun _ => by real_grind⟩

theorem var :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => draw) :=
  ⟨zero, one, zero, fun _ => by real_grind⟩

theorem affine (offset scale : selection.Carrier) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => add offset (mul scale draw)) :=
  ⟨offset, scale, zero, fun _ => by real_grind⟩

theorem neg {f : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => Dedekind.neg (f draw)) := by
  obtain ⟨a, b, c, h⟩ := hf
  exact ⟨Dedekind.neg a, Dedekind.neg b, Dedekind.neg c, fun draw => by dsimp only; rw [h draw]; real_grind⟩

theorem add {f g : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f)
    (hg : RePPL.Inference.ADEV.Distributions.Normal.Quadratic g) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => Dedekind.add (f draw) (g draw)) := by
  obtain ⟨a1, b1, c1, h1⟩ := hf
  obtain ⟨a2, b2, c2, h2⟩ := hg
  exact ⟨Dedekind.add a1 a2, Dedekind.add b1 b2, Dedekind.add c1 c2,
    fun draw => by dsimp only; rw [h1 draw, h2 draw]; real_grind⟩

theorem sub {f g : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f)
    (hg : RePPL.Inference.ADEV.Distributions.Normal.Quadratic g) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => Dedekind.sub (f draw) (g draw)) := by
  obtain ⟨a1, b1, c1, h1⟩ := hf
  obtain ⟨a2, b2, c2, h2⟩ := hg
  exact ⟨Dedekind.sub a1 a2, Dedekind.sub b1 b2, Dedekind.sub c1 c2,
    fun draw => by dsimp only; rw [h1 draw, h2 draw]; real_grind⟩

theorem scaleLeft (s : selection.Carrier) {f : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => mul s (f draw)) := by
  obtain ⟨a, b, c, h⟩ := hf
  exact ⟨mul s a, mul s b, mul s c, fun draw => by dsimp only; rw [h draw]; real_grind⟩

theorem scaleRight (s : selection.Carrier) {f : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => mul (f draw) s) := by
  obtain ⟨a, b, c, h⟩ := hf
  exact ⟨mul a s, mul b s, mul c s, fun draw => by dsimp only; rw [h draw]; real_grind⟩

theorem divRight (s : selection.Carrier) {f : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => Dedekind.div (f draw) s) :=
  scaleRight (inverse s) hf

/-- An affine function in the standard Normal draw. -/
def AffineIn (f : selection.Carrier → selection.Carrier) : Prop :=
  ∃ a b : selection.Carrier, ∀ draw, f draw = Dedekind.add a (mul b draw)

theorem AffineIn.const (c : selection.Carrier) : AffineIn (fun _ => c) :=
  ⟨c, zero, fun _ => by real_grind⟩

theorem AffineIn.draw : AffineIn (fun draw => draw) :=
  ⟨zero, one, fun _ => by real_grind⟩

theorem AffineIn.affineAt (p : RePPL.Distributions.Normal.Typed) :
    AffineIn (fun draw => RePPL.Distributions.Normal.Affine.affineAt p draw) :=
  ⟨p.1.val, (Probability.Analysis.sqrt (NNReal.ofReal p.2.val)).val, fun _ => rfl⟩

theorem AffineIn.neg {f : selection.Carrier → selection.Carrier} (hf : AffineIn f) :
    AffineIn (fun draw => Dedekind.neg (f draw)) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨Dedekind.neg a, Dedekind.neg b, fun draw => by dsimp only; rw [h draw]; real_grind⟩

theorem AffineIn.add {f g : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) (hg : AffineIn g) :
    AffineIn (fun draw => Dedekind.add (f draw) (g draw)) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  exact ⟨Dedekind.add a1 a2, Dedekind.add b1 b2, fun draw => by dsimp only; rw [h1 draw, h2 draw]; real_grind⟩

theorem AffineIn.sub {f g : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) (hg : AffineIn g) :
    AffineIn (fun draw => Dedekind.sub (f draw) (g draw)) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  exact ⟨Dedekind.sub a1 a2, Dedekind.sub b1 b2, fun draw => by dsimp only; rw [h1 draw, h2 draw]; real_grind⟩

theorem AffineIn.scaleLeft (s : selection.Carrier) {f : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) : AffineIn (fun draw => mul s (f draw)) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨mul s a, mul s b, fun draw => by dsimp only; rw [h draw]; real_grind⟩

theorem AffineIn.scaleRight (s : selection.Carrier) {f : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) : AffineIn (fun draw => mul (f draw) s) := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨mul a s, mul b s, fun draw => by dsimp only; rw [h draw]; real_grind⟩

theorem AffineIn.divRight (s : selection.Carrier) {f : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) : AffineIn (fun draw => Dedekind.div (f draw) s) :=
  hf.scaleRight (inverse s)

theorem AffineIn.congr {f g : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) (eq : ∀ draw, f draw = g draw) : AffineIn g := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨a, b, fun draw => (eq draw).symm.trans (h draw)⟩

theorem AffineIn.ite_const (cond : Bool) {f g : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) (hg : AffineIn g) :
    AffineIn (fun draw => if cond then f draw else g draw) := by
  cases cond
  · exact hg
  · exact hf

theorem AffineIn.foldr_add {ι : Type} {f : ι → selection.Carrier → selection.Carrier}
    (each : ∀ i, AffineIn (f i)) :
    (xs : List ι) →
      AffineIn (fun draw => xs.foldr (fun i acc => Dedekind.add (f i draw) acc) (base.rat 0))
  | [] => AffineIn.const (base.rat 0)
  | i :: xs => (each i).add (AffineIn.foldr_add each xs)

theorem AffineIn.toQuadratic {f : selection.Carrier → selection.Carrier} (hf : AffineIn f) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic f := by
  obtain ⟨a, b, h⟩ := hf
  exact ⟨a, b, zero, fun draw => by rw [h draw]; real_grind⟩

theorem mul_affine {f g : selection.Carrier → selection.Carrier}
    (hf : AffineIn f) (hg : AffineIn g) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun draw => mul (f draw) (g draw)) := by
  obtain ⟨a1, b1, h1⟩ := hf
  obtain ⟨a2, b2, h2⟩ := hg
  exact ⟨mul a1 a2, Dedekind.add (mul a1 b2) (mul b1 a2), mul b1 b2,
    fun draw => by dsimp only; rw [h1 draw, h2 draw]; real_grind⟩

theorem ite_const (cond : Bool) {f g : selection.Carrier → selection.Carrier}
    (hf : RePPL.Inference.ADEV.Distributions.Normal.Quadratic f)
    (hg : RePPL.Inference.ADEV.Distributions.Normal.Quadratic g) :
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic
      (fun draw => if cond then f draw else g draw) := by
  cases cond
  · exact hg
  · exact hf

theorem foldr_add {ι : Type} {f : ι → selection.Carrier → selection.Carrier}
    (each : ∀ i, RePPL.Inference.ADEV.Distributions.Normal.Quadratic (f i)) :
    (xs : List ι) →
      RePPL.Inference.ADEV.Distributions.Normal.Quadratic
        (fun draw => xs.foldr (fun i acc => Dedekind.add (f i draw) acc) (base.rat 0))
  | [] => const (base.rat 0)
  | i :: xs => add (each i) (foldr_add each xs)

end Quadratic

/-! ### Compositional neural `QuadraticEnvelope` builders -/

private noncomputable def minReal (x y : selection.Carrier) : selection.Carrier :=
  neg (maxReal (neg x) (neg y))

private theorem min_le_left (x y : selection.Carrier) : le (minReal x y) x := by
  have h := le_max_left (neg x) (neg y)
  unfold minReal
  real_grind

private theorem min_le_right (x y : selection.Carrier) : le (minReal x y) y := by
  have h := le_max_right (neg x) (neg y)
  unfold minReal
  real_grind

/-- `tanh` is globally `1`-Lipschitz and bounded by `1`. -/
@[trust_claim] theorem tanh_abs_le_one (x : selection.Carrier) : le (abs (Carrier.Smooth.tanh x)) one :=
  abs_le.mpr ⟨le_of_lt (Carrier.Smooth.neg_one_lt_tanh x), le_of_lt (Carrier.Smooth.tanh_lt_one x)⟩

@[trust_claim] theorem tanh_lipschitz (x y : selection.Carrier) :
    le (abs (sub (Carrier.Smooth.tanh x) (Carrier.Smooth.tanh y))) (abs (sub x y)) := by
  let lo := sub (minReal x y) one
  let hi := add (maxReal x y) one
  have hBound : ∀ z, le (abs (sub one (mul (Carrier.Smooth.tanh z) (Carrier.Smooth.tanh z)))) one := by
    intro z
    have hSqNonneg : le zero (mul (Carrier.Smooth.tanh z) (Carrier.Smooth.tanh z)) :=
      mul_self_nonnegative _
    have hSqLe1 : le (mul (Carrier.Smooth.tanh z) (Carrier.Smooth.tanh z)) one := by
      have hAbs : le (abs (Carrier.Smooth.tanh z)) one := tanh_abs_le_one z
      have hProd : le (mul (abs (Carrier.Smooth.tanh z)) (abs (Carrier.Smooth.tanh z))) (mul one one) :=
        le_trans (mul_le_mul_nonnegative_right hAbs (abs_nonnegative _))
          (mul_le_mul_nonnegative_left hAbs (le_of_lt one_positive))
      rw [← abs_mul, abs_of_nonnegative hSqNonneg, mul_one] at hProd
      exact hProd
    rw [abs_of_nonnegative (by real_grind)]
    real_grind
  have hMvi := abs_sub_le_of_hasDerivative_bound
    (function := Carrier.Smooth.tanh)
    (derivative := fun z => sub one (mul (Carrier.Smooth.tanh z) (Carrier.Smooth.tanh z)))
    (lower := lo) (upper := hi) (bound := one) (first := y) (second := x)
    (fun z _ _ => RePPL.Inference.ADEV.Dual.Relation.Related.hasDerivative_tanh z)
    (fun z _ _ => hBound z)
    (by
      have := min_le_right x y; have := one_positive; simp only [lo]; real_grind)
    (by
      have := le_max_right x y; have := one_positive; simp only [hi]; real_grind)
    (by
      have := min_le_left x y; have := one_positive; simp only [lo]; real_grind)
    (by
      have := le_max_left x y; have := one_positive; simp only [hi]; real_grind)
  rwa [one_mul] at hMvi

/-- `logistic` is globally `1`-Lipschitz and bounded by `1`. -/
@[trust_claim] theorem logistic_lipschitz (x y : selection.Carrier) :
    le (abs (sub (Carrier.Smooth.logistic x) (Carrier.Smooth.logistic y))) (abs (sub x y)) := by
  let lo := sub (minReal x y) one
  let hi := add (maxReal x y) one
  have hBound : ∀ z, le (abs (mul (Carrier.Smooth.logistic z)
      (sub one (Carrier.Smooth.logistic z)))) one := by
    intro z
    have h0 := Carrier.Smooth.logistic_nonnegative z
    have h1 := Carrier.Smooth.logistic_le_one z
    have hSub : le zero (sub one (Carrier.Smooth.logistic z)) := by real_grind
    have hSub1 : le (sub one (Carrier.Smooth.logistic z)) one := by real_grind
    have hProdNonneg := mul_nonnegative h0 hSub
    rw [abs_of_nonnegative hProdNonneg]
    have hProd : le (mul (Carrier.Smooth.logistic z) (sub one (Carrier.Smooth.logistic z))) (mul one one) :=
      le_trans (mul_le_mul_nonnegative_right h1 hSub)
        (mul_le_mul_nonnegative_left hSub1 (le_of_lt one_positive))
    rwa [mul_one] at hProd
  have hMvi := abs_sub_le_of_hasDerivative_bound
    (function := Carrier.Smooth.logistic)
    (derivative := fun z => mul (Carrier.Smooth.logistic z) (sub one (Carrier.Smooth.logistic z)))
    (lower := lo) (upper := hi) (bound := one) (first := y) (second := x)
    (fun z _ _ => RePPL.Inference.ADEV.Reverse.Linear.hasDerivative_logistic z)
    (fun z _ _ => hBound z)
    (by
      have := min_le_right x y; have := one_positive; simp only [lo]; real_grind)
    (by
      have := le_max_right x y; have := one_positive; simp only [hi]; real_grind)
    (by
      have := min_le_left x y; have := one_positive; simp only [lo]; real_grind)
    (by
      have := le_max_left x y; have := one_positive; simp only [hi]; real_grind)
  rwa [one_mul] at hMvi

/-- `tanh` preserves `DiagonalNormal.Envelope.QuadraticEnvelope`. -/
@[trust_claim] theorem quadraticEnvelope_tanh {D : Nat} {context : Ctx}
    {domain : Env base context → Prop}
    {reading : Env base context → RePPL.Distributions.DiagonalNormal.Law.Draw D → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (env : RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope context
      domain reading size slope) :
    RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope context domain
      (fun input noise => Carrier.Smooth.tanh (reading input noise))
      (fun input => add one (size input)) slope :=
  env.lipschitz Carrier.Smooth.tanh (le_of_lt one_positive)
    (fun v => le_trans (tanh_abs_le_one v) (by have := abs_nonnegative v; real_grind))
    tanh_lipschitz

/-- `logistic` preserves `DiagonalNormal.Envelope.QuadraticEnvelope`. -/
@[trust_claim] theorem quadraticEnvelope_logistic {D : Nat} {context : Ctx}
    {domain : Env base context → Prop}
    {reading : Env base context → RePPL.Distributions.DiagonalNormal.Law.Draw D → selection.Carrier}
    {size : Env base context → selection.Carrier}
    {slope : Env base (dualCtx context) → selection.Carrier}
    (env : RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope context
      domain reading size slope) :
    RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope context domain
      (fun input noise => Carrier.Smooth.logistic (reading input noise))
      (fun input => add one (size input)) slope :=
  env.lipschitz Carrier.Smooth.logistic (le_of_lt one_positive)
    (fun v => by
      have h0 := Carrier.Smooth.logistic_nonnegative v
      have h1 := Carrier.Smooth.logistic_le_one v
      have hAbs : le (abs (Carrier.Smooth.logistic v)) one := by
        rw [abs_of_nonnegative h0]; exact h1
      have := abs_nonnegative v
      real_grind)
    logistic_lipschitz

/-- Any admissible parameter-only scalar expression (independent of noise) has
a `QuadraticEnvelope`. -/
@[trust_claim] theorem quadraticEnvelope_of_parameter_val {D : Nat} {context : Ctx}
    {domain : Env base context → Prop} (value : Val context (.real .all)) (pure : Pure value)
    (admissible : AlongRelated context domain fun curve _ => Admissible .two value pure (curve zero)) :
    RePPL.Inference.ADEV.Distributions.DiagonalNormal.Envelope.QuadraticEnvelope (D := D) context
      domain
      (fun input _ => (value.eval base pure input).val)
      (fun input => abs (value.eval base pure input).val)
      (fun dualInput =>
        add (abs ((dualValue value).eval base (dualValue_pure pure) dualInput).2.val) one) where
  size_le input noise :=
    RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes.le_mul_weight (abs_nonnegative _) noise
  slope_nonnegative dualInput := add_nonnegative (abs_nonnegative _) (le_of_lt one_positive)
  near curve dualInput related inside := by
    have rel := dualValue_related value pure related (admissible curve dualInput related inside)
    have moves := RePPL.Inference.ADEV.Rules.Envelope.moves_near
      (curve := fun step => (value.eval base pure (curve step)).val)
      (dual := (((dualValue value).eval base (dualValue_pure pure) dualInput).1.val,
                ((dualValue value).eval base (dualValue_pure pure) dualInput).2.val))
      rel.1 rel.2
    exact moves.mono fun step hm noise => by
      refine le_trans hm.2 ?_
      exact mul_le_mul_nonnegative_left
        (RePPL.Inference.ADEV.Distributions.DiagonalNormal.Lanes.le_mul_weight
          (add_nonnegative (abs_nonnegative _) (le_of_lt one_positive)) noise)
        (abs_nonnegative step)

/-! ### Stochastic `Request.Regular` certificates -/

/-- Under any measure `μ` with a certified nonnegative weight `W`, a family
`f(coords, ε)` with a uniform-in-`h` quadratic Fréchet remainder bounded by
`K · W(ε) · ‖h‖²` has a Fréchet differentiable expectation `E(coords) = ∫ f dμ`. -/
@[trust_claim] theorem scalarDiffAt_of_weighted_frechet {α : Type} {space : Space α} {d : Nat}
    {measure : Measure space} {weight : α → selection.Carrier} {weightInt : selection.Carrier}
    (weightIntegral : HasRealIntegral measure weight weightInt)
    (weightNonneg : ∀ ε, le zero (weight ε))
    {f : carrier d → α → selection.Carrier} {E : carrier d → selection.Carrier}
    (integrals : ∀ p, HasRealIntegral measure (f p) (E p))
    {grad : α → carrier d} {gradMean : carrier d}
    (gradIntegrals : ∀ i, HasRealIntegral measure (fun ε => grad ε i) (gradMean i))
    {point : carrier d} {radius K : selection.Carrier}
    (radiusPos : lt zero radius) (Knonneg : le zero K)
    (remainder : ∀ h, lt (supNorm h) radius → ∀ ε,
      le (abs (sub (sub (f (addVector point h) ε) (f point ε)) (dotVector (grad ε) h)))
         (mul (mul K (weight ε)) (mul (supNorm h) (supNorm h)))) :
    ScalarDiffAt E point := by
  have hDotInt : ∀ h : carrier d,
      HasRealIntegral measure (fun ε => dotVector (grad ε) h) (dotVector gradMean h) := by
    have go : ∀ (n : Nat) (v : α → carrier n) (m : carrier n),
        (∀ i, HasRealIntegral measure (fun ε => v ε i) (m i)) →
        (w : carrier n) → HasRealIntegral measure (fun ε => dotVector (v ε) w) (dotVector m w) := by
      intro n
      induction n with
      | zero =>
          intro _ _ _ _
          have z := (weightIntegral.smul zero)
          rw [zero_mul] at z
          exact z.congr fun ε => zero_mul (weight ε)
      | succ n ih =>
          intro v m hInt w
          have prev := ih (fun ε i => v ε i.castSucc) (fun i => m i.castSucc)
            (fun i => hInt i.castSucc) (fun i => w i.castSucc)
          have last := (hInt (Fin.last n)).smul (w (Fin.last n))
          have lastComm := last.congr fun ε => mul_comm (w (Fin.last n)) (v ε (Fin.last n))
          rw [mul_comm (w (Fin.last n)) (m (Fin.last n))] at lastComm
          exact prev.add lastComm
    exact go d grad gradMean gradIntegrals
  have hWIntNonneg : le zero weightInt := by
    have hNegZero : lintegral measure (fun ε => ENNReal.ofReal (Dedekind.neg (weight ε))) = ENNReal.zero := by
      rw [← lintegral_zero measure]
      refine lintegral_congr _ fun ε => ?_
      have hNp : le (Dedekind.neg (weight ε)) zero := by
        have := weightNonneg ε; real_grind
      exact ENNReal.ofReal_eq_zero_iff.mpr hNp
    obtain ⟨posM, negM, _, hNegM, hEq⟩ := (hasRealIntegral_iff_parts.mp weightIntegral).2
    rw [hNegZero] at hNegM
    have hNeg0 : negM = NNReal.zero := by
      change ENNReal.finite NNReal.zero = ENNReal.finite negM at hNegM
      cases hNegM; rfl
    rw [hEq, hNeg0, NNReal.toReal_zero, sub_zero]
    exact posM.property
  let C := add (mul K weightInt) one
  have hCPos : lt zero C := by
    have := mul_nonnegative Knonneg hWIntNonneg
    have := one_positive
    show lt zero (add (mul K weightInt) one)
    real_grind
  refine ⟨BoundedLinear.dot gradMean, fun eps peps => ?_⟩
  obtain ⟨r, pr, leRad, leEps⟩ := small_positive radiusPos (div_positive peps hCPos)
  refine ⟨r, pr, fun h hSmall => ?_⟩
  have hDiffInt : HasRealIntegral measure
      (fun ε => sub (sub (f (addVector point h) ε) (f point ε)) (dotVector (grad ε) h))
      (sub (sub (E (addVector point h)) (E point)) (dotVector gradMean h)) :=
    ((integrals (addVector point h)).sub (integrals point)).sub (hDotInt h)
  obtain ⟨parts, hPartsVal⟩ := hDiffInt
  have hAbsLe := parts.abs_value_le
  rw [hPartsVal] at hAbsLe
  have hCoeffNonneg : le zero (mul K (mul (supNorm h) (supNorm h))) :=
    mul_nonnegative Knonneg (mul_nonnegative (supNorm_nonnegative h) (supNorm_nonnegative h))
  have hDomInt : HasRealIntegral measure
      (fun ε => mul (mul K (mul (supNorm h) (supNorm h))) (weight ε))
      (mul (mul K (mul (supNorm h) (supNorm h))) weightInt) :=
    weightIntegral.smul (mul K (mul (supNorm h) (supNorm h)))
  have hDomNonneg : ∀ ε, le zero (mul (mul K (mul (supNorm h) (supNorm h))) (weight ε)) :=
    fun ε => mul_nonnegative hCoeffNonneg (weightNonneg ε)
  have hDomL := hDomInt.lintegral_ofReal hDomNonneg
  have hMono : ENNReal.le
      (lintegral measure fun ε => ENNReal.ofReal
        (abs (sub (sub (f (addVector point h) ε) (f point ε)) (dotVector (grad ε) h))))
      (ENNReal.ofReal (mul (mul K (mul (supNorm h) (supNorm h))) weightInt)) := by
    rw [← hDomL]
    refine lintegral_mono measure fun ε => ENNReal.ofReal_monotone ?_
    have hRem := remainder h (lt_of_lt_of_le hSmall leRad) ε
    have hAssoc : mul (mul K (weight ε)) (mul (supNorm h) (supNorm h)) =
        mul (mul K (mul (supNorm h) (supNorm h))) (weight ε) := by real_grind
    rwa [hAssoc] at hRem
  have hValLe : le (abs (sub (sub (E (addVector point h)) (E point)) (dotVector gradMean h)))
      (mul (mul K (mul (supNorm h) (supNorm h))) weightInt) :=
    (ENNReal.ofReal_le_ofReal_iff (abs_nonnegative _)
      (mul_nonnegative hCoeffNonneg hWIntNonneg)).mp (ENNReal.le_trans hAbsLe hMono)
  have hFinal : le (mul (mul K (mul (supNorm h) (supNorm h))) weightInt) (mul eps (supNorm h)) := by
    have hAssoc : mul (mul K (mul (supNorm h) (supNorm h))) weightInt =
        mul (mul (mul K weightInt) (supNorm h)) (supNorm h) := by real_grind
    rw [hAssoc]
    refine mul_le_mul_nonnegative_right ?_ (supNorm_nonnegative h)
    have hCLe : le (mul K weightInt) C := by have := one_positive; simp only [C]; real_grind
    have s1 := mul_le_mul_nonnegative_right hCLe (supNorm_nonnegative h)
    have s2 := mul_le_mul_nonnegative_left (le_of_lt (lt_of_lt_of_le hSmall leEps)) (le_of_lt hCPos)
    rw [mul_div_cancel _ (nonzero_of_positive hCPos)] at s2
    exact le_trans s1 s2
  rw [Regular.supNorm_one]
  exact le_trans hValLe hFinal

/-- `Regular` for a `categorical` bind whose weights are `ValDiff` and strictly
positive, and whose per-lane expectations are `ScalarDiffAt`. -/
@[trust_claim] theorem regular_of_bindCategorical {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} {count : Nat} [NeZero count] {right : Grade}
    {weights : Val [ty] (.tensor [count] (.real .nonneg))} (weightsPure : Pure weights)
    {body : Code (.index [count] :: [ty]) right (.real .all)}
    (bodyInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (.index [count]) euclidean.parameter_context) (.real .all) body)
    (balls : ValidBalls euclidean valid)
    (weightsDiff : ValDiff weights weightsPure)
    (weightsPos : ∀ env lane, lt zero ((weights.eval base weightsPure env) lane).val)
    (laneExp : Shape.Index [count] → carrier euclidean.dimension → selection.Carrier)
    (laneInt : ∀ lane (point : { point // valid point }),
      HasRealIntegral (bodyInterp.kernel (lane, (point.val, ()))) (fun s => s.val)
        (laneExp lane (euclidean.flatten point.val)))
    (laneDiff : ∀ lane (point : { point // valid point }),
      ScalarDiffAt (laneExp lane) (euclidean.flatten point.val)) :
    Request.Regular euclidean valid
      ((FirstOrderInterpretation.bind
          (RePPL.Distributions.Categorical.Call.callInterpretation count
            ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩)
          bodyInterp).kernel.precomp
        (encodeParameter valid) (encodeParameter_measurable euclidean valid)) := by
  let wAt (coords : carrier euclidean.dimension) (lane : Shape.Index [count]) : selection.Carrier :=
    (weights.eval base weightsPure (euclidean.unflatten coords, ()) lane).val
  let totalAt (coords : carrier euclidean.dimension) : selection.Carrier :=
    (Shape.enumerate [count]).foldr (fun lane acc => add (wAt coords lane) acc) zero
  let expectation (coords : carrier euclidean.dimension) : selection.Carrier :=
    (Shape.enumerate [count]).foldr
      (fun lane acc => add (mul (div (wAt coords lane) (totalAt coords)) (laneExp lane coords)) acc)
      zero
  have hNonempty : Shape.enumerate [count] ≠ [] := (indexLanes count).nonempty
  have hTotalEq : ∀ coords,
      (laneTotal count (weights.eval base weightsPure (euclidean.unflatten coords, ()))).toReal =
        totalAt coords := by
    intro coords
    have go : ∀ (xs : List (Shape.Index [count])),
        (NNReal.additiveLaws.listSum
          (xs.map (weights.eval base weightsPure (euclidean.unflatten coords, ())))).toReal =
        xs.foldr (fun lane acc => add (wAt coords lane) acc) zero := by
      intro xs
      induction xs with
      | nil => exact NNReal.toReal_zero
      | cons lane rest ih =>
          show (NNReal.add _ _).toReal = add (wAt coords lane) _
          rw [NNReal.toReal_add, ih]
          rfl
    exact go (Shape.enumerate [count])
  have hTotalPos : ∀ coords, lt zero (totalAt coords) := by
    intro coords
    have go : ∀ (xs : List (Shape.Index [count])), xs ≠ [] →
        lt zero (xs.foldr (fun lane acc => add (wAt coords lane) acc) zero) := by
      intro xs hne
      induction xs with
      | nil => exact absurd rfl hne
      | cons lane rest tail_ih =>
          have h1 := weightsPos (euclidean.unflatten coords, ()) lane
          have h2 : le zero (rest.foldr (fun l acc => add (wAt coords l) acc) zero) := by
            clear h1 hne tail_ih
            induction rest with
            | nil => exact le_refl zero
            | cons l ls ih => exact add_nonnegative (le_of_lt (weightsPos _ l)) ih
          show lt zero (add (wAt coords lane) (rest.foldr (fun l acc => add (wAt coords l) acc) zero))
          real_grind
    exact go (Shape.enumerate [count]) hNonempty
  refine regular_of_expectation expectation (fun point => ?_) balls (fun point => ?_)
  · let coords := euclidean.flatten point.val
    have hUnflat : euclidean.unflatten coords = point.val := euclidean.unflatten_flatten point.val
    let catInterp := RePPL.Distributions.Categorical.Call.callInterpretation
      (environment := euclidean.parameter_context) count ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩
    have hBind :
        ((FirstOrderInterpretation.bind catInterp bodyInterp).kernel (point.val, ())) =
        (laneDraw count (weights.eval base weightsPure (point.val, ()))).bind
          (bodyInterp.kernel.precomp (fun lane => (lane, (point.val, ())))
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ (point.val, ())))) := by
      rw [FirstOrderInterpretation.kernel_bind_apply (.index [count])
        (FirstOrderInterpretation.bind catInterp bodyInterp) bodyInterp]
      have hSrc :
          FirstOrderInterpretation.source (a := .index [count])
            (FirstOrderInterpretation.bind catInterp bodyInterp) = catInterp := rfl
      rw [hSrc, RePPL.Distributions.Categorical.Call.call_law count
        ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩ catInterp]
      rfl
    rw [Kernel.precomp_apply]
    dsimp only [encodeParameter]
    show HasRealIntegral _ (fun sample : (ty% ℝ).denote base => sample.val) (expectation coords)
    rw [hBind]
    have hTotNe : laneTotal count (weights.eval base weightsPure (point.val, ())) ≠ NNReal.zero := by
      intro hz
      have h0 : (laneTotal count (weights.eval base weightsPure (point.val, ()))).toReal = zero := by
        rw [hz]; exact NNReal.toReal_zero
      rw [← hUnflat, hTotalEq coords] at h0
      exact nonzero_of_positive (hTotalPos coords) h0
    rw [laneDraw_positive count _ hTotNe]
    unfold categorical
    rw [listSum_bind]
    have hEqList :
        (List.map (fun m => m.bind (bodyInterp.kernel.precomp (fun l => (l, (point.val, ())))
              (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))))
          (List.map (fun category => Measure.smul (categoricalShare (indexLanes count).list
              (weights.eval base weightsPure (point.val, ())) category)
            (Measure.dirac (Space.discrete (Shape.Index [count])) category)) (indexLanes count).list)) =
        (Shape.enumerate [count]).map fun lane =>
          Measure.smul (categoricalShare (indexLanes count).list
              (weights.eval base weightsPure (point.val, ())) lane)
            (bodyInterp.kernel (lane, (point.val, ()))) := by
      rw [List.map_map]
      refine List.map_congr_left fun lane _ => ?_
      show (Measure.smul _ (Measure.dirac _ lane)).bind _ = _
      rw [Measure.smul_bind, Measure.dirac_bind]
      rfl
    rw [hEqList]
    refine listSum_hasRealIntegral (real_inclusion_measurable .all) _ _ (fun lane => ?_)
      (Shape.enumerate [count])
    have hSmul := smul_hasRealIntegral (bodyInterp.kernel (lane, (point.val, ())))
      (fun sample => sample.val)
      (NNReal.div (weights.eval base weightsPure (point.val, ()) lane)
        (laneTotal count (weights.eval base weightsPure (point.val, ()))))
      (laneInt lane point)
    have hShareEq : (NNReal.div (weights.eval base weightsPure (point.val, ()) lane)
        (laneTotal count (weights.eval base weightsPure (point.val, ())))).toReal =
        div (wAt coords lane) (totalAt coords) := by
      rw [NNReal.toReal_div, ← hUnflat, hTotalEq coords]
      rfl
    rwa [hShareEq] at hSmul
  · have hW : ∀ lane, ScalarDiffAt (fun coords => wAt coords lane) (euclidean.flatten point.val) :=
      fun lane => weightsDiff (euclidean_env_diffAt euclidean (euclidean.flatten point.val)) lane
    have hTot : ScalarDiffAt totalAt (euclidean.flatten point.val) := by
      have go : ∀ (xs : List (Shape.Index [count])),
          ScalarDiffAt (fun coords => xs.foldr (fun l acc => add (wAt coords l) acc) zero)
            (euclidean.flatten point.val) := by
        intro xs
        induction xs with
        | nil => exact ScalarDiffAt.const zero _
        | cons l ls ih => exact (hW l).add ih
      exact go (Shape.enumerate [count])
    have hTerm : ∀ lane,
        ScalarDiffAt (fun coords => mul (div (wAt coords lane) (totalAt coords)) (laneExp lane coords))
          (euclidean.flatten point.val) := fun lane =>
      ((hW lane).div hTot (nonzero_of_positive (hTotalPos (euclidean.flatten point.val)))).mul
        (laneDiff lane point)
    have go : ∀ (xs : List (Shape.Index [count])),
        ScalarDiffAt
          (fun coords => xs.foldr
            (fun l acc => add (mul (div (wAt coords l) (totalAt coords)) (laneExp l coords)) acc)
            zero)
          (euclidean.flatten point.val) := by
      intro xs
      induction xs with
      | nil => exact ScalarDiffAt.const zero _
      | cons l ls ih => exact (hTerm l).add ih
    exact go (Shape.enumerate [count])

/-- `Regular` for a `gaussian` draw bound into a pure return whose reparameterized
reading is `Normal.Quadratic` in the standard Normal draw (covers single-site
Gaussian ELBOs with arbitrarily deep neural mean/variance encoders!). -/
@[trust_claim] theorem regular_of_bindGaussian_quadratic {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop}
    {argument : Val [ty] RePPL.Distributions.Normal.Polar.Proposal.parameterType}
    (argEvidence : ValueEvidence euclidean.parameter_context
      RePPL.Distributions.Normal.Polar.Proposal.parameterOrder argument)
    {value : Val (.real .all :: [ty]) (.real .all)} (valuePure : Pure value)
    (balls : ValidBalls euclidean valid)
    (argDiff : ValDiff argument argEvidence.pure)
    (valueDiff : ValDiff value valuePure)
    (quad : ∀ env : Env base [ty],
      RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun draw =>
        (value.eval base valuePure
          (Carrier.Stock.Real.realLift
              (RePPL.Distributions.Normal.Affine.affineAt
                (argument.eval base argEvidence.pure env) draw),
            env)).val) :
    Request.Regular euclidean valid
      ((FirstOrderInterpretation.bind
          (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
            euclidean.parameter_context
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                euclidean.parameter_context argument argEvidence).pure v) _))
          (FirstOrderInterpretation.ret (o := .real .all) (value := value) valuePure)).kernel.precomp
        (encodeParameter valid) (encodeParameter_measurable euclidean valid)) := by
  let evalAt (coords : carrier euclidean.dimension) (draw : selection.Carrier) : selection.Carrier :=
    (value.eval base valuePure
      (Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt
            (argument.eval base argEvidence.pure (euclidean.unflatten coords, ())) draw),
        (euclidean.unflatten coords, ()))).val
  let expectation (coords : carrier euclidean.dimension) : selection.Carrier :=
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean (evalAt coords)
  refine regular_of_expectation expectation (fun point => ?_) balls (fun point => ?_)
  · rw [Kernel.precomp_apply]
    dsimp only [encodeParameter]
    show HasRealIntegral _ (fun sample : (ty% ℝ).denote base => sample.val)
      (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean
        (evalAt (euclidean.flatten point.val)))
    have hUnflat : euclidean.unflatten (euclidean.flatten point.val) = point.val :=
      euclidean.unflatten_flatten point.val
    have hInt := RePPL.Inference.ADEV.Distributions.Normal.Quadratic.return_integral
      euclidean.parameter_context argument argEvidence value valuePure (point.val, ())
      (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.integral (quad (point.val, ())))
    simpa only [evalAt, hUnflat] using hInt
  · have hAtDraw : ∀ draw : selection.Carrier,
        ScalarDiffAt (fun coords => evalAt coords draw) (euclidean.flatten point.val) := by
      intro draw
      have hEnv := euclidean_env_diffAt euclidean (euclidean.flatten point.val)
      have hArg := argDiff hEnv
      have hMean : ScalarDiffAt
          (fun coords => (argument.eval base argEvidence.pure (euclidean.unflatten coords, ())).1.val)
          (euclidean.flatten point.val) := hArg.1
      have hVar : ScalarDiffAt
          (fun coords => (argument.eval base argEvidence.pure (euclidean.unflatten coords, ())).2.val)
          (euclidean.flatten point.val) := hArg.2
      have hVarPos : lt zero
          (argument.eval base argEvidence.pure
            (euclidean.unflatten (euclidean.flatten point.val), ())).2.val :=
        (argument.eval base argEvidence.pure _).2.property
      have hSqrt : ScalarDiffAt
          (fun coords => (Probability.Analysis.sqrt
            (NNReal.ofReal (argument.eval base argEvidence.pure
              (euclidean.unflatten coords, ())).2.val)).val)
          (euclidean.flatten point.val) := hVar.sqrt hVarPos
      have hDraw : ScalarDiffAt
          (fun coords => RePPL.Distributions.Normal.Affine.affineAt
            (argument.eval base argEvidence.pure (euclidean.unflatten coords, ())) draw)
          (euclidean.flatten point.val) :=
        hMean.add (hSqrt.mul (ScalarDiffAt.const draw _))
      exact valueDiff ⟨hDraw, hEnv⟩
    have h2ne : selection.ofRat 2 ≠ zero := by
      refine nonzero_of_positive ?_
      rw [← ofRat_zero]
      exact (ofRat_lt_iff 0 2).mpr (by decide)
    exact ((hAtDraw one).add (hAtDraw (Dedekind.neg one))).div
      (ScalarDiffAt.const (selection.ofRat 2) _) h2ne

/-- A Gaussian draw followed by a continuation is regular under the following
conditions on the continuation's expectation. It is quadratic in the standard
draw `ε` and satisfies `ScalarDiffAt` at `ε = ±1`. We can apply this result
repeatedly to objectives with several Gaussian draws. -/
@[trust_claim] theorem regular_of_bindGaussian_iterated {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} {right : Grade}
    {argument : Val [ty] RePPL.Distributions.Normal.Polar.Proposal.parameterType}
    (argEvidence : ValueEvidence euclidean.parameter_context
      RePPL.Distributions.Normal.Polar.Proposal.parameterOrder argument)
    {body : Code (.real .all :: [ty]) right (.real .all)}
    (bodyInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (.real .all) euclidean.parameter_context) (.real .all) body)
    (balls : ValidBalls euclidean valid)
    (contExp : selection.Carrier → carrier euclidean.dimension → selection.Carrier)
    (contInt : ∀ (point : { point // valid point }) (z : (ty% ℝ).denote base),
      HasRealIntegral (bodyInterp.kernel (z, (point.val, ()))) (fun s => s.val)
        (contExp z.val (euclidean.flatten point.val)))
    (contSize : ∀ (point : { point // valid point }),
      ENNReal.Finite (lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun draw =>
        lintegral (bodyInterp.kernel
          (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt
              (argument.eval base argEvidence.pure (point.val, ())) draw),
           (point.val, ())))
          fun sample => ENNReal.ofReal (abs sample.val)))
    (quad : ∀ (point : { point // valid point }),
      RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun draw =>
        contExp
          (RePPL.Distributions.Normal.Affine.affineAt
            (argument.eval base argEvidence.pure (point.val, ())) draw)
          (euclidean.flatten point.val))
    (diffAtDraw : ∀ (draw : selection.Carrier) (point : { point // valid point }),
      ScalarDiffAt (fun coords =>
        contExp
          (RePPL.Distributions.Normal.Affine.affineAt
            (argument.eval base argEvidence.pure (euclidean.unflatten coords, ())) draw)
          coords) (euclidean.flatten point.val)) :
    Request.Regular euclidean valid
      ((FirstOrderInterpretation.bind
          (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
            euclidean.parameter_context
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                euclidean.parameter_context argument argEvidence).pure v) _))
          bodyInterp).kernel.precomp
        (encodeParameter valid) (encodeParameter_measurable euclidean valid)) := by
  let evalAt (coords : carrier euclidean.dimension) (draw : selection.Carrier) : selection.Carrier :=
    contExp
      (RePPL.Distributions.Normal.Affine.affineAt
        (argument.eval base argEvidence.pure (euclidean.unflatten coords, ())) draw)
      coords
  let expectation (coords : carrier euclidean.dimension) : selection.Carrier :=
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean (evalAt coords)
  refine regular_of_expectation expectation (fun point => ?_) balls (fun point => ?_)
  · let coords := euclidean.flatten point.val
    have hUnflat : euclidean.unflatten coords = point.val := euclidean.unflatten_flatten point.val
    let affineMap : selection.Carrier → (ty% ℝ).denote base := fun draw =>
      Carrier.Stock.Real.realLift
        (RePPL.Distributions.Normal.Affine.affineAt
          (argument.eval base argEvidence.pure (point.val, ())) draw)
    have hAffineMeas : MeasurableMap borel (realSpace .all) affineMap :=
      MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
        (RePPL.Distributions.Normal.Affine.affineAt_measurable _)
    let slicedKernel : Kernel borel (realSpace .all) :=
      (bodyInterp.kernel.precomp (fun z => (z, (point.val, ())))
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))).precomp
        affineMap hAffineMeas
    have hBind :
        ((FirstOrderInterpretation.bind
          (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
            euclidean.parameter_context
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                euclidean.parameter_context argument argEvidence).pure v) _))
          bodyInterp).kernel (point.val, ())) =
        RePPL.Inference.ADEV.Distributions.Normal.standardNormal.bind slicedKernel := by
      rw [FirstOrderInterpretation.kernel_bind_apply (.real .all) _ bodyInterp]
      have hSrc :
          FirstOrderInterpretation.source (a := .real .all)
            (FirstOrderInterpretation.bind
              (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
                euclidean.parameter_context
                (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
                (fun v => Meaning.Safe.of_pure
                  ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                    euclidean.parameter_context argument argEvidence).pure v) _))
              bodyInterp) =
          RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
            euclidean.parameter_context
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                euclidean.parameter_context argument argEvidence).pure v) _) := rfl
      rw [hSrc]
      erw [FirstOrderInterpretation.kernel_subst_apply _
        RePPL.Distributions.Normal.Polar.Reading.gaussianReading
        (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
          euclidean.parameter_context argument argEvidence).pure
        (fun v => Meaning.Safe.of_pure
          ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
            euclidean.parameter_context argument argEvidence).pure v) _)]
      change (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.kernel
        (argument.eval base argEvidence.pure (point.val, ()), ())).bind _ = _
      rw [RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine, Measure.bind_map]
    rw [Kernel.precomp_apply]
    dsimp only [encodeParameter]
    show HasRealIntegral _ (fun sample : (ty% ℝ).denote base => sample.val) (expectation coords)
    rw [hBind]
    have hOuter := RePPL.Inference.ADEV.Distributions.Normal.Quadratic.integral (quad point)
    have hExpEq : expectation coords =
        RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean (fun draw =>
          contExp (RePPL.Distributions.Normal.Affine.affineAt
            (argument.eval base argEvidence.pure (point.val, ())) draw) coords) := by
      simp only [expectation, evalAt, hUnflat]
    rw [hExpEq]
    exact Probability.Inference.Derivative.Continuous.hasRealIntegral_bind
      RePPL.Inference.ADEV.Distributions.Normal.standardNormal slicedKernel
      (real_inclusion_measurable .all)
      (contSize point)
      (Measure.ae_of_forall fun draw => contInt point (affineMap draw))
      hOuter
  · have h2ne : selection.ofRat 2 ≠ zero := by
      refine nonzero_of_positive ?_
      rw [← ofRat_zero]
      exact (ofRat_lt_iff 0 2).mpr (by decide)
    exact ((diffAtDraw one point).add (diffAtDraw (Dedekind.neg one) point)).div
      (ScalarDiffAt.const (selection.ofRat 2) _) h2ne

/-- `Regular` for a pure `let`-bind (`bind (.ret value) body`) whose continuation
expectation is `ScalarDiffAt` at every valid parameter. -/
@[trust_claim] theorem regular_of_bindRet {ty first : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} {right : Grade}
    (firstType : FirstOrder first) {value : Val [ty] first} (valuePure : Pure value)
    {body : Code (first :: [ty]) right (.real .all)}
    (bodyInterp : FirstOrderInterpretation
      (FirstOrderContext.cons firstType euclidean.parameter_context) (.real .all) body)
    (balls : ValidBalls euclidean valid)
    (expectation : carrier euclidean.dimension → selection.Carrier)
    (contInt : ∀ point : { point // valid point },
      HasRealIntegral
        (bodyInterp.kernel (value.eval base valuePure (point.val, ()), (point.val, ())))
        (fun s => s.val)
        (expectation (euclidean.flatten point.val)))
    (expDiff : ∀ point : { point // valid point },
      ScalarDiffAt expectation (euclidean.flatten point.val)) :
    Request.Regular euclidean valid
      ((FirstOrderInterpretation.bind
          (FirstOrderInterpretation.ret (e := euclidean.parameter_context) (o := firstType)
            (value := value) valuePure)
          bodyInterp).kernel.precomp
        (encodeParameter valid) (encodeParameter_measurable euclidean valid)) := by
  refine regular_of_expectation expectation (fun point => ?_) balls expDiff
  rw [Kernel.precomp_apply]
  dsimp only [encodeParameter]
  show HasRealIntegral _ (fun s : (ty% ℝ).denote base => s.val) (expectation (euclidean.flatten point.val))
  rw [FirstOrderInterpretation.kernel_ret_bind firstType valuePure (k := bodyInterp)]
  exact contInt point

/-! ### Biquadratic 2-site Gaussian integrability (`elboSplit`) -/

/-- A function of two standard Normal draws is biquadratic when it is
`Normal.Quadratic` in each draw holding the other fixed. -/
def Biquadratic (f : selection.Carrier → selection.Carrier → selection.Carrier) : Prop :=
  (∀ d2, RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun d1 => f d1 d2)) ∧
    (∀ d1, RePPL.Inference.ADEV.Distributions.Normal.Quadratic (fun d2 => f d1 d2))

theorem Biquadratic.tangent
    {f : selection.Carrier → selection.Carrier → selection.Carrier → selection.Carrier}
    (bi : ∀ step, Biquadratic (f step))
    {df : selection.Carrier → selection.Carrier → selection.Carrier}
    (moves : ∀ d1 d2, HasDerivative (fun step => f step d1 d2) zero (df d1 d2)) :
    Biquadratic df :=
  ⟨fun d2 => RePPL.Inference.ADEV.Distributions.Normal.Quadratic.tangent
      (fun step => (bi step).1 d2) (fun d1 => moves d1 d2),
   fun d1 => RePPL.Inference.ADEV.Distributions.Normal.Quadratic.tangent
      (fun step => (bi step).2 d1) (fun d2 => moves d1 d2)⟩

private theorem abs_quadratic_le {q : selection.Carrier → selection.Carrier}
    (hq : RePPL.Inference.ADEV.Distributions.Normal.Quadratic q) :
    ∃ M, le zero M ∧ ∀ draw, le (abs (q draw)) (mul M (add one (mul draw draw))) := by
  obtain ⟨a, b, c, shape⟩ := hq
  refine ⟨add (abs a) (add (abs b) (abs c)),
    add_nonnegative (abs_nonnegative _) (add_nonnegative (abs_nonnegative _) (abs_nonnegative _)),
    fun draw => ?_⟩
  rw [shape draw]
  have hSq : le zero (mul draw draw) := mul_self_nonnegative draw
  have h1 : le one (add one (mul draw draw)) := by have := hSq; real_grind
  have h2 : le (mul draw draw) (add one (mul draw draw)) := by have := one_positive; real_grind
  have hAbsDraw : le (abs draw) (add one (mul draw draw)) := by
    have hSqDiff : le zero (mul (sub (abs draw) one) (sub (abs draw) one)) :=
      mul_self_nonnegative _
    have hAbsSq : mul (abs draw) (abs draw) = mul draw draw := by
      rw [← abs_mul, abs_of_nonnegative hSq]
    have hExp : mul (sub (abs draw) one) (sub (abs draw) one) =
        sub (add (mul draw draw) one) (add (abs draw) (abs draw)) := by
      rw [← hAbsSq]; real_grind
    rw [hExp] at hSqDiff
    have := abs_nonnegative draw
    real_grind
  have t1 := abs_add_le a (add (mul b draw) (mul c (mul draw draw)))
  have t2 := abs_add_le (mul b draw) (mul c (mul draw draw))
  have b1 : le (abs a) (mul (abs a) (add one (mul draw draw))) := by
    have s := mul_le_mul_nonnegative_left h1 (abs_nonnegative a)
    rwa [mul_one] at s
  have b2 : le (abs (mul b draw)) (mul (abs b) (add one (mul draw draw))) := by
    rw [abs_mul]
    exact mul_le_mul_nonnegative_left hAbsDraw (abs_nonnegative b)
  have b3 : le (abs (mul c (mul draw draw))) (mul (abs c) (add one (mul draw draw))) := by
    rw [abs_mul, abs_of_nonnegative hSq]
    exact mul_le_mul_nonnegative_left h2 (abs_nonnegative c)
  have sumB := le_trans t1 (add_le_add b1 (le_trans t2 (add_le_add b2 b3)))
  have factor : add (mul (abs a) (add one (mul draw draw)))
      (add (mul (abs b) (add one (mul draw draw))) (mul (abs c) (add one (mul draw draw)))) =
      mul (add (abs a) (add (abs b) (abs c))) (add one (mul draw draw)) := by real_grind
  rwa [factor] at sumB

private theorem abs_biquadratic_le {f : selection.Carrier → selection.Carrier → selection.Carrier}
    (hf : Biquadratic f) :
    ∃ M, le zero M ∧ ∀ d1 d2,
      le (abs (f d1 d2)) (mul M (mul (add one (mul d1 d1)) (add one (mul d2 d2)))) := by
  obtain ⟨M0, hM0, b0⟩ := abs_quadratic_le (hf.1 zero)
  obtain ⟨M1, hM1, b1⟩ := abs_quadratic_le (hf.1 one)
  obtain ⟨Mm1, hMm1, bm1⟩ := abs_quadratic_le (hf.1 (Dedekind.neg one))
  let M := add (add M0 M0) (add (add M1 M1) (add Mm1 Mm1))
  have hM : le zero M := by
    simp only [M]; real_grind
  refine ⟨M, hM, fun d1 d2 => ?_⟩
  let w1 := add one (mul d1 d1)
  let w2 := add one (mul d2 d2)
  have hw1 : le zero w1 := by have := one_positive; have := mul_self_nonnegative d1; simp only [w1]; real_grind
  have hSq2 : le zero (mul d2 d2) := mul_self_nonnegative d2
  have hOneLeW2 : le one w2 := by have := hSq2; simp only [w2]; real_grind
  have hSq2LeW2 : le (mul d2 d2) w2 := by have := one_positive; simp only [w2]; real_grind
  have hAbs2LeW2 : le (abs d2) w2 := by
    have hSqDiff : le zero (mul (sub (abs d2) one) (sub (abs d2) one)) := mul_self_nonnegative _
    have hAbsSq : mul (abs d2) (abs d2) = mul d2 d2 := by
      rw [← abs_mul, abs_of_nonnegative hSq2]
    have hExp : mul (sub (abs d2) one) (sub (abs d2) one) =
        sub (add (mul d2 d2) one) (add (abs d2) (abs d2)) := by
      rw [← hAbsSq]; real_grind
    rw [hExp] at hSqDiff
    have := abs_nonnegative d2
    simp only [w2]; real_grind
  have h2 : lt zero (selection.ofRat 2) := by
    rw [← ofRat_zero]; exact (ofRat_lt_iff 0 2).mpr (by decide)
  have h12 : le one (selection.ofRat 2) := by
    rw [← ofRat_one]; exact (ofRat_le_iff 1 2).mpr (by decide)
  have hHalfPos : lt zero (inverse (selection.ofRat 2)) := by
    have h := div_positive one_positive h2
    rwa [div_eq_mul_inverse, one_mul] at h
  have hHalfLe1 : le (inverse (selection.ofRat 2)) one := by
    have s := mul_le_mul_nonnegative_right h12 (le_of_lt hHalfPos)
    have hInv : mul (selection.ofRat 2) (inverse (selection.ofRat 2)) = one := by
      rw [← div_eq_mul_inverse, div_self (nonzero_of_positive h2)]
    rwa [one_mul, hInv] at s
  have hAbsHalf : le (abs (inverse (selection.ofRat 2))) one := by
    rw [abs_of_nonnegative (le_of_lt hHalfPos)]; exact hHalfLe1
  have hLinCoeff : le (abs (mul (sub (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))))
      (mul (add M1 Mm1) w1) := by
    rw [abs_mul]
    have hDiff : le (abs (sub (f d1 one) (f d1 (Dedekind.neg one)))) (mul (add M1 Mm1) w1) := by
      rw [sub_eq_add_neg]
      have t := abs_add_le (f d1 one) (Dedekind.neg (f d1 (Dedekind.neg one)))
      rw [abs_neg] at t
      have s := le_trans t (add_le_add (b1 d1) (bm1 d1))
      have fac : add (mul M1 w1) (mul Mm1 w1) = mul (add M1 Mm1) w1 := by real_grind
      rwa [fac] at s
    have step := le_trans (mul_le_mul_nonnegative_left hAbsHalf (abs_nonnegative _))
      (by rw [mul_one]; exact hDiff)
    exact step
  have hSqCoeff : le (abs (sub (mul (add (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2)))
      (f d1 zero))) (mul (add (add M1 Mm1) M0) w1) := by
    rw [sub_eq_add_neg]
    have t := abs_add_le (mul (add (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2)))
      (Dedekind.neg (f d1 zero))
    rw [abs_neg] at t
    have hAvg : le (abs (mul (add (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))))
        (mul (add M1 Mm1) w1) := by
      rw [abs_mul]
      have hSum : le (abs (add (f d1 one) (f d1 (Dedekind.neg one)))) (mul (add M1 Mm1) w1) := by
        have s := le_trans (abs_add_le _ _) (add_le_add (b1 d1) (bm1 d1))
        have fac : add (mul M1 w1) (mul Mm1 w1) = mul (add M1 Mm1) w1 := by real_grind
        rwa [fac] at s
      exact le_trans (mul_le_mul_nonnegative_left hAbsHalf (abs_nonnegative _))
        (by rw [mul_one]; exact hSum)
    have s := le_trans t (add_le_add hAvg (b0 d1))
    have fac : add (mul (add M1 Mm1) w1) (mul M0 w1) = mul (add (add M1 Mm1) M0) w1 := by real_grind
    rwa [fac] at s
  rw [RePPL.Inference.ADEV.Distributions.Normal.Quadratic.expand (hf.2 d1) d2]
  have t1 := abs_add_le (f d1 zero)
    (add (mul (mul (sub (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))) d2)
      (mul (sub (mul (add (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))) (f d1 zero))
        (mul d2 d2)))
  have t2 := abs_add_le
    (mul (mul (sub (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))) d2)
    (mul (sub (mul (add (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))) (f d1 zero))
      (mul d2 d2))
  have p0 : le (abs (f d1 zero)) (mul (mul M0 w1) w2) :=
    le_trans (b0 d1) (by
      have s := mul_le_mul_nonnegative_left hOneLeW2 (mul_nonnegative hM0 hw1)
      rwa [mul_one] at s)
  have p1 : le (abs (mul (mul (sub (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))) d2))
      (mul (mul (add M1 Mm1) w1) w2) := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_nonnegative_right hLinCoeff (abs_nonnegative d2))
      (mul_le_mul_nonnegative_left hAbs2LeW2 (mul_nonnegative (add_nonnegative hM1 hMm1) hw1))
  have p2 : le (abs (mul (sub (mul (add (f d1 one) (f d1 (Dedekind.neg one))) (inverse (selection.ofRat 2))) (f d1 zero))
      (mul d2 d2))) (mul (mul (add (add M1 Mm1) M0) w1) w2) := by
    rw [abs_mul, abs_of_nonnegative hSq2]
    exact le_trans (mul_le_mul_nonnegative_right hSqCoeff hSq2)
      (mul_le_mul_nonnegative_left hSq2LeW2 (mul_nonnegative (add_nonnegative (add_nonnegative hM1 hMm1) hM0) hw1))
  have total := le_trans t1 (add_le_add p0 (le_trans t2 (add_le_add p1 p2)))
  have fac : add (mul (mul M0 w1) w2)
      (add (mul (mul (add M1 Mm1) w1) w2) (mul (mul (add (add M1 Mm1) M0) w1) w2)) =
      mul M (mul w1 w2) := by
    simp only [M]; real_grind
  rwa [fac] at total

/-- Every biquadratic integrand has finite double standard Normal absolute integral. -/
@[trust_claim] theorem biquadratic_lintegral_finite
    {f : selection.Carrier → selection.Carrier → selection.Carrier} (hf : Biquadratic f) :
    ENNReal.Finite
      (lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d1 =>
        lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
          ENNReal.ofReal (abs (f d1 d2))) := by
  obtain ⟨M, hM, hBound⟩ := abs_biquadratic_le hf
  have hW : HasRealIntegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal
      (fun d => add one (mul d d)) (add one one) :=
    (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.quadratic_mean one zero one).congr fun d => by
      real_grind
  have hWNonneg : ∀ d, le zero (add one (mul d d)) := fun d => by
    have := one_positive; have := mul_self_nonnegative d; real_grind
  have hInner : ∀ d1,
      lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal
        (fun d2 => ENNReal.ofReal (mul (mul M (add one (mul d1 d1))) (add one (mul d2 d2)))) =
      ENNReal.ofReal (mul (mul M (add one (mul d1 d1))) (add one one)) := fun d1 =>
    (hW.smul (mul M (add one (mul d1 d1)))).lintegral_ofReal fun d2 =>
      mul_nonnegative (mul_nonnegative hM (hWNonneg d1)) (hWNonneg d2)
  have hOuter :
      lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal
        (fun d1 => ENNReal.ofReal (mul (mul M (add one one)) (add one (mul d1 d1)))) =
      ENNReal.ofReal (mul (mul M (add one one)) (add one one)) :=
    (hW.smul (mul M (add one one))).lintegral_ofReal fun d1 =>
      mul_nonnegative (mul_nonnegative hM (by have := one_positive; real_grind)) (hWNonneg d1)
  have hLe : ENNReal.le
      (lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d1 =>
        lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
          ENNReal.ofReal (abs (f d1 d2)))
      (ENNReal.ofReal (mul (mul M (add one one)) (add one one))) := by
    rw [← hOuter]
    refine lintegral_mono _ fun d1 => ?_
    have hSwap : mul (mul M (add one one)) (add one (mul d1 d1)) =
        mul (mul M (add one (mul d1 d1))) (add one one) := by real_grind
    rw [hSwap, ← hInner d1]
    refine lintegral_mono _ fun d2 => ENNReal.ofReal_monotone ?_
    have hAssoc : mul M (mul (add one (mul d1 d1)) (add one (mul d2 d2))) =
        mul (mul M (add one (mul d1 d1))) (add one (mul d2 d2)) := by real_grind
    rw [← hAssoc]
    exact hBound d1 d2
  exact ENNReal.finite_of_le hLe True.intro

/-- A sound continuation over a real-valued bound variable automatically has
certified primal and tangent fiber integrals at EVERY dual input. -/
@[trust_claim] theorem continuation_real_fibers_of_sound {context : Ctx} {ty : Ty} {right : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {continuationCode : Code (.real .all :: context) right ty}
    {continuation : FirstOrderInterpretation (FirstOrderContext.cons (.real .all) environment) result
      continuationCode}
    {continuationGenerated : Generated (FirstOrderContext.cons (.real .all) environment) result}
    {loss : Loss context result .two}
    (continuationSound : Sound continuation continuationGenerated (loss.weaken (.real .all)))
    {curve : selection.Carrier → Env base context} {dualInput : Env base (dualCtx context)}
    (related : EnvRelated .two context curve dualInput)
    (inside : NearZeroOn .two fun step => loss.domain (curve step))
    (dualZ : (dualTy (.real .all)).denote base) :
    (∃ v, HasRealIntegral ((continuationGenerated.interpretation).kernel (dualZ, dualInput))
        (loss.toLossData.primalReadout dualInput) v) ∧
      (∃ s, HasRealIntegral ((continuationGenerated.interpretation).kernel (dualZ, dualInput))
        (loss.toLossData.tangentReadout dualInput) s) := by
  have hLine := RePPL.Inference.ADEV.Dual.line_related (side := .two) Euclidean.real dualZ.1 dualZ.2
  obtain ⟨_, _, _, _, hEst⟩ := continuationSound
    (fun step => (Euclidean.real.line dualZ.1 dualZ.2 step, curve step))
    (dualZ, dualInput) ⟨hLine, related⟩ inside
  have hEstW := loss.toLossData.weaken_estimates (.real .all) hEst
  exact ⟨⟨_, hEstW.1⟩, ⟨_, hEstW.2⟩⟩

/-- `BindIntegrable` for a two-site Gaussian bind
`z1 ← gaussian arg1; z2 ← gaussian arg2; return value` whose returned value is
biquadratic in `(draw1, draw2)`, with zero manual envelope boilerplate. -/
@[trust_claim] theorem bindIntegrable_of_gaussian_gaussian_ret {context : Ctx}
    (environment : FirstOrderContext context)
    (arg1 : context ⊢ RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (ev1 : ValueEvidence environment RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg1)
    (dualEv1 : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) (dualValue arg1))
    (arg2 : (context, ℝ) ⊢ RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (ev2 : ValueEvidence (FirstOrderContext.cons (.real .all) environment)
      RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg2)
    (dualEv2 : ValueEvidence
      (dual_firstOrderContext (FirstOrderContext.cons (.real .all) environment))
      (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) (dualValue arg2))
    (value : ((context, ℝ), ℝ) ⊢ ℝ) (valuePure : Pure value)
    (domain : Env base context → Prop)
    (continuationSound : Sound
      (FirstOrderInterpretation.bind
        (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
          (FirstOrderContext.cons (.real .all) environment)
          (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2)
          (fun v => Meaning.Safe.of_pure
            ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
              (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure v) _))
        (FirstOrderInterpretation.ret (o := .real .all) (value := value) valuePure))
      (Generated.bind
        (RePPL.Inference.ADEV.Distributions.Normal.generated
          (FirstOrderContext.cons (.real .all) environment)
          (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2) dualEv2)
        (Generated.ret (result := .real .all) value valuePure))
      ((Loss.identity context domain).weaken (.real .all)))
    (admissible1 : AlongRelated context domain fun curve _ =>
      Admissible .two arg1 ev1.pure (curve zero))
    (admissible2 : AlongRelated context domain fun curve _ =>
      ∀ z1, Admissible .two arg2 ev2.pure (z1, curve zero))
    (valueAdmissible : AlongRelated context domain fun curve _ =>
      ∀ z1 z2, Admissible .two value valuePure (z2, z1, curve zero))
    (biquad : AlongRelated context domain fun curve _ =>
      ∀ step,
        Biquadratic fun d1 d2 =>
          let z1 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1)
          let z2 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt
              (arg2.eval base ev2.pure (z1, curve step)) d2)
          (value.eval base valuePure (z2, z1, curve step)).val) :
    AlongRelated context domain fun curve dualInput =>
      BindIntegrable
        (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst environment
          (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg1)
          (fun v => Meaning.Safe.of_pure
            ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
              environment arg1 ev1).pure v) _))
        (FirstOrderInterpretation.bind
          (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
            (FirstOrderContext.cons (.real .all) environment)
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2)
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure v) _))
          (FirstOrderInterpretation.ret (o := .real .all) (value := value) valuePure))
        (RePPL.Inference.ADEV.Distributions.Normal.generated environment
          (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg1) dualEv1)
        (Generated.bind
          (RePPL.Inference.ADEV.Distributions.Normal.generated
            (FirstOrderContext.cons (.real .all) environment)
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2) dualEv2)
          (Generated.ret (result := .real .all) value valuePure))
        (Loss.identity context domain).toLossData curve dualInput .two := by
  intro curve dualInput related inside
  have adm1 := admissible1 curve dualInput related inside
  have adm2 := admissible2 curve dualInput related inside
  have admV := valueAdmissible curve dualInput related inside
  have bq := biquad curve dualInput related inside
  let loss := (Loss.identity context domain).toLossData
  let jets1 := (dualValue arg1).eval base dualEv1.pure dualInput
  let drawJet1 (d1 : selection.Carrier) :=
    RePPL.Inference.ADEV.Distributions.Normal.drawJet jets1
      (RePPL.Distributions.Normal.Affine.affineAt
        (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets1) d1)
  let jets2 (d1 : selection.Carrier) :=
    (dualValue arg2).eval base dualEv2.pure (drawJet1 d1, dualInput)
  let drawJet2 (d1 d2 : selection.Carrier) :=
    RePPL.Inference.ADEV.Distributions.Normal.drawJet (jets2 d1)
      (RePPL.Distributions.Normal.Affine.affineAt
        (RePPL.Inference.ADEV.Distributions.Normal.primalOf (jets2 d1)) d2)
  let valJet (d1 d2 : selection.Carrier) :=
    (dualValue value).eval base (dualValue_pure valuePure)
      (drawJet2 d1 d2, drawJet1 d1, dualInput)
  have hZ1Rel : ∀ d1,
      Related .two (ty% ℝ)
        (fun step => Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1))
        (drawJet1 d1) := fun d1 =>
    RePPL.Inference.ADEV.Distributions.Normal.affine_related arg1 ev1 dualEv1 related adm1 d1
  have hZ2Rel : ∀ d1 d2,
      Related .two (ty% ℝ)
        (fun step => Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt
            (arg2.eval base ev2.pure
              (Carrier.Stock.Real.realLift
                (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
               curve step)) d2))
        (drawJet2 d1 d2) := fun d1 d2 =>
    RePPL.Inference.ADEV.Distributions.Normal.affine_related arg2 ev2 dualEv2
      ⟨hZ1Rel d1, related⟩ (adm2 _) d2
  have hValRel : ∀ d1 d2,
      Related .two (ty% ℝ)
        (fun step => value.eval base valuePure
          (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt
              (arg2.eval base ev2.pure
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                 curve step)) d2),
           Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
           curve step))
        (valJet d1 d2) := fun d1 d2 =>
    dualValue_related value valuePure ⟨hZ2Rel d1 d2, hZ1Rel d1, related⟩ (admV _ _)
  let innerGen := Generated.bind
    (RePPL.Inference.ADEV.Distributions.Normal.generated
      (FirstOrderContext.cons (.real .all) environment)
      (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2) dualEv2)
    (Generated.ret (result := .real .all) value valuePure)
  let outerGen := RePPL.Inference.ADEV.Distributions.Normal.generated environment
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg1) dualEv1
  have hGenDouble : ∀ (integrand : (dualTy (ty% ℝ)).denote base × Jet.denote base → ENNReal),
      ENNRealMeasurable
        (FirstOrder.space (.product (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))) jetFirstOrder))
        integrand →
      lintegral (((Generated.bind outerGen innerGen).interpretation).kernel dualInput) integrand =
      lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d1 =>
        lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
          integrand (valJet d1 d2, (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero)) := by
    intro integrand meas
    let run := Generated.pointRun (environment := environment) (firstType := .real .all) innerGen
    dsimp only [Generated.bind]
    erw [FirstOrderInterpretation.kernel_bind_apply (entry_firstOrder (.real .all : FirstOrder (ty% ℝ))) _
      ((FirstOrderInterpretation.ret (o := dual_firstOrder (.real .all : FirstOrder (ty% ℝ)))
        (Generated.entryDual_pure (dual_firstOrder (.real .all : FirstOrder (ty% ℝ))).total)).bind run)]
    rw [Measure.lintegral_bind _ _ meas]
    simp only [outerGen, RePPL.Inference.ADEV.Distributions.Normal.generated]
    erw [FirstOrderInterpretation.kernel_ret_bind
        (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) dualEv1.pure
        (k := RePPL.Inference.ADEV.Distributions.Normal.drawnReading environment),
      bind_return_apply (.real .all) RePPL.Inference.ADEV.Distributions.Normal.drawReturn
        (RePPL.Inference.ADEV.Distributions.Normal.drawEvidence environment).pure,
      FirstOrderInterpretation.kernel_subst_apply _
        RePPL.Distributions.Normal.Polar.Reading.gaussianReading
        (RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_measurable environment).pure
        (fun v => Meaning.Safe.of_pure
          ((RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_measurable environment).pure v) _)]
    erw [RePPL.Inference.ADEV.Distributions.Normal.primalSubstitution_eval]
    change lintegral ((RePPL.Distributions.Normal.Polar.Reading.gaussianReading.kernel
      (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets1, ())).map _ _) _ = _
    rw [RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine]
    erw [Measure.map_comp]
    rw [lintegral_map _ _ _ (Kernel.lintegral_measurable _ meas)]
    refine lintegral_congr _ fun d1 => ?_
    rw [Kernel.precomp_apply,
      FirstOrderInterpretation.kernel_ret_bind (dual_firstOrder (.real .all : FirstOrder (ty% ℝ)))
        (by simp [Core.Pure, Phrase.admitted, Ty.total]) (k := run),
      bind_return_apply (entry_firstOrder (.real .all : FirstOrder (ty% ℝ))) _
        (by simp [Core.Pure, Phrase.admitted, Body.mul, Ty.total]),
      FirstOrderInterpretation.kernel_rename_apply _ innerGen.interpretation,
      skipPair_eval, lintegral_map _ _ _ meas]
    have hInner := RePPL.Inference.ADEV.Distributions.Normal.Quadratic.generated_return_lintegral
      (FirstOrderContext.cons (.real .all) environment) arg2 dualEv2 value valuePure
      (drawJet1 d1, dualInput)
      (integrand := fun entry =>
        integrand (entry.1,
          (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
           Carrier.Stock.Real.realLift (add (mul (selection.ofRat 0) entry.2.1.val)
             (mul (selection.ofRat 1) entry.2.2.val)))))
      (ENNRealMeasurable.comp meas
        (Space.pair_measurable (Space.first_measurable _ _)
          (Space.pair_measurable
            (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
              (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 1))
                (MeasurableMap.comp (real_inclusion_measurable .all)
                  (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))))
            (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
              (measurable_add
                (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 0))
                  (MeasurableMap.comp (real_inclusion_measurable .all)
                    (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))))
                (measurable_mul (MeasurableMap.constant _ _ (selection.ofRat 1))
                  (MeasurableMap.comp (real_inclusion_measurable .all)
                    (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))))))))
    have hDrawEval :
        (RePPL.Inference.ADEV.Distributions.Normal.drawReturn.eval base
          (RePPL.Inference.ADEV.Distributions.Normal.drawEvidence environment).pure
          (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt
              (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets1) d1), jets1, dualInput)) =
        (drawJet1 d1,
          (Carrier.Stock.Real.realLift (selection.ofRat 1),
           Carrier.Stock.Real.realLift (selection.ofRat 0))) := by
      simp only [RePPL.Inference.ADEV.Distributions.Normal.drawReturn,
        RePPL.Inference.ADEV.Distributions.Normal.drawTangent, unitJet, drawJet1,
        RePPL.Inference.ADEV.Distributions.Normal.drawJet, phrase_eval, Var.get]
      rfl
    rw [hDrawEval]
    simp only [Body.mul, phrase_eval, Var.get, BinaryOp.eval, widenValue_eval_val, Ty.share]
    change lintegral (innerGen.interpretation.kernel (drawJet1 d1, dualInput))
      (fun entry =>
        integrand (entry.1,
          (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) entry.2.1.val),
           Carrier.Stock.Real.realLift (add (mul (selection.ofRat 0) entry.2.1.val)
             (mul (selection.ofRat 1) entry.2.2.val))))) = _
    refine hInner.trans (lintegral_congr _ fun d2 => ?_)
    have hUnit :
        (Carrier.Stock.Real.realLift (mul (selection.ofRat 1) one),
         Carrier.Stock.Real.realLift (add (mul (selection.ofRat 0) one) (mul (selection.ofRat 1) zero))) =
        (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show mul (selection.ofRat 1) one = one; rw [ofRat_one, mul_one]
      · show add (mul (selection.ofRat 0) one) (mul (selection.ofRat 1) zero) = zero
        rw [ofRat_zero, ofRat_one, zero_mul, mul_zero, add_zero]
    exact congrArg (fun w => integrand (valJet d1 d2, w)) hUnit
  have hTanBi : Biquadratic fun d1 d2 => (valJet d1 d2).2.val :=
    Biquadratic.tangent bq fun d1 d2 => (hValRel d1 d2).2
  let src1Interp := RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst environment
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg1)
    (fun v => Meaning.Safe.of_pure
      ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
        environment arg1 ev1).pure v) _)
  let src2Interp := RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
    (FirstOrderContext.cons (.real .all) environment)
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2)
    (fun v => Meaning.Safe.of_pure
      ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
        (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure v) _)
  let innerInterp := FirstOrderInterpretation.bind src2Interp
    (FirstOrderInterpretation.ret (o := .real .all) (value := value) valuePure)
  refine
    { source_size := NearZeroOn.of_forall fun step => by
        rw [FirstOrderInterpretation.kernel_bind_apply (.real .all)
          (FirstOrderInterpretation.bind src1Interp innerInterp) innerInterp,
          Measure.lintegral_bind _ _ (abs_measurable (loss.value_measurable (curve step)))]
        have hSrc1 :
            (FirstOrderInterpretation.source (a := .real .all)
              (FirstOrderInterpretation.bind src1Interp innerInterp)).kernel (curve step) =
            RePPL.Inference.ADEV.Distributions.Normal.standardNormal.map
              (fun d1 => Carrier.Stock.Real.realLift
                (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1))
              (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
                (RePPL.Distributions.Normal.Affine.affineAt_measurable _)) := by
          erw [FirstOrderInterpretation.kernel_subst_apply _
            RePPL.Distributions.Normal.Polar.Reading.gaussianReading
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
              environment arg1 ev1).pure
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                environment arg1 ev1).pure v) _)]
          exact RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine _
        rw [hSrc1, lintegral_map _ _ _
          (Kernel.lintegral_measurable _ (abs_measurable (loss.value_measurable (curve step))))]
        have hInnerEq : ∀ d1,
            lintegral (innerInterp.kernel
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                 curve step))
              (fun outcome => ENNReal.ofReal (abs outcome.val)) =
            lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
              ENNReal.ofReal (abs (value.eval base valuePure
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt
                    (arg2.eval base ev2.pure
                      (Carrier.Stock.Real.realLift
                        (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                       curve step)) d2),
                 Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                 curve step)).val) := fun d1 => by
          rw [bind_return_apply (.real .all) value valuePure innerInterp]
          erw [FirstOrderInterpretation.kernel_subst_apply _
            RePPL.Distributions.Normal.Polar.Reading.gaussianReading
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
              (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure v) _)]
          change lintegral ((RePPL.Distributions.Normal.Polar.Reading.gaussianReading.kernel
            (arg2.eval base ev2.pure
              (Carrier.Stock.Real.realLift
                (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
               curve step), ())).map _ _) _ = _
          rw [RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine]
          erw [Measure.map_comp]
          exact lintegral_map _ _ _ (abs_measurable (real_inclusion_measurable .all))
        have hCon : (fun d1 => lintegral (innerInterp.kernel.precomp
                (fun z1 => (z1, curve step))
                (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1)))
              (fun outcome => ENNReal.ofReal (abs (loss.value (curve step) outcome)))) =
            (fun d1 => lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
              ENNReal.ofReal (abs (value.eval base valuePure
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt
                    (arg2.eval base ev2.pure
                      (Carrier.Stock.Real.realLift
                        (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                       curve step)) d2),
                 Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                 curve step)).val)) := funext hInnerEq
        rw [hCon]
        exact biquadratic_lintegral_finite (bq step)
      primal_size := by
        rw [hGenDouble _ (abs_measurable (loss.primalReadout_measurable dualInput))]
        have hEq : (fun d1 => lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
            ENNReal.ofReal (abs (loss.primalReadout dualInput
              (valJet d1 d2, (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero))))) =
            (fun d1 => lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
              ENNReal.ofReal (abs (value.eval base valuePure
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt
                    (arg2.eval base ev2.pure
                      (Carrier.Stock.Real.realLift
                        (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve zero)) d1),
                       curve zero)) d2),
                 Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve zero)) d1),
                 curve zero)).val)) := by
          funext d1
          refine lintegral_congr _ fun d2 => congrArg (fun x => ENNReal.ofReal (abs x)) ?_
          show mul (valJet d1 d2).1.val one = _
          rw [mul_one]
          exact (hValRel d1 d2).1.symm
        rw [hEq]
        exact biquadratic_lintegral_finite (bq zero)
      tangent_size := by
        rw [hGenDouble _ (abs_measurable (loss.tangentReadout_measurable dualInput))]
        have hEq : (fun d1 => lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
            ENNReal.ofReal (abs (loss.tangentReadout dualInput
              (valJet d1 d2, (Carrier.Stock.Real.realLift one, Carrier.Stock.Real.realLift zero))))) =
            (fun d1 => lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
              ENNReal.ofReal (abs (valJet d1 d2).2.val)) := by
          funext d1
          refine lintegral_congr _ fun d2 => congrArg (fun x => ENNReal.ofReal (abs x)) ?_
          show add (mul (valJet d1 d2).2.val one) (mul (valJet d1 d2).1.val zero) = (valJet d1 d2).2.val
          rw [mul_one, mul_zero, add_zero]
        rw [hEq]
        exact biquadratic_lintegral_finite hTanBi
      primal_fibers := Measure.ae_of_forall fun entry => by
        have hLine := RePPL.Inference.ADEV.Dual.line_related (side := .two) Euclidean.real entry.1.1 entry.1.2
        obtain ⟨_, _, _, _, hEst⟩ := continuationSound
          (fun step => (Euclidean.real.line entry.1.1 entry.1.2 step, curve step))
          (entry.1, dualInput) ⟨hLine, related⟩ inside
        exact ⟨_, ((Loss.identity context domain).toLossData.weaken_estimates (.real .all) hEst).1⟩
      tangent_fibers := Measure.ae_of_forall fun entry => by
        have hLine := RePPL.Inference.ADEV.Dual.line_related (side := .two) Euclidean.real entry.1.1 entry.1.2
        obtain ⟨_, _, _, _, hEst⟩ := continuationSound
          (fun step => (Euclidean.real.line entry.1.1 entry.1.2 step, curve step))
          (entry.1, dualInput) ⟨hLine, related⟩ inside
        exact ⟨_, ((Loss.identity context domain).toLossData.weaken_estimates (.real .all) hEst).2⟩ }

end RePPL.Inference.ADEV.Reverse.Envelope
