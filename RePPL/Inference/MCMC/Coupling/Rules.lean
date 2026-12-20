module
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Type.Glyph

import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Api
public import RePPL.Inference.MCMC.Coupling.Request
public import RePPL.Inference.MCMC.Then
public import RePPL.Inference.MCMC.Invariant.Sweep
public import RePPL.Inference.MCMC.Involutive
public import RePPL.Inference.MCMC.MH
public import RePPL.Inference.MCMC.HMC
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Surface.Derived.ListLaw
public import Probability.Inference.Invariance
public import Probability.Inference.Involutive
public import Probability.Inference.Leapfrog
public import Probability.Measure.Kernel.Iteration.Coupling
public import Probability.Measure.Kernel.Product.Density
public import Probability.Measure.Uniform
public import Probability.Measure.Integral.Bounded
import Probability.Measure.Integral.Lebesgue.Algebra
import Probability.Measure.Integral.Lebesgue.Transport
import Probability.Measure.Integral.Lebesgue.Measure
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

namespace RePPL.Inference.MCMC.Coupling

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Kernel
open Probability.Inference
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools
open RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Forms.MonteCarlo
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Type.Domain Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Meaning.Space
open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {α : Type} {source : Space α} {context : Ctx} {current : Ty}
  {environment : FirstOrderContext context}

private theorem map_eq_of_fun_eq {β γ : Type} {s : Space β} {t : Space γ}
    (m : Measure s) {f g : β → γ} (hf : MeasurableMap s t f) (hg : MeasurableMap s t g)
    (h : f = g) : m.map f hf = m.map g hg := by
  subst h
  rfl

/-- Any pure first-order Church value is measurable between its standard Borel
first-order carrier spaces. -/
@[trust_claim] theorem valueMeasurable_of_pure {Γ : Ctx} {τ : Ty}
    (env : FirstOrderContext Γ) (out : FirstOrder τ)
    (v : Val Γ τ) (vPure : Pure v) :
    ValueMeasurable env out v vPure := by
  have safe : Ch.Meaning.Safe v Set.univ := Ch.Meaning.Safe.of_pure vPure _
  have eqEval : v.eval base vPure =
      fun raw => Ch.Meaning.Space.Comparison.toAtomic out
        (Ch.Meaning.Safe.Meaning.meaning v safe
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom env raw)) := by
    funext raw
    exact (Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic env out v vPure safe raw).symm
  rw [ValueMeasurable, eqEval]
  exact Probability.QuasiBorel.Hom.measurable_of_standardBorel_real
    (Ch.Meaning.FirstOrder.Values.context_standardBorel env)
    (Probability.QuasiBorel.Hom.comp (Ch.Meaning.Space.Comparison.toAtomic out)
      (Probability.QuasiBorel.Hom.comp (Ch.Meaning.Safe.Meaning.meaning v safe)
        (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom env)))

section StayAndRefresh

variable {currentType : FirstOrder current} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}

/-- Identity faithful coupling rule: `(x, y) ↦ (x, y)` leaves every target
invariant and is trivially faithful. -/
@[macro_inline, trust_claim] def coupledStay {grade : Grade} {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := ch% chains ⊢ pure chains
  holds := by
    let pairType := FirstOrder.product currentType currentType
    let pairEnv := FirstOrderContext.cons pairType environment
    have stayPure : Pure (Val.var .head : Val (.product current current :: context) (.product current current)) :=
      pairType.total
    have stayInterp : FirstOrderInterpretation pairEnv pairType
        (Phrase.ret (.var .head) : (context, current × current) ⊢ Prob (current × current)) :=
      ⟨Ch.Meaning.Safe.ret (Ch.Meaning.Safe.var _)⟩
    let idMarginal : α → Kernel currentType.space currentType.space :=
      fun _ => Kernel.deterministic (fun x => x) (MeasurableMap.identity currentType.space)
    let idCoupled : α → Kernel (Space.product currentType.space currentType.space)
        (Space.product currentType.space currentType.space) :=
      fun _ => Kernel.deterministic (fun p => p)
        (MeasurableMap.identity (Space.product currentType.space currentType.space))
    refine ⟨_, idCoupled, Core.Law.lawDenotation target targetMeaning.safe,
      ⟨idMarginal, fun _ x => Measure.IsProbability.dirac currentType.space x,
        fun parameter => by
          unfold KernelInvariant
          exact (Measure.bind_deterministic _ _ (MeasurableMap.identity currentType.space)).trans
            (Measure.map_id _),
        fun _ => stay_isCoupling currentType.space,
        fun _ => stay_isFaithful currentType.space⟩,
      stayInterp, fun parameter => ?_⟩
    apply Kernel.ext
    intro pair
    rw [sectionAt_apply, FirstOrderInterpretation.kernel_ret_eval stayPure stayInterp (pair, encode parameter)]
    simp only [phrase_eval, Var.get]
    rfl

/-- Shared-draw refresh exhibit: ignores the current pair and draws one shared
state `z ← sampler`, returning `(z, z)`. -/
def refreshCoupledCode (sampler : context ⊢ Prob current) :
    (context, current × current) ⊢ Prob (current × current) :=
  ch% chains ⊢ do
    let draw ← sampler
    return (draw, draw)

/-- Faithful shared-refresh coupling rule: given a normalized probability
sampler whose law matches `target` at every encoded parameter, drawing one
shared sample `z ← sampler` and returning `(z, z)` couples the exact refresh
kernel with itself and meets in one step. -/
@[macro_inline, trust_claim] def coupledRefresh {grade : Grade} {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (sampler : context ⊢ Prob current)
    (samplerMeaning : FirstOrderInterpretation environment currentType sampler)
    (matchesTarget : ∀ parameter,
      samplerMeaning.kernel (encode parameter) = targetMeaning.kernel (encode parameter)) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := refreshCoupledCode sampler
  holds := by
    let pairType := FirstOrder.product currentType currentType
    let pairEnv := FirstOrderContext.cons pairType environment
    let extEnv := FirstOrderContext.cons currentType pairEnv
    have weakInterp : FirstOrderInterpretation pairEnv currentType
        (sampler.weaken (.product current current)) :=
      samplerMeaning.rename (Renaming.weaken (.product current current)) pairEnv
    have diagPure : Pure (Val.pair (.var .head) (.var .head) :
        Val (current :: .product current current :: context) (.product current current)) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total]
    have diagSafe : Ch.Meaning.Safe (Val.pair (.var .head) (.var .head) :
        Val (current :: .product current current :: context) (.product current current)) Set.univ :=
      Ch.Meaning.Safe.of_pure diagPure _
    have retInterp : FirstOrderInterpretation extEnv pairType
        (Phrase.ret (Val.pair (.var .head) (.var .head))) :=
      ⟨Ch.Meaning.Safe.ret diagSafe⟩
    have wholeInterp : FirstOrderInterpretation pairEnv pairType (refreshCoupledCode sampler) :=
      weakInterp.bind retInterp
    let marginal : α → Kernel currentType.space currentType.space :=
      fun parameter => Kernel.const currentType.space (samplerMeaning.kernel (encode parameter))
    let coupled : α → Kernel (Space.product currentType.space currentType.space)
        (Space.product currentType.space currentType.space) :=
      fun parameter => Kernel.const (Space.product currentType.space currentType.space)
        ((samplerMeaning.kernel (encode parameter)).map
          (diagMap currentType.space) (diagMap_measurable currentType.space))
    refine ⟨_, coupled, Core.Law.lawDenotation target targetMeaning.safe,
      ⟨marginal,
        fun parameter _ => samplerMeaning.kernel_isProbability (encode parameter),
        fun parameter => by
          unfold KernelInvariant
          rw [familyView_meaning source environment currentType encode measurable targetMeaning,
            Kernel.precomp_apply, ← matchesTarget parameter]
          apply Measure.ext
          intro E hE
          rw [Measure.bind_apply _ _ hE]
          change lintegral (samplerMeaning.kernel (encode parameter))
            (fun _ => samplerMeaning.kernel (encode parameter) E) = _
          rw [lintegral_const, (samplerMeaning.kernel_isProbability (encode parameter)).univ_eq_one,
            ENNReal.mul_one],
        fun parameter => refresh_isCoupling (samplerMeaning.kernel (encode parameter)),
        fun parameter => refresh_isFaithful (samplerMeaning.kernel (encode parameter))⟩,
      wholeInterp, fun parameter => ?_⟩
    apply Kernel.ext
    intro pair
    rw [sectionAt_apply]
    have diagEq : (fun z => (Val.pair (.var .head) (.var .head) :
        Val (current :: .product current current :: context) (.product current current)).eval
        base diagPure (z, (pair, encode parameter))) = diagMap currentType.space := by
      funext z
      simp only [Val.pair, phrase_eval, Var.get, diagMap]
    have diagMeas : MeasurableMap currentType.space pairType.space
        (fun z => (Val.pair (.var .head) (.var .head) :
          Val (current :: .product current current :: context) (.product current current)).eval
          base diagPure (z, (pair, encode parameter))) := by
      rw [diagEq]
      exact diagMap_measurable currentType.space
    erw [FirstOrderInterpretation.kernel_bind_ret currentType diagPure wholeInterp retInterp
        (pair, encode parameter) diagMeas]
    rw [FirstOrderInterpretation.kernel_rename_apply (wholeInterp.source (a := currentType)) samplerMeaning,
      Renaming.eval_weaken]
    exact map_eq_of_fun_eq _ diagMeas (diagMap_measurable currentType.space) diagEq

/-- Exact 1-step meeting of `coupledRefresh`: from any initial pair law, one
step under `coupledRefresh` has zero off-diagonal probability. -/
@[trust_claim] theorem coupledRefresh_meets_in_one_step
    {grade : Grade} {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (sampler : context ⊢ Prob current)
    (samplerMeaning : FirstOrderInterpretation environment currentType sampler)
    (matchesTarget : ∀ parameter,
      samplerMeaning.kernel (encode parameter) = targetMeaning.kernel (encode parameter))
    (parameter : α)
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (offDiagonal (α := current.denote base)))
    (init : Measure (Space.product currentType.space currentType.space)) :
    (init.bind (Kernel.iterate
      ((coupledRefresh (source := source) (measurable := measurable)
        targetMeaning sampler samplerMeaning matchesTarget).witness parameter) 1))
      offDiagonal = ENNReal.zero := by
  have hFaith := coupled_isFaithful
    (coupledRefresh (source := source) (measurable := measurable)
      targetMeaning sampler samplerMeaning matchesTarget) parameter
  rw [Kernel.iterate_one, Measure.bind_apply init _ offMeas]
  have eachZero : ∀ pair : current.denote base × current.denote base,
      (coupledRefresh (source := source) (measurable := measurable)
        targetMeaning sampler samplerMeaning matchesTarget).witness parameter pair
        offDiagonal = ENNReal.zero := by
    intro pair
    have hEq : (coupledRefresh (source := source) (measurable := measurable)
          targetMeaning sampler samplerMeaning matchesTarget).witness parameter pair =
        (coupledRefresh (source := source) (measurable := measurable)
          targetMeaning sampler samplerMeaning matchesTarget).witness parameter (pair.1, pair.1) := by
      obtain ⟨interp, hReal⟩ :=
        (coupledRefresh (source := source) (measurable := measurable)
          targetMeaning sampler samplerMeaning matchesTarget).realization
      rw [← hReal parameter, sectionAt_apply, sectionAt_apply]
      let pairType := FirstOrder.product currentType currentType
      let pairEnv := FirstOrderContext.cons pairType environment
      let extEnv := FirstOrderContext.cons currentType pairEnv
      have weakInterp : FirstOrderInterpretation pairEnv currentType
          (sampler.weaken (.product current current)) :=
        samplerMeaning.rename (Renaming.weaken (.product current current)) pairEnv
      have diagPure : Pure (Val.pair (.var .head) (.var .head) :
          Val (current :: .product current current :: context) (.product current current)) := by
        change Phrase.admitted _ = true
        simp [Phrase.admitted, currentType.total]
      have retInterp : FirstOrderInterpretation extEnv pairType
          (Phrase.ret (Val.pair (.var .head) (.var .head))) :=
        ⟨Ch.Meaning.Safe.ret (Ch.Meaning.Safe.of_pure diagPure _)⟩
      have diagEq1 : (fun z => (Val.pair (.var .head) (.var .head) :
          Val (current :: .product current current :: context) (.product current current)).eval
          base diagPure (z, (pair, encode parameter))) = diagMap currentType.space := by
        funext z
        simp only [Val.pair, phrase_eval, Var.get, diagMap]
      have diagEq2 : (fun z => (Val.pair (.var .head) (.var .head) :
          Val (current :: .product current current :: context) (.product current current)).eval
          base diagPure (z, ((pair.1, pair.1), encode parameter))) = diagMap currentType.space := by
        funext z
        simp only [Val.pair, phrase_eval, Var.get, diagMap]
      have diagMeas : MeasurableMap currentType.space pairType.space
          (fun z => (Val.pair (.var .head) (.var .head) :
            Val (current :: .product current current :: context) (.product current current)).eval
            base diagPure (z, (pair, encode parameter))) := by
        rw [diagEq1]
        exact diagMap_measurable currentType.space
      have diagMeas2 : MeasurableMap currentType.space pairType.space
          (fun z => (Val.pair (.var .head) (.var .head) :
            Val (current :: .product current current :: context) (.product current current)).eval
            base diagPure (z, ((pair.1, pair.1), encode parameter))) := by
        rw [diagEq2]
        exact diagMap_measurable currentType.space
      erw [FirstOrderInterpretation.kernel_bind_ret currentType diagPure interp retInterp
          (pair, encode parameter) diagMeas,
        FirstOrderInterpretation.kernel_bind_ret currentType diagPure interp retInterp
          ((pair.1, pair.1), encode parameter) diagMeas2]
      simp only [FirstOrderInterpretation.kernel_rename_apply (interp.source (a := currentType)) samplerMeaning,
        Renaming.eval_weaken]
      exact (map_eq_of_fun_eq _ diagMeas (diagMap_measurable currentType.space) diagEq1).trans
        (map_eq_of_fun_eq _ diagMeas2 (diagMap_measurable currentType.space) diagEq2).symm
    rw [hEq]
    exact hFaith.offDiagonal_eq_zero offMeas pair.1
  rw [lintegral_congr init eachZero, lintegral_zero]

end StayAndRefresh

section Composition

variable {currentType : FirstOrder current} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}
  {grade : Grade} {target : Code context grade current}

/-- Sequential composition of faithful coupled invariant transitions via
`MCMC.Then.thenProgram`. -/
@[macro_inline, trust_claim] def coupledThen
    (first second : ChurchCoupledInvariantAnswer source environment currentType encode measurable target) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := MCMC.Then.thenProgram first.exhibit second.exhibit
  holds := by
    obtain ⟨firstInterp, firstReal⟩ := first.realization
    obtain ⟨secondInterp, secondReal⟩ := second.realization
    let pairType := FirstOrder.product currentType currentType
    have wholeInterp := MCMC.Then.thenFirstOrder environment pairType firstInterp secondInterp
    let marginal : α → Kernel currentType.space currentType.space :=
      fun p => (marginalKernel first p).comp (marginalKernel second p)
    let coupled : α → Kernel (Space.product currentType.space currentType.space)
        (Space.product currentType.space currentType.space) :=
      fun p => (first.witness p).comp (second.witness p)
    refine ⟨first.target, coupled, first.denotation,
      ⟨marginal,
        fun p x => (marginal_markov first p x).bind _ (marginal_markov second p),
        fun p => kernel_invariant_comp (marginal_invariant first p) (by
          rw [first.target_eq second]
          exact marginal_invariant second p),
        fun p => comp_isCoupling (coupled_isCoupling first p) (coupled_isCoupling second p),
        fun p => comp_isFaithful (coupled_isFaithful first p) (coupled_isFaithful second p)⟩,
      wholeInterp, fun p => ?_⟩
    rw [MCMC.Then.then_kernel environment pairType wholeInterp firstInterp secondInterp (encode p),
      firstReal p, secondReal p]

/-- Finite deterministic-scan cycle of faithful coupled invariant transitions. -/
@[macro_inline, trust_claim] def coupledCycle
    (first : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (rest : List (ChurchCoupledInvariantAnswer source environment currentType encode measurable target)) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target :=
  rest.foldl coupledThen first

/-- Shared-coin mixture exhibit: draws one shared Bernoulli coin
`coin ← (u ← uniform; return u < mixing)` and runs `first` when `coin` is true,
otherwise `second`. Threshold-draw form admits exact Choir lowering. -/
def mixtureCoupledCode (mixing : RatIn .unitInterval)
    (first second : (context, current × current) ⊢ Prob (current × current)) :
    (context, current × current) ⊢ Prob (current × current) :=
  let coin : (context, current × current) ⊢ Prob Bool :=
    ch% do
      let draw ← Uniform
      return draw < (mixing : 𝕀)
  ch% do
    let chooseFirst ← coin
    if chooseFirst then first else second

private theorem mixtureLt_pure (mixing : RatIn .unitInterval) :
    Pure (Phrase.binary (.lt .unitInterval) (.var .head) (Val.rat .unitInterval mixing) :
      Val (.real .unitInterval :: .product current current :: context) .bool) := rfl

private theorem mixtureCond_pure :
    Pure (Val.ite (.var .head) (Val.inl Val.unit) (Val.inr Val.unit) :
      Val (.bool :: .product current current :: context) (.sum .unit .unit)) := by
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total]

open Classical in
/-- Shared-coin convex mixture of two faithful coupled invariant transitions:
draws one shared `u ~ Uniform[0, 1]` and applies `first` when `u < mixing`,
otherwise `second`. -/
@[macro_inline, trust_claim] def coupledMixture (mixing : RatIn .unitInterval)
    (first second : ChurchCoupledInvariantAnswer source environment currentType encode measurable target) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := mixtureCoupledCode mixing first.exhibit second.exhibit
  holds := by
    obtain ⟨firstInterp, firstReal⟩ := first.realization
    obtain ⟨secondInterp, secondReal⟩ := second.realization
    let pairType := FirstOrder.product currentType currentType
    let pairEnv := FirstOrderContext.cons pairType environment
    let boolEnv := FirstOrderContext.cons .bool pairEnv
    let branchEnv := FirstOrderContext.cons .unit boolEnv
    let branchRen : Renaming (.product current current :: context)
        (.unit :: .bool :: .product current current :: context) :=
      Renaming.skip .unit (Renaming.weaken .bool)
    have firstRen : FirstOrderInterpretation branchEnv pairType (first.exhibit.rename branchRen) :=
      firstInterp.rename branchRen branchEnv
    have secondRen : FirstOrderInterpretation branchEnv pairType (second.exhibit.rename branchRen) :=
      secondInterp.rename branchRen branchEnv
    let ltVal : Val (.real .unitInterval :: .product current current :: context) .bool :=
      Phrase.binary (.lt .unitInterval) (.var .head) (Val.rat .unitInterval mixing)
    have ltPure : Pure ltVal := mixtureLt_pure mixing
    have coinInterp : FirstOrderInterpretation pairEnv .bool
        (Phrase.bind Uniform (Phrase.ret ltVal)) :=
      (FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind
        (FirstOrderInterpretation.ret (o := .bool) ltPure)
    let cond : Val (.bool :: .product current current :: context) (.sum .unit .unit) :=
      Val.ite (.var .head) (Val.inl Val.unit) (Val.inr Val.unit)
    have condPure : Pure cond := mixtureCond_pure
    have casesInterp : FirstOrderInterpretation boolEnv pairType
        (.sumCases cond (first.exhibit.rename branchRen) (second.exhibit.rename branchRen)) :=
      FirstOrderInterpretation.sumCases .unit .unit condPure firstRen secondRen
    have wholeInterp : FirstOrderInterpretation pairEnv pairType
        (mixtureCoupledCode mixing first.exhibit second.exhibit) :=
      coinInterp.bind casesInterp
    let weightUnit : UnitInterval := ⟨base.rat mixing.val, base.rat_mem mixing.property⟩
    let weightNN : NNReal := ⟨weightUnit.val, weightUnit.property.1⟩
    have weightLeOne : NNReal.le weightNN NNReal.one := weightUnit.property.2
    let marginal : α → Kernel currentType.space currentType.space :=
      fun p => Kernel.mixture weightNN (marginalKernel first p) (marginalKernel second p)
    let coupled : α → Kernel (Space.product currentType.space currentType.space)
        (Space.product currentType.space currentType.space) :=
      fun p => Kernel.mixture weightNN (first.witness p) (second.witness p)
    refine ⟨first.target, coupled, first.denotation,
      ⟨marginal,
        fun p x => Kernel.mixture_markov weightNN weightLeOne
          (marginalKernel first p) (marginalKernel second p)
          (marginal_markov first p) (marginal_markov second p) x,
        fun p => invariant_mixture _ weightNN weightLeOne (marginal_invariant first p) (by
          rw [first.target_eq second]
          exact marginal_invariant second p),
        fun p => mixture_isCoupling weightNN (coupled_isCoupling first p) (coupled_isCoupling second p),
        fun p => mixture_isFaithful weightNN (coupled_isFaithful first p) (coupled_isFaithful second p)⟩,
      wholeInterp, fun p => ?_⟩
    apply Kernel.ext
    intro pair
    apply Measure.ext
    intro event eventMeasurable
    rw [sectionAt_apply]
    erw [FirstOrderInterpretation.kernel_bind_apply .bool wholeInterp casesInterp (pair, encode p)]
    rw [Measure.bind_apply _ _ eventMeasurable]
    have ltEq : (fun u : UnitInterval => ltVal.eval base ltPure (u, (pair, encode p))) =
        unitThreshold weightUnit := by
      funext u
      simp only [ltVal, phrase_eval, Var.get, unitThreshold, boolIndicator, weightUnit]
      rfl
    have ltMeas : MeasurableMap unitBorel FirstOrder.bool.space
        (fun u : UnitInterval => ltVal.eval base ltPure (u, (pair, encode p))) := by
      rw [ltEq]
      exact unitThreshold_measurable weightUnit
    have coinLaw : (wholeInterp.source (a := .bool)).kernel (pair, encode p) =
        uniform01.map (unitThreshold weightUnit) (unitThreshold_measurable weightUnit) := by
      erw [FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval) ltPure (wholeInterp.source (a := .bool))
          (FirstOrderInterpretation.ret (o := .bool) ltPure) (pair, encode p) ltMeas]
      rw [FirstOrderInterpretation.kernel_uniform_apply]
      exact map_eq_of_fun_eq uniform01 ltMeas (unitThreshold_measurable weightUnit) ltEq
    rw [coinLaw]
    erw [lintegral_map uniform01 (unitThreshold weightUnit) (unitThreshold_measurable weightUnit)
        ((casesInterp.kernel.precomp (fun value => (value, (pair, encode p))) _).measurable eventMeasurable)]
    let below : Set UnitInterval := fun u => Dedekind.lt u.val weightUnit.val
    have belowMeas : unitBorel.Measurable below :=
      unitInclusion_measurable (measurable_iio weightUnit.val)
    have branchEval : ∀ u : UnitInterval,
        casesInterp.kernel (unitThreshold weightUnit u, (pair, encode p)) event =
          ENNReal.add
            (ennrealIndicator below (fun _ => first.witness p pair event) u)
            (ennrealIndicator (Set.complement below) (fun _ => second.witness p pair event) u) := by
      intro u
      rw [FirstOrderInterpretation.kernel_sumCases_apply .unit .unit casesInterp
        firstRen secondRen condPure (unitThreshold weightUnit u, (pair, encode p))]
      by_cases hu : below u
      · have hThresh : unitThreshold weightUnit u = true := by
          simp only [unitThreshold, boolIndicator]
          exact decide_eq_true hu
        have condVal : cond.eval base condPure (unitThreshold weightUnit u, (pair, encode p)) =
            Sum.inl () := by
          rw [hThresh]
          simp only [cond, Val.ite, Val.inl, phrase_eval, Var.get]
        rw [condVal]
        change (firstRen.kernel ((), (unitThreshold weightUnit u, (pair, encode p)))) event = _
        rw [FirstOrderInterpretation.kernel_rename_apply firstRen firstInterp,
          Renaming.eval_skip, Renaming.eval_weaken,
          ennrealIndicator_of_mem hu,
          ennrealIndicator_of_not_mem (show ¬ Set.complement below u from fun h => h hu),
          ENNReal.add_zero]
        have hEq := congrArg (fun k => k pair event) (firstReal p)
        rw [sectionAt_apply] at hEq
        exact hEq
      · have hThresh : unitThreshold weightUnit u = false := by
          simp only [unitThreshold, boolIndicator]
          exact decide_eq_false hu
        have condVal : cond.eval base condPure (unitThreshold weightUnit u, (pair, encode p)) =
            Sum.inr () := by
          rw [hThresh]
          simp only [cond, Val.ite, Val.inr, phrase_eval, Var.get]
        rw [condVal]
        change (secondRen.kernel ((), (unitThreshold weightUnit u, (pair, encode p)))) event = _
        rw [FirstOrderInterpretation.kernel_rename_apply secondRen secondInterp,
          Renaming.eval_skip, Renaming.eval_weaken,
          ennrealIndicator_of_not_mem hu,
          ennrealIndicator_of_mem (show Set.complement below u from hu),
          ENNReal.zero_add]
        have hEq := congrArg (fun k => k pair event) (secondReal p)
        rw [sectionAt_apply] at hEq
        exact hEq
    erw [lintegral_congr uniform01 branchEval]
    rw [lintegral_add uniform01
        (ENNRealMeasurable.indicator belowMeas (ENNRealMeasurable.constant _ _))
        (ENNRealMeasurable.indicator (unitBorel.complement belowMeas) (ENNRealMeasurable.constant _ _))]
    have leftInt : lintegral uniform01 (ennrealIndicator below (fun _ => first.witness p pair event)) =
        ENNReal.mul (ENNReal.finite weightNN) (first.witness p pair event) := by
      have indEq : ennrealIndicator below (fun _ => first.witness p pair event) =
          fun u => ENNReal.mul (first.witness p pair event) (ennrealIndicator below (fun _ => ENNReal.one) u) := by
        funext u
        by_cases hu : below u
        · rw [ennrealIndicator_of_mem hu, ennrealIndicator_of_mem hu, ENNReal.mul_one]
        · rw [ennrealIndicator_of_not_mem hu, ennrealIndicator_of_not_mem hu, ENNReal.mul_zero]
      rw [indEq, lintegral_smul uniform01 _
          (ENNRealMeasurable.indicator belowMeas (ENNRealMeasurable.constant _ ENNReal.one)),
        ← apply_eq_lintegral_indicator uniform01 belowMeas,
        uniform01_strict_initial weightUnit, ENNReal.mul_comm]
      have ofRealEq : ENNReal.ofReal weightUnit.val = ENNReal.finite weightNN :=
        ENNReal.ofReal_of_nonnegative weightUnit.property.1
      rw [ofRealEq]
    have rightInt : lintegral uniform01
        (ennrealIndicator (Set.complement below) (fun _ => second.witness p pair event)) =
        ENNReal.mul (ENNReal.finite (NNReal.sub NNReal.one weightNN)) (second.witness p pair event) := by
      have indEq : ennrealIndicator (Set.complement below) (fun _ => second.witness p pair event) =
          fun u => ENNReal.mul (second.witness p pair event)
            (ennrealIndicator (Set.complement below) (fun _ => ENNReal.one) u) := by
        funext u
        by_cases hu : Set.complement below u
        · rw [ennrealIndicator_of_mem hu, ennrealIndicator_of_mem hu, ENNReal.mul_one]
        · rw [ennrealIndicator_of_not_mem hu, ennrealIndicator_of_not_mem hu, ENNReal.mul_zero]
      rw [indEq, lintegral_smul uniform01 _
          (ENNRealMeasurable.indicator (unitBorel.complement belowMeas)
            (ENNRealMeasurable.constant _ ENNReal.one)),
        ← apply_eq_lintegral_indicator uniform01 (unitBorel.complement belowMeas),
        ENNReal.mul_comm]
      have compMass : uniform01 (Set.complement below) =
          ENNReal.finite (NNReal.sub NNReal.one weightNN) := by
        rw [Measure.IsProbability.apply_complement uniform01_isProbability belowMeas,
          uniform01_strict_initial weightUnit, ENNReal.ofReal_of_nonnegative weightUnit.property.1]
        rfl
      rw [compMass]
    dsimp only [coupled, Kernel.mixture]
    rw [leftInt, rightInt, Kernel.add_apply,
      Measure.add_apply_measurable _ _ eventMeasurable,
      Kernel.smul_apply, Kernel.smul_apply,
      Measure.smul_apply_measurable _ _ eventMeasurable,
      Measure.smul_apply_measurable _ _ eventMeasurable]

/-- Sequential sweep over a finite list of indices via `Code.foldM`: if every
index-parameterized step realizes a faithful coupling of a target-invariant
Markov kernel, sweeping over `positions` yields a faithful coupled invariant
transition. -/
@[macro_inline, trust_claim] def coupledSweep {index : Ty} (indexType : FirstOrder index)
    (step : Code (.product current current :: index :: context) .prob (.product current current))
    (stepInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType)
        (FirstOrderContext.cons indexType environment))
      (FirstOrder.product currentType currentType) step)
    (positions : Val context (.list index))
    (positionsPure : Pure positions)
    (positionsSafe : Ch.Meaning.Safe positions Set.univ)
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (marginalAt : α → index.denote base → Kernel currentType.space currentType.space)
    (marginalMarkov : ∀ parameter idx point, Measure.IsProbability (marginalAt parameter idx point))
    (marginalInvariant : ∀ parameter idx,
      KernelInvariant (targetMeaning.kernel (encode parameter)) (marginalAt parameter idx))
    (stepCoupling : ∀ parameter idx,
      Kernel.IsCoupling (marginalAt parameter idx) (marginalAt parameter idx)
        (sectionAt stepInterp.kernel (idx, encode parameter)))
    (stepFaithful : ∀ parameter idx,
      Kernel.IsFaithful (sectionAt stepInterp.kernel (idx, encode parameter))) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := MCMC.Invariant.Sweep.sweepProgram step positions
  holds := by
    let pairType := FirstOrder.product currentType currentType
    let pairEnv := FirstOrderContext.cons pairType environment
    let sweepEnv := FirstOrderContext.cons indexType (FirstOrderContext.cons pairType pairEnv)
    have initInterp : FirstOrderInterpretation pairEnv pairType (Phrase.ret (.var .head)) :=
      ⟨Ch.Meaning.Safe.ret (Ch.Meaning.Safe.var _)⟩
    have stepPlaced : FirstOrderInterpretation sweepEnv pairType
        (step.rename MCMC.Invariant.Sweep.sweepPlace) :=
      stepInterp.rename MCMC.Invariant.Sweep.sweepPlace sweepEnv
    have posWeakPure : Pure (positions.weaken (.product current current)) :=
      (positions.admitted_rename (Renaming.weaken (.product current current))).trans positionsPure
    have posWeakSafe : Ch.Meaning.Safe (positions.weaken (.product current current)) Set.univ :=
      Ch.Meaning.Safe.rename positions _ positionsSafe
    have wholeInterp : FirstOrderInterpretation pairEnv pairType
        (MCMC.Invariant.Sweep.sweepProgram step positions) :=
      ⟨MCMC.Invariant.Sweep.sweepProgram_safe stepInterp.safe positionsSafe⟩
    let decodedList : α → List (index.denote base) := fun parameter =>
      Ch.Surface.Derived.ListLaw.denoteDecode base index
        (positions.eval base positionsPure (encode parameter))
    let marginal : α → Kernel currentType.space currentType.space :=
      fun parameter => Kernel.foldList (marginalAt parameter) (decodedList parameter)
    let coupled : α → Kernel (Space.product currentType.space currentType.space)
        (Space.product currentType.space currentType.space) :=
      fun parameter => Kernel.foldList
        (fun idx => sectionAt stepInterp.kernel (idx, encode parameter)) (decodedList parameter)
    have foldProps : ∀ (parameter : α) (items : List (index.denote base)),
        (∀ point, Measure.IsProbability (Kernel.foldList (marginalAt parameter) items point)) ∧
        KernelInvariant (targetMeaning.kernel (encode parameter))
          (Kernel.foldList (marginalAt parameter) items) ∧
        Kernel.IsCoupling
          (Kernel.foldList (marginalAt parameter) items)
          (Kernel.foldList (marginalAt parameter) items)
          (Kernel.foldList (fun idx => sectionAt stepInterp.kernel (idx, encode parameter)) items) ∧
        Kernel.IsFaithful
          (Kernel.foldList (fun idx => sectionAt stepInterp.kernel (idx, encode parameter)) items) := by
      intro parameter items
      induction items with
      | nil =>
          refine ⟨fun point => Measure.IsProbability.dirac currentType.space point,
            by unfold KernelInvariant
               exact (Measure.bind_deterministic _ _ (MeasurableMap.identity currentType.space)).trans
                 (Measure.map_id _),
            stay_isCoupling currentType.space,
            stay_isFaithful currentType.space⟩
      | cons head tail ih =>
          refine ⟨fun point => (marginalMarkov parameter head point).bind _ ih.1,
            kernel_invariant_comp (marginalInvariant parameter head) ih.2.1,
            comp_isCoupling (stepCoupling parameter head) ih.2.2.1,
            comp_isFaithful (stepFaithful parameter head) ih.2.2.2⟩
    refine ⟨_, coupled, Core.Law.lawDenotation target targetMeaning.safe,
      ⟨marginal,
        fun p x => (foldProps p (decodedList p)).1 x,
        fun p => by
          rw [familyView_meaning source environment currentType encode measurable targetMeaning,
            Kernel.precomp_apply]
          exact (foldProps p (decodedList p)).2.1,
        fun p => (foldProps p (decodedList p)).2.2.1,
        fun p => (foldProps p (decodedList p)).2.2.2⟩,
      wholeInterp, fun parameter => ?_⟩
    apply Kernel.ext
    intro pair
    rw [sectionAt_apply]
    erw [FirstOrderInterpretation.kernel_foldM wholeInterp initInterp stepPlaced
        posWeakPure posWeakSafe (pair, encode parameter)]
    have initEval : initInterp.kernel (pair, encode parameter) =
        Measure.dirac pairType.space pair := by
      have headPure : Pure (Val.var .head :
          Val (.product current current :: context) (.product current current)) := pairType.total
      rw [FirstOrderInterpretation.kernel_ret_eval headPure initInterp (pair, encode parameter)]
      simp only [phrase_eval, Var.get]
    have listEval : (positions.weaken (.product current current)).eval base posWeakPure
        (pair, encode parameter) = positions.eval base positionsPure (encode parameter) := by
      exact Phrase.weaken_eval positionsPure posWeakPure pair (encode parameter)
    have stepEq : stepPlaced.stepKernelAt (pair, encode parameter) =
        fun idx => sectionAt stepInterp.kernel (idx, encode parameter) := by
      funext idx
      apply Kernel.ext
      intro held
      change stepPlaced.kernel (idx, (held, (pair, encode parameter))) =
        stepInterp.kernel (held, (idx, encode parameter))
      rw [FirstOrderInterpretation.kernel_rename_apply stepPlaced stepInterp]
      have hSweepEnv : Renaming.eval base
          (MCMC.Invariant.Sweep.sweepPlace (context := context)
            (current := .product current current) (index := index))
          (idx, (held, (pair, encode parameter))) = (held, (idx, encode parameter)) := by
        apply Core.Env.ext
        intro ty bv
        simp only [Renaming.eval, Core.Var.get_tabulate]
        cases bv with
        | head => rfl
        | tail bv =>
            cases bv with
            | head => rfl
            | tail _ => rfl
      rw [hSweepEnv]
    rw [initEval, listEval, stepEq, Measure.dirac_bind]

/-- Compositional coordinate-scan sweep rule (`coupledSweepAt`): given an
index-parameterized `ChurchCoupledInvariantAnswer` for `target.weaken index`
and a pure runtime list `positions : Val context (.list index)`, folds the
coupled step over `positions` via `Code.foldM` to deliver a faithful coupled
invariant transition for `target`. -/
@[macro_inline, trust_claim] def coupledSweepAt {index : Ty} (indexType : FirstOrder index)
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (positions : Val context (.list index))
    (positionsPure : Pure positions)
    (positionsSafe : Ch.Meaning.Safe positions Set.univ)
    (step : ChurchCoupledInvariantAnswer
      (Space.product source indexType.space)
      (FirstOrderContext.cons indexType environment)
      currentType
      (Exact.Deterministic.densityEncode encode)
      (Exact.Presentation.stepInput_measurable indexType encode measurable)
      (target.weaken index)) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := MCMC.Invariant.Sweep.sweepProgram step.exhibit positions
  holds := by
    obtain ⟨stepInterp, hReal⟩ := step.realization
    have hWeakInterp : FirstOrderInterpretation (FirstOrderContext.cons indexType environment)
        currentType (target.weaken index) :=
      targetMeaning.rename (Renaming.weaken index) (FirstOrderContext.cons indexType environment)
    exact (coupledSweep (source := source) (measurable := measurable)
      indexType step.exhibit stepInterp positions positionsPure positionsSafe
      targetMeaning
      (fun parameter idx => marginalKernel step (parameter, idx))
      (fun parameter idx point => marginal_markov step (parameter, idx) point)
      (fun parameter idx => by
        have hInv := marginal_invariant step (parameter, idx)
        have hDenEq := (Core.Law.churchLawSubject (index :: context) grade current).functional step.denotation
          (Core.Law.lawDenotation (target.weaken index) hWeakInterp.safe)
        have hSame : familyView (Space.product source indexType.space)
            (FirstOrderContext.cons indexType environment) currentType
            (Exact.Deterministic.densityEncode encode)
            (Exact.Presentation.stepInput_measurable indexType encode measurable)
            step.target (parameter, idx) =
            targetMeaning.kernel (encode parameter) := by
          rw [hDenEq,
            familyView_meaning (Space.product source indexType.space)
              (FirstOrderContext.cons indexType environment) currentType
              (Exact.Deterministic.densityEncode encode)
              (Exact.Presentation.stepInput_measurable indexType encode measurable) hWeakInterp]
          change hWeakInterp.kernel (idx, encode parameter) = targetMeaning.kernel (encode parameter)
          rw [FirstOrderInterpretation.kernel_rename_apply hWeakInterp targetMeaning,
            Renaming.eval_weaken]
        rwa [← hSame])
      (fun parameter idx => by
        have hEq := hReal (parameter, idx)
        change sectionAt stepInterp.kernel (idx, encode parameter) = step.witness (parameter, idx) at hEq
        rw [hEq]
        exact coupled_isCoupling step (parameter, idx))
      (fun parameter idx => by
        have hEq := hReal (parameter, idx)
        change sectionAt stepInterp.kernel (idx, encode parameter) = step.witness (parameter, idx) at hEq
        rw [hEq]
        exact coupled_isFaithful step (parameter, idx))).holds

end Composition

section InvolutiveAndMH

variable {currentType : FirstOrder current} {encode : α → Env base context}
  {measurable : MeasurableMap source environment.space encode}

/-- Substitution mapping `(aux, state)` to `(ax, st)` beneath the shared uniform
and coupled pair binders. -/
def coupledInvolutiveSub {aux : Ty}
    (st : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current)
    (ax : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux) :
    Substitution (aux :: current :: context)
      (.real .unitInterval :: .product aux aux :: .product current current :: context) :=
  Assignment.substitution (.cons ax (.cons st
    (.base (Substitution.ofRenaming (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _)))))))

/-- Pure common-random-number involutive decision on a pair `(x₁, x₂)` given
coupled auxiliary draws `(v₁, v₂)` and ONE shared uniform draw `u`. -/
def coupledInvolutiveMove {aux : Ty}
    (involution : (context, current, aux) ⊢ current × aux)
    (density : (context, current, aux) ⊢ ℝ) :
    Val (.real .unitInterval :: .product aux aux :: .product current current :: context)
      (.product current current) :=
  let move (state : (context, current × current, aux × aux, 𝕀) ⊢ current)
      (noise : (context, current × current, aux × aux, 𝕀) ⊢ aux) :
      (context, current × current, aux × aux, 𝕀) ⊢ current :=
    let proposed : (context, current × current, aux × aux, 𝕀) ⊢ current × aux :=
      ch% chains, samples, draw ⊢ involution state noise
    ch% chains, samples, draw ⊢
      if toReal draw * density state noise < density proposed.1 proposed.2 then proposed.1
      else state
  ch% chains, samples, draw ⊢ (move chains.1 samples.1, move chains.2 samples.2)

/-- Coupled involutive MCMC exhibit: draws `(v₁, v₂) ← coupledAux (x₁, x₂)`,
draws ONE shared `u ← uniform`, and applies the strict Metropolis involutive
decision to both coordinates with the shared `u`. -/
def coupledInvolutiveStep {aux : Ty}
    (coupledAux : (context, current × current) ⊢ Prob (aux × aux))
    (involution : (context, current, aux) ⊢ current × aux)
    (density : (context, current, aux) ⊢ ℝ) :
    (context, current × current) ⊢ Prob (current × current) :=
  ch% chains ⊢ do
    let noise ← coupledAux
    let draw ← Uniform
    return coupledInvolutiveMove involution density chains noise draw

private theorem coupledInvolutiveSub_pure {aux : Ty}
    (environment : FirstOrderContext context)
    (st : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current)
    (ax : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux)
    (stPure : Pure st) (axPure : Pure ax) :
    ∀ {ty : Ty} (bv : Var (aux :: current :: context) ty),
      Pure (coupledInvolutiveSub st ax bv)
  | _, .head => axPure
  | _, .tail .head => stPure
  | _, .tail (.tail v) => (environment.lookup v).total

private theorem coupledInvolutiveMove_pure {aux : Ty}
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (auxType : FirstOrder aux)
    {involution : (context, current, aux) ⊢ current × aux} (invPure : Pure involution)
    {density : (context, current, aux) ⊢ ℝ} (densPure : Pure density) :
    Pure (coupledInvolutiveMove involution density) := by
  have fstPairPure : Pure (Val.fst (.var (.tail (.tail .head))) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, currentType.total]
  have sndPairPure : Pure (Val.snd (.var (.tail (.tail .head))) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, currentType.total]
  have fstAuxPure : Pure (Val.fst (.var (.tail .head)) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, auxType.total]
  have sndAuxPure : Pure (Val.snd (.var (.tail .head)) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, auxType.total]
  have branchPure : ∀ (st : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current)
      (ax : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux),
      Pure st → Pure ax →
      let baseSub : Substitution (aux :: current :: context)
          (.real .unitInterval :: .product aux aux :: .product current current :: context) :=
        coupledInvolutiveSub st ax
      let img := involution.subst baseSub
      let imgSub : Substitution (aux :: current :: context)
          (.real .unitInterval :: .product aux aux :: .product current current :: context) :=
        coupledInvolutiveSub (Val.fst img) (Val.snd img)
      Pure (Val.ite
        (Phrase.binary (.lt .all)
          (Phrase.binary (.mul (d := .all) (e := .all) rfl)
            (Val.widen (d := .unitInterval) (e := .all) (by decide) (.var .head))
            (density.subst baseSub))
          (density.subst imgSub))
        (Val.fst img) st) := by
    intro st ax stP axP
    have hBaseSub : ∀ {ty} (bv : Var (aux :: current :: context) ty), Pure (coupledInvolutiveSub st ax bv) :=
      fun bv => coupledInvolutiveSub_pure environment st ax stP axP bv
    have hImgPure : Pure (involution.subst (coupledInvolutiveSub st ax)) :=
      Phrase.admitted_subst involution (fun bv _ => hBaseSub bv) invPure
    have hImgFst : Pure (Val.fst (involution.subst (coupledInvolutiveSub st ax))) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total, auxType.total,
        show Phrase.admitted (involution.subst (coupledInvolutiveSub st ax)) = true from hImgPure]
    have hImgSnd : Pure (Val.snd (involution.subst (coupledInvolutiveSub st ax))) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total, auxType.total,
        show Phrase.admitted (involution.subst (coupledInvolutiveSub st ax)) = true from hImgPure]
    have hImgSub : ∀ {ty} (bv : Var (aux :: current :: context) ty),
        Pure (coupledInvolutiveSub (Val.fst (involution.subst (coupledInvolutiveSub st ax)))
          (Val.snd (involution.subst (coupledInvolutiveSub st ax))) bv) :=
      fun bv => coupledInvolutiveSub_pure environment _ _ hImgFst hImgSnd bv
    have hD1 : Pure (density.subst (coupledInvolutiveSub st ax)) :=
      Phrase.admitted_subst density (fun bv _ => hBaseSub bv) densPure
    have hD2 : Pure (density.subst (coupledInvolutiveSub (Val.fst (involution.subst (coupledInvolutiveSub st ax)))
        (Val.snd (involution.subst (coupledInvolutiveSub st ax))))) :=
      Phrase.admitted_subst density (fun bv _ => hImgSub bv) densPure
    change Phrase.admitted _ = true
    simp [Phrase.admitted, Ty.total, currentType.total, auxType.total,
      show Phrase.admitted st = true from stP,
      show Phrase.admitted (involution.subst (coupledInvolutiveSub st ax)) = true from hImgPure,
      show Phrase.admitted (density.subst (coupledInvolutiveSub st ax)) = true from hD1,
      show Phrase.admitted (density.subst (coupledInvolutiveSub
        (Val.fst (involution.subst (coupledInvolutiveSub st ax)))
        (Val.snd (involution.subst (coupledInvolutiveSub st ax))))) = true from hD2]
  have p1 := branchPure _ _ fstPairPure fstAuxPure
  have p2 := branchPure _ _ sndPairPure sndAuxPure
  exact Bool.and_eq_true_iff.mpr ⟨p1, p2⟩

open Classical in
private theorem coupledInvolutiveMove_eval {aux : Ty}
    (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (auxType : FirstOrder aux)
    {involution : (context, current, aux) ⊢ current × aux} (invPure : Pure involution)
    {density : (context, current, aux) ⊢ ℝ} (densPure : Pure density)
    (movePure : Pure (coupledInvolutiveMove involution density))
    (u : UnitInterval) (vs : aux.denote base × aux.denote base)
    (pair : current.denote base × current.denote base) (input : Env base context) :
    (coupledInvolutiveMove involution density).eval base movePure (u, (vs, (pair, input))) =
      (involutiveDecision
          (fun p => involution.eval base invPure (p.2, (p.1, input)))
          (fun p => (density.eval base densPure (p.2, (p.1, input))).val)
          ((pair.1, vs.1), u),
       involutiveDecision
          (fun p => involution.eval base invPure (p.2, (p.1, input)))
          (fun p => (density.eval base densPure (p.2, (p.1, input))).val)
          ((pair.2, vs.2), u)) := by
  have evalOne : ∀ (st : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current)
      (ax : Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux)
      (stP : Pure st) (axP : Pure ax),
      let baseSub : Substitution (aux :: current :: context)
          (.real .unitInterval :: .product aux aux :: .product current current :: context) :=
        coupledInvolutiveSub st ax
      let img := involution.subst baseSub
      let imgSub : Substitution (aux :: current :: context)
          (.real .unitInterval :: .product aux aux :: .product current current :: context) :=
        coupledInvolutiveSub (Val.fst img) (Val.snd img)
      ∀ (brPure : Pure (Val.ite
        (Phrase.binary (.lt .all)
          (Phrase.binary (.mul (d := .all) (e := .all) rfl)
            (Val.widen (d := .unitInterval) (e := .all) (by decide) (.var .head))
            (density.subst baseSub))
          (density.subst imgSub))
        (Val.fst img) st)),
      (Val.ite
        (Phrase.binary (.lt .all)
          (Phrase.binary (.mul (d := .all) (e := .all) rfl)
            (Val.widen (d := .unitInterval) (e := .all) (by decide) (.var .head))
            (density.subst baseSub))
          (density.subst imgSub))
        (Val.fst img) st).eval base brPure (u, (vs, (pair, input))) =
        involutiveDecision
          (fun p => involution.eval base invPure (p.2, (p.1, input)))
          (fun p => (density.eval base densPure (p.2, (p.1, input))).val)
          ((st.eval base stP (u, (vs, (pair, input))), ax.eval base axP (u, (vs, (pair, input)))), u) := by
    intro st ax stP axP baseSub img imgSub brPure
    have hBaseSub : ∀ {ty} (bv : Var (aux :: current :: context) ty), Pure (baseSub bv) :=
      fun bv => coupledInvolutiveSub_pure environment st ax stP axP bv
    have hImgPure : Pure img := Phrase.admitted_subst involution (fun bv _ => hBaseSub bv) invPure
    have hImgEval : img.eval base hImgPure (u, (vs, (pair, input))) =
        involution.eval base invPure
          (ax.eval base axP (u, (vs, (pair, input))),
            (st.eval base stP (u, (vs, (pair, input))), input)) := by
      refine Phrase.eval_subst base involution baseSub
        (ax.eval base axP (u, (vs, (pair, input))), (st.eval base stP (u, (vs, (pair, input))), input))
        (u, (vs, (pair, input))) ?_ invPure hImgPure
      intro _ bv _
      cases bv with
      | head => rfl
      | tail bv =>
          cases bv with
          | head => rfl
          | tail bv =>
              change (Val.var (.tail (.tail (.tail bv))) :
                Val (.real .unitInterval :: .product aux aux :: .product current current :: context) _).eval
                base _ (u, (vs, (pair, input))) = bv.get base input
              simp only [phrase_eval, Var.get]
    have hD1Pure : Pure (density.subst baseSub) :=
      Phrase.admitted_subst density (fun bv _ => hBaseSub bv) densPure
    have hD1Eval : (density.subst baseSub).eval base hD1Pure (u, (vs, (pair, input))) =
        density.eval base densPure
          (ax.eval base axP (u, (vs, (pair, input))),
            (st.eval base stP (u, (vs, (pair, input))), input)) := by
      refine Phrase.eval_subst base density baseSub _ (u, (vs, (pair, input))) ?_ densPure hD1Pure
      intro _ bv _
      cases bv with
      | head => rfl
      | tail bv =>
          cases bv with
          | head => rfl
          | tail bv =>
              change (Val.var (.tail (.tail (.tail bv))) :
                Val (.real .unitInterval :: .product aux aux :: .product current current :: context) _).eval
                base _ (u, (vs, (pair, input))) = bv.get base input
              simp only [phrase_eval, Var.get]
    have hImgFstPure : Pure (Val.fst img) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total, auxType.total,
        show Phrase.admitted img = true from hImgPure]
    have hImgSndPure : Pure (Val.snd img) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total, auxType.total,
        show Phrase.admitted img = true from hImgPure]
    have hImgSub : ∀ {ty} (bv : Var (aux :: current :: context) ty), Pure (imgSub bv) :=
      fun bv => coupledInvolutiveSub_pure environment _ _ hImgFstPure hImgSndPure bv
    have hD2Pure : Pure (density.subst imgSub) :=
      Phrase.admitted_subst density (fun bv _ => hImgSub bv) densPure
    have hD2Eval : (density.subst imgSub).eval base hD2Pure (u, (vs, (pair, input))) =
        density.eval base densPure
          ((involution.eval base invPure
            (ax.eval base axP (u, (vs, (pair, input))),
              (st.eval base stP (u, (vs, (pair, input))), input))).2,
           ((involution.eval base invPure
            (ax.eval base axP (u, (vs, (pair, input))),
              (st.eval base stP (u, (vs, (pair, input))), input))).1, input)) := by
      refine Phrase.eval_subst base density imgSub _ (u, (vs, (pair, input))) ?_ densPure hD2Pure
      intro _ bv _
      cases bv with
      | head =>
          change (Val.snd img).eval base _ (u, (vs, (pair, input))) = _
          simp only [Val.snd, phrase_eval]
          exact congrArg Prod.snd hImgEval
      | tail bv =>
          cases bv with
          | head =>
              change (Val.fst img).eval base _ (u, (vs, (pair, input))) = _
              simp only [Val.fst, phrase_eval]
              exact congrArg Prod.fst hImgEval
          | tail bv =>
              change (Val.var (.tail (.tail (.tail bv))) :
                Val (.real .unitInterval :: .product aux aux :: .product current current :: context) _).eval
                base _ (u, (vs, (pair, input))) = bv.get base input
              simp only [phrase_eval, Var.get]
    simp only [Val.ite, Val.widen, Val.fst, phrase_eval, Var.get, involutiveDecision]
    rw [hD1Eval, hD2Eval, hImgEval]
    by_cases hAcc : Dedekind.lt
        (Dedekind.mul u.val
          (density.eval base densPure
            (ax.eval base axP (u, (vs, (pair, input))),
              (st.eval base stP (u, (vs, (pair, input))), input))).val)
        (density.eval base densPure
          ((involution.eval base invPure
            (ax.eval base axP (u, (vs, (pair, input))),
              (st.eval base stP (u, (vs, (pair, input))), input))).2,
           ((involution.eval base invPure
            (ax.eval base axP (u, (vs, (pair, input))),
              (st.eval base stP (u, (vs, (pair, input))), input))).1, input))).val
    · have hDec : BinaryOp.eval base (.lt .all)
          (BinaryOp.eval base (.mul (d := .all) (e := .all) rfl)
            (UnaryOp.eval base (.widen (d := .unitInterval) (e := .all) (by decide)) u)
            (density.eval base densPure
              (ax.eval base axP (u, (vs, (pair, input))),
                (st.eval base stP (u, (vs, (pair, input))), input))))
          (density.eval base densPure
            ((involution.eval base invPure
              (ax.eval base axP (u, (vs, (pair, input))),
                (st.eval base stP (u, (vs, (pair, input))), input))).2,
             ((involution.eval base invPure
              (ax.eval base axP (u, (vs, (pair, input))),
                (st.eval base stP (u, (vs, (pair, input))), input))).1, input))) = true :=
        decide_eq_true hAcc
      rw [hDec]
      simp only [hAcc, ↓reduceIte]
    · have hDec : BinaryOp.eval base (.lt .all)
          (BinaryOp.eval base (.mul (d := .all) (e := .all) rfl)
            (UnaryOp.eval base (.widen (d := .unitInterval) (e := .all) (by decide)) u)
            (density.eval base densPure
              (ax.eval base axP (u, (vs, (pair, input))),
                (st.eval base stP (u, (vs, (pair, input))), input))))
          (density.eval base densPure
            ((involution.eval base invPure
              (ax.eval base axP (u, (vs, (pair, input))),
                (st.eval base stP (u, (vs, (pair, input))), input))).2,
             ((involution.eval base invPure
              (ax.eval base axP (u, (vs, (pair, input))),
                (st.eval base stP (u, (vs, (pair, input))), input))).1, input))) = false :=
        decide_eq_false hAcc
      rw [hDec]
      simp only [hAcc, ↓reduceIte]
  have fstPairPure : Pure (Val.fst (.var (.tail (.tail .head))) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  have sndPairPure : Pure (Val.snd (.var (.tail (.tail .head))) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) current) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  have fstAuxPure : Pure (Val.fst (.var (.tail .head)) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, auxType.total]
  have sndAuxPure : Pure (Val.snd (.var (.tail .head)) :
      Val (.real .unitInterval :: .product aux aux :: .product current current :: context) aux) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, auxType.total]
  have h1 := evalOne _ _ fstPairPure fstAuxPure (Core.Pure.left movePure)
  have h2 := evalOne _ _ sndPairPure sndAuxPure (Core.Pure.right movePure)
  simp only [Val.fst, Val.snd, phrase_eval, Var.get] at h1 h2
  simp only [coupledInvolutiveMove, Val.pair, phrase_eval]
  exact Prod.ext h1 h2

/-- Faithful common-random-number involutive MCMC coupling rule: given a
faithful coupled auxiliary sampler `coupledAux` for `auxKernel`, a
measure-preserving involution `involution`, and an extended-target density
`density` against an involution-invariant reference `reference`, shares one
`Uniform[0, 1]` acceptance draw across both chains to deliver a faithful
coupling of `involutiveKernel`. -/
@[macro_inline, trust_claim] def coupledInvolutive {aux : Ty} (auxType : FirstOrder aux)
    {grade : Grade} {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (coupledAux : (context, current × current) ⊢ Prob (aux × aux))
    (coupledAuxInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product auxType auxType) coupledAux)
    (auxKernel : α → Kernel currentType.space auxType.space)
    (auxMarkov : ∀ parameter point, Measure.IsProbability (auxKernel parameter point))
    (auxFirst : ∀ parameter pair,
      (sectionAt coupledAuxInterp.kernel (encode parameter) pair).map
        Prod.fst (Space.first_measurable auxType.space auxType.space) = auxKernel parameter pair.1)
    (auxSecond : ∀ parameter pair,
      (sectionAt coupledAuxInterp.kernel (encode parameter) pair).map
        Prod.snd (Space.second_measurable auxType.space auxType.space) = auxKernel parameter pair.2)
    (auxFaithful : ∀ parameter point,
      sectionAt coupledAuxInterp.kernel (encode parameter) (point, point) =
        ((sectionAt coupledAuxInterp.kernel (encode parameter) (point, point)).map
          Prod.fst (Space.first_measurable auxType.space auxType.space)).map
          (diagMap auxType.space) (diagMap_measurable auxType.space))
    (involution : (context, current, aux) ⊢ current × aux)
    (invPure : Pure involution)
    (invMeas : ValueMeasurable
      (FirstOrderContext.cons auxType (FirstOrderContext.cons currentType environment))
      (FirstOrder.product currentType auxType) involution invPure)
    (invSelfInverse : ∀ parameter point,
      MCMC.Involutive.involutionMap involution invPure (encode parameter)
        (MCMC.Involutive.involutionMap involution invPure (encode parameter) point) = point)
    (density : (context, current, aux) ⊢ ℝ)
    (densPure : Pure density)
    (densMeas : ValueMeasurable
      (FirstOrderContext.cons auxType (FirstOrderContext.cons currentType environment))
      (.real .all) density densPure)
    (reference : α → Measure (Space.product currentType.space auxType.space))
    (referenceInvariant : ∀ parameter,
      (reference parameter).map
        (MCMC.Involutive.involutionMap involution invPure (encode parameter))
        (MCMC.Involutive.involutionMap_measurable (environment := environment) invMeas (encode parameter)) =
        reference parameter)
    (represents : ∀ parameter,
      (targetMeaning.kernel (encode parameter)).semiproduct
        (auxKernel parameter) (Kernel.IsSFinite.ofMarkov (auxMarkov parameter)) =
      (reference parameter).withDensity (fun p =>
        ENNReal.ofReal (density.eval base densPure (p.2, (p.1, encode parameter))).val)) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := coupledInvolutiveStep coupledAux involution density
  holds := by
    let pairType := FirstOrder.product currentType currentType
    let auxPairType := FirstOrder.product auxType auxType
    let pairEnv := FirstOrderContext.cons pairType environment
    let auxEnv := FirstOrderContext.cons auxPairType pairEnv
    let unifEnv := FirstOrderContext.cons (.real .unitInterval) auxEnv
    have movePure : Pure (coupledInvolutiveMove involution density) :=
      coupledInvolutiveMove_pure environment currentType auxType invPure densPure
    have moveSafe : Ch.Meaning.Safe (coupledInvolutiveMove involution density) Set.univ :=
      Ch.Meaning.Safe.of_pure movePure _
    have retInterp : FirstOrderInterpretation unifEnv pairType
        (Phrase.ret (coupledInvolutiveMove involution density)) :=
      ⟨Ch.Meaning.Safe.ret moveSafe⟩
    have unifBind : FirstOrderInterpretation auxEnv pairType
        (Phrase.bind Uniform (Phrase.ret (coupledInvolutiveMove involution density))) :=
      (FirstOrderInterpretation.uniform (o := .real .unitInterval)).bind retInterp
    have wholeInterp : FirstOrderInterpretation pairEnv pairType
        (coupledInvolutiveStep coupledAux involution density) :=
      coupledAuxInterp.bind unifBind
    let invFn : α → current.denote base × aux.denote base → current.denote base × aux.denote base :=
      fun parameter => MCMC.Involutive.involutionMap involution invPure (encode parameter)
    let invFnMeas : ∀ parameter,
        MeasurableMap (Space.product currentType.space auxType.space)
          (Space.product currentType.space auxType.space) (invFn parameter) :=
      fun parameter => MCMC.Involutive.involutionMap_measurable (environment := environment) invMeas (encode parameter)
    let densFn : α → current.denote base × aux.denote base → Carrier :=
      fun parameter p => (density.eval base densPure (p.2, (p.1, encode parameter))).val
    let densFnMeas : ∀ parameter,
        MeasurableMap (Space.product currentType.space auxType.space) borel (densFn parameter) :=
      fun parameter =>
        MeasurableMap.comp
          (MeasurableMap.comp (Space.comap_map Subtype.val borel) densMeas)
          (Space.pair_measurable (Space.second_measurable _ _)
            (Space.pair_measurable (Space.first_measurable _ _) (MeasurableMap.constant _ _ (encode parameter))))
    let marginal : α → Kernel currentType.space currentType.space :=
      fun parameter =>
        involutiveKernel (auxKernel parameter) (Kernel.IsSFinite.ofMarkov (auxMarkov parameter))
          (invFn parameter) (invFnMeas parameter)
          (involutiveAccept (invFn parameter) (densFn parameter))
          (involutiveAccept_measurable (invFn parameter) (invFnMeas parameter) (densFnMeas parameter))
    let coupled : α → Kernel (Space.product currentType.space currentType.space)
        (Space.product currentType.space currentType.space) :=
      fun parameter => sectionAt wholeInterp.kernel (encode parameter)
    have stepAnalysis : ∀ parameter,
        Kernel.IsCoupling (marginal parameter) (marginal parameter) (coupled parameter) ∧
        Kernel.IsFaithful (coupled parameter) := by
      intro parameter
      let dec := involutiveDecision (invFn parameter) (densFn parameter)
      have decMeas : MeasurableMap
          (Space.product (Space.product currentType.space auxType.space) unitBorel)
          currentType.space dec :=
        involutiveDecision_measurable (invFn parameter) (invFnMeas parameter)
          (densFn parameter) (densFnMeas parameter)
      let update : current.denote base → aux.denote base × UnitInterval → current.denote base :=
        fun x noise => dec ((x, noise.1), noise.2)
      have updateMeas : MeasurableMap
          (Space.product currentType.space (Space.product auxType.space unitBorel))
          currentType.space (fun p => update p.1 p.2) :=
        MeasurableMap.comp decMeas
          (Space.pair_measurable
            (Space.pair_measurable (Space.first_measurable _ _)
              (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _)))
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _)))
      let auxUnif : Kernel currentType.space (Space.product auxType.space unitBorel) :=
        (Kernel.parallel (auxKernel parameter) (Kernel.const currentType.space uniform01)
          (fun x => (auxMarkov parameter x).to_finite)
          (fun _ => uniform01_isProbability.to_finite)).precomp
          (diagMap currentType.space) (diagMap_measurable currentType.space)
      have auxUnifSFin : Kernel.IsSFinite auxUnif :=
        Kernel.IsSFinite.ofMarkov fun x => by
          have eqProd : auxUnif x = Measure.prod (auxKernel parameter x) uniform01
              (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) :=
            Measure.prod_certificate_irrelevant _ _ _ _
          rw [eqProd]
          refine ⟨?_⟩
          rw [Measure.prod_apply _ _ _ (Space.product auxType.space unitBorel).univ]
          change lintegral (auxKernel parameter x) (fun _ => uniform01 Set.univ) = ENNReal.one
          rw [uniform01_univ, lintegral_const, (auxMarkov parameter x).univ_eq_one, ENNReal.mul_one]
      have rewMeas : MeasurableMap (Space.product auxPairType.space unitBorel)
          (Space.product (Space.product auxType.space unitBorel) (Space.product auxType.space unitBorel))
          (fun w : (aux.denote base × aux.denote base) × UnitInterval => ((w.1.1, w.2), (w.1.2, w.2))) :=
        Space.pair_measurable
          (Space.pair_measurable
            (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
            (Space.second_measurable _ _))
          (Space.pair_measurable
            (MeasurableMap.comp (Space.second_measurable _ _) (Space.first_measurable _ _))
            (Space.second_measurable _ _))
      let pairNoise : Kernel (Space.product currentType.space currentType.space)
          (Space.product (Space.product auxType.space unitBorel) (Space.product auxType.space unitBorel)) :=
        ((Kernel.parallel
            (sectionAt coupledAuxInterp.kernel (encode parameter))
            (Kernel.const (Space.product currentType.space currentType.space) uniform01)
            (fun pair => (coupledAuxInterp.kernel_isProbability (pair, encode parameter)).to_finite)
            (fun _ => uniform01_isProbability.to_finite)).precomp
            (diagMap (Space.product currentType.space currentType.space))
            (diagMap_measurable (Space.product currentType.space currentType.space))).map
          (fun w : (aux.denote base × aux.denote base) × UnitInterval => ((w.1.1, w.2), (w.1.2, w.2)))
          rewMeas
      have pairNoiseSFin : Kernel.IsSFinite pairNoise :=
        Kernel.IsSFinite.ofMarkov fun pair => by
          change ((Measure.prod (sectionAt coupledAuxInterp.kernel (encode parameter) pair) uniform01 _).map _ _).IsProbability
          refine Measure.IsProbability.map ⟨?_⟩ _ _
          erw [Measure.prod_apply _ _ _ (Space.product auxPairType.space unitBorel).univ]
          change lintegral (sectionAt coupledAuxInterp.kernel (encode parameter) pair)
            (fun _ => uniform01 Set.univ) = ENNReal.one
          rw [uniform01_univ, lintegral_const, sectionAt_apply,
            (coupledAuxInterp.kernel_isProbability (pair, encode parameter)).univ_eq_one, ENNReal.mul_one]
      have pairNoiseFirst : ∀ pair,
          (pairNoise pair).map Prod.fst (Space.first_measurable _ _) = auxUnif pair.1 := by
        intro pair
        apply Measure.ext
        intro E hE
        have auxEq : auxUnif pair.1 = Measure.prod (auxKernel parameter pair.1) uniform01
            (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) :=
          Measure.prod_certificate_irrelevant _ _ _ _
        rw [auxEq, Measure.map_apply _ _ (Space.first_measurable _ _) hE]
        change ((Measure.prod (sectionAt coupledAuxInterp.kernel (encode parameter) pair) uniform01 _).map _ rewMeas)
          (Set.preimage Prod.fst E) = _
        rw [Measure.map_apply _ _ rewMeas (Space.first_measurable _ _ hE)]
        erw [Measure.prod_apply _ _ _ (rewMeas (Space.first_measurable _ _ hE)),
          Measure.prod_apply _ _ _ hE]
        rw [← auxFirst parameter pair]
        erw [lintegral_map _ Prod.fst (Space.first_measurable auxType.space auxType.space)
            (Kernel.section_apply_measurable (Kernel.const auxType.space uniform01)
              (Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)) hE)]
        exact lintegral_congr _ fun _ => rfl
      have pairNoiseSecond : ∀ pair,
          (pairNoise pair).map Prod.snd (Space.second_measurable _ _) = auxUnif pair.2 := by
        intro pair
        apply Measure.ext
        intro E hE
        have auxEq : auxUnif pair.2 = Measure.prod (auxKernel parameter pair.2) uniform01
            (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) :=
          Measure.prod_certificate_irrelevant _ _ _ _
        rw [auxEq, Measure.map_apply _ _ (Space.second_measurable _ _) hE]
        change ((Measure.prod (sectionAt coupledAuxInterp.kernel (encode parameter) pair) uniform01 _).map _ rewMeas)
          (Set.preimage Prod.snd E) = _
        rw [Measure.map_apply _ _ rewMeas (Space.second_measurable _ _ hE)]
        erw [Measure.prod_apply _ _ _ (rewMeas (Space.second_measurable _ _ hE)),
          Measure.prod_apply _ _ _ hE]
        rw [← auxSecond parameter pair]
        erw [lintegral_map _ Prod.snd (Space.second_measurable auxType.space auxType.space)
            (Kernel.section_apply_measurable (Kernel.const auxType.space uniform01)
              (Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)) hE)]
        exact lintegral_congr _ fun _ => rfl
      have pairNoiseDiag : ∀ x,
          pairNoise (x, x) =
            ((pairNoise (x, x)).map Prod.fst (Space.first_measurable _ _)).map
              (diagMap (Space.product auxType.space unitBorel))
              (diagMap_measurable (Space.product auxType.space unitBorel)) := by
        intro x
        apply Measure.ext
        intro E hE
        rw [pairNoiseFirst (x, x), Measure.map_apply _ _ (diagMap_measurable _) hE]
        have auxEq : auxUnif x = Measure.prod (auxKernel parameter x) uniform01
            (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) :=
          Measure.prod_certificate_irrelevant _ _ _ _
        rw [auxEq, Measure.prod_apply _ _ _ (diagMap_measurable _ hE)]
        change ((Measure.prod (sectionAt coupledAuxInterp.kernel (encode parameter) (x, x)) uniform01 _).map _ rewMeas) E = _
        rw [Measure.map_apply _ _ rewMeas hE]
        erw [Measure.prod_apply _ _ _ (rewMeas hE)]
        have hFaithX := auxFaithful parameter x
        rw [auxFirst parameter (x, x)] at hFaithX
        rw [hFaithX]
        erw [lintegral_map _ (diagMap auxType.space) (diagMap_measurable auxType.space)
            (Kernel.section_apply_measurable (Kernel.const auxPairType.space uniform01)
              (Kernel.IsSFinite.const _ (Measure.SFinite.ofFinite uniform01_isProbability.to_finite)) (rewMeas hE))]
        exact lintegral_congr _ fun _ => rfl
      have coupledEqNoise : coupled parameter = coupledNoiseKernel pairNoise pairNoiseSFin update updateMeas := by
        apply Kernel.ext
        intro pair
        apply Measure.ext
        intro E hE
        change wholeInterp.kernel (pair, encode parameter) E = _
        erw [FirstOrderInterpretation.kernel_bind_apply auxPairType wholeInterp unifBind (pair, encode parameter)]
        rw [Measure.bind_apply _ _ hE]
        change lintegral (sectionAt coupledAuxInterp.kernel (encode parameter) pair)
            (fun vs => unifBind.kernel (vs, (pair, encode parameter)) E) =
          (coupledNoiseKernel pairNoise pairNoiseSFin update updateMeas pair) E
        have rhsEq : (coupledNoiseKernel pairNoise pairNoiseSFin update updateMeas pair) E =
            lintegral (sectionAt coupledAuxInterp.kernel (encode parameter) pair) (fun vs =>
              uniform01 (Set.preimage (fun u => (update pair.1 (vs.1, u), update pair.2 (vs.2, u))) E)) := by
          have updPairMeas : MeasurableMap
              (Space.product (Space.product auxType.space unitBorel) (Space.product auxType.space unitBorel))
              (Space.product currentType.space currentType.space)
              (fun noise => (update pair.1 noise.1, update pair.2 noise.2)) :=
            Space.pair_measurable
              (MeasurableMap.comp updateMeas (Space.pair_measurable (MeasurableMap.constant _ _ pair.1) (Space.first_measurable _ _)))
              (MeasurableMap.comp updateMeas (Space.pair_measurable (MeasurableMap.constant _ _ pair.2) (Space.second_measurable _ _)))
          change ((pairNoise pair).map (fun noise => (update pair.1 noise.1, update pair.2 noise.2)) updPairMeas) E = _
          rw [Measure.map_apply _ _ updPairMeas hE]
          change ((Measure.prod (sectionAt coupledAuxInterp.kernel (encode parameter) pair) uniform01 _).map _ rewMeas) _ = _
          rw [Measure.map_apply _ _ rewMeas (updPairMeas hE)]
          erw [Measure.prod_apply _ _ _ (rewMeas (updPairMeas hE))]
          exact lintegral_congr _ fun _ => rfl
        rw [rhsEq]
        apply lintegral_congr
        intro vs
        have moveMeasU : MeasurableMap unitBorel pairType.space
            (fun u => (coupledInvolutiveMove involution density).eval base movePure
              (u, (vs, (pair, encode parameter)))) := by
          have fnEq : (fun u : UnitInterval => (coupledInvolutiveMove involution density).eval base movePure
              (u, (vs, (pair, encode parameter)))) =
              (fun u => (update pair.1 (vs.1, u), update pair.2 (vs.2, u))) := by
            funext u
            exact coupledInvolutiveMove_eval environment currentType auxType invPure densPure
              movePure u vs pair (encode parameter)
          intro S hS
          have hPre : Set.preimage (fun u : UnitInterval =>
              (coupledInvolutiveMove involution density).eval base movePure
                (u, (vs, (pair, encode parameter)))) S =
              Set.preimage (fun u => (update pair.1 (vs.1, u), update pair.2 (vs.2, u))) S := by
            rw [fnEq]
          erw [hPre]
          exact (Space.pair_measurable
            (MeasurableMap.comp updateMeas
              (Space.pair_measurable (MeasurableMap.constant _ _ pair.1)
                (Space.pair_measurable (MeasurableMap.constant _ _ vs.1) (MeasurableMap.identity unitBorel))))
            (MeasurableMap.comp updateMeas
              (Space.pair_measurable (MeasurableMap.constant _ _ pair.2)
                (Space.pair_measurable (MeasurableMap.constant _ _ vs.2) (MeasurableMap.identity unitBorel))))) hS
        rw [FirstOrderInterpretation.kernel_bind_ret (.real .unitInterval) movePure unifBind retInterp
            (vs, (pair, encode parameter)) moveMeasU,
          FirstOrderInterpretation.kernel_uniform_apply]
        erw [Measure.map_apply _ _ moveMeasU hE]
        have preEq : Set.preimage (fun u : UnitInterval => (coupledInvolutiveMove involution density).eval base movePure
              (u, (vs, (pair, encode parameter)))) E =
            Set.preimage (fun u => (update pair.1 (vs.1, u), update pair.2 (vs.2, u))) E := by
          apply Set.ext
          intro u
          exact Iff.of_eq (congrArg E
            (coupledInvolutiveMove_eval environment currentType auxType invPure densPure
              movePure u vs pair (encode parameter)))
        exact congrArg uniform01 preEq
      have marginalEqNoise : marginal parameter = noiseStepKernel auxUnif auxUnifSFin update updateMeas := by
        apply Kernel.ext
        intro x
        apply Measure.ext
        intro E hE
        have testEq := involutiveTest_law (invFn parameter) (invFnMeas parameter)
          (densFn parameter) (densFnMeas parameter)
        change ((Kernel.attach (auxKernel parameter) (Kernel.IsSFinite.ofMarkov (auxMarkov parameter))).comp
          (moveOrStayTo _ _ _ _)) x E = _
        rw [← testEq, Kernel.comp_apply, Measure.bind_apply _ _ hE,
          Kernel.attach_apply,
          lintegral_map _ _ _ ((involutiveTest _ _ _ _).measurable hE)]
        change lintegral (auxKernel parameter x) (fun v =>
            (involutiveTest (invFn parameter) (invFnMeas parameter) (densFn parameter) (densFnMeas parameter)
              (x, v)) E) = _
        have rhsEq : (noiseStepKernel auxUnif auxUnifSFin update updateMeas x) E =
            lintegral (auxKernel parameter x) (fun v =>
              uniform01 (Set.preimage (fun u => update x (v, u)) E)) := by
          change ((auxUnif x).map (fun noise => update x noise) _) E = _
          have auxEq : auxUnif x = Measure.prod (auxKernel parameter x) uniform01
              (Measure.SFinite.ofFinite uniform01_isProbability.to_finite) :=
            Measure.prod_certificate_irrelevant _ _ _ _
          have updateXMeas : MeasurableMap (Space.product auxType.space unitBorel) currentType.space
              (fun noise => update x noise) :=
            MeasurableMap.comp updateMeas (Kernel.pair_left_measurable x)
          rw [auxEq, Measure.map_apply _ _ updateXMeas hE, Measure.prod_apply _ _ _ (updateXMeas hE)]
          exact lintegral_congr _ fun _ => rfl
        rw [rhsEq]
        apply lintegral_congr
        intro v
        unfold involutiveTest
        rw [Kernel.comp_apply, Measure.bind_deterministic _ _ decMeas, Kernel.attach_apply,
          Kernel.const_apply, Measure.map_comp, Measure.map_apply _ _ _ hE]
      rw [coupledEqNoise, marginalEqNoise]
      exact ⟨coupledNoiseKernel_isCoupling auxUnifSFin auxUnifSFin pairNoiseSFin
          pairNoiseFirst pairNoiseSecond update updateMeas,
        coupledNoiseKernel_isFaithful pairNoiseSFin pairNoiseDiag update updateMeas⟩
    refine ⟨_, coupled, Core.Law.lawDenotation target targetMeaning.safe,
      ⟨marginal,
        fun parameter x =>
          involutiveKernel_markov (Kernel.IsSFinite.ofMarkov (auxMarkov parameter))
            (auxMarkov parameter) (invFnMeas parameter)
            (involutiveAccept_measurable (invFn parameter) (invFnMeas parameter) (densFnMeas parameter))
            (involutiveAccept_le_one (invFn parameter) (densFn parameter)) x,
        fun parameter => by
          rw [familyView_meaning source environment currentType encode measurable targetMeaning,
            Kernel.precomp_apply]
          exact involutive_invariant_of_reference _ (auxKernel parameter)
            (Kernel.IsSFinite.ofMarkov (auxMarkov parameter)) (auxMarkov parameter)
            (invFn parameter) (invFnMeas parameter) (invSelfInverse parameter)
            (reference parameter) (referenceInvariant parameter)
            (densFnMeas parameter) (represents parameter),
        fun parameter => (stepAnalysis parameter).1,
        fun parameter => (stepAnalysis parameter).2⟩,
      wholeInterp, fun _ => rfl⟩

/-- Pure coordinate swap `(x, y) ↦ (y, x)` for Metropolis–Hastings involutive
steps. -/
def swapVal : (context, current, current) ⊢ current × current := ch% first, second ⊢ (second, first)

private theorem swapVal_pure {currentType : FirstOrder current} :
    Pure (swapVal (context := context) (current := current)) := by
  change Phrase.admitted _ = true
  simp [swapVal, Phrase.admitted, currentType.total]

/-- Faithful coupled Metropolis–Hastings rule: specializes `coupledInvolutive`
to the coordinate swap involution `(x, y) ↦ (y, x)` for any faithful coupled
proposal `coupledProposal` and flux `flux(x, y) = q(y | x) · w(x)` against a
product reference `ν ⊗ ν`. -/
@[macro_inline, trust_claim] def coupledMH
    {grade : Grade} {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (coupledProposal : (context, current × current) ⊢ Prob (current × current))
    (coupledProposalInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product currentType currentType) coupledProposal)
    (proposalKernel : α → Kernel currentType.space currentType.space)
    (proposalMarkov : ∀ parameter point, Measure.IsProbability (proposalKernel parameter point))
    (proposalFirst : ∀ parameter pair,
      (sectionAt coupledProposalInterp.kernel (encode parameter) pair).map
        Prod.fst (Space.first_measurable currentType.space currentType.space) =
        proposalKernel parameter pair.1)
    (proposalSecond : ∀ parameter pair,
      (sectionAt coupledProposalInterp.kernel (encode parameter) pair).map
        Prod.snd (Space.second_measurable currentType.space currentType.space) =
        proposalKernel parameter pair.2)
    (proposalFaithful : ∀ parameter point,
      sectionAt coupledProposalInterp.kernel (encode parameter) (point, point) =
        ((sectionAt coupledProposalInterp.kernel (encode parameter) (point, point)).map
          Prod.fst (Space.first_measurable currentType.space currentType.space)).map
          (diagMap currentType.space) (diagMap_measurable currentType.space))
    (flux : (context, current, current) ⊢ ℝ)
    (fluxPure : Pure flux)
    (fluxMeas : ValueMeasurable
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment))
      (.real .all) flux fluxPure)
    (baseRef : α → Measure currentType.space)
    (baseRefSFin : ∀ parameter, Measure.SFinite (baseRef parameter))
    (represents : ∀ parameter,
      (targetMeaning.kernel (encode parameter)).semiproduct
        (proposalKernel parameter) (Kernel.IsSFinite.ofMarkov (proposalMarkov parameter)) =
      (Measure.prod (baseRef parameter) (baseRef parameter) (baseRefSFin parameter)).withDensity
        (fun p => ENNReal.ofReal (flux.eval base fluxPure (p.2, (p.1, encode parameter))).val)) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := coupledInvolutiveStep coupledProposal swapVal flux
  holds := by
    have hSwapPure : Pure (swapVal (context := context) (current := current)) :=
      swapVal_pure (currentType := currentType)
    have hSwapMeas : ValueMeasurable
        (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment))
        (FirstOrder.product currentType currentType) swapVal hSwapPure :=
      valueMeasurable_of_pure _ _ swapVal hSwapPure
    have hSwapEval : ∀ parameter,
        MCMC.Involutive.involutionMap swapVal hSwapPure (encode parameter) = Prod.swap := by
      intro parameter
      funext p
      simp only [MCMC.Involutive.involutionMap, swapVal, Val.pair, phrase_eval, Var.get, Prod.swap]
    exact (coupledInvolutive (source := source) (measurable := measurable)
      currentType targetMeaning coupledProposal coupledProposalInterp
      proposalKernel proposalMarkov proposalFirst proposalSecond proposalFaithful
      swapVal hSwapPure hSwapMeas
      (fun parameter point => by
        rw [hSwapEval parameter]
        rfl)
      flux fluxPure fluxMeas
      (fun parameter => Measure.prod (baseRef parameter) (baseRef parameter) (baseRefSFin parameter))
      (fun parameter => by
        rw [map_eq_of_fun_eq _
          (MCMC.Involutive.involutionMap_measurable (environment := environment) hSwapMeas (encode parameter))
          (Space.swap_measurable currentType.space currentType.space)
          (hSwapEval parameter)]
        exact Measure.prod_swap (baseRefSFin parameter) (baseRefSFin parameter))
      represents).holds

/-- Faithful coupled Independent Metropolis–Hastings rule: draws ONE shared
proposal `z ← proposal` for both chains and tests acceptance with ONE shared
`u ← uniform`, so whenever both chains accept they coalesce to `(z, z)`. -/
@[macro_inline, trust_claim] def coupledIndependentMH
    {grade : Grade} {target : Code context grade current}
    (targetMeaning : FirstOrderInterpretation environment currentType target)
    (proposal : context ⊢ Prob current)
    (proposalInterp : FirstOrderInterpretation environment currentType proposal)
    (flux : (context, current, current) ⊢ ℝ)
    (fluxPure : Pure flux)
    (fluxMeas : ValueMeasurable
      (FirstOrderContext.cons currentType (FirstOrderContext.cons currentType environment))
      (.real .all) flux fluxPure)
    (baseRef : α → Measure currentType.space)
    (baseRefSFin : ∀ parameter, Measure.SFinite (baseRef parameter))
    (represents : ∀ parameter,
      (targetMeaning.kernel (encode parameter)).semiproduct
        (Kernel.const currentType.space (proposalInterp.kernel (encode parameter)))
        (Kernel.IsSFinite.ofMarkov fun _ => proposalInterp.kernel_isProbability (encode parameter)) =
      (Measure.prod (baseRef parameter) (baseRef parameter) (baseRefSFin parameter)).withDensity
        (fun p => ENNReal.ofReal (flux.eval base fluxPure (p.2, (p.1, encode parameter))).val)) :
    ChurchCoupledInvariantAnswer source environment currentType encode measurable target where
  exhibit := coupledInvolutiveStep (refreshCoupledCode proposal) swapVal flux
  holds := by
    let pairType := FirstOrder.product currentType currentType
    let pairEnv := FirstOrderContext.cons pairType environment
    let extEnv := FirstOrderContext.cons currentType pairEnv
    have weakInterp : FirstOrderInterpretation pairEnv currentType
        (proposal.weaken (.product current current)) :=
      proposalInterp.rename (Renaming.weaken (.product current current)) pairEnv
    have diagPure : Pure (Val.pair (.var .head) (.var .head) :
        Val (current :: .product current current :: context) (.product current current)) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, currentType.total]
    have retInterp : FirstOrderInterpretation extEnv pairType
        (Phrase.ret (Val.pair (.var .head) (.var .head))) :=
      ⟨Ch.Meaning.Safe.ret (Ch.Meaning.Safe.of_pure diagPure _)⟩
    have propCoupledInterp : FirstOrderInterpretation pairEnv pairType (refreshCoupledCode proposal) :=
      weakInterp.bind retInterp
    have propSecEq : ∀ parameter pair,
        sectionAt propCoupledInterp.kernel (encode parameter) pair =
          (proposalInterp.kernel (encode parameter)).map
            (diagMap currentType.space) (diagMap_measurable currentType.space) := by
      intro parameter pair
      rw [sectionAt_apply]
      have diagEq : (fun z => (Val.pair (.var .head) (.var .head) :
          Val (current :: .product current current :: context) (.product current current)).eval
          base diagPure (z, (pair, encode parameter))) = diagMap currentType.space := by
        funext z
        simp only [Val.pair, phrase_eval, Var.get, diagMap]
      have diagMeas : MeasurableMap currentType.space pairType.space
          (fun z => (Val.pair (.var .head) (.var .head) :
            Val (current :: .product current current :: context) (.product current current)).eval
            base diagPure (z, (pair, encode parameter))) := by
        rw [diagEq]
        exact diagMap_measurable currentType.space
      erw [FirstOrderInterpretation.kernel_bind_ret currentType diagPure propCoupledInterp retInterp
          (pair, encode parameter) diagMeas]
      rw [FirstOrderInterpretation.kernel_rename_apply (propCoupledInterp.source (a := currentType)) proposalInterp,
        Renaming.eval_weaken]
      exact map_eq_of_fun_eq _ diagMeas (diagMap_measurable currentType.space) diagEq
    exact (coupledMH (source := source) (measurable := measurable)
      targetMeaning (refreshCoupledCode proposal) propCoupledInterp
      (fun parameter => Kernel.const currentType.space (proposalInterp.kernel (encode parameter)))
      (fun parameter _ => proposalInterp.kernel_isProbability (encode parameter))
      (fun parameter pair => by
        rw [propSecEq parameter pair]
        exact (IsMeasureCoupling.diag (proposalInterp.kernel (encode parameter))).first)
      (fun parameter pair => by
        rw [propSecEq parameter pair]
        exact (IsMeasureCoupling.diag (proposalInterp.kernel (encode parameter))).second)
      (fun parameter point => by
        rw [propSecEq parameter (point, point), (IsMeasureCoupling.diag _).first])
      flux fluxPure fluxMeas baseRef baseRefSFin represents).holds

/-- Pure joint phase-space density `momentumDensity(p) * targetDensity(x)`
widened to `ℝ` for coupled HMC acceptance tests. -/
def hmcJointDensityVal (targetDensity momentumDensity : (context, ℝ) ⊢ ℝ≥0) :
    (context, ℝ, ℝ) ⊢ ℝ :=
  ch% position, momentum ⊢ toReal (momentumDensity momentum * targetDensity position)

private theorem hmcJointDensityVal_pure
    {targetDensity momentumDensity : (context, ℝ) ⊢ ℝ≥0}
    (targetDensPure : Pure targetDensity) (momDensPure : Pure momentumDensity) :
    Pure (hmcJointDensityVal targetDensity momentumDensity) := by
  have momRenPure : Pure (momentumDensity.rename (Renaming.lift (Renaming.weaken (.real .all)))) :=
    (momentumDensity.admitted_rename _).trans momDensPure
  have tgtRenPure : Pure (targetDensity.rename (Renaming.weaken (.real .all))) :=
    (targetDensity.admitted_rename _).trans targetDensPure
  change Phrase.admitted _ = true
  simp [hmcJointDensityVal, Val.widen, Phrase.weaken, Phrase.admitted,
    show Phrase.admitted _ = true from momRenPure,
    show Phrase.admitted _ = true from tgtRenPure]

/-- General faithful coupled Hamiltonian Monte Carlo rule on `ℝ`: given any
faithful coupled momentum kernel `coupledMomentum` for `momentumKernel`, runs
`count` leapfrog steps of size `stepSize` with pure advisory `force`, flips
momentum (`HMC.realTrajectoryCode`), and shares one `Uniform[0, 1]` accept
threshold across both chains. -/
@[macro_inline, trust_claim] def coupledHMCWith
    {grade : Grade} {target : Code context grade (.real .all)}
    (targetMeaning : FirstOrderInterpretation environment (.real .all) target)
    (coupledMomentum : (context, ℝ × ℝ) ⊢ Prob (ℝ × ℝ))
    (coupledMomentumInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product (.real .all) (.real .all)) environment)
      (FirstOrder.product (.real .all) (.real .all)) coupledMomentum)
    (momentumKernel : α → Kernel (FirstOrder.real .all).space (FirstOrder.real .all).space)
    (momentumMarkov : ∀ parameter point, Measure.IsProbability (momentumKernel parameter point))
    (momentumFirst : ∀ parameter pair,
      (sectionAt coupledMomentumInterp.kernel (encode parameter) pair).map
        Prod.fst (Space.first_measurable (FirstOrder.real .all).space (FirstOrder.real .all).space) =
        momentumKernel parameter pair.1)
    (momentumSecond : ∀ parameter pair,
      (sectionAt coupledMomentumInterp.kernel (encode parameter) pair).map
        Prod.snd (Space.second_measurable (FirstOrder.real .all).space (FirstOrder.real .all).space) =
        momentumKernel parameter pair.2)
    (momentumFaithful : ∀ parameter point,
      sectionAt coupledMomentumInterp.kernel (encode parameter) (point, point) =
        ((sectionAt coupledMomentumInterp.kernel (encode parameter) (point, point)).map
          Prod.fst (Space.first_measurable (FirstOrder.real .all).space (FirstOrder.real .all).space)).map
          (diagMap (FirstOrder.real .all).space) (diagMap_measurable (FirstOrder.real .all).space))
    (stepSize : context ⊢ ℝ) (count : Nat) (force : (context, ℝ) ⊢ ℝ)
    (stepPure : Pure stepSize) (forcePure : Pure force)
    (targetDensity momentumDensity : (context, ℝ) ⊢ ℝ≥0)
    (targetDensPure : Pure targetDensity) (momDensPure : Pure momentumDensity)
    (targetRepresents : ∀ parameter,
      targetMeaning.kernel (encode parameter) =
      MCMC.HMC.realVolume.measure.withDensity (fun x =>
        ENNReal.finite (targetDensity.eval base targetDensPure (x, encode parameter))))
    (momentumRepresents : ∀ parameter x,
      momentumKernel parameter x =
      MCMC.HMC.realVolume.measure.withDensity (fun p =>
        ENNReal.finite (momentumDensity.eval base momDensPure (p, encode parameter)))) :
    ChurchCoupledInvariantAnswer source environment (.real .all) encode measurable target where
  exhibit := coupledInvolutiveStep coupledMomentum
    (MCMC.HMC.realTrajectoryCode stepSize force count)
    (hmcJointDensityVal targetDensity momentumDensity)
  holds := by
    let traj := MCMC.HMC.realTrajectoryCode stepSize force count
    have trajPure : Pure traj :=
      MCMC.HMC.trajectoryCode_pure rfl
        (MCMC.HMC.realKickCode_pure stepPure forcePure)
        (MCMC.HMC.realDriftCode_pure stepPure)
        MCMC.HMC.realFlipCode_pure count
    let phaseEnv := FirstOrderContext.cons (.real .all) (FirstOrderContext.cons (.real .all) environment)
    have trajMeas : ValueMeasurable phaseEnv (FirstOrder.product (.real .all) (.real .all)) traj trajPure :=
      valueMeasurable_of_pure phaseEnv (FirstOrder.product (.real .all) (.real .all)) traj trajPure
    let jointDens := hmcJointDensityVal targetDensity momentumDensity
    have jointDensPure : Pure jointDens := hmcJointDensityVal_pure targetDensPure momDensPure
    have jointDensMeas : ValueMeasurable phaseEnv (.real .all) jointDens jointDensPure :=
      valueMeasurable_of_pure phaseEnv (.real .all) jointDens jointDensPure
    have trajEqIntegrator : ∀ parameter,
        ∃ (impulse velocity : base.Refined .all → base.Refined .all)
          (impulseMeas : MeasurableMap (FirstOrder.real .all).space (FirstOrder.real .all).space impulse)
          (velocityMeas : MeasurableMap (FirstOrder.real .all).space (FirstOrder.real .all).space velocity)
          (velocityOdd : ∀ momentum, velocity (MCMC.HMC.realVolume.neg momentum) =
            MCMC.HMC.realVolume.neg (velocity momentum)),
          MCMC.Involutive.involutionMap traj trajPure (encode parameter) =
            (leapfrogIntegrator MCMC.HMC.realVolume impulseMeas velocityMeas velocityOdd count).trajectory := by
      intro parameter
      obtain ⟨impulse, velocity, impulseMeas, velocityMeas, velocityOdd, kicks, drifts, flips⟩ :=
        MCMC.HMC.realLeapfrogAt stepPure forcePure
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment (encode parameter))
      refine ⟨impulse, velocity, impulseMeas, velocityMeas, velocityOdd, ?_⟩
      funext point
      change traj.eval base trajPure (point.2, (point.1, encode parameter)) = _
      rw [← Ch.Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic phaseEnv
          (FirstOrder.product (.real .all) (.real .all)) traj trajPure (Ch.Meaning.Safe.of_pure trajPure _)
          (point.2, (point.1, encode parameter))]
      have hAtom := MCMC.HMC.trajectoryCode_atomic (.real .all) MCMC.HMC.realVolume
        (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom environment (encode parameter))
        (MCMC.HMC.realKickCode_pure stepPure forcePure)
        (MCMC.HMC.realDriftCode_pure stepPure)
        MCMC.HMC.realFlipCode_pure impulseMeas velocityMeas velocityOdd kicks drifts flips count
        (Ch.Meaning.Safe.of_pure trajPure _)
        (Ch.Meaning.Space.Comparison.ofAtomic (.real .all) point.2)
        (Ch.Meaning.Space.Comparison.ofAtomic (.real .all) point.1)
      rw [Ch.Meaning.Space.Comparison.toAtomic_ofAtomic (.real .all) point.1,
        Ch.Meaning.Space.Comparison.toAtomic_ofAtomic (.real .all) point.2] at hAtom
      exact hAtom
    exact (coupledInvolutive (source := source) (measurable := measurable)
      (.real .all) targetMeaning coupledMomentum coupledMomentumInterp
      momentumKernel momentumMarkov momentumFirst momentumSecond momentumFaithful
      traj trajPure trajMeas
      (fun parameter point => by
        obtain ⟨_, _, _, _, _, hEq⟩ := trajEqIntegrator parameter
        rw [hEq]
        exact (leapfrogIntegrator MCMC.HMC.realVolume _ _ _ count).trajectory_involutive point)
      jointDens jointDensPure jointDensMeas
      (fun _ => phaseVolume MCMC.HMC.realVolume)
      (fun parameter => by
        obtain ⟨_, _, _, _, _, hEq⟩ := trajEqIntegrator parameter
        have hMap := map_eq_of_fun_eq (phaseVolume MCMC.HMC.realVolume)
          (MCMC.Involutive.involutionMap_measurable (environment := environment) trajMeas (encode parameter))
          (leapfrogIntegrator MCMC.HMC.realVolume _ _ _ count).trajectory_measurable hEq
        rw [hMap]
        exact (leapfrogIntegrator MCMC.HMC.realVolume _ _ _ count).referenceInvariant)
      (fun parameter => by
        have targetMeas : ENNRealMeasurable (FirstOrder.real .all).space
            (fun x => ENNReal.finite (targetDensity.eval base targetDensPure (x, encode parameter))) :=
          ENNRealMeasurable.comp (ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable)
            (MeasurableMap.comp
              (valueMeasurable_of_pure (FirstOrderContext.cons (.real .all) environment) (.real .nonneg)
                targetDensity targetDensPure)
              (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ (encode parameter))))
        have momMeas : ENNRealMeasurable (Space.product (FirstOrder.real .all).space (FirstOrder.real .all).space)
            (fun pair => ENNReal.finite (momentumDensity.eval base momDensPure (pair.2, encode parameter))) :=
          ENNRealMeasurable.comp (ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable)
            (MeasurableMap.comp
              (valueMeasurable_of_pure (FirstOrderContext.cons (.real .all) environment) (.real .nonneg)
                momentumDensity momDensPure)
              (Space.pair_measurable (Space.second_measurable _ _)
                (MeasurableMap.constant _ _ (encode parameter))))
        rw [targetRepresents parameter,
          Measure.semiproduct_withDensity_prod MCMC.HMC.realVolume.measure targetMeas
            MCMC.HMC.realVolume.measure MCMC.HMC.realVolume.finite
            (momentumKernel parameter) (Kernel.IsSFinite.ofMarkov (momentumMarkov parameter))
            momMeas (momentumRepresents parameter)]
        apply congrArg (Measure.withDensity (phaseVolume MCMC.HMC.realVolume))
        funext pair
        have momRenPure : Pure (momentumDensity.rename (Renaming.lift (Renaming.weaken (.real .all)))) :=
          (momentumDensity.admitted_rename _).trans momDensPure
        have tgtRenPure : Pure (targetDensity.rename (Renaming.weaken (.real .all))) :=
          (targetDensity.admitted_rename _).trans targetDensPure
        have hEval : ENNReal.ofReal (jointDens.eval base jointDensPure (pair.2, (pair.1, encode parameter))).val =
            ENNReal.mul
              (ENNReal.finite (momentumDensity.eval base momDensPure (pair.2, encode parameter)))
              (ENNReal.finite (targetDensity.eval base targetDensPure (pair.1, encode parameter))) := by
          have hVal : (jointDens.eval base jointDensPure (pair.2, (pair.1, encode parameter))).val =
              (NNReal.mul
                ((momentumDensity.rename (Renaming.lift (Renaming.weaken (.real .all)))).eval base momRenPure
                  (pair.2, (pair.1, encode parameter)))
                ((targetDensity.rename (Renaming.weaken (.real .all))).eval base tgtRenPure
                  (pair.2, (pair.1, encode parameter)))).val := by
            simp only [jointDens, hmcJointDensityVal, Val.widen, phrase_eval]
            rfl
          have hMomEv : (momentumDensity.rename (Renaming.lift (Renaming.weaken (.real .all)))).eval base momRenPure
              (pair.2, (pair.1, encode parameter)) =
              momentumDensity.eval base momDensPure (pair.2, encode parameter) := by
            rw [congrFun (Phrase.eval_rename base momentumDensity _ momRenPure) (pair.2, (pair.1, encode parameter))]
            simp only [Core.JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]
          have hTgtEv : (targetDensity.rename (Renaming.weaken (.real .all))).eval base tgtRenPure
              (pair.2, (pair.1, encode parameter)) =
              targetDensity.eval base targetDensPure (pair.1, encode parameter) :=
            Phrase.weaken_eval targetDensPure tgtRenPure pair.2 (pair.1, encode parameter)
          rw [hVal, hMomEv, hTgtEv, ENNReal.ofReal_of_nonnegative (NNReal.mul _ _).property,
            ENNReal.finite_mul_finite]
          rfl
        exact hEval.symm)).holds

/-- Faithful common-random-number Hamiltonian Monte Carlo rule (`coupledHMC`):
draws ONE shared momentum `p ← momentum` for both chains, integrates each chain
along `count` leapfrog steps (`HMC.realTrajectoryCode`), and applies the
Metropolis accept/reject decision with ONE shared `Uniform[0, 1]` draw. -/
@[macro_inline, trust_claim] def coupledHMC
    {grade : Grade} {target : Code context grade (.real .all)}
    (targetMeaning : FirstOrderInterpretation environment (.real .all) target)
    (momentum : context ⊢ Prob ℝ)
    (momentumInterp : FirstOrderInterpretation environment (.real .all) momentum)
    (stepSize : context ⊢ ℝ) (count : Nat) (force : (context, ℝ) ⊢ ℝ)
    (stepPure : Pure stepSize) (forcePure : Pure force)
    (targetDensity momentumDensity : (context, ℝ) ⊢ ℝ≥0)
    (targetDensPure : Pure targetDensity) (momDensPure : Pure momentumDensity)
    (targetRepresents : ∀ parameter,
      targetMeaning.kernel (encode parameter) =
      MCMC.HMC.realVolume.measure.withDensity (fun x =>
        ENNReal.finite (targetDensity.eval base targetDensPure (x, encode parameter))))
    (momentumRepresents : ∀ parameter,
      momentumInterp.kernel (encode parameter) =
      MCMC.HMC.realVolume.measure.withDensity (fun p =>
        ENNReal.finite (momentumDensity.eval base momDensPure (p, encode parameter)))) :
    ChurchCoupledInvariantAnswer source environment (.real .all) encode measurable target where
  exhibit := coupledInvolutiveStep (refreshCoupledCode momentum)
    (MCMC.HMC.realTrajectoryCode stepSize force count)
    (hmcJointDensityVal targetDensity momentumDensity)
  holds := by
    let pairType := FirstOrder.product (.real .all) (.real .all)
    let pairEnv := FirstOrderContext.cons pairType environment
    let extEnv := FirstOrderContext.cons (.real .all) pairEnv
    have weakInterp : FirstOrderInterpretation pairEnv (.real .all)
        (momentum.weaken (.product (.real .all) (.real .all))) :=
      momentumInterp.rename (Renaming.weaken (.product (.real .all) (.real .all))) pairEnv
    have diagPure : Pure (Val.pair (.var .head) (.var .head) :
        Val (.real .all :: .product (.real .all) (.real .all) :: context)
          (.product (.real .all) (.real .all))) := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, Ty.total]
    have retInterp : FirstOrderInterpretation extEnv pairType
        (Phrase.ret (Val.pair (.var .head) (.var .head))) :=
      FirstOrderInterpretation.ret diagPure
    have momCoupledInterp : FirstOrderInterpretation pairEnv pairType (refreshCoupledCode momentum) :=
      weakInterp.bind retInterp
    have momSecEq : ∀ parameter pair,
        sectionAt momCoupledInterp.kernel (encode parameter) pair =
          (momentumInterp.kernel (encode parameter)).map
            (diagMap (FirstOrder.real .all).space) (diagMap_measurable (FirstOrder.real .all).space) := by
      intro parameter pair
      rw [sectionAt_apply]
      have diagEq : (fun z => (Val.pair (.var .head) (.var .head) :
          Val (.real .all :: .product (.real .all) (.real .all) :: context)
            (.product (.real .all) (.real .all))).eval
          base diagPure (z, (pair, encode parameter))) = diagMap (FirstOrder.real .all).space := by
        funext z
        simp only [Val.pair, phrase_eval, Var.get, diagMap]
      have diagMeas : MeasurableMap (FirstOrder.real .all).space pairType.space
          (fun z => (Val.pair (.var .head) (.var .head) :
            Val (.real .all :: .product (.real .all) (.real .all) :: context)
              (.product (.real .all) (.real .all))).eval
            base diagPure (z, (pair, encode parameter))) := by
        rw [diagEq]
        exact diagMap_measurable (FirstOrder.real .all).space
      erw [FirstOrderInterpretation.kernel_bind_ret (.real .all) diagPure momCoupledInterp retInterp
          (pair, encode parameter) diagMeas]
      rw [FirstOrderInterpretation.kernel_rename_apply (momCoupledInterp.source (a := .real .all)) momentumInterp,
        Renaming.eval_weaken]
      exact map_eq_of_fun_eq _ diagMeas (diagMap_measurable (FirstOrder.real .all).space) diagEq
    exact (coupledHMCWith (source := source) (measurable := measurable)
      targetMeaning (refreshCoupledCode momentum) momCoupledInterp
      (fun parameter => Kernel.const (FirstOrder.real .all).space (momentumInterp.kernel (encode parameter)))
      (fun parameter _ => momentumInterp.kernel_isProbability (encode parameter))
      (fun parameter pair => by
        rw [momSecEq parameter pair]
        exact (IsMeasureCoupling.diag (momentumInterp.kernel (encode parameter))).first)
      (fun parameter pair => by
        rw [momSecEq parameter pair]
        exact (IsMeasureCoupling.diag (momentumInterp.kernel (encode parameter))).second)
      (fun parameter point => by
        rw [momSecEq parameter (point, point), (IsMeasureCoupling.diag _).first])
      stepSize count force stepPure forcePure targetDensity momentumDensity
      targetDensPure momDensPure targetRepresents (fun parameter _ => momentumRepresents parameter)).holds

end InvolutiveAndMH

section ExecutableLLag

/-- Pure constant list of `count` unit elements (`List.replicate count ()`) for
bounded total `Code.foldM` iteration in `.prob` λCh code. -/
def unitList : Nat → Val context (.list .unit)
  | 0 => ch% []
  | count + 1 => ch% () :: unitList count

@[trust_claim] theorem unitList_pure : ∀ count : Nat, Pure (unitList (context := context) count)
  | 0 => Ch.Surface.Derived.List.nilValue_pure rfl
  | count + 1 => Ch.Surface.Derived.List.consValue_pure rfl (unitList_pure count)

@[trust_claim] theorem unitList_decode (count : Nat) (input : Env base context) :
    Ch.Surface.Derived.ListLaw.denoteDecode base .unit
      ((unitList count).eval base (unitList_pure count) input) =
      List.replicate count () := by
  induction count with
  | zero =>
      have hNil := Ch.Surface.Derived.ListLaw.eval_nilValue base
        (Ch.Surface.Derived.List.nilValue_pure (element := .unit) rfl) input
      change Ch.Surface.Derived.ListLaw.denoteDecode base .unit
        ((Ch.Surface.Derived.List.nilValue (context := context) (element := .unit)).eval base
          (Ch.Surface.Derived.List.nilValue_pure (element := .unit) rfl) input) = []
      rw [hNil, Ch.Surface.Derived.ListLaw.denoteDecode_encode]
  | succ count ih =>
      dsimp only [unitList]
      have hCons := Ch.Surface.Derived.ListLaw.eval_consValue base (pure := unitList_pure (count + 1)) input
      rw [hCons, Ch.Surface.Derived.ListLaw.denoteDecode_encode, ih]
      rfl

/-- Iterates a `.prob` transition `step` exactly `count` times via bounded
`Code.foldM` over `unitList count`. -/
def iterateStepCode {ty : Ty} (count : Nat) (step : (context, ty) ⊢ Prob ty) :
    (context, ty) ⊢ Prob ty :=
  let advance : (context, ty, ty, Unit) ⊢ Prob ty := ch% start, state, tick ⊢ step state
  let steps := (unitList (context := context) count).weaken ty
  ch% start ⊢ Code.foldM (pure start) advance steps

private theorem foldList_replicate_eq_iterate {β : Type} {sp : Space β}
    (step : Kernel sp sp) (count : Nat) :
    Kernel.foldList (fun _ : Unit => step) (List.replicate count ()) =
      Kernel.iterate step count := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change step.comp (Kernel.foldList (fun _ : Unit => step) (List.replicate count ())) =
        Kernel.iterate step (count + 1)
      rw [ih, Kernel.iterate_succ]

/-- `iterateStepCode count step` realizes `Kernel.iterate` of `step`'s section. -/
@[trust_claim] theorem iterateStep_delivers {ty : Ty} {tyType : FirstOrder ty}
    (count : Nat) {step : (context, ty) ⊢ Prob ty}
    (stepInterp : FirstOrderInterpretation (FirstOrderContext.cons tyType environment) tyType step) :
    ∃ interp : FirstOrderInterpretation (FirstOrderContext.cons tyType environment) tyType
        (iterateStepCode count step),
      ∀ input : Env base context,
        sectionAt interp.kernel input = Kernel.iterate (sectionAt stepInterp.kernel input) count := by
  let stateEnv := FirstOrderContext.cons tyType environment
  let loopEnv := FirstOrderContext.cons .unit (FirstOrderContext.cons tyType stateEnv)
  have initInterp : FirstOrderInterpretation stateEnv tyType (Phrase.ret (.var .head)) :=
    ⟨Ch.Meaning.Safe.ret (Ch.Meaning.Safe.var _)⟩
  have stepPlaced : FirstOrderInterpretation loopEnv tyType
      (step.rename (Renaming.skip .unit (Renaming.lift (Renaming.weaken ty)))) :=
    stepInterp.rename _ loopEnv
  have listWeakPure : Pure ((unitList (context := context) count).weaken ty) :=
    ((unitList count).admitted_rename (Renaming.weaken ty)).trans (unitList_pure count)
  have listWeakSafe : Ch.Meaning.Safe ((unitList (context := context) count).weaken ty) Set.univ :=
    Ch.Meaning.Safe.of_pure listWeakPure _
  have wholeInterp : FirstOrderInterpretation stateEnv tyType (iterateStepCode count step) :=
    ⟨Ch.Meaning.Fold.Rule.Fold.foldM_safe initInterp.safe stepPlaced.safe listWeakSafe⟩
  refine ⟨wholeInterp, fun input => ?_⟩
  apply Kernel.ext
  intro x
  rw [sectionAt_apply]
  erw [FirstOrderInterpretation.kernel_foldM wholeInterp initInterp stepPlaced listWeakPure listWeakSafe (x, input)]
  have headPure : Pure (Val.var .head : Val (ty :: context) ty) := tyType.total
  have initEval : initInterp.kernel (x, input) = Measure.dirac tyType.space x := by
    rw [FirstOrderInterpretation.kernel_ret_eval headPure initInterp (x, input)]
    simp only [phrase_eval, Var.get]
  have listEval : ((unitList (context := context) count).weaken ty).eval base listWeakPure (x, input) =
      (unitList count).eval base (unitList_pure count) input :=
    Phrase.weaken_eval (unitList_pure count) listWeakPure x input
  have stepEq : stepPlaced.stepKernelAt (x, input) = fun _ => sectionAt stepInterp.kernel input := by
    funext _
    apply Kernel.ext
    intro held
    change stepPlaced.kernel ((), (held, (x, input))) = stepInterp.kernel (held, input)
    rw [FirstOrderInterpretation.kernel_rename_apply stepPlaced stepInterp,
      Renaming.eval_skip, Renaming.eval_lift, Renaming.eval_weaken]
  rw [initEval, listEval, unitList_decode, stepEq, Measure.dirac_bind]
  exact congrArg (fun k => k x) (foldList_replicate_eq_iterate (sectionAt stepInterp.kernel input) count)

abbrev WindowState (ty : Ty) : Ty := ty% {chains : ty × ty, disagreements : ℝ≥0}

/-- One checkpoint window step of the executable bounded-horizon Biswas–Jacob–Vanetti
`L`-lag estimator: adds `1` to the nonnegative accumulator when `neTest x y` holds,
then advances `(x, y)` by `lag` coupled steps. -/
def lLagWindowStepCode (lag : Nat)
    (coupledStep : (context, current × current) ⊢ Prob (current × current))
    (neTest : (context, current × current) ⊢ Bool) :
    (context, WindowState current, WindowState current, Unit) ⊢ Prob (WindowState current) :=
  let advance := iterateStepCode lag coupledStep
  ch% initial, state, window ⊢ do
    let chains ← pure state.chains
    let count ← pure (state.disagreements + (if neTest chains then 1 else 0) : ℝ≥0)
    let advanced ← advance chains
    return (advanced, count)

/-- Total `.prob` λCh program for one finite-horizon Biswas–Jacob–Vanetti
`L`-lag upper-bound replicate:
1. Draws `x₀ ← initial`, `y₀ ← initial`.
2. Advances `x₀` by `lag` steps of `singleStep` (`X_L`).
3. Advances `(X_L, Y_0)` by `burn` steps of `coupledStep` (`(X_{t+L}, Y_t)`).
4. Runs `windows` bounded `Code.foldM` checkpoints, adding `1` to `acc`
   whenever `neTest` reports disagreement and advancing `lag` coupled steps.
5. Returns `acc : ℝ≥0` (bounded in `[0, windows]`, zero unbounded loops). -/
def lLagSingleRun (initial : context ⊢ Prob current)
    (singleStep : (context, current) ⊢ Prob current)
    (coupledStep : (context, current × current) ⊢ Prob (current × current))
    (neTest : (context, current × current) ⊢ Bool)
    (burn lag windows : Nat) : context ⊢ Prob ℝ≥0 :=
  let advance := iterateStepCode lag singleStep
  let warmUp := iterateStepCode burn coupledStep
  let windowStep := lLagWindowStepCode lag coupledStep neTest
  let ticks := (unitList (context := context) windows).weaken (WindowState current)
  let run : (context, WindowState current) ⊢ Prob (WindowState current) :=
    ch% start ⊢ Code.foldM (pure start) windowStep ticks
  ch% do
    let left ← initial
    let right ← initial
    let ahead ← advance left
    let pair ← pure (ahead, right)
    let warmed ← warmUp pair
    let start ← pure ({chains := warmed, disagreements := 0} : WindowState current)
    let result ← run start
    return result.disagreements

/-- `replicates` independent runs of `lLagSingleRun` via `vmap`
(`MonteCarlo.monteCarloDraws`), returning a vector `ℝ≥0^[replicates]`. -/
def lLagReplicates (replicates : Nat)
    (initial : context ⊢ Prob current)
    (singleStep : (context, current) ⊢ Prob current)
    (coupledStep : (context, current × current) ⊢ Prob (current × current))
    (neTest : (context, current × current) ⊢ Bool)
    (burn lag windows : Nat) : context ⊢ Prob (ℝ≥0^[replicates]) :=
  monteCarloDraws replicates (lLagSingleRun initial singleStep coupledStep neTest burn lag windows)

/-- Empirical mean of `replicates` independent `lLagSingleRun` draws as pure
Church code (`MonteCarlo.monteCarloEstimate`). -/
def lLagEstimateVal (replicates : Nat) : (context, ℝ≥0^[replicates]) ⊢ ℝ :=
  monteCarloEstimate replicates (ch% count ⊢ toReal count)

open Classical in
private theorem lLagWindowStep_expectation {currentType : FirstOrder current}
    {coupledStep : (context, current × current) ⊢ Prob (current × current)}
    (coupledInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product currentType currentType) coupledStep)
    {neTest : (context, current × current) ⊢ Bool} (nePure : Pure neTest)
    (neCorrect : ∀ (input : Env base context) (pair : current.denote base × current.denote base),
      neTest.eval base nePure (pair, input) = true ↔ pair.1 ≠ pair.2)
    (lag windows : Nat) (input : Env base context) :
    let pairType := FirstOrder.product currentType currentType
    let stateType := FirstOrder.product pairType (.real .nonneg)
    let stateEnv := FirstOrderContext.cons stateType environment
    let loopEnv := FirstOrderContext.cons .unit (FirstOrderContext.cons stateType stateEnv)
    ∃ loopStepInterp : FirstOrderInterpretation loopEnv stateType
        (lLagWindowStepCode lag coupledStep neTest),
      ∀ (state : (current.denote base × current.denote base) × NNReal)
        (_ : (Space.product currentType.space currentType.space).Measurable
          (offDiagonal (α := current.denote base))),
        let K := sectionAt coupledInterp.kernel input
        lintegral
            (Kernel.foldList (loopStepInterp.stepKernelAt (state, input)) (List.replicate windows ()) state)
            (fun final => ENNReal.finite final.2) =
          ENNReal.add (ENNReal.finite state.2)
            (ENNReal.partialSum (fun k =>
              ((Measure.dirac pairType.space state.1).bind (Kernel.iterate K (k * lag))) offDiagonal)
              windows) := by
  let pairType := FirstOrder.product currentType currentType
  let stateType := FirstOrder.product pairType (.real .nonneg)
  let stateEnv := FirstOrderContext.cons stateType environment
  let loopEnv := FirstOrderContext.cons .unit (FirstOrderContext.cons stateType stateEnv)
  obtain ⟨iterLagInterp, iterLagSpec⟩ := iterateStep_delivers (environment := environment) lag coupledInterp
  have pairVarPure : Pure (Val.fst (.var (.tail .head)) :
      Val (.unit :: .product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) :: context) (.product current current)) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  let stTy : Ty := .product (.product current current) (.real .nonneg)
  have accWeakPure : Pure ((Val.snd (.var (.tail .head)) :
      Val (.unit :: stTy :: stTy :: context) (.real .nonneg)).weaken (.product current current)) :=
    ((Val.snd (.var (.tail .head))).admitted_rename _).trans (by
      change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total])
  have neRenPure : Pure (neTest.rename (Renaming.lift (Renaming.skip .unit (Renaming.skip stTy (Renaming.weaken stTy))))) :=
    (neTest.admitted_rename _).trans nePure
  have incPure : Pure (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
      ((Val.snd (.var (.tail .head))).weaken (.product current current))
      (Val.ite (neTest.rename (Renaming.lift (Renaming.skip .unit (Renaming.skip stTy (Renaming.weaken stTy)))))
        (Val.rat .nonneg ⟨1, by decide +kernel⟩) (Val.rat .nonneg ⟨0, by decide +kernel⟩)) :
      Val (.product current current :: .unit :: .product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) :: context) (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, show Phrase.admitted _ = true from accWeakPure,
      show Phrase.admitted _ = true from neRenPure]
  have retPairPure : Pure (Val.pair (.var .head) (.var (.tail .head)) :
      Val (.product current current :: .real .nonneg :: .product current current :: .unit ::
        .product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) :: context)
        (.product (.product current current) (.real .nonneg))) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  let env1 := FirstOrderContext.cons pairType loopEnv
  let env2 := FirstOrderContext.cons (.real .nonneg) env1
  let env3 := FirstOrderContext.cons pairType env2
  have advInterp : FirstOrderInterpretation env2 pairType
      ((iterateStepCode lag coupledStep).rename (Renaming.skip (.real .nonneg)
        (Renaming.lift (Renaming.skip .unit (Renaming.skip _ (Renaming.weaken _)))))) :=
    iterLagInterp.rename _ env2
  have retInterp : FirstOrderInterpretation env3 stateType
      (Phrase.ret (Val.pair (.var .head) (.var (.tail .head)))) :=
    FirstOrderInterpretation.ret retPairPure
  have inner2 : FirstOrderInterpretation env2 stateType
      (Phrase.bind ((iterateStepCode lag coupledStep).rename _) (Phrase.ret (Val.pair (.var .head) (.var (.tail .head))))) :=
    advInterp.bind retInterp
  have inner1 : FirstOrderInterpretation env1 stateType
      (Phrase.bind (Phrase.ret _) _) :=
    (FirstOrderInterpretation.ret (o := .real .nonneg) incPure).bind inner2
  have loopStepInterp : FirstOrderInterpretation loopEnv stateType
      (lLagWindowStepCode lag coupledStep neTest) :=
    (FirstOrderInterpretation.ret (o := pairType) pairVarPure).bind inner1
  refine ⟨loopStepInterp, ?_⟩
  intro state offMeas
  let K := sectionAt coupledInterp.kernel input
  have hK : ∀ p, Measure.IsProbability (K p) := fun p => coupledInterp.kernel_isProbability (p, input)
  have oneStepEval : ∀ (orig held : (current.denote base × current.denote base) × NNReal)
      (f : (current.denote base × current.denote base) × NNReal → ENNReal)
      (fMeas : ENNRealMeasurable stateType.space f),
      lintegral (loopStepInterp.stepKernelAt (orig, input) () held) f =
        lintegral (Kernel.iterate K lag held.1) (fun nextPair =>
          f (nextPair, NNReal.add held.2 (if held.1.1 ≠ held.1.2 then NNReal.one else NNReal.zero))) := by
    intro orig held f fMeas
    change lintegral (loopStepInterp.kernel ((), (held, (orig, input)))) f = _
    erw [FirstOrderInterpretation.kernel_ret_bind pairType
        pairVarPure loopStepInterp inner1 ((), (held, (orig, input)))]
    erw [FirstOrderInterpretation.kernel_ret_bind (.real .nonneg)
        incPure inner1 inner2 _]
    have pairVal : (Val.fst (.var (.tail .head)) :
        Val _ (.product current current)).eval base pairVarPure ((), (held, (orig, input))) = held.1 := by
      simp only [Val.fst, phrase_eval, Var.get]
    let accNext : NNReal := NNReal.add held.2 (if held.1.1 ≠ held.1.2 then NNReal.one else NNReal.zero)
    have incValEq : (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
        ((Val.snd (.var (.tail .head))).weaken (.product current current))
        (Val.ite (neTest.rename (Renaming.lift (Renaming.skip .unit (Renaming.skip _ (Renaming.weaken _)))))
          (Val.rat .nonneg ⟨1, by decide +kernel⟩) (Val.rat .nonneg ⟨0, by decide +kernel⟩))).eval base incPure
        (held.1, ((), (held, (orig, input)))) = accNext := by
      have hNeEval : (neTest.rename _).eval base neRenPure (held.1, ((), (held, (orig, input)))) =
          neTest.eval base nePure (held.1, input) := by
        rw [congrFun (Phrase.eval_rename base neTest _ neRenPure) (held.1, ((), (held, (orig, input))))]
        simp only [Core.JDen.comap, Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_weaken]
      have hSndWeak : ((Val.snd (.var (.tail .head)) :
          Val (.unit :: .product (.product current current) (.real .nonneg) ::
            .product (.product current current) (.real .nonneg) :: context) (.real .nonneg)).weaken
            (.product current current)).eval base accWeakPure
          (held.1, ((), (held, (orig, input)))) = held.2 := by
        rw [Phrase.weaken_eval (by change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total])
          accWeakPure held.1 ((), (held, (orig, input)))]
        simp only [Val.snd, phrase_eval, Var.get]
      simp only [Val.ite, Val.rat, phrase_eval, LiteralForm.denote, accNext]
      rw [hNeEval, hSndWeak]
      by_cases hNe : held.1.1 ≠ held.1.2
      · have hTrue : neTest.eval base nePure (held.1, input) = true := (neCorrect input held.1).mpr hNe
        rw [hTrue, ite_eq_left hNe]
        exact congrArg (NNReal.add held.2) (NNReal.ext Dedekind.ofRat_one)
      · have hFalse : neTest.eval base nePure (held.1, input) = false := by
          cases hb : neTest.eval base nePure (held.1, input) with
          | false => rfl
          | true => exact False.elim (hNe ((neCorrect input held.1).mp hb))
        rw [hFalse, ite_eq_right hNe]
        exact congrArg (NNReal.add held.2) (NNReal.ext Dedekind.ofRat_zero)
    have mapEq : (fun nextPair => (Val.pair (.var .head) (.var (.tail .head))).eval base retPairPure
        (nextPair, (accNext, (held.1, ((), (held, (orig, input))))))) =
        fun nextPair => (nextPair, accNext) := by
      funext nextPair
      simp only [Val.pair, phrase_eval, Var.get]
    have mapMeas : MeasurableMap pairType.space stateType.space
        (fun nextPair => (Val.pair (.var .head) (.var (.tail .head))).eval base retPairPure
          (nextPair, (accNext, (held.1, ((), (held, (orig, input))))))) := by
      rw [mapEq]
      exact Space.pair_measurable (MeasurableMap.identity pairType.space) (MeasurableMap.constant _ _ accNext)
    rw [pairVal, incValEq,
      FirstOrderInterpretation.kernel_bind_ret pairType retPairPure inner2 retInterp _ mapMeas,
      FirstOrderInterpretation.kernel_rename_apply (inner2.source (a := pairType)) iterLagInterp,
      Renaming.eval_skip, Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_skip, Renaming.eval_weaken]
    have iterEq : iterLagInterp.kernel (held.1, input) = Kernel.iterate K lag held.1 := by
      have h := congrArg (fun k => k held.1) (iterLagSpec input)
      rw [sectionAt_apply] at h
      exact h
    rw [iterEq, lintegral_map _ _ mapMeas fMeas]
    apply lintegral_congr
    intro nextPair
    exact congrArg f (congrFun mapEq nextPair)
  have gen : ∀ (n : Nat) (st : (current.denote base × current.denote base) × NNReal),
      lintegral (Kernel.foldList (loopStepInterp.stepKernelAt (state, input)) (List.replicate n ()) st)
        (fun final => ENNReal.finite final.2) =
      ENNReal.add (ENNReal.finite st.2)
        (ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space st.1).bind (Kernel.iterate K (k * lag))) offDiagonal) n) := by
    intro n
    induction n with
    | zero =>
        intro st
        rw [List.replicate, Kernel.foldList_nil, Kernel.deterministic_apply]
        erw [lintegral_dirac _ _ (ENNRealMeasurable.comp
            (ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable)
            (Space.second_measurable _ _))]
        rw [ENNReal.partialSum, ENNReal.add_zero]
    | succ m ih =>
        intro st
        have accMeas : ENNRealMeasurable stateType.space (fun final : _ × NNReal => ENNReal.finite final.2) :=
          ENNRealMeasurable.comp
            (ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable)
            (Space.second_measurable _ _)
        rw [List.replicate, Kernel.foldList_cons, Kernel.comp_apply]
        erw [Measure.lintegral_bind _ _ accMeas]
        rw [oneStepEval state st _ ((Kernel.foldList _ _).lintegral_measurable accMeas)]
        erw [lintegral_congr (Kernel.iterate K lag st.1) (fun nextPair =>
          ih (nextPair, NNReal.add st.2 (if st.1.1 ≠ st.1.2 then NNReal.one else NNReal.zero)))]
        have tailMeas : ∀ r : Nat, ENNRealMeasurable pairType.space
            (fun nextPair => ENNReal.partialSum (fun k =>
              ((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (k * lag))) offDiagonal) r) := by
          intro r
          induction r with
          | zero => exact ENNRealMeasurable.constant pairType.space ENNReal.zero
          | succ r rih =>
              refine ENNRealMeasurable.add rih ?_
              have eqIter : (fun nextPair =>
                  ((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (r * lag))) offDiagonal) =
                  fun nextPair => Kernel.iterate K (r * lag) nextPair offDiagonal := by
                funext np; rw [Measure.dirac_bind]
              rw [eqIter]
              exact (Kernel.iterate K (r * lag)).measurable offMeas
        dsimp only
        rw [lintegral_add _ (ENNRealMeasurable.constant _ _) (tailMeas m),
          lintegral_const, (Kernel.iterate_isProbability K hK lag st.1).univ_eq_one, ENNReal.mul_one]
        have lintegralPart : ∀ r : Nat,
            lintegral (Kernel.iterate K lag st.1) (fun nextPair =>
              ENNReal.partialSum (fun k =>
                ((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (k * lag))) offDiagonal) r) =
            ENNReal.partialSum (fun k =>
              ((Measure.dirac pairType.space st.1).bind (Kernel.iterate K ((k + 1) * lag))) offDiagonal) r := by
          intro r
          induction r with
          | zero => exact lintegral_zero _
          | succ r rih =>
              have stepMeas : ENNRealMeasurable pairType.space
                  (fun nextPair => ((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (r * lag))) offDiagonal) := by
                have eqIter : (fun nextPair =>
                    ((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (r * lag))) offDiagonal) =
                    fun nextPair => Kernel.iterate K (r * lag) nextPair offDiagonal := by
                  funext np; rw [Measure.dirac_bind]
                rw [eqIter]
                exact (Kernel.iterate K (r * lag)).measurable offMeas
              change lintegral (Kernel.iterate K lag st.1) (fun nextPair => ENNReal.add
                  (ENNReal.partialSum (fun k => ((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (k * lag))) offDiagonal) r)
                  (((Measure.dirac pairType.space nextPair).bind (Kernel.iterate K (r * lag))) offDiagonal)) = _
              rw [lintegral_add _ (tailMeas r) stepMeas, rih, ENNReal.partialSum]
              congr 1
              rw [Measure.dirac_bind, Nat.succ_mul, Nat.add_comm (r * lag) lag,
                Kernel.iterate_add, Kernel.comp_apply_measurable _ _ _ offMeas]
              exact lintegral_congr _ fun np => by rw [Measure.dirac_bind]
        rw [lintegralPart m]
        change ENNReal.add
            (ENNReal.add (ENNReal.finite st.2)
              (ENNReal.finite (if st.1.1 ≠ st.1.2 then NNReal.one else NNReal.zero)))
            (ENNReal.partialSum (fun k =>
              ((Measure.dirac pairType.space st.1).bind (Kernel.iterate K ((k + 1) * lag))) offDiagonal) m) = _
        rw [ENNReal.add_assoc]
        congr 1
        have indEq : ENNReal.finite (if st.1.1 ≠ st.1.2 then NNReal.one else NNReal.zero) =
            ((Measure.dirac pairType.space st.1).bind (Kernel.iterate K (0 * lag))) offDiagonal := by
          rw [Nat.zero_mul, Kernel.iterate_zero, Measure.dirac_bind, Kernel.deterministic_apply]
          by_cases hNe : st.1.1 ≠ st.1.2
          · rw [ite_eq_left hNe]
            erw [Measure.dirac_apply_of_mem _ _ offMeas hNe]
            rfl
          · rw [ite_eq_right hNe]
            erw [Measure.dirac_apply_of_not_mem _ _ offMeas hNe]
            rfl
        rw [indEq]
        have shiftSum : ∀ (f : Nat → ENNReal) (r : Nat),
            ENNReal.add (f 0) (ENNReal.partialSum (fun k => f (k + 1)) r) =
              ENNReal.partialSum f (r + 1) := by
          intro f r
          induction r with
          | zero =>
              rw [ENNReal.partialSum, ENNReal.partialSum, ENNReal.partialSum,
                ENNReal.add_zero, ENNReal.zero_add]
          | succ r rih =>
              rw [ENNReal.partialSum, ← ENNReal.add_assoc, rih]
              rfl
        exact shiftSum (fun k => ((Measure.dirac pairType.space st.1).bind (Kernel.iterate K (k * lag))) offDiagonal) m
  exact gen windows state

/-- Exact expectation identity for `lLagSingleRun`: the Lebesgue integral of
the returned nonnegative counter equals the `windows`-term Biswas–Jacob–Vanetti
sum `∑_{k < windows} P(X_{burn + (k+1)*lag} ≠ Y_{burn + k*lag})` under the
independent `L`-lag initialization. -/
@[trust_claim] theorem lLagSingleRun_expectation_eq {currentType : FirstOrder current}
    {initial : context ⊢ Prob current}
    (initialInterp : FirstOrderInterpretation environment currentType initial)
    {singleStep : (context, current) ⊢ Prob current}
    (singleInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment) currentType singleStep)
    {coupledStep : (context, current × current) ⊢ Prob (current × current)}
    (coupledInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product currentType currentType) coupledStep)
    {neTest : (context, current × current) ⊢ Bool} (nePure : Pure neTest)
    (neCorrect : ∀ (input : Env base context) (pair : current.denote base × current.denote base),
      neTest.eval base nePure (pair, input) = true ↔ pair.1 ≠ pair.2)
    (burn lag windows : Nat)
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (offDiagonal (α := current.denote base))) :
    ∃ runInterp : FirstOrderInterpretation environment (.real .nonneg)
        (lLagSingleRun initial singleStep coupledStep neTest burn lag windows),
      ∀ input : Env base context,
        let μ₀ : Giry.Law currentType.space :=
          ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
        let P := sectionAt singleInterp.kernel input
        let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
        let K := sectionAt coupledInterp.kernel input
        lintegral (runInterp.kernel input) (fun w => ENNReal.finite w) =
          ENNReal.partialSum (fun k =>
            ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal)
            windows := by
  let pairType := FirstOrder.product currentType currentType
  let stateType := FirstOrder.product pairType (.real .nonneg)
  obtain ⟨singleLagInterp, singleLagSpec⟩ := iterateStep_delivers (environment := environment) lag singleInterp
  obtain ⟨burnCoupledInterp, burnCoupledSpec⟩ := iterateStep_delivers (environment := environment) burn coupledInterp
  have dummyInput : ∀ input : Env base context,
      ∃ loopStepInterp : FirstOrderInterpretation
          (FirstOrderContext.cons .unit (FirstOrderContext.cons stateType (FirstOrderContext.cons stateType environment)))
          stateType (lLagWindowStepCode lag coupledStep neTest),
        ∀ state, lintegral
          (Kernel.foldList (loopStepInterp.stepKernelAt (state, input)) (List.replicate windows ()) state)
          (fun final => ENNReal.finite final.2) =
          ENNReal.add (ENNReal.finite state.2)
            (ENNReal.partialSum (fun k =>
              ((Measure.dirac pairType.space state.1).bind
                (Kernel.iterate (sectionAt coupledInterp.kernel input) (k * lag))) offDiagonal)
              windows) := by
    intro input
    obtain ⟨li, hli⟩ := lLagWindowStep_expectation (environment := environment) coupledInterp nePure neCorrect lag windows input
    exact ⟨li, fun st => hli st offMeas⟩
  let loopEnv := FirstOrderContext.cons .unit
    (FirstOrderContext.cons stateType (FirstOrderContext.cons stateType environment))
  have pairVarPure : Pure (Val.fst (.var (.tail .head)) :
      Val (.unit :: .product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) :: context) (.product current current)) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  let stTy : Ty := .product (.product current current) (.real .nonneg)
  have accWeakPure : Pure ((Val.snd (.var (.tail .head)) :
      Val (.unit :: stTy :: stTy :: context) (.real .nonneg)).weaken (.product current current)) :=
    ((Val.snd (.var (.tail .head))).admitted_rename _).trans (by
      change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total])
  have neRenPure : Pure (neTest.rename (Renaming.lift (Renaming.skip .unit (Renaming.skip stTy (Renaming.weaken stTy))))) :=
    (neTest.admitted_rename _).trans nePure
  have incPure : Pure (Phrase.binary (.add (d := .nonneg) (e := .nonneg) rfl)
      ((Val.snd (.var (.tail .head))).weaken (.product current current))
      (Val.ite (neTest.rename (Renaming.lift (Renaming.skip .unit (Renaming.skip stTy (Renaming.weaken stTy)))))
        (Val.rat .nonneg ⟨1, by decide +kernel⟩) (Val.rat .nonneg ⟨0, by decide +kernel⟩)) :
      Val (.product current current :: .unit :: .product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) :: context) (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, show Phrase.admitted _ = true from accWeakPure,
      show Phrase.admitted _ = true from neRenPure]
  have retPairPure : Pure (Val.pair (.var .head) (.var (.tail .head)) :
      Val (.product current current :: .real .nonneg :: .product current current :: .unit ::
        .product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) :: context)
        (.product (.product current current) (.real .nonneg))) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  obtain ⟨iterLagCoup, _⟩ := iterateStep_delivers (environment := environment) lag coupledInterp
  have loopStepInterp : FirstOrderInterpretation loopEnv stateType
      (lLagWindowStepCode lag coupledStep neTest) :=
    (FirstOrderInterpretation.ret (o := pairType) pairVarPure).bind
      ((FirstOrderInterpretation.ret (o := .real .nonneg) incPure).bind
        ((iterLagCoup.rename _ _).bind (FirstOrderInterpretation.ret (o := stateType) retPairPure)))
  have listWeakPure : Pure ((unitList (context := context) windows).weaken
      (.product (.product current current) (.real .nonneg))) :=
    ((unitList windows).admitted_rename _).trans (unitList_pure windows)
  have loopInterp : FirstOrderInterpretation (FirstOrderContext.cons stateType environment) stateType
      (Code.foldM (Phrase.ret (.var .head)) (lLagWindowStepCode lag coupledStep neTest)
        ((unitList windows).weaken _)) :=
    ⟨Ch.Meaning.Fold.Rule.Fold.foldM_safe
      (Ch.Meaning.Safe.ret (Ch.Meaning.Safe.var _)) loopStepInterp.safe
      (Ch.Meaning.Safe.of_pure listWeakPure _)⟩
  have sndPure : Pure (Val.snd (.var .head) :
      Val (.product (.product current current) (.real .nonneg) ::
        .product (.product current current) (.real .nonneg) ::
        .product current current :: .product current current :: current :: current :: current :: context)
        (.real .nonneg)) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  have zeroStatePure : Pure (Val.pair (.var .head) (Val.rat .nonneg ⟨0, by decide +kernel⟩) :
      Val (.product current current :: .product current current :: current :: current :: current :: context)
        (.product (.product current current) (.real .nonneg))) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, currentType.total]
  have xyPairPure : Pure (Val.pair (.var .head) (.var (.tail .head)) :
      Val (current :: current :: current :: context) (.product current current)) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, currentType.total]
  let e1 := FirstOrderContext.cons currentType environment
  let e2 := FirstOrderContext.cons currentType e1
  let e3 := FirstOrderContext.cons currentType e2
  let e4 := FirstOrderContext.cons pairType e3
  let e5 := FirstOrderContext.cons pairType e4
  let e6 := FirstOrderContext.cons stateType e5
  let e7 := FirstOrderContext.cons stateType e6
  have i7 : FirstOrderInterpretation e7 (.real .nonneg) (Phrase.ret (Val.snd (.var .head))) :=
    FirstOrderInterpretation.ret sndPure
  have i6 : FirstOrderInterpretation e6 (.real .nonneg)
      (Phrase.bind ((Code.foldM (Phrase.ret (.var .head)) (lLagWindowStepCode lag coupledStep neTest)
        ((unitList windows).weaken _)).rename (Renaming.lift (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _)))))))
        (Phrase.ret (Val.snd (.var .head)))) :=
    (loopInterp.rename _ e6).bind i7
  have i5 : FirstOrderInterpretation e5 (.real .nonneg)
      (Phrase.bind (Phrase.ret (Val.pair (.var .head) (Val.rat .nonneg ⟨0, by decide +kernel⟩))) _) :=
    (FirstOrderInterpretation.ret (o := stateType) zeroStatePure).bind i6
  have i4 : FirstOrderInterpretation e4 (.real .nonneg)
      (Phrase.bind ((iterateStepCode burn coupledStep).rename (Renaming.lift (Renaming.skip current (Renaming.skip current (Renaming.weaken current))))) _) :=
    (burnCoupledInterp.rename _ e4).bind i5
  have i3 : FirstOrderInterpretation e3 (.real .nonneg)
      (Phrase.bind (Phrase.ret (Val.pair (.var .head) (.var (.tail .head)))) _) :=
    (FirstOrderInterpretation.ret (o := pairType) xyPairPure).bind i4
  have i2 : FirstOrderInterpretation e2 (.real .nonneg)
      (Phrase.bind ((iterateStepCode lag singleStep).weaken current) _) :=
    (singleLagInterp.rename (Renaming.weaken current) e2).bind i3
  have i1 : FirstOrderInterpretation e1 (.real .nonneg)
      (Phrase.bind (initial.weaken current) _) :=
    (initialInterp.rename _ e1).bind i2
  have runInterp : FirstOrderInterpretation environment (.real .nonneg)
      (lLagSingleRun initial singleStep coupledStep neTest burn lag windows) :=
    initialInterp.bind i1
  refine ⟨runInterp, fun input => ?_⟩
  let μ₀ : Giry.Law currentType.space :=
    ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
  let P := sectionAt singleInterp.kernel input
  let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
  let K := sectionAt coupledInterp.kernel input
  have nnMeas : ENNRealMeasurable (.real .nonneg : FirstOrder (.real .nonneg)).space
      (fun w : NNReal => ENNReal.finite w) :=
    ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable
  have stateAccMeas : ENNRealMeasurable stateType.space (fun st : _ × NNReal => ENNReal.finite st.2) :=
    ENNRealMeasurable.comp nnMeas (Space.second_measurable _ _)
  have evalFromPair : ∀ (x₀ y₀ xL pairB : current.denote base) (pB : current.denote base × current.denote base),
      lintegral (i5.kernel (pB, ((xL, y₀), (xL, (y₀, (x₀, input)))))) (fun w => ENNReal.finite w) =
        ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space pB).bind (Kernel.iterate K (k * lag))) offDiagonal) windows := by
    intro x₀ y₀ xL _ pB
    rw [FirstOrderInterpretation.kernel_ret_bind stateType
        zeroStatePure i5 i6 _]
    have zEval : (Val.pair (.var .head) (Val.rat .nonneg ⟨0, by decide +kernel⟩)).eval base zeroStatePure
        (pB, ((xL, y₀), (xL, (y₀, (x₀, input))))) = (pB, NNReal.zero) := by
      simp only [Val.pair, Val.rat, phrase_eval, Var.get]
      exact Prod.ext rfl (NNReal.ext Dedekind.ofRat_zero)
    rw [zEval]
    have sndEq : (fun st => (Val.snd (.var .head)).eval base sndPure
        (st, ((pB, NNReal.zero), (pB, ((xL, y₀), (xL, (y₀, (x₀, input)))))))) = Prod.snd := by
      funext st
      simp only [Val.snd, phrase_eval, Var.get]
    have sndMeas : MeasurableMap stateType.space (FirstOrder.real .nonneg).space
        (fun st => (Val.snd (.var .head)).eval base sndPure
          (st, ((pB, NNReal.zero), (pB, ((xL, y₀), (xL, (y₀, (x₀, input)))))))) := by
      rw [sndEq]
      exact Space.second_measurable _ _
    rw [FirstOrderInterpretation.kernel_bind_ret stateType sndPure i6 i7 _ sndMeas,
      FirstOrderInterpretation.kernel_rename_apply (i6.source (a := stateType)) loopInterp,
      Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_skip, Renaming.eval_skip,
      Renaming.eval_skip, Renaming.eval_weaken]
    erw [lintegral_map _ _ sndMeas nnMeas]
    have foldInit : FirstOrderInterpretation (FirstOrderContext.cons stateType environment) stateType
        (Phrase.ret (.var .head)) := ⟨Ch.Meaning.Safe.ret (Ch.Meaning.Safe.var _)⟩
    rw [FirstOrderInterpretation.kernel_foldM loopInterp foldInit loopStepInterp
        listWeakPure (Ch.Meaning.Safe.of_pure listWeakPure _) ((pB, NNReal.zero), input)]
    have headStPure : Pure (Val.var .head : Val (.product (.product current current) (.real .nonneg) :: context)
        (.product (.product current current) (.real .nonneg))) := stateType.total
    have foldInitEval : foldInit.kernel ((pB, NNReal.zero), input) =
        Measure.dirac stateType.space (pB, NNReal.zero) := by
      rw [FirstOrderInterpretation.kernel_ret_eval headStPure foldInit ((pB, NNReal.zero), input)]
      simp only [phrase_eval, Var.get]
    rw [foldInitEval, Measure.dirac_bind]
    have listEval : ((unitList (context := context) windows).weaken _).eval base listWeakPure
        ((pB, NNReal.zero), input) = (unitList windows).eval base (unitList_pure windows) input :=
      Phrase.weaken_eval (unitList_pure windows) listWeakPure (pB, NNReal.zero) input
    rw [listEval, unitList_decode]
    obtain ⟨li, hli⟩ := dummyInput input
    have sameStep : loopStepInterp.stepKernelAt ((pB, NNReal.zero), input) =
        li.stepKernelAt ((pB, NNReal.zero), input) := by
      funext u
      apply Kernel.ext
      intro held
      exact congrArg (fun k => k (u, held, (pB, NNReal.zero), input))
        (FirstOrderInterpretation.kernel_congr loopStepInterp li rfl)
    rw [sameStep]
    have congrF : (fun x => ENNReal.finite ((Val.snd (.var .head)).eval base sndPure
        (x, ((pB, NNReal.zero), (pB, ((xL, y₀), (xL, (y₀, (x₀, input))))))))) =
        fun final => ENNReal.finite final.2 := by
      funext final
      exact congrArg ENNReal.finite (congrFun sndEq final)
    rw [congrF]
    have hRes := hli (pB, NNReal.zero)
    change _ = ENNReal.add ENNReal.zero _ at hRes
    rw [ENNReal.zero_add] at hRes
    exact hRes
  have sumMeasPair : ∀ r : Nat, ENNRealMeasurable pairType.space (fun p =>
      ENNReal.partialSum (fun k => ((Measure.dirac pairType.space p).bind (Kernel.iterate K (k * lag))) offDiagonal) r) := by
    intro r
    induction r with
    | zero => exact ENNRealMeasurable.constant pairType.space ENNReal.zero
    | succ r rih =>
        refine ENNRealMeasurable.add rih ?_
        have eqF : (fun p => ((Measure.dirac pairType.space p).bind (Kernel.iterate K (r * lag))) offDiagonal) =
            fun p => Kernel.iterate K (r * lag) p offDiagonal := by
          funext p; rw [Measure.dirac_bind]
        rw [eqF]
        exact (Kernel.iterate K (r * lag)).measurable offMeas
  have evalFromInitPair : ∀ (x₀ y₀ xL : current.denote base),
      lintegral (i4.kernel ((xL, y₀), (xL, (y₀, (x₀, input))))) (fun w => ENNReal.finite w) =
        ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space (xL, y₀)).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows := by
    intro x₀ y₀ xL
    rw [FirstOrderInterpretation.kernel_bind_apply pairType i4 i5 _]
    erw [Measure.lintegral_bind _ _ nnMeas]
    rw [FirstOrderInterpretation.kernel_rename_apply (i4.source (a := pairType)) burnCoupledInterp,
      Renaming.eval_lift, Renaming.eval_skip, Renaming.eval_skip, Renaming.eval_weaken]
    have burnEq : burnCoupledInterp.kernel ((xL, y₀), input) = Kernel.iterate K burn (xL, y₀) := by
      have h := congrArg (fun k => k (xL, y₀)) (burnCoupledSpec input)
      rw [sectionAt_apply] at h
      exact h
    rw [burnEq]
    simp only [Kernel.precomp_apply]
    have congrBody : ∀ pB, lintegral (i5.kernel (pB, ((xL, y₀), (xL, (y₀, (x₀, input))))))
          (fun w => ENNReal.finite w) =
        ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space pB).bind (Kernel.iterate K (k * lag))) offDiagonal) windows :=
      fun pB => evalFromPair x₀ y₀ xL xL pB
    erw [lintegral_congr (Kernel.iterate K burn (xL, y₀)) congrBody]
    have pushSum : ∀ r : Nat,
        lintegral (Kernel.iterate K burn (xL, y₀)) (fun pB =>
          ENNReal.partialSum (fun k => ((Measure.dirac pairType.space pB).bind (Kernel.iterate K (k * lag))) offDiagonal) r) =
        ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space (xL, y₀)).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r := by
      intro r
      induction r with
      | zero => exact lintegral_zero _
      | succ r rih =>
          have tMeas : ENNRealMeasurable pairType.space (fun pB =>
              ((Measure.dirac pairType.space pB).bind (Kernel.iterate K (r * lag))) offDiagonal) := by
            have eqF : (fun pB => ((Measure.dirac pairType.space pB).bind (Kernel.iterate K (r * lag))) offDiagonal) =
                fun pB => Kernel.iterate K (r * lag) pB offDiagonal := by
              funext p; rw [Measure.dirac_bind]
            rw [eqF]
            exact (Kernel.iterate K (r * lag)).measurable offMeas
          change lintegral (Kernel.iterate K burn (xL, y₀)) (fun pB => ENNReal.add
              (ENNReal.partialSum (fun k => ((Measure.dirac pairType.space pB).bind (Kernel.iterate K (k * lag))) offDiagonal) r)
              (((Measure.dirac pairType.space pB).bind (Kernel.iterate K (r * lag))) offDiagonal)) = _
          rw [lintegral_add _ (sumMeasPair r) tMeas, rih, ENNReal.partialSum]
          congr 1
          rw [Measure.dirac_bind, Kernel.iterate_add, Kernel.comp_apply_measurable _ _ _ offMeas]
          exact lintegral_congr _ fun p => by rw [Measure.dirac_bind]
    exact pushSum windows
  have evalSumProd : ∀ (γ : Measure pairType.space) (r : Nat),
      lintegral γ (fun pair => ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r) =
        ENNReal.partialSum (fun k => (γ.bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r := by
    intro γ r
    induction r with
    | zero => exact lintegral_zero γ
    | succ r rih =>
        have tMeas : ENNRealMeasurable pairType.space (fun pair =>
            ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + r * lag))) offDiagonal) := by
          have eqF : (fun pair => ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + r * lag))) offDiagonal) =
              fun pair => Kernel.iterate K (burn + r * lag) pair offDiagonal := by
            funext p; rw [Measure.dirac_bind]
          rw [eqF]
          exact (Kernel.iterate K (burn + r * lag)).measurable offMeas
        have sMeas : ENNRealMeasurable pairType.space (fun pair =>
            ENNReal.partialSum (fun k => ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r) := by
          clear rih tMeas
          induction r with
          | zero => exact ENNRealMeasurable.constant pairType.space ENNReal.zero
          | succ s sih =>
              refine ENNRealMeasurable.add sih ?_
              have eqF : (fun pair => ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + s * lag))) offDiagonal) =
                  fun pair => Kernel.iterate K (burn + s * lag) pair offDiagonal := by
                funext p; rw [Measure.dirac_bind]
              rw [eqF]
              exact (Kernel.iterate K (burn + s * lag)).measurable offMeas
        change lintegral γ (fun pair => ENNReal.add
            (ENNReal.partialSum (fun k => ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r)
            (((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + r * lag))) offDiagonal)) = _
        rw [lintegral_add γ sMeas tMeas, rih, ENNReal.partialSum]
        congr 1
        rw [Measure.bind_apply γ _ offMeas]
        exact lintegral_congr γ fun p => by rw [Measure.dirac_bind]
  have bodyMeasFor : ∀ r : Nat, ENNRealMeasurable (Space.product currentType.space currentType.space)
      (fun p => ENNReal.partialSum (fun k =>
        ((Measure.dirac pairType.space p).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r) := by
    intro r
    induction r with
    | zero => exact ENNRealMeasurable.constant _ ENNReal.zero
    | succ s sih =>
        refine ENNRealMeasurable.add sih ?_
        change ENNRealMeasurable (Space.product currentType.space currentType.space)
          (fun p => ((Measure.dirac pairType.space p).bind (Kernel.iterate K (burn + s * lag))) offDiagonal)
        have eqF : (fun p : current.denote base × current.denote base =>
            ((Measure.dirac pairType.space p).bind (Kernel.iterate K (burn + s * lag))) offDiagonal) =
            fun p : current.denote base × current.denote base => Kernel.iterate K (burn + s * lag) p offDiagonal := by
          funext p; rw [Measure.dirac_bind]
        erw [eqF]
        exact (Kernel.iterate K (burn + s * lag)).measurable offMeas
  dsimp only
  erw [FirstOrderInterpretation.kernel_bind_apply currentType runInterp i1 input,
    Measure.lintegral_bind _ _ nnMeas]
  change lintegral (initialInterp.kernel input)
      (fun x₀ => lintegral (i1.kernel (x₀, input)) (fun w => ENNReal.finite w)) = _
  have step1 : (fun x₀ => lintegral (i1.kernel (x₀, input)) (fun w => ENNReal.finite w)) =
      (fun x₀ => lintegral (Kernel.iterate P lag x₀) (fun xL =>
        lintegral μ₀.val (fun y₀ =>
          ENNReal.partialSum (fun k =>
            ((Measure.dirac pairType.space (xL, y₀)).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows))) := by
    funext x₀
    rw [FirstOrderInterpretation.kernel_bind_apply currentType i1 i2 (x₀, input)]
    erw [Measure.lintegral_bind _ _ nnMeas]
    rw [FirstOrderInterpretation.kernel_rename_apply (i1.source (a := currentType)) initialInterp,
      Renaming.eval_weaken]
    simp only [Kernel.precomp_apply]
    have innerY : ∀ y₀, lintegral (i2.kernel (y₀, (x₀, input))) (fun w => ENNReal.finite w) =
        lintegral (Kernel.iterate P lag x₀) (fun xL =>
          ENNReal.partialSum (fun k =>
            ((Measure.dirac pairType.space (xL, y₀)).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows) := by
      intro y₀
      rw [FirstOrderInterpretation.kernel_bind_apply currentType i2 i3 (y₀, (x₀, input))]
      erw [Measure.lintegral_bind _ _ nnMeas]
      rw [FirstOrderInterpretation.kernel_rename_apply (i2.source (a := currentType)) singleLagInterp,
        Renaming.eval_weaken]
      simp only [Kernel.precomp_apply]
      have lagEq : singleLagInterp.kernel (x₀, input) = Kernel.iterate P lag x₀ := by
        have h := congrArg (fun k => k x₀) (singleLagSpec input)
        rw [sectionAt_apply] at h
        exact h
      rw [lagEq]
      apply lintegral_congr
      intro xL
      rw [FirstOrderInterpretation.kernel_ret_bind pairType
          xyPairPure i3 i4 (xL, (y₀, (x₀, input)))]
      have xyEval : (Val.pair (.var .head) (.var (.tail .head)) :
          Val (current :: current :: current :: context) (.product current current)).eval
          base xyPairPure (xL, (y₀, (x₀, input))) = (xL, y₀) := by
        simp only [Val.pair, phrase_eval, Var.get]
      rw [xyEval]
      exact evalFromInitPair x₀ y₀ xL
    erw [lintegral_congr (initialInterp.kernel input) innerY]
    exact (lintegral_prod_symm (Kernel.iterate P lag x₀) μ₀.val
      (Measure.SFinite.ofFinite (Kernel.iterate_isProbability P hP lag x₀).to_finite)
      (Measure.SFinite.ofFinite μ₀.property.to_finite)
      (bodyMeasFor windows)).symm.trans
        (lintegral_prod (Kernel.iterate P lag x₀) μ₀.val
          (Measure.SFinite.ofFinite μ₀.property.to_finite) (bodyMeasFor windows))
  rw [step1]
  have outerMeas : ENNRealMeasurable currentType.space (fun xL =>
      lintegral μ₀.val (fun y₀ => ENNReal.partialSum (fun k =>
        ((Measure.dirac pairType.space (xL, y₀)).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows)) :=
    Kernel.lintegral_measurable_joint (Kernel.const currentType.space μ₀.val)
      (Kernel.IsSFinite.const currentType.space (Measure.SFinite.ofFinite μ₀.property.to_finite))
      (bodyMeasFor windows)
  erw [← Measure.lintegral_bind μ₀.val (Kernel.iterate P lag) outerMeas]
  have prodInt : lintegral (Kernel.iterateLaw P hP μ₀ lag).val (fun xL =>
      lintegral μ₀.val (fun y₀ => ENNReal.partialSum (fun k =>
        ((Measure.dirac pairType.space (xL, y₀)).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows)) =
      lintegral (lLagInitIndep P hP μ₀ lag) (fun pair =>
        ENNReal.partialSum (fun k =>
          ((Measure.dirac pairType.space pair).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows) :=
    (lintegral_prod (Kernel.iterateLaw P hP μ₀ lag).val μ₀.val
      (Measure.SFinite.ofFinite μ₀.property.to_finite) (bodyMeasFor windows)).symm
  exact prodInt.trans (evalSumProd (lLagInitIndep P hP μ₀ lag) windows)

/-- Finite-horizon Biswas–Jacob–Vanetti TV upper bound for the executable total
`.prob` program `lLagSingleRun`: `TV(μ₀ P^t, π) ≤ E[lLagSingleRun] + TV(μ₀ P^{t + M L}, π)`. -/
@[trust_claim] theorem lLagSingleRun_bounds_totalVariation {currentType : FirstOrder current}
    {initial : context ⊢ Prob current}
    (initialInterp : FirstOrderInterpretation environment currentType initial)
    {singleStep : (context, current) ⊢ Prob current}
    (singleInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment) currentType singleStep)
    {coupledStep : (context, current × current) ⊢ Prob (current × current)}
    (coupledInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product currentType currentType) coupledStep)
    {neTest : (context, current × current) ⊢ Bool} (nePure : Pure neTest)
    (neCorrect : ∀ (input : Env base context) (pair : current.denote base × current.denote base),
      neTest.eval base nePure (pair, input) = true ↔ pair.1 ≠ pair.2)
    (burn lag windows : Nat)
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (offDiagonal (α := current.denote base)))
    (isCoupling : ∀ input, Kernel.IsCoupling (sectionAt singleInterp.kernel input)
      (sectionAt singleInterp.kernel input) (sectionAt coupledInterp.kernel input))
    (targetLaw : Env base context → Giry.Law currentType.space) :
    ∃ runInterp : FirstOrderInterpretation environment (.real .nonneg)
        (lLagSingleRun initial singleStep coupledStep neTest burn lag windows),
      ∀ input : Env base context,
        let μ₀ : Giry.Law currentType.space :=
          ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
        let P := sectionAt singleInterp.kernel input
        let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
        ENNReal.le
          (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ burn) (targetLaw input))
          (ENNReal.add
            (lintegral (runInterp.kernel input) (fun w => ENNReal.finite w))
            (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ (burn + windows * lag)) (targetLaw input))) := by
  obtain ⟨runInterp, hExp⟩ := lLagSingleRun_expectation_eq initialInterp singleInterp coupledInterp
    nePure neCorrect burn lag windows offMeas
  refine ⟨runInterp, fun input => ?_⟩
  rw [hExp input]
  exact Kernel.lLag_totalVariation_finite_le
    (fun x => singleInterp.kernel_isProbability (x, input))
    (isCoupling input)
    ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
    (targetLaw input) lag
    (lLagInitIndep_isMeasureCoupling _ _ _ lag)
    burn windows

/-- Unbiased `vmap` replicate estimator theorem: for any `replicates > 0`, the
empirical mean `lLagEstimateVal replicates` evaluated on `lLagReplicates` has
exact real expectation `S`, satisfying
`TV(μ₀ P^t, π) ≤ S + TV(μ₀ P^{t + M L}, π)`. -/
@[trust_claim] theorem lLagReplicates_unbiased_tv_bound {currentType : FirstOrder current}
    (replicates : Nat) (replicatesPos : 0 < replicates)
    {initial : context ⊢ Prob current}
    (initialInterp : FirstOrderInterpretation environment currentType initial)
    {singleStep : (context, current) ⊢ Prob current}
    (singleInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment) currentType singleStep)
    {coupledStep : (context, current × current) ⊢ Prob (current × current)}
    (coupledInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product currentType currentType) coupledStep)
    {neTest : (context, current × current) ⊢ Bool} (nePure : Pure neTest)
    (neCorrect : ∀ (input : Env base context) (pair : current.denote base × current.denote base),
      neTest.eval base nePure (pair, input) = true ↔ pair.1 ≠ pair.2)
    (burn lag windows : Nat)
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (offDiagonal (α := current.denote base)))
    (isCoupling : ∀ input, Kernel.IsCoupling (sectionAt singleInterp.kernel input)
      (sectionAt singleInterp.kernel input) (sectionAt coupledInterp.kernel input))
    (targetLaw : Env base context → Giry.Law currentType.space) :
    ∃ (runInterp : FirstOrderInterpretation environment (.real .nonneg)
          (lLagSingleRun initial singleStep coupledStep neTest burn lag windows))
      (estPure : Pure (lLagEstimateVal (context := context) replicates)),
      ∀ input : Env base context,
        let μ₀ : Giry.Law currentType.space :=
          ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
        let P := sectionAt singleInterp.kernel input
        let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
        let K := sectionAt coupledInterp.kernel input
        let boundENN := ENNReal.partialSum (fun k =>
          ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows
        HasRealIntegral ((drawsFirstOrder replicates runInterp).kernel input)
          (fun table => ((lLagEstimateVal replicates).eval base estPure (table, input)).val)
          (ENNReal.toReal boundENN) ∧
        ENNReal.le
          (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ burn) (targetLaw input))
          (ENNReal.add boundENN
            (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ (burn + windows * lag)) (targetLaw input))) := by
  obtain ⟨runInterp, hExp⟩ := lLagSingleRun_expectation_eq initialInterp singleInterp coupledInterp
    nePure neCorrect burn lag windows offMeas
  have widenPure : Pure (Val.widen (by decide) (.var .head) : Val (.real .nonneg :: context) (.real .all)) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total]
  have estPure : Pure (lLagEstimateVal (context := context) replicates) :=
    monteCarloEstimate_pure replicates environment (.real .nonneg) widenPure
  refine ⟨runInterp, estPure, fun input => ?_⟩
  let μ₀ : Giry.Law currentType.space :=
    ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
  let P := sectionAt singleInterp.kernel input
  let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
  let K := sectionAt coupledInterp.kernel input
  let boundENN := ENNReal.partialSum (fun k =>
    ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows
  have hBoundFinite : ENNReal.Finite boundENN := by
    have termLeOne : ∀ k, ENNReal.le
        (((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) ENNReal.one := by
      intro k
      have hProb : Measure.IsProbability ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) :=
        ((lLagInitIndep_isMeasureCoupling P hP μ₀ lag).isProbability
          (Kernel.iterateLaw P hP μ₀ lag).property).bind _
          (Kernel.iterate_isProbability K ((isCoupling input).markov hP) (burn + k * lag))
      have leU := ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))).mono
        (left := offDiagonal) (right := Set.univ) (fun _ _ => trivial)
      rwa [hProb.univ_eq_one] at leU
    have finPartial : ∀ r, ENNReal.Finite (ENNReal.partialSum (fun k =>
        ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r) := by
      intro r
      induction r with
      | zero => exact True.intro
      | succ r rih =>
          exact ENNReal.add_finite rih (ENNReal.finite_of_le (termLeOne r) True.intro)
    exact finPartial windows
  have singleIntegral : HasRealIntegral (runInterp.kernel input)
      (fun w : NNReal => ((Val.widen (by decide) (.var .head) : Val (.real .nonneg :: context) (.real .all)).eval
        base widenPure (w, input)).val)
      (ENNReal.toReal boundENN) := by
    have evalEq : (fun w : NNReal =>
        ((Val.widen (by decide) (.var .head) : Val (.real .nonneg :: context) (.real .all)).eval
          base widenPure (w, input)).val) = fun w : NNReal => w.val := by
      funext w
      simp only [Val.widen, phrase_eval, Var.get]
    rw [evalEq]
    obtain ⟨boundNN, hBoundEq⟩ := ENNReal.exists_finite_of_finite hBoundFinite
    refine ⟨{
      positive := id
      negative := fun _ => NNReal.zero
      positive_measurable := ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable
      negative_measurable := ENNRealMeasurable.constant _ _
      decomposition := fun w => by
        change w.val = Dedekind.sub w.val Dedekind.zero
        exact (Dedekind.sub_zero w.val).symm
      positiveMass := boundNN
      negativeMass := NNReal.zero
      positive_integral := (hExp input).trans hBoundEq
      negative_integral := lintegral_zero _
    }, by
      change Dedekind.sub boundNN.val Dedekind.zero = ENNReal.toReal boundENN
      rw [Dedekind.sub_zero, hBoundEq]
      rfl⟩
  have mcInt := monte_carlo_unbiased_at replicates replicatesPos runInterp widenPure input singleIntegral
  exact ⟨mcInt,
    Kernel.lLag_totalVariation_finite_le hP (isCoupling input) μ₀ (targetLaw input) lag
      (lLagInitIndep_isMeasureCoupling P hP μ₀ lag) burn windows⟩

/-- Zero-residual finite-horizon TV upper bound for `lLagSingleRun` when a
faithful coupling meets almost surely by window `windows` and converges along
`burn + m * lag`. -/
@[trust_claim] theorem lLagSingleRun_exact_tv_bound_of_meeting {currentType : FirstOrder current}
    {initial : context ⊢ Prob current}
    (initialInterp : FirstOrderInterpretation environment currentType initial)
    {singleStep : (context, current) ⊢ Prob current}
    (singleInterp : FirstOrderInterpretation (FirstOrderContext.cons currentType environment) currentType singleStep)
    {coupledStep : (context, current × current) ⊢ Prob (current × current)}
    (coupledInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.product currentType currentType) environment)
      (FirstOrder.product currentType currentType) coupledStep)
    {neTest : (context, current × current) ⊢ Bool} (nePure : Pure neTest)
    (neCorrect : ∀ (input : Env base context) (pair : current.denote base × current.denote base),
      neTest.eval base nePure (pair, input) = true ↔ pair.1 ≠ pair.2)
    (burn lag windows : Nat)
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (offDiagonal (α := current.denote base)))
    (isCoupling : ∀ input, Kernel.IsCoupling (sectionAt singleInterp.kernel input)
      (sectionAt singleInterp.kernel input) (sectionAt coupledInterp.kernel input))
    (isFaithful : ∀ input, Kernel.IsFaithful (sectionAt coupledInterp.kernel input))
    (targetLaw : Env base context → Giry.Law currentType.space)
    (metByWindows : ∀ input,
      let μ₀ : Giry.Law currentType.space :=
        ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
      let P := sectionAt singleInterp.kernel input
      let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
      let K := sectionAt coupledInterp.kernel input
      ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + windows * lag))) offDiagonal = ENNReal.zero)
    (converges : ∀ input,
      let μ₀ : Giry.Law currentType.space :=
        ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
      let P := sectionAt singleInterp.kernel input
      let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
      Probability.Analysis.Real.ConvergesTo
        (fun m => ENNReal.toReal
          (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ (burn + m * lag)) (targetLaw input)))
        Dedekind.zero) :
    ∃ runInterp : FirstOrderInterpretation environment (.real .nonneg)
        (lLagSingleRun initial singleStep coupledStep neTest burn lag windows),
      ∀ input : Env base context,
        let μ₀ : Giry.Law currentType.space :=
          ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
        let P := sectionAt singleInterp.kernel input
        let hP : ∀ x, Measure.IsProbability (P x) := fun x => singleInterp.kernel_isProbability (x, input)
        ENNReal.le
          (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ burn) (targetLaw input))
          (lintegral (runInterp.kernel input) (fun w => ENNReal.finite w)) := by
  obtain ⟨runInterp, hExp⟩ := lLagSingleRun_expectation_eq initialInterp singleInterp coupledInterp
    nePure neCorrect burn lag windows offMeas
  refine ⟨runInterp, fun input => ?_⟩
  rw [hExp input]
  exact Kernel.lLag_totalVariation_finite_exact_of_meeting
    (fun x => singleInterp.kernel_isProbability (x, input))
    (isCoupling input) (isFaithful input) offMeas
    ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
    (targetLaw input) lag (lLagInitIndep_isMeasureCoupling _ _ _ lag)
    burn windows (metByWindows input) (converges input)

/-- Executable `vmap` replicate `L`-lag estimator built directly from any
`ChurchCoupledInvariantAnswer` by projecting its marginal via `toInvariant`. -/
def lLagReplicatesOfAnswer {currentType : FirstOrder current} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {grade : Grade} {target : Code context grade current}
    (replicates : Nat) (initial : context ⊢ Prob current)
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    (neTest : (context, current × current) ⊢ Bool)
    (burn lag windows : Nat) : context ⊢ Prob (ℝ≥0^[replicates]) :=
  lLagReplicates replicates initial (toInvariant answer).exhibit answer.exhibit neTest burn lag windows

/-- Unbiased `vmap` replicate TV upper-bound theorem directly for any
`ChurchCoupledInvariantAnswer` at every parameter where the target is a
probability measure. -/
@[trust_claim] theorem lLagReplicatesOfAnswer_unbiased_tv_bound
    {currentType : FirstOrder current} {encode : α → Env base context}
    {measurable : MeasurableMap source environment.space encode}
    {grade : Grade} {target : Code context grade current}
    (replicates : Nat) (replicatesPos : 0 < replicates)
    {initial : context ⊢ Prob current}
    (initialInterp : FirstOrderInterpretation environment currentType initial)
    (answer : ChurchCoupledInvariantAnswer source environment currentType encode measurable target)
    {neTest : (context, current × current) ⊢ Bool} (nePure : Pure neTest)
    (neCorrect : ∀ (input : Env base context) (pair : current.denote base × current.denote base),
      neTest.eval base nePure (pair, input) = true ↔ pair.1 ≠ pair.2)
    (burn lag windows : Nat)
    (offMeas : (Space.product currentType.space currentType.space).Measurable
      (offDiagonal (α := current.denote base)))
    (targetProb : ∀ parameter, Measure.IsProbability
      (familyView source environment currentType encode measurable answer.target parameter)) :
    ∃ (runInterp : FirstOrderInterpretation environment (.real .nonneg)
          (lLagSingleRun initial (toInvariant answer).exhibit answer.exhibit neTest burn lag windows))
      (estPure : Pure (lLagEstimateVal (context := context) replicates)),
      ∀ parameter : α,
        let μ₀ : Giry.Law currentType.space :=
          ⟨initialInterp.kernel (encode parameter), initialInterp.kernel_isProbability (encode parameter)⟩
        let P := marginalKernel answer parameter
        let hP := marginal_markov answer parameter
        let K := answer.witness parameter
        let π : Giry.Law currentType.space :=
          ⟨familyView source environment currentType encode measurable answer.target parameter,
            targetProb parameter⟩
        let boundENN := ENNReal.partialSum (fun k =>
          ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows
        HasRealIntegral ((drawsFirstOrder replicates runInterp).kernel (encode parameter))
          (fun table => ((lLagEstimateVal replicates).eval base estPure (table, encode parameter)).val)
          (ENNReal.toReal boundENN) ∧
        ENNReal.le
          (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ burn) π)
          (ENNReal.add boundENN
            (Giry.Law.totalVariation (Kernel.iterateLaw P hP μ₀ (burn + windows * lag)) π)) := by
  obtain ⟨singleInterp, hSingleReal⟩ := (toInvariant answer).realization
  obtain ⟨coupledInterp, hCoupledReal⟩ := answer.realization
  obtain ⟨runInterp, hExp⟩ := lLagSingleRun_expectation_eq initialInterp singleInterp coupledInterp
    nePure neCorrect burn lag windows offMeas
  have widenPure : Pure (Val.widen (by decide) (.var .head) : Val (.real .nonneg :: context) (.real .all)) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total]
  have estPure : Pure (lLagEstimateVal (context := context) replicates) :=
    monteCarloEstimate_pure replicates environment (.real .nonneg) widenPure
  refine ⟨runInterp, estPure, fun parameter => ?_⟩
  let input := encode parameter
  let μ₀ : Giry.Law currentType.space :=
    ⟨initialInterp.kernel input, initialInterp.kernel_isProbability input⟩
  let P := marginalKernel answer parameter
  let hP := marginal_markov answer parameter
  let K := answer.witness parameter
  let π : Giry.Law currentType.space :=
    ⟨familyView source environment currentType encode measurable answer.target parameter,
      targetProb parameter⟩
  have hSingleEq : sectionAt singleInterp.kernel input = P :=
    (hSingleReal parameter).trans (toInvariant_witness_eq answer parameter)
  have hCoupledEq : sectionAt coupledInterp.kernel input = K := hCoupledReal parameter
  let boundENN := ENNReal.partialSum (fun k =>
    ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) windows
  have hExpParam : lintegral (runInterp.kernel input) (fun w => ENNReal.finite w) = boundENN := by
    have h := hExp input
    simp only [hSingleEq, hCoupledEq] at h
    exact h
  have hBoundFinite : ENNReal.Finite boundENN := by
    have termLeOne : ∀ k, ENNReal.le
        (((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) ENNReal.one := by
      intro k
      have hProb : Measure.IsProbability ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) :=
        ((lLagInitIndep_isMeasureCoupling P hP μ₀ lag).isProbability
          (Kernel.iterateLaw P hP μ₀ lag).property).bind _
          (Kernel.iterate_isProbability K ((coupled_isCoupling answer parameter).markov hP) (burn + k * lag))
      have leU := ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))).mono
        (left := offDiagonal) (right := Set.univ) (fun _ _ => trivial)
      rwa [hProb.univ_eq_one] at leU
    have finPartial : ∀ r, ENNReal.Finite (ENNReal.partialSum (fun k =>
        ((lLagInitIndep P hP μ₀ lag).bind (Kernel.iterate K (burn + k * lag))) offDiagonal) r) := by
      intro r
      induction r with
      | zero => exact True.intro
      | succ r rih =>
          exact ENNReal.add_finite rih (ENNReal.finite_of_le (termLeOne r) True.intro)
    exact finPartial windows
  have singleIntegral : HasRealIntegral (runInterp.kernel input)
      (fun w : NNReal => ((Val.widen (by decide) (.var .head) : Val (.real .nonneg :: context) (.real .all)).eval
        base widenPure (w, input)).val)
      (ENNReal.toReal boundENN) := by
    have evalEq : (fun w : NNReal =>
        ((Val.widen (by decide) (.var .head) : Val (.real .nonneg :: context) (.real .all)).eval
          base widenPure (w, input)).val) = fun w : NNReal => w.val := by
      funext w
      simp only [Val.widen, phrase_eval, Var.get]
    rw [evalEq]
    obtain ⟨boundNN, hBoundEq⟩ := ENNReal.exists_finite_of_finite hBoundFinite
    refine ⟨{
      positive := id
      negative := fun _ => NNReal.zero
      positive_measurable := ENNRealMeasurable.of_measurableMap Probability.Measure.Real.finite_measurable
      negative_measurable := ENNRealMeasurable.constant _ _
      decomposition := fun w => by
        change w.val = Dedekind.sub w.val Dedekind.zero
        exact (Dedekind.sub_zero w.val).symm
      positiveMass := boundNN
      negativeMass := NNReal.zero
      positive_integral := hExpParam.trans hBoundEq
      negative_integral := lintegral_zero _
    }, by
      change Dedekind.sub boundNN.val Dedekind.zero = ENNReal.toReal boundENN
      rw [Dedekind.sub_zero, hBoundEq]
      rfl⟩
  exact ⟨monte_carlo_unbiased_at replicates replicatesPos runInterp widenPure input singleIntegral,
    Kernel.lLag_totalVariation_finite_le hP (coupled_isCoupling answer parameter) μ₀ π lag
      (lLagInitIndep_isMeasureCoupling P hP μ₀ lag) burn windows⟩

end ExecutableLLag

end RePPL.Inference.MCMC.Coupling

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
