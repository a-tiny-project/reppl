import RePPL.Ch.HigherOrder.Simulate.Realizes
import RePPL.Ch.HigherOrder.Simulate.Kernel
import Problib.Measure.Exchangeable.Trace
import Trust.Claim

/-!
# A fold that draws from an urn simulates the urn

A fold whose step draws a value from its state and incorporates it, where the
draw and the incorporation realize a sampled urn (`Realizes`), has the urn's
law. Read through `rep`, the fold's state after the list is the urn's statistic
after one draw per element (`foldM_simulates`, the statistic form). The rule
does not require a history: any state that `rep` reads as the statistic will do,
and whether counts suffice depends on the urn's statistic.

When the state also records the values it draws (`out`), the fold's record
beside its statistic is the urn's trace (`foldM_trace`, the history form). From
an initializer that starts the record empty at the urn's initial statistic, the
record's law is the urn's history law (`foldM_trace_law`).

Each statement holds at every environment, for any initializer whose law puts
its statistic among the urn's valid ones, and for any list value: the list's
length is read by its evaluation, so no type depends on it.
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib Problib.Measure

universe v

namespace Realizes

variable {Γ : Ctx} {e : Semantics.FirstOrderContext Γ} {state value element : Ty}
  {os : Semantics.FirstOrder state} {ov : Semantics.FirstOrder value}
  {draw : Code (state :: Γ) .prob value} {inc : Val (value :: state :: Γ) state}
  {U : Env Semantics.base Γ → Exchangeable.Urn.{0, v} ov.space} {S : ∀ ρ, (U ρ).Sampled}
  {rep : (ρ : Env Semantics.base Γ) → state.denote Semantics.base → (U ρ).Stat}

/-- The incorporation, read beneath the fold's element, is pure. -/
@[trust_claim] theorem incStep_pure (R : Realizes e os ov draw inc U S rep) :
    Pure (inc.rename (Renaming.lift (Renaming.weaken element))) :=
  (inc.admitted_rename _).trans R.incPure

/-- The fold step is first-order wherever its draw is. -/
@[trust_claim] theorem stepI (R : Realizes e os ov draw inc U S rep)
    (oe : Semantics.FirstOrder element) :
    FirstOrderInterpretation
      (Semantics.FirstOrderContext.cons oe (Semantics.FirstOrderContext.cons os e)) os
      (simStep draw inc (element := element)) :=
  (R.drawI.rename (Renaming.weaken element) _).bind
    ⟨(Interpretable.of_pure (incStep_pure (element := element) R) :
      Interpretable (inc.rename (Renaming.lift (Renaming.weaken element))))⟩

/-- One fold step from `s`, read through any map whose value at the
incorporated state is `read` of the drawn value, is the draw's kernel read
through `read`. -/
@[trust_claim] theorem step_map (R : Realizes e os ov draw inc U S rep)
    {ec : Semantics.FirstOrderContext (element :: state :: Γ)}
    (stepI : FirstOrderInterpretation ec os (simStep draw inc (element := element)))
    (ρ : Env Semantics.base Γ) (y : element.denote Semantics.base)
    (s : state.denote Semantics.base) {β : Type v} {target : Space β}
    {reduce : state.denote Semantics.base → β} (reduceMeasurable : MeasurableMap os.space target reduce)
    {read : value.denote Semantics.base → β} (readMeasurable : MeasurableMap ov.space target read)
    (reads : ∀ drawn, reduce (inc.eval Semantics.base R.incPure (drawn, s, ρ)) = read drawn) :
    (stepI.stepKernelAt ρ y s).map reduce reduceMeasurable =
      (R.drawI.kernel (s, ρ)).map read readMeasurable := by
  rw [FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind_apply ov stepI (y, s, ρ), Measure.map_bind,
    FirstOrderInterpretation.kernel_rename_apply _ R.drawI, Renaming.eval_weaken,
    ← Measure.bind_deterministic _ read readMeasurable]
  refine congrArg (Measure.bind _) (Kernel.ext fun drawn => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_ret_eval (incStep_pure (element := element) R),
    Measure.map_dirac, Kernel.deterministic_apply, ← reads drawn,
    congrFun (Phrase.eval_rename Semantics.base inc _ (incStep_pure (element := element) R))]
  simp only [JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]

/-- At a valid statistic, one fold step read through `rep` is one urn
statistic step. -/
@[trust_claim] theorem step_stat (R : Realizes e os ov draw inc U S rep)
    {ec : Semantics.FirstOrderContext (element :: state :: Γ)}
    (stepI : FirstOrderInterpretation ec os (simStep draw inc (element := element)))
    (ρ : Env Semantics.base Γ) (y : element.denote Semantics.base)
    (s : state.denote Semantics.base) (valid : (S ρ).Valid (rep ρ s)) :
    (stepI.stepKernelAt ρ y s).map (rep ρ) (R.rep_measurable ρ) =
      (U ρ).statStep (S ρ) (rep ρ s) := by
  rw [Exchangeable.Urn.statStep_apply, ← R.draw_law ρ s valid]
  exact R.step_map stepI ρ y s (R.rep_measurable ρ) _ fun drawn => R.inc_rep ρ s drawn

/-- At a valid statistic, one fold step read as its record beside its statistic
is one urn trace step. -/
@[trust_claim] theorem step_trace (R : Realizes e os ov draw inc U S rep)
    {ec : Semantics.FirstOrderContext (element :: state :: Γ)}
    (stepI : FirstOrderInterpretation ec os (simStep draw inc (element := element)))
    (ρ : Env Semantics.base Γ) (out : state.denote Semantics.base → List (value.denote Semantics.base))
    (outMeasurable : MeasurableMap os.space (Space.list ov.space) out)
    (out_inc : ∀ s drawn, out (inc.eval Semantics.base R.incPure (drawn, s, ρ)) = out s ++ [drawn])
    (y : element.denote Semantics.base) (s : state.denote Semantics.base)
    (valid : (S ρ).Valid (rep ρ s)) :
    (stepI.stepKernelAt ρ y s).map (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) =
      (U ρ).traceStep (S ρ) (out s, rep ρ s) := by
  rw [Exchangeable.Urn.traceStep_apply, ← R.draw_law ρ s valid]
  exact R.step_map stepI ρ y s _ _ fun drawn => by rw [out_inc, R.inc_rep]

/-- **The statistic form.** A fold that draws from a realized urn, read through
`rep`, has the urn's statistic law after one draw per element, from the
initializer's statistic law. -/
@[trust_claim] theorem foldM_simulates (R : Realizes e os ov draw inc U S rep)
    (oe : Semantics.FirstOrder element) {initial : Code Γ .prob state}
    {ys : Val Γ (.list element)} (initialI : FirstOrderInterpretation e os initial)
    (ysPure : Pure ys) (i : FirstOrderInterpretation e os (foldM initial (simStep draw inc) ys))
    (ρ : Env Semantics.base Γ)
    (start : (initialI.kernel ρ).AE fun s => (S ρ).Valid (rep ρ s)) :
    (i.kernel ρ).map (rep ρ) (R.rep_measurable ρ) =
      ((initialI.kernel ρ).map (rep ρ) (R.rep_measurable ρ)).bind
        ((U ρ).statLaw (S ρ) (ys.eval Semantics.base ysPure ρ).length) := by
  rw [FirstOrderInterpretation.kernel_foldM i initialI (R.stepI oe) ysPure ρ]
  exact Kernel.foldList_map_of_lumpsOn (R.rep_measurable ρ) (S ρ).valid_measurable
    (fun y s valid => R.step_stat (R.stepI oe) ρ y s valid)
    (fun _ valid => Exchangeable.Urn.statStep_valid_ae (S ρ) valid) _ _ start

/-- **The trace form.** A fold that draws from a realized urn and records each
draw (`out`), read as its record beside its statistic, has the urn's trace law
after one draw per element, from the initializer's law of the two. -/
@[trust_claim] theorem foldM_trace (R : Realizes e os ov draw inc U S rep)
    (oe : Semantics.FirstOrder element) {initial : Code Γ .prob state}
    {ys : Val Γ (.list element)} (initialI : FirstOrderInterpretation e os initial)
    (ysPure : Pure ys) (i : FirstOrderInterpretation e os (foldM initial (simStep draw inc) ys))
    (ρ : Env Semantics.base Γ)
    (start : (initialI.kernel ρ).AE fun s => (S ρ).Valid (rep ρ s))
    (out : state.denote Semantics.base → List (value.denote Semantics.base))
    (outMeasurable : MeasurableMap os.space (Space.list ov.space) out)
    (out_inc : ∀ s drawn, out (inc.eval Semantics.base R.incPure (drawn, s, ρ)) = out s ++ [drawn]) :
    (i.kernel ρ).map (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) =
      ((initialI.kernel ρ).map (fun s => (out s, rep ρ s))
          (Space.pair_measurable outMeasurable (R.rep_measurable ρ))).bind
        ((U ρ).traceLaw (S ρ) (ys.eval Semantics.base ysPure ρ).length) := by
  rw [FirstOrderInterpretation.kernel_foldM i initialI (R.stepI oe) ysPure ρ]
  exact Kernel.foldList_map_of_lumpsOn (Space.pair_measurable outMeasurable (R.rep_measurable ρ))
    (Space.second_measurable (Space.list ov.space) (U ρ).statSpace (S ρ).valid_measurable)
    (fun y s valid => R.step_trace (R.stepI oe) ρ out outMeasurable out_inc y s valid)
    (fun trace valid => Exchangeable.Urn.traceStep_valid_ae (S ρ) trace.1 valid) _ _ start

/-- **The history law.** From an initializer whose record starts empty at the
urn's initial statistic, the fold's record has the urn's history law over the
list's length. -/
@[trust_claim] theorem foldM_trace_law (R : Realizes e os ov draw inc U S rep)
    (oe : Semantics.FirstOrder element) {initial : Code Γ .prob state}
    {ys : Val Γ (.list element)} (initialI : FirstOrderInterpretation e os initial)
    (ysPure : Pure ys) (i : FirstOrderInterpretation e os (foldM initial (simStep draw inc) ys))
    (ρ : Env Semantics.base Γ)
    (out : state.denote Semantics.base → List (value.denote Semantics.base))
    (outMeasurable : MeasurableMap os.space (Space.list ov.space) out)
    (out_inc : ∀ s drawn, out (inc.eval Semantics.base R.incPure (drawn, s, ρ)) = out s ++ [drawn])
    (fresh : (initialI.kernel ρ).map (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) =
      Measure.dirac (Exchangeable.Urn.traceSpace (U ρ)) ([], (U ρ).init)) :
    (i.kernel ρ).map out outMeasurable =
      ((U ρ).law (S ρ) (U ρ).init (ys.eval Semantics.base ysPure ρ).length).map
        Exchangeable.toList
        (Exchangeable.toList_measurable ov.space (ys.eval Semantics.base ysPure ρ).length) := by
  have validMeasurable : (Exchangeable.Urn.traceSpace (U ρ)).Measurable
      (fun trace => (S ρ).Valid trace.2) :=
    Space.second_measurable (Space.list ov.space) (U ρ).statSpace (S ρ).valid_measurable
  have start : (initialI.kernel ρ).AE fun s => (S ρ).Valid (rep ρ s) := by
    refine (Measure.ae_map_iff (fun s => (out s, rep ρ s))
      (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) validMeasurable).mp ?_
    rw [fresh]
    exact Measure.dirac_apply_of_not_mem _ _
      ((Exchangeable.Urn.traceSpace (U ρ)).complement validMeasurable)
      (fun invalid => invalid (S ρ).valid_init)
  have traced := R.foldM_trace oe initialI ysPure i ρ start out outMeasurable out_inc
  rw [fresh, Measure.dirac_bind, ← Exchangeable.Urn.law_trace] at traced
  have first := congrArg (fun law => law.map Prod.fst
    (Space.first_measurable (Space.list ov.space) (U ρ).statSpace)) traced
  simp only [Measure.map_comp] at first
  exact first

end Realizes

end RePPL.Ch.HigherOrder
