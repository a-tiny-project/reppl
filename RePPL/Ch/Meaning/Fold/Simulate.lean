module

public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Fold.Realizes
public import Probability.Measure.Exchangeable.Sampled
public import Probability.Measure.Exchangeable.Trace
meta import Trust.Claim

@[expose] public section

/-!
# A fold everywhere that draws from an urn simulates the urn

`Realizes` ties a draw program and an incorporation, both safe
everywhere, to a sampled urn at each environment. A representation `rep` reads
the program's state as the urn's statistic. At a valid statistic the draw's
first-order kernel is the urn's sampling kernel (`draw_law`), and incorporating
a value into the state incorporates it into the statistic (`inc_rep`).
`simStep` is the fold step that draws a value and incorporates it, reading
the state beneath the element it ignores.

A fold of that step, read through `rep`, has the urn's statistic law after one
draw per element (`foldM_simulates`). When the state also records its draws
(`out`), the record beside the statistic is the urn's trace (`foldM_trace`);
from an initializer that starts the record empty at the urn's initial
statistic, the record has the urn's history law (`foldM_trace_law`). Each law
reads `FirstOrderInterpretation.kernel_foldM`, so the step's safety is the
draw's and the incorporation's, and the list's is its own premise.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Simulate

open Probability Probability.Measure

universe v

/-- A draw and an incorporation, safe everywhere, that realize a sampled urn
through `rep`. -/
@[trust_claim] structure Realizes {Γ : Syntax.Core.Ctx} (e : Carrier.Space.FirstOrderContext Γ) {state value : Syntax.Type.Ty}
    (os : Syntax.FirstOrder state) (ov : Syntax.FirstOrder value)
    (draw : Syntax.Core.Code (state :: Γ) .prob value) (inc : Syntax.Core.Val (value :: state :: Γ) state)
    (U : Syntax.Core.Env Carrier.Base.base Γ → Exchangeable.Urn.{0, v} ov.space)
    (S : ∀ ρ, (U ρ).Sampled)
    (rep : (ρ : Syntax.Core.Env Carrier.Base.base Γ) → state.denote Carrier.Base.base → (U ρ).Stat) where
  drawI : Safe.FirstOrder.FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons os e) ov draw
  incPure : Syntax.Core.Pure inc
  incSafe : Safe inc Measure.Set.univ
  rep_measurable : ∀ ρ, MeasurableMap os.space (U ρ).statSpace (rep ρ)
  draw_law : ∀ ρ s, (S ρ).Valid (rep ρ s) → drawI.kernel (s, ρ) = (S ρ).kernel (rep ρ s)
  inc_rep : ∀ ρ s y,
    rep ρ (inc.eval Carrier.Base.base incPure (y, s, ρ)) = (U ρ).incorporate (rep ρ s) y

namespace Realizes

variable {Γ : Syntax.Core.Ctx} {e : Carrier.Space.FirstOrderContext Γ}
  {state value element : Syntax.Type.Ty} {os : Syntax.FirstOrder state}
  {ov : Syntax.FirstOrder value} {draw : Syntax.Core.Code (state :: Γ) .prob value}
  {inc : Syntax.Core.Val (value :: state :: Γ) state}
  {U : Syntax.Core.Env Carrier.Base.base Γ → Exchangeable.Urn.{0, v} ov.space}
  {S : ∀ ρ, (U ρ).Sampled}
  {rep : (ρ : Syntax.Core.Env Carrier.Base.base Γ) → state.denote Carrier.Base.base → (U ρ).Stat}

/-- The incorporation, read beneath the fold's element, is pure. -/
@[trust_claim] theorem incStep_pure (R : Realizes e os ov draw inc U S rep) :
    Syntax.Core.Pure
      (inc.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken element))) :=
  (inc.admitted_rename _).trans R.incPure

/-- The incorporation's return, read beneath the fold's element, is
first-order. -/
@[trust_claim] theorem incStepI (R : Realizes e os ov draw inc U S rep)
    (ec : Carrier.Space.FirstOrderContext (value :: element :: state :: Γ)) :
    Safe.FirstOrder.FirstOrderInterpretation ec os
      (.ret (inc.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken element)))) :=
  ⟨Safe.ret (Safe.rename inc _ R.incSafe)⟩

/-- The fold step is first-order wherever its draw is. -/
@[trust_claim] theorem stepI (R : Realizes e os ov draw inc U S rep)
    (oe : Syntax.FirstOrder element) :
    Safe.FirstOrder.FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons oe (Carrier.Space.FirstOrderContext.cons os e)) os
      (Realizes.simStep draw inc (element := element)) :=
  (R.drawI.rename (Syntax.Binding.Renaming.weaken element) _).bind (R.incStepI _)

/-- One fold step from `s`, read through any map whose value at the
incorporated state is `read` of the drawn value, is the draw's kernel read
through `read`. -/
@[trust_claim] theorem step_map (R : Realizes e os ov draw inc U S rep)
    {ec : Carrier.Space.FirstOrderContext (element :: state :: Γ)}
    (stepI : Safe.FirstOrder.FirstOrderInterpretation ec os
      (Realizes.simStep draw inc (element := element)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (y : element.denote Carrier.Base.base)
    (s : state.denote Carrier.Base.base) {β : Type v} {target : Space β}
    {reduce : state.denote Carrier.Base.base → β}
    (reduceMeasurable : MeasurableMap os.space target reduce)
    {read : value.denote Carrier.Base.base → β}
    (readMeasurable : MeasurableMap ov.space target read)
    (reads : ∀ drawn, reduce (inc.eval Carrier.Base.base R.incPure (drawn, s, ρ)) = read drawn) :
    (stepI.stepKernelAt ρ y s).map reduce reduceMeasurable =
      (R.drawI.kernel (s, ρ)).map read readMeasurable := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.stepKernelAt, Kernel.precomp_apply,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply ov stepI (R.incStepI _) (y, s, ρ),
    Measure.map_bind, Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply _ R.drawI,
    Syntax.Binding.Renaming.eval_weaken, ← Measure.bind_deterministic _ read readMeasurable]
  refine congrArg (Measure.bind _) (Kernel.ext fun drawn => ?_)
  rw [Kernel.map_apply, Kernel.precomp_apply,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval (incStep_pure (element := element) R),
    Measure.map_dirac, Kernel.deterministic_apply, ← reads drawn,
    congrFun (Syntax.Core.Phrase.eval_rename Carrier.Base.base inc _
      (incStep_pure (element := element) R))]
  simp only [Syntax.Core.JDen.comap, Syntax.Binding.Renaming.eval_lift,
    Syntax.Binding.Renaming.eval_weaken]

/-- At a valid statistic, one fold step read through `rep` is one urn
statistic step. -/
@[trust_claim] theorem step_stat (R : Realizes e os ov draw inc U S rep)
    {ec : Carrier.Space.FirstOrderContext (element :: state :: Γ)}
    (stepI : Safe.FirstOrder.FirstOrderInterpretation ec os
      (Realizes.simStep draw inc (element := element)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (y : element.denote Carrier.Base.base)
    (s : state.denote Carrier.Base.base) (valid : (S ρ).Valid (rep ρ s)) :
    (stepI.stepKernelAt ρ y s).map (rep ρ) (R.rep_measurable ρ) =
      (U ρ).statStep (S ρ) (rep ρ s) := by
  rw [Exchangeable.Urn.statStep_apply, ← R.draw_law ρ s valid]
  exact R.step_map stepI ρ y s (R.rep_measurable ρ) _ fun drawn => R.inc_rep ρ s drawn

/-- At a valid statistic, one fold step read as its record beside its statistic
is one urn trace step. -/
@[trust_claim] theorem step_trace (R : Realizes e os ov draw inc U S rep)
    {ec : Carrier.Space.FirstOrderContext (element :: state :: Γ)}
    (stepI : Safe.FirstOrder.FirstOrderInterpretation ec os
      (Realizes.simStep draw inc (element := element)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (out : state.denote Carrier.Base.base → List (value.denote Carrier.Base.base))
    (outMeasurable : MeasurableMap os.space (Space.list ov.space) out)
    (out_inc : ∀ s drawn,
      out (inc.eval Carrier.Base.base R.incPure (drawn, s, ρ)) = out s ++ [drawn])
    (y : element.denote Carrier.Base.base) (s : state.denote Carrier.Base.base)
    (valid : (S ρ).Valid (rep ρ s)) :
    (stepI.stepKernelAt ρ y s).map (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) =
      (U ρ).traceStep (S ρ) (out s, rep ρ s) := by
  rw [Exchangeable.Urn.traceStep_apply, ← R.draw_law ρ s valid]
  exact R.step_map stepI ρ y s _ _ fun drawn => by rw [out_inc, R.inc_rep]

/-- **The statistic form.** A fold everywhere that draws from a realized urn,
read through `rep`, has the urn's statistic law after one draw per element,
from the initializer's statistic law. -/
@[trust_claim] theorem foldM_simulates (R : Realizes e os ov draw inc U S rep)
    (oe : Syntax.FirstOrder element) {initial : Syntax.Core.Code Γ .prob state}
    {ys : Syntax.Core.Val Γ (.list element)}
    (initialI : Safe.FirstOrder.FirstOrderInterpretation e os initial)
    (ysPure : Syntax.Core.Pure ys) (ysSafe : Safe ys Measure.Set.univ)
    (i : Safe.FirstOrder.FirstOrderInterpretation e os
      (Syntax.Core.Code.foldM initial (Realizes.simStep draw inc) ys))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (start : (initialI.kernel ρ).AE fun s => (S ρ).Valid (rep ρ s)) :
    (i.kernel ρ).map (rep ρ) (R.rep_measurable ρ) =
      ((initialI.kernel ρ).map (rep ρ) (R.rep_measurable ρ)).bind ((U ρ).statLaw (S ρ)
        (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
          (ys.eval Carrier.Base.base ysPure ρ)).length) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_foldM i initialI (R.stepI oe) ysPure ysSafe ρ]
  exact Kernel.foldList_map_of_lumpsOn (R.rep_measurable ρ) (S ρ).valid_measurable
    (fun y s valid => R.step_stat (R.stepI oe) ρ y s valid)
    (fun _ valid => Exchangeable.Urn.statStep_valid_ae (S ρ) valid) _ _ start

/-- **The trace form.** A fold everywhere that draws from a realized urn and
records each draw (`out`), read as its record beside its statistic, has the
urn's trace law after one draw per element, from the initializer's law of the
two. -/
@[trust_claim] theorem foldM_trace (R : Realizes e os ov draw inc U S rep)
    (oe : Syntax.FirstOrder element) {initial : Syntax.Core.Code Γ .prob state}
    {ys : Syntax.Core.Val Γ (.list element)}
    (initialI : Safe.FirstOrder.FirstOrderInterpretation e os initial)
    (ysPure : Syntax.Core.Pure ys) (ysSafe : Safe ys Measure.Set.univ)
    (i : Safe.FirstOrder.FirstOrderInterpretation e os
      (Syntax.Core.Code.foldM initial (Realizes.simStep draw inc) ys))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (start : (initialI.kernel ρ).AE fun s => (S ρ).Valid (rep ρ s))
    (out : state.denote Carrier.Base.base → List (value.denote Carrier.Base.base))
    (outMeasurable : MeasurableMap os.space (Space.list ov.space) out)
    (out_inc : ∀ s drawn,
      out (inc.eval Carrier.Base.base R.incPure (drawn, s, ρ)) = out s ++ [drawn]) :
    (i.kernel ρ).map (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) =
      ((initialI.kernel ρ).map (fun s => (out s, rep ρ s))
          (Space.pair_measurable outMeasurable (R.rep_measurable ρ))).bind
        ((U ρ).traceLaw (S ρ)
          (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
            (ys.eval Carrier.Base.base ysPure ρ)).length) := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_foldM i initialI (R.stepI oe) ysPure ysSafe ρ]
  exact Kernel.foldList_map_of_lumpsOn (Space.pair_measurable outMeasurable (R.rep_measurable ρ))
    (Space.second_measurable (Space.list ov.space) (U ρ).statSpace (S ρ).valid_measurable)
    (fun y s valid => R.step_trace (R.stepI oe) ρ out outMeasurable out_inc y s valid)
    (fun trace valid => Exchangeable.Urn.traceStep_valid_ae (S ρ) trace.1 valid) _ _ start

/-- **The history law.** From an initializer whose record starts empty at the
urn's initial statistic, the fold's record has the urn's history law over the
list's length. -/
@[trust_claim] theorem foldM_trace_law (R : Realizes e os ov draw inc U S rep)
    (oe : Syntax.FirstOrder element) {initial : Syntax.Core.Code Γ .prob state}
    {ys : Syntax.Core.Val Γ (.list element)}
    (initialI : Safe.FirstOrder.FirstOrderInterpretation e os initial)
    (ysPure : Syntax.Core.Pure ys) (ysSafe : Safe ys Measure.Set.univ)
    (i : Safe.FirstOrder.FirstOrderInterpretation e os
      (Syntax.Core.Code.foldM initial (Realizes.simStep draw inc) ys))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (out : state.denote Carrier.Base.base → List (value.denote Carrier.Base.base))
    (outMeasurable : MeasurableMap os.space (Space.list ov.space) out)
    (out_inc : ∀ s drawn,
      out (inc.eval Carrier.Base.base R.incPure (drawn, s, ρ)) = out s ++ [drawn])
    (fresh : (initialI.kernel ρ).map (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) =
      Measure.dirac (Exchangeable.Urn.traceSpace (U ρ)) ([], (U ρ).init)) :
    (i.kernel ρ).map out outMeasurable =
      ((U ρ).law (S ρ) (U ρ).init
          (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
            (ys.eval Carrier.Base.base ysPure ρ)).length).map
        Exchangeable.toList
        (Exchangeable.toList_measurable ov.space
          (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
            (ys.eval Carrier.Base.base ysPure ρ)).length) := by
  have validMeasurable : (Exchangeable.Urn.traceSpace (U ρ)).Measurable
      (fun trace => (S ρ).Valid trace.2) :=
    Space.second_measurable (Space.list ov.space) (U ρ).statSpace (S ρ).valid_measurable
  have start : (initialI.kernel ρ).AE fun s => (S ρ).Valid (rep ρ s) := by
    refine (Measure.ae_map_iff (fun s => (out s, rep ρ s))
        (Space.pair_measurable outMeasurable (R.rep_measurable ρ)) validMeasurable).mp
      ?_
    rw [fresh]
    exact Measure.dirac_apply_of_not_mem _ _
      ((Exchangeable.Urn.traceSpace (U ρ)).complement validMeasurable)
      (fun invalid => invalid (S ρ).valid_init)
  have traced := R.foldM_trace oe initialI ysPure ysSafe i ρ start out outMeasurable out_inc
  rw [fresh, Measure.dirac_bind, ← Exchangeable.Urn.law_trace] at traced
  have first := congrArg
    (fun law => law.map Prod.fst (Space.first_measurable (Space.list ov.space) (U ρ).statSpace))
    traced
  simp only [Measure.map_comp] at first
  exact first

end Realizes

end RePPL.Ch.Meaning.Fold.Simulate
