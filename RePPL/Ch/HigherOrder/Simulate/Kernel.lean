import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.HigherOrder.Fold
import Problib.Measure.Kernel.FoldList
import Trust.Claim

/-!
# The first-order kernel of a fold

`interpret_foldM` (Fold.lean) reads a fold as its initial law bound against the
ordered quasi-Borel kernel of its step. A first-order fold also has a kernel on
measurable carriers, and `kernel_foldM` states it there: the initial program's
kernel bound against `Kernel.foldList`, the ordered kernel of the step's
first-order kernel at each element of the evaluated list. The list is a value
of the program, read by its raw evaluation at each environment, so one
statement covers every list.

The proof carries the ordered quasi-Borel kernel through `toAtomic` one element
at a time, as `kernel_bind_apply` (FirstOrder.lean) does for one bind.
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

namespace FirstOrderInterpretation

variable {Γ : Ctx} {g : Grade} {state element : Ty} {e : Semantics.FirstOrderContext Γ}
  {os : Semantics.FirstOrder state} {ec : Semantics.FirstOrderContext (element :: state :: Γ)}
  {step : Code (element :: state :: Γ) g state}

/-! The step's carriers are read off its context evidence `ec`: `ec.1` is the
element's carrier and `ec.2.2` the environment's. Carrier evidence is a
proposition, so these agree with any other evidence for the same types. -/

/-- Holding an element and an environment beside a state is measurable. -/
@[trust_claim] theorem stepPoint_measurable (ec : Semantics.FirstOrderContext (element :: state :: Γ))
    (os : Semantics.FirstOrder state) (ρ : Env Semantics.base Γ)
    (y : element.denote Semantics.base) :
    Measure.MeasurableMap os.space ec.space
      (fun s => ((y, s, ρ) : Env Semantics.base (element :: state :: Γ))) :=
  Measure.Space.pair_measurable (Measure.MeasurableMap.constant os.space ec.1.space y)
    (Measure.Space.pair_measurable (Measure.MeasurableMap.identity os.space)
      (Measure.MeasurableMap.constant os.space ec.2.2.space ρ))

/-- A fold step's first-order kernel of the state at one element, with the
environment held fixed. -/
@[trust_claim] noncomputable def stepKernelAt
    (stepI : FirstOrderInterpretation ec os step)
    (ρ : Env Semantics.base Γ) (y : element.denote Semantics.base) :
    Measure.Kernel os.space os.space :=
  stepI.kernel.precomp (fun s => (y, s, ρ)) (stepPoint_measurable ec os ρ y)

/-- One step of the ordered quasi-Borel kernel, read on the carriers, is the
step's first-order kernel at the carried element and state. -/
private theorem stepKernel_read
    (stepI : FirstOrderInterpretation ec os step)
    (ρ : Env Semantics.base Γ) (y : (space element).Carrier) (point : (space state).Carrier) :
    (Fold.stepKernel step stepI.interpretable (ofAtomicEnvironmentHom ec.2.2 ρ) y point).val.map
        (toAtomic os) (toAtomic_measurable os) =
      stepI.stepKernelAt ρ (toAtomic ec.1 y) (toAtomic os point) := by
  show _ = stepI.kernel (toAtomic ec.1 y, toAtomic os point, ρ)
  rw [stepI.kernel_apply, lawMeasure_eq]
  change _ = (Laws.embed g (space state) (interpret step stepI.interpretable
    (ofAtomic ec.1 (toAtomic ec.1 y), ofAtomic os (toAtomic os point),
      ofAtomicEnvironmentHom ec.2.2 ρ))).val.map (toAtomic os) (toAtomic_measurable os)
  rw [ofAtomic_toAtomic, ofAtomic_toAtomic]
  rfl

/-- The ordered quasi-Borel kernel of a host list, read on the carriers, is the
ordered first-order kernel of the carried list. -/
private theorem foldKernel_read
    (stepI : FirstOrderInterpretation ec os step)
    (ρ : Env Semantics.base Γ) (values : List (space element).Carrier)
    (point : (space state).Carrier) :
    (Fold.kernel (Fold.stepKernel step stepI.interpretable (ofAtomicEnvironmentHom ec.2.2 ρ))
        values point).val.map (toAtomic os) (toAtomic_measurable os) =
      Measure.Kernel.foldList (stepI.stepKernelAt ρ) (values.map (toAtomic ec.1))
        (toAtomic os point) := by
  induction values generalizing point with
  | nil =>
      rw [Fold.kernel_nil_apply, QuasiBorel.SFinite.pure_val, Measure.Measure.map_dirac,
        List.map_nil, Measure.Kernel.foldList_nil, Measure.Kernel.deterministic_apply]
  | cons y values induction =>
      rw [Fold.kernel_cons_apply, QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind,
        List.map_cons, Measure.Kernel.foldList_cons, Measure.Kernel.comp_apply,
        ← stepKernel_read stepI ρ y point]
      refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
      refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun other => ?_)
      rw [Measure.Kernel.map_apply, Measure.Kernel.precomp_apply, ← induction other]
      rfl

/-- A fold's first-order kernel is its initial program's kernel bound against
the ordered kernel of the step at each element of the evaluated list. -/
@[trust_claim] theorem kernel_foldM {initial : Code Γ g state} {ys : Val Γ (.list element)}
    (i : FirstOrderInterpretation e os (foldM initial step ys))
    (initialI : FirstOrderInterpretation e os initial)
    (stepI : FirstOrderInterpretation ec os step)
    (ysPure : Pure ys) (ρ : Env Semantics.base Γ) :
    i.kernel ρ = (initialI.kernel ρ).bind
      (Measure.Kernel.foldList (stepI.stepKernelAt ρ) (ys.eval Semantics.base ysPure ρ)) := by
  rw [kernel_apply, lawMeasure_eq, interpret_foldM initial step ys initialI.interpretable
    stepI.interpretable (Interpretable.of_pure ysPure) i.interpretable,
    QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind, initialI.kernel_apply, lawMeasure_eq]
  refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
  refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun point => ?_)
  rw [Measure.Kernel.map_apply, Measure.Kernel.precomp_apply,
    ← toAtomic_interpret_ofAtomic e (Semantics.FirstOrder.list ec.1) ys ysPure
      (Interpretable.of_pure ysPure) ρ]
  exact foldKernel_read stepI ρ _ point

end FirstOrderInterpretation

end RePPL.Ch.HigherOrder
