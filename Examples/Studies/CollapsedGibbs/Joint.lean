module

public import Examples.Studies.CollapsedGibbs.Church

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.CollapsedGibbs.Joint

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.FirstOrder.Values
open Probability Probability.Real Probability.Measure Probability.Discrete
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

variable {n : Nat} {context : Ctx} {result : Ty}
  (c : Likelihood.KeyCertificate context (n + 1) result)

theorem site_invariant_listed {θ d : Rat} (environment : Carrier.Space.FirstOrderContext context)
    (massPure : Pure c.mass)
    (regime : 0 ≤ selection.ofRat d ∧
      selection.ofRat d < 1 ∧
      -selection.ofRat d < selection.ofRat θ)
    (raw : Env Carrier.Base.base context) (i : Fin (n + 1))
    (measurable : MeasurableMap (Syntax.FirstOrder.list .nat).space
      (Carrier.Space.FirstOrderContext.cons (.list .nat) environment).space
      (fun value => (value, raw))) :
    Inference.KernelInvariant
      ((Target.target c (ofAtomicEnvironmentHom environment raw) (selection.ofRat θ)
          (selection.ofRat d)).map
        Church.listOf Church.listOf_measurable)
      ((Church.siteReading environment n i θ d c.mass massPure).kernel.precomp
        (fun value => (value, raw)) measurable) := by
  have lifted :
      ((Church.siteReading environment n i θ d c.mass massPure).kernel.precomp
              (fun value => (value, raw)) measurable).precomp
            Church.listOf Church.listOf_measurable =
          (Church.slice environment
              (Church.siteReading environment n i θ d c.mass massPure).kernel raw).map
            Church.listOf Church.listOf_measurable := Kernel.ext fun z => by
    show (Church.siteReading environment n i θ d c.mass massPure).kernel
        (Church.listOf z, raw) =
      (((Church.siteReading environment n i θ d c.mass massPure).kernel
            (Church.listOf z, raw)).map
          _ _).map
        _ _
    rw [Measure.map_comp]
    exact (Measure.map_id _).symm.trans
      (Measure.map_congr_function _ _ _ (funext fun labels => (Church.listOf_decode labels).symm))
  unfold Inference.KernelInvariant
  rw [Measure.bind_map, lifted, ← Measure.map_bind]
  exact congrArg (fun law => law.map Church.listOf Church.listOf_measurable)
    (Church.site_invariant environment n i θ d c massPure regime raw)

end Examples.Studies.CollapsedGibbs.Joint
