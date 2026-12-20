module

public import RePPL.Inference.MCMC.Invariant.Law
public import RePPL.Inference.Weighted.Law
public import RePPL.Ch.Meaning.Retry.Kernel
meta import Trust.Claim
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-!
# Encoded invariant kernels, read at the law

`toLaw` and `ofLaw` are migration scaffolding: they go when the encoded
invariant answer does.

The encoded kernel answer (`Algorithms.Requests.ChurchInvariantAnswer`) is the
law request `Invariant.Law.invariantAt` at first-order parameters and a
first-order current type: `toLaw` and `ofLaw` carry an answer between the two
with the same code. They meet at `kernelInvariant_iff`: a law's measure on the
first-order carrier is invariant under the kernel's section exactly when the
law is fixed by binding the section's law. That equivalence is how a proof at
the law reaches a kernel theorem, and it stays.
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Kernel

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw invariantAt)

variable {Γ : Ch.Syntax.Core.Ctx} {g : Ch.Syntax.Type.Grade} {τ : Ch.Syntax.Type.Ty}
  {e : Ch.Carrier.Space.FirstOrderContext Γ} {o : Ch.Syntax.FirstOrder τ}
  {p : Ch.Syntax.Core.Code Γ g τ} {α : Type} {source : Measure.Space α}
  {encode : α → Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ}
  {measurable : Measure.MeasurableMap source e.space encode}

/-- On a first-order carrier, a law's measure is invariant under a kernel
program's section exactly when binding the section's law fixes the law. -/
@[trust_claim] theorem kernelInvariant_iff
    (law : (Ch.Meaning.Space.Monad.laws .sfin (space τ)).Carrier)
    {code : Ch.Syntax.Core.Code (τ :: Γ) .prob τ}
    (step : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons o e) o code)
    (raw : Ch.Syntax.Core.Env Ch.Carrier.Base.base Γ) :
    Probability.Inference.KernelInvariant (Ch.Meaning.FirstOrder.Values.lawMeasure .sfin o law)
        (Exact.Weighting.sectionAt step.kernel raw) ↔
      SFinite.bind law
          (sectionLaw (Hom.comp (Laws.embed .prob (space τ)) (meaning code step.safe))
            (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e raw)) = law := by
  have reading := Ch.Meaning.Retry.Kernel.lawMeasure_bind_reading o o law
    (sectionLaw (Hom.comp (Laws.embed .prob (space τ)) (meaning code step.safe))
      (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e raw))
    (Exact.Weighting.sectionAt step.kernel raw) fun value => by
      rw [Exact.Weighting.sectionAt_apply,
        Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
      rfl
  constructor
  · intro invariant
    apply Ch.Meaning.FirstOrder.Values.lawMeasure_injective .sfin o
    rw [reading]
    exact invariant
  · intro fixed
    unfold Probability.Inference.KernelInvariant
    rw [← reading, fixed]

/-- A first-order kernel's section at a value's carrier point is the measure
of its law's section at the value. -/
@[trust_claim] theorem sectionAt_toAtomic {code : Code (τ :: Γ) .prob τ}
    (step : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons o e) o code)
    (raw : Env Ch.Carrier.Base.base Γ) (value : (space τ).Carrier) :
    Exact.Weighting.sectionAt step.kernel raw (Ch.Meaning.Space.Comparison.toAtomic o value) =
      Ch.Meaning.FirstOrder.Values.lawMeasure .sfin o
        (sectionLaw (Hom.comp (Laws.embed .prob (space τ)) (meaning code step.safe))
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e raw) value) := by
  have each : Exact.Weighting.sectionAt step.kernel raw
        (Ch.Meaning.Space.Comparison.toAtomic o value) =
      Ch.Meaning.FirstOrder.Values.lawMeasure .sfin o
        (sectionLaw (Hom.comp (Laws.embed .prob (space τ)) (meaning code step.safe))
          (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e raw)
          (Ch.Meaning.Space.Comparison.ofAtomic o
            (Ch.Meaning.Space.Comparison.toAtomic o value))) := by
    rw [Exact.Weighting.sectionAt_apply,
      Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
    rfl
  rw [Ch.Meaning.Space.Comparison.ofAtomic_toAtomic] at each
  exact each

/-- An encoded invariant kernel is a law answer at the environments its
encoding reaches, with the same code. -/
@[macro_inline, trust_claim] def toLaw
    (answer : RePPL.Inference.MCMC.Request.ChurchInvariantAnswer source e o encode measurable p) :
    Core.Law.LawAnswer
      (invariantAt (Exact.Encoded.lawEncoding measurable) τ) p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨program, kernel, ⟨_, invariant⟩, ⟨step, sections⟩⟩ := Exact.Plan.law_view answer
    refine ⟨_, _, Core.Law.lawDenotation p program.safe, fun parameter => ?_, ⟨step.safe, rfl⟩⟩
    have held := invariant parameter
    rw [← sections parameter, Measure.Kernel.precomp_apply,
      Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
      ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed] at held
    exact (kernelInvariant_iff _ step (encode parameter)).mp held

/-- A law answer at the environments a first-order encoding reaches is an
encoded invariant kernel, with the same code. -/
@[macro_inline, trust_claim] def ofLaw
    (answer : Core.Law.LawAnswer
      (invariantAt (Exact.Encoded.lawEncoding measurable) τ) p) :
    RePPL.Inference.MCMC.Request.ChurchInvariantAnswer source e o encode measurable p where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨sourceSafe, target⟩ :=
      (Core.Law.sem_churchLaw_iff p answer.target).mp answer.denotation
    obtain ⟨stepSafe, law⟩ := answer.realization
    have satisfied := answer.satisfaction
    rw [target, law] at satisfied
    let program : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p := ⟨sourceSafe⟩
    let step : Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
        (Ch.Carrier.Space.FirstOrderContext.cons o e) o answer.exhibit := ⟨stepSafe⟩
    refine Exact.Plan.law_view_of program
      ⟨fun parameter => Exact.Weighting.sectionAt step.kernel (encode parameter),
        ⟨fun parameter point => ?_, fun parameter => ?_⟩, step, fun _ => rfl⟩
    · rw [Exact.Weighting.sectionAt_apply]
      exact step.kernel_isProbability _
    · rw [Measure.Kernel.precomp_apply,
        Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
        ← Ch.Meaning.FirstOrder.Values.lawMeasure_embed]
      exact (kernelInvariant_iff _ step (encode parameter)).mpr (satisfied parameter)

end RePPL.Inference.MCMC.Invariant.Kernel
