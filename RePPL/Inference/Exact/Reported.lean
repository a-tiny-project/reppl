module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Inference.Core.Answer
public import RePPL.Inference.Exact.Church
public import RePPL.Ch.Meaning.Measurable.Evidence
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Reported

open Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Ch.Meaning.Measurable.Evidence
open FirstOrderContext (cons)

variable {α : Type} (source : Space α) {context : Ctx} {ty report : Ty}
  (environment : FirstOrderContext context) (result : FirstOrder ty)
  (reportType : FirstOrder report) (encode : α → Env base context)
  (measurable : MeasurableMap source environment.space encode)

@[implicit_reducible, trust_claim] def reported {X : Type}
    (baseSat : X → Kernel source result.space → Prop)
    (law : X → Kernel source (FirstOrder.product result reportType).space → Prop) :
    Core.Request X :=
  Core.Request.request
    (Church.churchFamily source environment (FirstOrder.product result reportType) .prob encode
      measurable)
    fun target joint =>
      baseSat target (joint.map Prod.fst (Space.first_measurable _ _)) ∧ law target joint

def forgetReport (exhibit : Code context .prob (.product ty report)) : Code context .prob ty :=
  ch% do
    let reported ← exhibit
    pure reported.1

variable {source environment result reportType encode measurable}

theorem forgetReport_kernel {exhibit : Code context .prob (.product ty report)}
    (reading : FirstOrderInterpretation environment (FirstOrder.product result reportType) exhibit)
    (forgotten : FirstOrderInterpretation environment result (forgetReport exhibit)) :
    forgotten.kernel = reading.kernel.map Prod.fst (Space.first_measurable _ _) := by
  have pure : Core.Pure (.projectFirst (.var .head) : Val (.product ty report :: context) ty) := by
    simp only [Core.Pure, Phrase.admitted, Ty.total, result.total, reportType.total, Bool.and_self]
  have returned : FirstOrderInterpretation (cons (FirstOrder.product result reportType) environment)
      result (.ret (.projectFirst (.var .head))) := FirstOrderInterpretation.ret pure
  refine Kernel.ext fun ρ => ?_
  have measured : MeasurableMap (FirstOrder.product result reportType).space result.space
      (fun point =>
        (Phrase.projectFirst (.var .head) : Val (.product ty report :: context) ty).eval base pure
          (point, ρ)) :=
    MeasurableMap.comp
      (valueMeasurable (cons (FirstOrder.product result reportType) environment) result _ pure)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ρ))
  refine (FirstOrderInterpretation.kernel_bind_ret (FirstOrder.product result reportType) pure
      forgotten returned ρ measured).trans
    ?_
  rw [FirstOrderInterpretation.kernel_congr
      (forgotten.source (a := FirstOrder.product result reportType)) reading rfl]
  rw [Kernel.map_apply]
  exact Measure.map_congr_function _ _ _ (funext fun point => by simp only [phrase_eval, Var.get])

@[macro_inline, trust_claim] def reported_fst {X : Type} {S : Core.Answer.Subject X}
    {program : Core.Answer.Src S} {baseSat : X → Kernel source result.space → Prop}
    {law : X → Kernel source (FirstOrder.product result reportType).space → Prop}
    (answer : Core.Answer S
      (reported source environment result reportType encode measurable baseSat law) program) :
    Core.Answer S
      (Core.Request.request (Church.churchFamily source environment result .prob encode measurable)
        baseSat)
      program where
  exhibit := forgetReport answer.exhibit
  holds := by
    obtain ⟨target, joint, denotes, ⟨satisfied, _⟩, reading, realized⟩ := answer.holds
    have forgotten : FirstOrderInterpretation environment result (forgetReport answer.exhibit) :=
      reading.bind (FirstOrderInterpretation.ret
        (by
          simp only [Core.Pure, Phrase.admitted, Ty.total, result.total, reportType.total,
            Bool.and_self]))
    refine ⟨target, joint.map Prod.fst (Space.first_measurable _ _), denotes, satisfied, forgotten,
      ?_⟩
    rw [forgetReport_kernel (result := result) (reportType := reportType) reading forgotten]
    subst realized
    rfl

end RePPL.Inference.Exact.Reported
