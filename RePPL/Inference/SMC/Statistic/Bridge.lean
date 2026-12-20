module
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Surface

public import RePPL.Inference.SMC.Statistic.Contract
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # A source program's bridge to the factored source (B1)

A source written elsewhere, such as W2's `filterUpTo`, steps by its own
program. B1 relates it to the factored `Source.step` without erasing labels:
the program's step factors through a labelled step that returns the drawn
label beside the written path (`Factorization.erase`), and at every guarded
reachable path that labelled step is the source's labelled step
(`Factorization.labelled_law`). The source's own labelled step, with its
label erased, is its step (`Witness.labelled_erases`).
-/

namespace RePPL.Inference.SMC.Statistic

open Probability Probability.Measure
open Probability.Real (ENNReal NNReal)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Measurable.Substitution Ch.Meaning.Safe.FirstOrder Ch.Meaning Ch.Surface.Derived.Fold

variable {context : Ctx} {row path stat choice label : Ty}

namespace Source

variable (source : SMC.Statistic.Contract.Source context row path label)

/-- The drawn label beside the written path. -/
def _root_.RePPL.Inference.SMC.Statistic.Contract.Source.labelledValue :
    Val (label :: row :: path :: context) (.product label path) :=
  ch% previous, item, selected ⊢ (selected, source.write)

/-- The source's labelled step: propose, score, and return the label beside
the written path. -/
def _root_.RePPL.Inference.SMC.Statistic.Contract.Source.labelled :
    Code (row :: path :: context) .sfin (.product label path) :=
  ch% do
    let selected ← lift source.choose
    score source.weight
    lift (pure source.labelledValue)

end Source

variable {environment : FirstOrderContext context} {rowType : FirstOrder row}
  {pathType : FirstOrder path} {statType : FirstOrder stat} {choiceType : FirstOrder choice}
  {labelType : FirstOrder label}

namespace Witness

variable {source : SMC.Statistic.Contract.Source context row path label}
  {terms : SMC.Statistic.Contract.Terms context row path stat choice label}
  {rows : Val context (.list row)} {rowsP : Pure rows}
  (witness : SMC.Statistic.Contract.Witness source terms rows rowsP environment rowType pathType
    statType choiceType labelType)

/-- B1: a source program's step factors through a labelled step that is the
source's labelled step at every guarded reachable path. -/
structure _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.Factorization (step : Code (row :: path :: context) .sfin path) where
  /-- The program's step with its drawn label kept. -/
  labelledStep : Code (row :: path :: context) .sfin (.product label path)
  stepI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType step
  labelledI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
    (.product labelType pathType) labelledStep
  sourceI : FirstOrderInterpretation
    (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
    (.product labelType pathType) source.labelled
  /-- Erasing the label gives the program's step. -/
  erase : ∀ point, stepI.kernel point = (labelledI.kernel point).map Prod.snd
    (Space.second_measurable labelType.space pathType.space)
  /-- At every guarded reachable path, the labelled step is the source's. -/
  labelled_law : ∀ ρ visited r rest x, Surface.Derived.ListLaw.denoteDecode base _ (rows.eval base rowsP ρ) = visited ++ r :: rest →
    witness.Reach ρ (r :: rest) x → labelledI.kernel (r, x, ρ) = sourceI.kernel (r, x, ρ)

variable {step : Code (row :: path :: context) .sfin path}

include witness

/-! ### The labelled step's value and guard -/

theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.labelledValue_pure :
    Pure source.labelledValue := by
  simp only [Core.Pure, SMC.Statistic.Contract.Source.labelledValue, Phrase.admitted,
    witness.writeP, Bool.and_true]
  exact labelType.total

/-! ### The factorizations -/

/-- The source's labelled step binds its proposal through the source weight and
the label beside the written path. -/
theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.labelled_factor
    (sourceI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
      (.product labelType pathType) source.labelled)
    (r : row.denote base) (x : path.denote base) (ρ : Env base context) :
    ∃ K : Kernel labelType.space (FirstOrder.product labelType pathType).space,
      sourceI.kernel (r, x, ρ) = (witness.chooseI.kernel (r, x, ρ)).bind K ∧
        ∀ l,
          K l =
            Measure.smul (ENNReal.finite (source.weight.eval base witness.weightP (l, r, x, ρ)))
              (Measure.dirac _ (l, source.write.eval base witness.writeP (l, r, x, ρ))) := by
  have valueWeak : Pure (source.labelledValue.rename (Renaming.weaken .unit)) :=
    (Phrase.admitted_rename _ _).trans witness.labelledValue_pure
  have body : FirstOrderInterpretation
      (FirstOrderContext.cons labelType
        (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)))
      (.product labelType pathType)
      (.bind (left := .sfin) (right := .sfin) (.score source.weight)
        (.lift (.ret (source.labelledValue.rename (Renaming.weaken .unit))))) :=
    (FirstOrderInterpretation.score witness.weightP).bind
      (FirstOrderInterpretation.ret valueWeak).lift
  refine ⟨body.kernel.precomp (fun value => (value, r, x, ρ))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _)),
    ?_, fun l => ?_⟩
  · refine (FirstOrderInterpretation.kernel_bind_apply labelType sourceI body (r, x, ρ)).trans ?_
    rw [FirstOrderInterpretation.kernel_lift_apply]
  · rw [Kernel.precomp_apply]
    refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit body
        (FirstOrderInterpretation.ret valueWeak).lift _).trans
      ?_
    rw [FirstOrderInterpretation.kernel_score_apply _ witness.weightP, Measure.smul_bind,
      Measure.dirac_bind, Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply,
      FirstOrderInterpretation.kernel_ret_eval valueWeak,
      SMC.Statistic.Contract.Witness.eval_weakened _ witness.labelledValue_pure]
    simp only [SMC.Statistic.Contract.Source.labelledValue, phrase_eval, Var.get]

/-- The guarded step, read from the witness. -/
theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.guarded_interpretation :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      (terms.guarded source) :=
  witness.chooseI.lift.bind ((FirstOrderInterpretation.score witness.guardedWeight_pure).bind
    (FirstOrderInterpretation.ret ((Phrase.admitted_rename _ _).trans witness.writeP)).lift)

/-- The source step, read from the witness. -/
theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.step_interpretation :
    FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      source.step :=
  witness.chooseI.lift.bind ((FirstOrderInterpretation.score witness.weightP).bind
    (FirstOrderInterpretation.ret ((Phrase.admitted_rename _ _).trans witness.writeP)).lift)

/-- The source's labelled step with its label erased is the source's step. -/
theorem _root_.RePPL.Inference.SMC.Statistic.Contract.Witness.labelled_erases
    (sourceI : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment))
      (.product labelType pathType) source.labelled)
    (stepS : FirstOrderInterpretation
      (FirstOrderContext.cons rowType (FirstOrderContext.cons pathType environment)) pathType
      source.step)
    (r : row.denote base) (x : path.denote base) (ρ : Env base context) :
    (sourceI.kernel (r, x, ρ)).map Prod.snd
        (Space.second_measurable labelType.space pathType.space) = stepS.kernel (r, x, ρ) := by
  obtain ⟨K, sourceBind, sourcePoint⟩ := witness.labelled_factor sourceI r x ρ
  obtain ⟨H, stepBind, stepPoint⟩ := witness.step_factor stepS r x ρ
  rw [sourceBind, stepBind, Measure.map_bind]
  refine congrArg (Measure.bind _) (Kernel.ext fun l => ?_)
  rw [Kernel.map_apply, sourcePoint, stepPoint, Measure.map_smul, Measure.map_dirac]

end Witness

end RePPL.Inference.SMC.Statistic
