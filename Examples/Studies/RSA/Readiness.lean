module
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

public import Examples.Studies.RSA.Laws

@[expose] public section

set_option autoImplicit false

open Examples.Studies.RSA.Laws

namespace Examples.Studies.RSA.Readiness

open RePPL

open Ch Ch.Syntax.Core Ch.Carrier.Base Ch.Meaning.FirstOrder.MemoCache Ch.Meaning.FirstOrder.MemoProduct Ch.Meaning.FirstOrder.ProductRead Ch.Meaning.FirstOrder.Values Ch.Meaning.Fix.StateLoop Ch.Meaning.Fold.Rule Ch.Meaning.Measurable.Evidence Ch.Meaning.Retry.BoundedAttempt Ch.Meaning.Retry.Kernel Ch.Meaning.Retry.Rule Ch.Meaning.Retry.Within Ch.Meaning.Retry.WithinKernel Ch.Meaning.Rewrite Ch.Meaning.Safe Ch.Meaning Ch.Meaning.Safe.Call Ch.Meaning.Safe.Cast Ch.Meaning.Safe.Compare Ch.Meaning.Safe.Equations Ch.Meaning.Safe.FirstOrder Ch.Meaning.Safe.List Ch.Meaning.Safe.Meaning Ch.Meaning.Safe.Normalize Ch.Meaning.Safe.Promote Ch.Meaning.Safe.Region Ch.Meaning.Safe.Relation Ch.Meaning.Safe.Rules Ch.Meaning.Safe.Substitution Ch.Meaning.Safe.Tactic Ch.Meaning.Safe.TacticAttr Ch.Meaning.Safe.Values Ch.Meaning.Space.Atoms Ch.Meaning.Space.Countable Ch.Meaning.Space.Laws Ch.Meaning.Space.Memo Ch.Meaning.Space.Monad Ch.Meaning.Space.Operations Ch.Meaning.Space.Primitive Ch.Meaning.Space.Relation Ch.Meaning.Space.Renaming Ch.Meaning.Space.Support Ch.Meaning.Space.Tensor Ch.Meaning.Space.Traversal Ch.Meaning.Space.Types Ch.Meaning.Space.Values Ch.Surface.Derived.BoundedAttempt Ch.Surface.Derived.Fold Ch.Surface.Derived.Retry Ch.Surface.Derived.RetryWithin Ch.Meaning.Space.Comparison Inference.Exact.Enumerate.ListOps Inference.Exact.Inner.Runtime Probability.Measure Probability.Real

theorem pragmaticHeard_runtime_readout (ops : Carrier) (state word : Bool) :
    ((discretePointCode ops .bool (speakerEmission ops).val (.bool word)).eval base
        (discretePointCode_pure ops .bool (speakerEmission ops).property.pure rfl) (state, ())) =
      pragmaticHeard.eval base pragmaticHeard_pure (state, word, ()) := by
  obtain ⟨reading, law⟩ := speaker_readout ops (.bool word) rfl
  have runtime := law (state, ())
  simp only [phrase_eval, LiteralForm.denote] at runtime
  rw [speaker_point reading state word] at runtime
  rw [pragmaticHeard_eval]
  exact ENNReal.finite_injective runtime

end Examples.Studies.RSA.Readiness
