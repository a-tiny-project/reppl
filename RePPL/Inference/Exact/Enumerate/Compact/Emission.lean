module
import RePPL.Ch.Meaning.Safe.TacticAttr
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Inference.Exact.Enumerate.Compact
public import RePPL.Inference.Exact.Enumerate.Walk.Basic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Compact

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Meaning.FirstOrder.MemoCache Ch.Meaning.FirstOrder.MemoProduct Ch.Meaning.FirstOrder.ProductRead Ch.Meaning.FirstOrder.Values Ch.Meaning.Fix.StateLoop Ch.Meaning.Fold.Rule Ch.Meaning.Measurable.Evidence Ch.Meaning.Retry.BoundedAttempt Ch.Meaning.Retry.Kernel Ch.Meaning.Retry.Rule Ch.Meaning.Retry.Within Ch.Meaning.Retry.WithinKernel Ch.Meaning.Rewrite Ch.Meaning.Safe Ch.Meaning Ch.Meaning.Safe.Cast Ch.Meaning.Safe.Compare Ch.Meaning.Safe.Equations Ch.Meaning.Safe.FirstOrder Ch.Meaning.Safe.List Ch.Meaning.Safe.Meaning Ch.Meaning.Safe.Normalize Ch.Meaning.Safe.Promote Ch.Meaning.Safe.Region Ch.Meaning.Safe.Relation Ch.Meaning.Safe.Rules Ch.Meaning.Safe.Substitution Ch.Meaning.Safe.TacticAttr Ch.Meaning.Safe.Values Ch.Meaning.Space.Atoms Ch.Meaning.Space.Countable Ch.Meaning.Space.Laws Ch.Meaning.Space.Memo Ch.Meaning.Space.Monad Ch.Meaning.Space.Operations Ch.Meaning.Space.Primitive Ch.Meaning.Space.Relation Ch.Meaning.Space.Renaming Ch.Meaning.Space.Support Ch.Meaning.Space.Tensor Ch.Meaning.Space.Traversal Ch.Meaning.Space.Types Ch.Meaning.Space.Values Ch.Surface.Derived.BoundedAttempt Ch.Surface.Derived.Fold Ch.Surface.Derived.Retry Ch.Surface.Derived.RetryWithin Ch.Meaning.Space.Comparison Probability.Measure Probability.Real

variable {context : Ctx} {ty : Ty}

def compactEmission (equality : Equality ty)
    (code : Val context (Walk.Accum ListOps.listCarrier ty)) :
    Val context (Walk.Accum ListOps.listCarrier ty) :=
  let rows : Val
      (RuntimeTable.Entries ty :: .real .nonneg :: Walk.Accum ListOps.listCarrier ty :: context)
      (RuntimeTable.Entries ty) := ch% run, weight, rest ⊢ run weight rest
  ch% (fun (run : Walk.Accum ListOps.listCarrier ty) (weight : ℝ≥0) (rest : RuntimeTable.Entries ty) =>
    compactCode equality rows) code

theorem compactEmission_pure (equality : Equality ty) (total : ty.total = true)
    {code : Val context (Walk.Accum ListOps.listCarrier ty)} (pure : Syntax.Core.Pure code) :
    Syntax.Core.Pure (compactEmission equality code) := by
  have body :=
    compactCode_pure equality total
      (rows := (ch% run, weight, rest ⊢ run weight rest : Val
        (RuntimeTable.Entries ty :: .real .nonneg :: Walk.Accum ListOps.listCarrier ty :: context)
        (RuntimeTable.Entries ty)))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total, ListOps.listCarrier])
  simp only [Syntax.Core.Pure] at pure body ⊢
  simpa only [compactEmission, Phrase.admitted, total_reads, total, ListOps.listCarrier,
    Bool.true_and, Bool.and_true] using Bool.and_eq_true_iff.mpr (And.intro body pure)

theorem compactEmission_eval (equality : Equality ty) (total : ty.total = true)
    {code : Val context (Walk.Accum ListOps.listCarrier ty)} (pure : Syntax.Core.Pure code)
    (input : Env base context) (weight : NNReal)
    (rows : (ListOps.listCarrier.Rows ty).denote base) :
    (compactEmission equality code).eval base (compactEmission_pure equality total pure) input
        weight rows =
      Surface.Derived.ListLaw.denoteEncode base (.product ty (.real .nonneg))
        (compact semanticSame
          (Surface.Derived.ListLaw.denoteDecode base _
            (code.eval base pure input weight rows))) := by
  unfold compactEmission
  simp only [phrase_eval, Ty.share]
  exact (compactCode_eval equality total
      (rows := (ch% run, weight, rest ⊢ run weight rest : Val
        (RuntimeTable.Entries ty :: .real .nonneg :: Walk.Accum ListOps.listCarrier ty :: context)
        (RuntimeTable.Entries ty)))
      (by simp [Syntax.Core.Pure, Phrase.admitted, total_reads, total, ListOps.listCarrier])
      (rows, weight, code.eval base pure input, input)).trans
    (by simp only [phrase_eval, Var.get])

@[trust_claim] theorem emits_compact {grade : Grade} {source : Code context grade ty}
    {code : Val context (Walk.Accum ListOps.listCarrier ty)} (equality : Equality ty)
    (total : ty.total = true) (emits : Walk.Emits ListOps.listCarrier source code) :
    Walk.Emits ListOps.listCarrier source (compactEmission equality code) := by
  refine ⟨compactEmission_pure equality total emits.pure, fun environment result => ?_⟩
  obtain ⟨meaning, law⟩ := emits.sound environment result
  refine ⟨meaning, fun input weight rows => ?_⟩
  have evaluated := compactEmission_eval equality total emits.pure input weight rows
  refine (congrArg (fun table => RuntimeTable.measure result.space (ListOps.listCarrier.read table))
      evaluated).trans
    ?_
  simp only [ListOps.listCarrier, ListOps.listRead_eq, Surface.Derived.ListLaw.denoteDecode_encode]
  rw [measure_compact result.space semanticSame
      (fun left right => (semanticSame_iff left right).mp)]
  simpa only [ListOps.listCarrier, ListOps.listRead_eq] using law input weight rows

end RePPL.Inference.Exact.Enumerate.Compact
