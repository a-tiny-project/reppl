module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Exact.Enumerate.Invariant
public import RePPL.Inference.Exact.Enumerate.Partition

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Enumerate.Invariant.Partition

open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type

variable (interpretation : Base) {context : Ctx} {ty : Ty}

theorem dropFour {a b c d : Ty} (input : Env interpretation context) (av : a.denote interpretation)
    (bv : b.denote interpretation) (cv : c.denote interpretation) (dv : d.denote interpretation) :
    Renaming.eval interpretation
        (Renaming.skip d (Renaming.skip c (Renaming.skip b (Renaming.weaken a))))
        (dv, cv, bv, av, input) = input := by
  apply Env.ext
  intro ty boundVar
  simp only [Renaming.eval, Var.get_tabulate, Renaming.skip, Renaming.weaken, Var.get]

abbrev Width (lower upper : interpretation.Refined .unitInterval) :
    interpretation.Refined .nonneg :=
  ⟨interpretation.clamp (interpretation.sub upper.val lower.val), interpretation.clamp_mem _⟩

def PartitionHolds (inputs : Env interpretation context → Prop)
    (point : ty.denote interpretation → Prop)
    (endpoint : interpretation.Refined .unitInterval → Prop) : Partition context ty → Prop
  | .leaf value => ∀ input, inputs input → point (value.1.eval interpretation value.2 input)
  | .branch threshold below above =>
      (∀ input, inputs input → endpoint (threshold.1.eval interpretation threshold.2 input)) ∧
        PartitionHolds inputs point endpoint below ∧
        PartitionHolds inputs point endpoint above

theorem partition_leaf_eval (total : ty.total = true)
    (value : {value : Val context ty // Syntax.Core.Pure value})
    (input : Env interpretation context) (lower upper : interpretation.Refined .unitInterval)
    (factor : interpretation.Refined .nonneg)
    (rest : (RuntimeTable.Entries ty).denote interpretation) :
    ((Partition.leaf value).code ListOps.listCarrier).eval interpretation
        ((Partition.leaf value).code_pure ListOps.listCarrier total) input lower upper factor rest =
      Surface.Derived.ListLaw.denoteEncode interpretation (.product ty (.real .nonneg))
        ((value.1.eval interpretation value.2 input,
            Product interpretation factor (Width interpretation lower upper)) ::
          Read interpretation rest) := by
  have dropped := dropFour interpretation (a := .real .unitInterval) (b := .real .unitInterval)
    (c := .real .nonneg) (d := ListOps.listCarrier.Rows ty) input lower upper factor rest
  simp only [Partition.code, phrase_eval, Ty.share]
  refine (Surface.Derived.ListLaw.eval_consValue interpretation _ _).trans ?_
  simp only [phrase_eval, Var.get, UnaryOp.eval, BinaryOp.eval, Phrase.eval_rename, JDen.comap,
    dropped]

theorem partition {inputs : Env interpretation context → Prop}
    {point : ty.denote interpretation → Prop}
    {endpoint : interpretation.Refined .unitInterval → Prop}
    {weight : interpretation.Refined .nonneg → Prop} (total : ty.total = true)
    (tree : Partition context ty) (valid : PartitionHolds interpretation inputs point endpoint tree)
    (width : ∀ lower upper,
      endpoint lower → endpoint upper → weight (Width interpretation lower upper))
    (multiply : ∀ left right,
      weight left → weight right → weight (Product interpretation left right))
    (input : Env interpretation context) (inputValid : inputs input)
    (lower upper : interpretation.Refined .unitInterval) (lowerValid : endpoint lower)
    (upperValid : endpoint upper) (factor : interpretation.Refined .nonneg)
    (factorValid : weight factor) (rest : (RuntimeTable.Entries ty).denote interpretation)
    (restValid : Holds point weight (Read interpretation rest)) :
    Holds point weight
      (Read interpretation
        ((tree.code ListOps.listCarrier).eval interpretation
          (tree.code_pure ListOps.listCarrier total) input lower upper factor rest)) := by
  induction tree generalizing lower upper rest with
  | leaf value =>
      rw [partition_leaf_eval interpretation total, Read,
        Surface.Derived.ListLaw.denoteDecode_encode]
      exact holds_cons
        ⟨valid input inputValid,
          multiply factor (Width interpretation lower upper) factorValid
            (width lower upper lowerValid upperValid)⟩
        restValid
  | branch threshold below above first second =>
      have boundary := valid.1 input inputValid
      have first := first valid.2.1
      have second := second valid.2.2
      have dropped := dropFour interpretation (a := .real .unitInterval) (b := .real .unitInterval)
        (c := .real .nonneg) (d := ListOps.listCarrier.Rows ty) input lower upper factor rest
      simp only [Partition.code, phrase_eval, Ty.share, Var.get, BinaryOp.eval, Phrase.eval_rename,
        JDen.comap, dropped]
      cases low : interpretation.lt lower.val (threshold.1.eval interpretation threshold.2 input).val <;>
        cases high : interpretation.lt upper.val (threshold.1.eval interpretation threshold.2 input).val <;>
        exact first _ _ lowerValid
          (by assumption) _ (second _ _ (by assumption) upperValid rest restValid)

theorem partition_emission {inputs : Env interpretation context → Prop}
    {point : ty.denote interpretation → Prop}
    {endpoint : interpretation.Refined .unitInterval → Prop}
    {weight : interpretation.Refined .nonneg → Prop} (total : ty.total = true)
    (tree : Partition context ty) (valid : PartitionHolds interpretation inputs point endpoint tree)
    (width : ∀ lower upper,
      endpoint lower → endpoint upper → weight (Width interpretation lower upper))
    (multiply : ∀ left right,
      weight left → weight right → weight (Product interpretation left right))
    (zero : endpoint (LiteralForm.denote interpretation (place := .top) (.real .unitInterval)
      (⟨0, rfl⟩ : RatIn .unitInterval)))
    (one : endpoint (LiteralForm.denote interpretation (place := .top) (.real .unitInterval)
      (⟨1, rfl⟩ : RatIn .unitInterval))) :
    Preserves interpretation inputs point weight (tree.emission ListOps.listCarrier)
      (tree.emission_pure ListOps.listCarrier total) := by
  intro input inputValid factor factorValid rest restValid
  simpa only [Partition.emission, phrase_eval, Ty.share] using partition interpretation total tree
    valid width multiply input inputValid _ _ zero one factor factorValid rest restValid

end RePPL.Inference.Exact.Enumerate.Invariant.Partition
