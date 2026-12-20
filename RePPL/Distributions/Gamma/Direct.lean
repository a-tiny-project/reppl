module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
import RePPL.Ch.Syntax.Notation
import Probability.Real.Grind

public import RePPL.Distributions.Gamma.Kernel
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Gamma.Direct

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Meaning
open Probability Probability.Measure Probability.Measure.Real Probability.Real

/-- A source call's single argument remains pure in the call substitution. -/
theorem call_pure {context : Ctx} {argument : context ⊢ ℝ>0} (pure : Pure argument) :
    ∀ {ty : Ty} (boundVar : Var [.real .positive] ty),
      Pure
        ((Assignment.cons argument Assignment.nil).substitution boundVar)
  | _, .head => pure

/-- The direct call substitutes only a pure shape into the certified retry. -/
@[trust_claim] theorem directCall_safe : Safe Code.directCall Set.univ := by
  change Safe (Code.standard.subst (Assignment.cons (Val.var (.tail (.tail .head))) Assignment.nil).substitution) Set.univ
  exact Safe.subst Code.standard _
    (fun boundVar =>
      Safe.of_pure (call_pure (argument := Val.var (.tail (.tail .head))) rfl boundVar) Set.univ)
    Kernel.standard_safe

/-- Boosting changes the pure shape argument, preserving the retry's safety. -/
@[trust_claim] theorem boostCall_safe : Safe Code.boostCall Set.univ := by
  change Safe (Code.standard.subst (Assignment.cons
    (Val.add (d := .positive) (e := .positive) rfl (Val.var (.tail (.tail .head)))
      (Val.rat .positive ⟨1, by decide⟩)) Assignment.nil).substitution) Set.univ
  exact Safe.subst Code.standard _
    (fun boundVar =>
      Safe.of_pure
        (call_pure
          (argument := Val.add (d := .positive) (e := .positive) rfl (Val.var (.tail (.tail .head)))
            (Val.rat .positive ⟨1, by decide⟩))
          rfl boundVar)
        Set.univ)
    Kernel.standard_safe

/-- Dividing a positive draw by its positive rate is a safe return. -/
@[trust_claim] theorem directReturn_safe : Safe Code.directReturn Set.univ :=
  Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _))

/-- The direct branch composes the certified retry with its safe rate change. -/
@[trust_claim] theorem direct_safe : Safe Code.direct Set.univ :=
  Safe.Meaning.bind_safe _ _ directCall_safe directReturn_safe

open Probability.Real.Construction.Dedekind in
/-- A direct call reads Cheng's law at every shape at least one. -/
@[trust_claim] theorem directCall_kernel
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.branchEnvironment (.real .positive)
      Code.directCall)
    (rate shape : base.Refined .positive) (one_le : le one shape.val) :
    reading.kernel ((), (rate, (shape, ()))) = Cheng.standardLaw shape := by
  let substitution : Substitution [.real .positive] [.unit, .real .positive, .real .positive] :=
    (Assignment.cons (Val.var (.tail (.tail .head))) Assignment.nil).substitution
  let source : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment (.real .positive)
      Code.standard := ⟨Kernel.standard_safe⟩
  have images : ∀ {ty : Ty} (boundVar : Var [.real .positive] ty),
      Safe (substitution boundVar) Set.univ := fun boundVar =>
        Safe.of_pure (phrase := substitution boundVar)
          (call_pure (argument := (Val.var (.tail (.tail .head)))) rfl boundVar) Set.univ
  let called := source.subst Cheng.branchEnvironment substitution images
  have same : Code.directCall = Code.standard.subst substitution := rfl
  have kernels := Safe.FirstOrder.FirstOrderInterpretation.kernel_congr reading called same
  refine (congrArg
      (fun kernel : Kernel Cheng.branchEnvironment.space (FirstOrder.real .positive).space =>
        kernel ((), (rate, (shape, ()))))
      kernels).trans
    ?_
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply called source
      (call_pure (argument := (Val.var (.tail (.tail .head)))) rfl) images
      ((), (rate, (shape, ())))).trans
    ?_
  change source.kernel ((Phrase.eval base
    (Val.var (.tail (.tail .head)) : Val [.unit, .real .positive, .real .positive] (.real .positive)) rfl
    ((), (rate, (shape, ()))), ())) = _
  simp only [phrase_eval, Var.get]
  exact Kernel.standard_kernel source shape one_le

open Probability.Real.Construction.Dedekind in
/-- A boost call reads Cheng's law at shape plus one, for every positive shape. -/
@[trust_claim] theorem boostCall_kernel
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.branchEnvironment (.real .positive)
      Code.boostCall)
    (rate shape : base.Refined .positive) :
    reading.kernel ((), (rate, (shape, ()))) =
      (Analysis.Gamma.law (add shape.val (selection.ofRat 1)) one).comap Code.inclusion := by
  let substitution : Substitution [.real .positive] [.unit, .real .positive, .real .positive] :=
    (Assignment.cons (Val.add (d := .positive) (e := .positive) rfl
        (Val.var (.tail (.tail .head))) (Val.rat .positive ⟨1, by decide⟩))
      Assignment.nil).substitution
  let source : Safe.FirstOrder.FirstOrderInterpretation Cheng.shapeEnvironment (.real .positive)
      Code.standard := ⟨Kernel.standard_safe⟩
  have images : ∀ {ty : Ty} (boundVar : Var [.real .positive] ty),
      Safe (substitution boundVar) Set.univ := fun boundVar =>
        Safe.of_pure (phrase := substitution boundVar)
          (call_pure
            (argument := (Val.add (d := .positive) (e := .positive) rfl
              (Val.var (.tail (.tail .head))) (Val.rat .positive ⟨1,
                  by decide⟩)))
            rfl boundVar)
          Set.univ
  let called := source.subst Cheng.branchEnvironment substitution images
  have same : Code.boostCall = Code.standard.subst substitution := rfl
  have kernels := Safe.FirstOrder.FirstOrderInterpretation.kernel_congr reading called same
  refine (congrArg
      (fun kernel : Kernel Cheng.branchEnvironment.space (FirstOrder.real .positive).space =>
        kernel ((), (rate, (shape, ()))))
      kernels).trans
    ?_
  refine (Safe.FirstOrder.FirstOrderInterpretation.kernel_subst_apply called source
      (call_pure
        (argument := (Val.add (d := .positive) (e := .positive) rfl (Val.var (.tail (.tail .head)))
          (Val.rat .positive ⟨1, by decide⟩)))
        rfl)
      images ((), (rate, (shape, ())))).trans
    ?_
  change source.kernel ((Phrase.eval base
    (Val.add (d := .positive) (e := .positive) rfl (Val.var (.tail (.tail .head))) (Val.rat .positive ⟨1, by decide⟩) :
      Val [.unit, .real .positive, .real .positive] (.real .positive)) rfl ((), (rate, (shape, ()))), ())) = _
  simp only [phrase_eval, Var.get, BinaryOp.eval, LiteralForm.denote]
  apply Kernel.standard_kernel source
  show le one (add shape.val (selection.ofRat 1))
  rw [ofRat_one]
  have := shape.property.1
  real_grind

open Probability.Real.Construction.Dedekind in
/-- The direct branch carries Gamma at rate one through division by the rate. -/
@[trust_claim] theorem direct_kernel
    (reading : Safe.FirstOrder.FirstOrderInterpretation Cheng.branchEnvironment (.real .positive)
      Code.direct)
    (rate shape : base.Refined .positive) (one_le : le one shape.val) :
    (reading.kernel ((), (rate, (shape, ())))).map Code.inclusion.function
        Code.inclusion.measurable = Analysis.Gamma.law shape.val rate.val := by
  have divide : MeasurableMap (FirstOrder.real .positive).space (FirstOrder.real .positive).space
      (fun point => BinaryOp.eval base (.div (d := .positive) (e := .positive) rfl) point rate) :=
    MeasurableMap.comp
      (binary_eval_measurable (.div (d := .positive) (e := .positive) rfl) (.real .positive)
        (.real .positive) (.real .positive))
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ rate))
  let tail : Safe.FirstOrder.FirstOrderInterpretation
      (FirstOrderContext.cons (.real .positive) Cheng.branchEnvironment) (.real .positive)
      Code.directReturn := Safe.FirstOrder.FirstOrderInterpretation.ret rfl
  have bound := Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (.real .positive) reading
    tail ((), (rate, (shape, ())))
  rw [directCall_kernel _ rate shape one_le] at bound
  refine Eq.trans
    (congrArg (fun measure => Measure.map measure Code.inclusion.function Code.inclusion.measurable)
      (?_ : _ = (Cheng.standardLaw shape).map
          (fun point => BinaryOp.eval base (.div (d := .positive) (e := .positive) rfl) point rate)
          divide))
    ?_
  · refine bound.trans ?_
    rw [← Measure.bind_deterministic]
    congr 1
    apply Kernel.ext
    intro point
    rw [Kernel.precomp_apply]
    exact (Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval rfl tail _).trans
      (by simp only [phrase_eval, Var.get] <;> rfl)
  refine (Measure.map_comp _ _ _ _ _).trans ?_
  refine Eq.trans ?_
    ((congrArg
        (fun measure =>
          Measure.map measure (fun value => div value rate.val)
            (Analysis.Gamma.div_rate_measurable rate.val))
        (Analysis.Gamma.law_comap_map shape.property one_positive)).trans
      (Analysis.Gamma.law_map_div shape.property rate.property))
  exact (Measure.map_comp (Cheng.standardLaw shape) Code.inclusion.function
    (fun value => div value rate.val) Code.inclusion.measurable
    (Analysis.Gamma.div_rate_measurable rate.val)).symm

end RePPL.Distributions.Gamma.Direct
