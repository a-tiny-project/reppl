module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Fold.TabulateM
public import RePPL.Ch.Meaning.Measurable.Unroll
public import RePPL.Ch.Carrier.Kernel.Refresh
meta import Trust.Claim

@[expose] public section

/-! # The product law of sequential tabulation

The product law in `Fold.TabulateM` holds in every environment. Here the
entry laws are read as first-order kernels. A sequential map has the
kernel of the original map by the same law refinement.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation

open Probability.Measure
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Surface.Derived.TabulateM
open RePPL.Ch.Surface.Derived.Unroll
open RePPL.Ch.Meaning.Measurable.Unroll
open RePPL.Ch.Carrier.Space (FirstOrderContext)

variable {Γ : Ctx} {g : Grade} {e : FirstOrderContext Γ}
  {shape : Shape} {argument ty : Ty} {o : Syntax.FirstOrder ty}

section
variable {entry : Code (.index shape :: Γ) g ty} {initial : Val Γ (.tensor shape ty)}

/-- A sequence at one grade binds its source's kernel through its body's. -/
private theorem kernel_seq_apply
    {first : Ty} (a : Syntax.FirstOrder first) {source : Code Γ g first}
    {continuation : Code (first :: Γ) g ty}
    (i : FirstOrderInterpretation e o (Surface.Derived.Fold.seq source continuation))
    (s : FirstOrderInterpretation e a source)
    (k : FirstOrderInterpretation (FirstOrderContext.cons a e) o continuation)
    (ρ : Env Carrier.Base.base Γ) :
    i.kernel ρ =
      (s.kernel ρ).bind (k.kernel.precomp (fun value => (value, ρ))
        (Space.pair_measurable (MeasurableMap.identity a.space)
          (MeasurableMap.constant a.space e.space ρ))) := by
  cases g <;> exact kernel_bind_apply a i k ρ

/-- A lane step draws the entry at its index and writes the draw into that lane. -/
@[trust_claim] theorem kernel_tabulateM_step
    (atIndex : FirstOrderInterpretation (FirstOrderContext.cons (.index shape) e) o entry)
    (i : FirstOrderInterpretation
      (FirstOrderContext.cons (.index shape) (FirstOrderContext.cons (.tensor shape o) e))
      (.tensor shape o) (step entry))
    (lane : Shape.Index shape) (table : Shape.Index shape → ty.denote Carrier.Base.base)
    (ρ : Env Carrier.Base.base Γ) :
    i.kernel (lane, table, ρ) =
      (atIndex.kernel (lane, ρ)).map (Kernel.Site.replace table lane)
        (Kernel.Site.replace_value_measurable
          (spaces := fun _ : Shape.Index shape => o.space) table lane) := by
  let ec := FirstOrderContext.cons (.index shape) (FirstOrderContext.cons (.tensor shape o) e)
  have read : FirstOrderInterpretation ec o (entry.rename (atLane (ty := ty))) :=
    ⟨Safe.rename _ _ atIndex.safe⟩
  have written : FirstOrderInterpretation (FirstOrderContext.cons o ec) (.tensor shape o)
      (Surface.Derived.Fold.unit (grade := g) (write (context := Γ) (shape := shape) (ty := ty))) :=
    ⟨Fold.Rule.Fold.unit_safe Fold.TabulateM.write_safe⟩
  refine (kernel_seq_apply o i read written (lane, table, ρ)).trans ?_
  rw [kernel_rename_apply read atIndex]
  delta atLane
  rw [Syntax.Binding.Renaming.eval_lift, Syntax.Binding.Renaming.eval_weaken]
  refine Eq.trans ?_ (Measure.bind_deterministic _ _ _)
  refine congrArg (Measure.bind _) (Kernel.ext fun value => ?_)
  have result := write_eval lane (write_pure (context := Γ) o) value table ρ
  cases g
  · exact (kernel_ret_eval (write_pure o) written (value, lane, table, ρ)).trans
      (congrArg (Measure.dirac _) result)
  · exact (kernel_lift_apply written (value, lane, table, ρ)).trans
      ((kernel_ret_eval (write_pure o) _ (value, lane, table, ρ)).trans
        (congrArg (Measure.dirac _) result))

private theorem startSafe {e : Code (.index shape :: Γ) g ty}
    (safe : Safe (tabulateM e initial) Set.univ) : Safe initial Set.univ := by
  have h := safe.foldM_initial
  cases g
  · exact h.ret_value
  · exact h.lift_body.ret_value

/-- Sequential tabulation has the product kernel of its entries at every input. -/
@[trust_claim] theorem kernel_tabulateM
    (i : FirstOrderInterpretation e (.tensor shape o) (tabulateM entry initial))
    (atIndex : FirstOrderInterpretation (FirstOrderContext.cons (.index shape) e) o entry) :
    let family := fun lane : Shape.Index shape =>
      atIndex.graded.precomp (fun ρ => (lane, ρ))
        (Kernel.pair_left_measurable (source := (Syntax.FirstOrder.index shape).space)
          (target := e.space) lane)
    i.kernel = (Carrier.Kernel.GradedKernel.product shape family).kernel := by
  intro family
  apply Kernel.ext
  intro ρ
  rw [kernel_apply, FirstOrder.Values.lawMeasure_eq,
    Fold.TabulateM.tabulateM_embed atIndex.safe (startSafe i.safe) i.safe,
    Probability.QuasiBorel.SFinite.map_val, Measure.map_comp]
  refine FirstOrder.ProductRead.product_entries_read (FirstOrder.Values.toAtomic_measurable o) _ ρ _
    _ _ fun index => ?_
  change _ = atIndex.kernel (index, ρ)
  rw [kernel_apply, FirstOrder.Values.lawMeasure_eq]
  rfl

end

variable {values : Val Γ (.tensor shape argument)}
  {body : Code (argument :: Γ) g ty}

/-- An unrolled `vmap` is first-order when the body is and the values and seed are pure. -/
@[trust_claim] theorem unrolled
    (a : Syntax.FirstOrder argument) (valuesPure : Pure values)
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons a e) o body)
    {initial : Val Γ (.tensor shape ty)} (initialPure : Pure initial) :
    FirstOrderInterpretation e (.tensor shape o) (Surface.Derived.Unroll.unroll values body initial) :=
  ⟨Fold.TabulateM.tabulateM_safe
    (Fold.TabulateM.indexed_safe (Safe.of_pure (phrase := values) valuesPure _) bodyMeaning.safe)
    (Safe.of_pure initialPure _)⟩

/-- A `vmap` and its sequential tabulation have one kernel at any readings of the two. -/
@[trust_claim] theorem kernel_unrolled
    (a : Syntax.FirstOrder argument) {initial : Val Γ (.tensor shape ty)}
    (i : FirstOrderInterpretation e (.tensor shape o) (Surface.Derived.Unroll.unroll values body initial))
    (v : FirstOrderInterpretation e (.tensor shape o) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (FirstOrderContext.cons a e) o body)
    (valuesPure : Pure values) : i.kernel = v.kernel := by
  have same := Fold.TabulateM.unroll_lawRefines
    (Safe.of_pure (phrase := values) valuesPure _) bodyMeaning.safe (startSafe i.safe)
  obtain ⟨_, equal⟩ := same.kernel v
  exact Kernel.ext equal

end RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
