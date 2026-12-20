module

public import RePPL.Ch.Carrier.Kernel.Reduction
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.Exact.Forms.MonteCarlo
public import Probability.Inference.Stein
import RePPL.Ch.Surface
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Stein

open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Measure
open Probability.Measure.Real
open Probability.Analysis
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open Probability.Inference.Stein
open RePPL.Ch
open RePPL.Ch.Syntax
open RePPL.Ch.Syntax.Binding
open RePPL.Ch.Syntax.Core
open RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base
open RePPL.Ch.Carrier.Kernel
open RePPL.Ch.Carrier.Reduce
open RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Meaning.Measurable.Substitution
open RePPL.Ch.Meaning.Safe.FirstOrder
open RePPL.Inference.Exact.Forms.MonteCarlo

/-- Lift any binary certified real integral over `family i ⊗ family j` (`i ≠ j`)
onto the shaped product kernel `GradedKernel.product shape family`. -/
@[trust_claim] theorem hasRealIntegral_product_pair
    {carrier result : Type} {source : Space carrier} {target : Space result}
    (shape : Shape) (family : Shape.Index shape → GradedKernel source target .prob)
    {first second : Shape.Index shape} (distinct : first ≠ second)
    (input : carrier) {function : result × result → Carrier} {value : Carrier}
    (integral : HasRealIntegral
      (Measure.prod ((family first).kernel input) ((family second).kernel input)
        ((family second).sfinite.measure input))
      function value) :
    HasRealIntegral ((GradedKernel.product shape family).kernel input)
      (fun table => function (table first, table second)) value := by
  obtain ⟨parts, same⟩ := integral
  have pairMeas : MeasurableMap (Space.pi fun _ : Shape.Index shape => target)
      (Space.product target target) (fun table => (table first, table second)) :=
    Space.pair_measurable
      (Space.coordinate_measurable (fun _ : Shape.Index shape => target) first)
      (Space.coordinate_measurable (fun _ : Shape.Index shape => target) second)
  refine ⟨{ positive := fun table => parts.positive (table first, table second)
            negative := fun table => parts.negative (table first, table second)
            positive_measurable := ENNRealMeasurable.comp
              (map := fun pair => ENNReal.finite (parts.positive pair))
              parts.positive_measurable pairMeas
            negative_measurable := ENNRealMeasurable.comp
              (map := fun pair => ENNReal.finite (parts.negative pair))
              parts.negative_measurable pairMeas
            decomposition := fun table => parts.decomposition (table first, table second)
            positiveMass := parts.positiveMass
            negativeMass := parts.negativeMass
            positive_integral :=
              (GradedKernel.lintegral_product_pair shape family first second distinct input _
                parts.positive_measurable).trans
                ((lintegral_prod ((family first).kernel input) ((family second).kernel input)
                  ((family second).sfinite.measure input) parts.positive_measurable).symm.trans
                  parts.positive_integral)
            negative_integral :=
              (GradedKernel.lintegral_product_pair shape family first second distinct input _
                parts.negative_measurable).trans
                ((lintegral_prod ((family first).kernel input) ((family second).kernel input)
                  ((family second).sfinite.measure input) parts.negative_measurable).symm.trans
                  parts.negative_integral) }, same⟩

/-- Substitution feeding `(draws[i], draws[j])` into a binary kernel `Val (ty :: ty :: context) ℝ`. -/
def pairEntrySub {context : Ctx} {ty : Ty} (count : Nat) :
    Substitution (ty :: ty :: context)
      (.index [count] :: .index [count] :: .tensor [count] ty :: context)
  | _, .head => ch% samples, i, j ⊢ samples[j]
  | _, .tail .head => ch% samples, i, j ⊢ samples[i]
  | _, .tail (.tail v) => .var (.tail (.tail (.tail v)))

/-- Substitution feeding `(draws[i], draws[i])` into a binary kernel `Val (ty :: ty :: context) ℝ`. -/
def diagEntrySub {context : Ctx} {ty : Ty} (count : Nat) :
    Substitution (ty :: ty :: context)
      (.index [count] :: .tensor [count] ty :: context)
  | _, .head => ch% samples, i ⊢ samples[i]
  | _, .tail .head => ch% samples, i ⊢ samples[i]
  | _, .tail (.tail v) => .var (.tail (.tail v))

/-- Pure λCh one-sample pairwise U-statistic
`(1 / (n (n - 1))) * (∑_{i, j} h(X_i, X_j) - ∑_i h(X_i, X_i))`.
Uses only `tabulate`, `reduce .sum`, `tensorIndex`, `sub`, `mul`, and `rat`
with no index comparisons, making it unconditionally pure and Choir-lowerable. -/
@[trust_claim] def uStatisticVal {context : Ctx} {ty : Ty} (count : Nat)
    (kern : Val (ty :: ty :: context) (.real .all)) :
    Val (.tensor [count] ty :: context) (.real .all) :=
  let weight : Rat := 1 / ((count * (count - 1) : Nat) : Rat)
  let pairs := kern.subst (pairEntrySub count)
  let diagonal := kern.subst (diagEntrySub count)
  ch% (weight : ℝ) *
    ((∑ i : Fin [count], ∑ j : Fin [count], pairs) - (∑ i : Fin [count], diagonal))

private theorem reduceAt_sum_eq_listSum {shape : Shape}
    (f : Shape.Index shape → base.Refined .all) :
    (base.reduceAt .sum .all rfl f).val =
      additiveLaws.listSum ((Shape.enumerate shape).map fun i => (f i).val) :=
  realReduce_sum_eq_listSum (fun i => (f i).val)

@[trust_claim] theorem pairEntrySub_pure {context : Ctx} {ty : Ty} (count : Nat)
    (env : FirstOrderContext context) (res : Syntax.FirstOrder ty) :
    ∀ {t : Ty} (v : Var (ty :: ty :: context) t), Pure (pairEntrySub count v)
  | _, .head => by
      change Phrase.admitted _ = true
      simp [pairEntrySub, Phrase.admitted, Ty.total, res.total]
  | _, .tail .head => by
      change Phrase.admitted _ = true
      simp [pairEntrySub, Phrase.admitted, Ty.total, res.total]
  | _, .tail (.tail v) => (env.lookup v).total

@[trust_claim] theorem diagEntrySub_pure {context : Ctx} {ty : Ty} (count : Nat)
    (env : FirstOrderContext context) (res : Syntax.FirstOrder ty) :
    ∀ {t : Ty} (v : Var (ty :: ty :: context) t), Pure (diagEntrySub count v)
  | _, .head => by
      change Phrase.admitted _ = true
      simp [diagEntrySub, Phrase.admitted, Ty.total, res.total]
  | _, .tail .head => by
      change Phrase.admitted _ = true
      simp [diagEntrySub, Phrase.admitted, Ty.total, res.total]
  | _, .tail (.tail v) => (env.lookup v).total

/-- `uStatisticVal` is pure whenever its binary kernel is pure. -/
@[trust_claim] theorem uStatisticVal_pure {context : Ctx} {ty : Ty} (count : Nat)
    (env : FirstOrderContext context) (res : Syntax.FirstOrder ty)
    {kern : Val (ty :: ty :: context) (.real .all)} (kernPure : Pure kern) :
    Pure (uStatisticVal count kern) := by
  have pPair := subst_pure kernPure (pairEntrySub count) (pairEntrySub_pure count env res)
  have pDiag := subst_pure kernPure (diagEntrySub count) (diagEntrySub_pure count env res)
  change Phrase.admitted _ = true
  simp [uStatisticVal, Phrase.admitted, pPair, pDiag]

private theorem listSum_map_sub {β : Type} (l : List β) (f g : β → Carrier) :
    additiveLaws.listSum (l.map fun x => sub (f x) (g x)) =
      sub (additiveLaws.listSum (l.map f)) (additiveLaws.listSum (l.map g)) := by
  induction l with
  | nil => exact (sub_self zero).symm
  | cons a t ih =>
      show add (sub (f a) (g a)) (additiveLaws.listSum (t.map fun x => sub (f x) (g x))) =
        sub (add (f a) (additiveLaws.listSum (t.map f))) (add (g a) (additiveLaws.listSum (t.map g)))
      rw [ih]; real_grind

/-- Exact pointwise evaluation of `uStatisticVal`: equals `(1 / (n (n - 1))) ∑_{i ≠ j} kern(X_i, X_j)`. -/
@[trust_claim] theorem uStatisticVal_eval_offDiag {context : Ctx} {ty : Ty} (count : Nat)
    {kern : Val (ty :: ty :: context) (.real .all)} (kernPure : Pure kern)
    (uPure : Pure (uStatisticVal count kern))
    (table : Shape.Index [count] → ty.denote base) (input : Env base context) :
    ((uStatisticVal count kern).eval base uPure (table, input)).val =
      mul (selection.ofRat ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)))
        (additiveLaws.listSum ((Shape.enumerate [count]).map fun i =>
          additiveLaws.listSum (((Shape.enumerate [count]).filter fun j => decide (j ≠ i)).map fun j =>
            (kern.eval base kernPure (table j, table i, input)).val))) := by
  have pairEval : ∀ (i j : Shape.Index [count]) (p : Pure (kern.subst (pairEntrySub count))),
      ((kern.subst (pairEntrySub count)).eval base p (j, i, table, input)).val =
        (kern.eval base kernPure (table j, table i, input)).val := by
    intro i j p
    apply congrArg Subtype.val
    refine Phrase.eval_subst base kern (pairEntrySub count) (table j, table i, input)
      (j, i, table, input) ?_ kernPure p
    intro _ v _
    cases v with
    | head =>
        change ((Val.tensorIndex (.var (.tail (.tail .head))) (.var .head) :
          Val (.index [count] :: .index [count] :: .tensor [count] ty :: context) ty).eval base _
            (j, i, table, input)) = table j
        simp [phrase_eval, Var.get]
    | tail v =>
        cases v with
        | head =>
            change ((Val.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head)) :
              Val (.index [count] :: .index [count] :: .tensor [count] ty :: context) ty).eval base _
                (j, i, table, input)) = table i
            simp [phrase_eval, Var.get]
        | tail v =>
            change ((Val.var (.tail (.tail (.tail v))) :
              Val (.index [count] :: .index [count] :: .tensor [count] ty :: context) _).eval base _
                (j, i, table, input)) = Var.get base v input
            simp [phrase_eval, Var.get]
  have diagEval : ∀ (i : Shape.Index [count]) (p : Pure (kern.subst (diagEntrySub count))),
      ((kern.subst (diagEntrySub count)).eval base p (i, table, input)).val =
        (kern.eval base kernPure (table i, table i, input)).val := by
    intro i p
    apply congrArg Subtype.val
    refine Phrase.eval_subst base kern (diagEntrySub count) (table i, table i, input)
      (i, table, input) ?_ kernPure p
    intro _ v _
    cases v with
    | head =>
        change ((Val.tensorIndex (.var (.tail .head)) (.var .head) :
          Val (.index [count] :: .tensor [count] ty :: context) ty).eval base _
            (i, table, input)) = table i
        simp [phrase_eval, Var.get]
    | tail v =>
        cases v with
        | head =>
            change ((Val.tensorIndex (.var (.tail .head)) (.var .head) :
              Val (.index [count] :: .tensor [count] ty :: context) ty).eval base _
                (i, table, input)) = table i
            simp [phrase_eval, Var.get]
        | tail v =>
            change ((Val.var (.tail (.tail v)) :
              Val (.index [count] :: .tensor [count] ty :: context) _).eval base _
                (i, table, input)) = Var.get base v input
            simp [phrase_eval, Var.get]
  have hU : Phrase.admitted (uStatisticVal count kern) = true := uPure
  simp only [uStatisticVal, Phrase.admitted, Bool.and_eq_true] at hU
  have pPair : Pure (kern.subst (pairEntrySub count)) := hU.2.1
  have pDiag : Pure (kern.subst (diagEntrySub count)) := hU.2.2
  simp only [uStatisticVal, phrase_eval]
  change mul (selection.ofRat ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)))
      (sub (base.reduceAt .sum .all rfl fun i =>
            base.reduceAt .sum .all rfl fun j =>
              (kern.subst (pairEntrySub count)).eval base pPair (j, i, table, input)).val
           (base.reduceAt .sum .all rfl fun i =>
              (kern.subst (diagEntrySub count)).eval base pDiag (i, table, input)).val) = _
  congr 1
  rw [reduceAt_sum_eq_listSum, reduceAt_sum_eq_listSum]
  have vEq : (Shape.enumerate [count]).map (fun i =>
        (base.reduceAt .sum .all rfl fun j =>
          (kern.subst (pairEntrySub count)).eval base pPair (j, i, table, input)).val) =
      (Shape.enumerate [count]).map (fun i =>
        additiveLaws.listSum ((Shape.enumerate [count]).map fun j =>
          (kern.eval base kernPure (table j, table i, input)).val)) := by
    apply List.map_congr_left
    intro i _
    rw [reduceAt_sum_eq_listSum]
    congr 1
    apply List.map_congr_left
    intro j _
    exact pairEval i j pPair
  have dEq : (Shape.enumerate [count]).map (fun i =>
        ((kern.subst (diagEntrySub count)).eval base pDiag (i, table, input)).val) =
      (Shape.enumerate [count]).map (fun i =>
        (kern.eval base kernPure (table i, table i, input)).val) := by
    apply List.map_congr_left
    intro i _
    exact diagEval i pDiag
  refine ((congrArg (fun a => sub a _) (congrArg additiveLaws.listSum vEq)).trans
    (congrArg (sub _) (congrArg additiveLaws.listSum dEq))).trans ?_
  rw [← listSum_map_sub]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hSplit := listSum_split_at (Shape.enumerate [count]) i
    (fun j => (kern.eval base kernPure (table j, table i, input)).val)
    (RePPL.Ch.Syntax.Shape.enumerate_nodup [count]) hi
  rw [hSplit]
  real_grind

/-- Exact unbiasedness of the pure λCh U-statistic `uStatisticVal count kern` on
`count ≥ 2` i.i.d. draws from any first-order probability program `sampler`.
Requires ZERO diagonal integrability! -/
@[trust_claim] theorem uStatisticVal_unbiased {context : Ctx} {ty : Ty}
    {env : FirstOrderContext context} {res : Syntax.FirstOrder ty}
    (count : Nat) (hCount : 2 ≤ count)
    {program : context ⊢ Prob ty}
    (sampler : FirstOrderInterpretation env res program)
    {kern : Val (ty :: ty :: context) (.real .all)} (kernPure : Pure kern)
    {target : Env base context → Carrier}
    (pairIntegral : ∀ input,
      HasRealIntegral
        (Measure.prod (sampler.kernel input) (sampler.kernel input)
          (sampler.graded.sfinite.measure input))
        (fun pair => (kern.eval base kernPure (pair.2, pair.1, input)).val)
        (target input)) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count kern).eval base (uStatisticVal_pure count env res kernPure)
          (table, input)).val)
      target := by
  intro input
  have hDraws := draws_kernel count (drawsFirstOrder count sampler) sampler input
  rw [hDraws]
  have probDraws : Measure.IsProbability ((GradedKernel.product [count] fun _ => sampler.graded).kernel input) :=
    (GradedKernel.product [count] fun _ => sampler.graded).probability rfl input
  have listSumConst : ∀ {β : Type} (l : List β) (F : β → (Shape.Index [count] → ty.denote base) → Carrier)
      (c : Carrier),
      (∀ b, b ∈ l → HasRealIntegral ((GradedKernel.product [count] fun _ => sampler.graded).kernel input) (F b) c) →
      HasRealIntegral ((GradedKernel.product [count] fun _ => sampler.graded).kernel input)
        (fun table => additiveLaws.listSum (l.map fun b => F b table))
        (mul (selection.ofRat (l.length : Rat)) c) := by
    intro β l F c hF
    induction l with
    | nil =>
        have hz : mul (selection.ofRat ((0 : Nat) : Rat)) c = zero := by
          rw [show ((0 : Nat) : Rat) = 0 by decide, ofRat_zero, zero_mul]
        show HasRealIntegral _ (fun _ => zero) (mul (selection.ofRat ((0 : Nat) : Rat)) c)
        rw [hz]
        exact HasRealIntegral.const probDraws zero
    | cons a t ih =>
        have s := (hF a (List.mem_cons_self ..)).add (ih fun b hb => hF b (List.mem_cons_of_mem _ hb))
        have eqV : add c (mul (selection.ofRat (t.length : Rat)) c) =
            mul (selection.ofRat ((t.length + 1 : Nat) : Rat)) c := by
          rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 by decide, ofRat_add, ofRat_one,
            add_mul, one_mul, add_comm]
        rwa [eqV] at s
  have rowInt : ∀ i : Shape.Index [count], i ∈ Shape.enumerate [count] →
      HasRealIntegral ((GradedKernel.product [count] fun _ => sampler.graded).kernel input)
        (fun table => additiveLaws.listSum
          (((Shape.enumerate [count]).filter fun j => decide (j ≠ i)).map fun j =>
            (kern.eval base kernPure (table j, table i, input)).val))
        (mul (selection.ofRat ((count - 1 : Nat) : Rat)) (target input)) := by
    intro i hi
    have hLen : ((Shape.enumerate [count]).filter fun j => decide (j ≠ i)).length = count - 1 := by
      have h := filter_ne_length (Shape.enumerate [count]) i (RePPL.Ch.Syntax.Shape.enumerate_nodup [count]) hi
      rw [enumerate_length] at h
      omega
    have hRow := listSumConst ((Shape.enumerate [count]).filter fun j => decide (j ≠ i))
      (fun j table => (kern.eval base kernPure (table j, table i, input)).val)
      (target input) fun j hj => by
        have hne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hj).2
        exact hasRealIntegral_product_pair [count] (fun _ => sampler.graded) hne.symm input (pairIntegral input)
    rwa [hLen] at hRow
  have totalInt := listSumConst (Shape.enumerate [count])
    (fun i table => additiveLaws.listSum
      (((Shape.enumerate [count]).filter fun j => decide (j ≠ i)).map fun j =>
        (kern.eval base kernPure (table j, table i, input)).val))
    (mul (selection.ofRat ((count - 1 : Nat) : Rat)) (target input)) rowInt
  rw [enumerate_length] at totalInt
  have scaled := totalInt.smul (selection.ofRat ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)))
  have cancel : mul (selection.ofRat ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)))
      (mul (selection.ofRat (count : Rat)) (mul (selection.ofRat ((count - 1 : Nat) : Rat)) (target input))) =
      target input := by
    have hPos : 0 < count * (count - 1) := Nat.mul_pos (by omega) (by omega)
    have hNe : ((count * (count - 1) : Nat) : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hPos
    have ratProd : ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)) *
        ((count : Rat) * ((count - 1 : Nat) : Rat)) = 1 := by
      rw [← Rat.natCast_mul, Rat.div_mul_cancel hNe]
    calc
      mul (selection.ofRat ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)))
          (mul (selection.ofRat (count : Rat)) (mul (selection.ofRat ((count - 1 : Nat) : Rat)) (target input)))
          = mul (mul (selection.ofRat ((1 : Rat) / ((count * (count - 1) : Nat) : Rat)))
              (mul (selection.ofRat (count : Rat)) (selection.ofRat ((count - 1 : Nat) : Rat))))
              (target input) := by real_grind
      _ = mul (selection.ofRat (((1 : Rat) / ((count * (count - 1) : Nat) : Rat)) *
              ((count : Rat) * ((count - 1 : Nat) : Rat)))) (target input) := by
            rw [← ofRat_mul, ← ofRat_mul]
      _ = mul one (target input) := by rw [ratProd, ofRat_one]
      _ = target input := one_mul _
  rw [cancel] at scaled
  exact scaled.congr fun table =>
    (uStatisticVal_eval_offDiag count kernPure (uStatisticVal_pure count env res kernPure) table input).symm

/-- Convert a 1D tensor `ℝ^[d]` carrier value to `Fin d → Carrier`. -/
def toVec {d : Nat} (x : (Ty.tensor [d] (.real .all)).denote base) : Fin d → Carrier :=
  fun i => (x (i, ())).val

/-- Sum reduction over `[d]` equals `finSum` over `Fin d`. -/
@[trust_claim] theorem reduce_sum_eq_finSum {d : Nat}
    (f : Shape.Index [d] → base.Refined .all) :
    (base.reduceAt .sum .all rfl f).val = finSum (fun i : Fin d => (f (i, ())).val) := by
  rw [reduceAt_sum_eq_listSum]
  have flatSingle : ∀ {α β : Type} (l : List α) (g : α → β),
      l.flatMap (fun a => [g a]) = l.map g := by
    intro α β l g
    induction l with
    | nil => rfl
    | cons a t ih => simp [List.flatMap_cons, ih]
  have enumEq : Shape.enumerate [d] = (List.finRange d).map fun i => (i, ()) := by
    unfold Shape.enumerate
    simp only [Shape.enumerate]
    exact flatSingle (List.finRange d) (fun i => (i, ()))
  rw [enumEq, List.map_map]
  have eqList : ∀ {k : Nat} (v : Fin k → Carrier),
      additiveLaws.listSum ((List.finRange k).map v) = finSum v := by
    intro k v
    induction k with
    | zero => rfl
    | succ k' ih =>
        have hS : List.finRange (k' + 1) = (List.finRange k').map Fin.castSucc ++ [Fin.last k'] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 _
            simp only [List.getElem_finRange]
            by_cases hlt : idx < k'
            · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]; rfl
            · have heq : idx = k' := by simp at h1; omega
              subst heq; rw [List.getElem_append_right (by simp)]
              simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton]
              exact Fin.ext rfl
        rw [hS, List.map_append, List.map_map, listSum_append]
        show add (additiveLaws.listSum ((List.finRange k').map fun i => v i.castSucc))
            (add (v (Fin.last k')) zero) =
          add (finSum (fun i : Fin k' => v i.castSucc)) (v (Fin.last k'))
        rw [ih, add_zero]
  exact eqList (fun i => (f (i, ())).val)

private theorem scoreLeft_pure {ty : Ty} {score : Val [ty] ty} (pure : Pure score) :
    Pure (ch% x, y ⊢ score x : Val [ty, ty] ty) :=
  (Phrase.admitted_rename _ _).trans pure

private theorem scoreRight_pure {ty : Ty} {score : Val [ty] ty} (pure : Pure score) :
    Pure (ch% x, y ⊢ score y : Val [ty, ty] ty) :=
  (Phrase.admitted_rename _ _).trans pure

private theorem scoreLeft_eval {ty : Ty} {score : Val [ty] ty} (pure : Pure score)
    (x y : ty.denote base) :
    (ch% x, y ⊢ score x : Val [ty, ty] ty).eval base (scoreLeft_pure pure) (y, x, ()) =
      score.eval base pure (x, ()) := by
  simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]

private theorem scoreRight_eval {ty : Ty} {score : Val [ty] ty} (pure : Pure score)
    (x y : ty.denote base) :
    (ch% x, y ⊢ score y : Val [ty, ty] ty).eval base (scoreRight_pure pure) (y, x, ()) =
      score.eval base pure (y, ()) := by
  simp only [Phrase.eval_rename, JDen.comap, Renaming.eval_lift, Renaming.eval_weaken]

private theorem direction_pure {ty : Ty} {value : Val [] ty} (pure : Pure value) :
    Pure (ch% x, y ⊢ value : Val [ty, ty] ty) :=
  (Phrase.admitted_rename _ _).trans pure

private theorem direction_eval {ty : Ty} {value : Val [] ty} (pure : Pure value)
    (x y : ty.denote base) :
    (ch% x, y ⊢ value : Val [ty, ty] ty).eval base (direction_pure pure) (y, x, ()) =
      value.eval base pure () := by
  rw [Phrase.eval_rename]
  rfl

/-- Pure λCh 1D RBF Stein kernel `u_p^{RBF(a)}(x, y)` (precision `a > 0`) for any
pure score value `scoreVal : Val [.real .all] (.real .all)`.
-/
@[trust_claim] def rbfSteinKernel1DVal (invVar : Domain.RatIn .positive)
    (scoreVal : [ℝ] ⊢ ℝ) :
    [ℝ, ℝ] ⊢ ℝ :=
  let sx : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ scoreVal x
  let sy : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ scoreVal y
  let delta : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ x - y
  let distanceSq : [ℝ, ℝ] ⊢ ℝ := ch% delta^2
  let a := invVar.val
  let halfPrecision := a / 2
  let kernel : [ℝ, ℝ] ⊢ ℝ := ch% toReal (exp (-(halfPrecision * distanceSq)) : ℝ>0)
  ch% (sx * sy + a * delta * (sx - sy) +
    (a - a^2 * distanceSq)) * kernel

@[trust_claim] theorem rbfSteinKernel1DVal_pure (invVar : Domain.RatIn .positive)
    {scoreVal : Val [.real .all] (.real .all)} (scorePure : Pure scoreVal) :
    Pure (rbfSteinKernel1DVal invVar scoreVal) := by
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  change Phrase.admitted _ = true
  simp [rbfSteinKernel1DVal, Phrase.admitted, Ty.total, sxP, syP]

/-- Exact semantic agreement between `rbfSteinKernel1DVal` and `steinKernel _ (rbfKernelPrec 1 a)`. -/
@[trust_claim] theorem rbfSteinKernel1DVal_eval (invVar : Domain.RatIn .positive)
    {scoreVal : Val [.real .all] (.real .all)} (scorePure : Pure scoreVal)
    (x y : base.Refined .all) :
    ((rbfSteinKernel1DVal invVar scoreVal).eval base (rbfSteinKernel1DVal_pure invVar scorePure)
      (y, x, ())).val =
    steinKernel (fun z _ => (scoreVal.eval base scorePure (⟨z 0, trivial⟩, ())).val)
      (rbfKernelPrec 1 (selection.ofRat invVar.val)) (vec1 x.val) (vec1 y.val) := by
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have hSX := scoreLeft_eval scorePure x y
  have hSY := scoreRight_eval scorePure x y
  have hHalf : selection.ofRat (invVar.val / 2) = half (selection.ofRat invVar.val) := by
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hmul : mul (selection.ofRat 2) (selection.ofRat (invVar.val / 2)) = selection.ofRat invVar.val := by
      rw [← ofRat_mul]
      apply congrArg selection.ofRat
      grind
    have hh := add_half (selection.ofRat invVar.val)
    rw [h2] at hmul; real_grind
  simp only [rbfSteinKernel1DVal, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote, Var.get]
  rw [hSX, hSY]
  unfold steinKernel rbfKernelPrec sqNorm subVector vec1
  show mul (add (add (mul (scoreVal.eval base scorePure (x, ())).val (scoreVal.eval base scorePure (y, ())).val)
      (mul (mul (selection.ofRat invVar.val) (sub x.val y.val))
        (sub (scoreVal.eval base scorePure (x, ())).val (scoreVal.eval base scorePure (y, ())).val)))
      (sub (selection.ofRat invVar.val)
        (mul (mul (selection.ofRat invVar.val) (selection.ofRat invVar.val)) (mul (sub x.val y.val) (sub x.val y.val)))))
      (exp (neg (mul (selection.ofRat (invVar.val / 2)) (mul (sub x.val y.val) (sub x.val y.val))))) =
    add (add (mul (add zero (mul (scoreVal.eval base scorePure (x, ())).val (scoreVal.eval base scorePure (y, ())).val))
        (exp (neg (mul (half (selection.ofRat invVar.val)) (add zero (mul (sub x.val y.val) (sub x.val y.val)))))))
      (add zero (mul (scoreVal.eval base scorePure (x, ())).val
        (mul (mul (selection.ofRat invVar.val) (sub x.val y.val))
          (exp (neg (mul (half (selection.ofRat invVar.val)) (add zero (mul (sub x.val y.val) (sub x.val y.val))))))))))
      (add (add zero (mul (mul (neg (mul (selection.ofRat invVar.val) (sub x.val y.val)))
          (exp (neg (mul (half (selection.ofRat invVar.val)) (add zero (mul (sub x.val y.val) (sub x.val y.val)))))))
          (scoreVal.eval base scorePure (y, ())).val))
        (add zero (mul (sub (selection.ofRat invVar.val)
          (mul (mul (selection.ofRat invVar.val) (selection.ofRat invVar.val)) (mul (sub x.val y.val) (sub x.val y.val))))
          (exp (neg (mul (half (selection.ofRat invVar.val)) (add zero (mul (sub x.val y.val) (sub x.val y.val)))))))))
  rw [hHalf, zero_add]
  real_grind

/-- Pure λCh 1D IMQ Stein kernel `u_p^{IMQ(c)}(x, y)` (`c > 0`, no partial divisions).
Context ordering: `[y, x]`. -/
@[trust_claim] def imqSteinKernel1DVal (c : Domain.RatIn .positive)
    (scoreVal : [ℝ] ⊢ ℝ) :
    [ℝ, ℝ] ⊢ ℝ :=
  let sx : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ scoreVal x
  let sy : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ scoreVal y
  let delta : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ x - y
  let distanceSq : [ℝ, ℝ] ⊢ ℝ := ch% delta^2
  let radiusSq : [ℝ, ℝ] ⊢ ℝ>0 := ch% (c : ℝ>0)^2 + toNNReal distanceSq
  let radius : [ℝ, ℝ] ⊢ ℝ>0 := ch% sqrt radiusSq
  let cube : [ℝ, ℝ] ⊢ ℝ>0 := ch% radius * radiusSq
  let fifth : [ℝ, ℝ] ⊢ ℝ>0 := ch% cube * radiusSq
  ch% sx * sy / radius + (sx - sy) * delta / cube +
    ((1 : ℝ) / cube - 3 * distanceSq / fifth)

@[trust_claim] theorem imqSteinKernel1DVal_pure (c : Domain.RatIn .positive)
    {scoreVal : Val [.real .all] (.real .all)} (scorePure : Pure scoreVal) :
    Pure (imqSteinKernel1DVal c scoreVal) := by
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  change Phrase.admitted _ = true
  simp [imqSteinKernel1DVal, Phrase.admitted, Ty.total, sxP, syP]

/-- Exact semantic agreement between `imqSteinKernel1DVal` and `steinKernel _ (imqKernel 1 c hc)`. -/
@[trust_claim] theorem imqSteinKernel1DVal_eval (c : Domain.RatIn .positive)
    {scoreVal : Val [.real .all] (.real .all)} (scorePure : Pure scoreVal)
    (x y : base.Refined .all) :
    ((imqSteinKernel1DVal c scoreVal).eval base (imqSteinKernel1DVal_pure c scorePure)
      (y, x, ())).val =
    steinKernel (fun z _ => (scoreVal.eval base scorePure (⟨z 0, trivial⟩, ())).val)
      (imqKernel 1 (selection.ofRat c.val) (by
        rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr (Domain.holdsRat_positive c.property)))
      (vec1 x.val) (vec1 y.val) := by
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have hSX := scoreLeft_eval scorePure x y
  have hSY := scoreRight_eval scorePure x y
  let sxV : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ scoreVal x
  let syV : [ℝ, ℝ] ⊢ ℝ := ch% x, y ⊢ scoreVal y
  let xV : Val [.real .all, .real .all] (.real .all) := ch% x, y ⊢ x
  let yV : Val [.real .all, .real .all] (.real .all) := ch% x, y ⊢ y
  let diffV : Val [.real .all, .real .all] (.real .all) := ch% xV - yV
  let diffSqV : Val [.real .all, .real .all] (.real .all) := ch% diffV^2
  let cV : Val [.real .all, .real .all] (.real .positive) := ch% c
  let cSqV : Val [.real .all, .real .all] (.real .positive) := ch% cV^2
  let AV : Val [.real .all, .real .all] (.real .positive) := ch% cSqV + toNNReal diffSqV
  let rV : Val [.real .all, .real .all] (.real .positive) := ch% sqrt AV
  let rAV : Val [.real .all, .real .all] (.real .positive) := ch% rV * AV
  let rAAV : Val [.real .all, .real .all] (.real .positive) := ch% rAV * AV
  have diffP : Pure diffV := by change Phrase.admitted _ = true; simp [diffV, xV, yV, Phrase.admitted, Ty.total]
  have diffSqP : Pure diffSqV := by change Phrase.admitted _ = true; simp [diffSqV, Phrase.admitted, diffP]
  have AP : Pure AV := by change Phrase.admitted _ = true; simp [AV, cSqV, cV, Phrase.admitted, diffSqP]
  have rP : Pure rV := by change Phrase.admitted _ = true; simp [rV, Phrase.admitted, AP]
  have rAP : Pure rAV := by change Phrase.admitted _ = true; simp [rAV, Phrase.admitted, rP, AP]
  have rAAP : Pure rAAV := by change Phrase.admitted _ = true; simp [rAAV, Phrase.admitted, rAP, AP]
  have hDiff : (diffV.eval base diffP (y, x, ())).val = sub x.val y.val := by
    simp only [diffV, xV, yV, phrase_eval, BinaryOp.eval, Var.get]; rfl
  have hDiffSq : (diffSqV.eval base diffSqP (y, x, ())).val = mul (sub x.val y.val) (sub x.val y.val) := by
    simp only [diffSqV, diffV, xV, yV, phrase_eval, BinaryOp.eval, Var.get]; rfl
  have hA : (AV.eval base AP (y, x, ())).val =
      add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)) := by
    simp only [AV, cSqV, cV, diffSqV, diffV, xV, yV, phrase_eval, UnaryOp.eval, BinaryOp.eval,
      LiteralForm.denote, Var.get]
    exact congrArg (add _) (NNReal.toReal_ofReal (mul_self_nonnegative _))
  have hR : (rV.eval base rP (y, x, ())).val =
      (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
        (mul (sub x.val y.val) (sub x.val y.val))))).val := by
    simp only [rV, AV, cSqV, cV, diffSqV, diffV, xV, yV, phrase_eval, UnaryOp.eval, BinaryOp.eval,
      LiteralForm.denote, Var.get]
    exact congrArg Domain.realSqrt (congrArg (add _) (NNReal.toReal_ofReal (mul_self_nonnegative _)))
  have hRA : (rAV.eval base rAP (y, x, ())).val =
      mul (rV.eval base rP (y, x, ())).val (AV.eval base AP (y, x, ())).val := by
    simp only [rAV, phrase_eval, BinaryOp.eval]; rfl
  have hRAA : (rAAV.eval base rAAP (y, x, ())).val =
      mul (rAV.eval base rAP (y, x, ())).val (AV.eval base AP (y, x, ())).val := by
    simp only [rAAV, phrase_eval, BinaryOp.eval]; rfl
  have AEq : add (mul (selection.ofRat c.val) (selection.ofRat c.val))
      (sqNorm (subVector (vec1 x.val) (vec1 y.val))) =
      add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)) := by
    unfold sqNorm subVector vec1
    show add _ (add zero _) = _
    rw [zero_add]
  have lhsEval : ((imqSteinKernel1DVal c scoreVal).eval base (imqSteinKernel1DVal_pure c scorePure)
      (y, x, ())).val =
      add (add
        (div (mul (sxV.eval base sxP (y, x, ())).val
                  (syV.eval base syP (y, x, ())).val)
             (rV.eval base rP (y, x, ())).val)
        (div (mul (sub (sxV.eval base sxP (y, x, ())).val
                       (syV.eval base syP (y, x, ())).val)
                  (diffV.eval base diffP (y, x, ())).val)
             (rAV.eval base rAP (y, x, ())).val))
        (sub
          (div (selection.ofRat 1) (rAV.eval base rAP (y, x, ())).val)
          (div (mul (selection.ofRat 3) (diffSqV.eval base diffSqP (y, x, ())).val)
               (rAAV.eval base rAAP (y, x, ())).val)) := by
    simp only [imqSteinKernel1DVal, phrase_eval, BinaryOp.eval, LiteralForm.denote]; rfl
  rw [lhsEval, hSX, hSY, hRAA, hRA, hR, hA, hDiff, hDiffSq, ofRat_one]
  unfold steinKernel imqKernel
  dsimp only
  rw [AEq]
  unfold vec1
  show add (add (div (mul (scoreVal.eval base scorePure (x, ())).val (scoreVal.eval base scorePure (y, ())).val)
        (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
          (mul (sub x.val y.val) (sub x.val y.val))))).val)
      (div (mul (sub (scoreVal.eval base scorePure (x, ())).val (scoreVal.eval base scorePure (y, ())).val) (sub x.val y.val))
        (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
            (mul (sub x.val y.val) (sub x.val y.val))))).val
          (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val))))))
      (sub (div one (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
            (mul (sub x.val y.val) (sub x.val y.val))))).val
          (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)))))
        (div (mul (selection.ofRat 3) (mul (sub x.val y.val) (sub x.val y.val)))
          (mul (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
              (mul (sub x.val y.val) (sub x.val y.val))))).val
            (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val))))
            (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)))))) =
    add (add (mul (add zero (mul (scoreVal.eval base scorePure (x, ())).val (scoreVal.eval base scorePure (y, ())).val))
        (inverse (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
          (mul (sub x.val y.val) (sub x.val y.val))))).val))
      (add zero (mul (scoreVal.eval base scorePure (x, ())).val
        (div (sub x.val y.val)
          (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
              (mul (sub x.val y.val) (sub x.val y.val))))).val
            (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val))))))))
      (add (add zero (mul (neg (div (sub x.val y.val)
          (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
              (mul (sub x.val y.val) (sub x.val y.val))))).val
            (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val))))))
        (scoreVal.eval base scorePure (y, ())).val))
      (add zero (sub (inverse (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
            (mul (sub x.val y.val) (sub x.val y.val))))).val
          (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)))))
        (div (mul (selection.ofRat 3) (mul (sub x.val y.val) (sub x.val y.val)))
          (mul (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
              (mul (sub x.val y.val) (sub x.val y.val))))).val
            (mul (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)))
              (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul (sub x.val y.val) (sub x.val y.val)))))))))
  rw [zero_add, zero_add, zero_add, zero_add, mul_assoc]
  simp only [div_eq_mul_inverse, one_mul]
  real_grind

/-- Pure λCh dot product of two `ℝ^[d]` values in any context. -/
def dotVal {context : Ctx} (d : Nat)
    (u v : Val context (.tensor [d] (.real .all))) : Val context (.real .all) :=
  ch% ∑ i : Fin [d], u[i] * v[i]

@[trust_claim] theorem dotVal_pure {context : Ctx} (d : Nat)
    {u v : Val context (.tensor [d] (.real .all))} (uPure : Pure u) (vPure : Pure v) :
    Pure (dotVal d u v) := by
  have uW : Pure (u.weaken (.index [d])) := (Phrase.admitted_rename _ _).trans uPure
  have vW : Pure (v.weaken (.index [d])) := (Phrase.admitted_rename _ _).trans vPure
  change Phrase.admitted _ = true
  simp [dotVal, Phrase.admitted, Ty.total, uW, vW]

@[trust_claim] theorem dotVal_eval {context : Ctx} (d : Nat)
    {u v : Val context (.tensor [d] (.real .all))} (uPure : Pure u) (vPure : Pure v)
    (env : Env base context) :
    ((dotVal d u v).eval base (dotVal_pure d uPure vPure) env).val =
      FiniteVector.dotVector (toVec (u.eval base uPure env)) (toVec (v.eval base vPure env)) := by
  simp only [dotVal, phrase_eval]
  change (base.reduceAt .sum .all rfl _).val = _
  rw [reduce_sum_eq_finSum, dotVector_eq_finSum]
  congr 1; funext i
  show mul (((u.weaken (.index [d])).eval base _ ((i, ()), env)) (i, ())).val
      (((v.weaken (.index [d])).eval base _ ((i, ()), env)) (i, ())).val = _
  have hu : (u.weaken (.index [d])).eval base ((Phrase.admitted_rename _ _).trans uPure) ((i, ()), env) =
      u.eval base uPure env := by
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  have hv : (v.weaken (.index [d])).eval base ((Phrase.admitted_rename _ _).trans vPure) ((i, ()), env) =
      v.eval base vPure env := by
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  rw [hu, hv]; rfl

/-- Pure λCh coordinatewise difference `u - v` on `ℝ^[d]`. -/
def subVecVal {context : Ctx} (d : Nat)
    (u v : Val context (.tensor [d] (.real .all))) : Val context (.tensor [d] (.real .all)) :=
  ch% ⟨i ↦ u[i] - v[i]⟩

@[trust_claim] theorem subVecVal_pure {context : Ctx} (d : Nat)
    {u v : Val context (.tensor [d] (.real .all))} (uPure : Pure u) (vPure : Pure v) :
    Pure (subVecVal d u v) := by
  have uW : Pure (u.weaken (.index [d])) := (Phrase.admitted_rename _ _).trans uPure
  have vW : Pure (v.weaken (.index [d])) := (Phrase.admitted_rename _ _).trans vPure
  change Phrase.admitted _ = true
  simp [subVecVal, Phrase.admitted, Ty.total, uW, vW]

@[trust_claim] theorem subVecVal_eval {context : Ctx} (d : Nat)
    {u v : Val context (.tensor [d] (.real .all))} (uPure : Pure u) (vPure : Pure v)
    (env : Env base context) :
    toVec ((subVecVal d u v).eval base (subVecVal_pure d uPure vPure) env) =
      subVector (toVec (u.eval base uPure env)) (toVec (v.eval base vPure env)) := by
  funext i
  simp only [toVec, subVecVal, phrase_eval]
  have hu : (u.weaken (.index [d])).eval base ((Phrase.admitted_rename _ _).trans uPure) ((i, ()), env) =
      u.eval base uPure env := by
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  have hv : (v.weaken (.index [d])).eval base ((Phrase.admitted_rename _ _).trans vPure) ((i, ()), env) =
      v.eval base vPure env := by
    simp only [Phrase.weaken, Phrase.eval_rename, JDen.comap, Renaming.eval_weaken]
  rw [hu, hv]; rfl

/-- Pure λCh multivariate RBF Stein kernel `u_p^{RBF(a)}(x, y)` on `ℝ^[d]`.
Context ordering: `[y, x]`. -/
@[trust_claim] def rbfSteinKernelVal (d : Nat) (invVar : Domain.RatIn .positive)
    (scoreVal : [ℝ^[d]] ⊢ ℝ^[d]) :
    [ℝ^[d], ℝ^[d]] ⊢ ℝ :=
  let sx : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ scoreVal x
  let sy : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ scoreVal y
  let delta : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ subVecVal d x y
  let distanceSq : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% dotVal d delta delta
  let dimension : Rat := d
  let a := invVar.val
  let halfPrecision := a / 2
  let kernel : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% toReal (exp (-(halfPrecision * distanceSq)) : ℝ>0)
  ch% (dotVal d sx sy + a * dotVal d (subVecVal d sx sy) delta +
    (a * dimension - a^2 * distanceSq)) * kernel

@[trust_claim] theorem rbfSteinKernelVal_pure (d : Nat) (invVar : Domain.RatIn .positive)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal) :
    Pure (rbfSteinKernelVal d invVar scoreVal) := by
  let ty := Ty.tensor [d] (.real .all)
  have xP : Pure (.var (.tail .head) : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have yP : Pure (.var .head : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have dP := subVecVal_pure d xP yP
  have sP := subVecVal_pure d sxP syP
  change Phrase.admitted _ = true
  simp [rbfSteinKernelVal, Phrase.admitted, dotVal_pure d dP dP, dotVal_pure d sxP syP,
    dotVal_pure d sP dP]

private theorem eval_sub_val {ctx : Ctx} {u v : Val ctx (.real .all)}
    (up : Pure u) (vp : Pure v) (p : Pure (.binary .sub u v)) (e : Env base ctx) :
    ((Phrase.binary .sub u v).eval base p e).val = sub (u.eval base up e).val (v.eval base vp e).val := by
  simp only [phrase_eval, BinaryOp.eval]; rfl

private theorem eval_mul_all {ctx : Ctx} {u v : Val ctx (.real .all)}
    (up : Pure u) (vp : Pure v) (p : Pure (.binary (.mul rfl) u v)) (e : Env base ctx) :
    ((Phrase.binary (.mul rfl) u v).eval base p e).val = mul (u.eval base up e).val (v.eval base vp e).val := by
  simp only [phrase_eval, BinaryOp.eval]; rfl

private theorem eval_add_pos_clamp {ctx : Ctx} (c : Domain.RatIn .positive)
    {u : Val ctx (.real .all)} (up : Pure u)
    (p : Pure (.binary (.add rfl) (.binary (.mul rfl) (.rat .positive c) (.rat .positive c)) (.unary .clamp u)))
    (e : Env base ctx) :
    ((Phrase.binary (.add rfl) (.binary (.mul rfl) (.rat .positive c) (.rat .positive c))
        (.unary .clamp u)).eval base p e).val =
      add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (NNReal.ofReal (u.eval base up e).val).toReal := by
  simp only [phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote]; rfl

private theorem eval_sqrt_pos {ctx : Ctx} {v : Val ctx (.real .positive)}
    (vp : Pure v) (p : Pure (.unary (.sqrt rfl) v)) (e : Env base ctx) :
    ((Phrase.unary (.sqrt rfl) v).eval base p e).val = Domain.realSqrt (v.eval base vp e).val := by
  simp only [phrase_eval, UnaryOp.eval]; rfl

private theorem finSum_const (d : Nat) (c : Carrier) :
    finSum (fun _ : Fin d => c) = mul (selection.ofRat (d : Rat)) c := by
  induction d with
  | zero =>
      show zero = mul (selection.ofRat ((0 : Nat) : Rat)) c
      rw [show ((0 : Nat) : Rat) = 0 by decide, ofRat_zero, zero_mul]
  | succ k ih =>
      show add (finSum (fun _ : Fin k => c)) c = mul (selection.ofRat ((k + 1 : Nat) : Rat)) c
      rw [ih, show ((k + 1 : Nat) : Rat) = (k : Rat) + 1 by grind, ofRat_add, ofRat_one]
      real_grind

private theorem finSum_sub {d : Nat} (f g : Fin d → Carrier) :
    finSum (fun i => sub (f i) (g i)) = sub (finSum f) (finSum g) := by
  induction d with
  | zero => exact (sub_self zero).symm
  | succ k ih =>
      show add (finSum (fun i : Fin k => sub (f i.castSucc) (g i.castSucc))) (sub (f (Fin.last k)) (g (Fin.last k))) =
        sub (add (finSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k)))
          (add (finSum (fun i : Fin k => g i.castSucc)) (g (Fin.last k)))
      rw [ih]; real_grind

private theorem finSum_mul_right {d : Nat} (f : Fin d → Carrier) (c : Carrier) :
    finSum (fun i => mul (f i) c) = mul (finSum f) c := by
  induction d with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
      show add (finSum (fun i : Fin k => mul (f i.castSucc) c)) (mul (f (Fin.last k)) c) =
        mul (add (finSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k))) c
      rw [ih]; real_grind

private theorem finSum_mul_left {d : Nat} (c : Carrier) (f : Fin d → Carrier) :
    finSum (fun i => mul c (f i)) = mul c (finSum f) := by
  induction d with
  | zero => exact (mul_zero c).symm
  | succ k ih =>
      show add (finSum (fun i : Fin k => mul c (f i.castSucc))) (mul c (f (Fin.last k))) =
        mul c (add (finSum (fun i : Fin k => f i.castSucc)) (f (Fin.last k)))
      rw [ih]; real_grind

private theorem dotVector_eq_finSum_mul {d : Nat} (u v : Fin d → Carrier) :
    FiniteVector.dotVector u v = finSum (fun i => mul (u i) (v i)) :=
  dotVector_eq_finSum u v

private theorem sqNorm_eq_dotVector {d : Nat} (v : Fin d → Carrier) :
    sqNorm v = FiniteVector.dotVector v v := by
  induction d with
  | zero => rfl
  | succ k ih =>
      show add (sqNorm (fun i : Fin k => v i.castSucc)) (mul (v (Fin.last k)) (v (Fin.last k))) =
        add (FiniteVector.dotVector (fun i : Fin k => v i.castSucc) (fun i : Fin k => v i.castSucc))
          (mul (v (Fin.last k)) (v (Fin.last k)))
      rw [ih]

/-- Exact semantic agreement between `rbfSteinKernelVal` and `steinKernel _ (rbfKernelPrec d a)`. -/
@[trust_claim] theorem rbfSteinKernelVal_eval (d : Nat) (invVar : Domain.RatIn .positive)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    (x y : (Ty.tensor [d] (.real .all)).denote base) :
    ((rbfSteinKernelVal d invVar scoreVal).eval base
      (rbfSteinKernelVal_pure d invVar scorePure) (y, x, ())).val =
    steinKernel
      (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
      (rbfKernelPrec d (selection.ofRat invVar.val)) (toVec x) (toVec y) := by
  let ty := Ty.tensor [d] (.real .all)
  have xP : Pure (.var (.tail .head) : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have yP : Pure (.var .head : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have dP := subVecVal_pure d xP yP
  have sP := subVecVal_pure d sxP syP
  have hSX := scoreLeft_eval scorePure x y
  have hSY := scoreRight_eval scorePure x y
  have etaVec : ∀ z : ty.denote base, (fun idx : Shape.Index [d] => (⟨toVec z idx.1, trivial⟩ : base.Refined .all)) = z := by
    intro z; funext ⟨i, ⟨⟩⟩; rfl
  have hHalf : selection.ofRat (invVar.val / 2) = half (selection.ofRat invVar.val) := by
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hmul : mul (selection.ofRat 2) (selection.ofRat (invVar.val / 2)) = selection.ofRat invVar.val := by
      rw [← ofRat_mul]; apply congrArg selection.ofRat; grind
    have hh := add_half (selection.ofRat invVar.val)
    rw [h2] at hmul; real_grind
  simp only [rbfSteinKernelVal, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote]
  rw [dotVal_eval d sxP syP, dotVal_eval d sP dP, dotVal_eval d dP dP,
    subVecVal_eval d sxP syP, subVecVal_eval d xP yP, hSX, hSY]
  simp only [phrase_eval, Var.get]
  unfold steinKernel rbfKernelPrec
  dsimp only
  rw [etaVec x, etaVec y]
  let sxV := toVec (scoreVal.eval base scorePure (x, ()))
  let syV := toVec (scoreVal.eval base scorePure (y, ()))
  let δV := subVector (toVec x) (toVec y)
  let a := selection.ofRat invVar.val
  let kVal := exp (neg (mul (half a) (sqNorm δV)))
  have t2 : FiniteVector.dotVector sxV (fun i => mul (mul a (δV i)) kVal) =
      mul (mul a (FiniteVector.dotVector sxV δV)) kVal := by
    rw [dotVector_eq_finSum_mul, dotVector_eq_finSum_mul]
    have hcongr : (fun i => mul (sxV i) (mul (mul a (δV i)) kVal)) =
        fun i => mul (mul a (mul (sxV i) (δV i))) kVal := funext fun i => by real_grind
    rw [hcongr, finSum_mul_right, finSum_mul_left]
  have t3 : FiniteVector.dotVector (fun i => mul (neg (mul a (δV i))) kVal) syV =
      neg (mul (mul a (FiniteVector.dotVector syV δV)) kVal) := by
    rw [dotVector_eq_finSum_mul, dotVector_eq_finSum_mul]
    have hcongr : (fun i => mul (mul (neg (mul a (δV i))) kVal) (syV i)) =
        fun i => mul (neg (mul a kVal)) (mul (syV i) (δV i)) := funext fun i => by real_grind
    rw [hcongr, finSum_mul_left]; real_grind
  have t4 : finSum (fun i => mul (sub a (mul (mul a a) (mul (δV i) (δV i)))) kVal) =
      mul (sub (mul a (selection.ofRat (d : Rat))) (mul (mul a a) (sqNorm δV))) kVal := by
    rw [finSum_mul_right, finSum_sub, finSum_const, finSum_mul_left, sqNorm_eq_dotVector,
      dotVector_eq_finSum_mul]
    congr 1; real_grind
  have tDiff : FiniteVector.dotVector (subVector sxV syV) δV =
      sub (FiniteVector.dotVector sxV δV) (FiniteVector.dotVector syV δV) := by
    rw [dotVector_eq_finSum_mul, dotVector_eq_finSum_mul, dotVector_eq_finSum_mul, ← finSum_sub]
    congr 1; funext i; unfold subVector; real_grind
  change mul (add (add (FiniteVector.dotVector sxV syV)
        (mul a (FiniteVector.dotVector (subVector sxV syV) δV)))
      (sub (mul a (selection.ofRat (d : Rat)))
        (mul (mul a a) (FiniteVector.dotVector δV δV))))
      (exp (neg (mul (selection.ofRat (invVar.val / 2)) (FiniteVector.dotVector δV δV)))) =
    add (add (mul (FiniteVector.dotVector sxV syV) kVal)
        (FiniteVector.dotVector sxV (fun i => mul (mul a (δV i)) kVal)))
      (add (FiniteVector.dotVector (fun i => mul (neg (mul a (δV i))) kVal) syV)
        (finSum (fun i => mul (sub a (mul (mul a a) (mul (δV i) (δV i)))) kVal)))
  rw [t2, t3, t4, tDiff, hHalf, ← sqNorm_eq_dotVector δV]
  show mul _ kVal = _
  real_grind

/-- Pure λCh multivariate IMQ Stein kernel `u_p^{IMQ(c)}(x, y)` on `ℝ^[d]` (`c > 0`, total).
Context ordering: `[y, x]`. -/
@[trust_claim] def imqSteinKernelVal (d : Nat) (c : Domain.RatIn .positive)
    (scoreVal : [ℝ^[d]] ⊢ ℝ^[d]) :
    [ℝ^[d], ℝ^[d]] ⊢ ℝ :=
  let sx : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ scoreVal x
  let sy : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ scoreVal y
  let delta : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ subVecVal d x y
  let distanceSq : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% dotVal d delta delta
  let dimension : Rat := d
  let radiusSq : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% (c : ℝ>0)^2 + toNNReal distanceSq
  let radius : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% sqrt radiusSq
  let cube : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% radius * radiusSq
  let fifth : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% cube * radiusSq
  ch% dotVal d sx sy / radius + dotVal d (subVecVal d sx sy) delta / cube +
    (dimension / cube - 3 * distanceSq / fifth)

@[trust_claim] theorem imqSteinKernelVal_pure (d : Nat) (c : Domain.RatIn .positive)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal) :
    Pure (imqSteinKernelVal d c scoreVal) := by
  let ty := Ty.tensor [d] (.real .all)
  have xP : Pure (.var (.tail .head) : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have yP : Pure (.var .head : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have dP := subVecVal_pure d xP yP
  have sP := subVecVal_pure d sxP syP
  change Phrase.admitted _ = true
  simp [imqSteinKernelVal, Phrase.admitted, dotVal_pure d dP dP, dotVal_pure d sxP syP,
    dotVal_pure d sP dP]

private theorem imq_vec_alg {d : Nat} (sxVec syVec δVec : Fin d → Carrier) (rVal AVal : Carrier) :
    add (add (div (FiniteVector.dotVector sxVec syVec) rVal)
        (div (FiniteVector.dotVector (subVector sxVec syVec) δVec) (mul rVal AVal)))
      (sub (div (selection.ofRat (d : Rat)) (mul rVal AVal))
        (div (mul (selection.ofRat 3) (sqNorm δVec)) (mul (mul rVal AVal) AVal))) =
    add (add (mul (FiniteVector.dotVector sxVec syVec) (inverse rVal))
        (FiniteVector.dotVector sxVec (fun i => div (δVec i) (mul rVal AVal))))
      (add (FiniteVector.dotVector (fun i => neg (div (δVec i) (mul rVal AVal))) syVec)
        (finSum (fun i => sub (inverse (mul rVal AVal))
          (div (mul (selection.ofRat 3) (mul (δVec i) (δVec i))) (mul rVal (mul AVal AVal)))))) := by
  have t2 : FiniteVector.dotVector sxVec (fun i => div (δVec i) (mul rVal AVal)) =
      div (FiniteVector.dotVector sxVec δVec) (mul rVal AVal) := by
    rw [dotVector_eq_finSum_mul, dotVector_eq_finSum_mul, div_eq_mul_inverse]
    have hcongr : (fun i => mul (sxVec i) (div (δVec i) (mul rVal AVal))) =
        fun i => mul (mul (sxVec i) (δVec i)) (inverse (mul rVal AVal)) := funext fun i => by
      rw [div_eq_mul_inverse]; real_grind
    rw [hcongr, finSum_mul_right]
  have t3 : FiniteVector.dotVector (fun i => neg (div (δVec i) (mul rVal AVal))) syVec =
      neg (div (FiniteVector.dotVector syVec δVec) (mul rVal AVal)) := by
    rw [dotVector_eq_finSum_mul, dotVector_eq_finSum_mul, div_eq_mul_inverse]
    have hcongr : (fun i => mul (neg (div (δVec i) (mul rVal AVal))) (syVec i)) =
        fun i => mul (mul (syVec i) (δVec i)) (neg (inverse (mul rVal AVal))) := funext fun i => by
      rw [div_eq_mul_inverse]; real_grind
    rw [hcongr, finSum_mul_right]; real_grind
  have t4 : finSum (fun i => sub (inverse (mul rVal AVal))
        (div (mul (selection.ofRat 3) (mul (δVec i) (δVec i))) (mul rVal (mul AVal AVal)))) =
      sub (div (selection.ofRat (d : Rat)) (mul rVal AVal))
        (div (mul (selection.ofRat 3) (sqNorm δVec)) (mul (mul rVal AVal) AVal)) := by
    rw [finSum_sub, finSum_const]
    have hcongr : (fun i => div (mul (selection.ofRat 3) (mul (δVec i) (δVec i))) (mul rVal (mul AVal AVal))) =
        fun i => mul (mul (δVec i) (δVec i)) (mul (selection.ofRat 3) (inverse (mul rVal (mul AVal AVal)))) :=
      funext fun i => by rw [div_eq_mul_inverse]; real_grind
    rw [hcongr, finSum_mul_right, sqNorm_eq_dotVector, dotVector_eq_finSum_mul, mul_assoc rVal AVal AVal]
    simp only [div_eq_mul_inverse]
    real_grind
  have tDiff : FiniteVector.dotVector (subVector sxVec syVec) δVec =
      sub (FiniteVector.dotVector sxVec δVec) (FiniteVector.dotVector syVec δVec) := by
    rw [dotVector_eq_finSum_mul, dotVector_eq_finSum_mul, dotVector_eq_finSum_mul, ← finSum_sub]
    congr 1; funext i; unfold subVector; real_grind
  rw [t2, t3, t4, tDiff]
  simp only [div_eq_mul_inverse]
  real_grind

/-- Exact semantic agreement between `imqSteinKernelVal` and `steinKernel _ (imqKernel d c hc)`. -/
@[trust_claim] theorem imqSteinKernelVal_eval (d : Nat) (c : Domain.RatIn .positive)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    (x y : (Ty.tensor [d] (.real .all)).denote base) :
    ((imqSteinKernelVal d c scoreVal).eval base
      (imqSteinKernelVal_pure d c scorePure) (y, x, ())).val =
    steinKernel
      (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
      (imqKernel d (selection.ofRat c.val) (by
        rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr (Domain.holdsRat_positive c.property)))
      (toVec x) (toVec y) := by
  let ty := Ty.tensor [d] (.real .all)
  let xV : Val [ty, ty] ty := ch% x, y ⊢ x
  let yV : Val [ty, ty] ty := ch% x, y ⊢ y
  let sxV : Val [ty, ty] ty := ch% x, y ⊢ scoreVal x
  let syV : Val [ty, ty] ty := ch% x, y ⊢ scoreVal y
  let diffV := subVecVal d xV yV
  let diffSqV := dotVal d diffV diffV
  let cV : Val [ty, ty] (.real .positive) := ch% c
  let cSqV : Val [ty, ty] (.real .positive) := ch% cV^2
  let AV : Val [ty, ty] (.real .positive) := ch% cSqV + toNNReal diffSqV
  let rV : Val [ty, ty] (.real .positive) := ch% sqrt AV
  let rAV : Val [ty, ty] (.real .positive) := ch% rV * AV
  let rAAV : Val [ty, ty] (.real .positive) := ch% rAV * AV
  have xP : Pure xV := by change Phrase.admitted _ = true; simp [xV, Phrase.admitted, Ty.total, ty]
  have yP : Pure yV := by change Phrase.admitted _ = true; simp [yV, Phrase.admitted, Ty.total, ty]
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have dP : Pure diffV := subVecVal_pure d xP yP
  have sP : Pure (subVecVal d sxV syV) := subVecVal_pure d sxP syP
  have diffSqP : Pure diffSqV := dotVal_pure d dP dP
  have AP : Pure AV := by change Phrase.admitted _ = true; simp [AV, cSqV, cV, Phrase.admitted, diffSqP]
  have rP : Pure rV := by change Phrase.admitted _ = true; simp [rV, Phrase.admitted, AP]
  have rAP : Pure rAV := by change Phrase.admitted _ = true; simp [rAV, Phrase.admitted, rP, AP]
  have rAAP : Pure rAAV := by change Phrase.admitted _ = true; simp [rAAV, Phrase.admitted, rAP, AP]
  have hSX := scoreLeft_eval scorePure x y
  have hSY := scoreRight_eval scorePure x y
  have hDiffSq : (diffSqV.eval base diffSqP (y, x, ())).val = sqNorm (subVector (toVec x) (toVec y)) := by
    rw [dotVal_eval d dP dP, subVecVal_eval d xP yP, sqNorm_eq_dotVector]
    simp only [xV, yV, phrase_eval, Var.get]
  have hA : (AV.eval base AP (y, x, ())).val =
      add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (sqNorm (subVector (toVec x) (toVec y))) := by
    rw [eval_add_pos_clamp c diffSqP AP, hDiffSq, NNReal.toReal_ofReal (sqNorm_nonneg _)]
  have hR : (rV.eval base rP (y, x, ())).val =
      (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
        (sqNorm (subVector (toVec x) (toVec y)))))).val := by
    rw [eval_sqrt_pos AP rP, hA]; rfl
  have hRA : (rAV.eval base rAP (y, x, ())).val =
      mul (rV.eval base rP (y, x, ())).val (AV.eval base AP (y, x, ())).val := by
    simp only [rAV, phrase_eval, BinaryOp.eval]; rfl
  have hRAA : (rAAV.eval base rAAP (y, x, ())).val =
      mul (rAV.eval base rAP (y, x, ())).val (AV.eval base AP (y, x, ())).val := by
    simp only [rAAV, phrase_eval, BinaryOp.eval]; rfl
  have lhsEval : ((imqSteinKernelVal d c scoreVal).eval base (imqSteinKernelVal_pure d c scorePure)
      (y, x, ())).val =
      add (add
        (div ((dotVal d sxV syV).eval base (dotVal_pure d sxP syP) (y, x, ())).val
             (rV.eval base rP (y, x, ())).val)
        (div ((dotVal d (subVecVal d sxV syV) diffV).eval base (dotVal_pure d sP dP) (y, x, ())).val
             (rAV.eval base rAP (y, x, ())).val))
        (sub
          (div (selection.ofRat (d : Rat)) (rAV.eval base rAP (y, x, ())).val)
          (div (mul (selection.ofRat 3) (diffSqV.eval base diffSqP (y, x, ())).val)
               (rAAV.eval base rAAP (y, x, ())).val)) := by
    simp only [imqSteinKernelVal, phrase_eval, BinaryOp.eval, LiteralForm.denote]; rfl
  have etaVec : ∀ z : ty.denote base, (fun idx : Shape.Index [d] => (⟨toVec z idx.1, trivial⟩ : base.Refined .all)) = z := by
    intro z; funext ⟨i, ⟨⟩⟩; rfl
  rw [lhsEval, dotVal_eval d sxP syP, dotVal_eval d sP dP, subVecVal_eval d sxP syP,
    subVecVal_eval d xP yP, hSX, hSY, hRAA, hRA, hR, hA, hDiffSq]
  simp only [xV, yV, phrase_eval, Var.get]
  unfold steinKernel imqKernel
  dsimp only
  rw [etaVec x, etaVec y]
  exact imq_vec_alg (toVec (scoreVal.eval base scorePure (x, ())))
    (toVec (scoreVal.eval base scorePure (y, ()))) (subVector (toVec x) (toVec y))
    (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
      (sqNorm (subVector (toVec x) (toVec y)))))).val
    (add (mul (selection.ofRat c.val) (selection.ofRat c.val))
      (sqNorm (subVector (toVec x) (toVec y))))

/-- Pure λCh multivariate Sliced IMQ Stein kernel `h_{p, r, g}^{IMQ(c)}(x, y)` on `ℝ^[d]`
(`c > 0`, total) for any pure slice direction pair `r, g : Val [] ℝ^[d]`. Context ordering: `[y, x]`. -/
@[trust_claim] def slicedImqSteinKernelVal (d : Nat) (c : Domain.RatIn .positive)
    (r g : [] ⊢ ℝ^[d])
    (scoreVal : [ℝ^[d]] ⊢ ℝ^[d]) :
    [ℝ^[d], ℝ^[d]] ⊢ ℝ :=
  let direction : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ r
  let projection : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ g
  let sx : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% x, y ⊢ dotVal d (scoreVal x) direction
  let sy : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% x, y ⊢ dotVal d (scoreVal y) direction
  let alignment : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% dotVal d direction projection
  let delta : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% x, y ⊢ dotVal d projection x - dotVal d projection y
  let distanceSq : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% delta^2
  let radiusSq : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% (c : ℝ>0)^2 + toNNReal distanceSq
  let radius : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% sqrt radiusSq
  let cube : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% radius * radiusSq
  let fifth : [ℝ^[d], ℝ^[d]] ⊢ ℝ>0 := ch% cube * radiusSq
  ch% sx * sy / radius + alignment * (sx - sy) * delta / cube +
    alignment^2 * ((1 : ℝ) / cube - 3 * distanceSq / fifth)

@[trust_claim] theorem slicedImqSteinKernelVal_pure (d : Nat) (c : Domain.RatIn .positive)
    {r g : Val [] (.tensor [d] (.real .all))} (rPure : Pure r) (gPure : Pure g)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal) :
    Pure (slicedImqSteinKernelVal d c r g scoreVal) := by
  let ty := Ty.tensor [d] (.real .all)
  have xP : Pure (.var (.tail .head) : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have yP : Pure (.var .head : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have rP := direction_pure rPure
  have gP := direction_pure gPure
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  change Phrase.admitted _ = true
  simp [slicedImqSteinKernelVal, Phrase.admitted, dotVal_pure d sxP rP, dotVal_pure d syP rP,
    dotVal_pure d rP gP, dotVal_pure d gP xP, dotVal_pure d gP yP]

/-- Exact semantic agreement between `slicedImqSteinKernelVal` and
`slicedSteinKernel _ r g (imqKernel 1 c hc)`. -/
@[trust_claim] theorem slicedImqSteinKernelVal_eval (d : Nat) (c : Domain.RatIn .positive)
    {r g : Val [] (.tensor [d] (.real .all))} (rPure : Pure r) (gPure : Pure g)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    (x y : (Ty.tensor [d] (.real .all)).denote base) :
    ((slicedImqSteinKernelVal d c r g scoreVal).eval base
      (slicedImqSteinKernelVal_pure d c rPure gPure scorePure) (y, x, ())).val =
    slicedSteinKernel
      (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
      (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))
      (imqKernel 1 (selection.ofRat c.val) (by
        rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr (Domain.holdsRat_positive c.property)))
      (toVec x) (toVec y) := by
  let ty := Ty.tensor [d] (.real .all)
  let xV : Val [ty, ty] ty := ch% x, y ⊢ x
  let yV : Val [ty, ty] ty := ch% x, y ⊢ y
  let rWV : Val [ty, ty] ty := ch% x, y ⊢ r
  let gWV : Val [ty, ty] ty := ch% x, y ⊢ g
  let sxVV : Val [ty, ty] ty := ch% x, y ⊢ scoreVal x
  let syVV : Val [ty, ty] ty := ch% x, y ⊢ scoreVal y
  let sxV := dotVal d sxVV rWV
  let syV := dotVal d syVV rWV
  let γV := dotVal d rWV gWV
  let diffV : Val [ty, ty] (.real .all) := ch% dotVal d gWV xV - dotVal d gWV yV
  let diffSqV : Val [ty, ty] (.real .all) := ch% diffV^2
  let cV : Val [ty, ty] (.real .positive) := ch% c
  let cSqV : Val [ty, ty] (.real .positive) := ch% cV^2
  let AV : Val [ty, ty] (.real .positive) := ch% cSqV + toNNReal diffSqV
  let radV : Val [ty, ty] (.real .positive) := ch% sqrt AV
  let radAV : Val [ty, ty] (.real .positive) := ch% radV * AV
  let radAAV : Val [ty, ty] (.real .positive) := ch% radAV * AV
  have xP : Pure xV := by change Phrase.admitted _ = true; simp [xV, Phrase.admitted, Ty.total, ty]
  have yP : Pure yV := by change Phrase.admitted _ = true; simp [yV, Phrase.admitted, Ty.total, ty]
  have rP : Pure rWV := direction_pure rPure
  have gP : Pure gWV := direction_pure gPure
  have sxVP := scoreLeft_pure scorePure
  have syVP := scoreRight_pure scorePure
  have sxP : Pure sxV := dotVal_pure d sxVP rP
  have syP : Pure syV := dotVal_pure d syVP rP
  have γP : Pure γV := dotVal_pure d rP gP
  have diffP : Pure diffV := by
    change Phrase.admitted _ = true
    simp [diffV, Phrase.admitted, dotVal_pure d gP xP, dotVal_pure d gP yP]
  have diffSqP : Pure diffSqV := by
    change Phrase.admitted _ = true; simp [diffSqV, Phrase.admitted, diffP]
  have AP : Pure AV := by change Phrase.admitted _ = true; simp [AV, cSqV, cV, Phrase.admitted, diffSqP]
  have radP : Pure radV := by change Phrase.admitted _ = true; simp [radV, Phrase.admitted, AP]
  have radAP : Pure radAV := by change Phrase.admitted _ = true; simp [radAV, Phrase.admitted, radP, AP]
  have radAAP : Pure radAAV := by change Phrase.admitted _ = true; simp [radAAV, Phrase.admitted, radAP, AP]
  have hRW := direction_eval rPure x y
  have hGW := direction_eval gPure x y
  have hSX := scoreLeft_eval scorePure x y
  have hSY := scoreRight_eval scorePure x y
  let δ := sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
               (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))
  have hDiff : (diffV.eval base diffP (y, x, ())).val = δ := by
    rw [eval_sub_val (dotVal_pure d gP xP) (dotVal_pure d gP yP) diffP,
      dotVal_eval d gP xP, dotVal_eval d gP yP, hGW]
    simp only [xV, yV, phrase_eval, Var.get, δ]
  have hDiffSq : (diffSqV.eval base diffSqP (y, x, ())).val = mul δ δ := by
    rw [eval_mul_all diffP diffP diffSqP, hDiff]
  have hA : (AV.eval base AP (y, x, ())).val =
      add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul δ δ) := by
    rw [eval_add_pos_clamp c diffSqP AP, hDiffSq, NNReal.toReal_ofReal (mul_self_nonnegative _)]
  have hRad : (radV.eval base radP (y, x, ())).val =
      (sqrt (NNReal.ofReal (add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul δ δ)))).val := by
    rw [eval_sqrt_pos AP radP, hA]; rfl
  have hRadA : (radAV.eval base radAP (y, x, ())).val =
      mul (radV.eval base radP (y, x, ())).val (AV.eval base AP (y, x, ())).val := by
    simp only [radAV, phrase_eval, BinaryOp.eval]; rfl
  have hRadAA : (radAAV.eval base radAAP (y, x, ())).val =
      mul (radAV.eval base radAP (y, x, ())).val (AV.eval base AP (y, x, ())).val := by
    simp only [radAAV, phrase_eval, BinaryOp.eval]; rfl
  have AEq : add (mul (selection.ofRat c.val) (selection.ofRat c.val))
      (sqNorm (subVector (vec1 (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x)))
        (vec1 (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))))) =
      add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul δ δ) := by
    unfold sqNorm subVector vec1
    show add _ (add zero _) = _
    rw [zero_add]
  have lhsEval : ((slicedImqSteinKernelVal d c r g scoreVal).eval base
      (slicedImqSteinKernelVal_pure d c rPure gPure scorePure) (y, x, ())).val =
      add (add
        (div (mul (sxV.eval base sxP (y, x, ())).val (syV.eval base syP (y, x, ())).val)
             (radV.eval base radP (y, x, ())).val)
        (div (mul (mul (γV.eval base γP (y, x, ())).val
                       (sub (sxV.eval base sxP (y, x, ())).val (syV.eval base syP (y, x, ())).val))
                  (diffV.eval base diffP (y, x, ())).val)
             (radAV.eval base radAP (y, x, ())).val))
        (mul (mul (γV.eval base γP (y, x, ())).val (γV.eval base γP (y, x, ())).val)
          (sub
            (div (selection.ofRat 1) (radAV.eval base radAP (y, x, ())).val)
            (div (mul (selection.ofRat 3) (diffSqV.eval base diffSqP (y, x, ())).val)
                 (radAAV.eval base radAAP (y, x, ())).val))) := by
    simp only [slicedImqSteinKernelVal, phrase_eval, BinaryOp.eval, LiteralForm.denote]; rfl
  have etaVec : ∀ z : ty.denote base, (fun idx : Shape.Index [d] => (⟨toVec z idx.1, trivial⟩ : base.Refined .all)) = z := by
    intro z; funext ⟨i, ⟨⟩⟩; rfl
  rw [lhsEval, dotVal_eval d sxVP rP, dotVal_eval d syVP rP, dotVal_eval d rP gP,
    hRW, hGW, hSX, hSY, hRadAA, hRadA, hRad, hA, hDiff, hDiffSq, ofRat_one]
  unfold slicedSteinKernel imqKernel
  dsimp only
  rw [etaVec x, etaVec y, AEq]
  unfold vec1
  let sx := FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (x, ()))) (toVec (r.eval base rPure ()))
  let sy := FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (y, ()))) (toVec (r.eval base rPure ()))
  let γ := FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))
  let AVal := add (mul (selection.ofRat c.val) (selection.ofRat c.val)) (mul δ δ)
  let rVal := (sqrt (NNReal.ofReal AVal)).val
  change add (add (div (mul sx sy) rVal)
        (div (mul (mul γ (sub sx sy)) δ) (mul rVal AVal)))
      (mul (mul γ γ) (sub (div one (mul rVal AVal))
        (div (mul (selection.ofRat 3) (mul δ δ)) (mul (mul rVal AVal) AVal)))) =
    add (add (mul (mul sx sy) (inverse rVal))
        (mul (mul γ sx) (div δ (mul rVal AVal))))
      (add (mul (mul γ (neg (div δ (mul rVal AVal)))) sy)
        (mul (mul γ γ) (sub (inverse (mul rVal AVal))
          (div (mul (selection.ofRat 3) (mul δ δ)) (mul rVal (mul AVal AVal))))))
  rw [mul_assoc rVal AVal AVal]
  simp only [div_eq_mul_inverse, one_mul]
  generalize sx = gsx; generalize sy = gsy; generalize γ = gγ; generalize δ = gδ
  generalize inverse rVal = gir; generalize inverse (mul rVal AVal) = girA
  generalize inverse (mul rVal (mul AVal AVal)) = girAA
  real_grind

/-- Pure λCh multivariate Sliced RBF Stein kernel `h_{p, r, g}^{RBF(a)}(x, y)` on `ℝ^[d]`
for any pure slice direction pair `r, g : Val [] ℝ^[d]`. Context ordering: `[y, x]`. -/
@[trust_claim] def slicedRbfSteinKernelVal (d : Nat) (invVar : Domain.RatIn .positive)
    (r g : [] ⊢ ℝ^[d])
    (scoreVal : [ℝ^[d]] ⊢ ℝ^[d]) :
    [ℝ^[d], ℝ^[d]] ⊢ ℝ :=
  let direction : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ r
  let projection : [ℝ^[d], ℝ^[d]] ⊢ ℝ^[d] := ch% x, y ⊢ g
  let sx : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% x, y ⊢ dotVal d (scoreVal x) direction
  let sy : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% x, y ⊢ dotVal d (scoreVal y) direction
  let alignment : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% dotVal d direction projection
  let delta : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% x, y ⊢ dotVal d projection x - dotVal d projection y
  let distanceSq : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% delta^2
  let a := invVar.val
  let halfPrecision := a / 2
  let kernel : [ℝ^[d], ℝ^[d]] ⊢ ℝ := ch% toReal (exp (-(halfPrecision * distanceSq)) : ℝ>0)
  ch% (sx * sy + alignment * (a * delta) * (sx - sy) +
    alignment^2 * (a - a^2 * distanceSq)) * kernel

@[trust_claim] theorem slicedRbfSteinKernelVal_pure (d : Nat) (invVar : Domain.RatIn .positive)
    {r g : Val [] (.tensor [d] (.real .all))} (rPure : Pure r) (gPure : Pure g)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal) :
    Pure (slicedRbfSteinKernelVal d invVar r g scoreVal) := by
  let ty := Ty.tensor [d] (.real .all)
  have xP : Pure (.var (.tail .head) : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have yP : Pure (.var .head : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have rP := direction_pure rPure
  have gP := direction_pure gPure
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  change Phrase.admitted _ = true
  simp [slicedRbfSteinKernelVal, Phrase.admitted, dotVal_pure d sxP rP, dotVal_pure d syP rP,
    dotVal_pure d rP gP, dotVal_pure d gP xP, dotVal_pure d gP yP]

/-- Exact semantic agreement between `slicedRbfSteinKernelVal` and
`slicedSteinKernel _ r g (rbfKernelPrec 1 a)`. -/
@[trust_claim] theorem slicedRbfSteinKernelVal_eval (d : Nat) (invVar : Domain.RatIn .positive)
    {r g : Val [] (.tensor [d] (.real .all))} (rPure : Pure r) (gPure : Pure g)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    (x y : (Ty.tensor [d] (.real .all)).denote base) :
    ((slicedRbfSteinKernelVal d invVar r g scoreVal).eval base
      (slicedRbfSteinKernelVal_pure d invVar rPure gPure scorePure) (y, x, ())).val =
    slicedSteinKernel
      (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
      (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))
      (rbfKernelPrec 1 (selection.ofRat invVar.val)) (toVec x) (toVec y) := by
  let ty := Ty.tensor [d] (.real .all)
  have xP : Pure (.var (.tail .head) : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have yP : Pure (.var .head : Val [ty, ty] ty) := by
    change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total, ty]
  have rP := direction_pure rPure
  have gP := direction_pure gPure
  have sxP := scoreLeft_pure scorePure
  have syP := scoreRight_pure scorePure
  have hR := direction_eval rPure x y
  have hG := direction_eval gPure x y
  have hSX := scoreLeft_eval scorePure x y
  have hSY := scoreRight_eval scorePure x y
  have etaVec : ∀ z : ty.denote base, (fun idx : Shape.Index [d] => (⟨toVec z idx.1, trivial⟩ : base.Refined .all)) = z := by
    intro z; funext ⟨i, ⟨⟩⟩; rfl
  have hHalf : selection.ofRat (invVar.val / 2) = half (selection.ofRat invVar.val) := by
    have h2 : selection.ofRat 2 = add one one := by
      rw [← ofRat_one, ← ofRat_add]; exact congrArg selection.ofRat (by decide +kernel)
    have hmul : mul (selection.ofRat 2) (selection.ofRat (invVar.val / 2)) = selection.ofRat invVar.val := by
      rw [← ofRat_mul]; apply congrArg selection.ofRat; grind
    have hh := add_half (selection.ofRat invVar.val)
    rw [h2] at hmul; real_grind
  simp only [slicedRbfSteinKernelVal, phrase_eval, UnaryOp.eval, BinaryOp.eval, LiteralForm.denote]
  rw [dotVal_eval d sxP rP, dotVal_eval d syP rP, dotVal_eval d rP gP,
    dotVal_eval d gP xP, dotVal_eval d gP yP, hR, hG, hSX, hSY]
  simp only [phrase_eval, Var.get]
  unfold slicedSteinKernel rbfKernelPrec sqNorm subVector vec1
  dsimp only
  rw [etaVec x, etaVec y]
  show mul (add (add (mul (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (x, ()))) (toVec (r.eval base rPure ())))
          (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (y, ()))) (toVec (r.eval base rPure ()))))
        (mul (mul (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ())))
            (mul (selection.ofRat invVar.val)
              (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))))
          (sub (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (x, ()))) (toVec (r.eval base rPure ())))
            (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (y, ()))) (toVec (r.eval base rPure ()))))))
      (mul (mul (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ())))
          (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))))
        (sub (selection.ofRat invVar.val)
          (mul (mul (selection.ofRat invVar.val) (selection.ofRat invVar.val))
            (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
              (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))))))))
      (exp (neg (mul (selection.ofRat (invVar.val / 2))
        (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
            (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
          (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
            (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))))))) =
    add (add (mul (mul (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (x, ()))) (toVec (r.eval base rPure ())))
          (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (y, ()))) (toVec (r.eval base rPure ()))))
        (exp (neg (mul (half (selection.ofRat invVar.val))
          (add zero (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
              (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
            (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
              (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))))))))
      (mul (mul (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ())))
          (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (x, ()))) (toVec (r.eval base rPure ()))))
        (mul (mul (selection.ofRat invVar.val)
            (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
              (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))))
          (exp (neg (mul (half (selection.ofRat invVar.val))
            (add zero (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
              (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))))))))))
      (add (mul (mul (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ())))
          (mul (neg (mul (selection.ofRat invVar.val)
              (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))))
            (exp (neg (mul (half (selection.ofRat invVar.val))
              (add zero (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                  (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
                (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                  (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))))))))))
          (FiniteVector.dotVector (toVec (scoreVal.eval base scorePure (y, ()))) (toVec (r.eval base rPure ()))))
        (mul (mul (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ())))
            (FiniteVector.dotVector (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))))
          (mul (sub (selection.ofRat invVar.val)
              (mul (mul (selection.ofRat invVar.val) (selection.ofRat invVar.val))
                (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                    (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
                  (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                    (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y))))))
            (exp (neg (mul (half (selection.ofRat invVar.val))
              (add zero (mul (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                  (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))
                (sub (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec x))
                  (FiniteVector.dotVector (toVec (g.eval base gPure ())) (toVec y)))))))))))
  rw [hHalf, zero_add]
  real_grind

/-- Certified `Unbiased` λCh 1D RBF KSD² U-statistic estimator over `count ≥ 2`
i.i.d. draws from any closed probability sampler `sampler : [] ⊢ Prob ℝ`. -/
@[trust_claim] theorem rbfKsd1D_unbiased (count : Nat) (hCount : 2 ≤ count)
    (invVar : Domain.RatIn .positive)
    {scoreVal : Val [.real .all] (.real .all)} (scorePure : Pure scoreVal)
    {samplerProg : [] ⊢ Prob (.real .all)}
    (sampler : FirstOrderInterpretation FirstOrderContext.nil (Syntax.FirstOrder.real .all) samplerProg)
    {ksdVal : Carrier}
    (ksdInt : HasRealIntegral
      (Measure.prod (sampler.kernel ()) (sampler.kernel ()) (sampler.graded.sfinite.measure ()))
      (fun pair => steinKernel (fun z _ => (scoreVal.eval base scorePure (⟨z 0, trivial⟩, ())).val)
        (rbfKernelPrec 1 (selection.ofRat invVar.val)) (vec1 pair.1.val) (vec1 pair.2.val))
      ksdVal) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count (rbfSteinKernel1DVal invVar scoreVal)).eval base
          (uStatisticVal_pure count FirstOrderContext.nil (Syntax.FirstOrder.real .all)
            (rbfSteinKernel1DVal_pure invVar scorePure))
          (table, input)).val)
      (fun _ => ksdVal) := by
  refine uStatisticVal_unbiased count hCount sampler (rbfSteinKernel1DVal_pure invVar scorePure)
    fun input => ?_
  cases input
  exact ksdInt.congr fun pair => (rbfSteinKernel1DVal_eval invVar scorePure pair.1 pair.2).symm

/-- Certified `Unbiased` λCh 1D IMQ KSD² U-statistic estimator over `count ≥ 2`
i.i.d. draws from any closed probability sampler `sampler : [] ⊢ Prob ℝ`. -/
@[trust_claim] theorem imqKsd1D_unbiased (count : Nat) (hCount : 2 ≤ count)
    (c : Domain.RatIn .positive)
    {scoreVal : Val [.real .all] (.real .all)} (scorePure : Pure scoreVal)
    {samplerProg : [] ⊢ Prob (.real .all)}
    (sampler : FirstOrderInterpretation FirstOrderContext.nil (Syntax.FirstOrder.real .all) samplerProg)
    {ksdVal : Carrier}
    (ksdInt : HasRealIntegral
      (Measure.prod (sampler.kernel ()) (sampler.kernel ()) (sampler.graded.sfinite.measure ()))
      (fun pair => steinKernel (fun z _ => (scoreVal.eval base scorePure (⟨z 0, trivial⟩, ())).val)
        (imqKernel 1 (selection.ofRat c.val) (by
          rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr (Domain.holdsRat_positive c.property)))
        (vec1 pair.1.val) (vec1 pair.2.val))
      ksdVal) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count (imqSteinKernel1DVal c scoreVal)).eval base
          (uStatisticVal_pure count FirstOrderContext.nil (Syntax.FirstOrder.real .all)
            (imqSteinKernel1DVal_pure c scorePure))
          (table, input)).val)
      (fun _ => ksdVal) := by
  refine uStatisticVal_unbiased count hCount sampler (imqSteinKernel1DVal_pure c scorePure)
    fun input => ?_
  cases input
  exact ksdInt.congr fun pair => (imqSteinKernel1DVal_eval c scorePure pair.1 pair.2).symm

/-- Certified `Unbiased` λCh multivariate Sliced RBF KSD² U-statistic estimator
over `count ≥ 2` i.i.d. draws from any closed `ℝ^[d]` sampler. -/
@[trust_claim] theorem slicedRbfKsd_unbiased (d count : Nat) (hCount : 2 ≤ count)
    (invVar : Domain.RatIn .positive)
    {r g : Val [] (.tensor [d] (.real .all))} (rPure : Pure r) (gPure : Pure g)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    {samplerProg : [] ⊢ Prob (.tensor [d] (.real .all))}
    (sampler : FirstOrderInterpretation FirstOrderContext.nil
      (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all)) samplerProg)
    {sksdVal : Carrier}
    (sksdInt : HasRealIntegral
      (Measure.prod (sampler.kernel ()) (sampler.kernel ()) (sampler.graded.sfinite.measure ()))
      (fun pair => slicedSteinKernel
        (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
        (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))
        (rbfKernelPrec 1 (selection.ofRat invVar.val)) (toVec pair.1) (toVec pair.2))
      sksdVal) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count (slicedRbfSteinKernelVal d invVar r g scoreVal)).eval base
          (uStatisticVal_pure count FirstOrderContext.nil
            (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all))
            (slicedRbfSteinKernelVal_pure d invVar rPure gPure scorePure))
          (table, input)).val)
      (fun _ => sksdVal) := by
  refine uStatisticVal_unbiased count hCount sampler
    (slicedRbfSteinKernelVal_pure d invVar rPure gPure scorePure) fun input => ?_
  cases input
  exact sksdInt.congr fun pair =>
    (slicedRbfSteinKernelVal_eval d invVar rPure gPure scorePure pair.1 pair.2).symm

/-- Certified `Unbiased` λCh multivariate RBF KSD² U-statistic estimator over
`count ≥ 2` i.i.d. draws from any closed `ℝ^[d]` sampler. -/
@[trust_claim] theorem rbfKsd_unbiased (d count : Nat) (hCount : 2 ≤ count)
    (invVar : Domain.RatIn .positive)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    {samplerProg : [] ⊢ Prob (.tensor [d] (.real .all))}
    (sampler : FirstOrderInterpretation FirstOrderContext.nil
      (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all)) samplerProg)
    {ksdVal : Carrier}
    (ksdInt : HasRealIntegral
      (Measure.prod (sampler.kernel ()) (sampler.kernel ()) (sampler.graded.sfinite.measure ()))
      (fun pair => steinKernel
        (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
        (rbfKernelPrec d (selection.ofRat invVar.val)) (toVec pair.1) (toVec pair.2))
      ksdVal) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count (rbfSteinKernelVal d invVar scoreVal)).eval base
          (uStatisticVal_pure count FirstOrderContext.nil
            (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all))
            (rbfSteinKernelVal_pure d invVar scorePure))
          (table, input)).val)
      (fun _ => ksdVal) := by
  refine uStatisticVal_unbiased count hCount sampler
    (rbfSteinKernelVal_pure d invVar scorePure) fun input => ?_
  cases input
  exact ksdInt.congr fun pair =>
    (rbfSteinKernelVal_eval d invVar scorePure pair.1 pair.2).symm

/-- Certified `Unbiased` λCh multivariate IMQ KSD² U-statistic estimator over
`count ≥ 2` i.i.d. draws from any closed `ℝ^[d]` sampler. -/
@[trust_claim] theorem imqKsd_unbiased (d count : Nat) (hCount : 2 ≤ count)
    (c : Domain.RatIn .positive)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    {samplerProg : [] ⊢ Prob (.tensor [d] (.real .all))}
    (sampler : FirstOrderInterpretation FirstOrderContext.nil
      (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all)) samplerProg)
    {ksdVal : Carrier}
    (ksdInt : HasRealIntegral
      (Measure.prod (sampler.kernel ()) (sampler.kernel ()) (sampler.graded.sfinite.measure ()))
      (fun pair => steinKernel
        (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
        (imqKernel d (selection.ofRat c.val) (by
          rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr (Domain.holdsRat_positive c.property)))
        (toVec pair.1) (toVec pair.2))
      ksdVal) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count (imqSteinKernelVal d c scoreVal)).eval base
          (uStatisticVal_pure count FirstOrderContext.nil
            (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all))
            (imqSteinKernelVal_pure d c scorePure))
          (table, input)).val)
      (fun _ => ksdVal) := by
  refine uStatisticVal_unbiased count hCount sampler
    (imqSteinKernelVal_pure d c scorePure) fun input => ?_
  cases input
  exact ksdInt.congr fun pair =>
    (imqSteinKernelVal_eval d c scorePure pair.1 pair.2).symm

/-- Certified `Unbiased` λCh multivariate Sliced IMQ KSD² U-statistic estimator
over `count ≥ 2` i.i.d. draws from any closed `ℝ^[d]` sampler. -/
@[trust_claim] theorem slicedImqKsd_unbiased (d count : Nat) (hCount : 2 ≤ count)
    (c : Domain.RatIn .positive)
    {r g : Val [] (.tensor [d] (.real .all))} (rPure : Pure r) (gPure : Pure g)
    {scoreVal : Val [.tensor [d] (.real .all)] (.tensor [d] (.real .all))}
    (scorePure : Pure scoreVal)
    {samplerProg : [] ⊢ Prob (.tensor [d] (.real .all))}
    (sampler : FirstOrderInterpretation FirstOrderContext.nil
      (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all)) samplerProg)
    {sksdVal : Carrier}
    (sksdInt : HasRealIntegral
      (Measure.prod (sampler.kernel ()) (sampler.kernel ()) (sampler.graded.sfinite.measure ()))
      (fun pair => slicedSteinKernel
        (fun z => toVec (scoreVal.eval base scorePure (fun idx => ⟨z idx.1, trivial⟩, ())))
        (toVec (r.eval base rPure ())) (toVec (g.eval base gPure ()))
        (imqKernel 1 (selection.ofRat c.val) (by
          rw [← ofRat_zero]; exact (ofRat_lt_iff 0 c.val).mpr (Domain.holdsRat_positive c.property)))
        (toVec pair.1) (toVec pair.2))
      sksdVal) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((uStatisticVal count (slicedImqSteinKernelVal d c r g scoreVal)).eval base
          (uStatisticVal_pure count FirstOrderContext.nil
            (Syntax.FirstOrder.tensor [d] (Syntax.FirstOrder.real .all))
            (slicedImqSteinKernelVal_pure d c rPure gPure scorePure))
          (table, input)).val)
      (fun _ => sksdVal) := by
  refine uStatisticVal_unbiased count hCount sampler
    (slicedImqSteinKernelVal_pure d c rPure gPure scorePure) fun input => ?_
  cases input
  exact sksdInt.congr fun pair =>
    (slicedImqSteinKernelVal_eval d c rPure gPure scorePure pair.1 pair.2).symm

end RePPL.Inference.ADEV.Stein

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
