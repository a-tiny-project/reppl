module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Carrier.Kernel.Reduction
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
public import RePPL.Ch.Carrier.Reduce
public import RePPL.Ch.Meaning.Measurable.Substitution
public import RePPL.Ch.Surface.Derived.Memo
public import RePPL.Refinement
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Tools
public import RePPL.Inference.Core.Guarantee
public import Probability.Analysis.Real.Sequence
public import Probability.Inference.Derivative.Continuous.Integral
public import Probability.Measure.Convergence
public import Probability.Measure.Integral.Bounded
public import Probability.Measure.Integral.Density.Real
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! `monteCarlo N`: a sampler's mean as Church code, and its two grades.

A sampler's program run `N` times independently is a `vmap` over a tabulated
index tensor, with the program renamed under the index binder so that no run
reads another. The estimate is Church code over the drawn table: the mean of
the integrand read at each entry. Neither is a Lean function of the draws.

The three grades are three relations, never one relation with a flag.
`Unbiased` says the estimate's expectation under the draws is the target.
`MeanSquareConsistent` says the estimate's mean-square error goes to zero as
the number of draws grows, given the integrand's finite second moment, which it
names as its own hypothesis. `ConsistentInProbability` says the estimate falls
within every tolerance of the target with probability tending to one.

Unbiasedness of the plain mean is the mean law of a probability `vmap` in
`RePPL/Ch/Carrier/Kernel/Reduction.lean`, one application with every entry's
expectation the sampler's own. Its mean-square error is the variance over the
number of draws: the error expands into one term per pair of entries, a
diagonal term is one entry's centred second moment, and a cross term is a
product of two independent centred entries, whose expectation is zero. The
coordinate and pair laws of the same file supply both. No measure theory is
proved here, only the algebra of finite sums and the limit of a reciprocal.

A self-normalized estimate divides one mean by another. A ratio of
mean-square consistent estimates need not be mean-square consistent, since the
denominator comes arbitrarily close to zero with positive probability. It is
consistent in probability wherever the denominator's limit is nonzero, by
Probability's continuous mapping law for quotients. Importance weights make the
denominator's limit the scored model's mass, so self-normalized importance
sampling answers the real integral request under that guarantee.

Unbiasedness qualifies the real integral request, which `derive` answers with
`monteCarloPlan`. Its one analytic premise is the integrand's
expectation, and a registered `IntegrandBound` closes it: a bounded measurable
integrand has a finite signed integral under every probability.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact.Forms.MonteCarlo

open RePPL.Inference.Exact.Requests

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Kernel RePPL.Ch.Carrier.Reduce RePPL.Ch.Meaning.Space RePPL.Ch.Carrier.Scalar RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution
open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction
open Probability.Inference

variable {context : Ctx} {ty : Ty}

/-! ### The estimator as Church code -/

/-- `count` independent runs of a program, one at each index of a tabulated
index tensor. The program is renamed under the index binder, so every run reads
the caller's environment and no run reads its index. -/
@[trust_claim] def monteCarloDraws (count : Nat) (program : context ⊢ Prob ty) :
    context ⊢ Prob (ty^[count]) :=
  ch% vmap (tabulate fun (lane : Fin [count]) => lane) fun lane =>
    program.rename (Renaming.weaken (.index [count]))

/-- The replacement that reads the integrand at one entry of the drawn table:
its sample is that entry, and every other variable is the caller's. -/
@[trust_claim] def entrySubstitution (count : Nat) :
    Substitution (ty :: context) (.index [count] :: .tensor [count] ty :: context)
  | _, .head => ch% draws, index ⊢ draws[index]
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- The Monte Carlo estimate over a drawn table: the mean of the integrand at
each entry. It is Church code, read at the table the draws deliver. -/
@[trust_claim] def monteCarloEstimate (count : Nat) (integrand : (context, ty) ⊢ ℝ) :
    (context, ty^[count]) ⊢ ℝ :=
  ch% mean (tabulate fun (index : Fin [count]) => integrand.subst (entrySubstitution count))

/-- Every replacement the entry substitution makes is pure: the entry reads a
table at an index, and every other variable has a first-order type. -/
@[trust_claim] theorem entrySubstitution_pure (count : Nat)
    (environment : FirstOrderContext context) (result : FirstOrder ty) :
    ∀ {replacement : Ty} (boundVar : Var (ty :: context) replacement),
      Pure (entrySubstitution count boundVar)
  | _, .head => by
      change Phrase.admitted _ = true
      simp [entrySubstitution, Phrase.admitted, Ty.total, result.total]
  | _, .tail boundVar => (environment.lookup boundVar).total

/-- The estimate is pure when the integrand is. -/
@[trust_claim] theorem monteCarloEstimate_pure (count : Nat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) :
    Pure (monteCarloEstimate count integrand) := by
  have entries := subst_pure integrandPure (entrySubstitution count)
    (entrySubstitution_pure count environment result)
  change Phrase.admitted _ = true
  simp only [monteCarloEstimate, Val.mean, Phrase.admitted, Bool.true_and]
  exact entries

/-- The estimate at a drawn table is the mean of the integrand at its entries. -/
@[trust_claim] theorem monteCarloEstimate_eval (count : Nat) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (pure : Pure (monteCarloEstimate count integrand))
    (table : Shape.Index [count] → ty.denote base) (input : Env base context) :
    ((monteCarloEstimate count integrand).eval base pure (table, input)).val =
      base.mul (base.rat (Shape.reciprocalCount [count]))
        (base.reduceAt .sum .all rfl fun index =>
          integrand.eval base integrandPure (table index, input)).val := by
  simp only [monteCarloEstimate, Val.mean, phrase_eval]
  change base.mul _ (base.reduceAt .sum .all rfl fun index =>
    (integrand.subst (entrySubstitution count)).eval base _ (index, table, input)).val = _
  congr 1
  apply congrArg Subtype.val
  congr 1
  funext index
  refine Phrase.eval_subst base integrand (entrySubstitution count) (table index, input)
    (index, table, input) ?_ integrandPure _
  intro _ boundVar _
  cases boundVar with
  | head =>
      change Phrase.eval base (Val.tensorIndex (.var (.tail .head)) (.var .head)) _ _ = _
      simp only [phrase_eval, Var.get]
  | tail boundVar =>
      change Phrase.eval base (Val.var (.tail (.tail boundVar))) _ _ = _
      simp only [phrase_eval, Var.get]

/-! ### Interpretation and measurability -/

variable {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The index tensor is measurable: each entry is its own index. -/
@[trust_claim] theorem index_tensor_measurable (count : Nat) :
    ValueMeasurable environment (.tensor [count] (.index [count]))
      (.tabulate (.var .head) : context ⊢ Fin [count]^[count]) (FirstOrder.index [count]).total :=
  ValueMeasurable.tabulate
    (ValueMeasurable.var (FirstOrderContext.cons (.index [count]) environment) .head)

/-! ### The estimate's value -/

/-- A sum of copies of one value, one per entry of a list, is the list's length
times the value. -/
@[trust_claim] theorem fold_const {α : Type} (value : Carrier) :
    (entries : List α) →
      entries.foldr (fun _ total => base.add value total) (base.rat 0) =
        base.mul (base.rat entries.length) value
  | [] => by
      change Dedekind.selection.ofRat 0 = Dedekind.mul (Dedekind.selection.ofRat 0) value
      rw [Dedekind.ofRat_zero]
      exact (Dedekind.multiplicativeSelection.ring.zero_mul value).symm
  | _ :: rest => by
      rw [List.foldr_cons, fold_const value rest]
      change Dedekind.add value (Dedekind.mul (Dedekind.selection.ofRat rest.length) value) =
        Dedekind.mul (Dedekind.selection.ofRat ((rest.length + 1 : Nat) : Rat)) value
      rw [show ((rest.length + 1 : Nat) : Rat) = (rest.length : Rat) + 1 by push_cast; rfl,
        Dedekind.ofRat_add, Dedekind.ofRat_one, Dedekind.mul_comm (Dedekind.add _ _) value,
        Dedekind.mul_add, Dedekind.mul_one, Dedekind.add_comm, Dedekind.mul_comm value]

/-- The index list of a one-axis shape has one index per draw. -/
@[trust_claim] theorem enumerate_length (count : Nat) :
    (Shape.enumerate [count]).length = count := by
  simp [Shape.enumerate, List.map_const']

/-- The reciprocal count of a nonempty axis times its count is one. -/
@[trust_claim] theorem reciprocalCount_mul (count : Nat) (positive : 0 < count) :
    Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
        (Dedekind.selection.ofRat (count : Rat)) = Dedekind.one := by
  rw [← Dedekind.ofRat_mul]
  have unit : (Shape.reciprocalCount [count]) * (count : Rat) = 1 := by
    simp only [Shape.reciprocalCount, enumerate_length]
    have nonzero : (count : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp positive
    rw [Rat.divInt_eq_div, Rat.intCast_natCast, Rat.div_mul_cancel nonzero, Rat.intCast_one]
  rw [unit, Dedekind.ofRat_one]

/-- The mean of copies of one value over a nonempty shape is that value. -/
@[trust_claim] theorem mean_const (count : Nat) (positive : 0 < count) (value : Carrier) :
    base.mul (base.rat (Shape.reciprocalCount [count]))
        (base.reduceAt .sum .all rfl fun _ : Shape.Index [count] => ⟨value, trivial⟩).val =
      value := by
  rw [realReduce_sum_eq_listSum, ← Shape.fold_eq_listSum Dedekind.additiveLaws]
  change base.mul _ ((Shape.enumerate [count]).foldr
    (fun _ total => base.add value total) Dedekind.zero) = value
  rw [← Dedekind.ofRat_zero]
  have folded := fold_const value (Shape.enumerate [count])
  change (Shape.enumerate [count]).foldr (fun _ total => base.add value total)
    (Dedekind.selection.ofRat 0) = base.mul (base.rat (Shape.enumerate [count]).length) value at folded
  rw [folded, enumerate_length]
  change Dedekind.mul (Dedekind.selection.ofRat _)
    (Dedekind.mul (Dedekind.selection.ofRat _) value) = value
  rw [← Dedekind.mul_assoc, reciprocalCount_mul count positive, Dedekind.mul_comm, Dedekind.mul_one]

/-! ### Unbiasedness -/

/-- An estimate is unbiased for a target when, at every input, its expectation
under the draws is the target. -/
@[trust_claim] def Unbiased {α β : Type} {source : Space α} {target : Space β}
    (draws : Kernel source target) (estimate : α → β → Carrier) (value : α → Carrier) : Prop :=
  ∀ input, HasRealIntegral (draws input) (estimate input) (value input)

/-! ### The draws at a kernel

A Monte Carlo table is `count` independent draws from one sampler. The facts
below read only that: a kernel on tables that is, at every input, the product
of one copy of the sampler's kernel per index. Every reading of the draws,
whatever proves their law, takes them from here. -/

/-- Every entry of draws with the product law has the sampler's law, read
through a signed integral. -/
@[trust_claim] theorem Draws.coordinate (count : Nat)
    (sampler : GradedKernel environment.space result.space .prob)
    {draws : Kernel environment.space (FirstOrder.tensor [count] result).space}
    (law : ∀ input, draws input = (GradedKernel.product [count] fun _ => sampler).kernel input)
    (index : Shape.Index [count]) (input : Env base context) {function : ty.denote base → Carrier}
    {value : Carrier} (integral : HasRealIntegral (sampler.kernel input) function value) :
    HasRealIntegral (draws input) (fun table => function (table index)) value := by
  rw [law input]
  exact GradedKernel.hasRealIntegral_product_coordinate [count] (fun _ => sampler) index input
    integral

/-- Two distinct entries of draws with the product law are independent, read
through signed integrals. -/
@[trust_claim] theorem Draws.pair_mul (count : Nat)
    (sampler : GradedKernel environment.space result.space .prob)
    {draws : Kernel environment.space (FirstOrder.tensor [count] result).space}
    (law : ∀ input, draws input = (GradedKernel.product [count] fun _ => sampler).kernel input)
    {first second : Shape.Index [count]} (distinct : first ≠ second) (input : Env base context)
    {left right : ty.denote base → Carrier} {leftValue rightValue : Carrier}
    (leftIntegral : HasRealIntegral (sampler.kernel input) left leftValue)
    (rightIntegral : HasRealIntegral (sampler.kernel input) right rightValue) :
    HasRealIntegral (draws input)
      (fun table => base.mul (left (table first)) (right (table second)))
      (base.mul leftValue rightValue) := by
  rw [law input]
  exact GradedKernel.hasRealIntegral_product_pair_mul [count] (fun _ => sampler) distinct input
    leftIntegral rightIntegral

/-- The Monte Carlo mean of a nonempty number of draws with the product law is
unbiased at one input for the integrand's expectation there. -/
@[trust_claim] theorem Draws.mean_unbiased (count : Nat) (positive : 0 < count)
    (sampler : GradedKernel environment.space result.space .prob)
    {draws : Kernel environment.space (FirstOrder.tensor [count] result).space}
    (law : ∀ input, draws input = (GradedKernel.product [count] fun _ => sampler).kernel input)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {target : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => (integrand.eval base integrandPure (sample, input)).val) target) :
    HasRealIntegral (draws input)
      (fun table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure) (table, input)).val)
      target := by
  have mean : HasRealIntegral ((GradedKernel.product [count] fun _ => sampler).kernel input)
      (fun table =>
        base.mul (base.rat (Shape.reciprocalCount [count]))
          (base.reduceAt .sum .all rfl fun index =>
            integrand.eval base integrandPure (table index, input)).val)
      (base.mul (base.rat (Shape.reciprocalCount [count]))
        (base.reduceAt .sum .all rfl fun _ : Shape.Index [count] => ⟨target, trivial⟩).val) :=
    (GradedKernel.hasRealIntegral_product_real_sum [count] (fun _ => sampler) input
        (function := fun sample => (integrand.eval base integrandPure (sample, input)).val)
        (values := fun _ => target) (fun _ => integral)).smul
      _
  rw [mean_const count positive] at mean
  rw [law input]
  simp only [monteCarloEstimate_eval count integrandPure]
  exact mean

/-! ### The draws at a first-order interpretation -/

/-- The draws are safe everywhere when the sampler is: the sampler, renamed
under the index binder, once per index. -/
@[trust_claim] theorem drawsFirstOrder (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.tensor [count] result)
      (monteCarloDraws count program) :=
  .vmap (.index [count]) (FirstOrder.index [count]).total
    (sampler.rename (Renaming.weaken (.index [count]))
      (FirstOrderContext.cons (.index [count]) environment))

/-- The draws' kernel is the product of one copy of the sampler's kernel per
index, at any readings of the draws and of the sampler. No copy reads its
index. -/
@[trust_claim] theorem draws_kernel (count : Nat) {program : context ⊢ Prob ty}
    (draws : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment (.tensor [count] result)
      (monteCarloDraws count program))
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (input : Env base context) :
    draws.kernel input = (GradedKernel.product [count] fun _ => sampler.graded).kernel input := by
  have renamed := sampler.rename (Renaming.weaken (.index [count]))
    (FirstOrderContext.cons (.index [count]) environment)
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_vmap_apply (.index [count]) draws
      renamed (FirstOrder.index [count]).total input).trans
    ?_
  exact GradedKernel.product_congr_at [count] _ _ input input fun _ =>
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_rename_apply renamed sampler _).trans
      (congrArg (fun environmentValue => sampler.kernel environmentValue)
        (Renaming.eval_tail base _ input))

/-- The Monte Carlo mean over the draws read first-order from the sampler's
reading is unbiased at one input for the integrand's expectation there. -/
@[trust_claim] theorem monte_carlo_delivers (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {target : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => (integrand.eval base integrandPure (sample, input)).val) target) :
    HasRealIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure) (table, input)).val)
      target :=
  Draws.mean_unbiased count positive sampler.graded (draws_kernel count (drawsFirstOrder count
      sampler) sampler) integrandPure
    input integral

/-- The Monte Carlo mean of a nonempty number of draws is unbiased at one
input for the integrand's expectation there. Every entry of the draws has the
sampler's law at that input, so every entry's expectation is the target, and
the mean of copies of the target is the target. -/
@[trust_claim] theorem monte_carlo_unbiased_at (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {target : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => (integrand.eval base integrandPure (sample, input)).val) target) :
    HasRealIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure) (table, input)).val)
      target :=
  monte_carlo_delivers count positive sampler integrandPure input integral

/-- The Monte Carlo mean of a nonempty number of draws is unbiased for the
integrand's expectation under the sampler, at every input. -/
@[trust_claim] theorem monte_carlo_unbiased (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target : Env base context → Carrier}
    (integral : ∀ input,
      HasRealIntegral (sampler.kernel input)
        (fun sample => (integrand.eval base integrandPure (sample, input)).val) (target input)) :
    Unbiased (drawsFirstOrder count sampler).kernel
      (fun input table =>
        ((monteCarloEstimate count integrand).eval base
          (monteCarloEstimate_pure count environment result integrandPure) (table, input)).val)
      target :=
  fun input =>
    monte_carlo_delivers count positive sampler integrandPure input (integral input)

/-! ### Mean-square consistency -/

/-- Every entry of the draws has the sampler's law, read through a signed
integral. -/
@[trust_claim] theorem draws_coordinate (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (index : Shape.Index [count]) (input : Env base context) {function : ty.denote base → Carrier}
    {value : Carrier} (integral : HasRealIntegral (sampler.kernel input) function value) :
    HasRealIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table => function (table index)) value :=
  Draws.coordinate count sampler.graded (draws_kernel count _ sampler) index input integral

/-- Two distinct entries of the draws are independent, read through signed
integrals. -/
@[trust_claim] theorem draws_pair_mul (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {first second : Shape.Index [count]} (distinct : first ≠ second) (input : Env base context)
    {left right : ty.denote base → Carrier} {leftValue rightValue : Carrier}
    (leftIntegral : HasRealIntegral (sampler.kernel input) left leftValue)
    (rightIntegral : HasRealIntegral (sampler.kernel input) right rightValue) :
    HasRealIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table => base.mul (left (table first)) (right (table second)))
      (base.mul leftValue rightValue) :=
  Draws.pair_mul count sampler.graded (draws_kernel count _ sampler) distinct input leftIntegral
    rightIntegral

/-- The mean-square error of the Monte Carlo mean over `count + 1` draws is the
integrand's variance over `count + 1`. The error expands into one term per pair
of entries: a diagonal term is one entry's centred second moment, the variance,
and a cross term is a product of two independent centred entries, whose
expectation is zero. -/
@[trust_claim] theorem Draws.mean_square_error (count : Nat)
    (sampler : GradedKernel environment.space result.space .prob)
    {draws : Kernel environment.space (FirstOrder.tensor [count + 1] result).space}
    (law : ∀ input, draws input = (GradedKernel.product [count + 1] fun _ => sampler).kernel input)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {mean variance : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => (integrand.eval base integrandPure (sample, input)).val) mean)
    (secondMoment : HasRealIntegral (sampler.kernel input)
      (fun sample =>
        base.mul (base.sub ((integrand.eval base integrandPure (sample, input)).val) mean)
          (base.sub ((integrand.eval base integrandPure (sample, input)).val) mean))
      variance) :
    HasRealIntegral (draws input)
      (fun table =>
        base.mul
          (base.sub
            (((monteCarloEstimate (count + 1) integrand).eval base
              (monteCarloEstimate_pure (count + 1) environment result integrandPure)
              (table, input)).val)
            mean)
          (base.sub
            (((monteCarloEstimate (count + 1) integrand).eval base
              (monteCarloEstimate_pure (count + 1) environment result integrandPure)
              (table, input)).val)
            mean))
      (base.mul (base.rat (Shape.reciprocalCount [count + 1])) variance) := by
  classical
  let reciprocal := base.rat (Shape.reciprocalCount [count + 1])
  let reading := fun sample => (integrand.eval base integrandPure (sample, input)).val
  let centred := fun (index : Shape.Index [count + 1])
      (table : Shape.Index [count + 1] → ty.denote base) =>
    base.sub (reading (table index)) mean
  have probability : Measure.IsProbability (draws input) := by
    rw [law input]
    exact (GradedKernel.product [count + 1] fun _ => sampler).probability rfl input
  have centredIntegral : HasRealIntegral (sampler.kernel input)
      (fun sample => base.sub (reading sample) mean) (base.rat 0) := by
    have difference := integral.sub
      ⟨IntegralParts.const (sampler.probability rfl input) mean,
        IntegralParts.const_value _ mean⟩
    rw [Dedekind.sub_self, ← Dedekind.ofRat_zero] at difference
    exact difference
  -- One term per pair of entries.
  have pair : ∀ first second, HasRealIntegral (draws input)
      (fun table => base.mul (centred first table) (centred second table))
      (if first = second then variance else base.rat 0) := by
    intro first second
    by_cases same : first = second
    · subst same
      simp only [↓reduceIte]
      exact Draws.coordinate (count + 1) sampler law first input secondMoment
    · simp only [same, ↓reduceIte]
      have cross := Draws.pair_mul (count + 1) sampler law same input centredIntegral
        centredIntegral
      have vanish :
          base.mul (base.rat 0) (base.rat 0) = base.rat 0 := by
        change Dedekind.mul (Dedekind.selection.ofRat 0) (Dedekind.selection.ofRat 0) =
          Dedekind.selection.ofRat 0
        rw [Dedekind.ofRat_zero]
        exact Dedekind.zero_mul _
      rw [vanish] at cross
      exact cross
  -- Each row sums to the variance, because the entries are distinct.
  have row : ∀ first, HasRealIntegral (draws input)
      (fun table => Dedekind.additiveLaws.listSum ((Shape.enumerate [count + 1]).map
        fun second => base.mul (centred first table) (centred second table))) variance := by
    intro first
    have summed := HasRealIntegral.listSum probability (pair first) (Shape.enumerate [count + 1])
    rw [Dedekind.additiveLaws.listSum_map_eq_single (Shape.enumerate [count + 1]) first
      (RePPL.Ch.Syntax.Shape.enumerate_nodup [count + 1]) (Shape.mem_enumerate [count + 1] first)
      (fun second => if first = second then variance else base.rat 0)
      fun _ _ different => (ite_eq_right fun same => different same.symm).trans Dedekind.ofRat_zero,
      ite_eq_left rfl] at summed
    exact summed
  have rows := HasRealIntegral.listSum probability row (Shape.enumerate [count + 1])
  rw [Dedekind.listSum_map_const, enumerate_length] at rows
  have scaled := (rows.smul reciprocal).smul reciprocal
  have value : base.mul reciprocal (base.mul reciprocal
      (base.mul (base.rat ((count + 1 : Nat) : Rat)) variance)) =
      base.mul reciprocal variance := by
    change Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]))
        (Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]))
          (Dedekind.mul (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) variance)) =
      Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1])) variance
    rw [← Dedekind.mul_assoc (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]))
        (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) variance,
      reciprocalCount_mul (count + 1) (Nat.succ_pos count), Dedekind.mul_comm Dedekind.one,
      Dedekind.mul_one]
  refine ((congrArg (HasRealIntegral (draws input) _) value).mp scaled).congr
    fun table => ?_
  have unit := mean_const (count + 1) (Nat.succ_pos count) mean
  rw [realReduce_sum_eq_listSum] at unit
  rw [monteCarloEstimate_eval (count + 1) integrandPure]
  have summed := reduceAt_sum_eq_listSum (domain := .all) (shape := [count + 1]) rfl
    (fun index => integrand.eval base integrandPure (table index, input))
  rw [summed]
  exact (Dedekind.listSum_centred_square (Shape.enumerate [count + 1]) _ mean
    (fun index => reading (table index)) (fun _ => mean) unit).symm

/-- The mean-square error of the Monte Carlo mean over `count + 1` draws is the
integrand's variance over `count + 1`. -/
@[trust_claim] theorem monte_carlo_mean_square_error (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) (input : Env base context)
    {mean variance : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => (integrand.eval base integrandPure (sample, input)).val) mean)
    (secondMoment : HasRealIntegral (sampler.kernel input)
      (fun sample =>
        base.mul (base.sub ((integrand.eval base integrandPure (sample, input)).val) mean)
          (base.sub ((integrand.eval base integrandPure (sample, input)).val) mean))
      variance) :
    HasRealIntegral ((drawsFirstOrder (count + 1) sampler).kernel input)
      (fun table =>
        base.mul
          (base.sub
            (((monteCarloEstimate (count + 1) integrand).eval base
              (monteCarloEstimate_pure (count + 1) environment result integrandPure)
              (table, input)).val)
            mean)
          (base.sub
            (((monteCarloEstimate (count + 1) integrand).eval base
              (monteCarloEstimate_pure (count + 1) environment result integrandPure)
              (table, input)).val)
            mean))
      (base.mul (base.rat (Shape.reciprocalCount [count + 1])) variance) :=
  Draws.mean_square_error count sampler.graded (draws_kernel (count + 1) _ sampler) integrandPure
    input integral secondMoment

/-- The reciprocal count of `count + 1` draws is the reciprocal of the count. -/
@[trust_claim] theorem reciprocalCount_eq_inverse (count : Nat) :
    Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]) =
      Dedekind.inverse (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) := by
  have positive : Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) :=
    Dedekind.ofRat_succ_positive count
  have nonzero : Dedekind.selection.ofRat ((count + 1 : Nat) : Rat) ≠ Dedekind.zero := fun same =>
    Dedekind.lt_irrefl Dedekind.zero (same ▸ positive)
  rw [← Dedekind.mul_one (Dedekind.selection.ofRat _), ← Dedekind.mul_inverse_cancel nonzero,
    ← Dedekind.mul_assoc, reciprocalCount_mul (count + 1) (Nat.succ_pos count),
    Dedekind.mul_comm Dedekind.one, Dedekind.mul_one]

/-- The reciprocal count of `count + 1` draws goes to zero as the count grows. -/
@[trust_claim] theorem reciprocalCount_null :
    Probability.Analysis.Real.ConvergesTo
      (fun count => Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]))
      Dedekind.zero := by
  intro epsilon positive
  rcases Dedekind.exists_positive_inverse_below positive with ⟨stage, stagePositive, small⟩
  refine ⟨stage, fun index later => ?_⟩
  have grown : Dedekind.le (Dedekind.selection.ofRat (stage : Rat))
      (Dedekind.selection.ofRat ((index + 1 : Nat) : Rat)) :=
    (Dedekind.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_succ_of_le later))
  have below :=
    Dedekind.lt_of_le_of_lt (Dedekind.inverse_le_inverse_of_positive stagePositive grown) small
  have nonnegative : Dedekind.le Dedekind.zero
      (Dedekind.inverse (Dedekind.selection.ofRat ((index + 1 : Nat) : Rat))) :=
    Dedekind.inverse_nonnegative (Dedekind.le_trans stagePositive.left grown)
  show Dedekind.lt
    (Probability.Analysis.Real.abs
      (Dedekind.sub (Dedekind.selection.ofRat (Shape.reciprocalCount [index + 1])) Dedekind.zero))
    epsilon
  rw [reciprocalCount_eq_inverse, Dedekind.sub_zero,
    Probability.Analysis.Real.abs_of_nonnegative nonnegative]
  exact below

/-- A fixed value scaled by the reciprocal count goes to zero as the count
grows. -/
@[trust_claim] theorem reciprocalCount_mul_null (value : Carrier) :
    Probability.Analysis.Real.ConvergesTo
      (fun count => base.mul (base.rat (Shape.reciprocalCount [count + 1])) value)
      Dedekind.zero := by
  have scaled := Probability.Analysis.Real.approaches_mul
    Probability.Analysis.Real.approaches_displacement
    (Probability.Analysis.Real.approaches_const value)
  have vanish : Dedekind.mul Dedekind.zero value = Dedekind.zero :=
    Dedekind.multiplicativeSelection.ring.zero_mul value
  rw [vanish] at scaled
  refine Probability.Analysis.Real.convergesTo_of_approaches scaled (fun count => ?_)
    reciprocalCount_null
  show Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]) ≠ Dedekind.zero
  rw [reciprocalCount_eq_inverse]
  intro zero
  have successor : Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) :=
    Dedekind.ofRat_succ_positive count
  have positive := Dedekind.inverse_of_positive_positive successor
  rw [zero] at positive
  exact Dedekind.lt_irrefl Dedekind.zero positive

/-- A reading has a finite second moment about `mean` under a kernel when its
centred square has a signed integral at every input: the variance. -/
@[trust_claim] def FiniteSecondMoment {α β : Type} {source : Space α} {target : Space β}
    (kernel : Kernel source target) (reading : α → β → Carrier) (mean variance : α → Carrier) :
    Prop :=
  ∀ input,
    HasRealIntegral (kernel input)
      (fun sample =>
        base.mul (base.sub (reading input sample) (mean input))
          (base.sub (reading input sample) (mean input)))
      (variance input)

/-- A family of estimates, one for each number of draws, is mean-square
consistent for a target when at every input the estimate's mean-square error
has a signed integral at every count and those errors go to zero as the count
grows. The family is indexed by `count` and runs `count + 1` draws, so no
member averages over nothing. -/
@[trust_claim] def MeanSquareConsistent {α : Type} {source : Space α} {tables : Nat → Type}
    {targets : (count : Nat) → Space (tables count)}
    (draws : (count : Nat) → Kernel source (targets count))
    (estimate : (count : Nat) → α → tables count → Carrier) (value : α → Carrier) : Prop :=
  ∀ input,
    ∃ errors : Nat → Carrier,
      (∀ count,
          HasRealIntegral (draws count input)
            (fun table =>
              base.mul (base.sub (estimate count input table) (value input))
                (base.sub (estimate count input table) (value input)))
            (errors count)) ∧ Probability.Analysis.Real.ConvergesTo errors Dedekind.zero

/-- The Monte Carlo mean is mean-square consistent for the integrand's
expectation when the integrand has a finite second moment. -/
@[trust_claim] theorem monte_carlo_meanSquareConsistent {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target variance : Env base context → Carrier}
    (integral : ∀ input,
      HasRealIntegral (sampler.kernel input)
        (fun sample => (integrand.eval base integrandPure (sample, input)).val) (target input))
    (secondMoment : FiniteSecondMoment sampler.kernel
      (fun input sample => (integrand.eval base integrandPure (sample, input)).val) target
      variance) :
    MeanSquareConsistent (fun count => (drawsFirstOrder (count + 1) sampler).kernel)
      (fun count input table =>
        ((monteCarloEstimate (count + 1) integrand).eval base
          (monteCarloEstimate_pure (count + 1) environment result integrandPure)
          (table, input)).val)
      target :=
  fun input =>
    ⟨fun count => base.mul (base.rat (Shape.reciprocalCount [count + 1])) (variance input),
      fun count =>
        monte_carlo_mean_square_error count sampler integrandPure input (integral input)
          (secondMoment input),
      reciprocalCount_mul_null (variance input)⟩

/-! ### Consistency in probability

`ConsistentInProbability` reads Probability's `ConvergesInProbability` at each
input. Mean-square consistency implies it by Chebyshev's inequality, so every
plain mean with a finite second moment has it. -/

/-- A family of estimates, one for each number of draws, is consistent in
probability for a target when at every input the estimate converges in
probability to the target as the count grows. -/
@[trust_claim] def ConsistentInProbability {α : Type} {source : Space α} {tables : Nat → Type}
    {targets : (count : Nat) → Space (tables count)}
    (draws : (count : Nat) → Kernel source (targets count))
    (estimate : (count : Nat) → α → tables count → Carrier) (value : α → Carrier) : Prop :=
  ∀ input,
    ConvergesInProbability (fun count => draws count input) (fun count => estimate count input)
      (value input)

/-- Mean-square consistency implies consistency in probability. -/
@[trust_claim] theorem consistentInProbability_of_meanSquareConsistent {α : Type} {source : Space α}
    {tables : Nat → Type} {targets : (count : Nat) → Space (tables count)}
    {draws : (count : Nat) → Kernel source (targets count)}
    {estimate : (count : Nat) → α → tables count → Carrier} {value : α → Carrier}
    (consistent : MeanSquareConsistent draws estimate value) :
    ConsistentInProbability draws estimate value := by
  intro input
  obtain ⟨_, integral, vanishing⟩ := consistent input
  exact convergesInProbability_of_meanSquare integral vanishing

/-- The Monte Carlo mean is consistent in probability for the integrand's
expectation when the integrand has a finite second moment. -/
@[trust_claim] theorem monte_carlo_consistentInProbability {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target variance : Env base context → Carrier}
    (integral : ∀ input,
      HasRealIntegral (sampler.kernel input)
        (fun sample => (integrand.eval base integrandPure (sample, input)).val) (target input))
    (secondMoment : FiniteSecondMoment sampler.kernel
      (fun input sample => (integrand.eval base integrandPure (sample, input)).val) target
      variance) :
    ConsistentInProbability (fun count => (drawsFirstOrder (count + 1) sampler).kernel)
      (fun count input table =>
        ((monteCarloEstimate (count + 1) integrand).eval base
          (monteCarloEstimate_pure (count + 1) environment result integrandPure)
          (table, input)).val)
      target :=
  consistentInProbability_of_meanSquareConsistent
    (monte_carlo_meanSquareConsistent sampler integrandPure integral secondMoment)

/-! ### The self-normalized grade -/

/-- The self-normalized estimate over a drawn table: the mean of a weighted
integrand over the mean of the weight. It is Church code. A nonnegative weight
enters it through `toReal`, as `drawnWeight` below does. The weight's mean
divides where it classifies as nonzero. At zero total weight the estimator is
defined as zero, an explicit arm: consistency asks the weight's expectation to
be nonzero, so it makes no claim there. -/
@[trust_claim] def selfNormalizedEstimate (count : Nat) (weighted weight : (context, ty) ⊢ ℝ) :
    (context, ty^[count]) ⊢ ℝ :=
  ch% match toNonzero? (monteCarloEstimate count weight) with
    | inl absent => 0
    | inr denominator => (monteCarloEstimate count weighted).weaken (.real .nonzero) / denominator

/-- The self-normalized estimate is pure when both readings are. -/
@[trust_claim] theorem selfNormalizedEstimate_pure (count : Nat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted)
    (weightPure : Pure weight) : Pure (selfNormalizedEstimate count weighted weight) :=
  Bool.and_eq_true_iff.mpr ⟨monteCarloEstimate_pure count environment result weightPure,
    Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr
        ⟨(Phrase.admitted_rename _ _).trans
            (monteCarloEstimate_pure count environment result weightedPure),
          rfl⟩⟩⟩

/-- The estimate is the quotient of the two means, the explicit zero at a zero
weight mean included. -/
@[trust_claim] theorem selfNormalizedEstimate_eval (count : Nat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted) (weightPure : Pure weight)
    (table : Shape.Index [count] → ty.denote base) (input : Env base context) :
    ((selfNormalizedEstimate count weighted weight).eval base
        (selfNormalizedEstimate_pure count environment result weightedPure weightPure)
        (table, input)).val =
      Dedekind.div
        (((monteCarloEstimate count weighted).eval base
          (monteCarloEstimate_pure count environment result weightedPure) (table, input)).val)
        (((monteCarloEstimate count weight).eval base
          (monteCarloEstimate_pure count environment result weightPure) (table, input)).val) := by
  let numerator :=
    ((monteCarloEstimate count weighted).eval base
      (monteCarloEstimate_pure count environment result weightedPure) (table, input)).val
  let denominator :=
    ((monteCarloEstimate count weight).eval base
      (monteCarloEstimate_pure count environment result weightPure) (table, input)).val
  have weakened : ∀ pure divisor,
      (((monteCarloEstimate count weighted).weaken (.real .nonzero)).eval base pure
          (divisor, table, input)).val = numerator := fun pure divisor => by
    unfold Phrase.weaken
    rw [Phrase.eval_rename]
    simp only [JDen.comap, Renaming.eval_weaken]
    try rfl
  simp only [selfNormalizedEstimate, phrase_eval, Var.get, UnaryOp.eval]
  by_cases vanishes : denominator = Dedekind.zero
  · rw [show base.classify .nonzero denominator = .inl ()
        from classify_of_not_holds (holds := (· ≠ Dedekind.zero)) (fun nonzero => nonzero vanishes)]
    change Dedekind.selection.ofRat 0 = Dedekind.div numerator denominator
    rw [vanishes, Dedekind.div_zero]
    exact Dedekind.ofRat_zero
  · rw [show base.classify .nonzero denominator = .inr ⟨denominator, vanishes⟩
        from classify_of_holds (holds := (· ≠ Dedekind.zero)) vanishes]
    exact congrArg (fun value => Dedekind.div value denominator) (weakened _ _)

/-- At one input, the self-normalized estimate converges in probability to the
ratio of the two readings' expectations when both readings have finite second
moments and the weight's expectation is nonzero. Each mean converges by
Chebyshev's inequality, both read the same drawn table, and a quotient is
jointly continuous away from a zero denominator. -/
@[trust_claim] theorem Draws.self_normalized_converges
    (sampler : GradedKernel environment.space result.space .prob)
    {draws : (count : Nat) → Kernel environment.space (FirstOrder.tensor [count + 1] result).space}
    (law : ∀ count input,
      draws count input = (GradedKernel.product [count + 1] fun _ => sampler).kernel input)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted) (weightPure : Pure weight)
    (input : Env base context)
    {numerator denominator numeratorVariance denominatorVariance : Carrier}
    (numeratorIntegral : HasRealIntegral (sampler.kernel input)
      (fun sample => (weighted.eval base weightedPure (sample, input)).val) numerator)
    (numeratorMoment : HasRealIntegral (sampler.kernel input)
      (fun sample =>
        base.mul (base.sub ((weighted.eval base weightedPure (sample, input)).val) numerator)
          (base.sub ((weighted.eval base weightedPure (sample, input)).val) numerator))
      numeratorVariance)
    (denominatorIntegral : HasRealIntegral (sampler.kernel input)
      (fun sample => (weight.eval base weightPure (sample, input)).val) denominator)
    (denominatorMoment : HasRealIntegral (sampler.kernel input)
      (fun sample =>
        base.mul (base.sub ((weight.eval base weightPure (sample, input)).val) denominator)
          (base.sub ((weight.eval base weightPure (sample, input)).val) denominator))
      denominatorVariance)
    (nonzero : denominator ≠ Dedekind.zero) :
    ConvergesInProbability (fun count => draws count input)
      (fun count table =>
        ((selfNormalizedEstimate (count + 1) weighted weight).eval base
          (selfNormalizedEstimate_pure (count + 1) environment result weightedPure weightPure)
          (table, input)).val)
      (Dedekind.div numerator denominator) := by
  have same : (fun count table =>
        ((selfNormalizedEstimate (count + 1) weighted weight).eval base
          (selfNormalizedEstimate_pure (count + 1) environment result weightedPure weightPure)
          (table, input)).val) =
      fun count table =>
        Dedekind.div
          (((monteCarloEstimate (count + 1) weighted).eval base
            (monteCarloEstimate_pure (count + 1) environment result weightedPure)
            (table, input)).val)
          (((monteCarloEstimate (count + 1) weight).eval base
            (monteCarloEstimate_pure (count + 1) environment result weightPure)
            (table, input)).val) := funext fun count =>
    funext fun table =>
      selfNormalizedEstimate_eval (count + 1) environment result weightedPure weightPure table input
  rw [same]
  exact convergesInProbability_div nonzero
    (convergesInProbability_of_meanSquare
      (fun count =>
        Draws.mean_square_error count sampler (law count) weightedPure input numeratorIntegral
          numeratorMoment)
      (reciprocalCount_mul_null numeratorVariance))
    (convergesInProbability_of_meanSquare
      (fun count =>
        Draws.mean_square_error count sampler (law count) weightPure input denominatorIntegral
          denominatorMoment)
      (reciprocalCount_mul_null denominatorVariance))

/-- At one input, the self-normalized estimate converges in probability to the
ratio of the two readings' expectations when both readings have finite second
moments and the weight's expectation is nonzero. Each mean converges by
Chebyshev's inequality, both read the same drawn table, and a quotient is
jointly continuous away from a zero denominator. -/
@[trust_claim] theorem self_normalized_converges {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted) (weightPure : Pure weight)
    (input : Env base context)
    {numerator denominator numeratorVariance denominatorVariance : Carrier}
    (numeratorIntegral : HasRealIntegral (sampler.kernel input)
      (fun sample => (weighted.eval base weightedPure (sample, input)).val) numerator)
    (numeratorMoment : HasRealIntegral (sampler.kernel input)
      (fun sample =>
        base.mul (base.sub ((weighted.eval base weightedPure (sample, input)).val) numerator)
          (base.sub ((weighted.eval base weightedPure (sample, input)).val) numerator))
      numeratorVariance)
    (denominatorIntegral : HasRealIntegral (sampler.kernel input)
      (fun sample => (weight.eval base weightPure (sample, input)).val) denominator)
    (denominatorMoment : HasRealIntegral (sampler.kernel input)
      (fun sample =>
        base.mul (base.sub ((weight.eval base weightPure (sample, input)).val) denominator)
          (base.sub ((weight.eval base weightPure (sample, input)).val) denominator))
      denominatorVariance)
    (nonzero : denominator ≠ Dedekind.zero) :
    ConvergesInProbability (fun count => (drawsFirstOrder (count + 1) sampler).kernel input)
      (fun count table =>
        ((selfNormalizedEstimate (count + 1) weighted weight).eval base
          (selfNormalizedEstimate_pure (count + 1) environment result weightedPure weightPure)
          (table, input)).val)
      (Dedekind.div numerator denominator) :=
  Draws.self_normalized_converges sampler.graded
    (draws := fun count => (drawsFirstOrder (count + 1) sampler).kernel)
    (fun count => draws_kernel (count + 1) _ sampler) weightedPure weightPure input
    numeratorIntegral numeratorMoment denominatorIntegral denominatorMoment nonzero

/-- The ratio of two sample means converges in probability to the ratio
of their expectations, at each fixed input. `sampler` provides a safe
first-order interpretation of a probability program. `weighted` and `weight`
are pure real-valued readings of a draw. Their means are `numerator` and
`denominator`, as certified by the two `HasRealIntegral` premises.
The `FiniteSecondMoment` premises give finite integrals of their squared
deviations from those means, and `nonzero` requires a nonzero denominator
expectation at every input.

`drawsFirstOrder (count + 1)` gives the law of that many independent runs, and
`selfNormalizedEstimate` divides the two means read from their table.
`ConsistentInProbability` means that, at each input, the probability of an
error larger than any fixed positive tolerance tends to zero as the count
grows. This is a pointwise asymptotic guarantee, not unbiasedness of a finite
ratio estimate. -/
@[trust_claim] theorem self_normalized_consistent {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted) (weightPure : Pure weight)
    {numerator denominator numeratorVariance denominatorVariance : Env base context → Carrier}
    (numeratorIntegral : ∀ input,
      HasRealIntegral (sampler.kernel input)
        (fun sample => (weighted.eval base weightedPure (sample, input)).val) (numerator input))
    (numeratorMoment : FiniteSecondMoment sampler.kernel
      (fun input sample => (weighted.eval base weightedPure (sample, input)).val) numerator
      numeratorVariance)
    (denominatorIntegral : ∀ input,
      HasRealIntegral (sampler.kernel input)
        (fun sample => (weight.eval base weightPure (sample, input)).val) (denominator input))
    (denominatorMoment : FiniteSecondMoment sampler.kernel
      (fun input sample => (weight.eval base weightPure (sample, input)).val) denominator
      denominatorVariance)
    (nonzero : ∀ input, denominator input ≠ Dedekind.zero) :
    ConsistentInProbability (fun count => (drawsFirstOrder (count + 1) sampler).kernel)
      (fun count input table =>
        ((selfNormalizedEstimate (count + 1) weighted weight).eval base
          (selfNormalizedEstimate_pure (count + 1) environment result weightedPure weightPure)
          (table, input)).val)
      (fun input => Dedekind.div (numerator input) (denominator input)) :=
  fun input =>
    Draws.self_normalized_converges sampler.graded
      (draws := fun count => (drawsFirstOrder (count + 1) sampler).kernel)
      (fun count => draws_kernel (count + 1) _ sampler) weightedPure weightPure input
      (numeratorIntegral input) (numeratorMoment input) (denominatorIntegral input)
      (denominatorMoment input) (nonzero input)

/-! ### Unbiased estimation as a request

`Unbiased` relates draws, a reading of them, and a target. As a request it asks
a model for an estimator of an integrand's expectation under the model's law:
draws on a first-order Church table and reads a real estimate from it. The
exact witness remains the finite integral requested by `realIntegralRequest`.
The `unbiased` guarantee relates that value to the estimator's expectation.
`monteCarloPlan` uses `count` independent runs in a tensor table and reads their
mean. Another unbiased estimator can answer the same qualified request.
-/

/-- An estimator of a real quantity at each parameter: draws on a table space,
and a real reading of each table. -/
@[trust_claim] structure Estimator {α τ : Type} (source : Space α) (tables : Space τ) : Type where
  draws : Kernel source tables
  estimate : α → τ → Carrier

/-- Tables of `count` entries of one carrier. -/
@[trust_claim] abbrev tableSpace {β : Type} (count : Nat) (result : Space β) :
    Space (Shape.Index [count] → β) :=
  Space.pi fun _ => result

/-- A delivered estimator has the exact real integral as its expectation. -/
@[trust_claim] def unbiased {α τ : Type} {source : Space α} {tables : Space τ} :
    Core.Guarantee (α → Carrier) (Estimator source tables) :=
  fun value estimator => Unbiased estimator.draws estimator.estimate value

/-- The integrand's expectation, an unbiased estimator of it, and a separate
implementation produce a complete source-retaining answer. Only the
implementation's exhibit is data here, so the estimator and the expectation,
which only the proof reads, never reach compiled code. -/
@[macro_inline, trust_claim] def unbiasedEstimateAnswer {α β τ : Type} {source : Space α}
    {result : Space β} {tables : Space τ} {S : Core.Answer.Subject (Kernel source result)}
    {program : Core.Answer.Src S} {target : Kernel source result}
    (denotation : Core.Answer.Sem S program target) {integrand : α → β → Carrier}
    {estimator : Estimator source tables} {value : α → Carrier}
    (expectation : ∀ input, HasRealIntegral (target input) (integrand input) (value input))
    (unbiasedLaw : Unbiased estimator.draws estimator.estimate value)
    {anchorDelivery : Core.Request.Interface (α → Carrier)}
    {delivery : Core.Request.Interface (Estimator source tables)}
    (implementation : Core.Request.Realizer delivery estimator) :
    Core.Answer S
      (Core.Guarantee.qualify (realIntegralRequest anchorDelivery integrand) delivery unbiased)
      program :=
  Core.Answer.ofGuarantee denotation (exact := value) (candidate := estimator) expectation
    unbiasedLaw implementation

/-- An estimator as Church code: a program that draws the table, and a pure
value that reads the estimate off it. -/
@[trust_claim] structure ChurchEstimator {tableTy : Ty} (environment : FirstOrderContext context)
    (table : FirstOrder tableTy) : Type where
  draws : context ⊢ Prob tableTy
  estimate : Plan.ChurchValue (FirstOrderContext.cons table environment) (.real .all)

/-- Estimator delivery as Church code. A first-order reading of the program
realizes the draws under the parameter encoding, and the value evaluates to the
estimate at every parameter and table. -/
@[implicit_reducible, trust_claim] noncomputable def churchEstimatorFamily {α : Type} {tableTy : Ty}
    (source : Space α) (environment : FirstOrderContext context) (table : FirstOrder tableTy)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (Estimator source table.space) where
  Exhibit := ChurchEstimator environment table
  realizes delivered estimator :=
    (∃ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment table delivered.draws,
        reading.kernel.precomp encode measurable = estimator.draws) ∧
      ∀ parameter table,
        (delivered.estimate.eval (table, encode parameter)).val = estimator.estimate parameter table

/-- An unbiased estimate of a Church integrand's expectation under a model,
delivered as Church code. The integrand is read only when it is pure, so the
request carries its purity, which a concrete integrand proves by computation. -/
@[trust_claim] abbrev ChurchUnbiasedAnswer {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {grade : Grade} (program : Code context grade ty) (count : Nat) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand := by rfl) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (realIntegralRequest (Plan.churchRealScalarFamily environment encode)
          fun parameter sample =>
            (integrand.eval base integrandPure (sample, encode parameter)).val)
        (churchEstimatorFamily source environment (.tensor [count] result) encode measurable)
        unbiased).pullback
      (Plan.familyView source environment result encode measurable))
    program

/-- The estimate is measurable when the integrand is: an entry of the drawn
table is a measurable coordinate, and a mean of measurable readings is
measurable. -/
@[trust_claim] theorem monteCarloEstimate_measurable (count : Nat) {integrand : (context, ty) ⊢ ℝ}
    {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .all) integrand
      integrandPure) :
    ValueMeasurable (FirstOrderContext.cons (.tensor [count] result) environment) (.real .all)
      (monteCarloEstimate count integrand)
      (monteCarloEstimate_pure count environment result integrandPure) :=
  ValueMeasurable.binary (.mul rfl)
    (ValueMeasurable.literal _ (.real .all) ⟨Shape.reciprocalCount [count], rfl⟩)
    (ValueMeasurable.reduce .sum (.real .all rfl) (ValueMeasurable.tabulate (ValueMeasurable.subst
      measurable (entrySubstitution count) (entrySubstitution_pure count environment result)
      fun boundVar => by
        cases boundVar with
        | head =>
            exact ValueMeasurable.tensorIndex
              (ValueMeasurable.var
                (FirstOrderContext.cons (.index [count])
                  (FirstOrderContext.cons (.tensor [count] result) environment))
                (.tail .head))
              (ValueMeasurable.var _ .head)
        | tail boundVar =>
            exact ValueMeasurable.var
              (FirstOrderContext.cons (.index [count])
                (FirstOrderContext.cons (.tensor [count] result) environment))
              (.tail (.tail boundVar)))))

/-- A pure integrand's expectation under a safe sampler's law at every
environment: its value, and the finite signed integral that certifies it. -/
@[trust_claim] structure ChurchExpectation {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand) : Type where
  value : Env base context → Carrier
  integral : ∀ input, HasRealIntegral (sampler.kernel input)
    (fun sample => (integrand.eval base integrandPure (sample, input)).val) (value input)

/-- An expectation under one reading of the sampler is the expectation under
any other. -/
@[trust_claim] def ChurchExpectation.transport {program : context ⊢ Prob ty}
    {sampler replacement : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      program}
    {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (expectation : ChurchExpectation sampler integrand integrandPure) :
    ChurchExpectation replacement integrand integrandPure where
  value := expectation.value
  integral input := by exact expectation.integral input

/-- A two-sided bound on a real Church integrand: at every environment, every
sample reads between `neg (bound input)` and `bound input`. Nothing runs the
bound, so it is a Lean function rather than Church code, and its measurability
is not asked for. Register one with `@[church]`. -/
@[trust_claim] structure IntegrandBound (integrand : (context, ty) ⊢ ℝ) : Type where
  integrand_pure : Pure integrand
  bound : Env base context → Carrier
  below : ∀ input sample,
    Dedekind.le (Dedekind.neg (bound input)) ((integrand.eval base integrand_pure (sample, input)).val)
  above : ∀ input sample,
    Dedekind.le ((integrand.eval base integrand_pure (sample, input)).val) (bound input)

/-- A bounded measurable integrand has an expectation under every safe
sampler. -/
@[trust_claim] noncomputable def IntegrandBound.expectation {integrand : (context, ty) ⊢ ℝ}
    {integrandPure : Pure integrand} (bounded : IntegrandBound integrand)
    {program : context ⊢ Prob ty}
    (sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .all) integrand
      integrandPure) : ChurchExpectation sampler integrand integrandPure :=
  have exists_integral := fun input : Env base context =>
    hasRealIntegral_of_bounded (sampler.kernel_isProbability input)
      (MeasurableMap.comp (MeasurableMap.comp (real_inclusion_measurable .all) measurable)
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant _ _ input)))
      (bounded.below input) (bounded.above input)
  { value := fun input => Classical.choose (exists_integral input)
    integral := fun input => Classical.choose_spec (exists_integral input) }

/-! ### Consistent estimation as a qualification

Consistency is a statement about the estimates at every count, so the
candidate a consistent answer delivers is a sequence of estimators. The exact
witness stays the finite integral `realIntegralRequest` asks for, and
`consistentInProbability` relates it to the sequence.
-/

/-- Estimators at every count of draws: a table space for each count, draws on
it, and a real reading of each table. -/
@[trust_claim] structure EstimatorSequence {α : Type} (source : Space α) {tables : Nat → Type}
    (spaces : (count : Nat) → Space (tables count)) : Type where
  draws : (count : Nat) → Kernel source (spaces count)
  estimate : (count : Nat) → α → tables count → Carrier

/-- A delivered estimator sequence converges in probability to the exact real
integral at every parameter. -/
@[trust_claim] def consistentInProbability {α : Type} {source : Space α} {tables : Nat → Type}
    {spaces : (count : Nat) → Space (tables count)} :
    Core.Guarantee (α → Carrier) (EstimatorSequence source spaces) :=
  fun value sequence => ConsistentInProbability sequence.draws sequence.estimate value

/-- An estimator sequence as Church code: for every count, a program that draws
the table and a pure value that reads the estimate off it. -/
@[trust_claim] structure ChurchEstimatorSequence {tableTy : Nat → Ty} (environment : FirstOrderContext context)
    (table : (count : Nat) → FirstOrder (tableTy count)) : Type where
  draws : (count : Nat) → (context ⊢ Prob (tableTy count))
  estimate : (count : Nat) → Plan.ChurchValue (FirstOrderContext.cons (table count) environment) (.real .all)

/-- Estimator sequence delivery as Church code. Each count's program and value
realize that count's estimator, exactly as `churchEstimatorFamily` delivers
one estimator. -/
@[implicit_reducible, trust_claim] noncomputable def churchEstimatorSequence {α : Type}
    {tableTy : Nat → Ty} (source : Space α) (environment : FirstOrderContext context)
    (table : (count : Nat) → FirstOrder (tableTy count)) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Core.Request.Interface (EstimatorSequence source fun count => (table count).space) where
  Exhibit := ChurchEstimatorSequence environment table
  realizes delivered sequence :=
    ∀ count,
      (churchEstimatorFamily source environment (table count) encode measurable).realizes
        ⟨delivered.draws count, delivered.estimate count⟩
        ⟨sequence.draws count, sequence.estimate count⟩

/-- A consistent estimator sequence for a Church model, delivered as Church
code. -/
@[trust_claim] abbrev ChurchConsistentAnswer {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {grade : Grade} (program : Code context grade ty) {tableTy : Nat → Ty}
    (table : (count : Nat) → FirstOrder (tableTy count)) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand := by rfl) :=
  Core.Law.LawAnswer
    ((Core.Guarantee.qualify
        (realIntegralRequest (Plan.churchRealScalarFamily environment encode)
          fun parameter sample =>
            (integrand.eval base integrandPure (sample, encode parameter)).val)
        (churchEstimatorSequence source environment table encode measurable)
        consistentInProbability).pullback
      (Plan.familyView source environment result encode measurable))
    program

/-! ### Self-normalized importance sampling

A draw properly weighted up to a constant pairs a value with a nonnegative
weight. Its weighted integrand reads the integrand at the value and multiplies
by the weight read as a real, and the self-normalized estimate divides the mean
of that by the mean of the weight. By the change of measure the weights carry,
the two expectations are the scored model's mass times the target expectation,
and the mass. Their ratio is the target, and the mass is nonzero, so the
estimate is consistent in probability for the normalized model's expectation. -/

/-- The weight of a weighted draw, read as a real. -/
@[trust_claim] def drawnWeight : (context, ty × ℝ≥0) ⊢ ℝ := ch% draw ⊢ toReal draw.2

/-- An integrand at a weighted draw's value, times the draw's weight. -/
@[trust_claim] def weightedIntegrand (integrand : (context, ty) ⊢ ℝ) : (context, ty × ℝ≥0) ⊢ ℝ :=
  ch% integrand.subst Weighting.valueSubstitution * drawnWeight

/-- The self-normalized importance estimate over a table of weighted draws. -/
@[trust_claim] def importanceSelfNormalized (count : Nat) (integrand : (context, ty) ⊢ ℝ) :
    (context, (ty × ℝ≥0)^[count]) ⊢ ℝ :=
  selfNormalizedEstimate count (weightedIntegrand integrand) drawnWeight

@[trust_claim] theorem drawnWeight_pure (result : FirstOrder ty) :
    Pure (drawnWeight (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp [drawnWeight, Phrase.admitted, Ty.total, result.total]

@[trust_claim] theorem weightedIntegrand_pure (environment : FirstOrderContext context)
    (result : FirstOrder ty) {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) :
    Pure (weightedIntegrand integrand) :=
  Bool.and_eq_true_iff.mpr
    ⟨subst_pure integrandPure Weighting.valueSubstitution
        (Weighting.valueSubstitution_pure environment result),
      drawnWeight_pure result⟩

@[trust_claim] theorem importanceSelfNormalized_pure (count : Nat)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand) :
    Pure (importanceSelfNormalized count integrand) :=
  selfNormalizedEstimate_pure count environment (.product result (.real .nonneg))
    (weightedIntegrand_pure environment result integrandPure) (drawnWeight_pure result)

/-- The weight reads its draw's weight as a real. -/
@[trust_claim] theorem drawnWeight_eval (pure : Pure (drawnWeight (context := context) (ty := ty)))
    (draw : ty.denote base × NNReal) (input : Env base context) :
    (drawnWeight.eval base pure (draw, input)).val = NNReal.toReal draw.2 := by
  simp only [drawnWeight, phrase_eval, Var.get] <;> rfl

/-- The weighted integrand reads the integrand at the draw's value, times the
draw's weight as a real. -/
@[trust_claim] theorem weightedIntegrand_eval {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (pure : Pure (weightedIntegrand integrand))
    (draw : ty.denote base × NNReal) (input : Env base context) :
    ((weightedIntegrand integrand).eval base pure (draw, input)).val =
      Dedekind.mul ((integrand.eval base integrandPure (draw.1, input)).val)
        (NNReal.toReal draw.2) := by
  simp only [weightedIntegrand, drawnWeight, phrase_eval, Var.get]
  change Dedekind.mul (((integrand.subst Weighting.valueSubstitution).eval base _ (draw, input)).val) _ = _
  congr 1
  apply congrArg Subtype.val
  refine Phrase.eval_subst base integrand Weighting.valueSubstitution (draw.1, input) (draw, input)
    ?_ integrandPure _
  intro _ boundVar _
  cases boundVar with
  | head =>
      change Phrase.eval base (Val.fst (Val.var .head)) _ _ = _
      simp only [phrase_eval, Var.get]
  | tail boundVar =>
      change Phrase.eval base (Val.var (.tail boundVar)) _ _ = _
      simp only [phrase_eval, Var.get]

@[trust_claim] theorem drawnWeight_measurable (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.real .all) drawnWeight (drawnWeight_pure result) :=
  ValueMeasurable.unary (.widen (by decide)) (pure := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, Ty.total, result.total])
    (ValueMeasurable.snd (leftType := result)
      (ValueMeasurable.var (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
        .head))

@[trust_claim] theorem weightedIntegrand_measurable {environment : FirstOrderContext context}
    {result : FirstOrder ty} {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .all) integrand
      integrandPure) :
    ValueMeasurable (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
      (.real .all) (weightedIntegrand integrand)
      (weightedIntegrand_pure environment result integrandPure) :=
  ValueMeasurable.binary (.mul rfl) (ValueMeasurable.subst measurable Weighting.valueSubstitution
      (Weighting.valueSubstitution_pure environment result) fun boundVar => by
        cases boundVar with
        | head =>
            exact ValueMeasurable.fst (rightType := (.real .nonneg))
              (ValueMeasurable.var
                (FirstOrderContext.cons (.product result (.real .nonneg)) environment) .head)
        | tail boundVar =>
            exact ValueMeasurable.var
              (FirstOrderContext.cons (.product result (.real .nonneg)) environment)
              (.tail boundVar)) (drawnWeight_measurable environment result)

@[trust_claim] theorem importanceSelfNormalized_measurable (count : Nat)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) (.real .all) integrand
      integrandPure) :
    ValueMeasurable
      (FirstOrderContext.cons (.tensor [count] (.product result (.real .nonneg))) environment)
      (.real .all) (importanceSelfNormalized count integrand)
      (importanceSelfNormalized_pure count environment result integrandPure) :=
  ValueMeasurable.sumCases .unit (.real .nonzero)
    (ValueMeasurable.unary (resultType := .sum .unit (.real .nonzero)) (.classify .nonzero)
      (monteCarloEstimate_measurable (environment := environment)
        (result := .product result (.real .nonneg)) count (integrandPure := drawnWeight_pure result)
        (drawnWeight_measurable environment result)))
    (ValueMeasurable.literal _ (.real .all) ⟨0, rfl⟩)
    (ValueMeasurable.binary (resultType := .real .all) (.div rfl)
      (ValueMeasurable.rename
        (monteCarloEstimate_measurable (environment := environment)
          (result := .product result (.real .nonneg)) count
          (integrandPure := weightedIntegrand_pure environment result integrandPure)
          (weightedIntegrand_measurable (environment := environment) (result := result) measurable))
        _ (Renaming.weaken (.real .nonzero)))
      (ValueMeasurable.var _ .head))

/-- The change of measure a properly weighted draw carries. An integrand
with a real integral under the normalized model has, read at the draw's value
and multiplied by its weight, the scored model's mass times that integral
under the weighted draw. -/
@[trust_claim] theorem weighted_hasRealIntegral {α β : Type} {source : Space α} {result : Space β}
    {scored normalized : Kernel source result}
    {weighted : Kernel source (Space.product result nonnegativeBorel)}
    (law : Plan.WeightedSampleLaw scored weighted) (mass : Weighting.MassEvidence scored)
    (normalizedLaw : ∀ input,
      normalized input = Measure.normalize (scored input) (mass.normalizable input))
    {integrand : β → Carrier} {value : Carrier} (input : α)
    (integral : HasRealIntegral (normalized input) integrand value) :
    HasRealIntegral (weighted input)
      (fun draw => Dedekind.mul (integrand draw.1) (NNReal.toReal draw.2))
      (Dedekind.mul (NNReal.toReal (mass.mass input)) value) := by
  have scaled := smul_hasRealIntegral (normalized input) integrand (mass.mass input) integral
  rw [normalizedLaw input, ← mass.total input, Measure.smul_normalize,
    ← (law input).change] at scaled
  exact HasRealIntegral.of_withDensity (density := fun draw : β × NNReal => draw.2)
    (drawWeight_measurable result)
    (Probability.Inference.Derivative.Continuous.hasRealIntegral_of_map _ Prod.fst
      (draw_value_measurable result) scaled)

/-- Finite second moments of both importance readings about their
expectations under the weighted draw, at every parameter: the weighted
integrand about the mass times the target, and the weight about the mass. -/
@[trust_claim] structure ImportanceMoments {α : Type} {source : Space α}
    (weighted : Kernel source (Space.product result.space nonnegativeBorel))
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (encode : α → Env base context) (mass : α → NNReal) (value : α → Carrier) : Prop where
  numerator : ∀ parameter,
    ∃ variance, HasRealIntegral (weighted parameter)
      (fun draw =>
        Dedekind.mul
          (Dedekind.sub
            (Dedekind.mul ((integrand.eval base integrandPure (draw.1, encode parameter)).val)
              (NNReal.toReal draw.2))
            (Dedekind.mul (NNReal.toReal (mass parameter)) (value parameter)))
          (Dedekind.sub
            (Dedekind.mul ((integrand.eval base integrandPure (draw.1, encode parameter)).val)
              (NNReal.toReal draw.2))
            (Dedekind.mul (NNReal.toReal (mass parameter)) (value parameter))))
      variance
  denominator : ∀ parameter,
    ∃ variance, HasRealIntegral (weighted parameter)
      (fun draw =>
        Dedekind.mul (Dedekind.sub (NNReal.toReal draw.2) (NNReal.toReal (mass parameter)))
          (Dedekind.sub (NNReal.toReal draw.2) (NNReal.toReal (mass parameter))))
      variance

/-- A product divided by its nonzero left factor is the right factor. -/
private theorem mul_div_left {factor value : Carrier} (nonzero : factor ≠ Dedekind.zero) :
    Dedekind.div (Dedekind.mul factor value) factor = value := by
  rw [Dedekind.mul_comm factor value, Dedekind.mul_div_assoc, Dedekind.div_eq_mul_inverse,
    Dedekind.mul_inverse_cancel nonzero, Dedekind.mul_one]

/-- A normalized model's kernel at an encoded parameter is the scored model's
kernel there, normalized at the certified mass, at any first-order
interpretations of the two programs. -/
@[trust_claim] theorem normalized_precomp_kernel {α : Type} {source : Space α}
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk scored)))
    (scoredMeaning : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result scored)
    (mass : Weighting.MassEvidence (scoredMeaning.kernel.precomp encode measurable))
    (parameter : α) :
    (model.kernel.precomp encode measurable) parameter =
      Measure.normalize ((scoredMeaning.kernel.precomp encode measurable) parameter)
        (mass.normalizable parameter) := by
  refine (Kernel.precomp_apply _ _ _ _).trans ?_
  refine (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_promoteNormalizeOk_apply model
      scoredMeaning (encode parameter) (mass.normalizable parameter)).trans
    ?_
  exact Measure.normalize_congr (Kernel.precomp_apply _ _ _ _).symm _ _

/-- Construct a consistent self-normalized estimator for an integrand
under a normalized model. At index `count`, the delivered λCh estimator draws
`count + 1` independent value-weight pairs and divides the mean weighted
integrand by the mean weight. `ChurchConsistentAnswer` certifies convergence
in probability to the normalized model's expectation at every encoded parameter.

`model`, `scoredInterpretation`, and `samplerInterpretation` supply safe
first-order meanings for the normalized source, its unnormalized measure,
and the probability sampler of weighted pairs. `mass` proves positive finite
total mass at each encoded parameter. `law` states proper weighting: the
expected weighted point mass of a draw equals the unnormalized source measure.
`evidence` supplies purity and measurability of the integrand, `expectation`
supplies its finite real integral under the normalized model, and `moments`
supplies finite centered second moments of both the weighted integrand and
the weight under the sampler. `encode` and `measurable` map parameters into
source environments. These premises prove the answer. The delivered data
contains the estimator's program and its real-valued reading of the draw table. -/
@[macro_inline, trust_claim] def selfNormalizedAnswer {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty} {sampler : context ⊢ Prob (ty × ℝ≥0)}
    {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      (.promote (Code.normalizeOk scored)))
    (scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
      scored)
    (mass : Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable))
    (samplerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
      (.product result (.real .nonneg)) sampler)
    (law : Plan.WeightedSampleLaw (scoredInterpretation.kernel.precomp encode measurable)
      ((samplerInterpretation.kernel).precomp encode measurable))
    (evidence : ValueEvidence (FirstOrderContext.cons result environment) (.real .all) integrand)
    (expectation : ChurchExpectation model integrand integrandPure)
    (moments : ImportanceMoments (result := result)
      ((samplerInterpretation.kernel).precomp encode measurable) integrandPure encode mass.mass
      fun parameter => expectation.value (encode parameter)) :
    ChurchConsistentAnswer source environment result encode measurable
      (.promote (Code.normalizeOk scored))
      (fun count => .tensor [count + 1] (.product result (.real .nonneg))) integrand
      integrandPure :=
  have normalizedLaw := normalized_precomp_kernel encode measurable model scoredInterpretation mass
  have consistent : ConsistentInProbability
      (fun count =>
        (drawsFirstOrder (count + 1) samplerInterpretation).kernel.precomp encode measurable)
      (fun count parameter table =>
        ((importanceSelfNormalized (count + 1) integrand).eval base
          (importanceSelfNormalized_pure (count + 1) environment result integrandPure)
          (table, encode parameter)).val)
      (fun parameter => expectation.value (encode parameter)) := fun parameter => by
    have pullback : ∀ {function : ty.denote base × NNReal → Carrier} {value : Carrier},
        HasRealIntegral (((samplerInterpretation.kernel).precomp encode measurable) parameter)
            function value →
          HasRealIntegral (samplerInterpretation.kernel (encode parameter))
            (fun draw => function (draw.1, draw.2)) value := by
      intro function value integral
      obtain ⟨parts, same⟩ := integral
      exact ⟨parts.comap
          (Space.pair_measurable (Space.first_measurable _ _) ((Space.second_measurable _ _))),
        same⟩
    have nonzero := NNReal.toReal_ne_zero (mass.positive parameter)
    have numerator := weighted_hasRealIntegral law mass normalizedLaw parameter
      (expectation.integral (encode parameter))
    have denominator := weighted_hasRealIntegral law mass normalizedLaw parameter
      (integrand := fun _ => Dedekind.one)
      ⟨IntegralParts.const (model.kernel_isProbability (encode parameter)) Dedekind.one,
        IntegralParts.const_value _ _⟩
    rw [Dedekind.mul_one] at denominator
    have numerator := pullback numerator
    have denominator := pullback denominator
    obtain ⟨numeratorVariance, numeratorMoment⟩ := moments.numerator parameter
    obtain ⟨denominatorVariance, denominatorMoment⟩ := moments.denominator parameter
    have numeratorMoment := pullback numeratorMoment
    have denominatorMoment := pullback denominatorMoment
    have converges := self_normalized_converges samplerInterpretation
      (weightedIntegrand_pure environment result integrandPure) (drawnWeight_pure result)
      (encode parameter)
      (numerator.congr fun draw =>
        (weightedIntegrand_eval integrandPure _ draw (encode parameter)).symm)
      (numeratorMoment.congr fun draw =>
        congrArg
          (fun value =>
            base.mul
              (base.sub value
                (Dedekind.mul (NNReal.toReal (mass.mass parameter))
                  (expectation.value (encode parameter))))
              (base.sub value
                (Dedekind.mul (NNReal.toReal (mass.mass parameter))
                  (expectation.value (encode parameter)))))
          (weightedIntegrand_eval integrandPure
            (weightedIntegrand_pure environment result integrandPure) draw (encode parameter)).symm)
      (denominator.congr fun draw => by
        rw [Dedekind.one_mul]
        exact (drawnWeight_eval _ draw _).symm)
      (denominatorMoment.congr fun draw =>
        congrArg
          (fun value =>
            base.mul (base.sub value (NNReal.toReal (mass.mass parameter)))
              (base.sub value (NNReal.toReal (mass.mass parameter))))
          (drawnWeight_eval (drawnWeight_pure result) draw (encode parameter)).symm)
      nonzero
    rw [mul_div_left nonzero] at converges
    exact converges
  Core.Answer.ofView (Plan.familyView source environment result encode measurable)
    (Plan.familyView_safe source environment result encode measurable _ model.safe)
    (Core.Answer.ofGuarantee
      (anchor := realIntegralRequest (Plan.churchRealScalarFamily environment encode)
        fun parameter sample => (integrand.eval base integrandPure (sample, encode parameter)).val)
      (interface := churchEstimatorSequence source environment
        (fun count => .tensor [count + 1] (.product result (.real .nonneg))) encode measurable)
      (g := consistentInProbability) rfl
      (exact := fun parameter => expectation.value (encode parameter))
      (candidate := ⟨fun count =>
          (drawsFirstOrder (count + 1) samplerInterpretation).kernel.precomp encode measurable,
        fun count parameter table =>
          ((importanceSelfNormalized (count + 1) integrand).eval base
            (importanceSelfNormalized_pure (count + 1) environment result integrandPure)
            (table, encode parameter)).val⟩)
      (fun parameter => expectation.integral (encode parameter)) consistent
      ⟨⟨fun count => monteCarloDraws (count + 1) sampler,
          fun count =>
            ⟨importanceSelfNormalized (count + 1) integrand,
              ⟨importanceSelfNormalized_pure (count + 1) environment result integrandPure,
                importanceSelfNormalized_measurable (environment := environment) (result := result)
                  (count + 1) evidence.measurable⟩⟩⟩,
        fun count => ⟨⟨drawsFirstOrder (count + 1) samplerInterpretation, rfl⟩, fun _ _ => rfl⟩⟩)

/-- The consistent expectation estimate, as a plan over any weighted sampler. It
answers the expectation request for `normalize scored` in its consistent form
and adds no request. Its premises are the scored and normalized
interpretations, the scored mass, the sampler's interpretation and its
properly weighted law, the integrand's measurability and its expectation under
the normalized model, and finite second moments of both readings under the
weighted draw. Importance, one SMCP3 chain, RAVI's forward contract and a picked
particle each supply the law. -/
@[trust_claim] def selfNormalizedPlan {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) (sampler : context ⊢ Prob (ty × ℝ≥0))
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) :
    Refinement (ChurchConsistentAnswer source environment result encode measurable
      (.promote (Code.normalizeOk scored))
      (fun count => .tensor [count + 1] (.product result (.real .nonneg))) integrand
      integrandPure) :=
  Refinement.dependent (Meaning.Safe (.promote (Code.normalizeOk scored)) Set.univ) fun modelSafe =>
    let model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
        (.promote (Code.normalizeOk scored)) := ⟨modelSafe⟩
    Refinement.dependent (Meaning.Safe scored Set.univ) fun scoredSafe =>
      let scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          scored := ⟨scoredSafe⟩
      Refinement.dependent
        (Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable)) fun mass =>
          Refinement.dependent (Meaning.Safe sampler Set.univ) fun samplerSafe =>
            let samplerInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment
                (.product result (.real .nonneg)) sampler := ⟨samplerSafe⟩
            Refinement.dependent
              (Plan.WeightedSampleLaw (scoredInterpretation.kernel.precomp encode measurable)
                ((samplerInterpretation.kernel).precomp encode measurable))
              fun law =>
                Refinement.dependent
                  (ValueEvidence (FirstOrderContext.cons result environment) (.real .all) integrand)
                  fun evidence =>
                    Refinement.dependent (ChurchExpectation model integrand integrandPure)
                      fun expectation =>
                        Refinement.dependent
                          (ImportanceMoments (result := result)
                            ((samplerInterpretation.kernel).precomp encode measurable) integrandPure
                            encode mass.mass fun parameter => expectation.value (encode parameter))
                          fun moments =>
                            Refinement.solved (selfNormalizedAnswer source environment result encode
                              measurable model scoredInterpretation mass samplerInterpretation law
                              evidence expectation moments)

/-- `selfNormalizedImportance`, as a plan. Its premises are the importance
plan's, the integrand's measurability and its expectation under the normalized
model, and finite second moments of both readings under the weighted draw. It
is `selfNormalizedAnswer` at the importance sampler, whose law is
`importance_law_kernel`. The density is a pure value, so it is safe. -/
@[trust_claim, qualified_plan proposal] def selfNormalizedImportancePlan {α : Type}
    (source : Space α) (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) (proposal : context ⊢ Prob ty) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand) :
    Refinement (ChurchConsistentAnswer source environment result encode measurable
      (.promote (Code.normalizeOk scored))
      (fun count => .tensor [count + 1] (.product result (.real .nonneg))) integrand
      integrandPure) :=
  Refinement.dependent (Meaning.Safe (.promote (Code.normalizeOk scored)) Set.univ) fun modelSafe =>
    let model : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
        (.promote (Code.normalizeOk scored)) := ⟨modelSafe⟩
    Refinement.dependent (Meaning.Safe scored Set.univ) fun scoredSafe =>
      let scoredInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result
          scored := ⟨scoredSafe⟩
      Refinement.dependent
        (Weighting.MassEvidence (scoredInterpretation.kernel.precomp encode measurable)) fun mass =>
          Refinement.dependent (Meaning.Safe proposal Set.univ) fun proposalSafe =>
            let proposalInterpretation : Meaning.Safe.FirstOrder.FirstOrderInterpretation
                environment result proposal := ⟨proposalSafe⟩
            Refinement.dependent
              (Kernel.RadonNikodymDerivative (scoredInterpretation.kernel.precomp encode measurable)
                (proposalInterpretation.kernel.precomp encode measurable))
              fun derivative =>
                Refinement.dependent
                  (Core.Request.Realizer (Plan.churchDensityFamily environment result encode)
                    derivative.density)
                  fun implementation =>
                    let densitySafe : Meaning.Safe implementation.exhibit.value Set.univ :=
                      Meaning.Safe.of_pure implementation.exhibit.evidence.pure _
                    Refinement.dependent
                      (ValueEvidence (FirstOrderContext.cons result environment) (.real .all)
                        integrand)
                      fun evidence =>
                        Refinement.dependent (ChurchExpectation model integrand integrandPure)
                          fun expectation =>
                            Refinement.dependent
                              (ImportanceMoments (result := result)
                                (((Tools.weightedProgramFirstOrder proposalInterpretation
                                    implementation.exhibit densitySafe).kernel).precomp
                                  encode measurable)
                                integrandPure encode mass.mass fun parameter =>
                                  expectation.value (encode parameter))
                              fun moments =>
                                Refinement.solved (selfNormalizedAnswer source environment result
                                  encode measurable model scoredInterpretation mass
                                  (Tools.weightedProgramFirstOrder proposalInterpretation
                                    implementation.exhibit densitySafe)
                                  (Tools.importance_law_kernel source environment result encode
                                    measurable proposalInterpretation derivative
                                    implementation.exhibit densitySafe implementation.realization)
                                  evidence expectation moments)

/-- `monteCarlo`, as a plan. Its premises are the model's safety everywhere, a
positive count, the integrand's measurability, and the integrand's expectation.
What it returns is `count` independent runs of the model and the mean of the
integrand over them, unbiased for that expectation by `monte_carlo_unbiased`. -/
@[trust_claim, qualified_plan] def monteCarloPlan {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) (count : Nat) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand) :
    Refinement (ChurchUnbiasedAnswer source environment result encode measurable program count
      integrand integrandPure) :=
  Refinement.dependent (Meaning.Safe program Set.univ) fun safe =>
    let sampler : Meaning.Safe.FirstOrder.FirstOrderInterpretation environment result program :=
      ⟨safe⟩
    Refinement.dependent (0 < count) fun positive =>
      Refinement.dependent
        (ValueEvidence (FirstOrderContext.cons result environment) (.real .all) integrand)
        fun evidence =>
          Refinement.dependent (ChurchExpectation sampler integrand integrandPure)
            fun expectation =>
              Refinement.solved (Core.Answer.ofView
                (Plan.familyView source environment result encode measurable)
                (Plan.familyView_safe source environment result encode measurable program safe)
                (unbiasedEstimateAnswer rfl
                  (estimator := ⟨(drawsFirstOrder count sampler).kernel.precomp encode measurable,
                    fun parameter table =>
                      ((monteCarloEstimate count integrand).eval base
                        (monteCarloEstimate_pure count environment result integrandPure)
                        (table, encode parameter)).val⟩)
                  (value := fun parameter => expectation.value (encode parameter))
                  (fun parameter => expectation.integral (encode parameter))
                  (fun parameter =>
                    monte_carlo_unbiased count positive sampler integrandPure expectation.integral
                      (encode parameter))
                  (anchorDelivery := Plan.churchRealScalarFamily environment encode)
                  (delivery := churchEstimatorFamily source environment (.tensor [count] result)
                    encode measurable)
                  ⟨⟨monteCarloDraws count program,
                      ⟨monteCarloEstimate count integrand,
                        ⟨monteCarloEstimate_pure count environment result integrandPure,
                          monteCarloEstimate_measurable (environment := environment)
                            (result := result) count (integrandPure := integrandPure)
                            (by exact evidence.measurable)⟩⟩⟩,
                    ⟨⟨drawsFirstOrder count sampler, rfl⟩, fun _ _ => rfl⟩⟩))

end RePPL.Inference.Exact.Forms.MonteCarlo

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
