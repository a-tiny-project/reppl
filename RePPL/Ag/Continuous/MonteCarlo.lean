import RePPL.Ch.Semantics.Reduction
import RePPL.Ch.Semantics.Renaming
import RePPL.Ch.Semantics.Substitution
import RePPL.Ch.Memo
import RePPL.Ag.Ledger
import RePPL.Refinement
import RePPL.Ag.Continuous.Plan
import RePPL.Ag.Continuous.Tools
import RePPL.Ag.Guarantee
import Problib.Analysis.Real.Sequence
import Problib.Inference.Derivative.Continuous.Integral
import Problib.Measure.Convergence
import Problib.Measure.Integral.Bounded
import Problib.Measure.Integral.Density.Real
import RePPL.Ch.TypeNotation
import Trust.Claim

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
`RePPL/Ch/Semantics/Reduction.lean`, one application with every entry's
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
Problib's continuous mapping law for quotients. Importance weights make the
denominator's limit the scored model's mass, so self-normalized importance
sampling answers the real integral request under that guarantee.

Unbiasedness qualifies the real integral request, which `derive` answers with
`monteCarloPlan`. Its one analytic premise is the integrand's
expectation, and a registered `IntegrandBound` closes it: a bounded measurable
integrand has a finite signed integral under every probability.
-/

set_option autoImplicit false

namespace RePPL.Ag.Continuous

open RePPL.Ch RePPL.Ch.Semantics
open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction
open Problib.Inference

variable {context : Ctx} {ty : Ty}

/-! ### The estimator as Church code -/

/-- `count` independent runs of a program, one at each index of a tabulated
index tensor. The program is renamed under the index binder, so every run reads
the caller's environment and no run reads its index. -/
@[trust_claim] def monteCarloDraws (count : Nat) (program : context ⊢ Prob ty) :
    context ⊢ Prob (ty^[count]) :=
  .vmap (.tabulate (.var .head)) (program.rename (Renaming.weaken (.index [count])))

/-- The replacement that reads the integrand at one entry of the drawn table:
its sample is that entry, and every other variable is the caller's. -/
@[trust_claim] def entrySubstitution (count : Nat) :
    Substitution (ty :: context) (.index [count] :: .tensor [count] ty :: context)
  | _, .head => .tensorIndex (.var (.tail .head)) (.var .head)
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- The Monte Carlo estimate over a drawn table: the mean of the integrand at
each entry. It is Church code, read at the table the draws deliver. -/
@[trust_claim] def monteCarloEstimate (count : Nat) (integrand : (context, ty) ⊢ ℝ) :
    (context, ty^[count]) ⊢ ℝ :=
  Val.mean .real (.tabulate (integrand.subst (entrySubstitution count)))

/-- Every replacement the entry substitution makes is pure: the entry reads a
table at an index, and every other variable has a first-order type. -/
@[trust_claim] theorem entrySubstitution_pure (count : Nat) (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ∀ {replacement : Ty} (boundVar : Var (ty :: context) replacement),
      Pure (entrySubstitution count boundVar)
  | _, .head => by
      change Phrase.admitted _ = true
      simp [entrySubstitution, Phrase.admitted, Ty.total, result.total]
  | _, .tail boundVar => (environment.lookup boundVar).total

/-- The estimate is pure when the integrand is. -/
@[trust_claim] theorem monteCarloEstimate_pure (count : Nat) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) : Pure (monteCarloEstimate count integrand) := by
  have entries := subst_pure integrandPure (entrySubstitution count)
    (entrySubstitution_pure count environment result)
  change Phrase.admitted _ = true
  simp only [monteCarloEstimate, Val.mean, Phrase.admitted, Bool.true_and]
  exact entries

/-- The estimate at a drawn table is the mean of the integrand at its entries. -/
@[trust_claim] theorem monteCarloEstimate_eval (count : Nat) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (pure : Pure (monteCarloEstimate count integrand))
    (table : Shape.Index [count] → ty.denote base) (input : Env base context) :
    (monteCarloEstimate count integrand).eval base pure (table, input) =
      base.realMul (base.realLiteral (Shape.reciprocalCount [count]).val)
        (base.realReduce .sum fun index =>
          integrand.eval base integrandPure (table index, input)) := by
  change base.realMul _ (base.realReduce .sum fun index =>
    (integrand.subst (entrySubstitution count)).eval base _ (index, table, input)) = _
  congr 2
  funext index
  exact Phrase.eval_subst base integrand (entrySubstitution count) (table index, input)
    (index, table, input) (by intro _ boundVar _; cases boundVar <;> rfl) integrandPure _

/-! ### Interpretation and measurability -/

variable {environment : FirstOrderContext context} {result : FirstOrder ty}

/-- The index tensor is measurable: each entry is its own index. -/
@[trust_claim] theorem index_tensor_measurable (count : Nat) :
    ValueMeasurable environment (.tensor [count] (.index [count]))
      (.tabulate (.var .head) : context ⊢ Fin [count]^[count])
      (FirstOrder.index [count]).total :=
  ValueMeasurable.tabulate
    (ValueMeasurable.var (FirstOrderContext.cons (.index [count]) environment) .head)

/-- The draws' interpretation: the sampler's, renamed under the index binder,
once per index. -/
@[trust_claim] noncomputable def drawsInterpretation (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) :
    Interpretation environment (.tensor [count] result) (monteCarloDraws count program) :=
  ⟨Meaning.vmap (.index [count]) (.tabulate (.var .head)) (index_tensor_measurable count)
      (sampler.rename (FirstOrderContext.cons (.index [count]) environment)
        (Renaming.weaken (.index [count]))).meaning,
    Derivation.vmap (.index [count]) (index_tensor_measurable count)
      (sampler.rename (FirstOrderContext.cons (.index [count]) environment)
        (Renaming.weaken (.index [count]))).derivation⟩

/-! ### The estimate's value -/

/-- A sum of copies of one value, one per entry of a list, is the list's length
times the value. -/
@[trust_claim] theorem fold_const {α : Type} (value : Carrier) : (entries : List α) →
    entries.foldr (fun _ total => base.realAdd value total) (base.realLiteral 0) =
      base.realMul (base.realLiteral entries.length) value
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
@[trust_claim] theorem enumerate_length (count : Nat) : (Shape.enumerate [count]).length = count := by
  simp [Shape.enumerate, List.map_const']

/-- The reciprocal count of a nonempty axis times its count is one. -/
@[trust_claim] theorem reciprocalCount_mul (count : Nat) (positive : 0 < count) :
    Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]).val)
      (Dedekind.selection.ofRat (count : Rat)) = Dedekind.one := by
  rw [← Dedekind.ofRat_mul]
  have unit : (Shape.reciprocalCount [count]).val * (count : Rat) = 1 := by
    simp only [Shape.reciprocalCount, enumerate_length]
    have nonzero : (count : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp positive
    rw [Rat.divInt_eq_div, Rat.intCast_natCast, Rat.div_mul_cancel nonzero, Rat.intCast_one]
  rw [unit, Dedekind.ofRat_one]

/-- The mean of copies of one value over a nonempty shape is that value. -/
@[trust_claim] theorem mean_const (count : Nat) (positive : 0 < count) (value : Carrier) :
    base.realMul (base.realLiteral (Shape.reciprocalCount [count]).val)
        (base.realReduce .sum fun _ : Shape.Index [count] => value) = value := by
  change base.realMul _ ((Shape.enumerate [count]).foldr
    (fun _ total => base.realAdd value total) (base.realLiteral 0)) = value
  rw [fold_const, enumerate_length]
  change Dedekind.mul (Dedekind.selection.ofRat _)
    (Dedekind.mul (Dedekind.selection.ofRat _) value) = value
  rw [← Dedekind.mul_assoc, reciprocalCount_mul count positive, Dedekind.mul_comm,
    Dedekind.mul_one]

/-! ### Unbiasedness -/

/-- An estimate is unbiased for a target when, at every input, its expectation
under the draws is the target. -/
@[trust_claim] def Unbiased {α β : Type} {source : Space α} {target : Space β} (draws : Kernel source target)
    (estimate : α → β → Carrier) (value : α → Carrier) : Prop :=
  ∀ input, HasRealIntegral (draws input) (estimate input) (value input)

/-! ### The draws at a first-order interpretation -/

/-- The draws are first-order interpretable when the sampler is: the sampler's
reading, renamed under the index binder, once per index. -/
@[trust_claim] theorem drawsFirstOrder (count : Nat) {program : context ⊢ Prob ty}
    (sampler : HigherOrder.FirstOrderInterpretation environment result program) :
    HigherOrder.FirstOrderInterpretation environment (.tensor [count] result)
      (monteCarloDraws count program) :=
  .vmap (.index [count]) (FirstOrder.index [count]).total
    (sampler.rename (Renaming.weaken (.index [count]))
      (FirstOrderContext.cons (.index [count]) environment))

/-- The draws' kernel is the product of one copy of the sampler's kernel per
index, at any first-order interpretations of the draws and of the sampler. No
copy reads its index. -/
@[trust_claim] theorem draws_kernel (count : Nat) {program : context ⊢ Prob ty}
    (draws : HigherOrder.FirstOrderInterpretation environment (.tensor [count] result)
      (monteCarloDraws count program))
    (sampler : HigherOrder.FirstOrderInterpretation environment result program)
    (input : Env base context) :
    draws.kernel input =
      (GradedKernel.product [count] fun _ => sampler.graded).kernel input := by
  have renamed := sampler.rename (Renaming.weaken (.index [count]))
    (FirstOrderContext.cons (.index [count]) environment)
  refine (HigherOrder.FirstOrderInterpretation.kernel_vmap_apply (.index [count]) draws renamed
    (FirstOrder.index [count]).total input).trans ?_
  exact GradedKernel.product_congr_at [count] _ _ input input fun _ =>
    (HigherOrder.FirstOrderInterpretation.kernel_rename_apply renamed sampler _).trans
      (congrArg (fun environmentValue => sampler.kernel environmentValue)
        (Renaming.eval_tail base _ input))

/-- The Monte Carlo mean of a nonempty number of draws is unbiased at one
input for the integrand's expectation there, at any first-order
interpretations of the draws and of the sampler. -/
@[trust_claim] theorem monte_carlo_unbiased_kernel (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (draws : HigherOrder.FirstOrderInterpretation environment (.tensor [count] result)
      (monteCarloDraws count program))
    (sampler : HigherOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (input : Env base context) {target : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) target) :
    HasRealIntegral (draws.kernel input)
      (fun table => (monteCarloEstimate count integrand).eval base
        (monteCarloEstimate_pure count environment result integrandPure) (table, input))
      target := by
  have mean : HasRealIntegral
      ((GradedKernel.product [count] fun _ => sampler.graded).kernel input)
      (fun table => base.realMul (base.realLiteral (Shape.reciprocalCount [count]).val)
        (base.realReduce .sum fun index =>
          integrand.eval base integrandPure (table index, input)))
      (base.realMul (base.realLiteral (Shape.reciprocalCount [count]).val)
        (base.realReduce .sum fun _ : Shape.Index [count] => target)) :=
    (GradedKernel.hasRealIntegral_product_real_sum [count] (fun _ => sampler.graded) input
      (function := fun sample => integrand.eval base integrandPure (sample, input))
      (values := fun _ => target) (fun _ => integral)).smul _
  rw [mean_const count positive] at mean
  rw [draws_kernel count draws sampler input]
  simp only [monteCarloEstimate_eval count integrandPure]
  exact mean

/-- The Monte Carlo mean over the draws read first-order from the sampler's
reading is unbiased at one input for the integrand's expectation there. -/
@[trust_claim] theorem monte_carlo_delivers (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty}
    (sampler : HigherOrder.FirstOrderInterpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (input : Env base context) {target : Carrier}
    (integral : HasRealIntegral (sampler.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) target) :
    HasRealIntegral ((drawsFirstOrder count sampler).kernel input)
      (fun table => (monteCarloEstimate count integrand).eval base
        (monteCarloEstimate_pure count environment result integrandPure) (table, input))
      target :=
  monte_carlo_unbiased_kernel count positive _ sampler integrandPure input integral

/-- The Monte Carlo mean of a nonempty number of draws is unbiased at one
input for the integrand's expectation there. Every entry of the draws has the
sampler's law at that input, so every entry's expectation is the target, and
the mean of copies of the target is the target. -/
@[trust_claim] theorem monte_carlo_unbiased_at (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty} (sampler : Interpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (input : Env base context) {target : Carrier}
    (integral : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) target) :
    HasRealIntegral ((drawsInterpretation count sampler).meaning.kernel input)
      (fun table => (monteCarloEstimate count integrand).eval base
        (monteCarloEstimate_pure count environment result integrandPure) (table, input))
      target := by
  have law := monte_carlo_unbiased_kernel count positive
    (.ofInterpretation (drawsInterpretation count sampler)) (.ofInterpretation sampler)
    integrandPure input (by
      rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation]
      exact integral)
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation] at law
  exact law

/-- The Monte Carlo mean of a nonempty number of draws is unbiased for the
integrand's expectation under the sampler, at every input. -/
@[trust_claim] theorem monte_carlo_unbiased (count : Nat) (positive : 0 < count)
    {program : context ⊢ Prob ty} (sampler : Interpretation environment result program)
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    {target : Env base context → Carrier}
    (integral : ∀ input, HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) (target input)) :
    Unbiased (drawsInterpretation count sampler).meaning.kernel
      (fun input table => (monteCarloEstimate count integrand).eval base
        (monteCarloEstimate_pure count environment result integrandPure) (table, input))
      target :=
  fun input => monte_carlo_unbiased_at count positive sampler integrandPure input (integral input)

/-! ### Mean-square consistency -/

/-- Every entry of the draws has the sampler's law, read through a signed
integral. -/
@[trust_claim] theorem draws_coordinate (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) (index : Shape.Index [count])
    (input : Env base context) {function : ty.denote base → Carrier} {value : Carrier}
    (integral : HasRealIntegral (sampler.meaning.kernel input) function value) :
    HasRealIntegral ((drawsInterpretation count sampler).meaning.kernel input)
      (fun table => function (table index)) value :=
  Meaning.hasRealIntegral_vmap_coordinate (environment := environment) (.index [count])
    (.tabulate (.var .head)) (index_tensor_measurable count) _ index input (by
      rw [Interpretation.rename_apply]
      exact (Renaming.eval_tail base _ input).symm ▸ integral)

/-- Two distinct entries of the draws are independent, read through signed
integrals. -/
@[trust_claim] theorem draws_pair_mul (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program)
    {first second : Shape.Index [count]} (distinct : first ≠ second) (input : Env base context)
    {left right : ty.denote base → Carrier} {leftValue rightValue : Carrier}
    (leftIntegral : HasRealIntegral (sampler.meaning.kernel input) left leftValue)
    (rightIntegral : HasRealIntegral (sampler.meaning.kernel input) right rightValue) :
    HasRealIntegral ((drawsInterpretation count sampler).meaning.kernel input)
      (fun table => base.realMul (left (table first)) (right (table second)))
      (base.realMul leftValue rightValue) :=
  Meaning.hasRealIntegral_vmap_pair_mul (environment := environment) (.index [count])
    (.tabulate (.var .head)) (index_tensor_measurable count) _ distinct input
    (by
      rw [Interpretation.rename_apply]
      exact (Renaming.eval_tail base _ input).symm ▸ leftIntegral)
    (by
      rw [Interpretation.rename_apply]
      exact (Renaming.eval_tail base _ input).symm ▸ rightIntegral)

/-- The mean-square error of the Monte Carlo mean over `count + 1` draws is the
integrand's variance over `count + 1`. The error expands into one term per pair
of entries: a diagonal term is one entry's centred second moment, the variance,
and a cross term is a product of two independent centred entries, whose
expectation is zero. -/
@[trust_claim] theorem monte_carlo_mean_square_error (count : Nat) {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (input : Env base context) {mean variance : Carrier}
    (integral : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) mean)
    (secondMoment : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample =>
        base.realMul (base.realSub (integrand.eval base integrandPure (sample, input)) mean)
          (base.realSub (integrand.eval base integrandPure (sample, input)) mean)) variance) :
    HasRealIntegral ((drawsInterpretation (count + 1) sampler).meaning.kernel input)
      (fun table =>
        base.realMul
          (base.realSub ((monteCarloEstimate (count + 1) integrand).eval base
            (monteCarloEstimate_pure (count + 1) environment result integrandPure)
            (table, input)) mean)
          (base.realSub ((monteCarloEstimate (count + 1) integrand).eval base
            (monteCarloEstimate_pure (count + 1) environment result integrandPure)
            (table, input)) mean))
      (base.realMul (base.realLiteral (Shape.reciprocalCount [count + 1]).val) variance) := by
  classical
  let draws := (drawsInterpretation (count + 1) sampler).meaning
  let reciprocal := base.realLiteral (Shape.reciprocalCount [count + 1]).val
  let reading := fun sample => integrand.eval base integrandPure (sample, input)
  let centred := fun (index : Shape.Index [count + 1])
      (table : Shape.Index [count + 1] → ty.denote base) =>
    base.realSub (reading (table index)) mean
  have probability : Measure.IsProbability (draws.kernel input) := draws.probability rfl input
  have centredIntegral : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => base.realSub (reading sample) mean) (base.realLiteral 0) := by
    have difference := integral.sub
      ⟨IntegralParts.const (sampler.meaning.probability rfl input) mean,
        IntegralParts.const_value _ mean⟩
    rw [Dedekind.sub_self, ← Dedekind.ofRat_zero] at difference
    exact difference
  -- One term per pair of entries.
  have pair : ∀ first second, HasRealIntegral (draws.kernel input)
      (fun table => base.realMul (centred first table) (centred second table))
      (if first = second then variance else base.realLiteral 0) := by
    intro first second
    by_cases same : first = second
    · subst same
      simp only [↓reduceIte]
      exact draws_coordinate (count + 1) sampler first input secondMoment
    · simp only [same, ↓reduceIte]
      have cross := draws_pair_mul (count + 1) sampler same input centredIntegral centredIntegral
      have vanish :
          base.realMul (base.realLiteral 0) (base.realLiteral 0) = base.realLiteral 0 := by
        change Dedekind.mul (Dedekind.selection.ofRat 0) _ = _
        rw [Dedekind.ofRat_zero]
        exact Dedekind.multiplicativeSelection.ring.zero_mul _
      rw [vanish] at cross
      exact cross
  -- Each row sums to the variance, because the entries are distinct.
  have row : ∀ first, HasRealIntegral (draws.kernel input)
      (fun table => Dedekind.additiveLaws.listSum ((Shape.enumerate [count + 1]).map
        fun second => base.realMul (centred first table) (centred second table))) variance := by
    intro first
    have summed := HasRealIntegral.listSum probability (pair first) (Shape.enumerate [count + 1])
    rw [Dedekind.additiveLaws.listSum_map_eq_single (Shape.enumerate [count + 1]) first
      (RePPL.Ch.enumerate_nodup [count + 1]) (Shape.mem_enumerate [count + 1] first)
      (fun second => if first = second then variance else base.realLiteral 0)
      fun _ _ different => (ite_eq_right fun same => different same.symm).trans Dedekind.ofRat_zero,
      ite_eq_left rfl] at summed
    exact summed
  have rows := HasRealIntegral.listSum probability row (Shape.enumerate [count + 1])
  rw [Dedekind.listSum_map_const, enumerate_length] at rows
  have scaled := (rows.smul reciprocal).smul reciprocal
  have value : base.realMul reciprocal (base.realMul reciprocal
      (base.realMul (base.realLiteral ((count + 1 : Nat) : Rat)) variance)) =
      base.realMul reciprocal variance := by
    change Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val)
        (Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val)
          (Dedekind.mul (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) variance)) =
      Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val) variance
    rw [← Dedekind.mul_assoc (Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val)
        (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) variance,
      reciprocalCount_mul (count + 1) (Nat.succ_pos count), Dedekind.mul_comm Dedekind.one,
      Dedekind.mul_one]
  refine ((congrArg (HasRealIntegral (draws.kernel input) _) value).mp scaled).congr
    fun table => ?_
  have unit := mean_const (count + 1) (Nat.succ_pos count) mean
  rw [realReduce_sum_eq_listSum] at unit
  rw [monteCarloEstimate_eval (count + 1) integrandPure, realReduce_sum_eq_listSum]
  exact (Dedekind.listSum_centred_square (Shape.enumerate [count + 1]) _ mean
    (fun index => reading (table index)) (fun _ => mean) unit).symm

/-- The reciprocal count of `count + 1` draws is the reciprocal of the count. -/
private theorem reciprocalCount_eq_inverse (count : Nat) :
    Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val =
      Dedekind.inverse (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) := by
  have positive :
      Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) :=
    Dedekind.ofRat_succ_positive count
  have nonzero : Dedekind.selection.ofRat ((count + 1 : Nat) : Rat) ≠ Dedekind.zero :=
    fun same => Dedekind.lt_irrefl Dedekind.zero (same ▸ positive)
  rw [← Dedekind.mul_one (Dedekind.selection.ofRat _),
    ← Dedekind.mul_inverse_cancel nonzero, ← Dedekind.mul_assoc,
    reciprocalCount_mul (count + 1) (Nat.succ_pos count), Dedekind.mul_comm Dedekind.one,
    Dedekind.mul_one]

/-- The reciprocal count of `count + 1` draws goes to zero as the count grows. -/
@[trust_claim] theorem reciprocalCount_null :
    Problib.Analysis.Real.ConvergesTo
      (fun count => Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val)
      Dedekind.zero := by
  intro epsilon positive
  rcases Dedekind.exists_positive_inverse_below positive with ⟨stage, stagePositive, small⟩
  refine ⟨stage, fun index later => ?_⟩
  have grown : Dedekind.le (Dedekind.selection.ofRat (stage : Rat))
      (Dedekind.selection.ofRat ((index + 1 : Nat) : Rat)) :=
    (Dedekind.ofRat_le_iff _ _).mpr (Rat.natCast_le_natCast.mpr (Nat.le_succ_of_le later))
  have below := Dedekind.lt_of_le_of_lt
    (Dedekind.inverse_le_inverse_of_positive stagePositive grown) small
  have nonnegative : Dedekind.le Dedekind.zero
      (Dedekind.inverse (Dedekind.selection.ofRat ((index + 1 : Nat) : Rat))) :=
    Dedekind.inverse_nonnegative (Dedekind.le_trans stagePositive.left grown)
  show Dedekind.lt (Problib.Analysis.Real.abs (Dedekind.sub
    (Dedekind.selection.ofRat (Shape.reciprocalCount [index + 1]).val) Dedekind.zero)) epsilon
  rw [reciprocalCount_eq_inverse, Dedekind.sub_zero,
    Problib.Analysis.Real.abs_of_nonnegative nonnegative]
  exact below

/-- A fixed value scaled by the reciprocal count goes to zero as the count
grows. -/
@[trust_claim] theorem reciprocalCount_mul_null (value : Carrier) :
    Problib.Analysis.Real.ConvergesTo
      (fun count => base.realMul (base.realLiteral (Shape.reciprocalCount [count + 1]).val) value)
      Dedekind.zero := by
  have scaled := Problib.Analysis.Real.approaches_mul
    Problib.Analysis.Real.approaches_displacement
    (Problib.Analysis.Real.approaches_const value)
  have vanish : Dedekind.mul Dedekind.zero value = Dedekind.zero :=
    Dedekind.multiplicativeSelection.ring.zero_mul value
  rw [vanish] at scaled
  refine Problib.Analysis.Real.convergesTo_of_approaches scaled (fun count => ?_)
    reciprocalCount_null
  show Dedekind.selection.ofRat (Shape.reciprocalCount [count + 1]).val ≠ Dedekind.zero
  rw [reciprocalCount_eq_inverse]
  intro zero
  have successor :
      Dedekind.lt Dedekind.zero (Dedekind.selection.ofRat ((count + 1 : Nat) : Rat)) :=
    Dedekind.ofRat_succ_positive count
  have positive := Dedekind.inverse_of_positive_positive successor
  rw [zero] at positive
  exact Dedekind.lt_irrefl Dedekind.zero positive

/-- A reading has a finite second moment about `mean` under a kernel when its
centred square has a signed integral at every input: the variance. -/
@[trust_claim] def FiniteSecondMoment {α β : Type} {source : Space α} {target : Space β}
    (kernel : Kernel source target) (reading : α → β → Carrier)
    (mean variance : α → Carrier) :
    Prop :=
  ∀ input, HasRealIntegral (kernel input)
    (fun sample => base.realMul (base.realSub (reading input sample) (mean input))
      (base.realSub (reading input sample) (mean input)))
    (variance input)

/-- A family of estimates, one for each number of draws, is mean-square
consistent for a target when at every input the estimate's mean-square error
has a signed integral at every count and those errors go to zero as the count
grows. The family is indexed by `count` and runs `count + 1` draws, so no
member averages over nothing. -/
@[trust_claim] def MeanSquareConsistent {α : Type} {source : Space α} {tables : Nat → Type}
    {targets : (count : Nat) → Space (tables count)}
    (draws : (count : Nat) → Kernel source (targets count))
    (estimate : (count : Nat) → α → tables count → Carrier) (value : α → Carrier) :
    Prop :=
  ∀ input, ∃ errors : Nat → Carrier,
    (∀ count, HasRealIntegral (draws count input)
      (fun table => base.realMul (base.realSub (estimate count input table) (value input))
        (base.realSub (estimate count input table) (value input)))
      (errors count)) ∧
    Problib.Analysis.Real.ConvergesTo errors Dedekind.zero

/-- The Monte Carlo mean is mean-square consistent for the integrand's
expectation when the integrand has a finite second moment. Its error over
`count + 1` draws is the variance over `count + 1`, which goes to zero. -/
@[trust_claim] theorem monte_carlo_meanSquareConsistent {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) {target variance : Env base context → Carrier}
    (integral : ∀ input, HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) (target input))
    (secondMoment : FiniteSecondMoment sampler.meaning.kernel
      (fun input sample => integrand.eval base integrandPure (sample, input)) target variance) :
    MeanSquareConsistent (fun count => (drawsInterpretation (count + 1) sampler).meaning.kernel)
      (fun count input table => (monteCarloEstimate (count + 1) integrand).eval base
        (monteCarloEstimate_pure (count + 1) environment result integrandPure) (table, input))
      target :=
  fun input =>
    ⟨fun count => base.realMul (base.realLiteral (Shape.reciprocalCount [count + 1]).val)
        (variance input),
      fun count => monte_carlo_mean_square_error count sampler integrandPure input (integral input)
        (secondMoment input),
      reciprocalCount_mul_null (variance input)⟩

/-! ### Consistency in probability

`ConsistentInProbability` reads Problib's `ConvergesInProbability` at each
input. Mean-square consistency implies it by Chebyshev's inequality, so every
plain mean with a finite second moment has it. -/

/-- A family of estimates, one for each number of draws, is consistent in
probability for a target when at every input the estimate converges in
probability to the target as the count grows. -/
@[trust_claim] def ConsistentInProbability {α : Type} {source : Space α} {tables : Nat → Type}
    {targets : (count : Nat) → Space (tables count)}
    (draws : (count : Nat) → Kernel source (targets count))
    (estimate : (count : Nat) → α → tables count → Carrier) (value : α → Carrier) :
    Prop :=
  ∀ input, ConvergesInProbability (fun count => draws count input)
    (fun count => estimate count input) (value input)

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
    (sampler : Interpretation environment result program) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) {target variance : Env base context → Carrier}
    (integral : ∀ input, HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => integrand.eval base integrandPure (sample, input)) (target input))
    (secondMoment : FiniteSecondMoment sampler.meaning.kernel
      (fun input sample => integrand.eval base integrandPure (sample, input)) target variance) :
    ConsistentInProbability (fun count => (drawsInterpretation (count + 1) sampler).meaning.kernel)
      (fun count input table => (monteCarloEstimate (count + 1) integrand).eval base
        (monteCarloEstimate_pure (count + 1) environment result integrandPure) (table, input))
      target :=
  consistentInProbability_of_meanSquareConsistent
    (monte_carlo_meanSquareConsistent sampler integrandPure integral secondMoment)

/-! ### The self-normalized grade -/

/-- The self-normalized estimate over a drawn table: the mean of a weighted
integrand over the mean of the weight. It is Church code. A nonnegative weight
enters it through `toReal`, as `drawnWeight` below does. -/
@[trust_claim] def selfNormalizedEstimate (count : Nat) (weighted weight : (context, ty) ⊢ ℝ) :
    (context, ty^[count]) ⊢ ℝ :=
  .realDiv (monteCarloEstimate count weighted) (monteCarloEstimate count weight)

/-- The self-normalized estimate is pure when both readings are. -/
@[trust_claim] theorem selfNormalizedEstimate_pure (count : Nat) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {weighted weight : (context, ty) ⊢ ℝ}
    (weightedPure : Pure weighted) (weightPure : Pure weight) :
    Pure (selfNormalizedEstimate count weighted weight) :=
  Bool.and_eq_true_iff.mpr ⟨monteCarloEstimate_pure count environment result weightedPure,
    monteCarloEstimate_pure count environment result weightPure⟩

/-- At one input, the self-normalized estimate converges in probability to the
ratio of the two readings' expectations when both readings have finite second
moments and the weight's expectation is nonzero. Each mean converges by
Chebyshev's inequality, both read the same drawn table, and a quotient is
jointly continuous away from a zero denominator. -/
@[trust_claim] theorem self_normalized_converges {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted)
    (weightPure : Pure weight) (input : Env base context)
    {numerator denominator numeratorVariance denominatorVariance : Carrier}
    (numeratorIntegral : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => weighted.eval base weightedPure (sample, input)) numerator)
    (numeratorMoment : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample =>
        base.realMul (base.realSub (weighted.eval base weightedPure (sample, input)) numerator)
          (base.realSub (weighted.eval base weightedPure (sample, input)) numerator))
      numeratorVariance)
    (denominatorIntegral : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => weight.eval base weightPure (sample, input)) denominator)
    (denominatorMoment : HasRealIntegral (sampler.meaning.kernel input)
      (fun sample =>
        base.realMul (base.realSub (weight.eval base weightPure (sample, input)) denominator)
          (base.realSub (weight.eval base weightPure (sample, input)) denominator))
      denominatorVariance)
    (nonzero : denominator ≠ Dedekind.zero) :
    ConvergesInProbability
      (fun count => (drawsInterpretation (count + 1) sampler).meaning.kernel input)
      (fun count table => (selfNormalizedEstimate (count + 1) weighted weight).eval base
        (selfNormalizedEstimate_pure (count + 1) environment result weightedPure weightPure)
        (table, input))
      (Dedekind.div numerator denominator) :=
  convergesInProbability_div nonzero
    (convergesInProbability_of_meanSquare
      (fun count => monte_carlo_mean_square_error count sampler weightedPure input
        numeratorIntegral numeratorMoment)
      (reciprocalCount_mul_null numeratorVariance))
    (convergesInProbability_of_meanSquare
      (fun count => monte_carlo_mean_square_error count sampler weightPure input
        denominatorIntegral denominatorMoment)
      (reciprocalCount_mul_null denominatorVariance))

/-- The self-normalized estimate is consistent in probability for the ratio of
the two readings' expectations, wherever the weight's expectation is nonzero.
It is not mean-square consistent in general, which is why its grade is this
one. -/
@[trust_claim] theorem self_normalized_consistent {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program)
    {weighted weight : (context, ty) ⊢ ℝ} (weightedPure : Pure weighted)
    (weightPure : Pure weight)
    {numerator denominator numeratorVariance denominatorVariance : Env base context → Carrier}
    (numeratorIntegral : ∀ input, HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => weighted.eval base weightedPure (sample, input)) (numerator input))
    (numeratorMoment : FiniteSecondMoment sampler.meaning.kernel
      (fun input sample => weighted.eval base weightedPure (sample, input)) numerator
      numeratorVariance)
    (denominatorIntegral : ∀ input, HasRealIntegral (sampler.meaning.kernel input)
      (fun sample => weight.eval base weightPure (sample, input)) (denominator input))
    (denominatorMoment : FiniteSecondMoment sampler.meaning.kernel
      (fun input sample => weight.eval base weightPure (sample, input)) denominator
      denominatorVariance)
    (nonzero : ∀ input, denominator input ≠ Dedekind.zero) :
    ConsistentInProbability (fun count => (drawsInterpretation (count + 1) sampler).meaning.kernel)
      (fun count input table => (selfNormalizedEstimate (count + 1) weighted weight).eval base
        (selfNormalizedEstimate_pure (count + 1) environment result weightedPure weightPure)
        (table, input))
      (fun input => Dedekind.div (numerator input) (denominator input)) :=
  fun input => self_normalized_converges sampler weightedPure weightPure input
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
    Guarantee (α → Carrier) (Estimator source tables) :=
  fun value estimator => Unbiased estimator.draws estimator.estimate value

/-- The integrand's expectation, an unbiased estimator of it, and a separate
implementation produce a complete source-retaining answer. Only the
implementation's exhibit is data here, so the estimator and the expectation,
which only the proof reads, never reach compiled code. -/
@[macro_inline, trust_claim] def unbiasedEstimateAnswer {α β τ : Type}
    {source : Space α} {result : Space β} {tables : Space τ}
    {S : Subject (Kernel source result)} {program : Src S} {target : Kernel source result}
    (denotation : Sem S program target) {integrand : α → β → Carrier}
    {estimator : Estimator source tables} {value : α → Carrier}
    (expectation : ∀ input, HasRealIntegral (target input) (integrand input) (value input))
    (unbiasedLaw : Unbiased estimator.draws estimator.estimate value)
    {anchorDelivery : Interface (α → Carrier)}
    {delivery : Interface (Estimator source tables)}
    (implementation : Realizer delivery estimator) (ledger : Ledger := .nil) :
    Answer S (qualify (realIntegralRequest anchorDelivery integrand)
      delivery unbiased) program :=
  { Answer.ofGuarantee denotation (exact := value) (candidate := estimator)
      expectation unbiasedLaw implementation with ledger := ledger }

/-- An estimator as Church code: a program that draws the table, and a pure
value that reads the estimate off it. -/
@[trust_claim] structure ChurchEstimator {tableTy : Ty} (environment : FirstOrderContext context)
    (table : FirstOrder tableTy) : Type where
  draws : context ⊢ Prob tableTy
  estimate : ChurchValue (FirstOrderContext.cons table environment) .real

/-- Estimator delivery as Church code. The program's interpretation realizes
the draws under the parameter encoding, and the value evaluates to the reading
at every parameter and table. -/
@[implicit_reducible, trust_claim] noncomputable def churchEstimatorFamily {α : Type} {tableTy : Ty} (source : Space α)
    (environment : FirstOrderContext context)
    (table : FirstOrder tableTy) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) :
    Interface (Estimator source table.space) where
  Exhibit := ChurchEstimator environment table
  realizes delivered estimator :=
    (∃ interpretation : Interpretation environment table delivered.draws,
        ⟦interpretation⟧.precomp encode measurable = estimator.draws) ∧
      ∀ parameter table,
        delivered.estimate.eval (table, encode parameter) = estimator.estimate parameter table

/-- An unbiased estimate of a Church integrand's expectation under a model,
delivered as Church code. The integrand is read only when it is pure, so the
request carries its purity, which a concrete integrand proves by computation. -/
@[trust_claim] abbrev ChurchUnbiasedAnswer {α : Type} (source : Space α) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode)
    {grade : Grade} (program : Code context grade ty) (count : Nat)
    (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand := by rfl) :=
  Answer (churchLawSubject context grade ty)
    ((qualify (realIntegralRequest (churchRealScalarFamily environment encode)
      fun parameter sample => integrand.eval base integrandPure (sample, encode parameter))
      (churchEstimatorFamily source environment (.tensor [count] result) encode measurable)
      unbiased).pullback
      (familyView source environment result encode measurable))
    program

/-- The estimate is measurable when the integrand is: an entry of the drawn
table is a measurable coordinate, and a mean of measurable readings is
measurable. -/
@[trust_claim] theorem monteCarloEstimate_measurable (count : Nat) {integrand : (context, ty) ⊢ ℝ}
    {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) .real integrand
      integrandPure) :
    ValueMeasurable (FirstOrderContext.cons (.tensor [count] result) environment) .real
      (monteCarloEstimate count integrand)
      (monteCarloEstimate_pure count environment result integrandPure) :=
  ValueMeasurable.realMul (ValueMeasurable.real _ _)
    (ValueMeasurable.reduce .sum .real (ValueMeasurable.tabulate
      (ValueMeasurable.subst measurable (entrySubstitution count)
        (entrySubstitution_pure count environment result) fun boundVar => by
          cases boundVar with
          | head =>
              exact ValueMeasurable.tensorIndex
                (ValueMeasurable.var (FirstOrderContext.cons (.index [count])
                  (FirstOrderContext.cons (.tensor [count] result) environment)) (.tail .head))
                (ValueMeasurable.var _ .head)
          | tail boundVar =>
              exact ValueMeasurable.var (FirstOrderContext.cons (.index [count])
                (FirstOrderContext.cons (.tensor [count] result) environment))
                (.tail (.tail boundVar)))))

/-- A pure integrand's expectation under a sampler's law at every environment:
its value, and the finite signed integral that certifies it. -/
@[trust_claim] structure ChurchExpectation {program : context ⊢ Prob ty}
    (sampler : Interpretation environment result program) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand) : Type where
  value : Env base context → Carrier
  integral : ∀ input, HasRealIntegral (sampler.meaning.kernel input)
    (fun sample => integrand.eval base integrandPure (sample, input)) (value input)

/-- An expectation under one interpretation of the sampler is the expectation
under any other. -/
@[trust_claim] def ChurchExpectation.transport {program : context ⊢ Prob ty}
    {sampler replacement : Interpretation environment result program}
    {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (expectation : ChurchExpectation sampler integrand integrandPure) :
    ChurchExpectation replacement integrand integrandPure where
  value := expectation.value
  integral input := by
    rw [Interpretation.unique replacement sampler]
    exact expectation.integral input

/-- A two-sided bound on a real Church integrand: at every environment, every
sample reads between `neg (bound input)` and `bound input`. Nothing runs the
bound, so it is a Lean function rather than Church code, and its measurability
is not asked for. Register one with `@[church]`. -/
@[trust_claim] structure IntegrandBound (integrand : (context, ty) ⊢ ℝ) : Type where
  integrand_pure : Pure integrand
  bound : Env base context → Carrier
  below : ∀ input sample,
    Dedekind.le (Dedekind.neg (bound input)) (integrand.eval base integrand_pure (sample, input))
  above : ∀ input sample,
    Dedekind.le (integrand.eval base integrand_pure (sample, input)) (bound input)

/-- A bounded measurable integrand has an expectation under every sampler: the
sampler's law is a probability, and each sample's reading lies between two
constants. -/
@[trust_claim] noncomputable def IntegrandBound.expectation {integrand : (context, ty) ⊢ ℝ}
    {integrandPure : Pure integrand} (bounded : IntegrandBound integrand)
    {program : context ⊢ Prob ty} (sampler : Interpretation environment result program)
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) .real integrand
      integrandPure) :
    ChurchExpectation sampler integrand integrandPure :=
  have exists_integral := fun input : Env base context =>
    hasRealIntegral_of_bounded (sampler.probability input)
      (MeasurableMap.comp measurable
        (Space.pair_measurable (MeasurableMap.identity result.space)
          (MeasurableMap.constant _ _ input)))
      (bounded.below input) (bounded.above input)
  { value := fun input => Classical.choose (exists_integral input)
    integral := fun input => Classical.choose_spec (exists_integral input) }

/-- `monteCarlo`, as a plan. Its premises are the model's interpretation, a
positive count, the integrand's measurability, and the integrand's expectation.
What it returns is `count` independent runs of the model and the mean of the
integrand over them, unbiased for that expectation by `monte_carlo_unbiased`. -/
@[trust_claim] def monteCarloPlan {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (program : context ⊢ Prob ty) (count : Nat) (integrand : (context, ty) ⊢ ℝ)
    (integrandPure : Pure integrand) :
    Refinement (ChurchUnbiasedAnswer source environment result encode measurable program count
      integrand integrandPure) :=
  Refinement.dependent (Nonempty (Interpretation environment result program)) fun sampler =>
    Refinement.dependent (0 < count) fun positive =>
      Refinement.dependent (ValueEvidence (FirstOrderContext.cons result environment) .real
          integrand) fun evidence =>
        Refinement.dependent (ChurchExpectation (chosen sampler) integrand integrandPure)
          fun expectation =>
            Refinement.solved (Answer.ofView (familyView source environment result encode measurable)
              (lawFamilyDenotation source environment result encode measurable (chosen sampler))
              (unbiasedEstimateAnswer
              rfl
              (estimator := ⟨⟦drawsInterpretation count (chosen sampler)⟧.precomp encode measurable,
                fun parameter table => (monteCarloEstimate count integrand).eval base
                  (monteCarloEstimate_pure count environment result integrandPure)
                  (table, encode parameter)⟩)
              (value := fun parameter => expectation.value (encode parameter))
              (fun parameter => expectation.integral (encode parameter))
              (fun parameter => monte_carlo_unbiased count positive (chosen sampler) integrandPure
                expectation.integral (encode parameter))
              (anchorDelivery := churchRealScalarFamily environment encode)
              (delivery := churchEstimatorFamily source environment (.tensor [count] result)
                encode measurable)
              ⟨⟨monteCarloDraws count program,
                  ⟨monteCarloEstimate count integrand,
                    ⟨monteCarloEstimate_pure count environment result integrandPure,
                      monteCarloEstimate_measurable (environment := environment) (result := result) count
                        (integrandPure := integrandPure) (by exact evidence.measurable)⟩⟩⟩,
                ⟨⟨drawsInterpretation count (chosen sampler), rfl⟩, fun _ _ => rfl⟩⟩))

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
    Guarantee (α → Carrier) (EstimatorSequence source spaces) :=
  fun value sequence => ConsistentInProbability sequence.draws sequence.estimate value

/-- An estimator sequence as Church code: for every count, a program that draws
the table and a pure value that reads the estimate off it. -/
@[trust_claim] structure ChurchEstimatorSequence {tableTy : Nat → Ty} (environment : FirstOrderContext context)
    (table : (count : Nat) → FirstOrder (tableTy count)) : Type where
  draws : (count : Nat) → (context ⊢ Prob (tableTy count))
  estimate : (count : Nat) → ChurchValue (FirstOrderContext.cons (table count) environment) .real

/-- Estimator sequence delivery as Church code. Each count's program and value
realize that count's estimator, exactly as `churchEstimatorFamily` delivers
one estimator. -/
@[implicit_reducible, trust_claim] noncomputable def churchEstimatorSequence {α : Type} {tableTy : Nat → Ty} (source : Space α)
    (environment : FirstOrderContext context) (table : (count : Nat) → FirstOrder (tableTy count))
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode) :
    Interface (EstimatorSequence source fun count => (table count).space) where
  Exhibit := ChurchEstimatorSequence environment table
  realizes delivered sequence := ∀ count,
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
  Answer (churchLawSubject context grade ty)
    ((qualify (realIntegralRequest (churchRealScalarFamily environment encode)
      fun parameter sample => integrand.eval base integrandPure (sample, encode parameter))
      (churchEstimatorSequence source environment table encode measurable)
      consistentInProbability).pullback
      (familyView source environment result encode measurable))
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
@[trust_claim] def drawnWeight : (context, ty × ℝ≥0) ⊢ ℝ :=
  .nnrealToReal (.snd (.var .head))

/-- An integrand at a weighted draw's value, times the draw's weight. -/
@[trust_claim] def weightedIntegrand (integrand : (context, ty) ⊢ ℝ) :
    (context, ty × ℝ≥0) ⊢ ℝ :=
  .realMul (integrand.subst valueSubstitution) drawnWeight

/-- The self-normalized importance estimate over a table of weighted draws. -/
@[trust_claim] def importanceSelfNormalized (count : Nat) (integrand : (context, ty) ⊢ ℝ) :
    (context, (ty × ℝ≥0)^[count]) ⊢ ℝ :=
  selfNormalizedEstimate count (weightedIntegrand integrand) drawnWeight

@[trust_claim] theorem drawnWeight_pure (result : FirstOrder ty) :
    Pure (drawnWeight (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp [drawnWeight, Phrase.admitted, Ty.total, result.total]

@[trust_claim] theorem weightedIntegrand_pure (environment : FirstOrderContext context)
    (result : FirstOrder ty) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) : Pure (weightedIntegrand integrand) :=
  Bool.and_eq_true_iff.mpr
    ⟨subst_pure integrandPure valueSubstitution (valueSubstitution_pure environment result),
      drawnWeight_pure result⟩

@[trust_claim] theorem importanceSelfNormalized_pure (count : Nat) (environment : FirstOrderContext context)
    (result : FirstOrder ty) {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) : Pure (importanceSelfNormalized count integrand) :=
  selfNormalizedEstimate_pure count environment (.product result .nnreal)
    (weightedIntegrand_pure environment result integrandPure) (drawnWeight_pure result)

/-- The weight reads its draw's weight as a real. -/
@[trust_claim] theorem drawnWeight_eval (pure : Pure (drawnWeight (context := context) (ty := ty)))
    (draw : ty.denote base × NNReal) (input : Env base context) :
    drawnWeight.eval base pure (draw, input) = NNReal.toReal draw.2 :=
  rfl

/-- The weighted integrand reads the integrand at the draw's value, times the
draw's weight as a real. -/
@[trust_claim] theorem weightedIntegrand_eval {integrand : (context, ty) ⊢ ℝ}
    (integrandPure : Pure integrand) (pure : Pure (weightedIntegrand integrand))
    (draw : ty.denote base × NNReal) (input : Env base context) :
    (weightedIntegrand integrand).eval base pure (draw, input) =
      Dedekind.mul (integrand.eval base integrandPure (draw.1, input)) (NNReal.toReal draw.2) := by
  change Dedekind.mul ((integrand.subst valueSubstitution).eval base _ (draw, input)) _ = _
  congr 1
  exact Phrase.eval_subst base integrand valueSubstitution (draw.1, input) (draw, input)
    (by intro _ boundVar _; cases boundVar <;> rfl) integrandPure _

@[trust_claim] theorem drawnWeight_measurable (environment : FirstOrderContext context)
    (result : FirstOrder ty) :
    ValueMeasurable (FirstOrderContext.cons (.product result .nnreal) environment) .real
      drawnWeight (drawnWeight_pure result) :=
  ValueMeasurable.nnrealToReal
    (pure := by
      change Phrase.admitted _ = true
      simp [Phrase.admitted, Ty.total, result.total])
    (ValueMeasurable.snd (leftType := result)
      (ValueMeasurable.var (FirstOrderContext.cons (.product result .nnreal) environment) .head))

@[trust_claim] theorem weightedIntegrand_measurable {environment : FirstOrderContext context}
    {result : FirstOrder ty} {integrand : (context, ty) ⊢ ℝ}
    {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) .real integrand
      integrandPure) :
    ValueMeasurable (FirstOrderContext.cons (.product result .nnreal) environment) .real
      (weightedIntegrand integrand) (weightedIntegrand_pure environment result integrandPure) :=
  ValueMeasurable.realMul
    (ValueMeasurable.subst measurable valueSubstitution
      (valueSubstitution_pure environment result) fun boundVar => by
        cases boundVar with
        | head =>
            exact ValueMeasurable.fst (rightType := .nnreal) (ValueMeasurable.var
              (FirstOrderContext.cons (.product result .nnreal) environment) .head)
        | tail boundVar =>
            exact ValueMeasurable.var
              (FirstOrderContext.cons (.product result .nnreal) environment) (.tail boundVar))
    (drawnWeight_measurable environment result)

@[trust_claim] theorem importanceSelfNormalized_measurable (count : Nat)
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (measurable : ValueMeasurable (FirstOrderContext.cons result environment) .real integrand
      integrandPure) :
    ValueMeasurable
      (FirstOrderContext.cons (.tensor [count] (.product result .nnreal)) environment) .real
      (importanceSelfNormalized count integrand)
      (importanceSelfNormalized_pure count environment result integrandPure) :=
  ValueMeasurable.realDiv
    (monteCarloEstimate_measurable (environment := environment) (result := .product result .nnreal)
      count (integrandPure := weightedIntegrand_pure environment result integrandPure)
      (weightedIntegrand_measurable (environment := environment) (result := result) measurable))
    (monteCarloEstimate_measurable (environment := environment) (result := .product result .nnreal)
      count (integrandPure := drawnWeight_pure result) (drawnWeight_measurable environment result))

/-- The change of measure a properly weighted draw carries. An integrand
with a real integral under the normalized model has, read at the draw's value
and multiplied by its weight, the scored model's mass times that integral
under the weighted draw. -/
@[trust_claim] theorem weighted_hasRealIntegral {α β : Type} {source : Space α} {result : Space β}
    {scored normalized : Kernel source result}
    {weighted : Kernel source (Space.product result weightSpace)}
    (law : WeightedSampleLaw scored weighted) (mass : MassEvidence scored)
    (normalizedLaw : ∀ input,
      normalized input = Measure.normalize (scored input) (mass.normalizable input))
    {integrand : β → Carrier} {value : Carrier} (input : α)
    (integral : HasRealIntegral (normalized input) integrand value) :
    HasRealIntegral (weighted input)
      (fun draw => Dedekind.mul (integrand draw.1) (NNReal.toReal draw.2))
      (Dedekind.mul (NNReal.toReal (mass.mass input)) value) := by
  have scaled := smul_hasRealIntegral (normalized input) integrand (mass.mass input) integral
  rw [normalizedLaw input, ← mass.total input, Measure.smul_normalize, ← (law input).change]
    at scaled
  exact HasRealIntegral.of_withDensity (density := fun draw : β × NNReal => draw.2)
    (drawWeight_measurable result)
    (Problib.Inference.Derivative.Continuous.hasRealIntegral_of_map _ Prod.fst
      (draw_value_measurable result) scaled)

/-- Finite second moments of both importance readings about their
expectations under the weighted draw, at every parameter: the weighted
integrand about the mass times the target, and the weight about the mass. -/
@[trust_claim] structure ImportanceMoments {α : Type} {source : Space α}
    (weighted : Kernel source (Space.product result.space weightSpace))
    {integrand : (context, ty) ⊢ ℝ} (integrandPure : Pure integrand)
    (encode : α → Env base context) (mass : α → NNReal) (value : α → Carrier) : Prop where
  numerator : ∀ parameter,
    ∃ variance, HasRealIntegral (weighted parameter)
      (fun draw =>
        Dedekind.mul
          (Dedekind.sub
            (Dedekind.mul (integrand.eval base integrandPure (draw.1, encode parameter))
              (NNReal.toReal draw.2))
            (Dedekind.mul (NNReal.toReal (mass parameter)) (value parameter)))
          (Dedekind.sub
            (Dedekind.mul (integrand.eval base integrandPure (draw.1, encode parameter))
              (NNReal.toReal draw.2))
            (Dedekind.mul (NNReal.toReal (mass parameter)) (value parameter))))
      variance
  denominator : ∀ parameter,
    ∃ variance, HasRealIntegral (weighted parameter)
      (fun draw =>
        Dedekind.mul (Dedekind.sub (NNReal.toReal draw.2) (NNReal.toReal (mass parameter)))
          (Dedekind.sub (NNReal.toReal draw.2) (NNReal.toReal (mass parameter))))
      variance

/-- A nonzero nonnegative value is a nonzero real. -/
private theorem toReal_ne_zero {value : NNReal} (nonzero : value ≠ NNReal.zero) :
    NNReal.toReal value ≠ Dedekind.zero := fun vanished =>
  nonzero (NNReal.ext (vanished.trans NNReal.toReal_zero.symm))

/-- A product divided by its nonzero left factor is the right factor. -/
private theorem mul_div_left {factor value : Carrier} (nonzero : factor ≠ Dedekind.zero) :
    Dedekind.div (Dedekind.mul factor value) factor = value := by
  rw [Dedekind.mul_comm factor value, Dedekind.mul_div_assoc, Dedekind.div_eq_mul_inverse,
    Dedekind.mul_inverse_cancel nonzero, Dedekind.mul_one]

/-- A normalized model's kernel at an encoded parameter is the scored model's
kernel there, normalized at the certified mass, at any first-order
interpretations of the two programs. -/
@[trust_claim] theorem normalized_precomp_kernel {α : Type} {source : Space α}
    (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {scored : context ⊢ Measure ty}
    (model : HigherOrder.FirstOrderInterpretation environment result (.normalize scored))
    (scoredMeaning : HigherOrder.FirstOrderInterpretation environment result scored)
    (mass : MassEvidence (scoredMeaning.kernel.precomp encode measurable)) (parameter : α) :
    (model.kernel.precomp encode measurable) parameter =
      Measure.normalize ((scoredMeaning.kernel.precomp encode measurable) parameter)
        (mass.normalizable parameter) := by
  refine (Kernel.precomp_apply _ _ _ _).trans ?_
  refine (HigherOrder.FirstOrderInterpretation.kernel_normalize_apply model scoredMeaning
    (encode parameter)).trans ?_
  exact Measure.normalize_congr (Kernel.precomp_apply _ _ _ _).symm _ _

/-- A normalized source's kernel at every encoded parameter is the
normalization of the scored kernel there, at the certified mass. -/
@[trust_claim] theorem normalized_precomp {α : Type} {source : Space α} (encode : α → Env base context)
    (measurable : MeasurableMap source environment.space encode) {scored : context ⊢ Measure ty}
    (model : Interpretation environment result (.normalize scored))
    (scoredInterpretation : Interpretation environment result scored)
    (mass : MassEvidence (⟦scoredInterpretation⟧.precomp encode measurable)) (parameter : α) :
    (⟦model⟧.precomp encode measurable) parameter =
      Measure.normalize ((⟦scoredInterpretation⟧.precomp encode measurable) parameter)
        (mass.normalizable parameter) := by
  have same := HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation scoredInterpretation
  have law := normalized_precomp_kernel encode measurable (.ofInterpretation model)
    (.ofInterpretation scoredInterpretation) (same ▸ mass) parameter
  rw [HigherOrder.FirstOrderInterpretation.kernel_ofInterpretation model] at law
  exact law.trans (Measure.normalize_congr (by rw [same]) _ _)

/-- The self-normalized answer over any weighted sampler whose draw is
properly weighted for the scored law. At every count it returns `count + 1`
weighted draws and the ratio of the weighted integrand's mean to the weight's
mean, consistent in probability for the normalized model's expectation by
`self_normalized_converges`. The interpretations, the law and the moments only
prove the answer, and the exhibit is the sampler's Church code. -/
@[macro_inline, trust_claim] def selfNormalizedAnswer {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    {scored : context ⊢ Measure ty} {sampler : context ⊢ Prob (ty × ℝ≥0)}
    {integrand : (context, ty) ⊢ ℝ} {integrandPure : Pure integrand}
    (model : Interpretation environment result (.normalize scored))
    (scoredInterpretation : Interpretation environment result scored)
    (mass : MassEvidence (⟦scoredInterpretation⟧.precomp encode measurable))
    (samplerInterpretation : Interpretation environment (.product result .nnreal) sampler)
    (law : WeightedSampleLaw (⟦scoredInterpretation⟧.precomp encode measurable)
      (⟦samplerInterpretation⟧.precomp encode measurable))
    (evidence : ValueEvidence (FirstOrderContext.cons result environment) .real integrand)
    (expectation : ChurchExpectation model integrand integrandPure)
    (moments : ImportanceMoments (⟦samplerInterpretation⟧.precomp encode measurable)
      integrandPure encode mass.mass fun parameter => expectation.value (encode parameter)) :
    ChurchConsistentAnswer source environment result encode measurable
      (.normalize scored) (fun count => .tensor [count + 1] (.product result .nnreal))
      integrand integrandPure :=
  have normalizedLaw := normalized_precomp encode measurable model scoredInterpretation mass
  have consistent : ConsistentInProbability
      (fun count => ⟦drawsInterpretation (count + 1) samplerInterpretation⟧.precomp encode
        measurable)
      (fun count parameter table => (importanceSelfNormalized (count + 1) integrand).eval base
        (importanceSelfNormalized_pure (count + 1) environment result integrandPure)
        (table, encode parameter))
      (fun parameter => expectation.value (encode parameter)) := fun parameter => by
    have nonzero := toReal_ne_zero (mass.positive parameter)
    have numerator := weighted_hasRealIntegral law mass normalizedLaw parameter
      (expectation.integral (encode parameter))
    have denominator := weighted_hasRealIntegral law mass normalizedLaw parameter
      (integrand := fun _ => Dedekind.one)
      ⟨IntegralParts.const (model.probability (encode parameter)) Dedekind.one,
        IntegralParts.const_value _ _⟩
    rw [Dedekind.mul_one] at denominator
    obtain ⟨numeratorVariance, numeratorMoment⟩ := moments.numerator parameter
    obtain ⟨denominatorVariance, denominatorMoment⟩ := moments.denominator parameter
    have converges := self_normalized_converges samplerInterpretation
      (weightedIntegrand_pure environment result integrandPure) (drawnWeight_pure result)
      (encode parameter)
      (numerator.congr fun draw =>
        (weightedIntegrand_eval integrandPure _ draw (encode parameter)).symm)
      (numeratorMoment.congr fun draw => by
        rw [← weightedIntegrand_eval integrandPure
          (weightedIntegrand_pure environment result integrandPure) draw (encode parameter)]
        rfl)
      (denominator.congr fun draw => by
        rw [Dedekind.one_mul]
        rfl)
      (denominatorMoment.congr fun _ => rfl)
      nonzero
    rw [mul_div_left nonzero] at converges
    exact converges
  Answer.ofView (familyView source environment result encode measurable)
    (lawFamilyDenotation source environment result encode measurable model)
    (Answer.ofGuarantee
    (anchor := realIntegralRequest (churchRealScalarFamily environment encode)
      fun parameter sample => integrand.eval base integrandPure (sample, encode parameter))
    (interface := churchEstimatorSequence source environment
      (fun count => .tensor [count + 1] (.product result .nnreal)) encode measurable)
    (g := consistentInProbability)
    rfl
    (exact := fun parameter => expectation.value (encode parameter))
    (candidate := ⟨fun count => ⟦drawsInterpretation (count + 1) samplerInterpretation⟧.precomp
      encode
        measurable,
      fun count parameter table => (importanceSelfNormalized (count + 1) integrand).eval base
        (importanceSelfNormalized_pure (count + 1) environment result integrandPure)
        (table, encode parameter)⟩)
    (fun parameter => expectation.integral (encode parameter))
    consistent
    ⟨⟨fun count => monteCarloDraws (count + 1)
        sampler,
      fun count => ⟨importanceSelfNormalized (count + 1) integrand,
        ⟨importanceSelfNormalized_pure (count + 1) environment result integrandPure,
          importanceSelfNormalized_measurable (environment := environment) (result := result)
            (count + 1) evidence.measurable⟩⟩⟩,
      fun count => ⟨⟨drawsInterpretation (count + 1) samplerInterpretation, rfl⟩, fun _ _ => rfl⟩⟩)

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
      (.normalize scored) (fun count => .tensor [count + 1] (.product result .nnreal))
      integrand integrandPure) :=
  Refinement.dependent (Nonempty (Interpretation environment result (.normalize scored)))
    fun model =>
  Refinement.dependent (Nonempty (Interpretation environment result scored))
    fun scoredInterpretation =>
  Refinement.dependent (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    fun mass =>
  Refinement.dependent (Nonempty (Interpretation environment (.product result .nnreal) sampler))
    fun samplerInterpretation =>
  Refinement.dependent (WeightedSampleLaw (⟦chosen scoredInterpretation⟧.precomp encode measurable)
      (⟦chosen samplerInterpretation⟧.precomp encode measurable))
    fun law =>
  Refinement.dependent (ValueEvidence (FirstOrderContext.cons result environment) .real
      integrand) fun evidence =>
  Refinement.dependent (ChurchExpectation (chosen model) integrand integrandPure)
    fun expectation =>
  Refinement.dependent (ImportanceMoments (⟦chosen samplerInterpretation⟧.precomp encode measurable)
      integrandPure encode mass.mass fun parameter => expectation.value (encode parameter))
    fun moments =>
  Refinement.solved (selfNormalizedAnswer source environment result encode measurable
    (chosen model) (chosen scoredInterpretation) mass (chosen samplerInterpretation) law evidence
    expectation moments)

/-- `selfNormalizedImportance`, as a plan. Its premises are the importance
plan's, the integrand's measurability and its expectation under the normalized
model, and finite second moments of both readings under the weighted draw. It
is `selfNormalizedAnswer` at the importance sampler, whose law is
`importance_law`, with the same premise telescope as before. -/
@[trust_claim] def selfNormalizedImportancePlan {α : Type} (source : Space α)
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (encode : α → Env base context) (measurable : MeasurableMap source environment.space encode)
    (scored : context ⊢ Measure ty) (proposal : context ⊢ Prob ty)
    (integrand : (context, ty) ⊢ ℝ) (integrandPure : Pure integrand) :
    Refinement (ChurchConsistentAnswer source environment result encode measurable
      (.normalize scored) (fun count => .tensor [count + 1] (.product result .nnreal))
      integrand integrandPure) :=
  Refinement.dependent (Nonempty (Interpretation environment result (.normalize scored)))
    fun model =>
  Refinement.dependent (Nonempty (Interpretation environment result scored))
    fun scoredInterpretation =>
  Refinement.dependent (MassEvidence (⟦chosen scoredInterpretation⟧.precomp encode measurable))
    fun mass =>
  Refinement.dependent (Nonempty (Interpretation environment result proposal))
    fun proposalInterpretation =>
  Refinement.dependent
      (Kernel.RadonNikodymDerivative (⟦chosen scoredInterpretation⟧.precomp encode measurable)
        (⟦chosen proposalInterpretation⟧.precomp encode measurable))
    fun derivative =>
  Refinement.dependent
      (Realizer (churchDensityFamily environment result encode) derivative.density)
    fun implementation =>
  Refinement.dependent (ValueEvidence (FirstOrderContext.cons result environment) .real
      integrand) fun evidence =>
  Refinement.dependent (ChurchExpectation (chosen model) integrand integrandPure)
    fun expectation =>
  Refinement.dependent (ImportanceMoments (⟦(weightedInterpretation (chosen proposalInterpretation) implementation.exhibit)⟧.precomp encode measurable)
      integrandPure encode mass.mass fun parameter => expectation.value (encode parameter))
    fun moments =>
  Refinement.solved (selfNormalizedAnswer source environment result encode measurable
    (chosen model) (chosen scoredInterpretation) mass
    (weightedInterpretation (chosen proposalInterpretation) implementation.exhibit)
    (importance_law source environment result encode measurable
      (chosen scoredInterpretation) (chosen proposalInterpretation) derivative
      implementation.exhibit implementation.realization)
    evidence expectation moments)

end RePPL.Ag.Continuous
