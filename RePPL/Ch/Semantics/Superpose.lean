import RePPL.Ch.Semantics.Interpretation
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

/-! # The laws of a countable superposition

`Meaning.superpose` sums the body over the inhabitants of a countable index.
This module states that sum in the forms a rewrite set can use: the general
unfolding at one input, the plain series at `.nat`, the two-branch sum at
`.bool`, and the bound that puts every single branch below the whole.

The `.bool` law is the continuous twin of the finite `table?_superpose_bool`,
which reads a boolean superposition as the table at `false` plus the table at
`true`. The two agree because the enumeration accepts `false` at zero and
`true` at one, which `Tests/Countable.lean` pins.
-/

namespace RePPL.Ch.Semantics
open Problib.Measure Problib.Real

/-! ### Two countable sums that collapse

A superposition over a finite index has finitely many nonzero terms. These two
lemmas collapse such a sum, and they are stated about `Measure.sum` rather than
about superpositions because nothing in them is about Church code.
-/

/-- A countable sum whose terms vanish away from two naturals is the sum of
those two. -/
private theorem sum_eq_pair {alpha : Type} {space : Space alpha}
    (measures : Nat → Measure space) (first second : Nat) (different : first ≠ second)
    (vanishing : ∀ other, other ≠ first → other ≠ second →
      measures other = Measure.zero space) :
    Measure.sum measures = Measure.add (measures first) (measures second) := by
  classical
  apply Measure.ext
  intro region measurable
  rw [Measure.sum_apply measures measurable,
    Measure.add_apply_measurable (measures first) (measures second) measurable]
  have split : ∀ position : Nat, measures position region =
      ENNReal.add (if position = first then measures first region else ENNReal.zero)
        (if position = second then measures second region else ENNReal.zero) := by
    intro position
    by_cases atFirst : position = first
    · subst atFirst
      rw [ite_eq_left rfl, ite_eq_right different, ENNReal.add_zero]
    · by_cases atSecond : position = second
      · subst atSecond
        rw [ite_eq_right atFirst, ite_eq_left rfl, ENNReal.zero_add]
      · rw [ite_eq_right atFirst, ite_eq_right atSecond, ENNReal.add_zero,
          vanishing position atFirst atSecond, Measure.zero_apply]
  rw [ENNReal.tsum_congr split, ENNReal.tsum_add,
    ENNReal.tsum_eq_of_at_most_one_nonzero _ first fun _ notFirst => ite_eq_right notFirst,
    ENNReal.tsum_eq_of_at_most_one_nonzero _ second fun _ notSecond => ite_eq_right notSecond,
    ite_eq_left rfl, ite_eq_left rfl]

namespace Meaning

/-! ### The superposition at one input -/

/-- The superposition sums the body over the inhabitants of the index. A
natural the enumeration refuses contributes the zero measure. -/
@[trust_claim] theorem superpose_apply {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    {result : FirstOrder ty}
    (body : Meaning (FirstOrderContext.cons countable.firstOrder environment) result .sfin)
    (input : Env base context) :
    (superpose environment countable body).kernel input =
      Measure.sum fun position =>
        match (Countable.enumeration base countable).decode position with
        | some value => body.kernel (value, input)
        | none => Measure.zero result.space :=
  superposeKernel_apply environment countable result body.kernel input

/-- A superposition over the naturals is the plain series over the body,
because the naturals enumerate themselves. -/
@[trust_claim] theorem superpose_nat {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (body : Meaning (FirstOrderContext.cons .nat environment) result .sfin)
    (input : Env base context) :
    (superpose environment .nat body).kernel input =
      Measure.sum fun value => body.kernel (value, input) :=
  superposeKernel_apply environment .nat result body.kernel input

/-- The mass of a superposition over the naturals is the series of the branch
masses. It is finite for no syntactic reason: the grade is `.sfin` and the
series may diverge. -/
@[trust_claim] theorem superpose_nat_mass {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (body : Meaning (FirstOrderContext.cons .nat environment) result .sfin)
    (input : Env base context) {region : Set (ty.denote base)}
    (measurable : result.space.Measurable region) :
    (superpose environment .nat body).kernel input region =
      ENNReal.tsum fun value => body.kernel (value, input) region := by
  rw [superpose_nat environment body input,
    Measure.sum_apply (fun value => body.kernel (value, input)) measurable]

/-- A superposition over the booleans is the two-branch sum, which is the
continuous twin of the finite `table?_superpose_bool`. -/
@[trust_claim] theorem superpose_bool {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    (body : Meaning (FirstOrderContext.cons .bool environment) result .sfin)
    (input : Env base context) :
    (superpose environment .bool body).kernel input =
      Measure.add (body.kernel (false, input)) (body.kernel (true, input)) := by
  rw [superpose_apply environment .bool body input]
  refine sum_eq_pair _ 0 1 (by decide) ?_
  intro other notZero notOne
  match other with
  | 0 => exact absurd rfl notZero
  | 1 => exact absurd rfl notOne
  | _ + 2 => rfl

/-- Every branch sits below the whole superposition. This is where the
enumeration's covering direction is spent: the branch at an index value is the
term the sum takes at that value's own code. -/
@[trust_claim] theorem le_superpose {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    {result : FirstOrder ty}
    (body : Meaning (FirstOrderContext.cons countable.firstOrder environment) result .sfin)
    (value : index.denote base) (input : Env base context) (region : Set (ty.denote base)) :
    ENNReal.le (body.kernel (value, input) region)
      ((superpose environment countable body).kernel input region) := by
  rw [superpose_apply environment countable body input]
  have bounded := Measure.le_sum
    (fun position =>
      match (Countable.enumeration base countable).decode position with
      | some named => body.kernel (named, input)
      | none => Measure.zero result.space)
    ((Countable.enumeration base countable).encode value) region
  simp only [(Countable.enumeration base countable).decode_encode value] at bounded
  exact bounded

end Meaning

namespace Interpretation

/-! ### The same laws on a source interpretation

A rewrite set works on the kernel an interpretation denotes. These restate the
three superposition laws there, so a proof that reaches `superpose` in a
program never has to open the meaning.
-/

/-- The interpretation of a superposition sums the body's interpretation over
the index. -/
@[trust_claim] theorem superpose_apply {context : Ctx} {index ty : Ty}
    (environment : FirstOrderContext context) (countable : Countable index)
    {result : FirstOrder ty} {body : (context, index) ⊢ Measure ty}
    (inner : Interpretation (FirstOrderContext.cons countable.firstOrder environment)
      result body) (input : Env base context) :
    (superpose environment countable inner).meaning.kernel input =
      Measure.sum fun position =>
        match (Countable.enumeration base countable).decode position with
        | some value => inner.meaning.kernel (value, input)
        | none => Measure.zero result.space :=
  Meaning.superpose_apply environment countable inner.meaning input

/-- A superposition over the naturals interprets as the plain series. -/
@[trust_claim] theorem superpose_nat_apply {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {body : (context, ℕ) ⊢ Measure ty}
    (inner : Interpretation (FirstOrderContext.cons .nat environment) result body)
    (input : Env base context) :
    (superpose environment .nat inner).meaning.kernel input =
      Measure.sum fun value => inner.meaning.kernel (value, input) :=
  Meaning.superpose_nat environment inner.meaning input

/-- A superposition over the booleans interprets as the two-branch sum. -/
@[trust_claim] theorem superpose_bool_apply {context : Ctx} {ty : Ty}
    (environment : FirstOrderContext context) {result : FirstOrder ty}
    {body : (context, 𝔹) ⊢ Measure ty}
    (inner : Interpretation (FirstOrderContext.cons .bool environment) result body)
    (input : Env base context) :
    (superpose environment .bool inner).meaning.kernel input =
      Measure.add (inner.meaning.kernel (false, input)) (inner.meaning.kernel (true, input)) :=
  Meaning.superpose_bool environment inner.meaning input

end Interpretation

end RePPL.Ch.Semantics
