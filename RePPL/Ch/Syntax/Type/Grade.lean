module

public import RePPL.Api
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type

/-- The kind of measure a computation describes.

A forward simulator, such as a coin flip, has type `Prob 𝔹`. If we weight each
outcome by the likelihood of an observation using `score`, we obtain a model
of type `Measure 𝔹`. Its total mass is the evidence for that observation.

The grades `.prob` and `.sfin` record this distinction in the syntax. A
separate safety proof establishes that the program denotes a measure of the
specified kind. -/
@[api programs]
inductive Grade where
  /-- A probability distribution, with total mass one. -/
  | prob
  /-- An s-finite measure. Its total mass can be zero, finite and positive, or
  infinite. -/
  | sfin
  deriving DecidableEq, Repr

namespace Grade

/-- The grade of a sequence of computations. In a `do` block, `let x ← p`
followed by `q` has grade `.prob` if both computations have grade `.prob`.
Otherwise the grade is `.sfin`. This is the join in the order `prob ≤ sfin`.
-/
@[api programs, implicit_reducible] def join : Grade → Grade → Grade
  | .prob, right => right
  | .sfin, _ => .sfin

@[simp, trust_claim] theorem join_prob_prob : join .prob .prob = .prob := rfl

@[simp, trust_claim] theorem join_prob_sfin : join .prob .sfin = .sfin := rfl

@[simp, trust_claim] theorem join_sfin_prob : join .sfin .prob = .sfin := rfl

@[simp, trust_claim] theorem join_sfin_sfin : join .sfin .sfin = .sfin := rfl

@[trust_claim] theorem join_comm (left right : Grade) : join left right = join right left := by
  cases left <;> cases right <;> rfl

@[trust_claim] theorem join_assoc (first second third : Grade) :
    join (join first second) third = join first (join second third) := by
  cases first <;> cases second <;> cases third <;> rfl

@[trust_claim] theorem join_idempotent (grade : Grade) : join grade grade = grade := by
  cases grade <;> rfl

end Grade

end RePPL.Ch.Syntax.Type
