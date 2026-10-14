import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch

/-- The two measure-computation grades of lambda-Ch. -/
inductive Grade where
  | prob
  | sfin
  deriving DecidableEq, Repr

namespace Grade

/-- Grade composition is the join from the paper's two-element semilattice.
It inspects only its left grade, so `join .prob grade` reduces to `grade`. -/
@[implicit_reducible] def join : Grade → Grade → Grade
  | .prob, right => right
  | .sfin, _ => .sfin

@[simp, trust_claim] theorem join_prob_prob : join .prob .prob = .prob :=
  rfl

@[simp, trust_claim] theorem join_prob_sfin : join .prob .sfin = .sfin :=
  rfl

@[simp, trust_claim] theorem join_sfin_prob : join .sfin .prob = .sfin :=
  rfl

@[simp, trust_claim] theorem join_sfin_sfin : join .sfin .sfin = .sfin :=
  rfl

@[trust_claim] theorem join_comm (left right : Grade) : join left right = join right left := by
  cases left <;> cases right <;> rfl

@[trust_claim] theorem join_assoc (first second third : Grade) :
    join (join first second) third = join first (join second third) := by
  cases first <;> cases second <;> cases third <;> rfl

@[trust_claim] theorem join_idempotent (grade : Grade) : join grade grade = grade := by
  cases grade <;> rfl

end Grade

end RePPL.Ch
