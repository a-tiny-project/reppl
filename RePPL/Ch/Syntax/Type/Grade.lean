module

public import RePPL.Api
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Syntax.Type

/-- Whether a probabilistic program represents a normalized probability
distribution or an unnormalized weighted measure. A prior or forward simulator
that only draws random values has grade `prob` (total probability mass equal to
`1`), whereas a model that reweights runs against observed data using `score`
has grade `sfin` (an unnormalized s-finite measure whose total mass is the model
evidence, which can be zero, finite, or infinite).

Separating these two grades in the type lets RePPL tell immediately whether a
program can be sampled directly (`Prob τ`) or whether computing expectations and
posterior draws requires an inference algorithm (`Measure τ`).

**Obligations.** Grading classifies syntax statically. Semantic meaning and
safety theorems separately establish that a well-graded program denotes a law of
the indicated kind.

**Surface spelling.** Written in `ch def` return types as `Prob τ` (`.prob`)
and `Measure τ` (`.sfin`). -/
@[api programs]
inductive Grade where
  /-- Normalized probability computations whose total mass is `1`. -/
  | prob
  /-- Unnormalized s-finite measure computations, such as models conditioned
  with `score`, whose total mass may be zero, finite, or infinite. -/
  | sfin
  deriving DecidableEq, Repr

namespace Grade

/-- Combine the grades of two sequential steps in a probabilistic program: the
combined program stays a normalized probability distribution (`prob`) when both
steps are normalized, and becomes an unnormalized measure (`sfin`) as soon as
either step introduces likelihood weighting or another measure effect.

Formally, `join` is the lattice join on `Grade` with `prob ≤ sfin`, used as the
output grade of sequential composition (`Code.bind`).

**Obligations.** Both sequentially composed computations must have grade `.prob`
for their composite to remain normalized. Introducing any `score` elevates the
joined grade to `.sfin`.

**Surface spelling.** Applied implicitly by `do`-notation sequencing (`let x ← p`
followed by `q`) when elaborating `Prob` and `Measure` computations. -/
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
