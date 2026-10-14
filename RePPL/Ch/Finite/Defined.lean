import RePPL.Ch.Finite.Phrase
import RePPL.Ch.Finite.Same
import Trust.Claim

/-! # Factorizations and proof-relevant denotations

The term evaluator's output for a program at an environment, kept with a
factorization through some carrier: a joint table `J` over a type `T` and a
readout `r`, whose pushforward is the output. Two tables are compared by
`Table.Same`, row by row at the reals their weights denote. `Den` is the
proof-relevant denotation `Σ table, Eval code environment table`, `Def_γ` its
inhabitation, and `defined_iff_out` states that a program is defined exactly
where the evaluator answers it.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

/-- Pushing a table forward along the identity lists the same rows. -/
theorem Table.map_id_same {α : Type} (table : Table α) :
    (table.map fun value => value).Same table := by
  refine ⟨?_, ?_⟩ <;> simp only [Table.map, List.map_map, Function.comp_def]

/-- Constructor-selected factorization evidence for one source output. -/
structure Joint {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context)
    (T : Type) (J : Table T) (r : T → result.denote base) where
  μ : Table (result.denote base)
  source : Out code environment μ
  adequate : (J.map r).Same μ

/-- The evaluation record retains `T`, `J`, `r`, joint evidence, and the output
pushforward equation. -/
structure Eval {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context)
    (μ : Table (result.denote base)) where
  T : Type
  J : Table T
  r : T → result.denote base
  joint : Joint code environment T J r
  pushforward : (J.map r).Same μ
  source : Out code environment μ

namespace Eval

/-- Every finite output has a canonical output-space factorization. -/
def ofOut {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {μ : Table (result.denote base)} (out : Out code environment μ) :
    Eval code environment μ where
  T := result.denote base
  J := μ
  r := fun value => value
  joint :=
    { μ := μ
      source := out
      adequate := Table.map_id_same μ }
  pushforward := Table.map_id_same μ
  source := out

/-- The finite equation `μ = r_*J`: the output and the pushforward of the joint
table list the same rows at weights that denote the same reals. -/
@[trust_claim] theorem output_eq_pushforward {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {μ : Table (result.denote base)} (evaluation : Eval code environment μ) :
    μ.Same (evaluation.J.map evaluation.r) :=
  evaluation.pushforward.symm

@[trust_claim] theorem functional {context : Ctx} {grade : Grade} {result : Ty}
    {code : Code context grade result} {environment : Env base context}
    {left right : Table (result.denote base)}
    (leftEval : Eval code environment left)
    (rightEval : Eval code environment right) : left = right :=
  Out.functional leftEval.source rightEval.source

end Eval

/-- Proof-relevant denotation data `Σ μ, Eval c γ μ`. -/
abbrev Den {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context) : Type 1 :=
  Σ μ : Table (result.denote base), Eval code environment μ

/-- Definedness at an environment is propositional inhabitation of `Den`. -/
def Def_γ {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context) : Prop :=
  Nonempty (Den code environment)

@[trust_claim] theorem defined_iff_out {context : Ctx} {grade : Grade} {result : Ty}
    (code : Code context grade result) (environment : Env base context) :
    Def_γ code environment ↔ ∃ μ : Table (result.denote base), Out code environment μ := by
  constructor
  · intro defined
    rcases defined with ⟨⟨μ, evaluation⟩⟩
    exact ⟨μ, evaluation.source⟩
  · rintro ⟨μ, out⟩
    exact ⟨⟨μ, Eval.ofOut out⟩⟩

end RePPL.Ch.Finite
