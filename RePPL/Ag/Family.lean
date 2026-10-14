import RePPL.Ag.Finite.Plan
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Requests implemented by one runtime function across a measure family.
The valid domain is part of the subject's parameter type. Realization describes
the total implementation function; satisfaction relates it to source measures
only on that domain. No neighborhood or joint regularity claim is implicit.
-/

set_option autoImplicit false

namespace RePPL.Ag

open Ch Problib.Probability

/-- A runtime scalar function computes a nonnegative integral throughout the
valid parameter domain. The delivered scalar is a term, and the request
compares the real it names with the real of the integral. -/
@[implicit_reducible] def integralFamilyRequest (parameter result : Ty)
    (valid : parameter.denote Finite.base → Prop)
    (integrand : { point // valid point } → result.denote Finite.base → Finite.NNTerm) :
    Request ({ point // valid point } → Finite.Table (result.denote Finite.base)) :=
  request (finiteFunctionInterface parameter .real) fun tables witness =>
    ∀ point, Finite.Term.denote (witness point.val) =
      ((tables point).integral (integrand point)).val.denote

/-- One compiled function answers an integral request for each admissible source.
The parameter restriction remains in both the subject and the request. -/
abbrev IntegralFamilyAnswer {grade : Grade} {result : Ty} (parameter : Ty)
    (valid : parameter.denote Finite.base → Prop)
    (sources : { point // valid point } → Code [] grade result)
    (integrand : { point // valid point } → result.denote Finite.base → Finite.NNTerm) :=
  Answer ((finiteMeasureSubject grade result).family { point // valid point })
    (integralFamilyRequest parameter result valid integrand) sources

/-- Package pointwise source evidence, a family integral law, and one reusable
Church function. The caller supplies every domain-dependent proof explicitly. -/
@[trust_claim] def finiteIntegralFamily {grade : Grade} {result : Ty} (parameter : Ty)
    (valid : parameter.denote Finite.base → Prop)
    (sources : { point // valid point } → Code [] grade result)
    (tables : { point // valid point } → Finite.Table (result.denote Finite.base))
    (evaluation : ∀ point, Finite.Out (sources point) () (tables point))
    (integrand : { point // valid point } → result.denote Finite.base → Finite.NNTerm)
    (witness : parameter.denote Finite.base → Finite.Term)
    (law : ∀ point,
      (witness point.val).denote = ((tables point).integral (integrand point)).val.denote)
    (realizer : Realizer (finiteFunctionInterface parameter (ty% ℝ)) witness) :
    IntegralFamilyAnswer parameter valid sources integrand where
  exhibit := realizer.exhibit
  ledger := .nil
  holds := ⟨tables, witness, evaluation, law, realizer.realization⟩

/-- The delivered runtime function computes the requested integral at every
valid parameter, against the table the term evaluator computes for that
parameter's source. -/
@[trust_claim] theorem IntegralFamilyAnswer.correct {grade : Grade} {result parameter : Ty}
    {valid : parameter.denote Finite.base → Prop}
    {sources : { point // valid point } → Code [] grade result}
    {integrand : { point // valid point } → result.denote Finite.base → Finite.NNTerm}
    (answer : IntegralFamilyAnswer parameter valid sources integrand)
    (point : { point // valid point })
    {table : Finite.Table (result.denote Finite.base)}
    (out : Finite.Out (sources point) () table) :
    Finite.Term.denote
        (answer.exhibit.val.eval Finite.base answer.exhibit.property () point.val) =
      (table.integral (integrand point)).val.denote := by
  rw [answer.realization point.val, answer.satisfaction point]
  have equal := (finiteMeasureSubject grade result).functional (answer.denotation point) out
  rw [equal]

end RePPL.Ag
