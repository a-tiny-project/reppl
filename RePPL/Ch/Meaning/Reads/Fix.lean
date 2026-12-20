module

public import RePPL.Ch.Meaning.Reads
public import RePPL.Ch.Meaning.Fix.Law
meta import Trust.Claim

@[expose] public section

/-!
# Reading `fix`

A `fix` reads from its initial value's reading and its body's positive
reading on an invariant (`Fix.Law.FixReads`): the least law of the body's
operator (`Fix.Law.fixOperator`), at the initial point beside the environment
(`Reads.fix`). The invariant is the rule's choice, measurable over the region
and holding every initial point; the reading is the same at any invariant the
rule accepts (`Fix.Law.fix_get`).

With this rule every construct of the calculus has a reading rule, none with
a first-order premise.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Reads

open Probability Probability.QuasiBorel
open Fix.Law (FixReads fixOperator)

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}
  {region : Safe.Region context}

/-- Interpret `fix` by taking the least law of the body's operator on an
invariant. Evaluate that law at the initial value in the given environment. -/
@[trust_claim] theorem fix {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {initReading : Hom region.space (Space.Types.space state)}
    (initReads : Reads init region initReading)
    (invariant : Safe.Invariant state context) (measurable : invariant.MeasurableOver region)
    (root : ∀ point : region.space.Carrier, invariant (initReading point, point.val))
    (bodyReads : FixReads body invariant) :
    Reads (Syntax.Core.Phrase.fix init body) region
      (Hom.comp (SFinite.least (fixOperator body invariant bodyReads))
        (Hom.subtypeLift (Space.pair initReading region.inclusion) _ root)) := by
  have initSafe : Safe init region := initReads.safe
  obtain rfl : initReading = Safe.meaningOn init region initSafe :=
    (initReads.meaningOn_eq initSafe).symm
  have same := Safe.meaningOn_eq_get init region initSafe
  have held : ∀ point : region.space.Carrier,
      invariant ((Safe.denoteOn init region).get initSafe point, point.val) :=
    fun point => same ▸ root point
  have safe : Safe (Syntax.Core.Phrase.fix init body) region :=
    Fix.Law.fix_safe initSafe invariant measurable held bodyReads
  exact ⟨safe, fun point =>
    (Fix.Law.fix_get safe invariant initSafe held bodyReads point).trans
      (congrArg (SFinite.least (fixOperator body invariant bodyReads))
        (Subtype.ext (congrArg (fun reading => (reading point, point.val)) same.symm)))⟩

end RePPL.Ch.Meaning.Reads
