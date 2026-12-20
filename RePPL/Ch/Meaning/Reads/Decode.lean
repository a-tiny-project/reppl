module

public import RePPL.Ch.Meaning.Reads.Apply
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.Space.Relation.List
meta import Trust.Claim

@[expose] public section

/-!
# A list value's raw evaluation, from its reading

A list value read everywhere evaluates, at a raw environment, to the list
its reading decodes to there, each element carried to its first-order
carrier (`Reads.decode_eval`). A proof about a list program's raw value then
works on the decoded reading, where the list rules of `Reads` speak.

At any element type and context, a list value's decoded reading relates to
its decoded raw evaluation element by element, at every raw environment
related to the point's (`Reads.decode_related`): the two lists have one
length and related elements, with nothing first order asked.

It is apart from `Reads.Apply` because it reads the raw list through the
fold kernel's module, which the pointwise lemmas do not need.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel
open Safe

/-- A list value read everywhere evaluates to its decoded reading, carried
elementwise. -/
@[trust_claim] theorem Reads.decode_eval {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    {value : Syntax.Core.Phrase context (.val (.list element))}
    {reading : Hom (Region.space (Measure.Set.univ : Region context))
      (Space.Types.space (.list element))}
    (reads : Reads value Measure.Set.univ reading)
    (environment : Carrier.Space.FirstOrderContext context) (item : Syntax.FirstOrder element)
    (pure : Syntax.Core.Pure value) (raw : Syntax.Core.Env Carrier.Base.base context) :
    Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
        (value.eval Carrier.Base.base pure raw) =
      (FirstOrder.List.decode
        (reading (Region.everywhere context
          (FirstOrder.Values.ofAtomicEnvironmentHom environment raw)))).map
        (Space.Comparison.toAtomic item) := by
  rw [← reads.eval_everywhere environment (.list item) pure raw]
  exact Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode item _

/-- A list value's decoded reading relates, element by element, to its decoded
raw evaluation at every raw environment related to the point's. -/
@[trust_claim] theorem Reads.decode_related {context : Syntax.Core.Ctx}
    {element : Syntax.Type.Ty} {value : Syntax.Core.Phrase context (.val (.list element))}
    {region : Region context} {reading : Hom region.space (Space.Types.space (.list element))}
    (reads : Reads value region reading) (pure : Syntax.Core.Pure value)
    (point : region.space.Carrier) (raw : Syntax.Core.Env Carrier.Base.base context)
    (related : Space.Relation.EnvironmentsRelated context point.val raw) :
    Probability.Relation.ListLift (Space.Relation.Related element)
      (FirstOrder.List.decode (reading point))
      (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
        (value.eval Carrier.Base.base pure raw)) :=
  Space.Relation.related_list _ _ (reads.related pure point raw related)

end RePPL.Ch.Meaning
