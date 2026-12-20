module

import RePPL.Inference.Memo.Eager
public import RePPL.Inference.Memo.Reads
public import RePPL.Inference.Exact.Plan
public import RePPL.Ch.Meaning.Space.Keys
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Deliveries of memo programs

A program that allocates a memo table and reads it only at keys it holds is
delivered by `Deliverable.ofMemReads`, which reuses the source body's law,
including a loop, and builds only the abstracted continuation. Its kernel
equation reads the laws directly. Other memo programs are delivered through
their store-passing compilation (`Deliverable.ofMemCompiled`).

At concrete first-order entry types the carrier argument is synthesized by
`first_order`; a polymorphic caller may supply its carrier explicitly.
-/

namespace RePPL.Inference.Continuous
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Inference.Memo RePPL.Inference.Memo.Reads RePPL.Inference.Memo.Keys RePPL.Inference.Memo.Plan

variable {outer : Ctx} {key result : Ty} {grade : Grade} {ty : Ty}

/-- Deliver held-key reads by reusing the source body's law, including a
loop, and reconstructing only the abstracted continuation. -/
@[trust_claim] noncomputable def _root_.RePPL.Inference.Exact.Plan.Deliverable.ofMemReads
    {environment : FirstOrderContext outer} {resultType : FirstOrder ty} {keyType : Key key}
    {body : Code (key :: outer) .prob result}
    {continuation : Code (Ty.arrow key result :: outer) grade ty} (plan : ReadPlan continuation)
    (built : buildable plan.abstracted = true)
    (source : FirstOrderInterpretation environment resultType
      (.bind (.mem keyType body) continuation))
    (valueType : FirstOrder result := by first | assumption | first_order) :
    Exact.Plan.Deliverable environment resultType (Grade.join .prob grade) source.kernel :=
  ⟨plan.rewrite keyType valueType.total body,
    memReads_interpret plan keyType built valueType source,
    memReads_sound plan keyType built valueType source _⟩

end RePPL.Inference.Continuous
