module
meta import Trust.Claim

public import RePPL.Inference.Core.Answer

@[expose] public section

namespace RePPL.Inference.Core.Answer

universe u

variable {X : Type u} {S : Subject X} {r : Request X} {source : Src S}

@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.ofDenotation
    {T : Subject X} {other : Src T}
    (preserves : ∀ target, Sem S source target → Sem T other target)
    (answer : Answer S r source) : Answer T r other where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨target, witness, denotes, satisfied, realized⟩ := answer.holds
    exact ⟨target, witness, preserves target denotes, satisfied, realized⟩

@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.ofDenotation_exhibit
    {T : Subject X} {other : Src T}
    (preserves : ∀ target, Sem S source target → Sem T other target)
    (answer : Answer S r source) :
    (answer.ofDenotation preserves).exhibit = answer.exhibit := rfl

end RePPL.Inference.Core.Answer
