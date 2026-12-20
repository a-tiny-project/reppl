module

public import RePPL.Inference.Core.Guarantee
meta import Trust.Claim

@[expose] public section

/-! # An exhibit's agreement with a request

An algorithm's premise takes a whole answer: an exhibit and the proof that it
answers. A released algorithm's component is an exhibit without that proof.
`Answers S r source exhibit` states what the proof shows: the source denotes
some target, at which some witness satisfies the request and is realized by
the exhibit. An answer proves it of its own exhibit (`Answer.answers`) and of
every exhibit equal to it (`Answer.answers_of_eq`), and an exhibit with a proof
of it is an answer (`Answer.ofAgreement`).

`apply_rule` fills an answer premise with a component this way and leaves the
agreement as the premise's goal. Each request's agreement route, an iff
registered with `@[algorithm]`, states that goal in source terms. -/

namespace RePPL.Inference.Core.Agreement

universe u

/-- That `exhibit` answers `r` about `source`: the source denotes some target,
at which some witness satisfies the request and is realized by the exhibit. It
is `Answer.holds` at that exhibit. -/
@[trust_claim] def Answers {X : Type u} (S : Answer.Subject X) (r : Request X)
    (source : Answer.Src S) (exhibit : Request.RequestExh r) : Prop :=
  ∃ target witness,
    Answer.Sem S source target ∧
      Request.Sat r target witness ∧
      Request.Realizes (Request.Iface r) exhibit witness

/-- That the source denotes some target. `Answers` asks for it first, so its
negation also holds of a source that denotes nothing, whatever the exhibit. A
negation says the exhibit is wrong only beside a proof of this. -/
@[trust_claim] def Denotes {X : Type u} (S : Answer.Subject X) (source : Answer.Src S) : Prop :=
  ∃ target, Answer.Sem S source target

/-- An exhibit that answers has a source that denotes. -/
theorem Answers.denotes {X : Type u} {S : Answer.Subject X} {r : Request X} {source : Answer.Src S}
    {exhibit : Request.RequestExh r} (answers : Answers S r source exhibit) : Denotes S source :=
  let ⟨target, _, denotes, _, _⟩ := answers
  ⟨target, denotes⟩

@[trust_claim] theorem Answers.iff_of_denotation {X : Type u} {S : Answer.Subject X} {r : Request X}
    {source : Answer.Src S} {target : X} {exhibit : Request.RequestExh r}
    (denotation : Answer.Sem S source target) :
    Answers S r source exhibit ↔
      ∃ witness,
        Request.Sat r target witness ∧ Request.Realizes (Request.Iface r) exhibit witness := by
  constructor
  · rintro ⟨other, witness, denotes, satisfied, realized⟩
    have same := S.functional denotes denotation
    exact ⟨witness, same ▸ satisfied, realized⟩
  · rintro ⟨witness, satisfied, realized⟩
    exact ⟨target, witness, denotation, satisfied, realized⟩

@[trust_claim] theorem Answers.pullback_iff {X Y : Type u} {S : Answer.Subject X} {r : Request Y}
    {source : Answer.Src S} {target : X} (view : X → Y) {exhibit : Request.RequestExh r}
    (denotation : Answer.Sem S source target) :
    Answers S (r.pullback view) source exhibit ↔
      ∃ witness,
        Request.Sat r (view target) witness ∧ Request.Realizes (Request.Iface r) exhibit witness :=
  Answers.iff_of_denotation denotation

@[trust_claim] theorem Answers.qualify_iff {X C : Type u} {S : Answer.Subject X}
    {anchor : Request X} {interface : Request.Interface C}
    {guarantee : Guarantee (Request.Wit anchor) C} {source : Answer.Src S} {target : X}
    {exhibit : Request.Exh interface} (denotation : Answer.Sem S source target) :
    Answers S (Guarantee.qualify anchor interface guarantee) source exhibit ↔
      ∃ exact candidate,
        Request.Sat anchor target exact ∧
          guarantee exact candidate ∧
          Request.Realizes interface exhibit candidate := by
  rw [Answers.iff_of_denotation denotation]
  exact ⟨fun ⟨candidate, ⟨exact, satisfied, guaranteed⟩, realized⟩ =>
      ⟨exact, candidate, satisfied, guaranteed, realized⟩,
    fun ⟨exact, candidate, satisfied, guaranteed, realized⟩ =>
      ⟨candidate, ⟨exact, satisfied, guaranteed⟩, realized⟩⟩

namespace Answer

variable {X : Type u} {S : Answer.Subject X} {r : Request X} {source : Answer.Src S}

/-- An answer's exhibit answers its request. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.answers (answer : Answer S r source) :
    Answers S r source answer.exhibit :=
  answer.holds

/-- An exhibit equal to an answer's own answers the answer's request: a
supplied component shown to be a producer's exhibit. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.answers_of_eq (answer : Answer S r source)
    {exhibit : Request.RequestExh r} (same : answer.exhibit = exhibit) :
    Answers S r source exhibit :=
  same ▸ answer.answers

/-- An exhibit that answers is an answer. -/
@[macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.ofAgreement
    (exhibit : Request.RequestExh r) (agreement : Answers S r source exhibit) : Answer S r source :=
  ⟨exhibit, agreement⟩

end Answer

end RePPL.Inference.Core.Agreement
