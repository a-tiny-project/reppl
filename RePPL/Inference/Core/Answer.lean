module

public import RePPL.Api
public import RePPL.Inference.Core.Request
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Core.Answer

universe u

/-- Describe how to interpret a source as a mathematical object of type `X`.

For example, take the sources to be probabilistic programs and relate each
program to the measure it denotes. A program may have no meaning in the chosen
semantics. When it has one, `functional` ensures that the meaning is unique.
-/
@[api extending]
structure Subject (X : Type u) where
  /-- The type of source that an inference rule can inspect. -/
  Source : Type u
  /-- The relation between a source and its meaning. -/
  denotes : Source → X → Prop
  /-- Any two meanings of the same source are equal. -/
  functional : ∀ {source : Source} {left right : X},
    denotes source left → denotes source right → left = right

/-- Interpret a family of sources pointwise. For each parameter, the
corresponding source must denote the corresponding target. Uniqueness follows
by function extensionality. -/
@[api extending, trust_claim] def Subject.family {X : Type u} (subject : Subject X) (Parameters : Type u) :
    Subject (Parameters → X) where
  Source := Parameters → subject.Source
  denotes sources targets :=
    ∀ parameter : Parameters, subject.denotes (sources parameter) (targets parameter)
  functional left right := funext fun parameter =>
    subject.functional (left parameter) (right parameter)

/-- Interpret a pair of sources component by component. Each source must
denote its corresponding component of the target pair. -/
@[api extending, trust_claim] def Subject.product {X Y : Type u} (left : Subject X) (right : Subject Y) :
    Subject (X × Y) where
  Source := left.Source × right.Source
  denotes sources targets := left.denotes sources.1 targets.1 ∧ right.denotes sources.2 targets.2
  functional first second := Prod.ext (left.functional first.1 second.1)
    (right.functional first.2 second.2)

/-- The type of source expressions for the subject `S`. -/
@[api extending]
abbrev Src {X : Type u} (S : Subject X) : Type u := S.Source

/-- `Sem S source target` states that `source` denotes `target` according to
`S`. -/
@[api extending]
abbrev Sem {X : Type u} (S : Subject X) : Src S → X → Prop := S.denotes

/-- An answer at a given mathematical target. Use `CoreAnswer` when the
problem is already stated in terms of that target. An `Answer` also relates
the target to the source program. -/
@[api answers]
structure CoreAnswer {X : Type u} (r : Request X) (target : X) where
  /-- The result available at runtime. -/
  exhibit : Request.RequestExh r
  /-- The same witness satisfies the request at the target and is realized by
  the exhibit. -/
  holds : ∃ witness, Request.Sat r target witness ∧ Request.Realizes (Request.Iface r) exhibit witness

/-- A solution to the request `r` about `source`.

For example, an answer to a sampling request gives us a program we can run.
Its proof relates three objects. The source model denotes a target measure
(`denotation`), a probability law satisfies the request for that measure
(`satisfaction`), and the returned sampler has that law (`realization`).

Only the returned program or value, `answer.exhibit`, is needed at runtime.
The target and witness occur under existential quantifiers in `answer.holds`.
We can refer to them in proofs by `answer.target` and `answer.witness`. -/
@[api answers]
structure _root_.RePPL.Inference.Core.Answer {X : Type u} (S : Subject X) (r : Request X) (source : Src S) where
  /-- The program or value returned by the answer, with the type specified by
  `r`. -/
  exhibit : Request.RequestExh r
  /-- Proof that the source denotes a target, that a witness satisfies the
  request at that target, and that the exhibit realizes the same witness. -/
  holds : ∃ target witness, Sem S source target ∧ Request.Sat r target witness ∧
    Request.Realizes (Request.Iface r) exhibit witness

namespace Answer

variable {X : Type u} {S : Subject X} {r : Request X} {source : Src S}

/-- The meaning of the source, chosen from `answer.holds` for use in proofs.
By `S.functional` it equals any other denotation of the same source. -/
@[api answers]
noncomputable def _root_.RePPL.Inference.Core.Answer.target (answer : Answer S r source) : X :=
  Classical.choose answer.holds

/-- The mathematical solution that the exhibit implements, chosen from
`answer.holds`. For example, for a sampler this can be the kernel describing
its draws. Use `answer.satisfaction` and `answer.realization` to reason about
this witness. -/
@[api answers]
noncomputable def _root_.RePPL.Inference.Core.Answer.witness (answer : Answer S r source) :
    Request.Wit r :=
  Classical.choose (Classical.choose_spec answer.holds)

/-- Proof that the model `source` denotes `answer.target` under `S`. -/
@[api answers, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.denotation (answer : Answer S r source) :
    Sem S source answer.target :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).1

/-- Proof that `answer.witness` satisfies the mathematical specification of
`r` at `answer.target`. -/
@[api answers, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.satisfaction (answer : Answer S r source) :
    Request.Sat r answer.target answer.witness :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).2.1

/-- Proof that `answer.exhibit` implements `answer.witness` according to the
request's delivery interface. -/
@[api answers, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.realization (answer : Answer S r source) :
    Request.Realizes (Request.Iface r) answer.exhibit answer.witness :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).2.2

/-- Identify `answer.target` with a known denotation of the source. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.target_of (answer : Answer S r source)
    {target : X} (denotes : Sem S source target) : answer.target = target :=
  S.functional answer.denotation denotes

/-- View an answer as a solution at the fixed target `answer.target`,
retaining its exhibit and the proofs of satisfaction and realization. -/
@[api answers]
def _root_.RePPL.Inference.Core.Answer.toCore (answer : Answer S r source) :
    CoreAnswer r answer.target where
  exhibit := answer.exhibit
  holds := ⟨answer.witness, answer.satisfaction, answer.realization⟩

/-- Replace the exhibit by an equal one. For example, a template can return a
particular expression and prove it equal to the program constructed by the
original answer. The compiler erases the reference to that answer along with
the equality proof. -/
@[macro_inline] def _root_.RePPL.Inference.Core.Answer.reexhibit (answer : Answer S r source)
    (exhibit : Request.RequestExh r) (sameExhibit : answer.exhibit = exhibit) : Answer S r source :=
  ⟨exhibit, sameExhibit ▸ answer.holds⟩

/-- The executable part of the answer. `answer.impl` is definitionally equal
to `answer.exhibit`, the result extracted by `#deliver`. -/
@[api answers]
abbrev _root_.RePPL.Inference.Core.Answer.impl (answer : Answer S r source) : Request.RequestExh r :=
  answer.exhibit

/-- Two answers about the same source have equal targets, even if they answer
different requests. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.target_eq {r₁ r₂ : Request X}
    (left : Answer S r₁ source) (right : Answer S r₂ source) : left.target = right.target :=
  S.functional left.denotation right.denotation

/-- Reuse an answer about a transformed source to answer a request about the
original source. Prove that `source` denotes `target` and that `sourceMap`
implements `view` on meanings. The resulting answer satisfies the request
pulled back along `view` and returns the same exhibit. -/
@[api extending, macro_inline, trust_claim] def _root_.RePPL.Inference.Core.Answer.pullback {Y : Type u} {T : Subject Y}
    {request : Request Y} (view : X → Y) (sourceMap : Src S → Src T)
    (preserves : ∀ target, Sem S source target → Sem T (sourceMap source) (view target))
    {target : X} (denotation : Sem S source target) (answer : Answer T request (sourceMap source)) :
    Answer S (request.pullback view) source where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨oldTarget, witness, oldDenotation, satisfied, realized⟩ := answer.holds
    have same := T.functional oldDenotation (preserves target denotation)
    have satisfiedView : Request.Sat request (view target) witness := same ▸ satisfied
    exact ⟨target, witness, denotation, satisfiedView, realized⟩

@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.pullback_exhibit {Y : Type u} {T : Subject Y}
    {request : Request Y} (view : X → Y) (sourceMap : Src S → Src T)
    (preserves : ∀ target, Sem S source target → Sem T (sourceMap source) (view target))
    {target : X} (denotation : Sem S source target) (answer : Answer T request (sourceMap source)) :
    (answer.pullback view sourceMap preserves denotation).exhibit = answer.exhibit :=
  rfl

end Answer

/-- Treat the mathematical target itself as the source. The denotation
relation is equality. -/
@[api extending, implicit_reducible] def identitySubject (X : Type) : Subject X where
  Source := X
  denotes source target := source = target
  functional left right := left.symm.trans right

/-- Use an answer about `target` when the source denotes a meaning whose image
under `view` is `target`. The resulting answer keeps the exhibit and pulls the
request back along `view`. -/
@[macro_inline, trust_claim] def ofView {X Y : Type} {S : Subject X} {source : Src S}
    {request : Request Y} (view : X → Y) {target : Y}
    (denotation : ∃ meaning, Sem S source meaning ∧ view meaning = target)
    (answer : Answer (identitySubject Y) request target) :
    Answer S (request.pullback view) source where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨meaning, denotes, viewed⟩ := denotation
    obtain ⟨answered, witness, same, satisfied, realized⟩ := answer.holds
    refine ⟨meaning, witness, denotes, ?_, realized⟩
    change Request.Sat request (view meaning) witness
    rw [viewed]
    exact (show target = answered from same) ▸ satisfied

@[trust_claim] theorem ofView_exhibit {X Y : Type} {S : Subject X} {source : Src S}
    {request : Request Y} (view : X → Y) {target : Y}
    (denotation : ∃ meaning, Sem S source meaning ∧ view meaning = target)
    (answer : Answer (identitySubject Y) request target) :
    (Answer.ofView view denotation answer).exhibit = answer.exhibit :=
  rfl

/-- Transport an answer across an equality of source terms, keeping its
exhibit. -/
@[macro_inline] def retarget {X : Type} {S : Subject X} {r : Request X}
    {first second : Src S} (same : first = second) (answer : Answer S r first) :
    Answer S r second where
  exhibit := answer.exhibit
  holds := same ▸ answer.holds

end RePPL.Inference.Core.Answer
