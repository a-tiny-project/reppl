import RePPL.Ag.Ledger
import RePPL.Ag.Request
import Trust.Claim

namespace RePPL.Ag

universe u

/-- A semantic subject relates inspectable sources to a functional semantic
carrier. That a source denotes a target is a proposition. -/
structure Subject (X : Type u) where
  Source : Type u
  denotes : Source → X → Prop
  functional : ∀ {source : Source} {left right : X},
    denotes source left → denotes source right → left = right

/-- A pointwise family retains the source and denotation at every parameter.
This construction asserts no continuity, differentiation, or joint measurability. -/
@[trust_claim] def Subject.family {X : Type u} (subject : Subject X) (Parameters : Type u) :
    Subject (Parameters → X) where
  Source := Parameters → subject.Source
  denotes sources targets := ∀ parameter : Parameters,
    subject.denotes (sources parameter) (targets parameter)
  functional left right := funext fun parameter => subject.functional (left parameter) (right parameter)

/-- A pair of subjects: a pair of sources denotes the pair of their targets.
It pairs two meanings and relates them in no other way. -/
@[trust_claim] def Subject.product {X Y : Type u} (left : Subject X) (right : Subject Y) :
    Subject (X × Y) where
  Source := left.Source × right.Source
  denotes sources targets :=
    left.denotes sources.1 targets.1 ∧ right.denotes sources.2 targets.2
  functional first second :=
    Prod.ext (left.functional first.1 second.1) (right.functional first.2 second.2)

/-- Inspectable source carrier of a semantic subject. -/
abbrev Src {X : Type u} (S : Subject X) : Type u :=
  S.Source

/-- Semantic graph of a subject. -/
abbrev Sem {X : Type u} (S : Subject X) : Src S → X → Prop :=
  S.denotes

/-- The request portion of an answer to a semantic target, with the ledger of
premises its construction consumed. Its data is what runtime reads: the
exhibit and the ledger. Some witness satisfies the request at the target and
is realized by the exhibit. -/
structure CoreAnswer {X : Type u} (r : Request X) (target : X) where
  exhibit : RequestExh r
  ledger : Ledger
  holds : ∃ witness, Sat r target witness ∧ Realizes (Iface r) exhibit witness

/-- A completed answer indexed by its semantic subject, request, and exact
source. Its data is the exhibit and the ledger. The source denotes some target,
at which some witness satisfies the request and is realized by the exhibit;
`target` and `witness` name them. -/
structure Answer {X : Type u} (S : Subject X) (r : Request X) (source : Src S) where
  exhibit : RequestExh r
  ledger : Ledger
  holds : ∃ target witness, Sem S source target ∧ Sat r target witness ∧
    Realizes (Iface r) exhibit witness

namespace Answer

variable {X : Type u} {S : Subject X} {r : Request X} {source : Src S}

/-- The target the answer's source denotes. -/
noncomputable def target (answer : Answer S r source) : X :=
  Classical.choose answer.holds

/-- The witness the answer's exhibit realizes at its target. -/
noncomputable def witness (answer : Answer S r source) : Wit r :=
  Classical.choose (Classical.choose_spec answer.holds)

@[trust_claim] theorem denotation (answer : Answer S r source) : Sem S source answer.target :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).1

@[trust_claim] theorem satisfaction (answer : Answer S r source) : Sat r answer.target answer.witness :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).2.1

@[trust_claim] theorem realization (answer : Answer S r source) :
    Realizes (Iface r) answer.exhibit answer.witness :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).2.2

/-- The target is the one the source denotes. -/
@[trust_claim] theorem target_of (answer : Answer S r source) {target : X} (denotes : Sem S source target) :
    answer.target = target :=
  S.functional answer.denotation denotes

/-- Forget the source edge while retaining the request answer. -/
def toCore (answer : Answer S r source) : CoreAnswer r answer.target where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := ⟨answer.witness, answer.satisfaction, answer.realization⟩

/-- The answer with its exhibit and ledger replaced by equal data. The answer
appears only in the proof, so compiled code never evaluates it: a template
uses this to deliver a written exhibit in place of the one it computes
(`simplifiedInvariant`). The ledger premise pins the ledger, which the proof
does not need. -/
@[macro_inline] def reexhibit (answer : Answer S r source) (exhibit : RequestExh r)
    (ledger : Ledger) (sameExhibit : answer.exhibit = exhibit)
    (_sameLedger : answer.ledger = ledger) : Answer S r source :=
  ⟨exhibit, ledger, sameExhibit ▸ answer.holds⟩

/-- Delivered exhibit projection used by the paper's `impl` notation. -/
abbrev impl (answer : Answer S r source) : RequestExh r :=
  answer.exhibit

/-- Functional source semantics makes the target selected by any two answers
at the same source unique. -/
@[trust_claim] theorem target_eq {r₁ r₂ : Request X} (left : Answer S r₁ source) (right : Answer S r₂ source) :
    left.target = right.target :=
  S.functional left.denotation right.denotation

/-- Pull an answer back through a denotation-preserving source map. The new
source must have a meaning: an answer about its view alone cannot supply one.
Functionality identifies the old answer's target with that view. The exhibit
and premise ledger are retained. -/
@[macro_inline, trust_claim] def pullback {Y : Type u} {T : Subject Y} {request : Request Y}
    (view : X → Y) (sourceMap : Src S → Src T)
    (preserves : ∀ target, Sem S source target → Sem T (sourceMap source) (view target))
    {target : X} (denotation : Sem S source target)
    (answer : Answer T request (sourceMap source)) :
    Answer S (request.pullback view) source where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := by
    obtain ⟨oldTarget, witness, oldDenotation, satisfied, realized⟩ := answer.holds
    have same := T.functional oldDenotation (preserves target denotation)
    have satisfiedView : Sat request (view target) witness := same ▸ satisfied
    exact ⟨target, witness, denotation, satisfiedView, realized⟩

@[trust_claim] theorem pullback_exhibit {Y : Type u} {T : Subject Y} {request : Request Y}
    (view : X → Y) (sourceMap : Src S → Src T)
    (preserves : ∀ target, Sem S source target → Sem T (sourceMap source) (view target))
    {target : X} (denotation : Sem S source target)
    (answer : Answer T request (sourceMap source)) :
    (answer.pullback view sourceMap preserves denotation).exhibit = answer.exhibit :=
  rfl

@[trust_claim] theorem pullback_ledger {Y : Type u} {T : Subject Y} {request : Request Y}
    (view : X → Y) (sourceMap : Src S → Src T)
    (preserves : ∀ target, Sem S source target → Sem T (sourceMap source) (view target))
    {target : X} (denotation : Sem S source target)
    (answer : Answer T request (sourceMap source)) :
    (answer.pullback view sourceMap preserves denotation).ledger = answer.ledger :=
  rfl

end Answer

/-- The identity subject's semantic graph is equality. -/
@[implicit_reducible] def identitySubject (X : Type) : Subject X where
  Source := X
  denotes source target := source = target
  functional left right := left.symm.trans right

/-- Answer a request about a view of a source's meaning from an answer about
the viewed target itself. The source keeps its own subject; only its meaning's
view must be the answered target. The exhibit and ledger are retained. -/
@[macro_inline, trust_claim] def Answer.ofView {X Y : Type} {S : Subject X} {source : Src S}
    {request : Request Y} (view : X → Y) {target : Y}
    (denotation : ∃ meaning, Sem S source meaning ∧ view meaning = target)
    (answer : Answer (identitySubject Y) request target) :
    Answer S (request.pullback view) source where
  exhibit := answer.exhibit
  ledger := answer.ledger
  holds := by
    obtain ⟨meaning, denotes, viewed⟩ := denotation
    obtain ⟨answered, witness, same, satisfied, realized⟩ := answer.holds
    refine ⟨meaning, witness, denotes, ?_, realized⟩
    change Sat request (view meaning) witness
    rw [viewed]
    exact (show target = answered from same) ▸ satisfied

@[trust_claim] theorem Answer.ofView_exhibit {X Y : Type} {S : Subject X} {source : Src S}
    {request : Request Y} (view : X → Y) {target : Y}
    (denotation : ∃ meaning, Sem S source meaning ∧ view meaning = target)
    (answer : Answer (identitySubject Y) request target) :
    (Answer.ofView view denotation answer).exhibit = answer.exhibit :=
  rfl

end RePPL.Ag
