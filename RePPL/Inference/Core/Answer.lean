module

public import RePPL.Api
public import RePPL.Inference.Core.Request
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Core.Answer

universe u

/-- A semantic subject pairs inspectable programs (or other sources) with their
exact mathematical meanings, ensuring every valid source denotes at most one
meaning.

Here `Source` is the type of syntax objects (such as typed λCh programs), `X`
is the type of their mathematical meanings (such as normalized `Prob` or
unnormalized `Measure` laws), `denotes source target` states that `source` has
meaning `target`, and `functional` requires that meaning to be unique. A
subject need not assign a meaning to every source, because establishing
existence of a target in `denotes` is an obligation discharged when
constructing an `Answer`.

Used when defining new semantic subjects for custom request families rather
than written directly in `request ...` scripts. -/
@[api extending]
structure Subject (X : Type u) where
  /-- The syntax, or other objects, being inspected. -/
  Source : Type u
  /-- A source has this meaning. -/
  denotes : Source → X → Prop
  /-- A source has at most one meaning. -/
  functional : ∀ {source : Source} {left right : X},
    denotes source left → denotes source right → left = right

/-- Parameterized family of semantic subjects: lifts a subject over a parameter
space so parameterized models denote parameterized mathematical meanings
pointwise.

Discharges functionality pointwise from `subject.functional`, and asserts no
continuity, measurability, or differentiability across `Parameters` (any such
regularity must be added as an explicit request premise).

Used by library authors defining parameterized request families over λCh
programs. Surface users write parameterized binders directly on `request`. -/
@[api extending, trust_claim] def Subject.family {X : Type u} (subject : Subject X) (Parameters : Type u) :
    Subject (Parameters → X) where
  Source := Parameters → subject.Source
  denotes sources targets :=
    ∀ parameter : Parameters, subject.denotes (sources parameter) (targets parameter)
  functional left right := funext fun parameter =>
    subject.functional (left parameter) (right parameter)

/-- Cartesian product of two semantic subjects: a pair of sources denotes the
pair of their mathematical targets independently.

Requires no relation between the two components beyond each component's own
`denotes` proof, and discharges uniqueness componentwise from `left.functional`
and `right.functional`.

Used when defining multi-program request families (such as density ratios or
proposal-target pairs) beneath surface `request` notation. -/
@[api extending, trust_claim] def Subject.product {X Y : Type u} (left : Subject X) (right : Subject Y) :
    Subject (X × Y) where
  Source := left.Source × right.Source
  denotes sources targets := left.denotes sources.1 targets.1 ∧ right.denotes sources.2 targets.2
  functional first second := Prod.ext (left.functional first.1 second.1)
    (right.functional first.2 second.2)

/-- The type of inspectable source programs `S.Source` owned by a semantic
subject `S`. For λCh law subjects, `Src S` is the type of typed λCh programs or
program families.

Carries no proof obligations of its own, projecting the syntactic index type
for `Answer S r source`.

Internal projection used when defining request specifications and inference
rules. Surface `request` declarations supply λCh programs directly. -/
@[api extending]
abbrev Src {X : Type u} (S : Subject X) : Type u := S.Source

/-- The denotation relation `S.denotes : Src S → X → Prop` linking an
inspectable source program to its mathematical meaning `target`.

Every `Answer` must discharge existence of some `target` satisfying
`Sem S source target`, and uniqueness follows from `S.functional`.

Used when proving soundness of inference rules and defining new request
subjects. Surface users do not invoke `Sem` directly. -/
@[api extending]
abbrev Sem {X : Type u} (S : Subject X) : Src S → X → Prop := S.denotes

/-- The purely semantic half of an answer at a fixed mathematical target `target : X`,
forgetting how `target` was denoted by a source program. Its sole runtime data
is the executable exhibit `exhibit : Request.RequestExh r`.

`holds` discharges the obligation that some mathematical witness satisfies the
request specification `r` at `target` and is realized by `exhibit` through
`r`'s delivery interface.

Obtained from a full `Answer` via `Answer.toCore`, or constructed internally
when combining semantic proofs before reattaching a λCh source. -/
@[api answers]
structure CoreAnswer {X : Type u} (r : Request X) (target : X) where
  /-- What runtime reads. -/
  exhibit : Request.RequestExh r
  /-- Some witness satisfies the request at the target, and the exhibit realizes
  it. -/
  holds : ∃ witness, Request.Sat r target witness ∧ Request.Realizes (Request.Iface r) exhibit witness

/-- A proof-carrying inference answer pairing an executable algorithm `exhibit`
with a machine-checked proof that it satisfies the requested statistical
contract for `source`.

Operationally, its only computational payload is the executable exhibit
`exhibit` (read by `#deliver` and runtime lowering), while the mathematical
target and witness live solely inside the existential proof `holds`.
Constructing an `Answer` requires discharging three coupled obligations for a
single `target` and `witness`: `Sem S source target` (the source denotes the
target), `Request.Sat r target witness` (the witness meets the mathematical
guarantee), and `Request.Realizes (Request.Iface r) exhibit witness` (the
delivered exhibit implements that witness).

Every `request name : ... := ...` declaration elaborates to a specialized
`Answer` alias whose executable exhibit is extracted with `#deliver` or
`answer.impl`. -/
@[api answers]
structure _root_.RePPL.Inference.Core.Answer {X : Type u} (S : Subject X) (r : Request X) (source : Src S) where
  /-- The delivered program or value, with the exhibit type prescribed by the
  request's delivery interface. Execution reads this field. The target,
  witness and their relationships are supplied separately by `holds`. -/
  exhibit : Request.RequestExh r
  /-- Proof that the source denotes a target, some witness satisfies the
  request at that target, and the delivered exhibit realizes that same
  witness. The target and witness occur existentially in this proposition,
  so they add no executable fields to the answer. -/
  holds : ∃ target witness, Sem S source target ∧ Request.Sat r target witness ∧
    Request.Realizes (Request.Iface r) exhibit witness

namespace Answer

variable {X : Type u} {S : Subject X} {r : Request X} {source : Src S}

/-- The mathematical meaning (such as a normalized `Prob` distribution or
unnormalized `Measure` law) denoted by `answer`'s generative model, chosen
noncomputably from `answer.holds`.

Requires no premises beyond a completed `Answer`. Uniqueness relative to any
other denotation of `source` is guaranteed by `S.functional`.

Used in downstream proofs and theorem statements (`answer.target`) to refer to
the source program's semantic meaning, and erased at runtime. -/
@[api answers]
noncomputable def _root_.RePPL.Inference.Core.Answer.target (answer : Answer S r source) : X :=
  Classical.choose answer.holds

/-- The mathematical object (such as a sampling kernel, density function, or
exact integral) realized by `answer.exhibit`, chosen noncomputably from
`answer.holds`.

Requires no premises beyond a completed `Answer`. Its statistical properties
are accessed through `answer.satisfaction` and `answer.realization`.

Used in proof scripts and specifications (`answer.witness`) to state properties
of the delivered inference algorithm, and erased at runtime. -/
@[api answers]
noncomputable def _root_.RePPL.Inference.Core.Answer.witness (answer : Answer S r source) :
    Request.Wit r :=
  Classical.choose (Classical.choose_spec answer.holds)

/-- Soundness projection stating `Sem S source answer.target`: the answer's
inspectable source denotes `answer.target` under subject `S`.

Takes only a completed `Answer` and discharges the source-denotation edge
without requiring additional hypotheses on `source`.

Used in proofs (`answer.denotation`) and displayed in `request ... := derive?`
reports to inspect the semantic link between a λCh program and its meaning. -/
@[api answers, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.denotation (answer : Answer S r source) :
    Sem S source answer.target :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).1

/-- Guarantee projection stating `Request.Sat r answer.target answer.witness`:
the mathematical witness satisfies request specification `r` at `answer.target`.

Takes only a completed `Answer` and discharges the request's mathematical
contract (exact law equality, weighted-law preservation, invariance, or bound).

Inspectable directly in proofs (`answer.satisfaction`) and printed as the
`guarantees:` line when elaborating a `request` declaration. -/
@[api answers, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.satisfaction (answer : Answer S r source) :
    Request.Sat r answer.target answer.witness :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).2.1

/-- Delivery projection stating `Request.Realizes (Request.Iface r) answer.exhibit answer.witness`:
certifies that the executable code delivered by `answer` genuinely implements
its mathematical witness.

Takes only a completed `Answer`. The guarantee is bounded by whatever
correspondence `Iface r` specifies (for example, λCh denotation of the
delivered program).

Used in proofs (`answer.realization`) to connect the code extracted by
`#deliver` or `answer.impl` to the mathematical witness. -/
@[api answers, trust_claim] theorem _root_.RePPL.Inference.Core.Answer.realization (answer : Answer S r source) :
    Request.Realizes (Request.Iface r) answer.exhibit answer.witness :=
  (Classical.choose_spec (Classical.choose_spec answer.holds)).2.2

/-- The target is the one the source denotes. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.target_of (answer : Answer S r source)
    {target : X} (denotes : Sem S source target) : answer.target = target :=
  S.functional answer.denotation denotes

/-- Forget the syntactic source edge of an `Answer`, returning a `CoreAnswer`
at `answer.target` with the exact same executable exhibit.

Takes only a completed `Answer` and carries forward `answer.satisfaction` and
`answer.realization` without new obligations.

Used when passing a derived answer into purely semantic combinators
(`answer.toCore`) that depend only on `target` and `exhibit`. -/
@[api answers]
def _root_.RePPL.Inference.Core.Answer.toCore (answer : Answer S r source) :
    CoreAnswer r answer.target where
  exhibit := answer.exhibit
  holds := ⟨answer.witness, answer.satisfaction, answer.realization⟩

/-- The answer with its exhibit replaced by an equal one. The answer appears
only in the proof, so compiled code never evaluates it: a template uses this to
deliver a written exhibit in place of the one it computes. -/
@[macro_inline] def _root_.RePPL.Inference.Core.Answer.reexhibit (answer : Answer S r source)
    (exhibit : Request.RequestExh r) (sameExhibit : answer.exhibit = exhibit) : Answer S r source :=
  ⟨exhibit, sameExhibit ▸ answer.holds⟩

/-- The executable inference algorithm carried by a completed `Answer`,
definitionally equal to `answer.exhibit`. For λCh-delivering requests, this is
the derived λCh program executed at runtime.

Requires only a completed `Answer`. Its semantic correspondence to
`answer.witness` is given by `answer.realization`.

Read directly as `answer.impl` in Lean terms, or extracted as a standalone
executable artifact via `#deliver`. -/
@[api answers]
abbrev _root_.RePPL.Inference.Core.Answer.impl (answer : Answer S r source) : Request.RequestExh r :=
  answer.exhibit

/-- Functional source semantics makes the target selected by any two answers
at the same source unique. -/
@[trust_claim] theorem _root_.RePPL.Inference.Core.Answer.target_eq {r₁ r₂ : Request X}
    (left : Answer S r₁ source) (right : Answer S r₂ source) : left.target = right.target :=
  S.functional left.denotation right.denotation

/-- Transports a completed `Answer` back along a semantic view `view : X → Y`
and a denotation-preserving source map `sourceMap : Src S → Src T`, keeping the
delivered exhibit unchanged while moving its guarantee to
`request.pullback view`.

Requires `preserves` (mapping `Sem S` to `Sem T` along `view`), an explicit
denotation proof `denotation : Sem S source target` (since `answer` alone does
not guarantee `source` has a meaning), and the underlying `answer`.

Extension combinator used to adapt inference rules across program views and
encodings. Surface scripts invoke registered rules via `derive` or `apply_rule`. -/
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

/-- The trivial semantic subject on a carrier `X` whose source type is `X`
itself and whose denotation relation is equality (`source = target`).

Discharges `functional` by symmetry and transitivity of equality, so every
element denotes itself without extra obligations.

Used internally when building requests directly over mathematical objects
(such as `Measure` or `Prob` laws) before attaching a λCh program subject. -/
@[api extending, implicit_reducible] def identitySubject (X : Type) : Subject X where
  Source := X
  denotes source target := source = target
  functional left right := left.symm.trans right

/-- Answer a request about a view of a source's meaning from an answer about
the viewed target itself. The source keeps its own subject; only its meaning's
view must be the answered target. The exhibit is retained. -/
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

/-- An answer about one source is an answer about any source equal to it. The
exhibit is unchanged. -/
@[macro_inline] def retarget {X : Type} {S : Subject X} {r : Request X}
    {first second : Src S} (same : first = second) (answer : Answer S r first) :
    Answer S r second where
  exhibit := answer.exhibit
  holds := same ▸ answer.holds

end RePPL.Inference.Core.Answer
