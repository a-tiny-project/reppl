module

public import RePPL.Api
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Core.Request

universe u

/-- A delivery interface connects an executable artifact (such as a compiled λCh
sampler or density function) to the mathematical object `W` that a statistical
contract asks for.

Defining an `Interface` establishes the realization relation `realizes exhibit witness`
that `Answer.realization` must discharge, without asserting realization on its own.

Extension primitive used when defining new request specifications. Surface
users choose a built-in request name in `request name : ... := ...`. -/
@[api extending]
structure Interface (W : Type u) where
  /-- What may be returned to the user. -/
  Exhibit : Type u
  /-- The exhibit delivers this witness. -/
  realizes : Exhibit → W → Prop

/-- A formal inference specification for models whose meaning has type `X`:
specifies what statistical object is sought (`W`), what executable artifact
delivers it (`Interface W`), and what mathematical guarantee must hold
(`X → W → Prop`).

Because satisfaction and realization are propositions, an `Answer` carries no
runtime data beyond its exhibit. Each request determines the exact mathematical
obligation `Sat r target witness` and delivery obligation
`Realizes (Iface r) exhibit witness` that inference rules must discharge.

Foundation type underlying all request families. Surface users write named
requests such as `ExactSampler`, `WeightedSampler`, `Mass`, or `Density` in
`request` declarations. -/
@[api extending]
abbrev _root_.RePPL.Inference.Core.Request (X : Type u) : Type (u + 1) :=
  Σ W : Type u, Σ _ι : Interface W, X → W → Prop

/-- Builds a `Request X` from a delivery interface `ι` and a mathematical
satisfaction predicate `sat : X → W → Prop`.

Requires no proof obligations at construction time. Both `sat` and `ι.realizes`
become the obligations of any `Answer` to the resulting request.

Used by library authors defining custom request types before registering
surface `RequestName` metadata for `request ...`. -/
@[api extending, implicit_reducible] def request {X W : Type u} (ι : Interface W) (sat : X → W → Prop) :
    Request X :=
  ⟨W, ι, sat⟩

/-- Two requests built by `request` at one interface are equal when they have
the same satisfaction. -/
@[trust_claim] theorem eq_of_sat_iff {X W : Type u} {interface : Interface W}
    {left right : X → W → Prop}
    (same : ∀ target witness, left target witness ↔ right target witness) :
    request interface left = request interface right :=
  congrArg (request interface)
    (funext fun target => funext fun witness => propext (same target witness))

/-- Projects the mathematical witness type `W` demanded by request
specification `r` (for example, a kernel, normalized `Prob` law, or real
integral).

Carries no proof obligations and indexes `Answer.witness` and `Sat r`.

Used when authoring custom request combinators and generic `Answer` theorems,
hidden beneath surface `request` notation. -/
@[api extending]
abbrev Wit {X : Type u} (r : Request X) : Type u := r.1

/-- Projects the delivery `Interface (Wit r)` chosen by request specification
`r`, fixing both the executable exhibit type and its realization predicate.

Carries no proof obligations and determines the realization premise checked in
`Answer.holds`.

Used when defining inference rules and request combinators. Surface users
inspect the delivered exhibit type via `request` elaboration or `#deliver`. -/
@[api extending]
abbrev Iface {X : Type u} (r : Request X) : Interface (Wit r) := r.2.1

/-- Projects the satisfaction predicate `X → Wit r → Prop` of request `r`.
`Sat r target witness` is the mathematical guarantee that `witness` must meet
at semantic target `target`.

Discharged by `Answer.satisfaction` on every completed answer, separate from
the delivery obligation `Realizes`.

Used when proving soundness of inference rules or stating theorems over
`answer.witness`. Surface `request` reports print the unfolded `Sat` formula. -/
@[api extending]
abbrev Sat {X : Type u} (r : Request X) : X → Wit r → Prop := r.2.2

/-- Projects the executable exhibit type `ι.Exhibit` selected by delivery
interface `ι`.

Carries no proof obligations and determines the type of values or λCh programs
returned at runtime.

Used when defining request interfaces and delivery combinators. Surface users
receive an exhibit of type `RequestExh r` via `answer.impl` or `#deliver`. -/
@[api extending]
abbrev Exh {W : Type u} (ι : Interface W) : Type u := ι.Exhibit

/-- Projects the realization predicate `Exh ι → W → Prop` of delivery
interface `ι`, stating when an executable exhibit implements a mathematical
witness `w : W`.

Discharged by `Answer.realization` on every completed answer. Its strength is
exactly whatever semantic correspondence `ι` requires.

Used in rule proofs and custom delivery interfaces. Surface users rely on it
through `Answer.realization` without invoking `Realizes` directly. -/
@[api extending]
abbrev Realizes {W : Type u} (ι : Interface W) : Exh ι → W → Prop := ι.realizes

/-- Projects the executable exhibit type `Exh (Iface r)` of request
specification `r`: the exact type of `answer.exhibit` and `answer.impl`.

Carries no proof obligations and links the abstract request `r` to what
`#deliver` extracts.

Used in generic `Answer` signatures and rule declarations. Surface users see
the instantiated λCh code or value type in `request` output. -/
@[api extending]
abbrev RequestExh {X : Type u} (r : Request X) : Type u := Exh (Iface r)

/-- A standalone executable exhibit paired with its proof `realization` that it
implements a specific mathematical witness `w : W` under interface `ι`.

Requires discharging `Realizes ι exhibit w`, without yet fixing a semantic
source or request satisfaction proof.

Helper structure used inside inference rules and delivery interfaces before
packaging an exhibit into a full `Answer`. -/
@[api extending]
structure Realizer {W : Type u} (ι : Interface W) (w : W) where
  /-- What is returned. -/
  exhibit : Exh ι
  /-- The exhibit delivers the witness. -/
  realization : Realizes ι exhibit w

/-- Pulls a request `r : Request Y` back along a semantic view `f : X → Y`,
producing a `Request X` whose witness type, delivery interface, and exhibit
type stay unchanged while satisfaction checks `Sat r (f x) witness`.

Adds no new obligations beyond transporting `target` through `f`, and pairs
with `Answer.pullback` to transport completed answers.

Used when defining derived requests over projections of a λCh program's
meaning. Surface users write the resulting named request in `request ...`. -/
@[api extending, implicit_reducible] def pullback {X Y : Type u} (f : X → Y) (r : Request Y) : Request X :=
  request (Iface r) (fun x witness => Sat r (f x) witness)

@[trust_claim] theorem pullback_sat {X Y : Type u} (f : X → Y) (r : Request Y) (x : X)
    (witness : Wit r) : Sat (r.pullback f) x witness ↔ Sat r (f x) witness :=
  Iff.rfl

@[simp, trust_claim]
theorem wit_request {X W : Type u} (ι : Interface W) (sat : X → W → Prop) :
    Wit (request ι sat) = W :=
  rfl

@[simp, trust_claim]
theorem iface_request {X W : Type u} (ι : Interface W) (sat : X → W → Prop) :
    Iface (request ι sat) = ι :=
  rfl

@[simp, trust_claim]
theorem sat_request {X W : Type u} (ι : Interface W) (sat : X → W → Prop) :
    Sat (request ι sat) = sat :=
  rfl

end RePPL.Inference.Core.Request
