module

public import RePPL.Api
meta import Trust.Claim

@[expose] public section

namespace RePPL.Inference.Core.Request

universe u

/-- Specify how a program or value (the *exhibit*) represents a mathematical
object (the *witness*) of type `W`.

For example, a sampling request can ask for a probability kernel and accept a
λCh program as its implementation. The realization relation then states that
the program denotes the kernel. Each answer must prove that relation for the
program it returns. -/
@[api extending]
structure Interface (W : Type u) where
  /-- The type of program or value an answer returns. -/
  Exhibit : Type u
  /-- The relation between the returned exhibit and the mathematical object it
  implements. -/
  realizes : Exhibit → W → Prop

/-- An inference problem for models with meanings of type `X`.

A request specifies a type of solution `W`, a predicate `Sat` describing what
the solution must satisfy, and an interface describing how to implement it.
For example, `ExactSampler p` asks for a probability law equal to the law of
`p` at every parameter value. Its interface specifies how a sampler implements
that law.

Use a named request such as `ExactSampler`, `WeightedSampler`, `Mass` or
`Density` in an inference script. To define a new request, supply an
`Interface` and a satisfaction predicate to `Request.request`. -/
@[api extending]
abbrev _root_.RePPL.Inference.Core.Request (X : Type u) : Type (u + 1) :=
  Σ W : Type u, Σ _ι : Interface W, X → W → Prop

/-- Build a request from `ι` and `sat`. An answer must exhibit an
implementation and prove that it realizes a witness `w` for which `sat target
w` holds. -/
@[api extending, implicit_reducible] def request {X W : Type u} (ι : Interface W) (sat : X → W → Prop) :
    Request X :=
  ⟨W, ι, sat⟩

/-- With the same delivery interface, equal satisfaction predicates give equal
requests. -/
@[trust_claim] theorem eq_of_sat_iff {X W : Type u} {interface : Interface W}
    {left right : X → W → Prop}
    (same : ∀ target witness, left target witness ↔ right target witness) :
    request interface left = request interface right :=
  congrArg (request interface)
    (funext fun target => funext fun witness => propext (same target witness))

/-- The type of mathematical solution that `r` asks for, e.g. a probability
kernel or an integral. `answer.witness` has this type. -/
@[api extending]
abbrev Wit {X : Type u} (r : Request X) : Type u := r.1

/-- The interface that determines what `r` returns and how that result
represents a witness. -/
@[api extending]
abbrev Iface {X : Type u} (r : Request X) : Interface (Wit r) := r.2.1

/-- `Sat r target witness` states the property the request requires of the
witness at this target. `answer.satisfaction` proves it for a completed
answer. -/
@[api extending]
abbrev Sat {X : Type u} (r : Request X) : X → Wit r → Prop := r.2.2

/-- The type of program or value returned through `ι`. -/
@[api extending]
abbrev Exh {W : Type u} (ι : Interface W) : Type u := ι.Exhibit

/-- `Realizes ι exhibit w` states that the exhibit implements `w` according to
`ι`. An answer proves this separately from the mathematical property of `w`.
-/
@[api extending]
abbrev Realizes {W : Type u} (ι : Interface W) : Exh ι → W → Prop := ι.realizes

/-- The type of `answer.exhibit` for a request `r`. The `#deliver` command
extracts a result of this type. -/
@[api extending]
abbrev RequestExh {X : Type u} (r : Request X) : Type u := Exh (Iface r)

/-- An implementation of a specified witness `w`, together with a proof that
it realizes `w`. We can construct a `Realizer` before choosing a model and
proving that `w` satisfies a request about that model. -/
@[api extending]
structure Realizer {W : Type u} (ι : Interface W) (w : W) where
  /-- The program or value implementing `w`. -/
  exhibit : Exh ι
  /-- Proof that the exhibit realizes `w` under `ι`. -/
  realization : Realizes ι exhibit w

/-- Ask `r` about a function of the target. For `f : X → Y` and `r : Request
Y`, the resulting request at `x` requires `Sat r (f x) witness`. The witness
type and delivery interface stay the same, so `Answer.pullback` can reuse the
implementation. -/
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
