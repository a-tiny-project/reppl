import RePPL.Ag.Answer
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Metatheory

open Ag

universe u

/-- The reflection registry interprets proof-relevant source denotation evidence. -/
structure OmegaRefl {X : Type u} (S : Subject X) where
  SourceMeaning : Src S → X → Prop
  adequate :
    ∀ {source target}, Sem S source target → SourceMeaning source target

/-- The mathematical registry interprets the relation selected by a request. -/
structure OmegaMath {X : Type u} (r : Request X) where
  Specification : X → Wit r → Prop
  sound : ∀ {target witness}, Sat r target witness → Specification target witness

/-- The realization registry relates checked exhibits to observable host behavior. -/
structure OmegaReal {X : Type u} (r : Request X) where
  HostBehavior : RequestExh r → Wit r → Prop
  host_correct :
    ∀ {exhibit witness},
      Realizes (Iface r) exhibit witness → HostBehavior exhibit witness

/-- The paper's trust ledger, split into reflection, mathematics, and runtime entries. -/
structure Omega {X : Type u} (S : Subject X) (r : Request X) where
  refl : OmegaRefl S
  math : OmegaMath r
  real : OmegaReal r

/-- The interpreted source, request, and runtime facts promised by Theorem 5.2. -/
def RuntimeAdequacy {X : Type u} {S : Subject X} {r : Request X}
    (omega : Omega S r) (source : Src S) (implementation : RequestExh r) : Prop :=
  ∃ target witness,
    Nonempty (Sem S source target) ∧
      omega.refl.SourceMeaning source target ∧
      Nonempty (Sat r target witness) ∧
      omega.math.Specification target witness ∧
      Nonempty (Realizes (Iface r) implementation witness) ∧
      omega.real.HostBehavior implementation witness

/-- Theorem 5.2 for the mechanized answer fragment. The witness is the
answer's implementation projection, and every ledger step is explicit. -/
@[trust_claim] theorem source_to_runtimeAdequacy {X : Type u} {S : Subject X} {r : Request X}
    (omega : Omega S r) {source : Src S} (answer : Answer S r source) :
    RuntimeAdequacy omega source answer.impl := by
  exact ⟨answer.target, answer.witness, ⟨answer.denotation⟩,
    omega.refl.adequate answer.denotation,
    ⟨answer.satisfaction⟩,
    omega.math.sound answer.satisfaction,
    ⟨answer.realization⟩,
    omega.real.host_correct answer.realization⟩

/-- A checked reflected producer takes only its source-indexed residual premises. -/
abbrev Producer {X : Type u} (S : Subject X) (r : Request X)
    (Need : Src S → Type u) :=
  (source : Src S) → Need source → Answer S r source

/-- Theorem 5.3: every application of a checked producer inherits Theorem 5.2. -/
@[trust_claim] theorem reflected_producer_soundness {X : Type u} {S : Subject X} {r : Request X}
    {Need : Src S → Type u} (omega : Omega S r)
    (producer : Producer S r Need)
    (source : Src S) (need : Need source) :
    RuntimeAdequacy omega source (producer source need).impl :=
  source_to_runtimeAdequacy omega (producer source need)

/-- Reflection and finite request mathematics can be discharged by their checked
relations. Runtime correspondence stays separate because it concerns host effects. -/
@[trust_claim] def checkedFiniteLedger {X : Type u} (S : Subject X) (r : Request X)
    (real : OmegaReal r) : Omega S r where
  refl := {
    SourceMeaning := fun source target => Nonempty (Sem S source target)
    adequate := Nonempty.intro
  }
  math := {
    Specification := fun target witness => Nonempty (Sat r target witness)
    sound := Nonempty.intro
  }
  real := real

/-- Four continuous mathematical boundary obligations from the manuscript.
Three slots are instantiated in `RePPL.Metatheory.Continuous`: standard-Borel Uniform
randomization for probability kernels, measure-level Radon-Nikodym density existence for
s-finite target and reference measures under zero-infinity absolute continuity (not joint
kernel selection), and s-finite disintegration for standard-Borel conditioned spaces with
compatible infinite parts. Syntax-directed measurable factorization remains an explicit caller hypothesis. -/
structure ContinuousBoundary
    (UniformRandomization SFiniteRadonNikodym SFiniteDisintegration
      MeasurableFactorization : Prop) where
  uniform_randomization : UniformRandomization
  s_finite_radon_nikodym : SFiniteRadonNikodym
  s_finite_disintegration : SFiniteDisintegration
  measurable_factorization : MeasurableFactorization

end RePPL.Metatheory
