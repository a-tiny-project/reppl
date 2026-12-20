module

public import Probability.QuasiBorel.Domain.Factorization
public import Probability.QuasiBorel.Domain.Powerdomain.Generated

/-!
# The generated `T` as a dense/full-mono factorization

`generate D : R D → T D` is dense and `embed D : T D → J D` is a full mono, and
they compose to the expectation map `R D → J D` (`embed_generate`). So every
(dense, full mono) factorization of the expectation map is uniquely isomorphic
to `(generate D, embed D)` (`factorization_iso`).

The objects match those of Vákár, Kammar and Staton (arXiv:1811.04196v3
§4.2–4.3):

- `line`: the Borel real line with the discrete order;
- `lift D`: `D` with a fresh failure bottom;
- `weight` (`W`): the Borel extended nonnegative reals with their usual order;
- `randomizations D` (`R D`): `line ⇒ lift D`, and `continuation D` (`J D`):
  `(D ⇒ W) ⇒ W`;
- the expectation `randomExpectationMap D`: Lebesgue integration of the test,
  extended by zero on failure (`randomExpectation_apply`).

The theorem is objectwise. It does not by itself make `T` VKS's strong monad:
that structure is carried by the inclusion equations `functional_pure`,
`functional_bind` and `functional_strength` through `embed` and by the monad
laws. Not claimed: that `embed D` reflects every random family of `J D` whose
values lie in `T D`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Powerdomain

public section

open Probability.Domain
open Probability.Measure.Real (Carrier)
open Probability.QuasiBorel.SFinite (realSource)
open Probability.QuasiBorel.Domain.Predomain
open Probability.QuasiBorel.Domain.Factorization

universe v w

variable {D : Predomain.{0, v} realSource}

/-- Randomizations are dense in `T D`. -/
theorem generate_dense (D : Predomain.{0, v} realSource) : Dense (generate D) :=
  randomInduction
    (fun family => RandomClosure realSource (powerdomain D).order (ImageFamily (generate D)) family)
    (fun _ accepted => RandomClosure.generator (ImageFamily.image accepted))
    (fun _ _ measurable _ previous => RandomClosure.reparam measurable previous)
    (fun _ _ partition _ previous => RandomClosure.piecewise partition previous)
    (fun _ increasing _ previous => RandomClosure.sup increasing previous)

/-- The inclusion `T D → J D` reflects the order. -/
theorem embed_fullMono (D : Predomain.{0, v} realSource) : FullMono (embed D) :=
  fun left right below => (le_iff left right).mpr below

/-- The citation theorem. For each `D`, Probability's `T D` is VKS's statistical
powerdomain (arXiv:1811.04196v3 §4.2–4.3) up to the unique isomorphism
compatible with randomization expectation and inclusion into `J D`: any
(dense, full mono) factorization of the expectation map is related to
`(generate D, embed D)` by exactly one compatible isomorphism. "Unique" refers
to that compatibility, not to every automorphism of the object. -/
theorem factorization_iso (D : Predomain.{0, v} realSource) (X : Predomain.{0, w} realSource)
    (epi : Hom (randomizations D) X) (mono : Hom X (continuation D)) (dense : Dense epi)
    (full : FullMono mono) (factors : Hom.comp mono epi = randomExpectationMap D) :
    ∃ (forward : Hom X (powerdomain D)) (backward : Hom (powerdomain D) X),
      Hom.comp backward forward = Hom.identity X ∧
      Hom.comp forward backward = Hom.identity (powerdomain D) ∧
      Hom.comp forward epi = generate D ∧ Hom.comp (embed D) forward = mono ∧
      ∀ other : Hom X (powerdomain D), Hom.comp other epi = generate D →
        Hom.comp (embed D) other = mono → other = forward :=
  haveI : Nonempty Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  factorization_unique epi mono (generate D) (embed D) dense full (generate_dense D)
    (embed_fullMono D) (factors.trans embed_generate.symm)

end

end Probability.QuasiBorel.Domain.Powerdomain
