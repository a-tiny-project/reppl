module

public import Probability.QuasiBorel.Domain.Space

/-!
# The exact modality

Pro's powerdomain report §3.3: the exact modality `♭A` is the space of `A`
under the equality order (`Exact`). Its order and random families are those of
`discrete` (`discrete_le_iff`, `discrete_random_iff`). The identity on values is
continuous `♭A → A` (`reveal`).

An exact observer is a quasi-Borel morphism of the underlying spaces; at
`Exact A` it is `discreteMap`, continuous because an increasing chain in an
equality order is constant, and every continuous map out of `♭A` is one
(`discrete_full`).

A continuous map into `A` factors through `reveal` exactly when it is constant
along every comparable pair of inputs (`reveal_factor_iff`). There is no
general `freeze` coercion: comparable distinct points refute a continuous
section of `reveal` (`no_freeze`).

Not claimed: the exact-observation judgments (`ExactInput`,
`ExactObservation`, `CompletedFootprint`), which are RePPL's, or exactness of
normalization and classification.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

universe u v w

open Probability.Domain

variable {Ω : Type u} {source : Source Ω}

/-- The exact modality `♭A`: the space of `A` under the equality order. -/
@[expose] def Exact (A : Predomain.{u, v} source) : Predomain.{u, v} source :=
  discrete A.space

/-- `ε_A : ♭A → A`, the identity on values. -/
def reveal (A : Predomain.{u, v} source) : Hom (Exact A) A :=
  discreteMap (QuasiBorel.Hom.identity A.space)

theorem reveal_apply (A : Predomain.{u, v} source) (point : A.space.Carrier) :
    reveal A point = point :=
  id rfl

/-- Pro's powerdomain report §3.3, the general introduction rule: a continuous
map factors through `reveal` exactly when its value is constant along every
comparable pair of inputs. Pro's independence lemma,
`(e, ⊥) ≤ (e, h) → d (e, ⊥) = d (e, h)`, is the forward direction at that
pair. -/
theorem reveal_factor_iff {E : Predomain.{u, w} source} {A : Predomain.{u, v} source}
    (function : Hom E A) :
    (∃ factor : Hom E (Exact A), Hom.comp (reveal A) factor = function) ↔
      ∀ first second, E.order.le first second → function first = function second := by
  constructor
  · rintro ⟨factor, factors⟩ first second below
    rw [← factors]
    exact congrArg (reveal A)
      ((CPO.continuous_to_discrete_iff E.order factor.val.toFun).mp factor.property
        first second below)
  · intro constant
    exact ⟨⟨function.val,
      (CPO.continuous_to_discrete_iff E.order function.val.toFun).mpr constant⟩,
      Hom.ext (fun _ => rfl)⟩

/-- Pro's powerdomain report §3.3: comparable distinct points refute a
continuous `freeze : A → ♭A` that is the identity on values. -/
theorem no_freeze (A : Predomain.{u, v} source) (first second : A.space.Carrier)
    (below : A.order.le first second) (different : first ≠ second) :
    ¬ ∃ freeze : Hom A (Exact A), Hom.comp (reveal A) freeze = Hom.identity A :=
  fun factors => different ((reveal_factor_iff (Hom.identity A)).mp factors first second below)

end

end Probability.QuasiBorel.Domain.Predomain
