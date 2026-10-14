import Problib.Measure.Disintegration.SFinite
import Problib.Measure.Disintegration.Uniqueness
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure

universe u v

/-- Disintegration problem indexed by conditioned and parameter Spaces.
Carries a standard-Borel presentation for the conditioned space, an s-finite joint,
and exact infinite-part compatibility. Parameter space is arbitrary. -/
structure DisintegrationProblem {alpha : Type u} {beta : Type v}
    (source : Space alpha) (parameter : Space beta) where
  joint : Measure (Space.product source parameter)
  presentation : StandardBorel source
  sfinite : Measure.SFinite joint
  compatible : Measure.InfinitePartCompatible joint
    (Measure.TopZeroInfinitySet.ofSFinite sfinite)
    (Measure.TopZeroInfinitySet.ofSFinite (Measure.secondMarginalSFinite sfinite))

namespace DisintegrationProblem

variable {alpha : Type u} {beta : Type v} {source : Space alpha} {parameter : Space beta}

/-- Solves the disintegration problem using the foundation's `ofSFinite` construction.
Its reconstruction is the solution's `reconstruction` field, and the Problib
laws `ofSFinite_isProbability_ae` and `Disintegration.ae_eq` give probability
fibers and almost-everywhere uniqueness. -/
@[trust_claim] noncomputable def solve (problem : DisintegrationProblem source parameter) :
    Measure.Disintegration problem.joint :=
  Measure.Disintegration.ofSFinite problem.joint problem.presentation problem.sfinite _ _ problem.compatible

end DisintegrationProblem

end RePPL.Ch.Semantics
