module

public import Probability.QuasiBorel.Domain.Exponential
public import Probability.QuasiBorel.Domain.Powerdomain.Probability

/-!
# All-probability streams

Read as an initial algebra, the type `μX. A × P X` is empty (Pro, types report
§3). A law of mass one needs a point to carry its mass, so `P` sends an empty
predomain to an empty one (`Powerdomain.probability_empty`), and so does
`A × P(-)` (`allProbStream_empty`). An empty predomain is initial, and an
initial object whose image is initial carries the initial algebra
(`OrderFunctor.initial_algebra`). So every empty predomain, with any structure
map, is the initial algebra of `A × P(-)` (`allProbStream_initial_empty`).
`Predomain.initial` is one instance.

Not claimed: we do not construct a final coalgebra or rule out other nonempty
solutions.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
open Probability.QuasiBorel.SFinite (realSource)

universe v

/-- The endofunctor `X ↦ A × P X` of predomains and continuous maps. -/
noncomputable def streamFunctor (A : Predomain.{0, v} realSource) :
    OrderFunctor (totalCategory.{0, v} realSource) (totalCategory realSource) where
  obj := fun X => product A (probability X)
  map := fun function => pair (first A _)
    (Hom.comp (Powerdomain.probabilityFunctor.map function) (second A _))
  map_identity := fun X => Hom.ext (fun point => Prod.ext rfl
    (congrArg (fun morphism : Hom (probability X) (probability X) => morphism point.2)
      (Powerdomain.probabilityFunctor.map_identity X)))
  map_comp := fun after before => Hom.ext (fun point => Prod.ext rfl
    (congrArg (fun morphism => morphism point.2)
      (Powerdomain.probabilityFunctor.map_comp after before)))

/-- `A × P(-)` has no point at an empty predomain. -/
theorem allProbStream_empty (A Z : Predomain.{0, v} realSource)
    (empty : Z.space.Carrier → False) : ((streamFunctor A).obj Z).space.Carrier → False :=
  fun point => Powerdomain.probability_empty Z empty point.2

/-- Every empty predomain, with any structure map, is the initial algebra of
`A × P(-)`. -/
theorem allProbStream_initial_empty (A Z : Predomain.{0, v} realSource)
    (empty : Z.space.Carrier → False) (structureMap : Hom ((streamFunctor A).obj Z) Z) :
    (⟨Z, structureMap⟩ : (streamFunctor A).Algebra).IsInitial :=
  have : Nonempty Probability.Measure.Real.Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  OrderFunctor.initial_algebra (streamFunctor A) Z (isInitial_of_empty Z empty)
    (isInitial_of_empty _ (allProbStream_empty A Z empty)) structureMap

end

end Probability.QuasiBorel.Domain.Predomain
