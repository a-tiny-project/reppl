module

public import Probability.QuasiBorel.Domain.Relation.Powerdomain
public import Probability.QuasiBorel.Domain.Powerdomain.Compare

/-!
# `T` of equality on represented s-finite laws

`T_R` at the equality relation is equality of laws in `T`
(`powerdomain_equality`). At a discrete carrier, the comparison map
`Powerdomain.ofLaw` is injective (`Powerdomain.ofLaw_injective`). So two
represented s-finite laws on a quasi-Borel space are related by `T` of equality
exactly when they are equal as laws (`powerdomain_equality_ofLaw`).

Not claimed: the same at ordered higher types, where `ofLaw` is not injective
in general (Pro's powerdomain report §1.2).
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Relation

public section

open Probability.QuasiBorel.SFinite (realSource Law)

universe v

/-- Two represented s-finite laws on a quasi-Borel space are related by `T` of
equality on the discrete predomain exactly when they are equal. -/
theorem powerdomain_equality_ofLaw (X : Space.{0, v} realSource) (μ ν : Law X) :
    (powerdomain (equality (Predomain.discrete X))).holds
      (Powerdomain.ofLaw (Predomain.discrete X) μ, Powerdomain.ofLaw (Predomain.discrete X) ν) ↔
        μ = ν :=
  (powerdomain_equality _ _).trans (Powerdomain.ofLaw_injective μ ν)

end

end Probability.QuasiBorel.Domain.Relation
