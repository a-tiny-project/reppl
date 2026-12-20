module

public import Probability.QuasiBorel.SFinite.Probability.Sequence
public import Probability.QuasiBorel.SFinite.Product.Marginal

@[expose] public section

set_option autoImplicit false

namespace Probability.QuasiBorel.Probability

variable {domain space : Space SFinite.realSource}

theorem sequence_project : (count : Nat) →
    (family : Fin count → Hom domain (object space)) → (point : domain.Carrier) →
    (index : Fin count) →
    map (Space.project (fun _ : Fin count => space) index) (sequence count family point) =
      family index point
  | 0, _, _, index => index.elim0
  | count + 1, family, point, index => by
    apply SFinite.ofProbability_injective
    change SFinite.ofProbability (map _ (map (SFinite.cons space count)
      (product space (Space.pi fun _ : Fin count => space)
        (family 0 point, sequence count (fun i => family i.succ) point)))) = _
    rw [SFinite.ofProbability_map, SFinite.ofProbability_map, ofProbability_product]
    rw [← Hom.comp_apply, ← SFinite.map_comp]
    refine Fin.cases ?_ (fun i => ?_) index
    · change SFinite.map (Space.first space (Space.pi fun _ : Fin count => space)) _ = _
      exact SFinite.product_first_probability _ _ (SFinite.ofProbability_probability _)
    · change SFinite.map (Hom.comp (Space.project (fun _ : Fin count => space) i)
        (Space.second space (Space.pi fun _ : Fin count => space))) _ = _
      rw [SFinite.map_comp, Hom.comp_apply, SFinite.product_second_probability _ _ (SFinite.ofProbability_probability _),
        ← SFinite.ofProbability_map, sequence_project count]

end Probability.QuasiBorel.Probability
