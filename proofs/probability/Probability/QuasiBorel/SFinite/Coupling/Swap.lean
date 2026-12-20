module

public import Probability.QuasiBorel.SFinite.Coupling
public import Probability.QuasiBorel.SFinite.Iteration
meta import Trust.Claim

set_option autoImplicit false

/-!
# The swap coupling of a weighted coupling

Draw two outcomes `r` and `s` independently from a weighted coupling, and let
`α` and `β` be its left and right weights. With `ω = α(r)·β(s)` and
`ω' = α(s)·β(r)`, the swap keeps `r`'s payload with weight `min(ω, ω')`, and
pairs `r`'s left point with `s`'s right point with weight `ω − min(ω, ω')`.

Both parts carry `r`'s left point, with total weight `ω`, so the left law of
the swap is the left law scaled by the right mass. The accepted part carries
`r`'s right point, but `min(ω, ω')` and the product of the two draws are both
symmetric under exchange, so it may carry `s`'s instead; then the right law
is the right law scaled by the left mass. No mass is read, and the swap's mass
is the product of the two masses. When both side masses are positive and
finite, normalizing the swap couples the two normalized laws. When both draws
are payloads with equal side weights, `ω = ω'` and the swap keeps the first
payload.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w t

/-- Quasi-Borel minimum of two weights. -/
@[expose] noncomputable def weightMin :
    Hom (Space.product weightSpace weightSpace) weightSpace where
  toFun := fun point => ENNReal.min point.1 point.2
  map_random := by
    intro random accepted
    exact ((ENNRealMeasurable.of_measurableMap accepted.1).min
      (ENNRealMeasurable.of_measurableMap accepted.2)).measurableMap

/-- Quasi-Borel truncated difference of two weights. -/
@[expose] noncomputable def weightSub :
    Hom (Space.product weightSpace weightSpace) weightSpace where
  toFun := fun point => ENNReal.sub point.1 point.2
  map_random := by
    intro random accepted
    exact ((ENNRealMeasurable.of_measurableMap accepted.1).sub
      (ENNRealMeasurable.of_measurableMap accepted.2)).measurableMap

/-- Binding against scaled copies of one law integrates the scale. -/
@[trust_claim] theorem bind_scale_weight {domain : Space.{0, u} realSource}
    {codomain : Space.{0, v} realSource} (law : Law domain) (density : Hom domain weightSpace)
    (other : Law codomain) :
    bind law (Hom.comp (scale codomain)
        (Space.pair density (Hom.constant domain (object codomain) other))) =
      scale codomain (lintegral law.val density, other) := by
  rw [← bind_weight, bind_const, mass_weight]

/-- A constant scale factors out of a bind. -/
@[trust_claim] theorem bind_scale_constant {domain : Space.{0, u} realSource}
    {codomain : Space.{0, v} realSource} (law : Law domain) (factor : ENNReal)
    (kernel : Hom domain (object codomain)) :
    bind law (Hom.comp (scale codomain)
        (Space.pair (Hom.constant domain weightSpace factor) kernel)) =
      scale codomain (factor, bind law kernel) := by
  rw [← bind_weight, weight_const, ← scale_bind]

/-- Outcomes of a swap: an accepted payload, or a left point paired with a
right point. -/
abbrev Swapped (pairs : Space.{0, u} realSource) (left : Space.{0, v} realSource)
    (right : Space.{0, w} realSource) : Space realSource :=
  Space.sum pairs (Space.product left right)

/-- Two draws from a weighted coupling. -/
abbrev Draws (pairs : Space.{0, u} realSource) (left : Space.{0, v} realSource)
    (right : Space.{0, w} realSource) : Space realSource :=
  Space.product (Weighted pairs left right) (Weighted pairs left right)

namespace Payload

variable {pairs : Space.{0, u} realSource} {left : Space.{0, v} realSource}
  {right : Space.{0, w} realSource} (payload : Payload pairs left right)

/-- The left point of a swap outcome. -/
@[expose] def swappedFirst : Hom (Swapped pairs left right) left :=
  Space.copair payload.first (Space.first left right)

/-- The right point of a swap outcome. -/
@[expose] def swappedSecond : Hom (Swapped pairs left right) right :=
  Space.copair payload.second (Space.second left right)

/-- The cross weight `α(r)·β(s)` of two draws `(r, s)`. -/
@[expose] noncomputable def crossWeight : Hom (Draws pairs left right) weightSpace :=
  Hom.comp weightMul (Space.productMap payload.leftWeightAt payload.rightWeightAt)

/-- The accepted weight `min(α(r)·β(s), α(s)·β(r))`. -/
@[expose] noncomputable def acceptWeight : Hom (Draws pairs left right) weightSpace :=
  Hom.comp weightMin (Space.pair payload.crossWeight
    (Hom.comp payload.crossWeight
      (Space.swap (Weighted pairs left right) (Weighted pairs left right))))

/-- The rejected weight `α(r)·β(s) − min(α(r)·β(s), α(s)·β(r))`. -/
@[expose] noncomputable def rejectWeight : Hom (Draws pairs left right) weightSpace :=
  Hom.comp weightSub (Space.pair payload.crossWeight payload.acceptWeight)

/-- The accepted outcome of a first draw: its payload, or the zero law when it
has none. Its weight is zero there, so no missing payload is read. -/
@[expose] noncomputable def acceptPoint :
    Hom (Weighted pairs left right) (object (Swapped pairs left right)) :=
  Space.copair
    (Hom.comp (unit (Swapped pairs left right)) (Space.inl pairs (Space.product left right)))
    (Hom.constant (Space.sum left right) (object (Swapped pairs left right))
      (zero (Swapped pairs left right)))

/-- The rejected outcome of two draws: the first's left point with the
second's right point. A missing point gives the zero law. -/
@[expose] noncomputable def splitPoint :
    Hom (Draws pairs left right) (object (Swapped pairs left right)) :=
  Hom.comp (map (Space.inr pairs (Space.product left right)))
    (Hom.comp (product left right) (Space.productMap payload.leftPoint payload.rightPoint))

/-- The swap's kernel at two draws: the accepted outcome with the accepted
weight, plus the split outcome with the rejected weight. -/
@[expose] noncomputable def swapKernel :
    Hom (Draws pairs left right) (object (Swapped pairs left right)) :=
  addFamily
    (Hom.comp (scale (Swapped pairs left right)) (Space.pair payload.acceptWeight
      (Hom.comp acceptPoint
        (Space.first (Weighted pairs left right) (Weighted pairs left right)))))
    (Hom.comp (scale (Swapped pairs left right)) (Space.pair payload.rejectWeight payload.splitPoint))

/-- The swap coupling: two independent draws, then the swap kernel. -/
@[expose] noncomputable def swap :
    Hom (object (Weighted pairs left right)) (object (Swapped pairs left right)) :=
  Hom.comp (extend payload.swapKernel)
    (Hom.comp (product (Weighted pairs left right) (Weighted pairs left right))
      (Space.pair (Hom.identity _) (Hom.identity _)))

@[trust_claim] theorem swap_apply (law : Law (Weighted pairs left right)) :
    payload.swap law =
      bind (product (Weighted pairs left right) (Weighted pairs left right) (law, law))
        payload.swapKernel := rfl

/-! ### Weight arithmetic -/

@[trust_claim] theorem acceptWeight_swap (first second : (Weighted pairs left right).Carrier) :
    payload.acceptWeight (second, first) = payload.acceptWeight (first, second) := by
  change ENNReal.min (payload.crossWeight (second, first)) (payload.crossWeight (first, second)) =
    ENNReal.min (payload.crossWeight (first, second)) (payload.crossWeight (second, first))
  rcases ENNReal.le_total (payload.crossWeight (second, first))
      (payload.crossWeight (first, second)) with included | included
  · rw [ENNReal.min_eq_left included, ENNReal.min_eq_right included]
  · rw [ENNReal.min_eq_right included, ENNReal.min_eq_left included]

@[trust_claim] theorem acceptWeight_le (draws : (Draws pairs left right).Carrier) :
    ENNReal.le (payload.acceptWeight draws) (payload.crossWeight draws) :=
  ENNReal.min_le_left _ _

@[trust_claim] theorem acceptWeight_add_rejectWeight (draws : (Draws pairs left right).Carrier) :
    ENNReal.add (payload.acceptWeight draws) (payload.rejectWeight draws) =
      payload.crossWeight draws := by
  change ENNReal.add (payload.acceptWeight draws)
    (ENNReal.sub (payload.crossWeight draws) (payload.acceptWeight draws)) = _
  rw [ENNReal.add_comm]
  exact ENNReal.sub_add_cancel (payload.acceptWeight_le draws)

/-- A cross weight of zero leaves no accepted and no rejected weight. -/
theorem weights_of_cross_zero {draws : (Draws pairs left right).Carrier}
    (vanishes : payload.crossWeight draws = ENNReal.zero) :
    payload.acceptWeight draws = ENNReal.zero ∧ payload.rejectWeight draws = ENNReal.zero := by
  have accepted : payload.acceptWeight draws = ENNReal.zero :=
    ENNReal.eq_zero_of_le_zero (vanishes ▸ payload.acceptWeight_le draws)
  refine ⟨accepted, ?_⟩
  change ENNReal.sub (payload.crossWeight draws) (payload.acceptWeight draws) = ENNReal.zero
  rw [vanishes, accepted, ENNReal.sub_zero]

/-- A first draw with no payload is never accepted. -/
@[trust_claim] theorem acceptWeight_unpaired (point : (Space.sum left right).Carrier)
    (second : (Weighted pairs left right).Carrier) :
    payload.acceptWeight (Sum.inr point, second) = ENNReal.zero := by
  rcases point with point | point
  · change ENNReal.min (payload.crossWeight (Sum.inr (Sum.inl point), second))
      (ENNReal.mul (payload.leftWeightAt second) ENNReal.zero) = ENNReal.zero
    rw [ENNReal.mul_zero]
    exact ENNReal.min_eq_right (ENNReal.zero_le _)
  · exact (payload.weights_of_cross_zero (draws := (Sum.inr (Sum.inr point), second))
      (ENNReal.zero_mul _)).1

/-- The rejected weight already accounts for the mass of the first draw's
left point. -/
@[trust_claim] theorem rejectWeight_mul_mass_left (draws : (Draws pairs left right).Carrier) :
    ENNReal.mul (payload.rejectWeight draws) (mass left (payload.leftPoint draws.1)) =
      payload.rejectWeight draws := by
  obtain ⟨first, second⟩ := draws
  rcases first with point | point | point
  · exact (congrArg (ENNReal.mul _) (mass_pure (payload.first point))).trans (ENNReal.mul_one _)
  · exact (congrArg (ENNReal.mul _) (mass_pure point)).trans (ENNReal.mul_one _)
  · rw [(payload.weights_of_cross_zero (draws := (Sum.inr (Sum.inr point), second))
      (ENNReal.zero_mul _)).2]
    exact ENNReal.zero_mul _

/-- The rejected weight already accounts for the mass of the second draw's
right point. -/
@[trust_claim] theorem rejectWeight_mul_mass_right (draws : (Draws pairs left right).Carrier) :
    ENNReal.mul (payload.rejectWeight draws) (mass right (payload.rightPoint draws.2)) =
      payload.rejectWeight draws := by
  obtain ⟨first, second⟩ := draws
  rcases second with point | point | point
  · exact (congrArg (ENNReal.mul _) (mass_pure (payload.second point))).trans (ENNReal.mul_one _)
  · rw [(payload.weights_of_cross_zero (draws := (first, Sum.inr (Sum.inl point)))
      (ENNReal.mul_zero _)).2]
    exact ENNReal.zero_mul _
  · exact (congrArg (ENNReal.mul _) (mass_pure point)).trans (ENNReal.mul_one _)

/-- Two laws scaled by the accepted weight agree when they agree wherever the
first draw has a payload. -/
theorem scale_accept_congr {target : Space.{0, t} realSource}
    (draws : (Draws pairs left right).Carrier) {first second : Law target}
    (same : ∀ point, draws.1 = Sum.inl point → first = second) :
    scale target (payload.acceptWeight draws, first) =
      scale target (payload.acceptWeight draws, second) := by
  obtain ⟨initial, other⟩ := draws
  rcases initial with point | point
  · rw [same point rfl]
  · rw [payload.acceptWeight_unpaired point other, scale_zero, scale_zero]

/-! ### Marginals -/

/-- Pushing the swap kernel to its left points leaves the first draw's left
point with the cross weight. -/
@[trust_claim] theorem map_first_swapKernel :
    Hom.comp (map payload.swappedFirst) payload.swapKernel =
      Hom.comp (scale left) (Space.pair payload.crossWeight
        (Hom.comp payload.leftPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right)))) := by
  have accepted : Hom.comp (map payload.swappedFirst)
      (Hom.comp (scale (Swapped pairs left right)) (Space.pair payload.acceptWeight
        (Hom.comp acceptPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right))))) =
      Hom.comp (scale left) (Space.pair payload.acceptWeight
        (Hom.comp payload.leftPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right)))) := by
    apply Hom.ext
    intro draws
    change map payload.swappedFirst (scale (Swapped pairs left right)
        (payload.acceptWeight draws, acceptPoint draws.1)) =
      scale left (payload.acceptWeight draws, payload.leftPoint draws.1)
    rw [scale_natural]
    exact payload.scale_accept_congr draws fun point equal => by
      rw [equal]
      exact map_pure _ _
  have rejected : Hom.comp (map payload.swappedFirst)
      (Hom.comp (scale (Swapped pairs left right))
        (Space.pair payload.rejectWeight payload.splitPoint)) =
      Hom.comp (scale left) (Space.pair payload.rejectWeight
        (Hom.comp payload.leftPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right)))) := by
    apply Hom.ext
    intro draws
    have through : Hom.comp payload.swappedFirst (Space.inr pairs (Space.product left right)) =
        Space.first left right := Hom.ext fun _ => rfl
    have pushed : Hom.comp (map payload.swappedFirst) (map (Space.inr pairs (Space.product left right)))
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2)) =
        map (Space.first left right)
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2)) := by
      rw [← map_comp, through]
    change map payload.swappedFirst (scale (Swapped pairs left right)
        (payload.rejectWeight draws, map (Space.inr pairs (Space.product left right))
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2)))) =
      scale left (payload.rejectWeight draws, payload.leftPoint draws.1)
    rw [scale_natural]
    change scale left (payload.rejectWeight draws,
        (Hom.comp (map payload.swappedFirst) (map (Space.inr pairs (Space.product left right))))
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2))) = _
    rw [pushed, product_first, scale_scale, payload.rejectWeight_mul_mass_right]
  unfold swapKernel
  rw [map_addFamily, accepted, rejected]
  apply Hom.ext
  intro draws
  rw [addFamily_scale, payload.acceptWeight_add_rejectWeight]
  rfl

/-- Pushing the swap kernel to its right points leaves the first draw's right
point with the accepted weight and the second draw's right point with the
rejected weight. -/
@[trust_claim] theorem map_second_swapKernel :
    Hom.comp (map payload.swappedSecond) payload.swapKernel =
      addFamily
        (Hom.comp (scale right) (Space.pair payload.acceptWeight
          (Hom.comp payload.rightPoint
            (Space.first (Weighted pairs left right) (Weighted pairs left right)))))
        (Hom.comp (scale right) (Space.pair payload.rejectWeight
          (Hom.comp payload.rightPoint
            (Space.second (Weighted pairs left right) (Weighted pairs left right))))) := by
  have accepted : Hom.comp (map payload.swappedSecond)
      (Hom.comp (scale (Swapped pairs left right)) (Space.pair payload.acceptWeight
        (Hom.comp acceptPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right))))) =
      Hom.comp (scale right) (Space.pair payload.acceptWeight
        (Hom.comp payload.rightPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right)))) := by
    apply Hom.ext
    intro draws
    change map payload.swappedSecond (scale (Swapped pairs left right)
        (payload.acceptWeight draws, acceptPoint draws.1)) =
      scale right (payload.acceptWeight draws, payload.rightPoint draws.1)
    rw [scale_natural]
    exact payload.scale_accept_congr draws fun point equal => by
      rw [equal]
      exact map_pure _ _
  have rejected : Hom.comp (map payload.swappedSecond)
      (Hom.comp (scale (Swapped pairs left right))
        (Space.pair payload.rejectWeight payload.splitPoint)) =
      Hom.comp (scale right) (Space.pair payload.rejectWeight
        (Hom.comp payload.rightPoint
          (Space.second (Weighted pairs left right) (Weighted pairs left right)))) := by
    apply Hom.ext
    intro draws
    have through : Hom.comp payload.swappedSecond (Space.inr pairs (Space.product left right)) =
        Space.second left right := Hom.ext fun _ => rfl
    have pushed : Hom.comp (map payload.swappedSecond) (map (Space.inr pairs (Space.product left right)))
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2)) =
        map (Space.second left right)
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2)) := by
      rw [← map_comp, through]
    change map payload.swappedSecond (scale (Swapped pairs left right)
        (payload.rejectWeight draws, map (Space.inr pairs (Space.product left right))
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2)))) =
      scale right (payload.rejectWeight draws, payload.rightPoint draws.2)
    rw [scale_natural]
    change scale right (payload.rejectWeight draws,
        (Hom.comp (map payload.swappedSecond) (map (Space.inr pairs (Space.product left right))))
          (product left right (payload.leftPoint draws.1, payload.rightPoint draws.2))) = _
    rw [pushed, product_second, scale_scale, payload.rejectWeight_mul_mass_left]
  unfold swapKernel
  rw [map_addFamily, accepted, rejected]

/-- The swap's left law is the left law scaled by the right mass. -/
@[trust_claim] theorem swap_first (law : Law (Weighted pairs left right)) :
    map payload.swappedFirst (payload.swap law) =
      scale left (mass right (payload.rightLaw law), payload.leftLaw law) := by
  rw [swap_apply, map_bind, payload.map_first_swapKernel, product_bind, payload.mass_rightLaw]
  have inner : bindContext
      (Hom.constant (Weighted pairs left right) (object (Weighted pairs left right)) law)
      (Hom.comp (scale left) (Space.pair payload.crossWeight
        (Hom.comp payload.leftPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right))))) =
      Hom.comp (scale left) (Space.pair
        (Hom.constant (Weighted pairs left right) weightSpace
          (lintegral law.val payload.rightWeightAt))
        payload.leftKernel) := by
    apply Hom.ext
    intro first
    rw [bindContext_apply]
    have pointwise : Space.curry (Hom.comp (scale left) (Space.pair payload.crossWeight
        (Hom.comp payload.leftPoint
          (Space.first (Weighted pairs left right) (Weighted pairs left right))))) first =
        Hom.comp (scale left) (Space.pair payload.rightWeightAt
          (Hom.constant (Weighted pairs left right) (object left) (payload.leftKernel first))) := by
      apply Hom.ext
      intro second
      change scale left (ENNReal.mul (payload.leftWeightAt first) (payload.rightWeightAt second),
          payload.leftPoint first) =
        scale left (payload.rightWeightAt second,
          scale left (payload.leftWeightAt first, payload.leftPoint first))
      rw [scale_scale, ENNReal.mul_comm]
    rw [pointwise]
    exact bind_scale_weight law payload.rightWeightAt (payload.leftKernel first)
  rw [inner, bind_scale_constant, leftLaw_apply]

/-- The swap's right law is the right law scaled by the left mass. -/
@[trust_claim] theorem swap_second (law : Law (Weighted pairs left right)) :
    map payload.swappedSecond (payload.swap law) =
      scale right (mass left (payload.leftLaw law), payload.rightLaw law) := by
  let joint := product (Weighted pairs left right) (Weighted pairs left right) (law, law)
  let draws := Space.first (Weighted pairs left right) (Weighted pairs left right)
  let others := Space.second (Weighted pairs left right) (Weighted pairs left right)
  have symmetric : bind joint (Hom.comp (scale right)
        (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint draws))) =
      bind joint (Hom.comp (scale right)
        (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint others))) := by
    have exchanged : map (Space.swap (Weighted pairs left right) (Weighted pairs left right)) joint =
        joint := product_swap law law
    conv => lhs; rw [← exchanged]
    rw [bind_map]
    apply congrArg (bind joint)
    apply Hom.ext
    intro pair
    change scale right (payload.acceptWeight (pair.2, pair.1), payload.rightPoint pair.2) =
      scale right (payload.acceptWeight pair, payload.rightPoint pair.2)
    rw [payload.acceptWeight_swap]
    rfl
  have combined : bind joint (addFamily
        (Hom.comp (scale right) (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint draws)))
        (Hom.comp (scale right) (Space.pair payload.rejectWeight (Hom.comp payload.rightPoint others)))) =
      bind joint (Hom.comp (scale right)
        (Space.pair payload.crossWeight (Hom.comp payload.rightPoint others))) := by
    have split := congrArg (fun morphism => morphism joint)
      (extend_addFamily
        (Hom.comp (scale right) (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint draws)))
        (Hom.comp (scale right) (Space.pair payload.rejectWeight (Hom.comp payload.rightPoint others))))
    have merged := congrArg (fun morphism => morphism joint)
      (extend_addFamily
        (Hom.comp (scale right) (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint others)))
        (Hom.comp (scale right) (Space.pair payload.rejectWeight (Hom.comp payload.rightPoint others))))
    change bind joint _ = addFamily _ _ joint at split
    change bind joint _ = addFamily _ _ joint at merged
    rw [split]
    have parts : addFamily
          (extend (Hom.comp (scale right)
            (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint draws))))
          (extend (Hom.comp (scale right)
            (Space.pair payload.rejectWeight (Hom.comp payload.rightPoint others)))) joint =
        addFamily
          (extend (Hom.comp (scale right)
            (Space.pair payload.acceptWeight (Hom.comp payload.rightPoint others))))
          (extend (Hom.comp (scale right)
            (Space.pair payload.rejectWeight (Hom.comp payload.rightPoint others)))) joint := by
      apply Law.ext
      rw [addFamily_val, addFamily_val]
      exact congrArg (fun first => Measure.add first.val _) symmetric
    rw [parts, ← merged]
    apply congrArg (bind joint)
    apply Hom.ext
    intro pair
    rw [addFamily_scale, payload.acceptWeight_add_rejectWeight]
    rfl
  rw [swap_apply, map_bind, payload.map_second_swapKernel]
  change bind joint _ = _
  rw [combined, product_bind, payload.mass_leftLaw]
  have inner : bindContext
      (Hom.constant (Weighted pairs left right) (object (Weighted pairs left right)) law)
      (Hom.comp (scale right) (Space.pair payload.crossWeight (Hom.comp payload.rightPoint others))) =
      Hom.comp (scale right) (Space.pair payload.leftWeightAt
        (Hom.constant (Weighted pairs left right) (object right) (payload.rightLaw law))) := by
    apply Hom.ext
    intro first
    rw [bindContext_apply]
    have pointwise : Space.curry (Hom.comp (scale right)
        (Space.pair payload.crossWeight (Hom.comp payload.rightPoint others))) first =
        Hom.comp (scale right) (Space.pair
          (Hom.constant (Weighted pairs left right) weightSpace (payload.leftWeightAt first))
          payload.rightKernel) := by
      apply Hom.ext
      intro second
      change scale right (ENNReal.mul (payload.leftWeightAt first) (payload.rightWeightAt second),
          payload.rightPoint second) =
        scale right (payload.leftWeightAt first,
          scale right (payload.rightWeightAt second, payload.rightPoint second))
      rw [scale_scale]
    rw [pointwise]
    exact bind_scale_constant law (payload.leftWeightAt first) payload.rightKernel
  rw [inner]
  exact bind_scale_weight law payload.leftWeightAt (payload.rightLaw law)

/-- The swap's mass is the product of the two side masses. -/
@[trust_claim] theorem mass_swap (law : Law (Weighted pairs left right)) :
    mass (Swapped pairs left right) (payload.swap law) =
      ENNReal.mul (mass left (payload.leftLaw law)) (mass right (payload.rightLaw law)) := by
  rw [← mass_map payload.swappedFirst, payload.swap_first, mass_scale, ENNReal.mul_comm]

/-- The swap's law on a measurable set: the accepted payloads with the accepted
weight plus the split pairs with the rejected weight, integrated over the two
draws. The disagreement of a swap is this law on the set where its two sides
differ. -/
@[trust_claim] theorem swap_val (law : Law (Weighted pairs left right))
    {region : Set (Swapped pairs left right).Carrier}
    (measurable : (Swapped pairs left right).toMeasurable.Measurable region) :
    (payload.swap law).val region =
      lintegral (product (Weighted pairs left right) (Weighted pairs left right) (law, law)).val
        (fun draws => ENNReal.add
          (ENNReal.mul (payload.acceptWeight draws) ((acceptPoint draws.1).val region))
          (ENNReal.mul (payload.rejectWeight draws) ((payload.splitPoint draws).val region))) := by
  rw [swap_apply, bind_val, Measure.bind_apply _ _ @measurable]
  apply lintegral_congr
  intro draws
  change (payload.swapKernel draws).val region = _
  unfold swapKernel
  rw [addFamily_val, Measure.add_apply_measurable _ _ @measurable]
  change ENNReal.add
      ((scale (Swapped pairs left right)
        (payload.acceptWeight draws, acceptPoint draws.1)).val region)
      ((scale (Swapped pairs left right)
        (payload.rejectWeight draws, payload.splitPoint draws)).val region) = _
  rw [scale_val, scale_val, Measure.smul_apply_measurable _ _ @measurable,
    Measure.smul_apply_measurable _ _ @measurable]

/-! ### The diagonal -/

/-- Two payloads that cross with equal weights reject nothing, so the swap
keeps the first payload. -/
@[trust_claim] theorem swapKernel_cross {point other : pairs.Carrier}
    (cross : payload.crossWeight (Sum.inl other, Sum.inl point) =
      payload.crossWeight (Sum.inl point, Sum.inl other)) :
    payload.swapKernel (Sum.inl point, Sum.inl other) =
      scale (Swapped pairs left right)
        (payload.acceptWeight (Sum.inl point, Sum.inl other),
          pure (Swapped pairs left right) (Sum.inl point)) := by
  have rejected : payload.rejectWeight (Sum.inl point, Sum.inl other) = ENNReal.zero := by
    change ENNReal.sub (payload.crossWeight (Sum.inl point, Sum.inl other))
      (ENNReal.min (payload.crossWeight (Sum.inl point, Sum.inl other))
        (payload.crossWeight (Sum.inl other, Sum.inl point))) = ENNReal.zero
    rw [cross, ENNReal.min_eq_left (ENNReal.le_refl _), ENNReal.sub_self]
  apply Law.ext
  unfold swapKernel
  rw [addFamily_val]
  change Measure.add
      (scale (Swapped pairs left right)
        (payload.acceptWeight (Sum.inl point, Sum.inl other),
          acceptPoint (left := left) (right := right) (Sum.inl point))).val
      (scale (Swapped pairs left right)
        (payload.rejectWeight (Sum.inl point, Sum.inl other),
          payload.splitPoint (Sum.inl point, Sum.inl other))).val =
    (scale (Swapped pairs left right)
      (payload.acceptWeight (Sum.inl point, Sum.inl other),
        acceptPoint (left := left) (right := right) (Sum.inl point))).val
  rw [rejected, scale_zero, zero_val, Measure.add_zero]

/-- Payloads with equal side weights cross with equal weights. -/
@[trust_claim] theorem crossWeight_equal {point other : pairs.Carrier}
    (pointEqual : payload.leftWeight point = payload.rightWeight point)
    (otherEqual : payload.leftWeight other = payload.rightWeight other) :
    payload.crossWeight (Sum.inl other, Sum.inl point) =
      payload.crossWeight (Sum.inl point, Sum.inl other) := by
  change ENNReal.mul (payload.leftWeight other) (payload.rightWeight point) =
    ENNReal.mul (payload.leftWeight point) (payload.rightWeight other)
  rw [pointEqual, otherEqual]
  exact ENNReal.mul_comm _ _

/-- The swap of a Dirac law at a payload keeps the payload, scaled by the
product of its side weights. -/
@[trust_claim] theorem swap_pure (point : pairs.Carrier) :
    payload.swap (pure (Weighted pairs left right) (Sum.inl point)) =
      scale (Swapped pairs left right)
        (ENNReal.mul (payload.leftWeight point) (payload.rightWeight point),
          pure (Swapped pairs left right) (Sum.inl point)) := by
  have accepted : payload.acceptWeight (Sum.inl point, Sum.inl point) =
      ENNReal.mul (payload.leftWeight point) (payload.rightWeight point) := by
    change ENNReal.min (ENNReal.mul (payload.leftWeight point) (payload.rightWeight point))
      (ENNReal.mul (payload.leftWeight point) (payload.rightWeight point)) = _
    exact ENNReal.min_eq_left (ENNReal.le_refl _)
  rw [swap_apply]
  refine ((congrArg (fun joint => bind joint payload.swapKernel)
    (product_pure (left := Weighted pairs left right) (right := Weighted pairs left right)
      (Sum.inl point) (Sum.inl point))).trans
    (pure_bind (domain := Draws pairs left right) _ payload.swapKernel)).trans ?_
  refine (payload.swapKernel_cross (point := point) (other := point) rfl).trans ?_
  exact congrArg (fun weight => scale (Swapped pairs left right)
    (weight, pure (Swapped pairs left right) (Sum.inl point))) accepted

/-- Drawing from payloads with equal side weights accepts the first draw's
payload: the swap is concentrated on accepted payloads. -/
@[trust_claim] theorem swap_concentrated (law : Law (Weighted pairs left right))
    {holds : pairs.Carrier → Prop}
    (equal : Concentrated law fun outcome => ∃ point, outcome = Sum.inl point ∧
      payload.leftWeight point = payload.rightWeight point ∧ holds point) :
    Concentrated (payload.swap law) fun outcome => ∃ point, outcome = Sum.inl point ∧ holds point := by
  rw [swap_apply]
  apply concentrated_bind_on
  apply concentrated_product equal equal
  rintro _ _ ⟨point, rfl, pointEqual, pointHolds⟩ ⟨other, rfl, otherEqual, -⟩
  show Concentrated (payload.swapKernel (Sum.inl point, Sum.inl other)) _
  rw [payload.swapKernel_cross (payload.crossWeight_equal pointEqual otherEqual)]
  exact concentrated_scale _ (concentrated_pure _ ⟨point, rfl, pointHolds⟩)

end Payload

end

end Probability.QuasiBorel.SFinite
