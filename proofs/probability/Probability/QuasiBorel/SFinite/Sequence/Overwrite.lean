module

public import Probability.QuasiBorel.SFinite.Sequence
public import Probability.QuasiBorel.SFinite.Product.Marginal
public import Probability.QuasiBorel.SFinite.Probability.Sequence

set_option autoImplicit false

/-!
# Overwriting one coordinate of an independent product

Drawing a fresh value from one coordinate's law, independently of an
independent tuple, and writing it over that coordinate gives the tuple's law
again (`sequence_overwrite`), when that coordinate's law has mass one: the
value written over is discarded, and its law's mass with it. The other
coordinates' laws are arbitrary s-finite laws.

So a tuple with one coordinate held at a value drawn from that coordinate's
law is the tuple: the fact a conditional population rests on, since the held
lane of a conditional draw is distributed as any other lane.

The proof moves the fresh draw past the head of the tuple
(`product_exchange`, from associativity and symmetry of the product) and
recurs on the tail.
-/

namespace Probability.QuasiBorel.SFinite

public section

open Probability.Measure hiding Space

variable {domain space : Space realSource}

/-- Write a value over one coordinate of a tuple. -/
@[expose] def overwrite (space : Space realSource) (count : Nat) (lane : Fin count) :
    Hom (Space.product space (Space.pi fun _ : Fin count => space))
      (Space.pi fun _ : Fin count => space) where
  toFun := fun pair index => if index = lane then pair.1 else pair.2 index
  map_random := by
    intro random accepted index
    by_cases here : index = lane
    · simp only [ite_eq_left here]
      exact accepted.1
    · simp only [ite_eq_right here]
      exact accepted.2 index

/-- Exchange the outer value of a nested pair with the inner first one. -/
@[expose] def exchange (first second third : Space realSource) :
    Hom (Space.product first (Space.product second third))
      (Space.product second (Space.product first third)) :=
  Space.pair (Hom.comp (Space.first second third) (Space.second first (Space.product second third)))
    (Space.pair (Space.first first (Space.product second third))
      (Hom.comp (Space.second second third) (Space.second first (Space.product second third))))

/-- Mapping twice maps the composite. -/
theorem map_comp_apply {first second third : Space realSource} (after : Hom second third)
    (before : Hom first second) (law : Law first) :
    map after (map before law) = map (Hom.comp after before) law :=
  (congrArg (fun morphism : Hom (object first) (object third) => morphism law)
    (map_comp after before)).symm

/-- Mapping the identity keeps a law. -/
theorem map_id_apply {first : Space realSource} (law : Law first) :
    map (Hom.identity first) law = law :=
  congrArg (fun morphism : Hom (object first) (object first) => morphism law) (map_id first)

/-- Independent draws exchange: the outer law of a nested product moves inside
the first inner one. -/
theorem product_exchange {first second third : Space realSource} (outer : Law first)
    (inner : Law second) (last : Law third) :
    map (exchange first second third)
        (product first (Space.product second third) (outer, product second third (inner, last))) =
      product second (Space.product first third) (inner, product first third (outer, last)) := by
  rw [← product_associate outer inner last, map_comp_apply]
  have shape : Hom.comp (exchange first second third) (Space.associate first second third) =
      Hom.comp (Space.associate second first third)
        (Space.productMap (Space.swap first second) (Hom.identity third)) :=
    Hom.ext fun _ => rfl
  rw [shape, ← map_comp_apply, product_natural, product_swap, map_id_apply, product_associate]

private theorem overwrite_zero (count : Nat) :
    Hom.comp (overwrite space (count + 1) 0)
        (Space.productMap (Hom.identity space) (cons space count)) =
      Hom.comp (cons space count)
        (Space.productMap (Hom.identity space)
          (Space.second space (Space.pi fun _ : Fin count => space))) := by
  apply Hom.ext
  intro point
  funext index
  refine Fin.cases ?_ (fun inner => ?_) index
  · show (if (0 : Fin (count + 1)) = 0 then point.1 else point.2.1) = point.1
    exact ite_eq_left rfl
  · show (if inner.succ = (0 : Fin (count + 1)) then point.1 else point.2.2 inner) =
      point.2.2 inner
    exact ite_eq_right (Fin.succ_ne_zero inner)

private theorem overwrite_succ (count : Nat) (lane : Fin count) :
    Hom.comp (overwrite space (count + 1) lane.succ)
        (Space.productMap (Hom.identity space) (cons space count)) =
      Hom.comp (cons space count)
        (Hom.comp (Space.productMap (Hom.identity space) (overwrite space count lane))
          (exchange space space (Space.pi fun _ : Fin count => space))) := by
  apply Hom.ext
  intro point
  funext index
  refine Fin.cases ?_ (fun inner => ?_) index
  · show (if (0 : Fin (count + 1)) = lane.succ then point.1 else point.2.1) = point.2.1
    exact ite_eq_right (Fin.succ_ne_zero lane).symm
  · show (if inner.succ = lane.succ then point.1 else point.2.2 inner) =
      if inner = lane then point.1 else point.2.2 inner
    by_cases here : inner = lane
    · rw [ite_eq_left here, ite_eq_left (congrArg Fin.succ here)]
    · rw [ite_eq_right here, ite_eq_right fun same => here (Fin.succ_inj.mp same)]

/-- A fresh draw from one coordinate's law, written over that coordinate of an
independent tuple, leaves the tuple's law, when that law has mass one. -/
theorem sequence_overwrite :
    (count : Nat) → (family : Fin count → Hom domain (object space)) →
      (point : domain.Carrier) → (lane : Fin count) →
      Measure.IsProbability (family lane point).val →
      map (overwrite space count lane)
          (product space (Space.pi fun _ : Fin count => space)
            (family lane point, sequence count family point)) =
        sequence count family point
  | 0, _, _, lane, _ => lane.elim0
  | count + 1, family, point, lane, normalized => by
      revert normalized
      refine Fin.cases (fun normalized => ?_) (fun inner normalized => ?_) lane
      · rw [sequence_succ]
        have natural := product_natural (Hom.identity space) (cons space count) (family 0 point)
          (product space (Space.pi fun _ : Fin count => space)
            (family 0 point, sequence count (fun index => family index.succ) point))
        rw [map_id_apply] at natural
        rw [← natural, map_comp_apply, overwrite_zero, ← map_comp_apply, product_natural, map_id_apply,
          product_second_probability _ _ normalized]
      · rw [sequence_succ]
        have natural := product_natural (Hom.identity space) (cons space count)
          (family inner.succ point)
          (product space (Space.pi fun _ : Fin count => space)
            (family 0 point, sequence count (fun index => family index.succ) point))
        rw [map_id_apply] at natural
        rw [← natural, map_comp_apply, overwrite_succ, ← map_comp_apply, ← map_comp_apply, product_exchange,
          product_natural, map_id_apply,
          sequence_overwrite count (fun index => family index.succ) point inner normalized]

end

end Probability.QuasiBorel.SFinite

namespace Probability.QuasiBorel.Probability

public section

variable {domain space : Space SFinite.realSource}

/-- For probability laws: a fresh draw from one coordinate's law, written over
that coordinate of an independent tuple, leaves the tuple's law. -/
theorem sequence_overwrite (count : Nat) (family : Fin count → Hom domain (object space))
    (point : domain.Carrier) (lane : Fin count) :
    map (SFinite.overwrite space count lane)
        (product space (Space.pi fun _ : Fin count => space)
          (family lane point, sequence count family point)) =
      sequence count family point := by
  apply SFinite.ofProbability_injective
  rw [SFinite.ofProbability_map, ofProbability_product, ofProbability_sequence]
  exact SFinite.sequence_overwrite count
    (fun index => Hom.comp (SFinite.ofProbabilityHom space) (family index)) point lane
    (SFinite.ofProbability_probability _)

end

end Probability.QuasiBorel.Probability
