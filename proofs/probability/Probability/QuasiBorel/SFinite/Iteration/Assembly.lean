module

public import Probability.QuasiBorel.SFinite.Iteration.Bounds
public import Probability.QuasiBorel.SFinite.Product.Marginal
public import Probability.QuasiBorel.SFinite.Shortfall
public import Probability.QuasiBorel.Pi
public import Probability.QuasiBorel.SFinite.Restriction
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.QuasiBorel.SFinite.PositiveMap

public section

open Probability.Measure hiding Space
open Probability.Real (ENNReal)

universe u v w z t

variable {X : Space.{0, u} realSource} {Y : Space.{0, v} realSource}
  {U : Space.{0, w} realSource} {V : Space.{0, z} realSource}

@[expose] noncomputable def sigmaCopair {index : Type} {domains : index → Space.{0, w} realSource}
    (branches : ∀ i, PositiveMap X Y (domains i) V) :
    PositiveMap X Y (Space.sigma domains) V where
  operator := fun family => Space.sigmaCopair fun i => (branches i).operator family
  monotone := fun first second below point set measurable =>
    (branches point.1).monotone first second below point.2 set @measurable
  action := fun increments depth => Space.sigmaCopair fun i => (branches i).action increments depth
  causal := by
    intro first second depth agree
    apply Hom.ext
    intro point
    exact congrArg (fun family => family point.2) ((branches point.1).causal first second depth agree)
  prefix_eq := by
    intro increments depth
    apply Hom.ext
    intro point
    apply Law.ext
    apply Measure.ext
    intro set measurable
    change (((branches point.1).operator (prefixSum increments depth)) point.2).val set = _
    rw [(branches point.1).prefix_eq, prefix_apply _ _ point.2 @measurable,
      prefix_apply _ _ point @measurable]
    rfl
  continuous := fun increments point set measurable =>
    (branches point.1).continuous increments point.2 set @measurable

@[expose] noncomputable def product {W : Space.{0, t} realSource}
    (first : PositiveMap X Y U V) (second : PositiveMap X Y U W) :
    PositiveMap X Y U (Space.product V W) :=
  first.bindContext (((second.precomp (Space.first U V)).attach).map
    (Space.productMap (Space.second U V) (Hom.identity W)))

@[trust_claim] theorem product_operator {W : Space.{0, t} realSource}
    (first : PositiveMap X Y U V) (second : PositiveMap X Y U W)
    (family : FamilyHom X Y) (input : U.Carrier) :
    (first.product second).operator family input =
      SFinite.product V W (first.operator family input, second.operator family input) := by
  rw [product, bindContext_operator, SFinite.bindContext_apply, SFinite.product_apply]
  apply SFinite.bind_congr rfl
  intro value
  have natural := strength_natural (Space.second U V) (Hom.identity W) (input, value)
    (second.operator family input)
  rw [map_id] at natural
  simpa only [Hom.comp_apply, Hom.identity, Space.first, Space.second, Space.pair,
    Space.curry, Space.swap, map, attach, precomp, Hom.comp] using natural

@[trust_claim] theorem massBound_constant (family : FamilyHom U V)
    (bounded : MassBound family) (input : FamilyHom X Y) :
    MassBound ((constant X Y family).operator input) := bounded

@[trust_claim] theorem massBound_map {W : Space.{0, t} realSource}
    (operator : PositiveMap X Y U V) (function : Hom V W) (family : FamilyHom X Y)
    (bounded : MassBound (operator.operator family)) :
    MassBound ((operator.map function).operator family) := by
  intro input
  change ENNReal.le (mass W (SFinite.map function (operator.operator family input))) ENNReal.one
  rw [mass_map]
  exact bounded input

@[trust_claim] theorem massBound_product {W : Space.{0, t} realSource}
    (first : PositiveMap X Y U V) (second : PositiveMap X Y U W) (family : FamilyHom X Y)
    (firstBound : MassBound (first.operator family)) (secondBound : MassBound (second.operator family)) :
    MassBound ((first.product second).operator family) := by
  intro input
  rw [product_operator]
  change ENNReal.le (mass (Space.product V W)
    (SFinite.product V W (first.operator family input, second.operator family input))) ENNReal.one
  rw [mass_product]
  exact ENNReal.le_trans (ENNReal.mul_le_mul (firstBound input) (secondBound input))
    (by rw [ENNReal.one_mul]; exact ENNReal.le_refl _)

@[trust_claim] theorem massBound_precomp {W : Space.{0, t} realSource}
    (operator : PositiveMap X Y U V) (function : Hom W U) (family : FamilyHom X Y)
    (bounded : MassBound (operator.operator family)) :
    MassBound ((operator.precomp function).operator family) :=
  fun input => bounded (function input)

@[trust_claim] theorem massBound_compose {W : Space.{0, t} realSource}
    (first : PositiveMap X Y U V) (second : PositiveMap X Y V W) (family : FamilyHom X Y)
    (firstBound : MassBound (first.operator family)) (secondBound : MassBound (second.operator family)) :
    MassBound ((first.compose second).operator family) := by
  intro input
  exact ENNReal.le_trans (bind_mass_le (first.operator family input)
    (second.operator family) secondBound) (firstBound input)

@[trust_claim] theorem massBound_sigmaCopair
    {index : Type} {domains : index → Space.{0, w} realSource}
    (branches : ∀ i, PositiveMap X Y (domains i) V) (family : FamilyHom X Y)
    (bounded : ∀ i, MassBound ((branches i).operator family)) :
    MassBound ((sigmaCopair branches).operator family) :=
  fun input => bounded input.1 input.2

@[expose] def prepend {count : Nat} (outputs : Fin (count + 1) → Space.{0, z} realSource) :
    Hom (Space.product (outputs 0) (Space.pi fun i : Fin count => outputs i.succ)) (Space.pi outputs) :=
  Space.tuple (fun i => Fin.cases (Space.first _ _)
    (fun tail => Hom.comp (Space.project _ tail) (Space.second _ _)) i)

@[expose] noncomputable def piFin : (count : Nat) →
    (outputs : Fin count → Space.{0, z} realSource) →
    (∀ i, PositiveMap X Y U (outputs i)) → PositiveMap X Y U (Space.pi outputs)
  | 0, outputs, _ => constant X Y (Hom.constant U (object (Space.pi outputs))
      (pure (Space.pi outputs) (fun i => i.elim0)))
  | count + 1, outputs, operators =>
      ((operators 0).product (piFin count (fun i => outputs i.succ)
        (fun i => operators i.succ))).map (prepend outputs)

@[trust_claim] theorem massBound_piFin : ∀ (count : Nat)
    (outputs : Fin count → Space.{0, z} realSource)
    (operators : ∀ i, PositiveMap X Y U (outputs i)) (family : FamilyHom X Y),
    (∀ i, MassBound ((operators i).operator family)) →
    MassBound ((piFin count outputs operators).operator family)
  | 0, outputs, _, _, _ => fun _ => by
      change ENNReal.le (mass _ (pure _ _)) ENNReal.one
      have equal := mass_pure (space := Space.pi outputs) (fun i => i.elim0)
      exact equal.symm ▸ ENNReal.le_refl ENNReal.one
  | count + 1, outputs, operators, family, bounded =>
      massBound_map _ _ family (massBound_product _ _ family (bounded 0)
        (massBound_piFin count (fun i => outputs i.succ) (fun i => operators i.succ)
          family (fun i => bounded i.succ)))

@[trust_claim] theorem piFin_agree : ∀ (count : Nat)
    (outputs : Fin count → Space.{0, z} realSource)
    (operators : ∀ i, PositiveMap X Y U (outputs i))
    (regions : ∀ i, Set (outputs i).Carrier)
    (_measurable : ∀ i, (outputs i).toMeasurable.Measurable (regions i))
    (first second : FamilyHom X Y) (input : U.Carrier),
    (∀ i, AgreeOn (regions i) ((operators i).operator first input) ((operators i).operator second input)) →
    AgreeOn (fun tuple : (Space.pi outputs).Carrier => ∀ i, regions i (tuple i))
      ((piFin count outputs operators).operator first input)
      ((piFin count outputs operators).operator second input)
  | 0, _, _, _, _, _, _, _, _ => fun _ _ _ => rfl
  | count + 1, outputs, operators, regions, measurable, first, second, input, agree => by
      have paired := (agree 0).product
        (piFin_agree count (fun i => outputs i.succ) (fun i => operators i.succ)
          (fun i => regions i.succ) (fun i => measurable i.succ) first second input
          (fun i => agree i.succ)) (measurable 0)
      rw [← product_operator, ← product_operator] at paired
      exact paired.map (prepend outputs) (fun value bounded => ⟨bounded 0, fun i => bounded i.succ⟩)

end

end Probability.QuasiBorel.SFinite.PositiveMap
