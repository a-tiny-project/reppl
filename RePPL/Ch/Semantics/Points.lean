import RePPL.Ch.Semantics.Carrier
import Trust.Claim

/-! # Measurable points

Every point of a first-order carrier is a measurable set. The proof follows the
carrier grammar: products and sums of point-measurable spaces, enumerated
powers, lists read coordinate by coordinate, and injective pullbacks keep
points measurable.
-/

set_option autoImplicit false

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Real

/-- Every point of the space is a measurable set. -/
private def Points {carrier : Type} (space : Space carrier) : Prop :=
  ∀ point, space.Measurable (Set.singleton point)

private theorem product_points {left right : Type} {leftSpace : Space left}
    {rightSpace : Space right} (leftPoints : Points leftSpace) (rightPoints : Points rightSpace) :
    Points (Space.product leftSpace rightSpace) := by
  intro point
  have equal : Set.singleton point =
      Set.product (Set.singleton point.1) (Set.singleton point.2) := by
    apply Set.ext
    intro value
    exact ⟨fun same => by subst same; exact ⟨rfl, rfl⟩, fun both => Prod.ext both.1 both.2⟩
  rw [equal]
  exact Space.product_set_measurable leftSpace rightSpace (leftPoints _) (rightPoints _)

private theorem sum_points {left right : Type} {leftSpace : Space left}
    {rightSpace : Space right} (leftPoints : Points leftSpace) (rightPoints : Points rightSpace) :
    Points (Space.sum leftSpace rightSpace) := by
  intro point
  cases point with
  | inl value =>
    have leftEqual : Set.preimage Sum.inl (Set.singleton (Sum.inl value : Sum left right)) =
        Set.singleton value := by
      apply Set.ext
      intro candidate
      exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
    have rightEqual : Set.preimage Sum.inr (Set.singleton (Sum.inl value : Sum left right)) =
        Set.empty := by
      apply Set.ext
      intro candidate
      exact ⟨fun same => (nomatch (same : (Sum.inr candidate : Sum left right) = Sum.inl value)),
        False.elim⟩
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨?_, ?_⟩
    · rw [leftEqual]; exact leftPoints value
    · rw [rightEqual]; exact rightSpace.empty
  | inr value =>
    have leftEqual : Set.preimage Sum.inl (Set.singleton (Sum.inr value : Sum left right)) =
        Set.empty := by
      apply Set.ext
      intro candidate
      exact ⟨fun same => (nomatch (same : (Sum.inl candidate : Sum left right) = Sum.inr value)),
        False.elim⟩
    have rightEqual : Set.preimage Sum.inr (Set.singleton (Sum.inr value : Sum left right)) =
        Set.singleton value := by
      apply Set.ext
      intro candidate
      exact ⟨Sum.inr.inj, congrArg Sum.inr⟩
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨?_, ?_⟩
    · rw [leftEqual]; exact leftSpace.empty
    · rw [rightEqual]; exact rightPoints value

/-- A point of an enumerated power is the countable intersection of its
coordinate points, one per accepted code. -/
private theorem pi_points {index : Type} {carrier : index → Type}
    {spaces : ∀ position, Space (carrier position)} (enumeration : Enumeration index)
    (points : ∀ position, Points (spaces position)) : Points (Space.pi spaces) := by
  intro point
  let agreesAt : Nat → Set (∀ position, carrier position) := fun code value =>
    ∀ position, enumeration.decode code = some position → value position = point position
  have measurable : ∀ code, (Space.pi spaces).Measurable (agreesAt code) := by
    intro code
    cases decoded : enumeration.decode code with
    | none =>
      have equal : agreesAt code = Set.univ := by
        apply Set.ext
        intro value
        exact ⟨fun _ => trivial, fun _ position found => by rw [decoded] at found; cases found⟩
      rw [equal]
      exact Space.univ _
    | some position =>
      have equal : agreesAt code =
          Set.preimage (fun value => value position) (Set.singleton (point position)) := by
        apply Set.ext
        intro value
        refine ⟨fun agree => agree position decoded, fun same other found => ?_⟩
        rw [decoded] at found
        cases found
        exact same
      rw [equal]
      exact Space.coordinate_measurable spaces position (points position (point position))
  have equal : Set.singleton point = Set.iInter agreesAt := by
    apply Set.ext
    intro value
    constructor
    · intro same code position _
      rw [show value = point from same]
    · intro agree
      funext position
      exact agree (enumeration.encode position) position (enumeration.decode_encode position)
  rw [equal]
  exact Space.iInter _ measurable

/-- Two lists that agree at every optional coordinate are equal. -/
private theorem coordinate_ext {element : Type} : (left right : List element) →
    (∀ code, ListSpace.coordinate code left = ListSpace.coordinate code right) → left = right
  | [], [], _ => rfl
  | [], _ :: _, agree => by cases agree 0
  | _ :: _, [], agree => by cases agree 0
  | head :: tail, other :: rest, agree => by
    rw [Sum.inr.inj (agree 0), coordinate_ext tail rest fun code => agree (code + 1)]

private theorem list_points {element : Type} {space : Space element} (points : Points space) :
    Points (Space.list space) := by
  intro point
  have coordinates : Points (Space.sum (Space.discrete Unit) space) :=
    sum_points (fun _ => True.intro) points
  have equal : Set.singleton point = Set.iInter fun code =>
      Set.preimage (ListSpace.coordinate code)
        (Set.singleton (ListSpace.coordinate code point)) := by
    apply Set.ext
    intro value
    constructor
    · intro same code
      rw [show value = point from same]
      exact rfl
    · intro agree
      exact coordinate_ext value point agree
  rw [equal]
  exact Space.iInter _ fun code => ListSpace.coordinate_measurable space code (coordinates _)

private theorem comap_points {source target : Type} {function : source → target}
    {space : Space target} (injective : Function.Injective function) (points : Points space) :
    Points (Space.comap function space) := by
  intro point
  have equal : Set.singleton point = Set.preimage function (Set.singleton (function point)) := by
    apply Set.ext
    intro value
    exact ⟨fun same => congrArg function same, fun same => injective same⟩
  rw [equal]
  exact Space.comap_map function space (points _)

private theorem firstOrder_points : {ty : Ty} → (evidence : FirstOrder ty) → Points evidence.space
  | _, .unit | _, .bool | _, .atom | _, .nat | _, .index _ => fun _ => True.intro
  | _, .real => Problib.Measure.Real.measurable_singleton
  | _, .nnreal => comap_points ENNReal.finite_injective
      fun target => ENNRealMeasurable.identity.singleton target
  | _, .positive => comap_points (fun _ _ same => Subtype.ext same)
      Problib.Measure.Real.measurable_singleton
  | _, .unitInterval => fun point => by
      have equal : Set.singleton point =
          Set.preimage Problib.Measure.Real.unitInclusion (Set.singleton point.val) := by
        apply Set.ext
        intro value
        exact ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩
      rw [equal]
      exact Problib.Measure.Real.unitInclusion_measurable
        (Problib.Measure.Real.measurable_singleton _)
  | _, .product left right => product_points (firstOrder_points left) (firstOrder_points right)
  | _, .sum left right => sum_points (firstOrder_points left) (firstOrder_points right)
  | _, .tensor shape element =>
      pi_points (Enumeration.shapeIndex shape) fun _ => firstOrder_points element
  | _, .list element => list_points (firstOrder_points element)
  | _, .memo key result =>
      pi_points (key.countable.enumeration Semantics.base) fun _ => firstOrder_points result

/-- Every point of a first-order carrier is a measurable set. A finite table
charges only points, so a table's integral never asks its integrand to be
measurable. -/
@[trust_claim] theorem FirstOrder.singleton_measurable {ty : Ty}
    (evidence : FirstOrder ty) (point : ty.denote Semantics.base) :
    evidence.space.Measurable (Set.singleton point) :=
  firstOrder_points evidence point

end RePPL.Ch.Semantics
