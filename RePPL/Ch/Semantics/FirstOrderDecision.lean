import RePPL.Ch.Semantics.Keys
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.Semantics

/-- Decide a first-order carrier from a Church type. -/
@[trust_claim] def firstOrder? : (ty : Ty) → Option (PLift (FirstOrder ty))
  | .unit => some ⟨.unit⟩
  | .bool => some ⟨.bool⟩
  | .atom => some ⟨.atom⟩
  | .nat => some ⟨.nat⟩
  | .real => some ⟨.real⟩
  | .nnreal => some ⟨.nnreal⟩
  | .positive => some ⟨.positive⟩
  | .unitInterval => some ⟨.unitInterval⟩
  | .index shape => some ⟨.index shape⟩
  | .product left right =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType => some ⟨.product leftType.down rightType.down⟩
      | _, _ => none
  | .sum left right =>
      match firstOrder? left, firstOrder? right with
      | some leftType, some rightType => some ⟨.sum leftType.down rightType.down⟩
      | _, _ => none
  | .tensor shape element =>
      match firstOrder? element with
      | some elementType => some ⟨.tensor shape elementType.down⟩
      | none => none
  | .list element => (firstOrder? element).map (fun item => ⟨.list item.down⟩)
  | .arrow key result =>
      match Key.infer key, firstOrder? result with
      | some evidence, some resultType => some ⟨.memo evidence resultType.down⟩
      | _, _ => none
  | .thunk _ _ => none

/-- Every given first-order carrier is found by the decision. -/
@[trust_claim] theorem firstOrder?_eq : {ty : Ty} → (evidence : FirstOrder ty) →
    firstOrder? ty = some ⟨evidence⟩
  | _, .unit => rfl
  | _, .bool => rfl
  | _, .atom => rfl
  | _, .nat => rfl
  | _, .real => rfl
  | _, .nnreal => rfl
  | _, .positive => rfl
  | _, .unitInterval => rfl
  | _, .index _ => rfl
  | _, .memo key result => by simp only [firstOrder?, Key.infer_eq key, firstOrder?_eq result]
  | _, .product left right => by
      simp only [firstOrder?, firstOrder?_eq left, firstOrder?_eq right]
  | _, .sum left right => by
      simp only [firstOrder?, firstOrder?_eq left, firstOrder?_eq right]
  | _, .list element => by
      simp only [firstOrder?, firstOrder?_eq element, Option.map_some]
  | _, .tensor _ element => by
      simp only [firstOrder?, firstOrder?_eq element]

end RePPL.Ch.Semantics
