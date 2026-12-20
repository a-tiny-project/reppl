module

public import RePPL.Execution.Error.LocalRefinement
public import Probability.Real.Nonnegative.Core
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.OrderedTables

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Binary64 Probability.Real

abbrev IdealRows (ty : Ty) := List (ty.denote Carrier.Base.base × NNReal)

structure RowAccuracy (ty : Ty) where
  outcome : ValueRelations.Accuracy ty
  weight : Rat
  ordinal : Nat

def RowRel (profile : Identity.ProfileKey) {ty : Ty} (accuracy : RowAccuracy ty)
    (row : Storage.StoredRow ty) (ideal : ty.denote Carrier.Base.base × NNReal) : Prop :=
  ∃ outcome : ProfileSemantics.ProfileValue profile ty,
    ProfileSemantics.StoredRowRep profile row outcome row.weight.meaning accuracy.ordinal ∧
      ValueRelations.ValueRel profile accuracy.outcome outcome ideal.1 ∧
      row.weight.inDomain .nonneg ∧
      ValueRelations.ScalarError accuracy.weight (.pair row.weight) ideal.2.toReal

inductive TableRel (profile : Identity.ProfileKey) {ty : Ty} :
    List (RowAccuracy ty) → Storage.StoredTable ty → IdealRows ty → Prop where
  | nil : profile.weightMode = .wide → TableRel profile [] [] []
  | cons {accuracy : RowAccuracy ty} {row : Storage.StoredRow ty} {ideal : ty.denote Carrier.Base.base × NNReal}
      {accuracies : List (RowAccuracy ty)} {rows : Storage.StoredTable ty} {ideals : IdealRows ty} :
    RowRel profile accuracy row ideal → TableRel profile accuracies rows ideals →
    TableRel profile (accuracy :: accuracies) (row :: rows) (ideal :: ideals)

theorem RowRel.ordinal {profile : Identity.ProfileKey} {ty : Ty} {accuracy : RowAccuracy ty}
    {row : Storage.StoredRow ty} {ideal : ty.denote Carrier.Base.base × NNReal}
    (related : RowRel profile accuracy row ideal) : row.traversalOrdinal = accuracy.ordinal := by
  obtain ⟨_, represented, _⟩ := related
  exact represented.ordinal

theorem RowRel.weight_related {profile : Identity.ProfileKey} {ty : Ty} {accuracy : RowAccuracy ty}
    {row : Storage.StoredRow ty} {ideal : ty.denote Carrier.Base.base × NNReal}
    (related : RowRel profile accuracy row ideal) :
    ValueRelations.ScalarError accuracy.weight (.pair row.weight) ideal.2.toReal :=
  related.choose_spec.2.2.2

@[trust_claim] theorem TableRel.lengths {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (RowAccuracy ty)} {rows : Storage.StoredTable ty} {ideals : IdealRows ty}
    (related : TableRel profile accuracies rows ideals) :
    rows.length = ideals.length ∧ accuracies.length = rows.length := by
  induction related with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ induction => exact ⟨congrArg Nat.succ induction.1, congrArg Nat.succ induction.2⟩

theorem TableRel.ordinals {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (RowAccuracy ty)} {rows : Storage.StoredTable ty} {ideals : IdealRows ty}
    (related : TableRel profile accuracies rows ideals) :
    rows.map Storage.StoredRow.traversalOrdinal = accuracies.map RowAccuracy.ordinal := by
  induction related with
  | nil => rfl
  | cons head _ induction => simp only [List.map_cons, head.ordinal, induction]

theorem TableRel.wide {profile : Identity.ProfileKey} {ty : Ty} {accuracies : List (RowAccuracy ty)}
    {rows : Storage.StoredTable ty} {ideals : IdealRows ty}
    (related : TableRel profile accuracies rows ideals) : profile.weightMode = .wide := by
  induction related with
  | nil wide => exact wide
  | cons _ _ induction => exact induction

@[trust_claim] theorem TableRel.append {profile : Identity.ProfileKey} {ty : Ty}
    {first second : List (RowAccuracy ty)} {left right : Storage.StoredTable ty}
    {xs ys : IdealRows ty} (leftRelated : TableRel profile first left xs)
    (rightRelated : TableRel profile second right ys) :
    TableRel profile (first ++ second) (left ++ right) (xs ++ ys) := by
  induction leftRelated with
  | nil => exact rightRelated
  | cons head _ induction => exact .cons head induction

@[trust_claim] theorem TableRel.flatMap {profile : Identity.ProfileKey} {first second : Ty}
    {accuracies : List (RowAccuracy first)} {rows : Storage.StoredTable first}
    {ideals : IdealRows first} (related : TableRel profile accuracies rows ideals)
    (annotations : RowAccuracy first → List (RowAccuracy second))
    (profileBody : Storage.StoredRow first → Storage.StoredTable second)
    (idealBody : (first.denote Carrier.Base.base × NNReal) → IdealRows second)
    (body : ∀ accuracy row ideal,
      RowRel profile accuracy row ideal →
        TableRel profile (annotations accuracy) (profileBody row) (idealBody ideal)) :
    TableRel profile (accuracies.flatMap annotations) (rows.flatMap profileBody)
      (ideals.flatMap idealBody) := by
  induction related with
  | nil wide => exact .nil wide
  | cons head _ induction => exact (body _ _ _ head).append induction

theorem TableRel.branch {profile : Identity.ProfileKey} {ty : Ty} (condition : Bool)
    {first second : List (RowAccuracy ty)} {left right : Storage.StoredTable ty}
    {xs ys : IdealRows ty} (leftRelated : TableRel profile first left xs)
    (rightRelated : TableRel profile second right ys) :
    TableRel profile (if condition then first else second) (if condition then left else right)
      (if condition then xs else ys) := by
  cases condition <;> assumption

theorem TableRel.singleton {profile : Identity.ProfileKey} {ty : Ty} {accuracy : RowAccuracy ty}
    {row : Storage.StoredRow ty} {ideal : ty.denote Carrier.Base.base × NNReal}
    (wide : profile.weightMode = .wide) (related : RowRel profile accuracy row ideal) :
    TableRel profile [accuracy] [row] [ideal] :=
  .cons related (.nil wide)

end RePPL.Execution.Error.OrderedTables
