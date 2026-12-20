module

public import RePPL.Ch.Exact.Representation
public import RePPL.Ch.Meaning.FirstOrder.Values
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Representation.Relation

open Probability Probability.Measure Probability.Real RePPL.Ch.Syntax

def ValueRelated (ty : Type.Ty) (exact : ty.denote Core.base)
    (semantic : (Meaning.Space.Types.space ty).Carrier) : Prop :=
  ∃ raw,
    Represents ty exact (Check.Certificate.Cert.trusted ty) raw ∧
      Meaning.Space.Relation.Related ty semantic raw

@[trust_claim] theorem ValueRelated.toAtomic {ty : Type.Ty} (o : FirstOrder ty)
    {exact : ty.denote Core.base} {semantic : (Meaning.Space.Types.space ty).Carrier}
    (related : ValueRelated ty exact semantic) :
    Meaning.Space.Comparison.toAtomic o semantic = embed o exact := by
  obtain ⟨raw, represented, agrees⟩ := related
  exact ((Meaning.FirstOrder.Values.related_iff_toAtomic o _ _).mp agrees).trans
    ((represents_iff_embed o _ _).mp represented)

def RowsAgree {α : Type} {space : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    (related : α → space.Carrier → Prop) (exact : Table α) (semantic : Table space.Carrier) :
    Prop :=
  Relation.ListLift (fun left right => left.2 = right.2 ∧ related left.1 right.1) exact.weights
    semantic.weights

@[trust_claim] theorem RowsAgree.prune {α : Type}
    {space : QuasiBorel.Space QuasiBorel.SFinite.realSource} {related : α → space.Carrier → Prop}
    {exact : Table α} {semantic : Table space.Carrier} (rows : RowsAgree related exact semantic) :
    RowsAgree related exact.prune semantic.prune := by
  cases exact
  cases semantic
  dsimp only [RowsAgree] at rows
  induction rows with
  | nil => exact .nil
  | @cons head other _ _ agree _ ih =>
      cases null : Table.isNull head.2 with
      | true =>
          rw [Table.prune_cons_of_isNull null, Table.prune_cons_of_isNull (agree.1 ▸ null)]
          exact ih
      | false =>
          rw [Table.prune_cons_of_kept null, Table.prune_cons_of_kept (agree.1 ▸ null)]
          exact Relation.ListLift.cons agree ih

def RowsRelated (ty : Type.Ty) (exact : Table (ty.denote Core.base))
    (semantic : Table (Meaning.Space.Types.space ty).Carrier) : Prop :=
  Relation.ListLift (fun left right => left.2 = right.2 ∧ ValueRelated ty left.1 right.1)
    exact.weights semantic.weights

def TableRepresents (ty : Type.Ty) (table : Table (ty.denote Core.base))
    (law : QuasiBorel.SFinite.Law (Meaning.Space.Types.space ty)) : Prop :=
  ∃ semantic,
    RowsRelated ty table semantic ∧
      law.val = semantic.toMeasure (Meaning.Space.Types.space ty).toMeasurable

@[trust_claim] theorem valueRelated_tensor {shape : Type.Shape} {element : Type.Ty}
    {exact : (Type.Ty.tensor shape element).denote Core.base}
    {semantic : (Meaning.Space.Types.space (.tensor shape element)).Carrier} :
    ValueRelated (.tensor shape element) exact semantic ↔
      ∀ index, ValueRelated element (exact index) (semantic index) := by
  constructor
  · rintro ⟨raw, represented, related⟩ index
    exact ⟨raw index, represented index, related index⟩
  · intro each
    exact ⟨fun index => Classical.choose (each index),
      fun index => (Classical.choose_spec (each index)).1,
      fun index => (Classical.choose_spec (each index)).2⟩

@[trust_claim] theorem ValueRelated.inl {left right : Type.Ty} {value : left.denote Core.base}
    {semantic : (Meaning.Space.Types.space (.sum left right)).Carrier}
    (related : ValueRelated (.sum left right) (.inl value) semantic) :
    ∃ point, semantic = .inl point ∧ ValueRelated left value point := by
  obtain ⟨raw, represented, agrees⟩ := related
  cases raw with
  | inl raw =>
      cases semantic with
      | inl point => exact ⟨point, rfl, raw, represented, agrees⟩
      | inr _ => exact (agrees : False).elim
  | inr _ => exact (represented : False).elim

@[trust_claim] theorem ValueRelated.inr {left right : Type.Ty} {value : right.denote Core.base}
    {semantic : (Meaning.Space.Types.space (.sum left right)).Carrier}
    (related : ValueRelated (.sum left right) (.inr value) semantic) :
    ∃ point, semantic = .inr point ∧ ValueRelated right value point := by
  obtain ⟨raw, represented, agrees⟩ := related
  cases raw with
  | inr raw =>
      cases semantic with
      | inr point => exact ⟨point, rfl, raw, represented, agrees⟩
      | inl _ => exact (agrees : False).elim
  | inl _ => exact (represented : False).elim

@[trust_claim] theorem valueRelated_ofAtomic {ty : Type.Ty} (o : FirstOrder ty)
    (value : ty.denote Core.base) :
    ValueRelated ty value (Meaning.Space.Comparison.ofAtomic o (embed o value)) :=
  ⟨embed o value, (represents_iff_embed o _ _).mpr rfl,
    (Meaning.FirstOrder.Values.related_iff_toAtomic o _ _).mpr
      (Meaning.Space.Comparison.toAtomic_ofAtomic o _)⟩

@[trust_claim] theorem TableRepresents.of_lawMeasure {ty : Type.Ty} (o : FirstOrder ty)
    {grade : Type.Grade}
    {law : (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty)).Carrier}
    {table : Table (ty.denote Core.base)}
    (equal : Meaning.FirstOrder.Values.lawMeasure grade o law = embedTable o table) :
    TableRepresents ty table
      (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) law) := by
  have identity : MeasurableMap o.space (Meaning.Space.Types.atomic o).toMeasurable fun value =>
    value := by
    show MeasurableMap o.space
      (QuasiBorel.Space.toMeasurable (QuasiBorel.Space.ofMeasurable Real.borel o.space)) _
    rw [QuasiBorel.Space.toMeasurable_of_standardBorel_real o.standardBorel]
    exact MeasurableMap.identity o.space
  have back : MeasurableMap o.space (Meaning.Space.Types.space ty).toMeasurable
      (Meaning.Space.Comparison.ofAtomic o) :=
    MeasurableMap.comp (Meaning.Space.Comparison.ofAtomic o).toMeasurable identity
  refine ⟨table.map fun value => Meaning.Space.Comparison.ofAtomic o (embed o value), ?_, ?_⟩
  · clear equal
    cases table with
    | mk rows =>
        dsimp only [RowsRelated, Table.map]
        induction rows with
        | nil => exact .nil
        | cons head tail ih => exact .cons ⟨rfl, valueRelated_ofAtomic o head.1⟩ ih
  · have mapped : (table.map fun value => Meaning.Space.Comparison.ofAtomic o (embed o value)) =
        (table.map (embed o)).map (Meaning.Space.Comparison.ofAtomic o) := by
      clear equal
      cases table with
      | mk rows =>
          dsimp only [Table.map]
          congr 1
          induction rows with
          | nil => rfl
          | cons head tail ih => exact congrArg (_ :: ·) ih
    rw [mapped, Table.toMeasure_map _ _ back]
    change _ = (embedTable o table).map _ back
    rw [← equal, Meaning.FirstOrder.Values.lawMeasure_eq]
    apply Measure.ext
    intro set measurable
    have outer := Measure.map_apply
      ((Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) law).val.map
        (Meaning.Space.Comparison.toAtomic o) (Meaning.FirstOrder.Values.toAtomic_measurable o))
      (Meaning.Space.Comparison.ofAtomic o) back @measurable
    have inner := Measure.map_apply
      (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty) law).val
      (Meaning.Space.Comparison.toAtomic o) (Meaning.FirstOrder.Values.toAtomic_measurable o)
      (back @measurable)
    refine Eq.trans ?_ (outer.trans inner).symm
    exact congrArg _
      (funext fun value => congrArg set (Meaning.Space.Comparison.ofAtomic_toAtomic o value).symm)

end RePPL.Ch.Exact.Representation.Relation
