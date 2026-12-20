module

public import RePPL.Execution.Tables.TableRequests
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.WeightedBlock

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Choir.Binary64 Probability.Real

theorem _root_.RePPL.Execution.Error.OrderedTables.TableRel.at {profile : Identity.ProfileKey}
    {ty : Ty} {accuracies : List (Error.OrderedTables.RowAccuracy ty)}
    {rows : Storage.StoredTable ty} {ideals : Error.OrderedTables.IdealRows ty}
    (related : Error.OrderedTables.TableRel profile accuracies rows ideals) {index : Nat}
    {accuracy : Error.OrderedTables.RowAccuracy ty} {row : Storage.StoredRow ty}
    {ideal : ty.denote Carrier.Base.base × NNReal}
    (annotationAt : accuracies[index]? = some accuracy) (rowAt : rows[index]? = some row)
    (idealAt : ideals[index]? = some ideal) :
    Error.OrderedTables.RowRel profile accuracy row ideal := by
  induction related generalizing index with
  | nil => cases annotationAt
  | cons head tail induction =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at annotationAt rowAt idealAt
          subst accuracy
          subst row
          subst ideal
          exact head
      | succ index => exact induction annotationAt rowAt idealAt

@[trust_claim] theorem
    _root_.RePPL.Execution.Tables.TableRequests.ExpectCertificate.internal_refines
    {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty} {test : ty.denote Carrier.Base.base → NNReal}
    {output : UInt64} {error : Rat}
    (certificate : TableRequests.ExpectCertificate profile accuracies rows ideals test output
      error) :
    Error.ValueRelations.ScalarError certificate.reductionError (.pair certificate.reduced)
      (TableRequests.idealIntegral ideals test).toReal := by
  have related := certificate.tree.refines certificate.products.sound
  rw [certificate.products.ideal_sum] at related
  exact related

def NonnegativeProfileWeight (actual : ProfileSemantics.RealWords) : Prop :=
  ∃ decoded : Rat, actual.meaning = .finite decoded ∧ 0 ≤ decoded

def WeightedBlockRel (profile : Identity.ProfileKey) {ty : Ty}
    (outcomeAccuracy : Error.ValueRelations.Accuracy ty) (weightError : Rat)
    (actual : ProfileSemantics.ProfileValue profile ty × ProfileSemantics.RealWords)
    (ideal : ty.denote Carrier.Base.base × NNReal) : Prop :=
  Error.ValueRelations.ValueRel profile outcomeAccuracy actual.1 ideal.1 ∧
    NonnegativeProfileWeight actual.2 ∧
    Error.ValueRelations.ScalarError weightError actual.2 ideal.2.toReal

@[trust_claim] theorem same_table_weighted_block {profile : Identity.ProfileKey} {ty : Ty}
    {accuracies : List (Error.OrderedTables.RowAccuracy ty)} {rows : Storage.StoredTable ty}
    {ideals : Error.OrderedTables.IdealRows ty} {index : Nat}
    {accuracy : Error.OrderedTables.RowAccuracy ty} {row : Storage.StoredRow ty}
    {ideal : ty.denote Carrier.Base.base × NNReal} {output : UInt64} {error : Rat}
    (related : Error.OrderedTables.TableRel profile accuracies rows ideals)
    (mass : TableRequests.ExpectCertificate profile accuracies rows ideals (fun _ => NNReal.one)
      output error)
    (internalDomain : mass.reduced.inDomain .nonneg)
    (publicDomain : NonnegativeProfileWeight (.scalar output))
    (annotationAt : accuracies[index]? = some accuracy) (rowAt : rows[index]? = some row)
    (idealAt : ideals[index]? = some ideal) :
    ∃ outcome : ProfileSemantics.ProfileValue profile ty,
      ProfileSemantics.StoredRowRep profile row outcome row.weight.meaning accuracy.ordinal ∧
        WeightedBlockRel profile accuracy.outcome mass.reductionError (outcome, .pair mass.reduced)
          (ideal.1, Inference.Exact.RuntimeTable.mass ideals) ∧
        WeightedBlockRel profile accuracy.outcome error (outcome, .scalar output)
          (ideal.1, Inference.Exact.RuntimeTable.mass ideals) := by
  obtain ⟨outcome, stored, outcomeRelated, _domain, _weight⟩ := related.at annotationAt rowAt idealAt
  have internal := mass.internal_refines
  have viewed := mass.refines
  rw [TableRequests.idealIntegral_one] at internal viewed
  obtain ⟨decoded, represented, nonnegative⟩ := internalDomain
  have internalNonnegative : NonnegativeProfileWeight (.pair mass.reduced) :=
    ⟨decoded, represented, of_decide_eq_true nonnegative⟩
  exact ⟨outcome, stored, ⟨outcomeRelated, internalNonnegative, internal⟩,
    ⟨outcomeRelated, publicDomain, viewed⟩⟩

end RePPL.Execution.Tables.WeightedBlock
