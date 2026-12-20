module

public import RePPL.Choir.Law.Table.Decision
public import RePPL.Choir.Semantics.Draw.Carried
public import RePPL.Choir.Law.Table.Product

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Integrate

open RePPL.Ch Probability.QuasiBorel
open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction

theorem supported_at_ae {α : Type} (tree : Semantics.Draw.Decision α) {table : Exact.Table α}
    (integrated : tree.integrate (.rat 0) (.rat 1) = some table) :
    uniform01.AE fun sample => Semantics.Draw.Supported table (tree.at sample.val) := by
  refine ((Semantics.Draw.Decision.toStep_at_ae tree).and
      (Semantics.Draw.Decision.uniform_ne Dedekind.one)).mono
    ?_
  intro sample both
  rw [← both.1]
  apply Semantics.Draw.Carried.supported_at tree.toStep (.rat 0) (.rat 1) integrated sample.val
  · simpa only [Exact.Term.denote_rat, Dedekind.ofRat_zero] using sample.property.1
  · have strict : Dedekind.lt sample.val Dedekind.one :=
      ⟨sample.property.2, fun reverse => both.2 (Dedekind.le_antisymm sample.property.2 reverse)⟩
    simpa only [Exact.Term.denote_rat, Dedekind.ofRat_one] using strict

theorem observes_integrate_bind {α β : Type} {target : Space SFinite.realSource}
    {related : β → target.Carrier → Prop} {tree : Semantics.Draw.Decision α} {table : Exact.Table α}
    (integrated : tree.integrate (.rat 0) (.rat 1) = some table)
    (tables : α → Option (Exact.Table β)) (kernel : UnitInterval → SFinite.Law target)
    (each : ∀ sample,
      Table.Product.PartialObserves related (tables (tree.at sample.val)) (kernel sample))
    {found : Exact.Table β} (ran : Exact.Table.Bind.bindTable? table tables = some found) :
    ∀ (test : Hom target SFinite.weightSpace) (observer : β → ENNReal),
      (∀ row ∈ found.prune.weights, ∀ point, related row.1 point → test point = observer row.1) →
        lintegral uniform01 (fun sample => SFinite.integral target (test, kernel sample)) =
          Table.Weights.weigh found observer := by
  obtain ⟨family, familyRows, rfl⟩ := Exact.Table.Bind.bindTable?_rows table tables ran
  intro test observer agree
  rw [Table.Weights.weigh_bind, Table.Weights.weigh_prune]
  refine Eq.trans ?_
    (Semantics.Draw.Decision.lintegral_integrate_unit
      (fun value => Table.Weights.weigh (family value) observer) tree integrated)
  apply lintegral_congr_ae
  refine (supported_at_ae tree integrated).mono ?_
  intro sample supported
  obtain ⟨outer, member, same⟩ := supported
  have kept : outer ∈ table.prune.weights := by
    rw [Semantics.Draw.Step.integrate_prune tree.toStep (.rat 0) (.rat 1) integrated]
    exact member
  have success : tables (tree.at sample.val) = some (family (tree.at sample.val)) := by
    rw [← same]
    exact familyRows outer kept
  apply each sample _ success test observer
  intro inner innerMember point holds
  rw [← same] at innerMember
  exact agree (inner.1, Exact.Term.NNTerm.mul outer.2 inner.2)
    (Table.Weights.bind_mem_prune (table := table.prune) family
      (by simpa only [Table.Weights.prune_idempotent] using kept) innerMember)
    point holds

end RePPL.Choir.Law.Symbolic.Integrate
