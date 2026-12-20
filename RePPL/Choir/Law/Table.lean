module

public import RePPL.Choir.Law.Symbolic.Run
public import RePPL.Choir.Law.Table.Relation
public import RePPL.Ch.Meaning.Space.Monad
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Table

open RePPL.Ch RePPL.Ch.Syntax.Type Probability.QuasiBorel Meaning.Space.Comparison Meaning.Space.Monad Meaning.FirstOrder.Values Meaning.Space.Types Probability.Real
open Probability.Real.Construction Probability.Measure

private theorem table_apply_weigh {α β : Type} (measurableSpace : Probability.Measure.Space β)
    (table : Exact.Table α) (function : α → β) {region : Set β} [DecidablePred region]
    (measurable : measurableSpace.Measurable region) :
    (table.map function).toMeasure measurableSpace region =
      Weights.weigh table
        (fun value => if region (function value) then ENNReal.one else ENNReal.zero) := by
  classical
  cases table with
  | mk rows =>
    induction rows with
    | nil => exact Measure.zero_apply _
    | cons row rest induction =>
      rw [Exact.Table.map, List.map_cons, Exact.Table.toMeasure_cons,
        Measure.add_apply_measurable _ _ measurable,
        Measure.smul_apply_measurable _ _ measurable,
        Measure.dirac_apply _ _ measurable]
      change ENNReal.add _ (((Exact.Table.mk rest).map function).toMeasure measurableSpace region) = _
      rw [induction]
      by_cases inside : region (function row.1) <;>
        simp only [Weights.weigh, List.foldr_cons, inside, ↓reduceIte]

private theorem observes_ground_law {result : Ty} (ground : Semantics.Ground result = true)
    {table : Exact.Table (Dialect.Value result)} {law : SFinite.Law (space result)}
    (observes : Product.Observes (Relation.Agrees result) table law) :
    lawMeasure .sfin (Relation.ground_firstOrder result ground) law =
      Exact.Representation.embedTable (Relation.ground_firstOrder result ground)
        (Semantics.Decode.decodedTable result table) := by
  classical
  let evidence := Relation.ground_firstOrder result ground
  apply Measure.ext
  intro region measurable
  let indicator := fun value : result.denote Carrier.Base.base =>
    if region value then ENNReal.one else ENNReal.zero
  let selected := fun stored : Dialect.Value result => Classical.choose (Relation.decode_ground result ground stored)
  have decoded : ∀ stored, Semantics.Decode.decode result stored = some (selected stored) :=
    fun stored => Classical.choose_spec (Relation.decode_ground result ground stored)
  let observer := fun stored => indicator (Exact.Representation.embed evidence (selected stored))
  let test : Hom (space result) SFinite.weightSpace :=
    { toFun := fun point => indicator (toAtomic evidence point)
      map_random := by
        intro random accepted
        exact (ENNRealMeasurable.indicator
          ((toAtomic_measurable evidence measurable) accepted)
          (ENNRealMeasurable.constant _ ENNReal.one)).measurableMap }
  have observation := observes test observer fun row _ point related => by
    obtain ⟨exact, found, equal⟩ := Relation.agrees_ground_point ground related
    have same : exact = selected row.1 := Option.some.inj (found.symm.trans (decoded row.1))
    subst exact
    change indicator (toAtomic evidence point) = indicator (Exact.Representation.embed evidence (selected row.1))
    rw [equal]
  have decodedWeights : Weights.weigh (Semantics.Decode.decodedTable result table)
      (fun exact => indicator (Exact.Representation.embed evidence exact)) = Weights.weigh table observer := by
    rw [Semantics.Decode.decodedTable, Weights.weigh_bind]
    change Weights.weigh table (fun stored => Weights.weigh ((Semantics.Decode.decode result stored).elim 0 Exact.Table.dirac)
      (fun exact => indicator (Exact.Representation.embed evidence exact))) = _
    have equal : (fun stored => Weights.weigh ((Semantics.Decode.decode result stored).elim 0 Exact.Table.dirac)
        (fun exact => indicator (Exact.Representation.embed evidence exact))) = observer := by
      funext stored
      rw [decoded stored]
      exact Weights.weigh_dirac _ _
    rw [equal]
  rw [lawMeasure_eq .sfin]
  refine (Measure.map_apply _ _ _ measurable).trans ?_
  rw [apply_eq_lintegral_indicator _ (by exact toAtomic_measurable evidence measurable)]
  change lintegral law.val test = _
  rw [← SFinite.integral_apply, observation]
  rw [Exact.Representation.embedTable, table_apply_weigh _ _ _ measurable]
  exact decodedWeights.symm

private theorem observes_reify {result : Ty}
    {table : Option (Exact.Table (Semantics.Symbolic.Value result))}
    {law : SFinite.Law (space result)}
    (observes : Product.PartialObserves (Symbolic.Run.Control.Symbolic.AgreesAll result) table
      law) :
    Product.PartialObserves (Relation.Agrees result)
      (Exact.Table.Algebra.tableBind table fun value =>
        (Semantics.Symbolic.Convert.reify result value).map Exact.Table.dirac)
      law := by
  have observed :=
    Product.observes_partial_bind observes
      (fun value => (Semantics.Symbolic.Convert.reify result value).map Exact.Table.dirac)
      (Laws.unit .sfin _) (by
        intro value point related found ran
        obtain ⟨concrete, converted, rfl⟩ := Option.map_eq_some_iff.mp ran
        exact Product.observes_return
          (Symbolic.Convert.reify_agrees (related (Exact.Term.rat 0).denote) converted))
  simp only [Laws.unit, SFinite.bind_unit] at observed
  exact observed

private theorem observes_partial_read {slots : Law.Slots} {store : Semantics.Symbolic.Value.Store}
    {point : (environment (Law.context slots)).Carrier} {level : Nat} {result : Ty}
    (agrees : Symbolic.Store.StoresAgreeAll slots store point)
    {law : Hom (environment (Law.context slots)) (laws .sfin (space result))}
    (lawful : (Law.read slots level result).map (fun value => Hom.comp (Laws.unit .sfin _) value) =
      some law) :
    Product.PartialObserves (Relation.Agrees result)
      (((store.read level result).bind (Semantics.Symbolic.Convert.reify result)).map
        Exact.Table.dirac)
      (law point) := by
  obtain ⟨value, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
  intro table ran
  obtain ⟨concrete, converted, rfl⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨symbolic, read, reified⟩ := Option.bind_eq_some_iff.mp converted
  exact Product.observes_return
    (Symbolic.Convert.reify_agrees (agrees.read found read (Exact.Term.rat 0).denote) reified)

theorem runModule_observes {result : Ty} {module : Dialect.Module}
    {table : Exact.Table (Dialect.Value result)}
    {law : Hom (environment []) (laws .sfin (space result))}
    (ran : Semantics.runModule result module = some table)
    (lawful : Dialect.Module.law result module = some law) :
    Product.Observes (Relation.Agrees result) table (law ()) := by
  unfold Semantics.runModule at ran
  obtain ⟨cut, ran⟩ := Semantics.integrateAtReturn_some ran
  unfold Semantics.Symbolic.Run.runModule at ran
  unfold Dialect.Module.law at lawful
  cases argumentFound : module.entry.argument with
  | some argument => simp only [argumentFound] at ran; cases ran
  | none =>
      simp only [argumentFound] at ran lawful
      exact Symbolic.Run.runOps_simulates (cut := cut) module.entry.body
        (fun sample => Symbolic.Store.StoresAgree.empty sample Semantics.Symbolic.Value.Store.empty)
        (by intro slot member; cases member) (Symbolic.Store.Fresh.empty.mono (Nat.zero_le 1))
        (fun final =>
          ((final.read module.entry.result result).bind
              (Semantics.Symbolic.Convert.reify result)).map
            Exact.Table.dirac)
        _ (fun final level stored point value held found => observes_partial_read held found) lawful
        table ran

/-- A successful symbolic execution of a closed module gives exactly its
mathematical measure. The premises require `runModule` to return `table` and
the independent interpretation `Dialect.Module.law` to return `law`.

`Ground result` means that result values contain no functions or suspended
computations, so they can be decoded as ordinary data. `law ()` evaluates the
module's law in the empty environment. This law is s-finite: a countable sum
of finite measures. `lawMeasure` expresses it as a measure on the result's
measurable space. On the other side, `decodedTable` reads the stored values,
and `embedTable` sums point masses at those values with the table's weights.
The equality preserves the weights without normalizing them. It concerns the
symbolic reference interpreter and the module law, not native execution. -/
@[trust_claim] theorem runModule_law {result : Ty} {module : Dialect.Module}
    {table : Exact.Table (Dialect.Value result)}
    {law : Hom (environment []) (laws .sfin (space result))}
    (ground : Semantics.Ground result = true) (ran : Semantics.runModule result module = some table)
    (lawful : Dialect.Module.law result module = some law) :
    lawMeasure .sfin (Relation.ground_firstOrder result ground) (law ()) =
      Exact.Representation.embedTable (Relation.ground_firstOrder result ground)
        (Semantics.Decode.decodedTable result table) :=
  observes_ground_law ground (runModule_observes ran lawful)

/-- A successful symbolic execution of a module at an argument gives exactly
the module's mathematical measure at the corresponding semantic argument.
`argumentAgrees` relates the stored argument consumed by `runModuleAt` to the
mathematical value `semanticArgument`. The other premises require execution to
return `table`, the independent interpretation `Dialect.Module.lawAt` to return
`law`, and the result type to be `Ground`: its values contain no functions or
suspended computations.

`law (semanticArgument, ())` evaluates the law in the one-argument environment.
`lawMeasure` turns this s-finite law (a countable sum of finite measures) into
an ordinary measure. `decodedTable` reads the stored output values, and
`embedTable` sums point masses at them with the table's weights. The equality
preserves those weights without normalization. Agreement is needed only for
the supplied argument, and successful execution is a premise. The result
concerns the symbolic reference interpreter, not native execution. -/
@[trust_claim] theorem runModuleAt_law {argument result : Ty} {module : Dialect.Module}
    {storedArgument : Dialect.Value argument} {semanticArgument : (space argument).Carrier}
    {table : Exact.Table (Dialect.Value result)}
    {law : Hom (environment [argument]) (laws .sfin (space result))}
    (ground : Semantics.Ground result = true)
    (argumentAgrees : Relation.Agrees argument storedArgument semanticArgument)
    (ran : Semantics.runModuleAt result module ⟨argument, storedArgument⟩ = some table)
    (lawful : Dialect.Module.lawAt argument result module = some law) :
    lawMeasure .sfin (Relation.ground_firstOrder result ground) (law (semanticArgument, ())) =
      Exact.Representation.embedTable (Relation.ground_firstOrder result ground)
        (Semantics.Decode.decodedTable result table) := by
  unfold Semantics.runModuleAt at ran
  obtain ⟨cut, ran⟩ := Semantics.integrateAtReturn_some ran
  unfold Semantics.Symbolic.Run.runModuleAt at ran
  unfold Dialect.Module.lawAt at lawful
  cases argumentFound : module.entry.argument with
  | none => simp only [argumentFound] at ran; cases ran
  | some declared =>
      simp only [argumentFound] at ran lawful
      obtain ⟨symbolic, embedded, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨stored, converted, sameEntry⟩ := Option.map_eq_some_iff.mp embedded
      subst symbolic
      have observed := Symbolic.Run.runRegion_simulates (cut := cut) module.entry
        (fun sample => Symbolic.Store.StoresAgree.empty sample Semantics.Symbolic.Value.Store.empty)
        (by intro slot member; cases member) (Symbolic.Store.Fresh.empty.mono (Nat.zero_le 1))
        (fun sample => Symbolic.Convert.embed_agrees argumentAgrees converted) lawful
      exact observes_ground_law ground (observes_reify observed table ran)

end RePPL.Choir.Law.Table
