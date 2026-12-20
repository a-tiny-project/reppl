module

public import RePPL.Choir.Semantics.Symbolic.Data
public import RePPL.Choir.Law.Data
public import RePPL.Choir.Law.Symbolic.Store

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Data

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Probability.QuasiBorel Choir.Law Law.Data

noncomputable section

variable {sample : Probability.Measure.Real.Carrier}

theorem decisionPi_at {count : Nat} {values : Fin count → Type}
    (trees : (index : Fin count) → Semantics.Draw.Decision (values index))
    (sample : Probability.Measure.Real.Carrier) :
    (Semantics.Symbolic.Value.decisionPi trees).at sample =
      fun index => (trees index).at sample := by
  induction count with
  | zero => exact funext fun index => index.elim0
  | succ count induction =>
      rw [Semantics.Symbolic.Value.decisionPi, Semantics.Draw.Decision.bind_at,
        Semantics.Draw.Decision.map_at, induction]
      exact funext fun index => Fin.cases rfl (fun _ => rfl) index

theorem foldData_agrees {children : Children} (fields : Fields children) (results : List Ty)
    {algebra : Semantics.Symbolic.Value (Ty.algebra fields results)}
    {semanticAlgebra : (Meaning.Space.Types.space (Ty.algebra fields results)).Carrier}
    (algebraRelated : Agrees sample (Ty.algebra fields results) algebra semanticAlgebra)
    {sort : Nat} {value : Semantics.Symbolic.Value (.data children fields sort)}
    {point : (Meaning.Space.Types.space (.data children fields sort)).Carrier}
    (related : Agrees sample (.data children fields sort) value point)
    {answer : Semantics.Draw.Decision (Semantics.Symbolic.Value (results.getD sort .unit))}
    (ran : Semantics.Data.foldData
        (Semantics.Data.algebraStep fields results algebra) value = some answer) :
    Agrees sample (results.getD sort .unit) (answer.at sample)
      (Meaning.Space.Data.fold fields results sort (point, semanticAlgebra)) := by
  change Probability.Tree.Lift _ value point at related
  induction related with
  | node ctor fieldRelated _ induction =>
      change (Semantics.Data.foldNode (Semantics.Data.algebraStep fields results algebra) _ _) = some answer at ran
      unfold Semantics.Data.foldNode at ran
      obtain ⟨kids, kidsFound, stepped⟩ := Option.bind_eq_some_iff.mp ran
      have childrenFound := (Probability.Fin.optionPi_eq_some _ _).mp kidsFound
      obtain ⟨selected, selectedRan, same⟩ := Semantics.Draw.Decision.bindM_at _ _ stepped sample
      rw [same]
      apply algebraArrow_agrees _ fields _ algebraRelated _ ?_ selectedRan
      apply layerClose_agrees _ fields _
      apply LayerAgrees.mk ctor fieldRelated
      intro index
      rw [decisionPi_at]
      exact induction index (childrenFound index)

theorem evalData_agrees {sample : Probability.Measure.Real.Carrier} {slots : Choir.Law.Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (Choir.Law.context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) {mnemonic : Dialect.Mnemonic}
    {operands : List Nat} {result : Ty} {attributes : List (String × Dialect.Attr)}
    {regions : List Dialect.Region}
    {value : Probability.QuasiBorel.Hom (Meaning.Space.Types.environment (Choir.Law.context slots))
      (Meaning.Space.Types.space result)}
    (lawful : Choir.Law.pureValue slots mnemonic operands result attributes regions = some value)
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Data.evalData store
        (.mk mnemonic operands result attributes regions) = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  unfold Semantics.Symbolic.Data.evalData at ran
  split at ran
  all_goals try (rename_i sameOperation; cases sameOperation)
  · obtain ⟨entry, rolled, rfl⟩ := Option.map_eq_some_iff.mp ran
    simp only [pureValue] at lawful
    obtain ⟨children, fields, sort, typed⟩ := rollLaw_type lawful
    subst result
    rw [rollLaw_data] at lawful
    obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
    change ((store.read _ _).map fun value => ⟨_, Semantics.Data.rollData _ _ value⟩) = some entry at rolled
    obtain ⟨stored, present, rfl⟩ := Option.map_eq_some_iff.mp rolled
    exact ⟨_, rfl, rollData_agrees _ _ (agrees.read found present)⟩
  · simp only [pureValue] at lawful
    obtain ⟨⟨ty, bound⟩, located, dispatched⟩ := Option.bind_eq_some_iff.mp lawful
    obtain ⟨children, fields, sort, typed⟩ := unrollLaw_type dispatched
    change ty = .data children fields sort at typed
    subst ty
    rw [unrollLaw_data] at dispatched
    split at dispatched
    · rename_i same
      subst result
      obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp dispatched
      obtain ⟨storedTree, treeFound, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨raw, present, treeFound⟩ := Option.bind_eq_some_iff.mp treeFound
      obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
      simp only [Semantics.Symbolic.Value.Entry.tree?_data, Option.some.injEq] at treeFound
      subst storedTree
      simp only [dite_true, Option.some.injEq] at ran
      cases ran
      exact ⟨_, rfl, unrollData_agrees _ _ related⟩
    · cases dispatched
  · simp only [pureValue] at lawful
    obtain ⟨⟨ty, bound⟩, located, dispatched⟩ := Option.bind_eq_some_iff.mp lawful
    obtain ⟨children, fields, sort, typed⟩ := foldLaw_type dispatched
    change ty = .data children fields sort at typed
    subst ty
    rw [foldLaw_data] at dispatched
    obtain ⟨⟨algebraTy, algebraBound⟩, algebraLocated, lawful⟩ := Option.bind_eq_some_iff.mp dispatched
    obtain ⟨results, decoded, lawful⟩ := Option.bind_eq_some_iff.mp lawful
    split at lawful
    · rename_i same
      subst result
      obtain ⟨tuple, tupleFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
      obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
      obtain ⟨storedTree, treeFound, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨raw, present, treeFound⟩ := Option.bind_eq_some_iff.mp treeFound
      obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
      simp only [Semantics.Symbolic.Value.Entry.tree?_data, Option.some.injEq] at treeFound
      subst storedTree
      obtain ⟨algebraRaw, algebraPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨algebra, rfl, algebraRelated⟩ := agrees.readEntry tupleFound algebraPresent
      obtain ⟨runtimeResults, runtimeDecoded, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨_, algebraEqual, _⟩ := Store.StoresAgree.entry_raw sample slots agrees algebraLocated algebraPresent
      have algebraSame := congrArg Semantics.Symbolic.Value.Entry.ty algebraEqual
      dsimp only at algebraSame runtimeDecoded decoded
      rw [algebraSame] at runtimeDecoded
      rw [decoded] at runtimeDecoded
      cases runtimeDecoded
      simp only [dite_true, Semantics.Symbolic.Value.Entry.read, Option.bind_some] at ran
      obtain ⟨answers, folded, rfl⟩ := Option.map_eq_some_iff.mp ran
      rw [Semantics.Draw.Decision.map_at]
      exact ⟨_, rfl, foldData_agrees _ _ algebraRelated related folded⟩
    · cases lawful
  · cases ran

end

end RePPL.Choir.Law.Symbolic.Eval.Data
