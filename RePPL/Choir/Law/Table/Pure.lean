module
import RePPL.Choir.Semantics.EvalAttr
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Table.Scalar
public import RePPL.Choir.Law.Table.Data

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Pure

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open Probability.QuasiBorel

theorem ret_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {level : Nat} {ty : Ty}
    {reader : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space ty)}
    (found : read slots level ty = some reader) (attributes : List (String × Dialect.Attr))
    {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalStructure store (.mk .ret [level] ty attributes []) = some entry) :
    Read.EntryAgrees ty entry (reader point) := by
  change (store.read level ty).map (fun value => ⟨ty, value⟩) = some entry at ran
  cases observed : store.read level ty with
  | none => rw [observed] at ran; cases ran
  | some value =>
      have equal : (⟨ty, value⟩ : Dialect.Value.Entry) = entry := by
        simpa only [observed, Option.map_some, Option.some.injEq] using ran
      exact ⟨value, equal.symm, agrees.read found observed⟩

theorem pair_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {first second : Nat} {left right : Ty}
    {head : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space left)}
    {tail : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space right)}
    (headFound : read slots first left = some head)
    (tailFound : read slots second right = some tail) (attributes : List (String × Dialect.Attr))
    {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalStructure store
        (.mk .pair [first, second] (.product left right) attributes []) = some entry) :
    Read.EntryAgrees (.product left right) entry ((Space.pair head tail) point) := by
  change ((store.read first left).bind fun head =>
    (store.read second right).map fun tail => ⟨.product left right, (head, tail)⟩) = some entry at ran
  obtain ⟨firstValue, firstRead, tailRun⟩ := Option.bind_eq_some_iff.mp ran
  cases secondRead : store.read second right with
  | none => rw [secondRead] at tailRun; cases tailRun
  | some secondValue =>
      have equal : (⟨.product left right, (firstValue, secondValue)⟩ : Dialect.Value.Entry) =
          entry := by simpa only [secondRead, Option.map_some, Option.some.injEq] using tailRun
      exact ⟨(firstValue, secondValue), equal.symm, agrees.read headFound firstRead,
        agrees.read tailFound secondRead⟩

theorem select_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {condition onTrue onFalse : Nat} {ty : Ty}
    {flag : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space .bool)}
    {first second : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space ty)}
    (flagFound : read slots condition .bool = some flag)
    (firstFound : read slots onTrue ty = some first)
    (secondFound : read slots onFalse ty = some second) (attributes : List (String × Dialect.Attr))
    {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalStructure store
        (.mk .select [condition, onTrue, onFalse] ty attributes []) = some entry) :
    Read.EntryAgrees ty entry ((Meaning.Space.Operations.choose flag first second) point) := by
  change ((store.read condition .bool).bind fun flag =>
    (store.read (match flag with | true => onTrue | false => onFalse) ty).map
      fun value => ⟨ty, value⟩) = some entry at ran
  obtain ⟨flagValue, flagRead, selectedRun⟩ := Option.bind_eq_some_iff.mp ran
  have flagEqual : flagValue = flag point :=
    (Exact.Representation.Relation.ValueRelated.toAtomic .bool
      (agrees.read flagFound flagRead)).symm
  have decomposed : ∃ value,
      store.read (match flagValue with
            | true => onTrue
            | false => onFalse) ty = some value ∧ (⟨ty, value⟩ : Dialect.Value.Entry) = entry :=
    Option.map_eq_some_iff.mp selectedRun
  obtain ⟨value, selectedRead, equal⟩ := decomposed
  refine ⟨value, equal.symm, ?_⟩
  change Relation.Agrees ty value (match flag point with | true => first point | false => second point)
  rw [← flagEqual]
  cases flagValue with
  | false => exact agrees.read secondFound selectedRead
  | true => exact agrees.read firstFound selectedRead

theorem app_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) {function argument : Nat} {domain result : Ty}
    {call : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space (.arrow domain result))}
    {input : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space domain)}
    (callFound : read slots function (.arrow domain result) = some call)
    (inputFound : read slots argument domain = some input)
    (attributes : List (String × Dialect.Attr)) {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalStructure store
        (.mk .app [function, argument] result attributes []) = some entry) :
    Read.EntryAgrees result entry ((call point) (input point)) := by
  rw [Semantics.Value.evalStructure] at ran
  obtain ⟨functionEntry, functionRead, applied⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨callable, equal, callableAgrees⟩ := agrees.readEntry callFound functionRead
  subst functionEntry
  simp only [ty_walk, Semantics.Value.observedStructureAlgebra, beq_self_eq_true, ite_true,
    dite_true] at applied
  change ((store.read argument domain).bind fun value =>
    (callable value).map fun answer => (⟨result, answer⟩ : Dialect.Value.Entry)) = some entry at applied
  obtain ⟨storedInput, inputRead, called⟩ := Option.bind_eq_some_iff.mp applied
  obtain ⟨answer, answered, equal⟩ := Option.map_eq_some_iff.mp called
  exact ⟨answer, equal.symm,
    callableAgrees storedInput (input point) (agrees.read inputFound inputRead) answer answered⟩

theorem evalPayload_recorded {store : Dialect.Value.Store} {natural : Nat} {operation : Dialect.Op}
    {entry : Dialect.Value.Entry} (recorded : Slot.natural? operation = some natural)
    (ran : Semantics.Value.evalPayload store operation = some entry) :
    entry.read .nat = some natural := by
  cases operation with
  | mk mnemonic operands result attributes regions =>
      cases mnemonic <;> try cases recorded
      cases operands <;> try cases recorded
      cases result <;> try cases recorded
      cases regions <;> try cases recorded
      change naturalOf attributes = some natural at recorded
      unfold naturalOf at recorded
      obtain ⟨integer, integerFound, recorded⟩ := Option.bind_eq_some_iff.mp recorded
      split at recorded
      · rename_i nonnegative
        have entryEqual : (⟨.nat, integer.toNat⟩ : Dialect.Value.Entry) = entry := by
          simpa only [choir_eval, ty_walk, Semantics.Value.observeStructure,
            Semantics.Value.observedStructureAlgebra, Semantics.Value.resultStructureAlgebra,
            integerFound, Option.bind_some, ite_eq_left nonnegative, Option.some.injEq] using ran
        subst entry
        change some integer.toNat = some natural
        exact recorded
      · cases recorded

open Probability.Discrete

private theorem scalarLiteral_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    {mnemonic : Dialect.Mnemonic} {operands : List Nat} {result : Ty}
    {attributes : List (String × Dialect.Attr)}
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {entry : Dialect.Value.Entry}
    (hMem : mnemonic = .real ∨ mnemonic = .nonnegative ∨ mnemonic = .positive ∨
      mnemonic = .interval)
    (lawful : (match operands with
      | [] => scalarLiteralLaw slots mnemonic attributes result
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk mnemonic operands result attributes []) =
      some entry) :
    Read.EntryAgrees result entry (value point) := by
  cases operands with
  | cons _ _ => cases lawful
  | nil =>
      obtain ⟨domain, typed⟩ := scalarLiteralLaw_type lawful
      subst result
      rw [scalarLiteralLaw_real] at lawful
      by_cases matched : (mnemonic == Dialect.realLiteralMnemonic domain) = true
      · rw [ite_eq_left matched] at lawful
        obtain ⟨stored, found, lawful⟩ := Option.bind_eq_some_iff.mp lawful
        by_cases holds : domain.HoldsRat stored = true
        · rw [dite_eq_left holds] at lawful
          cases lawful
          rcases hMem with rfl | rfl | rfl | rfl <;>
            (simp only [Semantics.Value.evalPayload, choir_eval, ty_walk, matched, ↓reduceIte,
              found, Option.bind_some, dite_eq_left holds, Option.some.injEq] at ran;
             exact ⟨_, ran.symm, Scalar.realLiteral_agrees (place := .top) _ _⟩)
        · rw [dite_eq_right holds] at lawful; cases lawful
      · rw [ite_eq_right matched] at lawful; cases lawful

private theorem unary_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {entry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [operand] => unaryLaw slots mnemonic operand result
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk mnemonic operands result attributes []) =
      some entry) :
    Read.EntryAgrees result entry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons operand rest =>
      cases rest with
      | cons _ _ => cases lawful
      | nil => exact Scalar.unaryLaw_agrees agrees mnemonic operand result attributes lawful ran

private theorem binary_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {entry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [left, right] => binaryLaw slots mnemonic left right result
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk mnemonic operands result attributes []) =
      some entry) :
    Read.EntryAgrees result entry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons left rest =>
      cases rest with
      | nil => cases lawful
      | cons right tail =>
          cases tail with
          | cons _ _ => cases lawful
          | nil =>
              exact Scalar.binaryLaw_agrees agrees mnemonic left right result attributes lawful ran

private theorem reduce_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (reduction : Reduction) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {entry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [tensor] => reduceLaw slots reduction tensor result
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store
        (.mk (Dialect.Mnemonic.reduction reduction) operands result attributes []) = some entry) :
    Read.EntryAgrees result entry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons tensor rest =>
      cases rest with
      | cons _ _ => cases lawful
      | nil => exact Scalar.reduction_agrees reduction agrees tensor result attributes lawful ran

private theorem indexPoint_readIndex {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) :
    ∀ shape operands (index : Shape.Index shape),
      indexPoint slots operands shape = some index →
      Semantics.Value.readIndex store operands shape = some index
  | [], [], _, found => by cases found; rfl
  | [], _ :: _, _, found => by cases found
  | _ :: _, [], _, found => by cases found
  | extent :: rest, level :: levels, index, found => by
      rw [indexPoint] at found
      obtain ⟨coordinate, recorded, found⟩ := Option.bind_eq_some_iff.mp found
      split at found
      · rename_i below
        obtain ⟨tail, tailFound, rfl⟩ := Option.map_eq_some_iff.mp found
        rw [Semantics.Value.readIndex, Store.StoresAgree.natural slots agrees recorded,
          Option.bind_some, dite_eq_left below,
          indexPoint_readIndex agrees rest levels tail tailFound, Option.map_some]
      · cases found

private theorem evalPayload_indexArith (store : Dialect.Value.Store) (op : IndexArith)
    (left right : Nat) (res : Ty) (attributes : List (String × Dialect.Attr)) :
    Semantics.Value.evalPayload store
        (.mk (Dialect.Mnemonic.indexArith op) [left, right] res attributes []) =
      Semantics.Value.evalIndexArith store op left right res := by
  cases op <;> simp only [Dialect.Mnemonic.indexArith, Semantics.Value.evalPayload, choir_eval,
    ty_walk]

private theorem indexArith_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (op : IndexArith) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {entry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [left, right] => indexLaw slots op left right result
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store
        (.mk (Dialect.Mnemonic.indexArith op) operands result attributes []) = some entry) :
    Read.EntryAgrees result entry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons left rest =>
      cases rest with
      | nil => cases lawful
      | cons right tail =>
          cases tail with
          | cons _ _ => cases lawful
          | nil =>
              unfold indexLaw at lawful
              obtain ⟨⟨firstTy, firstBound⟩, firstLocated, lawful⟩ :=
                Option.bind_eq_some_iff.mp lawful
              obtain ⟨⟨secondTy, secondBound⟩, secondLocated, lawful⟩ :=
                Option.bind_eq_some_iff.mp lawful
              split at lawful
              · obtain ⟨head, headFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                obtain ⟨tail, tailFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                unfold declared at lawful
                split at lawful
                · rename_i same
                  cases same
                  cases lawful
                  rw [evalPayload_indexArith, Semantics.Value.evalIndexArith] at ran
                  obtain ⟨firstRaw, firstPresent, tailRun⟩ := Option.bind_eq_some_iff.mp ran
                  obtain ⟨secondRaw, secondPresent, done⟩ := Option.bind_eq_some_iff.mp tailRun
                  obtain ⟨first, rfl, firstRelated⟩ := agrees.readEntry headFound firstPresent
                  obtain ⟨second, rfl, secondRelated⟩ := agrees.readEntry tailFound secondPresent
                  simp only [dite_true, Option.some.injEq] at done
                  refine ⟨_, done.symm, ?_⟩
                  have firstSame :=
                    Exact.Representation.Relation.ValueRelated.toAtomic (.index _) firstRelated
                  have secondSame :=
                    Exact.Representation.Relation.ValueRelated.toAtomic (.index _) secondRelated
                  change head point = first at firstSame
                  change tail point = second at secondSame
                  change Relation.Agrees (Checked _) (IndexArith.eval op first second)
                    (IndexArith.eval op (head point) (tail point))
                  rw [firstSame, secondSame]
                  generalize _computed : IndexArith.eval op first second = answer
                  cases answer with
                  | inl answer =>
                      cases answer with
                      | inl index =>
                          exact Exact.Representation.Relation.valueRelated_ofAtomic (.index _) index
                      | inr index =>
                          exact Exact.Representation.Relation.valueRelated_ofAtomic (.index _) index
                  | inr index =>
                      exact Exact.Representation.Relation.valueRelated_ofAtomic (.index _) index
                · cases lawful
              · cases lawful

private theorem first_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [child] => (entry slots child).bind fun found =>
          match found.1 with
          | .product _ right => (read slots child (.product result right)).map fun value =>
              Hom.comp (Space.first _ _) value
          | _ => none
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .first operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons child rest =>
      cases rest with
      | cons _ _ => cases lawful
      | nil =>
          obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          cases ty with
          | product left right =>
              obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
              simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                Semantics.Value.observeStructure, Semantics.Value.observedStructureAlgebra] at ran
              obtain ⟨raw, present, projected⟩ := Option.bind_eq_some_iff.mp ran
              obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
              simp only [ty_walk, dite_true, Option.some.injEq] at projected
              exact ⟨stored.1, projected.symm, related.1⟩
          | _ => cases lawful

private theorem second_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [child] => (entry slots child).bind fun found =>
          match found.1 with
          | .product left _ => (read slots child (.product left result)).map fun value =>
              Hom.comp (Space.second _ _) value
          | _ => none
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .second operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons child rest =>
      cases rest with
      | cons _ _ => cases lawful
      | nil =>
          obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          cases ty with
          | product left right =>
              obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
              simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                Semantics.Value.observeStructure, Semantics.Value.observedStructureAlgebra] at ran
              obtain ⟨raw, present, projected⟩ := Option.bind_eq_some_iff.mp ran
              obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
              simp only [ty_walk, dite_true, Option.some.injEq] at projected
              exact ⟨stored.2, projected.symm, related.2⟩
          | _ => cases lawful

private theorem dataUnroll_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [tree] => (entry slots tree).bind fun found => unrollLaw slots tree result found.1
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .dataUnroll operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons tree rest =>
      cases rest with
      | cons _ _ => cases lawful
      | nil =>
          obtain ⟨⟨ty, bound⟩, located, dispatched⟩ := Option.bind_eq_some_iff.mp lawful
          obtain ⟨children, fields, sort, typed⟩ := unrollLaw_type dispatched
          change ty = .data children fields sort at typed
          subst ty
          rw [unrollLaw_data] at dispatched
          split at dispatched
          · rename_i same
            subst result
            obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp dispatched
            simp only [Semantics.Value.evalPayload, choir_eval, ty_walk, Option.bind_assoc] at ran
            obtain ⟨raw, present, ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
            simp only [Dialect.Value.Entry.tree?_data, Option.bind_some, dite_true,
              Option.some.injEq] at ran
            exact ⟨_, ran.symm, Data.unrollData_agrees _ _ related⟩
          · cases dispatched

private theorem dataFold_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [algebra, tree] =>
          (entry slots tree).bind fun found => foldLaw slots algebra tree result found.1
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .dataFold operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons algebra rest =>
      cases rest with
      | nil => cases lawful
      | cons tree tail =>
          cases tail with
          | cons _ _ => cases lawful
          | nil =>
              obtain ⟨⟨ty, bound⟩, located, dispatched⟩ := Option.bind_eq_some_iff.mp lawful
              obtain ⟨children, fields, sort, typed⟩ := foldLaw_type dispatched
              change ty = .data children fields sort at typed
              subst ty
              rw [foldLaw_data] at dispatched
              obtain ⟨⟨algebraTy, algebraBound⟩, algebraLocated, lawful⟩ :=
                Option.bind_eq_some_iff.mp dispatched
              obtain ⟨results, decoded, lawful⟩ := Option.bind_eq_some_iff.mp lawful
              split at lawful
              · rename_i same
                subst result
                obtain ⟨tuple, tupleFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                  Option.bind_assoc] at ran
                obtain ⟨raw, present, ran⟩ := Option.bind_eq_some_iff.mp ran
                obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
                simp only [Dialect.Value.Entry.tree?_data, Option.bind_some] at ran
                obtain ⟨algebraRaw, algebraPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
                obtain ⟨algebraVal, rfl, algebraRelated⟩ :=
                  agrees.readEntry tupleFound algebraPresent
                obtain ⟨runtimeResults, runtimeDecoded, ran⟩ := Option.bind_eq_some_iff.mp ran
                obtain ⟨_, algebraEqual, _⟩ :=
                  Store.StoresAgree.entry_raw slots agrees algebraLocated algebraPresent
                have algebraSame := congrArg Dialect.Value.Entry.ty algebraEqual
                dsimp only at algebraSame runtimeDecoded decoded
                rw [algebraSame, decoded] at runtimeDecoded
                cases runtimeDecoded
                simp only [dite_true, Dialect.Value.Entry.read, Option.bind_some] at ran
                obtain ⟨answer, folded, rfl⟩ := Option.map_eq_some_iff.mp ran
                exact ⟨_, rfl, Data.foldData_agrees _ _ algebraRelated related folded⟩
              · cases lawful

private theorem tensorIndex_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [tensor, index] => (entry slots tensor).bind fun found =>
          match found.1 with
          | .tensor shape _ =>
              (read slots tensor (.tensor shape result)).bind fun table =>
                (read slots index (.index shape)).map fun coordinate =>
                  Hom.comp (Space.evaluate _ _) (Space.pair table coordinate)
          | _ => none
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .tensorIndex operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons tensor rest =>
      cases rest with
      | nil => cases lawful
      | cons index tail =>
          cases tail with
          | cons _ _ => cases lawful
          | nil =>
              obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
              cases ty with
              | tensor shape _ =>
                  obtain ⟨table, tableFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                  obtain ⟨coordinate, coordinateFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
                  simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                    Semantics.Value.observeStructure,
                    Semantics.Value.observedStructureAlgebra] at ran
                  obtain ⟨raw, present, indexed⟩ := Option.bind_eq_some_iff.mp ran
                  obtain ⟨stored, rfl, related⟩ := agrees.readEntry tableFound present
                  simp only [ty_walk, beq_self_eq_true, ite_true, dite_true] at indexed
                  obtain ⟨idx, indexRead, rfl⟩ := Option.map_eq_some_iff.mp indexed
                  have same := Exact.Representation.Relation.ValueRelated.toAtomic (.index _)
                    (agrees.read coordinateFound indexRead)
                  change coordinate point = idx at same
                  refine ⟨_, rfl, ?_⟩
                  change Relation.Agrees _ (stored idx) (table point (coordinate point))
                  rw [same]
                  exact related idx
              | _ => cases lawful

private theorem dotGeneral_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [lhs, rhs] => dotGeneralLaw slots lhs rhs result attributes
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .dotGeneral operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons lhs rest =>
      cases rest with
      | nil => cases lawful
      | cons rhs tail =>
          cases tail with
          | cons _ _ => cases lawful
          | nil =>
              cases result with
              | tensor outShape elem =>
                  cases elem with
                  | real d =>
                      unfold dotGeneralLaw at lawful
                      dsimp only at lawful
                      split at lawful
                      · rename_i row
                        obtain ⟨spec, specFound, lawful1⟩ := Option.bind_eq_some_iff.mp lawful
                        obtain ⟨⟨lhsTy, _⟩, _, lawful2⟩ := Option.bind_eq_some_iff.mp lawful1
                        obtain ⟨⟨rhsTy, _⟩, _, lawful3⟩ := Option.bind_eq_some_iff.mp lawful2
                        cases lhsTy with
                        | tensor lhsShape lhsElem =>
                            cases lhsElem with
                            | real dL =>
                                cases rhsTy with
                                | tensor rhsShape rhsElem =>
                                    cases rhsElem with
                                    | real dR =>
                                        dsimp only at lawful3
                                        split at lawful3
                                        · rename_i same
                                          rcases same with ⟨hL, hR⟩
                                          subst dL
                                          subst dR
                                          split at lawful3
                                          · rename_i valid
                                            obtain ⟨lhsVal, lhsFound, lawful4⟩ :=
                                              Option.bind_eq_some_iff.mp lawful3
                                            obtain ⟨rhsVal, rhsFound, rfl⟩ :=
                                              Option.map_eq_some_iff.mp lawful4
                                            simp only [Semantics.Value.evalPayload, choir_eval,
                                              Semantics.Value.dotGeneralEntry, row, ↓reduceDIte,
                                              specFound, Option.bind_some] at ran
                                            obtain ⟨lhsRaw, lhsPresent, ran⟩ :=
                                              Option.bind_eq_some_iff.mp ran
                                            obtain ⟨rhsRaw, rhsPresent, ran⟩ :=
                                              Option.bind_eq_some_iff.mp ran
                                            obtain ⟨storedLhs, rfl, relatedLhs⟩ :=
                                              agrees.readEntry lhsFound lhsPresent
                                            obtain ⟨storedRhs, rfl, relatedRhs⟩ :=
                                              agrees.readEntry rhsFound rhsPresent
                                            simp only [and_self, ↓reduceDIte, valid,
                                              Option.some.injEq] at ran
                                            refine ⟨_, ran.symm, ?_⟩
                                            intro outIdx
                                            have eachLhs : ∀ index, lhsVal point index =
                                                ⟨(storedLhs index).val.denote,
                                                  (storedLhs index).property⟩ := fun index =>
                                              Exact.Representation.Relation.ValueRelated.toAtomic
                                                (.real d) (relatedLhs index)
                                            have eachRhs : ∀ index, rhsVal point index =
                                                ⟨(storedRhs index).val.denote,
                                                  (storedRhs index).property⟩ := fun index =>
                                              Exact.Representation.Relation.ValueRelated.toAtomic
                                                (.real d) (relatedRhs index)
                                            change Relation.Agrees (.real d)
                                              (Exact.Core.base.dotGeneralAt spec valid d row
                                                storedLhs storedRhs outIdx)
                                              (Carrier.Base.base.dotGeneralAt spec valid d row
                                                (fun index => lhsVal point index)
                                                (fun index => rhsVal point index) outIdx)
                                            rw [funext eachLhs, funext eachRhs,
                                              Exact.Representation.Value.realDotGeneral_represents
                                                spec valid d row storedLhs storedRhs outIdx]
                                            exact Exact.Representation.Relation.valueRelated_ofAtomic
                                              (.real d) _
                                          · cases lawful3
                                        · cases lawful3
                                    | _ => cases lawful3
                                | _ => cases lawful3
                            | _ => cases lawful3
                        | _ => cases lawful3
                      · cases lawful
                  | _ => cases lawful
              | _ => cases lawful

private theorem scatterAdd_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : (match operands with
      | [baseLevel, idxLevel, updLevel] => scatterAddLaw slots baseLevel idxLevel updLevel result
      | _ => none) = some value)
    (ran : Semantics.Value.evalPayload store (.mk .scatterAdd operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons baseLevel rest =>
      cases rest with
      | nil => cases lawful
      | cons idxLevel rest =>
          cases rest with
          | nil => cases lawful
          | cons updLevel tail =>
              cases tail with
              | cons _ _ => cases lawful
              | nil =>
                  cases result with
                  | tensor targetShape elem =>
                      cases elem with
                      | real d =>
                          unfold scatterAddLaw at lawful
                          dsimp only at lawful
                          split at lawful
                          · rename_i row
                            obtain ⟨baseVal, baseFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                            obtain ⟨⟨idxTy, _⟩, _, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                            cases idxTy with
                            | tensor updateShape idxElem =>
                                cases idxElem with
                                | index targetShape' =>
                                    dsimp only at lawful
                                    split at lawful
                                    · rename_i sameShape
                                      subst targetShape'
                                      obtain ⟨idxVal, idxFound, lawful⟩ :=
                                        Option.bind_eq_some_iff.mp lawful
                                      obtain ⟨updVal, updFound, rfl⟩ :=
                                        Option.map_eq_some_iff.mp lawful
                                      simp only [Semantics.Value.evalPayload, choir_eval,
                                        Semantics.Value.scatterAddEntry, row, ↓reduceDIte] at ran
                                      obtain ⟨storedBase, baseRead, ran⟩ :=
                                        Option.bind_eq_some_iff.mp ran
                                      obtain ⟨idxRaw, idxPresent, ran⟩ :=
                                        Option.bind_eq_some_iff.mp ran
                                      obtain ⟨storedIdx, rfl, relatedIdx⟩ :=
                                        agrees.readEntry idxFound idxPresent
                                      simp only [↓reduceDIte] at ran
                                      obtain ⟨storedUpd, updRead, ran⟩ :=
                                        Option.map_eq_some_iff.mp ran
                                      have relatedBase := agrees.read baseFound baseRead
                                      have relatedUpd := agrees.read updFound updRead
                                      refine ⟨_, ran.symm, ?_⟩
                                      intro position
                                      have eachBase : ∀ index, baseVal point index =
                                          ⟨(storedBase index).val.denote,
                                            (storedBase index).property⟩ := fun index =>
                                        Exact.Representation.Relation.ValueRelated.toAtomic
                                          (.real d) (relatedBase index)
                                      have eachIdx : ∀ index, idxVal point index =
                                          storedIdx index := fun index =>
                                        Exact.Representation.Relation.ValueRelated.toAtomic
                                          (.index targetShape) (relatedIdx index)
                                      have eachUpd : ∀ index, updVal point index =
                                          ⟨(storedUpd index).val.denote,
                                            (storedUpd index).property⟩ := fun index =>
                                        Exact.Representation.Relation.ValueRelated.toAtomic
                                          (.real d) (relatedUpd index)
                                      change Relation.Agrees (.real d)
                                        (Exact.Core.base.scatterAddAt d row storedBase storedIdx
                                          storedUpd position)
                                        (Carrier.Base.base.scatterAddAt d row
                                          (fun index => baseVal point index)
                                          (fun index => idxVal point index)
                                          (fun index => updVal point index) position)
                                      rw [funext eachBase, funext eachIdx, funext eachUpd,
                                        Exact.Representation.Value.realScatterAdd_represents
                                          d row storedBase storedIdx storedUpd position]
                                      exact Exact.Representation.Relation.valueRelated_ofAtomic
                                        (.real d) _
                                    · cases lawful
                                | _ => cases lawful
                            | _ => cases lawful
                          · cases lawful
                      | _ => cases lawful
                  | _ => cases lawful

private theorem indexEq_pure_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point)
    (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space result)}
    {valEntry : Dialect.Value.Entry}
    (lawful : pureValue slots .indexEq operands result attributes [] = some value)
    (ran : Semantics.Value.evalPayload store (.mk .indexEq operands result attributes []) =
      some valEntry) :
    Read.EntryAgrees result valEntry (value point) := by
  cases operands with
  | nil => cases lawful
  | cons left rest =>
      cases rest with
      | nil => cases lawful
      | cons right tail =>
          cases tail with
          | cons _ _ => cases lawful
          | nil =>
              cases result with
              | bool =>
                  obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                  cases ty with
                  | index shape =>
                      obtain ⟨head, headFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                      obtain ⟨tail, tailFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
                      simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                        Semantics.Value.observeStructure, Semantics.Value.observedStructureAlgebra,
                        Semantics.Value.resultStructureAlgebra] at ran
                      obtain ⟨raw, present, compared⟩ := Option.bind_eq_some_iff.mp ran
                      obtain ⟨first, rfl, firstRelated⟩ := agrees.readEntry headFound present
                      obtain ⟨second, secondRead, rfl⟩ := Option.map_eq_some_iff.mp compared
                      have firstSame :=
                        Exact.Representation.Relation.ValueRelated.toAtomic (.index _) firstRelated
                      have secondSame :=
                        Exact.Representation.Relation.ValueRelated.toAtomic (.index _)
                          (agrees.read tailFound secondRead)
                      change head point = first at firstSame
                      change tail point = second at secondSame
                      refine ⟨_, rfl, ?_⟩
                      change Relation.Agrees .bool _
                        ((Meaning.Space.Atoms.indexEq _) (head point, tail point))
                      rw [firstSame, secondSame]
                      exact Exact.Representation.Relation.valueRelated_ofAtomic .bool _
                  | _ => exact Scalar.binaryLaw_agrees agrees _ _ _ _ attributes lawful ran
              | _ => cases lawful

theorem pureValue_agrees :
    ∀ (slots : Slots) (store : Dialect.Value.Store) (mnemonic : Dialect.Mnemonic)
      (operands : List Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
      (regions : List Dialect.Region)
      (point : (Meaning.Space.Types.environment (context slots)).Carrier)
      (value : Hom (Meaning.Space.Types.environment (context slots))
        (Meaning.Space.Types.space result))
      (entry : Dialect.Value.Entry),
      Store.StoresAgree slots store point →
        pureValue slots mnemonic operands result attributes regions = some value →
        Semantics.Value.evalPayload store (.mk mnemonic operands result attributes regions) =
          some entry →
        Read.EntryAgrees result entry (value point) := by
  intro slots store mnemonic operands result attributes regions point value entry agrees lawful ran
  cases regions with
  | cons region rest =>
      change none = some value at lawful
      cases lawful
  | nil =>
      cases mnemonic
      case unit =>
        cases operands with
        | cons _ _ => cases lawful
        | nil =>
            cases result with
            | unit =>
                cases lawful
                simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                  Option.some.injEq] at ran
                exact ⟨(), ran.symm, Exact.Representation.Relation.valueRelated_ofAtomic .unit ()⟩
            | _ => cases lawful
      case boolean =>
        cases operands with
        | cons _ _ => cases lawful
        | nil =>
            cases result with
            | bool =>
                obtain ⟨stored, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                simp only [Semantics.Value.evalPayload, choir_eval, ty_walk, found,
                  Option.map_some, Option.some.injEq] at ran
                exact ⟨stored, ran.symm,
                  Exact.Representation.Relation.valueRelated_ofAtomic .bool stored⟩
            | _ => cases lawful
      case atom =>
        cases operands with
        | cons _ _ => cases lawful
        | nil =>
            cases result with
            | atom =>
                obtain ⟨stored, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                simp only [Semantics.Value.evalPayload, choir_eval, ty_walk, found,
                  Option.map_some, Option.some.injEq] at ran
                exact ⟨stored, ran.symm,
                  Exact.Representation.Relation.valueRelated_ofAtomic .atom stored⟩
            | _ => cases lawful
      case natural =>
        cases operands with
        | cons _ _ => cases lawful
        | nil =>
            cases result with
            | nat =>
                obtain ⟨stored, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                unfold naturalOf at found
                obtain ⟨integer, integerFound, found⟩ := Option.bind_eq_some_iff.mp found
                split at found
                · rename_i nonnegative
                  cases found
                  simp only [Semantics.Value.evalPayload, choir_eval, ty_walk, integerFound,
                    Option.bind_some, ite_eq_left nonnegative, Option.some.injEq] at ran
                  exact ⟨integer.toNat, ran.symm,
                    Exact.Representation.Relation.valueRelated_ofAtomic .nat integer.toNat⟩
                · cases found
            | _ => cases lawful
      case real => exact scalarLiteral_pure_agrees (Or.inl rfl) lawful ran
      case nonnegative => exact scalarLiteral_pure_agrees (Or.inr (Or.inl rfl)) lawful ran
      case positive => exact scalarLiteral_pure_agrees (Or.inr (Or.inr (Or.inl rfl))) lawful ran
      case interval => exact scalarLiteral_pure_agrees (Or.inr (Or.inr (Or.inr rfl))) lawful ran
      case realWiden | realClassify | natToReal | natFloor | toNNReal | realNeg | realSqrt
        | realExp | realLog | realLgamma | realLog1p
        | realSin | realCos | realAtan | realNormalCdf | realLogNormalCdf | realTanh | realLogistic =>
        exact unary_pure_agrees agrees _ operands result attributes lawful ran
      case realAdd | realMul | realSub | realDiv | realLt | natAdd | natSub | natMul | natDiv
        | natMod | natLt =>
        exact binary_pure_agrees agrees _ operands result attributes lawful ran
      case requirePositiveTotal =>
        cases operands with
        | nil => cases lawful
        | cons child rest =>
            cases rest with
            | cons _ _ => cases lawful
            | nil =>
                cases result with
                | tensor shape elem =>
                    cases elem with
                    | real dom =>
                        cases dom with
                        | nonneg =>
                            change ((store.read child (.tensor shape (.real .nonneg))).bind
                              fun weights =>
                                if (Shape.fold Exact.Term.NNTerm.add Exact.Term.NNTerm.zero
                                      weights).positive? == some true then
                                  some ⟨.tensor shape (.real .nonneg), weights⟩
                                else none) = some entry at ran
                            obtain ⟨weights, found, ran⟩ := Option.bind_eq_some_iff.mp ran
                            split at ran
                            · cases ran
                              exact ⟨weights, rfl, agrees.read lawful found⟩
                            · cases ran
                        | _ => cases lawful
                    | _ => cases lawful
                | _ => cases lawful
      case ret =>
        cases operands with
        | nil => cases lawful
        | cons level rest =>
            cases rest with
            | cons _ _ => cases lawful
            | nil => exact ret_agrees agrees lawful attributes ran
      case pair =>
        cases operands with
        | nil => cases lawful
        | cons first rest =>
            cases rest with
            | nil => cases lawful
            | cons second tail =>
                cases tail with
                | cons _ _ => cases lawful
                | nil =>
                    cases result with
                    | product left right =>
                        obtain ⟨head, headFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                        obtain ⟨tailVal, tailFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
                        exact pair_agrees agrees headFound tailFound attributes ran
                    | _ => cases lawful
      case select =>
        cases operands with
        | nil => cases lawful
        | cons condition rest =>
            cases rest with
            | nil => cases lawful
            | cons onTrue rest =>
                cases rest with
                | nil => cases lawful
                | cons onFalse tail =>
                    cases tail with
                    | cons _ _ => cases lawful
                    | nil =>
                        obtain ⟨flag, flagFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                        obtain ⟨first, firstFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                        obtain ⟨second, secondFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
                        exact select_agrees agrees flagFound firstFound secondFound attributes ran
      case app =>
        cases operands with
        | nil => cases lawful
        | cons function rest =>
            cases rest with
            | nil => cases lawful
            | cons argument tail =>
                cases tail with
                | cons _ _ => cases lawful
                | nil =>
                    obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                    cases ty with
                    | arrow domain _ =>
                        obtain ⟨call, callFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                        obtain ⟨input, inputFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
                        exact app_agrees agrees callFound inputFound attributes ran
                    | _ => cases lawful
      case first => exact first_pure_agrees agrees operands result attributes lawful ran
      case second => exact second_pure_agrees agrees operands result attributes lawful ran
      case inl =>
        cases operands with
        | nil => cases lawful
        | cons child rest =>
            cases rest with
            | cons _ _ => cases lawful
            | nil =>
                cases result with
                | sum left right =>
                    obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                    simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                      Semantics.Value.resultStructureAlgebra] at ran
                    obtain ⟨stored, read, rfl⟩ := Option.map_eq_some_iff.mp ran
                    exact ⟨_, rfl, agrees.read found read⟩
                | _ => cases lawful
      case inr =>
        cases operands with
        | nil => cases lawful
        | cons child rest =>
            cases rest with
            | cons _ _ => cases lawful
            | nil =>
                cases result with
                | sum left right =>
                    obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                    simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                      Semantics.Value.resultStructureAlgebra] at ran
                    obtain ⟨stored, read, rfl⟩ := Option.map_eq_some_iff.mp ran
                    exact ⟨_, rfl, agrees.read found read⟩
                | _ => cases lawful
      case dataRoll =>
        cases operands with
        | nil => cases lawful
        | cons layer rest =>
            cases rest with
            | cons _ _ => cases lawful
            | nil =>
                change rollLaw slots layer result = some value at lawful
                obtain ⟨children, fields, sort, typed⟩ := rollLaw_type lawful
                subst result
                rw [rollLaw_data] at lawful
                obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                change ((store.read _ _).map fun value =>
                  ⟨_, Semantics.Data.rollData _ _ value⟩) = some entry at ran
                obtain ⟨stored, present, rfl⟩ := Option.map_eq_some_iff.mp ran
                exact ⟨_, rfl, Data.rollData_agrees _ _ (agrees.read found present)⟩
      case positions =>
        cases operands with
        | cons _ _ => cases lawful
        | nil =>
            change positionsLaw slots result = some value at lawful
            obtain ⟨shape, typed⟩ := positionsLaw_type lawful
            subst result
            rw [positionsLaw_list] at lawful
            cases lawful
            simp only [Semantics.Value.evalPayload, choir_eval, Semantics.Data.positionsAt_list,
              Option.map_some, Option.some.injEq] at ran
            exact ⟨_, ran.symm, Data.positionsData_agrees shape
              (Exact.Representation.Relation.valueRelated_ofAtomic .unit ())
              (fun index => Exact.Representation.Relation.valueRelated_ofAtomic (.index shape) index)
              (Shape.enumerate shape)⟩
      case dataUnroll => exact dataUnroll_pure_agrees agrees operands result attributes lawful ran
      case dataFold => exact dataFold_pure_agrees agrees operands result attributes lawful ran
      case tensorIndex => exact tensorIndex_pure_agrees agrees operands result attributes lawful ran
      case dotGeneral => exact dotGeneral_pure_agrees agrees operands result attributes lawful ran
      case scatterAdd => exact scatterAdd_pure_agrees agrees operands result attributes lawful ran
      case atomEq =>
        cases operands with
        | nil => cases lawful
        | cons left rest =>
            cases rest with
            | nil => cases lawful
            | cons right tail =>
                cases tail with
                | cons _ _ => cases lawful
                | nil =>
                    cases result with
                    | bool =>
                        obtain ⟨head, headFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
                        obtain ⟨tailVal, tailFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
                        simp only [Semantics.Value.evalPayload, choir_eval, ty_walk] at ran
                        obtain ⟨first, firstRead, tailRun⟩ := Option.bind_eq_some_iff.mp ran
                        obtain ⟨second, secondRead, rfl⟩ := Option.map_eq_some_iff.mp tailRun
                        have firstSame :=
                          Exact.Representation.Relation.ValueRelated.toAtomic .atom
                            (agrees.read headFound firstRead)
                        have secondSame :=
                          Exact.Representation.Relation.ValueRelated.toAtomic .atom
                            (agrees.read tailFound secondRead)
                        change head point = first at firstSame
                        change tailVal point = second at secondSame
                        refine ⟨_, rfl, ?_⟩
                        change Relation.Agrees .bool _
                          ((Meaning.Space.Atoms.atomEq) (head point, tailVal point))
                        rw [firstSame, secondSame]
                        exact Exact.Representation.Relation.valueRelated_ofAtomic .bool _
                    | _ => cases lawful
      case realPi =>
        cases operands with
        | nil => cases lawful
        | cons _ rest =>
            cases rest with
            | cons _ _ => cases lawful
            | nil =>
                cases result with
                | real dom =>
                    cases dom with
                    | positive =>
                        cases lawful
                        simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
                          Option.some.injEq] at ran
                        exact ⟨_, ran.symm, _, rfl,
                          Meaning.Space.Relation.nullaryValue_related .pi⟩
                    | _ => cases lawful
                | _ => cases lawful
      case valueCase | lam | tabulate | uniform | categorical | codeCase
        | vmap | stateLoop | fail | program | yield | dataChain | shapeChain =>
        cases lawful
      case index =>
        cases result with
        | index shape =>
            obtain ⟨coordinate, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
            simp only [Semantics.Value.evalPayload, choir_eval, ty_walk,
              Semantics.Value.resultStructureAlgebra, beq_self_eq_true, ite_true,
              indexPoint_readIndex agrees shape operands coordinate found,
              Option.map_some, Option.some.injEq] at ran
            exact ⟨coordinate, ran.symm,
              Exact.Representation.Relation.valueRelated_ofAtomic (.index shape) coordinate⟩
        | _ => cases lawful
      case indexAdd =>
        exact indexArith_pure_agrees agrees .add operands result attributes lawful ran
      case indexSub =>
        exact indexArith_pure_agrees agrees .sub operands result attributes lawful ran
      case indexEq => exact indexEq_pure_agrees agrees operands result attributes lawful ran
      case reduceSum =>
        exact reduce_pure_agrees agrees .sum operands result attributes lawful ran
      case reduceMax =>
        exact reduce_pure_agrees agrees .max operands result attributes lawful ran
      case reduceMin =>
        exact reduce_pure_agrees agrees .min operands result attributes lawful ran
      case reduceProd =>
        exact reduce_pure_agrees agrees .prod operands result attributes lawful ran
      case tensor =>
        cases operands with
        | cons _ _ => cases lawful
        | nil =>
            cases result with
            | tensor shape element =>
                obtain ⟨table, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
                obtain ⟨attr, attributeFound, pointRead⟩ := Option.bind_eq_some_iff.mp found
                simp only [Semantics.Value.evalPayload, choir_eval, ty_walk, attributeFound,
                  Option.bind_some] at ran
                obtain ⟨stored, storedRead, rfl⟩ := Option.map_eq_some_iff.mp ran
                refine ⟨stored, rfl, ?_⟩
                exact Scalar.tensorRead_agrees (Relation.Agrees _) (Semantics.Value.readScalar _)
                  (scalarPoint _)
                  (fun attr stored point read law => Scalar.scalarRead_agrees _ attr read law)
                  _ attr stored table storedRead pointRead
            | _ => cases lawful

end RePPL.Choir.Law.Table.Pure
