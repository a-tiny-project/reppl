module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Symbolic.Eval.Interface

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Payload.Structure

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

theorem ret_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) {level : Nat} {ty : Ty}
    {reader : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space ty)}
    (found : Law.read slots level ty = some reader) (attributes : List (String × Dialect.Attr))
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalStructure store (.mk .ret [level] ty attributes []) =
      some tree) : Store.EntryAgrees sample ty (tree.at sample) (reader point) := by
  change (store.read level ty).map (fun value => Semantics.Draw.Decision.leaf ⟨ty, value⟩) = some tree at ran
  obtain ⟨value, observed, same⟩ := Option.map_eq_some_iff.mp ran
  cases same
  exact ⟨value, rfl, agrees.read found observed⟩

theorem pair_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) {first second : Nat} {left right : Ty}
    {head : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space left)}
    {tail : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space right)}
    (headFound : Law.read slots first left = some head)
    (tailFound : Law.read slots second right = some tail)
    (attributes : List (String × Dialect.Attr))
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalStructure store
        (.mk .pair [first, second] (.product left right) attributes []) = some tree) :
    Store.EntryAgrees sample (.product left right) (tree.at sample)
      ((Space.pair head tail) point) := by
  change ((store.read first left).bind fun head =>
    (store.read second right).bind fun tail => some (Semantics.Draw.Decision.leaf ⟨.product left right, (head, tail)⟩)) = some tree at ran
  obtain ⟨firstValue, firstRead, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨secondValue, secondRead, same⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj same
  exact ⟨(firstValue, secondValue), rfl, agrees.read headFound firstRead,
    agrees.read tailFound secondRead⟩

theorem select_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) {condition onTrue onFalse : Nat} {ty : Ty}
    {flag : Hom (Meaning.Space.Types.environment (context slots)) (Meaning.Space.Types.space .bool)}
    {first second : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space ty)}
    (flagFound : Law.read slots condition .bool = some flag)
    (firstFound : Law.read slots onTrue ty = some first)
    (secondFound : Law.read slots onFalse ty = some second)
    (attributes : List (String × Dialect.Attr))
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalStructure store
        (.mk .select [condition, onTrue, onFalse] ty attributes []) = some tree) :
    Store.EntryAgrees sample ty (tree.at sample)
      ((Meaning.Space.Operations.choose flag first second) point) := by
  change ((store.read condition .bool).bind fun (selected : Bool) =>
    (store.read (if selected = true then onTrue else onFalse) ty).bind fun value =>
      some (Semantics.Draw.Decision.leaf ⟨ty, value⟩)) = some tree at ran
  obtain ⟨flagValue, flagRead, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨value, selectedRead, same⟩ := Option.bind_eq_some_iff.mp ran
  cases Option.some.inj same
  have flagEqual : flagValue = flag point := agrees.read flagFound flagRead
  refine ⟨value, rfl, ?_⟩
  change Agrees sample ty value (match flag point with | true => first point | false => second point)
  rw [← flagEqual]
  cases flagValue with
  | false => exact agrees.read secondFound selectedRead
  | true => exact agrees.read firstFound selectedRead

theorem app_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree sample slots store point) {function argument : Nat}
    {domain result : Ty}
    {call : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space (.arrow domain result))}
    {input : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space domain)}
    (callFound : Law.read slots function (.arrow domain result) = some call)
    (inputFound : Law.read slots argument domain = some input)
    (attributes : List (String × Dialect.Attr))
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (ran : Semantics.Symbolic.Eval.evalStructure store
        (.mk .app [function, argument] result attributes []) = some tree) :
    Store.EntryAgrees sample result (tree.at sample) ((call point) (input point)) := by
  change ((store function).bind fun entry =>
    TyFold.Lazy.walk (Semantics.Symbolic.Eval.observedStructureAlgebra store .app argument result) entry.ty entry.value) = some tree at ran
  obtain ⟨functionEntry, functionRead, applied⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨callable, rfl, callableAgrees⟩ := agrees.readEntry callFound functionRead
  simp only [ty_walk, Semantics.Symbolic.Eval.observedStructureAlgebra, beq_self_eq_true,
    ↓reduceIte, ↓reduceDIte] at applied
  change ((store.read argument domain).bind fun value =>
    (callable value).map fun answers => answers.map fun answer => ⟨result, answer⟩) = some tree at applied
  obtain ⟨storedInput, inputRead, called⟩ := Option.bind_eq_some_iff.mp applied
  obtain ⟨answers, answered, same⟩ := Option.map_eq_some_iff.mp called
  cases same
  rw [Semantics.Draw.Decision.map_at]
  exact ⟨answers.at sample, rfl,
    callableAgrees storedInput (input point) (agrees.read inputFound inputRead) answers answered⟩

theorem evalStructure_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {mnemonic : Dialect.Mnemonic} {operands : List Nat}
    {result : Ty} {attributes : List (String × Dialect.Attr)} {regions : List Dialect.Region}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (supported : mnemonic ∈ [.pair, .first, .second, .inl, .inr, .select, .ret, .app, .tensorIndex])
    (agrees : Store.StoresAgree sample slots store point)
    (lawful : Choir.Law.pureValue slots mnemonic operands result attributes regions = some value)
    (ran : Semantics.Symbolic.Eval.evalStructure store
        (.mk mnemonic operands result attributes regions) = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  cases regions with
  | cons region rest => change none = some value at lawful; cases lawful
  | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at supported
      rcases supported with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨head, headFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          obtain ⟨tail, tailFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
          exact pair_agrees agrees headFound tailFound attributes ran
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          split at lawful
          · obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
            change ((store _).bind fun entry =>
              TyFold.Lazy.walk (Semantics.Symbolic.Eval.observedStructureAlgebra store .first 0 result) entry.ty entry.value) = some tree at ran
            obtain ⟨raw, present, projected⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
            simp only [ty_walk, Semantics.Symbolic.Eval.observedStructureAlgebra,
              ↓reduceDIte] at projected
            change some (Semantics.Draw.Decision.leaf ⟨result, stored.1⟩) = some tree at projected
            cases Option.some.inj projected
            exact ⟨stored.1, rfl, related.1⟩
          · cases lawful
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          split at lawful
          · obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
            change ((store _).bind fun entry =>
              TyFold.Lazy.walk (Semantics.Symbolic.Eval.observedStructureAlgebra store .second 0 result) entry.ty entry.value) = some tree at ran
            obtain ⟨raw, present, projected⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
            simp only [ty_walk, Semantics.Symbolic.Eval.observedStructureAlgebra,
              ↓reduceDIte] at projected
            change some (Semantics.Draw.Decision.leaf ⟨result, stored.2⟩) = some tree at projected
            cases Option.some.inj projected
            exact ⟨stored.2, rfl, related.2⟩
          · cases lawful
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
          simp only [Semantics.Symbolic.Eval.evalStructure, ty_walk,
            Semantics.Symbolic.Eval.resultStructureAlgebra] at ran
          obtain ⟨stored, observed, same⟩ := Option.map_eq_some_iff.mp ran
          cases same
          exact ⟨_, rfl, agrees.read found observed⟩
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
          simp only [Semantics.Symbolic.Eval.evalStructure, ty_walk,
            Semantics.Symbolic.Eval.resultStructureAlgebra] at ran
          obtain ⟨stored, observed, same⟩ := Option.map_eq_some_iff.mp ran
          cases same
          exact ⟨_, rfl, agrees.read found observed⟩
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨flag, flagFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          obtain ⟨first, firstFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          obtain ⟨second, secondFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
          exact select_agrees agrees flagFound firstFound secondFound attributes ran
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · exact ret_agrees agrees lawful attributes ran
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          split at lawful
          · obtain ⟨call, callFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
            obtain ⟨input, inputFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
            exact app_agrees agrees callFound inputFound attributes ran
          · cases lawful
        · cases lawful
      · simp only [Choir.Law.pureValue] at lawful
        split at lawful
        · obtain ⟨⟨ty, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
          split at lawful
          · obtain ⟨table, tableFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
            obtain ⟨coordinate, coordinateFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
            change ((store _).bind fun entry =>
              TyFold.Lazy.walk (Semantics.Symbolic.Eval.observedStructureAlgebra store .tensorIndex _ result) entry.ty entry.value) = some tree at ran
            obtain ⟨raw, present, indexed⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨stored, rfl, related⟩ := agrees.readEntry tableFound present
            simp only [ty_walk, Semantics.Symbolic.Eval.observedStructureAlgebra, beq_self_eq_true,
              ↓reduceIte, ↓reduceDIte] at indexed
            obtain ⟨index, indexRead, same⟩ := Option.map_eq_some_iff.mp indexed
            cases same
            have equal : index = coordinate point := agrees.read coordinateFound indexRead
            refine ⟨stored index, rfl, ?_⟩
            change Agrees sample _ (stored index) (table point (coordinate point))
            rw [← equal]
            exact related index
          · cases lawful
        · cases lawful

end RePPL.Choir.Law.Symbolic.Eval.Payload.Structure
