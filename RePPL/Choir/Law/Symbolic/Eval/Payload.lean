module

public import RePPL.Choir.Law.Symbolic.Eval.Payload.Scalar
public import RePPL.Choir.Law.Symbolic.Eval.Payload.Structure
public import RePPL.Choir.Law.Symbolic.Eval.Payload.Ground
public import RePPL.Choir.Law.Symbolic.Eval.Data

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Symbolic.Eval.Payload

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type Choir.Law Probability.QuasiBorel

theorem unaryPayload_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {mnemonic : Dialect.Mnemonic} {level : Nat}
    {result : Ty} {attributes : List (String × Dialect.Attr)}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (agrees : Store.StoresAgree sample slots store point)
    (lawful : Choir.Law.pureValue slots mnemonic [level] result attributes [] = some value)
    (ran : Semantics.Symbolic.Eval.unaryEntry store mnemonic level result = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  have existsOp : ∃ operand,
      ∃ op : UnaryOp operand result, mnemonic = Dialect.Mnemonic.unary op := by
    unfold Semantics.Symbolic.Eval.unaryEntry at ran
    obtain ⟨entry, present, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨op, named, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨entry.ty, op, (Dialect.Law.unaryOf_mnemonic named).symm⟩
  obtain ⟨operand, op, rfl⟩ := existsOp
  have dispatch : Choir.Law.pureValue slots (Dialect.Mnemonic.unary op) [level] result attributes
        [] = Choir.Law.unaryLaw slots (Dialect.Mnemonic.unary op) level result := by
    cases op <;> rfl
  rw [dispatch] at lawful
  exact Scalar.unaryEntry_agrees agrees _ level result lawful ran

theorem binaryPayload_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {mnemonic : Dialect.Mnemonic} {left right : Nat}
    {result : Ty} {attributes : List (String × Dialect.Attr)}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (agrees : Store.StoresAgree sample slots store point)
    (lawful : Choir.Law.pureValue slots mnemonic [left, right] result attributes [] = some value)
    (ran : Semantics.Symbolic.Eval.binaryEntry store mnemonic left right result = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  have existsOp : ∃ firstTy secondTy,
      ∃ op : BinaryOp firstTy secondTy result,
        mnemonic = Dialect.Mnemonic.binary op ∧
          ∃ first : Semantics.Symbolic.Value firstTy, store left = some ⟨firstTy, first⟩ := by
    unfold Semantics.Symbolic.Eval.binaryEntry at ran
    obtain ⟨⟨firstTy, first⟩, present, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨second, secondPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨op, named, ran⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨firstTy, second.ty, op, (Dialect.Law.binaryOf_mnemonic named).symm, first, present⟩
  obtain ⟨firstTy, secondTy, op, rfl, first, firstPresent⟩ := existsOp
  have dispatch : Choir.Law.pureValue slots (Dialect.Mnemonic.binary op) [left, right] result
        attributes [] =
      Choir.Law.binaryLaw slots (Dialect.Mnemonic.binary op) left right result := by
    cases op <;> try rfl
    case natEq =>
      cases located : Choir.Law.entry slots left with
      | none =>
          simp only [Dialect.Mnemonic.binary, Choir.Law.pureValue, located, Option.bind_none,
            Choir.Law.binaryLaw] at lawful ⊢
      | some locatedEntry =>
          rcases locatedEntry with ⟨ty, bound⟩
          obtain ⟨stored, same, related⟩ := Store.StoresAgree.entry_raw sample slots agrees located firstPresent
          have typed : Ty.nat = ty := congrArg Semantics.Symbolic.Value.Entry.ty same
          cases typed
          simp only [Dialect.Mnemonic.binary, Choir.Law.pureValue, located, Option.bind_some]
  rw [dispatch] at lawful
  exact Scalar.binaryEntry_agrees agrees _ left right result lawful ran

@[runtime_only] def payloadFallback (store : Semantics.Symbolic.Value.Store)
    (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    Option (Semantics.Draw.Decision Semantics.Symbolic.Value.Entry) :=
  let operation := Dialect.Op.mk mnemonic operands result attributes []
  match operation with
  | .mk mnemonic [left, right] result _ [] =>
      match Semantics.Symbolic.Eval.binaryEntry store mnemonic left right result with
      | some answer => some answer
      | none => Semantics.Symbolic.Eval.ground store operation
  | .mk mnemonic [child] result _ [] =>
      match Semantics.Symbolic.Eval.unaryEntry store mnemonic child result with
      | some answer => some answer
      | none => Semantics.Symbolic.Eval.ground store operation
  | _ => Semantics.Symbolic.Eval.ground store operation

theorem payloadFallback_agrees {sample : Probability.Measure.Real.Carrier} {slots : Slots}
    {store : Semantics.Symbolic.Value.Store} {mnemonic : Dialect.Mnemonic} {operands : List Nat}
    {result : Ty} {attributes : List (String × Dialect.Attr)}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    {tree : Semantics.Draw.Decision Semantics.Symbolic.Value.Entry}
    (agrees : Store.StoresAgree sample slots store point)
    (lawful : Choir.Law.pureValue slots mnemonic operands result attributes [] = some value)
    (ran : payloadFallback store mnemonic operands result attributes = some tree) :
    Store.EntryAgrees sample result (tree.at sample) (value point) := by
  cases operands with
  | nil => exact Ground.ground_agrees agrees lawful ran
  | cons first rest =>
      cases rest with
      | nil =>
          change (match Semantics.Symbolic.Eval.unaryEntry store mnemonic first result with
            | some answer => some answer
            | none => Semantics.Symbolic.Eval.ground store (.mk mnemonic [first] result attributes [])) = some tree at ran
          split at ran
          · rename_i answer evaluated
            cases ran
            exact unaryPayload_agrees agrees lawful evaluated
          · exact Ground.ground_agrees agrees lawful ran
      | cons second rest =>
          cases rest with
          | nil =>
              change (match Semantics.Symbolic.Eval.binaryEntry store mnemonic first second result with
                | some answer => some answer
                | none => Semantics.Symbolic.Eval.ground store (.mk mnemonic [first, second] result attributes [])) = some tree at ran
              split at ran
              · rename_i answer evaluated
                cases ran
                exact binaryPayload_agrees agrees lawful evaluated
              · exact Ground.ground_agrees agrees lawful ran
          | cons third rest => exact Ground.ground_agrees agrees lawful ran

theorem payload_correct : Interface.PayloadCorrect := by
  intro sample slots store mnemonic operands result attributes regions point value tree agrees lawful ran
  cases regions with
  | cons region rest => change none = some value at lawful; cases lawful
  | nil =>
      cases mnemonic <;>
        first
          | exact Structure.evalStructure_agrees (by simp) agrees lawful ran
          | exact Data.evalData_agrees agrees lawful ran
          | exact payloadFallback_agrees agrees lawful ran

theorem recorded_correct : Interface.RecordedCorrect := by
  intro sample store operation natural tree recorded ran
  cases operation with
  | mk mnemonic operands result attributes regions =>
      cases mnemonic <;> try cases recorded
      cases operands <;> try cases recorded
      cases result <;> try cases recorded
      cases regions <;> try cases recorded
      change Semantics.Symbolic.Eval.ground store (.mk .natural [] .nat attributes []) = some tree at ran
      obtain ⟨symbolicEntry, symbolicRan, same⟩ := Option.map_eq_some_iff.mp ran
      cases same
      obtain ⟨concreteEntry, concreteRan, embedded⟩ := Option.bind_eq_some_iff.mp symbolicRan
      have naturalRead : concreteEntry.read .nat = some natural :=
        Table.Pure.evalPayload_recorded recorded concreteRan
      rcases concreteEntry with ⟨ty, value⟩
      unfold Dialect.Value.Entry.read at naturalRead
      split at naturalRead
      · rename_i same
        cases same
        have valueEqual : value = natural := Option.some.inj naturalRead
        subst value
        change some (⟨.nat, natural⟩ : Semantics.Symbolic.Value.Entry) = some symbolicEntry at embedded
        cases Option.some.inj embedded
        rfl
      · cases naturalRead

end RePPL.Choir.Law.Symbolic.Eval.Payload
