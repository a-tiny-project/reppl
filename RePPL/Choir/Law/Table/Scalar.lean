module
import RePPL.Choir.Semantics.EvalAttr
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Table.Read

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Scalar

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type Probability.QuasiBorel Probability.Discrete

theorem storedUnary_agrees {operand result : Ty} (op : UnaryOp operand result)
    {stored : Dialect.Value operand} {point : (Meaning.Space.Types.space operand).Carrier}
    (related : Relation.Agrees operand stored point) {answer : Dialect.Value result}
    (ran : Semantics.Value.storedUnary op stored = some answer) :
    Relation.Agrees result answer ((Meaning.Space.Operations.unaryValue op) point) := by
  cases op <;> try exact Value.decidedUnary_related _ related ran
  case classify d =>
    have correct := Value.decidedUnary_related (.classify d) related ran
    cases answer with
    | inl value =>
      obtain ⟨point, equal, related⟩ := correct.inl
      simp only [Probability.QuasiBorel.Hom.apply]
      rw [equal]
      exact related
    | inr value =>
      obtain ⟨point, equal, related⟩ := correct.inr
      simp only [Probability.QuasiBorel.Hom.apply]
      rw [equal]
      exact related

theorem storedBinary_agrees {left right result : Ty} (op : BinaryOp left right result)
    {first : Dialect.Value left} {second : Dialect.Value right}
    {firstPoint : (Meaning.Space.Types.space left).Carrier}
    {secondPoint : (Meaning.Space.Types.space right).Carrier}
    (firstRelated : Relation.Agrees left first firstPoint)
    (secondRelated : Relation.Agrees right second secondPoint) {answer : Dialect.Value result}
    (ran : Semantics.Value.storedBinary op first second = some answer) :
    Relation.Agrees result answer
      ((Meaning.Space.Operations.binaryValue op) (firstPoint, secondPoint)) := by
  cases op <;> exact Value.decidedBinary_related _ firstRelated secondRelated ran

theorem unaryLaw_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) (mnemonic : Dialect.Mnemonic) (level : Nat)
    (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    (lawful : unaryLaw slots mnemonic level result = some value) {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalPayload store (.mk mnemonic [level] result attributes []) =
      some entry) : Read.EntryAgrees result entry (value point) := by
  unfold unaryLaw at lawful
  obtain ⟨⟨operand, bound⟩, located, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨op, named, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨reader, found, rfl⟩ := Option.map_eq_some_iff.mp lawful
  have dispatch : Semantics.Value.evalPayload store (.mk mnemonic [level] result attributes []) =
      Semantics.Value.unaryEntry store mnemonic level result := by
    rw [← Dialect.Law.unaryOf_mnemonic named]
    cases op <;> rfl
  rw [dispatch] at ran
  unfold Semantics.Value.unaryEntry at ran
  obtain ⟨raw, present, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
  change ((Dialect.Law.unaryOf mnemonic operand result).bind fun decoded =>
    (Semantics.Value.storedUnary decoded stored).bind fun answer => some (⟨result, answer⟩ : Dialect.Value.Entry)) = some entry at ran
  rw [named, Option.bind_some] at ran
  obtain ⟨answer, answered, equal⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨answer, (Option.some.inj equal).symm, storedUnary_agrees op related answered⟩

theorem binaryLaw_agrees {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) (mnemonic : Dialect.Mnemonic)
    (first second : Nat) (result : Ty) (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    (lawful : binaryLaw slots mnemonic first second result = some value)
    {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalPayload store (.mk mnemonic [first, second] result attributes []) =
      some entry) : Read.EntryAgrees result entry (value point) := by
  unfold binaryLaw at lawful
  obtain ⟨⟨left, leftBound⟩, leftLocated, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨⟨right, rightBound⟩, rightLocated, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨op, named, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨head, firstFound, lawful⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨tail, secondFound, rfl⟩ := Option.map_eq_some_iff.mp lawful
  have checked (ran : Semantics.Value.binaryEntry store mnemonic first second result = some entry) :
      Read.EntryAgrees result entry
          (((Meaning.Space.Operations.binaryValue op).comp (Space.pair head tail)) point) := by
    unfold Semantics.Value.binaryEntry at ran
    obtain ⟨firstRaw, firstPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨secondRaw, secondPresent, ran⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨firstValue, rfl, firstRelated⟩ := agrees.readEntry firstFound firstPresent
    obtain ⟨secondValue, rfl, secondRelated⟩ := agrees.readEntry secondFound secondPresent
    change ((Dialect.Law.binaryOf mnemonic left right result).bind fun decoded =>
      (Semantics.Value.storedBinary decoded firstValue secondValue).bind fun answer =>
        some (⟨result, answer⟩ : Dialect.Value.Entry)) = some entry at ran
    rw [named, Option.bind_some] at ran
    obtain ⟨answer, answered, equal⟩ := Option.bind_eq_some_iff.mp ran
    exact ⟨answer, (Option.some.inj equal).symm,
      storedBinary_agrees op firstRelated secondRelated answered⟩
  have same := Dialect.Law.binaryOf_mnemonic named
  rw [← same] at ran checked
  cases op <;> try exact checked ran
  case natEq =>
    simp only [Semantics.Value.evalPayload, choir_eval, Dialect.Mnemonic.binary] at ran
    obtain ⟨raw, firstRead, tailRun⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨firstValue, rfl, firstRelated⟩ := agrees.readEntry firstFound firstRead
    obtain ⟨secondValue, secondRead, equal⟩ := Option.map_eq_some_iff.mp tailRun
    exact ⟨_, equal.symm, Value.decidedBinary_related .natEq firstRelated
      (agrees.read secondFound secondRead) rfl⟩

theorem reduction_agrees (op : Reduction) {slots : Slots} {store : Dialect.Value.Store}
    {point : (Meaning.Space.Types.environment (context slots)).Carrier}
    (agrees : Store.StoresAgree slots store point) (level : Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr))
    {value : Hom (Meaning.Space.Types.environment (context slots))
      (Meaning.Space.Types.space result)}
    (lawful : reduceLaw slots op level result = some value) {entry : Dialect.Value.Entry}
    (ran : Semantics.Value.evalPayload store
        (.mk (Dialect.Mnemonic.reduction op) [level] result attributes []) = some entry) :
    Read.EntryAgrees result entry (value point) := by
  unfold reduceLaw at lawful
  obtain ⟨⟨ty, bound⟩, located, atEntry⟩ := Option.bind_eq_some_iff.mp lawful
  obtain ⟨⟨shape, d⟩, decoded, atTensor⟩ := Option.bind_eq_some_iff.mp atEntry
  have typed := reductionType_tensor_sound ty shape d decoded
  subst ty
  dsimp only at atTensor
  split at atTensor
  · rename_i same
    subst result
    split at atTensor
    · rename_i row
      obtain ⟨table, found, rfl⟩ := Option.map_eq_some_iff.mp atTensor
      have dispatch : Semantics.Value.evalPayload store
            (.mk (Dialect.Mnemonic.reduction op) [level] (.real d) attributes []) =
          Semantics.Value.reduceEntry op (store level) (.real d) := by cases op <;> rfl
      rw [dispatch] at ran
      cases present : store level with
      | none => simp only [present, Semantics.Value.reduceEntry] at ran; cases ran
      | some raw =>
          obtain ⟨stored, rfl, related⟩ := agrees.readEntry found present
          by_cases decided : Exact.Check.reduceDecided op (.real d row) stored = true
          · have equal : (⟨.real d, Exact.Core.base.reduce op (.real d row) stored⟩ :
                  Dialect.Value.Entry) = entry := by
              simpa [present, Semantics.Value.reduceEntry, ty_walk, Semantics.Value.reduceAlgebra,
                Semantics.Value.ReduceReading.refuse, row, decided] using ran
            refine ⟨_, equal.symm, ?_⟩
            change Relation.Agrees (.real d) (Exact.Core.base.reduce op (.real d row) stored)
              (Carrier.Base.base.reduce op (.real d row) (fun index => table point index))
            have each : ∀ index,
                table point index =
                  ⟨(stored index).val.denote, (stored index).property⟩ := fun index =>
                    Exact.Representation.Relation.ValueRelated.toAtomic (.real d) (related index)
            rw [funext each,
              Exact.Representation.Value.realReduce_represents op d row stored decided]
            exact Exact.Representation.Relation.valueRelated_ofAtomic (.real d) _
          · simp [present, Semantics.Value.reduceEntry, ty_walk, Semantics.Value.reduceAlgebra,
              Semantics.Value.ReduceReading.refuse, row, decided] at ran
    · cases atTensor
  · cases atTensor

theorem tensorRead_agrees {α β : Type} (related : α → β → Prop)
    (storedRead : Dialect.Attr → Option α) (pointRead : Dialect.Attr → Option β)
    (leaf : ∀ attr stored point,
      storedRead attr = some stored → pointRead attr = some point → related stored point) :
    ∀ shape attr (stored : Shape.Index shape → α) (point : Shape.Index shape → β),
      Dialect.Read.readTensorWith storedRead shape attr = some stored →
        Dialect.Read.readTensorWith pointRead shape attr = some point →
        ∀ index, related (stored index) (point index) := by
  intro shape
  induction shape with
  | nil =>
      intro attr stored point ran lawful
      obtain ⟨value, read, rfl⟩ := Option.map_eq_some_iff.mp ran
      obtain ⟨semantic, semanticRead, rfl⟩ := Option.map_eq_some_iff.mp lawful
      exact fun _ => leaf attr value semantic read semanticRead
  | cons extent rest induction =>
      intro attr stored point ran lawful
      cases attr with
      | int _ | bool _ | string _ => cases ran
      | array items =>
          rw [Dialect.Read.readTensorWith] at ran lawful
          split at ran
          · rename_i length
            rw [dite_eq_left length] at lawful
            dsimp only at ran lawful
            split at ran
            · rename_i every
              split at lawful
              · rename_i everyPoint
                cases ran
                cases lawful
                intro index
                exact induction _ _ _ (Option.some_get (every index.1)).symm
                  (Option.some_get (everyPoint index.1)).symm index.2
              · cases lawful
            · cases ran
          · cases ran

theorem realLiteral_agrees {place : LiteralPlace} (d : Domain)
    (value : (LiteralForm.real (place := place) d).Carrier) :
    Relation.Agrees (.real d) ((LiteralForm.real (place := place) d).denote Exact.Core.base value)
      (Meaning.Space.Values.literalPoint (LiteralForm.real (place := place) d) value) :=
  ⟨_, Exact.Representation.Value.literal_represents (LiteralForm.real (place := place) d) value _,
    Meaning.Space.Relation.literal_related (LiteralForm.real (place := place) d) value⟩

private def ScalarReadAgreement (ty : Ty) : Prop :=
  ∀ attr : Dialect.Attr,
    ∀ {stored : Dialect.Value ty} {point : (Meaning.Space.Types.space ty).Carrier},
      Semantics.Value.readScalar ty attr = some stored →
        scalarPoint ty attr = some point →
        Relation.Agrees ty stored point

theorem scalarRead_agrees (ty : Ty) :
    (attr : Dialect.Attr) →
      {stored : Dialect.Value ty} →
      {point : (Meaning.Space.Types.space ty).Carrier} →
      Semantics.Value.readScalar ty attr = some stored →
      scalarPoint ty attr = some point →
      Relation.Agrees ty stored point := by
  refine TyFold.walk (onTy := ScalarReadAgreement) (onFields := fun _ => True)
    (onList := fun _ => True) ?_ ty
  refine { unit := ?_
           bool := ?_
           atom := ?_
           nat := ?_
           real := ?_
           index := ?_
           product := ?_
           sum := ?_
           arrow := ?_
           tensor := ?_
           thunk := ?_
           data := ?_
           fieldsNil := trivial
           fieldsCons := fun _ _ _ _ => trivial
           listNil := trivial
           listCons := fun _ _ _ _ => trivial }
  · intro _ _ _ ran _; cases ran
  · intro attr stored point ran lawful
    have equal : stored = point := Option.some.inj (ran.symm.trans lawful)
    subst point
    exact Exact.Representation.Relation.valueRelated_ofAtomic .bool stored
  · intro _ _ _ ran _; cases ran
  · intro attr stored point ran lawful
    have equal : stored = point := Option.some.inj (ran.symm.trans lawful)
    subst point
    exact Exact.Representation.Relation.valueRelated_ofAtomic .nat stored
  · intro d attr stored point ran lawful
    obtain ⟨value, read, ran⟩ := Option.bind_eq_some_iff.mp ran
    split at ran
    · rename_i holds
      cases ran
      simp only [scalarPoint, read, Option.bind_some, dite_eq_left holds,
        Option.some.injEq] at lawful
      subst point
      exact realLiteral_agrees (place := .entry) d ⟨value, holds⟩
    · cases ran
  · intro shape attr stored point ran lawful
    cases attr with
    | int _ | bool _ | string _ => cases ran
    | array items =>
        have equal : stored = point := Option.some.inj (ran.symm.trans lawful)
        subst point
        exact Exact.Representation.Relation.valueRelated_ofAtomic (.index shape) stored
  · intro left right leftIH rightIH attr stored point ran lawful
    cases attr with
    | int _ | bool _ | string _ => cases ran
    | array items =>
        cases items with
        | nil => cases ran
        | cons first items =>
            cases items with
            | nil => cases ran
            | cons second items =>
                cases items with
                | cons _ _ => cases ran
                | nil =>
                    change ((Semantics.Value.readScalar left first).bind fun head =>
                      (Semantics.Value.readScalar right second).map fun tail => (head, tail)) = some stored at ran
                    obtain ⟨head, headRead, tailRun⟩ := Option.bind_eq_some_iff.mp ran
                    obtain ⟨tail, tailRead, rfl⟩ := Option.map_eq_some_iff.mp tailRun
                    change ((scalarPoint left first).bind fun head =>
                      (scalarPoint right second).map fun tail => (head, tail)) = some point at lawful
                    obtain ⟨semanticHead, headLaw, tailDone⟩ := Option.bind_eq_some_iff.mp lawful
                    obtain ⟨semanticTail, semanticTailRead, rfl⟩ := Option.map_eq_some_iff.mp tailDone
                    exact ⟨leftIH first headRead headLaw, rightIH second tailRead semanticTailRead⟩
  · intro _ _ _ _ _ _ _ ran _; cases ran
  · intro _ _ _ _ _ _ _ ran _; cases ran
  · intro shape element elementIH attr stored point ran lawful
    obtain ⟨table, read, rfl⟩ := Option.map_eq_some_iff.mp lawful
    exact tensorRead_agrees (Relation.Agrees element) (Semantics.Value.readScalar element)
      (scalarPoint element) (fun attr stored point read law => elementIH attr read law) shape attr
      stored table ran read
  · intro _ _ _ _ _ _ ran _; cases ran
  · intro _ _ _ _ _ _ _ ran _; cases ran

end RePPL.Choir.Law.Table.Scalar
