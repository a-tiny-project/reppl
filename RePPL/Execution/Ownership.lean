module

public import RePPL.Execution.Storage
public import RePPL.Ch.Syntax.List.Declaration

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Ownership

open RePPL.Ch.Syntax.Type

inductive OwnershipFailure where
  | metadata
  | uncommitted
  | bounds
  | notRecordStart
  | layout
  | tag
  | owner
  | tail
  deriving DecidableEq, Repr

def RecordShape {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (record : Storage.OwnedRecord) : Prop :=
  record.layoutCode ≠ 0 ∧
    record.start < snapshot.usedTop.toNat ∧
    record.allocationEvent + 1 < 2 ^ 64 ∧
    snapshot.layoutAt[record.start]? = some record.layoutCode.toUInt64 ∧
    snapshot.allocationAt[record.start]? = some (record.allocationEvent + 1).toUInt64 ∧
    match snapshot.target.layouts[record.layoutCode - 1]? with
    | none => False
    | some entry =>
        record.layoutCode < 2 ^ 64 ∧
          entry.constructor < 2 ^ 64 ∧
          entry.width = 1 + entry.fieldLanes + entry.children.size ∧
          record.start + entry.width ≤ snapshot.usedTop.toNat ∧
          snapshot.nodes[record.start]? = some entry.constructor.toUInt64 ∧
          ∀ interior : Fin (entry.width - 1),
            snapshot.layoutAt[record.start + 1 + interior.val]? = some 0 ∧
              snapshot.allocationAt[record.start + 1 + interior.val]? = some 0

instance {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (record : Storage.OwnedRecord) : Decidable (RecordShape snapshot record) := by
  unfold RecordShape
  split <;> infer_instance

def RecordSuccessor {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (records : Storage.OwnershipMap) (index : Fin records.size) : Prop :=
  let record := records[index]
  match snapshot.target.layouts[record.layoutCode - 1]? with
  | none => False
  | some entry =>
      match records[index.val + 1]? with
      | none => record.start + entry.width = snapshot.usedTop.toNat
      | some next => record.start + entry.width = next.start

instance {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (records : Storage.OwnershipMap) (index : Fin records.size) :
    Decidable (RecordSuccessor snapshot records index) := by
  dsimp only [RecordSuccessor]
  cases entry : snapshot.target.layouts[records[index].layoutCode - 1]? <;>
    cases next : records[index.val + 1]? <;>
    infer_instance

def OwnershipShape {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (records : Storage.OwnershipMap) : Prop :=
  snapshot.commit = 1 ∧
    snapshot.nodes.size = snapshot.usedTop.toNat ∧
    snapshot.layoutAt.size = snapshot.usedTop.toNat ∧
    snapshot.allocationAt.size = snapshot.usedTop.toNat ∧
    (match owner.key.dataPolicy with
    | none => False
    | some policy =>
        snapshot.usedTop.toNat ≤ snapshot.ceiling.toNat ∧ snapshot.ceiling.toNat ≤ policy.words) ∧
    (match records[0]? with
    | none => snapshot.usedTop.toNat = 0
    | some first => first.start = 0) ∧
    ∀ index : Fin records.size,
      RecordShape snapshot records[index] ∧ RecordSuccessor snapshot records index

instance {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (records : Storage.OwnershipMap) : Decidable (OwnershipShape snapshot records) := by
  unfold OwnershipShape
  cases policy : owner.key.dataPolicy <;> cases first : records[0]? <;> infer_instance

structure CheckedOwnership {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner) where
  records : Storage.OwnershipMap
  shape : OwnershipShape snapshot records

def checkOwnership {owner : Identity.ArtifactInstance} (snapshot : Storage.StageSnapshot owner)
    (records : Storage.OwnershipMap) : Except OwnershipFailure (CheckedOwnership snapshot) :=
  if shape : OwnershipShape snapshot records then .ok ⟨records, shape⟩ else .error .metadata

def _root_.RePPL.Execution.Storage.StageSnapshot.recordAt {owner : Identity.ArtifactInstance}
    (snapshot : Storage.StageSnapshot owner) (root : Nat) :
    Except OwnershipFailure Storage.LayoutEntry := do
  unless snapshot.commit = 1 do throw .uncommitted
  let some code := snapshot.layoutAt[root]? | throw .bounds
  if code = 0 then throw .notRecordStart
  let some allocation := snapshot.allocationAt[root]? | throw .bounds
  if allocation = 0 then throw .notRecordStart
  let some entry := snapshot.target.layouts[code.toNat - 1]? | throw .layout
  unless entry.constructor < 2 ^ 64 do throw .layout
  unless entry.width = 1 + entry.fieldLanes + entry.children.size do throw .layout
  unless root + entry.width ≤ snapshot.usedTop.toNat do throw .bounds
  unless snapshot.nodes[root]? = some entry.constructor.toUInt64 do throw .tag
  pure entry

def readWideRows {owner : Identity.ArtifactInstance} (ty : Ty) (outcomeLanes : Nat)
    (snapshot : Storage.StageSnapshot owner) (_checked : CheckedOwnership snapshot)
    (root ordinal : Nat) : Except OwnershipFailure (Storage.StoredTable ty) := do
  let entry ← snapshot.recordAt root
  let tableTy := Ty.list (.product ty (.real .nonneg))
  unless entry.owner = tableTy ∧ entry.sort = 0 do throw .owner
  match entry.constructor with
  | 0 =>
      unless entry.field = .unit ∧ entry.fieldLanes = 0 ∧ entry.children = #[] ∧ entry.width = 1 do
        throw .layout
      pure []
  | 1 =>
      unless entry.field = .product ty (.real .nonneg) ∧ entry.fieldLanes = outcomeLanes + 2 ∧
          entry.children = #[tableTy] ∧ entry.width = outcomeLanes + 4 do
        throw .layout
      let some significand := snapshot.nodes[root + 1 + outcomeLanes]? | throw .bounds
      let some exponent := snapshot.nodes[root + 2 + outcomeLanes]? | throw .bounds
      let some tail := snapshot.nodes[root + 3 + outcomeLanes]? | throw .bounds
      if before : tail.toNat < root then
        let rest ← readWideRows ty outcomeLanes snapshot _checked tail.toNat (ordinal + 1)
        let row : Storage.StoredRow ty :=
          { outcomeWords := snapshot.nodes.extract (root + 1) (root + 1 + outcomeLanes)
            weight := ⟨significand, exponent⟩
            traversalOrdinal := ordinal }
        pure (row :: rest)
      else throw .tail
  | _ => throw .tag
termination_by root

theorem recordAt_nonStart {owner : Identity.ArtifactInstance}
    (snapshot : Storage.StageSnapshot owner) {root : Nat} (committed : snapshot.commit = 1)
    (interior : snapshot.layoutAt[root]? = some 0) :
    snapshot.recordAt root = .error .notRecordStart := by
  simp [Storage.StageSnapshot.recordAt, committed, interior, Bind.bind, Pure.pure, Except.bind,
    Except.pure, MonadExcept.throw]
  rfl

end RePPL.Execution.Ownership
