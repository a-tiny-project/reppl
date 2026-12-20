module

public import RePPL.Choir.Semantics.Draw.Carried
public import RePPL.Ch.Exact.Representation.Relation
public import RePPL.Ch.Exact.Representation.Value
public import RePPL.Ch.Meaning.Space.Relation
meta import Trust.Claim

@[expose] public section

/-! # The deterministic layer of the reference against the law

A run defines each level once, at the `next` it reaches, and then moves past it,
so every level a reachable store defines lies below `next`. `Fresh` is that
bound. A uniform draw keeps its own level undefined, and freshness is what makes
that level unread at every leaf: no older definition can stand there.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Table.Value

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

/-! ### Freshness -/

/-- Every level the store defines lies below `next`. -/
def Fresh (store : Dialect.Value.Store) (next : Nat) : Prop :=
  ∀ level, next ≤ level → store level = none

theorem Fresh.empty : Fresh Dialect.Value.Store.empty 0 := fun _ _ => rfl

theorem Fresh.mono {store : Dialect.Value.Store} {next later : Nat} (fresh : Fresh store next)
    (grows : next ≤ later) : Fresh store later :=
  fun level high => fresh level (Nat.le_trans grows high)

/-- Defining `next` and moving past it keeps the store fresh. -/
theorem Fresh.set {store : Dialect.Value.Store} {next later : Nat} (fresh : Fresh store next)
    (entry : Dialect.Value.Entry) (grows : next < later) : Fresh (store.set next entry) later := by
  intro level high
  simp only [Dialect.Value.Store.set, ite_eq_right (show level ≠ next by omega)]
  exact fresh level (by omega)

theorem _root_.RePPL.Choir.Dialect.Op.levels_positive (op : Dialect.Op) : 0 < op.levels := by
  cases op
  simp only [Dialect.Op.levels]
  omega

/-! ### Scalar operations

A scalar operation of the term base answers only where its terms decide it, so
where it answers, the exact value it computes stands for the analytic value
the law computes at the same operands. -/

/-- A unary operation the reference decides relates its value to the law's. -/
theorem decidedUnary_related {operand result : Ty} (op : UnaryOp operand result)
    {value : operand.denote Exact.Core.base} {point : (Meaning.Space.Types.space operand).Carrier}
    (related : Exact.Representation.Relation.ValueRelated operand value point)
    {answer : result.denote Exact.Core.base}
    (decided : Semantics.Value.decidedUnary op value = some answer) :
    Exact.Representation.Relation.ValueRelated result answer
      ((Meaning.Space.Operations.unaryValue op).toFun point) := by
  unfold Semantics.Value.decidedUnary at decided
  split at decided
  · rename_i holds
    cases decided
    obtain ⟨raw, represented, semantic⟩ := related
    exact ⟨op.eval RePPL.Ch.Carrier.Base.base raw,
      Exact.Representation.Value.UnaryOp.represents op (Exact.Check.Certificate.Cert.trusted result)
        represented holds,
      Meaning.Space.Relation.unaryValue_related op point raw semantic⟩
  · cases decided

/-- A binary operation the reference decides relates its value to the law's. -/
theorem decidedBinary_related {left right result : Ty} (op : BinaryOp left right result)
    {first : left.denote Exact.Core.base} {second : right.denote Exact.Core.base}
    {firstPoint : (Meaning.Space.Types.space left).Carrier}
    {secondPoint : (Meaning.Space.Types.space right).Carrier}
    (firstRelated : Exact.Representation.Relation.ValueRelated left first firstPoint)
    (secondRelated : Exact.Representation.Relation.ValueRelated right second secondPoint)
    {answer : result.denote Exact.Core.base}
    (decided : Semantics.Value.decidedBinary op first second = some answer) :
    Exact.Representation.Relation.ValueRelated result answer
      ((Meaning.Space.Operations.binaryValue op).toFun (firstPoint, secondPoint)) := by
  unfold Semantics.Value.decidedBinary at decided
  split at decided
  · rename_i holds
    cases decided
    obtain ⟨firstRaw, firstRepresented, firstSemantic⟩ := firstRelated
    obtain ⟨secondRaw, secondRepresented, secondSemantic⟩ := secondRelated
    exact ⟨op.eval RePPL.Ch.Carrier.Base.base firstRaw secondRaw,
      Exact.Representation.Value.BinaryOp.represents op
        (Exact.Check.Certificate.Cert.trusted result) firstRepresented secondRepresented holds,
      Meaning.Space.Relation.binaryValue_related op firstPoint firstRaw secondPoint secondRaw
        firstSemantic secondSemantic⟩
  · cases decided

end RePPL.Choir.Law.Table.Value
