module

public import RePPL.Choir.Exact
public import RePPL.Choir.Law.Table
meta import Trust.Claim

@[expose] public section

namespace RePPL.Choir.Exact.Law

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type Probability.QuasiBorel

private theorem forget_bind {α β : Type} (x : Except TableError α) (f : α → Except TableError β) :
    (x >>= f).toOption = x.toOption.bind fun a => (f a).toOption := by
  cases x <;> rfl

private theorem forget_error {α : Type} (value : Option α) (e : TableError) :
    (value.getDM (Except.error e)).toOption = value := by
  cases value <;> rfl

theorem reference?_spec [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    {program : Code (first :: rest) .prob result} {input : Val [] (Context.tuple first rest)}
    {budget : Nat} {reference : Reference (Context.tuple first rest) result}
    (found : reference? program input budget = some reference) :
    read? input = some reference.argument ∧
      Lower.lowerWithinAt budget (Context.uncurry program) = some reference.module ∧
      Semantics.runModuleAt result reference.module ⟨Context.tuple first rest, reference.argument⟩ =
        some reference.table := by
  unfold reference? checkedReference at found
  simp only [forget_bind, forget_error] at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨argument, read, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨module, lowered, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨table, ran, same⟩ := Option.bind_eq_some_iff.mp found
  cases Option.some.inj same
  exact ⟨read, lowered, ran⟩

theorem table?_spec [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    {program : Code (first :: rest) .prob result} {input : Val [] (Context.tuple first rest)}
    {budget : Nat} {table : Exact.Table (result.denote Exact.Core.base)}
    (found : table? program input budget = some table) :
    ∃ reference,
      reference? program input budget = some reference ∧
        table = RePPL.Choir.Semantics.Decode.decodedTable result reference.table := by
  unfold table? checkedTable at found
  simp only [forget_bind, forget_error] at found
  obtain ⟨reference, referenceFound, decoded⟩ := Option.bind_eq_some_iff.mp found
  refine ⟨reference, referenceFound, ?_⟩
  unfold decodeTable? at decoded
  split at decoded
  · cases decoded
    rfl
  · cases decoded

/-- A table successfully returned by `Exact.table?` represents the mathematical
measure of the lowered module at the supplied input. `program` is a
probabilistic program with parameters, and `Context.uncurry` collects those
parameters into one tuple. `Lower.Fusion.Fusions` selects the registered
patterns that lowering may replace with individual dialect operations.

The premises require `read?` to read the closed input as `stored`, agreement
between `stored` and the mathematical input `point`, lowering at the chosen
loop `budget` to produce `module`, and the independent module interpretation
`lawAt` to produce `law`. They also require `table?` to succeed and the output
type to be `Ground`, meaning its values contain no functions or suspended
computations.

`law (point, ())` is the module's s-finite law at that input, and `lawMeasure`
expresses it as an ordinary measure. `embedTable` sums point masses at the
returned values with their table weights. The equality keeps those weights
without normalization. It relates symbolic execution to the lowered module's
law at this budget. Relating that law to the original source program uses
the lowering theorems, and native numerical execution has separate obligations. -/
@[trust_claim] theorem table?_law [Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    {program : Code (first :: rest) .prob result} {input : Val [] (Context.tuple first rest)}
    {budget : Nat} {module : Dialect.Module} {stored : Dialect.Value (Context.tuple first rest)}
    {point : (Meaning.Space.Types.space (Context.tuple first rest)).Carrier}
    {table : Exact.Table (result.denote Exact.Core.base)}
    {law : Hom (Meaning.Space.Types.environment [Context.tuple first rest])
      (Meaning.Space.Monad.laws .sfin (Meaning.Space.Types.space result))}
    (ground : Semantics.Ground result = true) (read : read? input = some stored)
    (agrees : Law.Table.Relation.Agrees (Context.tuple first rest) stored point)
    (lowered : Lower.lowerWithinAt budget (Context.uncurry program) = some module)
    (lawful : Dialect.Module.lawAt (Context.tuple first rest) result module = some law)
    (found : table? program input budget = some table) :
    Meaning.FirstOrder.Values.lawMeasure .sfin (Law.Table.Relation.ground_firstOrder result ground)
        (law (point, ())) =
      Exact.Representation.embedTable (Law.Table.Relation.ground_firstOrder result ground)
        table := by
  obtain ⟨reference, referenceFound, rfl⟩ := table?_spec found
  obtain ⟨readRef, loweredRef, ranRef⟩ := reference?_spec referenceFound
  have argumentSame := Option.some.inj (readRef.symm.trans read)
  have moduleSame := Option.some.inj (loweredRef.symm.trans lowered)
  rw [argumentSame, moduleSame] at ranRef
  exact Law.Table.runModuleAt_law ground agrees ranRef lawful

theorem checkedClosed_spec [Lower.Fusion.Fusions] {result : Ty}
    {program : Code [] .prob result} {budget : Dialect.Loops}
    {table : Exact.Table (result.denote Exact.Core.base)}
    (found : checkedClosed program budget = .ok table) :
    ∃ module raw, Lower.lowerWithin budget program = some module ∧
      Semantics.runModule result module = some raw ∧
      table = Semantics.Decode.decodedTable result raw := by
  have returned := congrArg Except.toOption found
  simp only [checkedClosed, forget_bind, forget_error] at returned
  obtain ⟨module, lowered, returned⟩ := Option.bind_eq_some_iff.mp returned
  obtain ⟨raw, ran, decoded⟩ := Option.bind_eq_some_iff.mp returned
  refine ⟨module, raw, lowered, ran, ?_⟩
  unfold decodeTable? at decoded
  split at decoded
  · cases decoded
    rfl
  · cases decoded

@[trust_claim] theorem checkedClosed_law [Lower.Fusion.Fusions] {result : Ty}
    {program : Code [] .prob result} {budget : Dialect.Loops} {module : Dialect.Module}
    {table : Exact.Table (result.denote Exact.Core.base)}
    {law : Hom (Meaning.Space.Types.environment [])
      (Meaning.Space.Monad.laws .sfin (Meaning.Space.Types.space result))}
    (ground : Semantics.Ground result = true)
    (lowered : Lower.lowerWithin budget program = some module)
    (lawful : Dialect.Module.law result module = some law)
    (found : checkedClosed program budget = .ok table) :
    Meaning.FirstOrder.Values.lawMeasure .sfin (Law.Table.Relation.ground_firstOrder result ground)
        (law ()) =
      Exact.Representation.embedTable (Law.Table.Relation.ground_firstOrder result ground) table := by
  obtain ⟨module', raw, lowers, ran, rfl⟩ := checkedClosed_spec found
  obtain rfl := Option.some.inj (lowers.symm.trans lowered)
  exact Law.Table.runModule_law ground ran lawful

end RePPL.Choir.Exact.Law
