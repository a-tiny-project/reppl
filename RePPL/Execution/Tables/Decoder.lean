module

public import RePPL.Execution.Tables.RuntimeDecoder
public import RePPL.Choir.Exact

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Tables.Decoder

open Ch Ch.Syntax.Core Ch.Syntax.Type Execution.Tables.RuntimeDecoder

@[runtime_only] def checked? [Choir.Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    (program : Code (first :: rest) .prob result)
    (input : Val [] (Choir.Exact.Context.tuple first rest)) (budget : Nat := 0) :
    Option (CheckedRows (result.denote Exact.Core.base)) := do
  let table ← Choir.Exact.table? program input budget
  CheckedRows.rationalBuild? table

theorem checked?_spec [Choir.Lower.Fusion.Fusions] {first result : Ty} {rest : List Ty}
    {program : Code (first :: rest) .prob result}
    {input : Val [] (Choir.Exact.Context.tuple first rest)} {budget : Nat}
    {checked : CheckedRows (result.denote Exact.Core.base)}
    (found : checked? program input budget = some checked) :
    ∃ table, Choir.Exact.table? program input budget = some table ∧ checked.table = table := by
  unfold checked? at found
  obtain ⟨table, ran, built⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨table, ran, CheckedRows.rationalBuild?_table table checked built⟩

end RePPL.Execution.Tables.Decoder
