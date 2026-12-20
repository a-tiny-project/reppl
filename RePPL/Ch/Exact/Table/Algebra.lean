module

public import RePPL.Ch.Exact.Table.Bind
public import RePPL.Ch.Syntax.Shape
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Exact.Table.Algebra

def tableReturn {α : Type} (value : α) : Option (Table α) := some (Table.dirac value)

def tableBind {α β : Type} (source : Option (Table α)) (continuation : α → Option (Table β)) :
    Option (Table β) :=
  source.bind fun table => Bind.bindTable? table continuation

def finProductTable {α : Type} (extent : Nat) (family : Fin extent → Table α) :
    Table (Fin extent → α) :=
  Syntax.Type.Shape.finProduct Table.dirac (fun table kernel => table.prune.bind kernel) extent
    family

def superposeTable {α β : Type} (family : β → Table α) : List β → Table α
  | [] => 0
  | [value] => family value
  | value :: rest => family value + superposeTable family rest

def superposeTable? {α β : Type} (family : β → Option (Table α)) : List β → Option (Table α)
  | [] => some 0
  | [value] => family value
  | value :: rest =>
      (family value).bind fun head => (superposeTable? family rest).map fun tail => head + tail

@[trust_claim] theorem superposeTable?_of_rows {α β : Type} (family : β → Option (Table α))
    (kernel : β → Table α) :
    (values : List β) →
      (∀ value ∈ values, family value = some (kernel value)) →
      superposeTable? family values = some (superposeTable kernel values)
  | [], _ => rfl
  | [value], defined => defined value (List.Mem.head _)
  | value :: next :: rest, defined => by
      simp only [superposeTable?, defined value (List.Mem.head _), Option.bind_some,
        superposeTable?_of_rows family kernel (next :: rest)
          (fun inner member => defined inner (List.Mem.tail _ member)), Option.map_some]
      rfl

end RePPL.Ch.Exact.Table.Algebra
