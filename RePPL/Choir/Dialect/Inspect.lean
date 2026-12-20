module

public import RePPL.Choir.Dialect

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Dialect

variable {α : Type}

mutual

def Op.foldOps (visit : α → Op → α) (acc : α) : Op → α
  | op@(.mk _ _ _ _ regions) => Region.foldAll visit (visit acc op) regions

def Region.foldOps (visit : α → Op → α) (acc : α) : Region → α
  | .mk _ body _ => Op.foldAll visit acc body

def Op.foldAll (visit : α → Op → α) (acc : α) : List Op → α
  | [] => acc
  | op :: rest => Op.foldAll visit (op.foldOps visit acc) rest

def Region.foldAll (visit : α → Op → α) (acc : α) : List Region → α
  | [] => acc
  | region :: rest => Region.foldAll visit (region.foldOps visit acc) rest

end

def Module.foldOps (m : Module) (visit : α → Op → α) (initial : α) : α :=
  m.entry.foldOps visit initial

def Module.operations (m : Module) : Nat :=
  m.foldOps (fun n _ => n + 1) 0

def Module.count (m : Module) (wanted : Mnemonic) : Nat :=
  m.foldOps (fun n op => if op.mnemonic == wanted then n + 1 else n) 0

end RePPL.Choir.Dialect
