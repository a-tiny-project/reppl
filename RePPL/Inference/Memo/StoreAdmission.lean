module

public import RePPL.Ch.Data.IndexedStore.Radix
public import RePPL.Ch.Data.IndexedStore.Words
import RePPL.Inference.Density.Registry
meta import RePPL.Inference.Density.Registry

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Memo

open Ch.Syntax.Core Ch.Syntax.Type Ch.Data

@[church] theorem radix_path_admitted {Γ : Ctx} {n width : Nat} (xs : List (Shape.Index [width])) :
    (RadixKey.Binary.path (context := Γ) (n := n) xs).admitted = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (true && (RadixKey.Binary.path (context := Γ) (n := n) xs).admitted) = true
    rw [ih]
    rfl

private theorem packed_admitted (n : Nat) :
    let s := IndexedStore.packed n
    s.empty.admitted = true ∧ s.read.admitted = true ∧ s.put.admitted = true := by
  unfold IndexedStore.packed
  split <;> exact ⟨rfl, rfl, rfl⟩

@[church] theorem packed_empty_admitted (n : Nat) :
    (IndexedStore.packed n).empty.admitted = true := (packed_admitted n).1

@[church] theorem packed_read_admitted (n : Nat) :
    (IndexedStore.packed n).read.admitted = true := (packed_admitted n).2.1

@[church] theorem packed_put_admitted (n : Nat) :
    (IndexedStore.packed n).put.admitted = true := (packed_admitted n).2.2

end RePPL.Inference.Memo
