module

public import RePPL.Api
public import Church.Native

@[expose] public section

set_option autoImplicit false

namespace Church.Lists

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- Number of 64-bit words that encode a `λCh` list's own records in a
declared-data input. The nil tag costs one word. Each cons cell costs
`2 + element.lanes` words.

**Obligations.** Include the records of nested data separately when sizing
`DataPolicy.inputWords`. The arena size `DataPolicy.words` must cover both
the imported data and allocations during the call. The runtime can store
numeric fields in wider records than their input encoding.

**Surface spelling.** `let inputWords := Church.Lists.listWords (.real .all) ys.length`. -/
def listWords (element : Ty) (length : Nat) : Nat := 1 + length * (2 + element.lanes)

/-- Encode a Lean `List` into the native declared-data representation of a
`λCh` list (`(Ty.list element).Native`) for passing as an argument to a
compiled sampler.

**Obligations.** Inverse to `Church.Lists.toList` (`toList_ofList`). When
passing a list to a compiled program, allow `listWords element values.length`
in `DataPolicy.inputWords` plus the records of any nested data.

**Surface spelling.** `prog.call (Church.Lists.ofList [0.4, 0.9, 1.1])`. -/
def ofList {element : Ty} : List element.Native → (Ty.list element).Native
  | [] =>
      .node (signature := Children.signature Syntax.List.Declaration.children) ⟨0,
          by decide⟩ () (fun index => index.elim0)
  | head :: tail =>
      .node (signature := Children.signature Syntax.List.Declaration.children) ⟨1,
          by decide⟩ head fun index => by
            cases index with
            | mk index bound =>
                cases index with
                | zero => exact ofList tail
                | succ index =>
                    change index + 1 < 1 at bound
                    omega

/-- Decode the native declared-data value of a `λCh` list
(`(Ty.list element).Native`) back into an ordinary Lean `List`.

**Obligations.** Total on well-typed native list trees; left-inverse to
`Church.Lists.ofList`.

**Surface spelling.** `let xs := Church.Lists.toList answer`. -/
def toList {element : Ty} (values : (Ty.list element).Native) : List element.Native :=
  Probability.Tree.fold (Result := fun _ => List element.Native) (fun sort layer =>
      match sort, layer with
      | 0, ⟨⟨0, _⟩, _, _⟩ => []
      | 0, ⟨⟨1, _⟩, head, rest⟩ => head :: rest ⟨0, Nat.zero_lt_one⟩
      | 0, ⟨⟨other + 2, inside⟩, _, _⟩ => absurd inside (Nat.not_lt.mpr (Nat.le_add_left 2 other))
      | _ + 1, ⟨ctor, _, _⟩ => ctor.elim0) values

theorem toList_ofList {element : Ty} (values : List element.Native) :
    toList (ofList values) = values := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      show head :: toList (ofList tail) = head :: tail
      rw [ih]

end Church.Lists

attribute [api execution]
  Church.Lists.ofList
  Church.Lists.toList
  Church.Lists.listWords
