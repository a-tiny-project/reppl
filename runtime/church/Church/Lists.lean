module

public import RePPL.Api
public import Church.Native

@[expose] public section

set_option autoImplicit false

namespace Church.Lists

open RePPL.Ch RePPL.Ch.Syntax.Type

/-- How many 64-bit words does a list contribute to the input? The empty list
takes one word. Each cons cell adds `2 + element.lanes` words. Count any
records inside the elements separately when setting `DataPolicy.inputWords`.

The arena budget `DataPolicy.words` must also cover allocations during the
call. Numeric fields can occupy more space in the arena than in the input. -/
def listWords (element : Ty) (length : Nat) : Nat := 1 + length * (2 + element.lanes)

/-- Encode a Lean list as an argument to a compiled program. For example,
`prog.call (Church.Lists.ofList [0.4, 0.9, 1.1])` passes three observations.
Use `listWords` to budget for the list and count any nested data separately.
-/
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

/-- Read the list returned by a compiled program as a Lean `List`. The theorem
`toList_ofList` shows that encoding a list and then reading it gives us the
original list. -/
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
