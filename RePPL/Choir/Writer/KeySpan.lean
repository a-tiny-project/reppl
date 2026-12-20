module

public import RePPL.Choir.Dialect
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Data.NameMap.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Data.NameMap.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.Match.MatcherInfo
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Match.MatcherInfo
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Where a subterm sits in a type key, and what to call it.

Native Choir names a type it can't carry by its key and the bytes `[start, stop)`
the uncarried subterm takes there. `KeyNode.spans` reads `KeyNode.write`, the one
statement of a key's layout, so no walk here knows where a child sits in its
parent. The path is named from the node view. A declaration's constructors and
fields are named by position until the surface's printing registry names them. -/

set_option autoImplicit false

namespace RePPL.Choir.Writer.KeySpan

/-- One node's place in a key: its bytes `[start, stop)`, and the child indices
that reach it from the root. -/
structure _root_.RePPL.Choir.Writer.KeySpan where
  start : Nat
  stop : Nat
  path : List Nat
  deriving Repr, BEq

/-- A node being written: where it starts, its index among its siblings, and how
many of its children have begun. -/
structure KeyFrame where
  start : Nat
  index : Nat
  entered : Nat

/-- The writer's place: the bytes written, the open nodes with the innermost
first, and the spans of the nodes closed so far. -/
structure KeyCursor where
  offset : Nat
  frames : List KeyFrame
  spans : List KeySpan

/-- A node begins at the cursor, as its parent's next child. -/
def KeyCursor.enter (cursor : KeyCursor) : KeyCursor :=
  match cursor.frames with
  | [] => { cursor with frames := [⟨cursor.offset, 0, 0⟩] }
  | parent :: rest =>
      { cursor with
        frames := ⟨cursor.offset, parent.entered, 0⟩ ::
          { parent with entered := parent.entered + 1 } ::
          rest }

/-- The innermost open node stops at the cursor. -/
def KeyCursor.leave (cursor : KeyCursor) : KeyCursor :=
  match cursor.frames with
  | [] => cursor
  | node :: rest =>
      { cursor with
        frames := rest
        spans := ⟨node.start, cursor.offset, ((node :: rest).reverse.map (·.index)).drop 1⟩ ::
          cursor.spans }

/-- Every node's span in the node's own text, the root's path empty. -/
def _root_.RePPL.Choir.Dialect.KeyNode.spans (node : Dialect.KeyNode) : List KeySpan :=
  (Dialect.KeyNode.write
    (fun bytes (cursor : KeyCursor) => { cursor with offset := cursor.offset + bytes.utf8ByteSize })
    KeyCursor.enter KeyCursor.leave node ⟨0, [], []⟩).spans

/-- The node a path reaches. -/
def _root_.RePPL.Choir.Dialect.KeyNode.at? : List Nat → Dialect.KeyNode → Option Dialect.KeyNode
  | [], term => some term
  | _ :: _, .text _ => none
  | index :: rest, .node _ children => children[index]?.bind (Dialect.KeyNode.at? rest)

/-- What the child at `index` is to a node of this head. `data`'s list of sorts
isn't a place a reader names, so it has no step. -/
def _root_.RePPL.Choir.Dialect.KeyNode.step : String → Nat → Option String
  | "data", 1 => none
  | "product", 0 | "sum", 0 => some "left"
  | "product", 1 | "sum", 1 => some "right"
  | "arrow", 0 => some "argument"
  | "arrow", 1 | "thunk", 1 => some "result"
  | "tensor", 1 | "list", 0 => some "element"
  | "sorts", index => some s!"sort {index}"
  | "sort", index => some s!"constructor {index}"
  | "ctor", 0 => some "field"
  | head, index => some s!"{head} {index}"

/-- A path's steps, from the root. -/
def _root_.RePPL.Choir.Dialect.KeyNode.describe : List Nat → Dialect.KeyNode → List String
  | [], _ => []
  | _ :: _, .text _ => []
  | index :: rest, .node head children =>
      (Dialect.KeyNode.step head index).toList ++
        (children[index]?.map (Dialect.KeyNode.describe rest)).getD []

/-- What to say of a refused key and the span native Choir names in it. Native
Choir reports the key's first bytes and its whole length (`bytes`), and the
type it names is the one of `types` whose key has that length and begins with
those bytes. Lean wrote the key, so a key among none of `types`, or a span on no
subterm, is a bug, and says so with the raw key and span. -/
def uncarriedMessage (types : List RePPL.Ch.Syntax.Type.Ty) (key : String) (start stop : Nat)
    (bytes : Nat := key.utf8ByteSize) : String :=
  let raw := s!"{key} at bytes [{start}, {stop})"
  let names (ty : RePPL.Ch.Syntax.Type.Ty) : Bool :=
    let whole := Dialect.typeKey ty
    whole.utf8ByteSize == bytes && whole.startsWith key
  match types.find? names with
  | none => s!"native Choir refused a key this module doesn't hold, which is a bug: {raw}"
  | some ty =>
      let node := Dialect.typeNode ty
      match node.spans.find? (fun span => span.start == start && span.stop == stop) with
      | none => s!"native Choir refused a span on no subterm, which is a bug: {raw}"
      | some { path := [], .. } => s!"native code has no carrier for the type {Dialect.typeKey ty}"
      | some span =>
          let term := ((Dialect.KeyNode.at? span.path node).map Dialect.KeyNode.render).getD raw
          let steps := " > ".intercalate (Dialect.KeyNode.describe span.path node)
          s!"native code has no carrier for {term}, at {steps} in the type {Dialect.typeKey ty}"

end RePPL.Choir.Writer.KeySpan

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
