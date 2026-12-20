module

public import RePPL.Api
public import RePPL.Graphics.SVG
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.String.Slice
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.String.Slice
import all Lean.Environment
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Environment
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! What a value shows of itself, as data. A terminal reads a view as text. A
page reads it as JSON whose figures are SVG files beside it. -/

set_option autoImplicit false

universe u

namespace RePPL.Graphics

/-- Visual display tree rendered by `#show` under a notebook cell or in a
terminal: an SVG figure family (`.figure`), a column-aligned summary table
(`.table`), a labeled key-value record (`.record`), plain or monospaced text
(`.text`), or a collapsible section (`.fold`).

**Obligations.** Every row in `.table columns rows` must have `columns.size`
cells, and every `.figure family` must satisfy the figure grammar's frame-count
and finite-value checks when encoded.

**Surface spelling.** Constructed directly with `.figure`, `.table`, `.record`,
`.text`, or `.fold`, or produced automatically by `View.view` inside `#show`. -/
@[api execution]
inductive Viewing where
  | figure (family : Grammar.Family)
  | table (columns : Array String) (rows : Array (Array Viewing))
  | record (fields : Array (String × Viewing))
  | text (value : String) (code : Bool := false)
  | fold (summary : String) (inner : Viewing)

instance : Inhabited Viewing := ⟨.text ""⟩

/-- Display interface letting any custom summary or simulation result type
format itself into a `Viewing` tree for `#show`. Built-in instances handle
`Viewing`, `Grammar.Family`, `Grammar.Figure`, `Grammar.Plot`, `String`, and a
low-priority fallback via `Repr`.

**Obligations.** Supply a total `view : α → Viewing` function whose output
satisfies `Viewing`'s structural invariants when rendered.

**Surface spelling.** `instance : View MyType := ⟨fun x => .record #[...]⟩`,
after which `#show x` renders the custom view automatically. -/
@[api execution]
class View (α : Type u) where
  view : α → Viewing

instance : View Viewing := ⟨id⟩
instance : View Grammar.Family := ⟨.figure⟩
instance : View Grammar.Figure := ⟨fun figure => .figure figure.family⟩
instance : View Grammar.Plot := ⟨fun plot => .figure plot.figure.family⟩
instance : View String := ⟨fun value => .text value⟩

/-- A value with no view of its own shows as its `Repr`. -/
instance (priority := low) {α : Type u} [Repr α] : View α :=
  ⟨fun value => .text (reprStr value) (code := true)⟩

instance {α : Type u} [View α] : CoeHead α Viewing := ⟨View.view⟩

namespace Viewing

def indent (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map fun line => if line.isEmpty then line else "  " ++ line)

def heading (family : Grammar.Family) : String :=
  match family.frames[0]? with
  | none => ""
  | some frame =>
      if frame.title.isEmpty then (frame.plots[0]?.map (·.title)).getD "" else frame.title

def pad (text : String) (width : Nat) : String :=
  text ++ String.ofList (List.replicate (width - text.length) ' ')

/-- Render a `Viewing` display tree as aligned plain text for terminal or editor
output. -/
partial def plain : Viewing → String
  | .figure family =>
      let title := heading family
      if title.isEmpty then "figure" else s!"figure: {title}"
  | .text value _ => value
  | .fold summary inner => summary ++ "\n" ++ indent inner.plain
  | .record fields =>
      "\n".intercalate (fields.toList.map fun (key, value) =>
        let text := value.plain
        if (text.splitOn "\n").length > 1 then s!"{key}:\n{indent text}" else s!"{key}: {text}")
  | .table columns rows =>
      let cells := rows.map fun row => row.map fun cell => " ".intercalate (cell.plain.splitOn "\n")
      let widths := (Array.range columns.size).map fun i =>
        cells.foldl (fun width row => max width ((row[i]?.map (·.length)).getD 0)) columns[i]!.length
      let line (row : Array String) : String :=
        ("  ".intercalate ((Array.range columns.size).toList.map fun i =>
          pad (row[i]?.getD "") widths[i]!)).trimAsciiEnd.toString
      "\n".intercalate (line columns :: (cells.toList.map line))

/-- Serialize a `Viewing` tree to JSON paired with the standalone SVG file
contents for every embedded figure (`NAME.svg` for the first figure and
`NAME.k.svg` for subsequent ones). -/
partial def encode (name : String) (view : Viewing) (files : Array (String × String) := #[]) :
    Except String (String × Array (String × String)) := do
  match view with
  | .figure family =>
      let svg ← family.svg
      let file := if files.isEmpty then s!"{name}.svg" else s!"{name}.{files.size + 1}.svg"
      return (s!"\{\"kind\":\"figure\",\"file\":{SVG.json file}}", files.push (file, svg))
  | .text value code =>
      return (s!"\{\"kind\":\"text\",\"value\":{SVG.json value},\"code\":{code}}", files)
  | .fold summary inner =>
      let (body, files) ← encode name inner files
      return (s!"\{\"kind\":\"fold\",\"summary\":{SVG.json summary},\"inner\":{body}}", files)
  | .record fields =>
      let mut files := files
      let mut parts : Array String := #[]
      for (key, value) in fields do
        let (body, next) ← encode name value files
        files := next
        parts := parts.push s!"[{SVG.json key},{body}]"
      return (s!"\{\"kind\":\"record\",\"fields\":[{",".intercalate parts.toList}]}", files)
  | .table columns rows =>
      let mut files := files
      let mut lines : Array String := #[]
      for row in rows do
        unless row.size == columns.size do
          throw s!"a row of {row.size} cells does not fit {columns.size} columns"
        let mut parts : Array String := #[]
        for cell in row do
          let (body, next) ← encode name cell files
          files := next
          parts := parts.push body
        lines := lines.push s!"[{",".intercalate parts.toList}]"
      return (s!"\{\"kind\":\"table\",\"columns\":[{",".intercalate (columns.toList.map SVG.json)}]," ++
        s!"\"rows\":[{",".intercalate lines.toList}]}", files)

/-- Render a `Viewing` value produced at `line` of a document, printing its text
summary (unless it is a bare figure) and optionally writing `NAME.view.json`
beside its SVG files when `write` is `true`.

Even when `write` is `false`, `save` still runs `Viewing.encode` so any
rendering error surfaces during builds. -/
def save (view : Viewing) (name : String) (line : Nat := 0) (write : Bool := true) : IO Unit := do
  match view.encode name with
  | .error message => throw (IO.userError s!"{name}: {message}")
  | .ok (body, files) =>
      match view with
      | .figure _ => pure ()
      | _ => IO.println view.plain
      if write then
        for (file, svg) in files do IO.FS.writeFile file svg
        IO.FS.writeFile s!"{name}.view.json"
          (s!"\{\"name\":{SVG.json name},\"line\":{line},\"view\":{body}}" ++ "\n")

end Viewing

end RePPL.Graphics

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
