/-! A small data grammar for offline figures. Data preparation stays in ordinary
Lean functions. Aesthetic mappings erase the row type only at the layer boundary. -/

set_option autoImplicit false

namespace RePPL.Graphics

inductive Value where
  | number (value : Float)
  | category (label : String)
  deriving Inhabited, Repr

structure Domain where
  low : Float
  high : Float
  deriving Inhabited, Repr

inductive Scale where
  | quantitative (domain : Option Domain := none) (includeZero : Bool := false)
  | categorical (order : Array String := #[])
  deriving Inhabited, Repr

structure Axis where
  label : String := ""
  scale : Scale := .quantitative
  deriving Inhabited, Repr

/-- Endpoints serve rectangles and rules. Labels are optional direct annotations. -/
structure Datum where
  x : Value
  y : Value
  x2 : Option Value := none
  y2 : Option Value := none
  label : String := ""
  deriving Inhabited, Repr

structure Aes (α : Type) where
  x : α → Value
  y : α → Value
  x2 : α → Option Value := fun _ => none
  y2 : α → Option Value := fun _ => none
  label : α → String := fun _ => ""

inductive Color where
  | blue | orange | green | purple | gray
  deriving Inhabited, Repr, BEq

/-- Paths follow input order. Bars use a data-space baseline and pixel width.
Rules and rectangles require both endpoint aesthetics on every row. -/
inductive Mark where
  | point (radius : Float := 4)
  | path (width : Float := 2)
  | bar (baseline : Float := 0) (width : Float := 36)
  | rect
  | rule (width : Float := 2)
  deriving Inhabited, Repr

structure Layer where
  mark : Mark := .point
  data : Array Datum := #[]
  color : Color := .blue
  legend : String := ""
  deriving Inhabited, Repr

def Layer.from {α : Type} (rows : Array α) (aes : Aes α)
    (mark : Mark := .point) (color : Color := .blue) (legend : String := "") : Layer :=
  { mark, color, legend, data := rows.map fun row =>
      { x := aes.x row, y := aes.y row, x2 := aes.x2 row,
        y2 := aes.y2 row, label := aes.label row } }

structure Plot where
  title : String := ""
  subtitle : String := ""
  x : Axis := {}
  y : Axis := {}
  layers : Array Layer := #[]
  deriving Inhabited, Repr

/-- Equal panel sizes make explicitly shared domains visually comparable. -/
structure Figure where
  title : String := ""
  description : String := ""
  plots : Array Plot := #[]
  columns : Nat := 1
  panelWidth : Nat := 480
  panelHeight : Nat := 380
  deriving Inhabited, Repr

end RePPL.Graphics
