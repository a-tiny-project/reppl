module

public import Probability.Discrete.Finite.Measure
public import RePPL.Ch.Syntax.Shape
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Finite weighted tables.

A table is an ordered list of rows with nonnegative rational weights. Its rows
are exactly the rows of a `FiniteMeasure`, so every table operation agrees with
the corresponding measure operation as an equality, not up to `≈ₘ`.
-/

set_option autoImplicit false

namespace RePPL.Inference.Exact

open Probability.Discrete

/-- An ordered finite table of weighted rows. -/
inductive Table (Value : Type) : Type where
  | nil : Table Value
  | cons : Value → NNRat → Table Value → Table Value

namespace Table

variable {Value : Type}

def ret (value : Value) : Table Value := cons value 1 nil

def append : Table Value → Table Value → Table Value
  | nil, right => right
  | cons value weight rest, right => cons value weight (append rest right)

def map {Second : Type} (function : Value → Second) : Table Value → Table Second
  | nil => nil
  | cons value weight rest => cons (function value) weight (map function rest)

def scale (factor : NNRat) : Table Value → Table Value
  | nil => nil
  | cons value weight rest => cons value (factor * weight) (scale factor rest)

def bind {Second : Type} : Table Value → (Value → Table Second) → Table Second
  | nil, _ => nil
  | cons value weight rest, body => append (scale weight (body value)) (bind rest body)

/-- The independent product of one table per index of a shape. It is the same
fold the finite output graph uses, in the table effect. -/
def product (shape : RePPL.Ch.Syntax.Type.Shape)
    (family : RePPL.Ch.Syntax.Type.Shape.Index shape → Table Value) :
    Table (RePPL.Ch.Syntax.Type.Shape.Index shape → Value) :=
  RePPL.Ch.Syntax.Type.Shape.product Table.ret Table.bind shape family

/-- The sum of one table per listed value. A one-element list is the body's own
table, with no empty table appended. -/
def superpose {Index : Type} (family : Index → Table Value) : List Index → Table Value
  | [] => nil
  | [value] => family value
  | value :: rest => append (family value) (superpose family rest)

def integral (function : Value → NNRat) : Table Value → NNRat
  | nil => 0
  | cons value weight rest => weight * function value + integral function rest

def mass (table : Table Value) : NNRat := integral (fun _ => 1) table

/-- The rows of a table, read as a finite measure. -/
def toMeasure : Table Value → FiniteMeasure Value
  | nil => 0
  | cons value weight rest => ⟨(value, weight) :: (toMeasure rest).weights⟩

/-- Read the rows of a finite measure as a table. -/
def ofRows {α : Type} : List (α × NNRat) → Table α
  | [] => .nil
  | (value, weight) :: rest => .cons value weight (Table.ofRows rest)

@[trust_claim] theorem toMeasure_ret (value : Value) :
    (ret value).toMeasure = FiniteMeasure.dirac value :=
  rfl

@[trust_claim] theorem toMeasure_append (left right : Table Value) :
    (append left right).toMeasure = left.toMeasure + right.toMeasure := by
  induction left with
  | nil => rfl
  | cons value weight rest induction =>
      simp only [append, toMeasure, induction]
      rfl

@[trust_claim] theorem toMeasure_map {Second : Type} (function : Value → Second)
    (table : Table Value) : (map function table).toMeasure = table.toMeasure.map function := by
  induction table with
  | nil => rfl
  | cons value weight rest induction =>
      simp only [map, toMeasure, induction]
      rfl

@[trust_claim] theorem toMeasure_scale (factor : NNRat) (table : Table Value) :
    (scale factor table).toMeasure = FiniteMeasure.scale factor table.toMeasure := by
  induction table with
  | nil => rfl
  | cons value weight rest induction =>
      simp only [scale, toMeasure, induction]
      rfl

@[trust_claim] theorem toMeasure_bind {Second : Type} (source : Table Value)
    (body : Value → Table Second) :
    (bind source body).toMeasure = source.toMeasure.bind fun value => (body value).toMeasure := by
  induction source with
  | nil => rfl
  | cons value weight rest induction =>
      simp only [bind, toMeasure_append, toMeasure_scale, induction]
      rfl

@[trust_claim] theorem integral_toMeasure (function : Value → NNRat) (table : Table Value) :
    table.integral function = table.toMeasure.integral function := by
  induction table with
  | nil => rfl
  | cons value weight rest induction =>
      simp only [integral, induction]
      rfl

@[trust_claim] theorem mass_toMeasure (table : Table Value) :
    table.mass = table.toMeasure.total := by
  rw [mass, integral_toMeasure, FiniteMeasure.integral_one]

@[trust_claim] theorem integral_append (function : Value → NNRat) (left right : Table Value) :
    (append left right).integral function = left.integral function + right.integral function := by
  rw [integral_toMeasure, integral_toMeasure, integral_toMeasure, toMeasure_append,
    FiniteMeasure.integral_add]

@[trust_claim] theorem integral_scale (function : Value → NNRat) (weight : NNRat)
    (table : Table Value) :
    (scale weight table).integral function = weight * table.integral function := by
  rw [integral_toMeasure, integral_toMeasure, toMeasure_scale, FiniteMeasure.integral_scale]

@[trust_claim] theorem integral_bind {Second : Type} (function : Second → NNRat)
    (source : Table Value) (body : Value → Table Second) :
    (bind source body).integral function = source.integral fun value =>
      (body value).integral function := by
  rw [integral_toMeasure, integral_toMeasure, toMeasure_bind, FiniteMeasure.integral_bind]
  apply FiniteMeasure.integral_congr
  intro value
  rw [integral_toMeasure]

end Table

end RePPL.Inference.Exact

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
