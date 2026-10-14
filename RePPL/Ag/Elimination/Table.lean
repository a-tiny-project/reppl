import RePPL.Ag.Elimination.Same
import RePPL.Ch.Finite.Rename
import RePPL.Distributions.GaussianVector.Update

/-! # A numbered table of shared values

A reader that turns a term into coefficients would copy a bound value at each
use, and a chain of `let`s that each use the last one twice would grow by a
factor of two per `let`. In the table here a value is a row, and a row is
named by its number. A value the table recognises is kept once: `Row.same`
answers `true` only on equal rows, and it does not recognise every equal pair.
A leaf whose term holds a general literal or a thunk is not found equal to
itself, and is added again.

- A `Row` is a source term over the rows it mentions (`leaf`), or one operation
  on earlier rows: a real sum or product, a one-entry list, a list scaled by a
  real, and the padded sum of two lists.
- `intern` returns the number of an equal row when the table has one, and adds
  the row otherwise. Two leaves are equal when `sameFold` says their terms are.
- `Valued` gives the rows their values at an environment, oldest first, each
  row read at the values of the rows before it. `intern_spec` says a row added
  or found has the value it denotes and changes no other row's value.
- `wrap` writes the rows as a chain of `let`s around a term stated over all of
  them. `wrap_eval` says the chain evaluates to that term at the rows' values,
  `wrap_pure` that it is pure, and `wrap_defined` that a table with values
  always has its chain.
-/

set_option autoImplicit false

namespace RePPL.Ag.Elimination

open RePPL.Ch RePPL.Ch.Semantics
open RePPL.Distributions.GaussianVector (scaleFn addPaddedFn scaleFn_eval addPaddedFn_eval)

namespace Table

variable {context : Ctx}

private theorem bind_some {α β : Type} {option : Option α} {next : α → Option β} {result : β} :
    option.bind next = some result ↔ ∃ value, option = some value ∧ next value = some result := by
  cases option <;> simp

private theorem map_some {α β : Type} {option : Option α} {next : α → β} {result : β} :
    option.map next = some result ↔ ∃ value, option = some value ∧ next value = result := by
  cases option <;> simp

private theorem bind_map_some {α β γ : Type} {option : Option α} {next : α → Option β}
    {combine : α → β → γ} {result : γ} :
    (option.bind fun first => (next first).map (combine first)) = some result ↔
      ∃ first, option = some first ∧ ∃ second, next first = some second ∧
        combine first second = result := by
  cases option <;> simp

/-! ### Rows -/

/-- The rows a leaf mentions, one for each variable its term binds. -/
inductive Refs : Ctx → Type where
  | nil : Refs []
  | cons {ty : Ty} {tys : Ctx} (row : Nat) (rest : Refs tys) : Refs (ty :: tys)

def Refs.same : {tys : Ctx} → Refs tys → Refs tys → Bool
  | _, .nil, .nil => true
  | _, .cons left lefts, .cons right rights => left == right && Refs.same lefts rights

theorem Refs.same_sound : ∀ {tys : Ctx} (left right : Refs tys),
    left.same right = true → left = right
  | _, .nil, .nil, _ => rfl
  | _, .cons left lefts, .cons right rights, answer => by
      simp only [Refs.same, Bool.and_eq_true, beq_iff_eq] at answer
      rw [answer.1, Refs.same_sound lefts rights answer.2]

/-- One shared value. A leaf is a pure term of a total type over the rows in
`refs` and the context. Every other row is one operation on earlier rows. -/
inductive Row (context : Ctx) where
  | leaf (args : Ctx) (refs : Refs args) (ty : Ty) (body : Val (args ++ context) ty)
      (pure : Pure body) (whole : ty.total = true)
  | add (left right : Nat)
  | mul (left right : Nat)
  | single (entry : Nat)
  | scale (factor list : Nat)
  | addPadded (left right : Nat)

def Row.ty : Row context → Ty
  | .leaf _ _ ty _ _ _ => ty
  | .add _ _ => .real
  | .mul _ _ => .real
  | .single _ => .list .real
  | .scale _ _ => .list .real
  | .addPadded _ _ => .list .real

theorem Row.total : ∀ row : Row context, row.ty.total = true
  | .leaf _ _ _ _ _ whole => whole
  | .add _ _ => rfl
  | .mul _ _ => rfl
  | .single _ => rfl
  | .scale _ _ => rfl
  | .addPadded _ _ => rfl

/-- A `true` answer is an equality of rows; a `false` answer says nothing. An
operation compares two or three row numbers. Two leaves compare their bound
types, their types and their row lists, and then their terms by `sameFold`,
which walks both terms and every variable path in them and answers `false` at
a general literal or a thunk. -/
def Row.same : Row context → Row context → Bool
  | .leaf args refs ty body _ _, .leaf otherArgs otherRefs otherTy otherBody _ _ =>
      if sameArgs : otherArgs = args then
        if sameTy : otherTy = ty then
          refs.same (by subst sameArgs; exact otherRefs) &&
            sameFold body (by subst sameArgs; subst sameTy; exact otherBody)
        else false
      else false
  | .add left right, .add otherLeft otherRight => left == otherLeft && right == otherRight
  | .mul left right, .mul otherLeft otherRight => left == otherLeft && right == otherRight
  | .single entry, .single other => entry == other
  | .scale factor list, .scale otherFactor otherList => factor == otherFactor && list == otherList
  | .addPadded left right, .addPadded otherLeft otherRight =>
      left == otherLeft && right == otherRight
  | _, _ => false

theorem Row.same_sound (left right : Row context) (answer : left.same right = true) :
    left = right := by
  cases left <;> cases right <;>
    first
      | (simp only [Row.same, Bool.false_eq_true] at answer; done)
      | (simp only [Row.same, Bool.and_eq_true, beq_iff_eq] at answer
         first | rw [answer.1, answer.2] | rw [answer])
      | skip
  next args refs ty body pure whole otherArgs otherRefs otherTy otherBody otherPure otherWhole =>
    by_cases sameArgs : otherArgs = args
    · subst sameArgs
      by_cases sameTy : otherTy = ty
      · subst sameTy
        simp only [Row.same, ↓reduceDIte, Bool.and_eq_true] at answer
        have sameRefs : refs = otherRefs := Refs.same_sound _ _ answer.1
        have sameBody : body = otherBody := sameFold_sound _ _ answer.2
        subst sameRefs
        subst sameBody
        rfl
      · simp only [Row.same, sameTy, ↓reduceDIte, Bool.false_eq_true] at answer
    · simp only [Row.same, sameArgs, ↓reduceDIte, Bool.false_eq_true] at answer

/-- The rows' types, newest first: the context the rows bind when they are
written as `let`s. -/
def types : List (Row context) → Ctx
  | [] => []
  | row :: rest => row.ty :: types rest

/-- The variable of row `index` among `count` rows bound newest first, when
that row has type `ty`. -/
def rowVar : (done : Ctx) → (count index : Nat) → (ty : Ty) → Option (Var (done ++ context) ty)
  | [], _, _, _ => none
  | head :: rest, count, index, ty =>
      if index + 1 = count then
        if same : head = ty then some (by subst same; exact Var.head) else none
      else (rowVar rest (count - 1) index ty).map Var.tail

theorem rowVar_lt : ∀ (done : Ctx) (count index : Nat) (ty : Ty)
    (found : Var (done ++ context) ty), rowVar done count index ty = some found → index < count
  | [], _, _, _, _, held => by
      rw [rowVar] at held
      cases held
  | head :: rest, count, index, ty, found, held => by
      rw [rowVar] at held
      by_cases last : index + 1 = count
      · omega
      · simp only [last, ↓reduceIte] at held
        obtain ⟨below, belowHeld, -⟩ := map_some.mp held
        have := rowVar_lt rest (count - 1) index ty below belowHeld
        omega

/-! ### Values -/

noncomputable section

/-- A reading of row numbers at types. -/
abbrev Lookup : Type := (index : Nat) → (ty : Ty) → Option (ty.denote base)

/-- Every row the first reading has, the second has at the same value. -/
def Lookup.le (small large : Lookup) : Prop :=
  ∀ index ty value, small index ty = some value → large index ty = some value

/-- The rows' values as an environment over their `let`s, read by number. -/
def lookup (done : Ctx) (count : Nat) (ρ : Env base (done ++ context)) : Lookup :=
  fun index ty =>
    (rowVar (context := context) done count index ty).map fun found => found.get base ρ

theorem lookup_of_rowVar {done : Ctx} {count index : Nat} {ty : Ty}
    (ρ : Env base (done ++ context)) {found : Var (done ++ context) ty}
    (held : rowVar done count index ty = some found) :
    lookup done count ρ index ty = some (found.get base ρ) := by
  show (rowVar (context := context) done count index ty).map _ = _
  rw [held]
  rfl

theorem rowVar_of_lookup {done : Ctx} {count index : Nat} {ty : Ty}
    {ρ : Env base (done ++ context)} {value : ty.denote base}
    (held : lookup done count ρ index ty = some value) :
    ∃ found, rowVar (context := context) done count index ty = some found := by
  obtain ⟨found, foundHeld, -⟩ := map_some.mp held
  exact ⟨found, foundHeld⟩

/-- A new row leaves every earlier row at its value. -/
theorem lookup_grow (done : Ctx) (count : Nat) (head : Ty) (value : head.denote base)
    (ρ : Env base (done ++ context)) :
    Lookup.le (lookup done count ρ)
      (lookup (context := context) (head :: done) (count + 1) (value, ρ)) := by
  intro index ty result held
  obtain ⟨found, foundHeld, rfl⟩ := map_some.mp held
  have below := rowVar_lt done count index ty found foundHeld
  have differs : ¬ index + 1 = count + 1 := by omega
  show (rowVar (context := context) (head :: done) (count + 1) index ty).map _ = _
  rw [rowVar]
  simp only [differs, ↓reduceIte, Nat.add_sub_cancel, foundHeld] <;> rfl

/-- A new row is read at its number. -/
theorem lookup_new (done : Ctx) (count : Nat) (head : Ty) (value : head.denote base)
    (ρ : Env base (done ++ context)) :
    lookup (context := context) (head :: done) (count + 1) (value, ρ) count head =
      some value := by
  show (rowVar (context := context) (head :: done) (count + 1) count head).map _ = _
  rw [rowVar]
  simp only [↓reduceIte, ↓reduceDIte] <;> rfl

/-- The environment a leaf's term is read in: the values of the rows it
mentions, then the context. -/
def Refs.env? (values : Lookup) (env : Env base context) :
    {args : Ctx} → Refs args → Option (Env base (args ++ context))
  | _, .nil => some env
  | _, .cons (ty := ty) row rest =>
      (values row ty).bind fun value =>
        (Refs.env? values env rest).bind fun below => some (value, below)

theorem Refs.env?_mono {small large : Lookup} (le : Lookup.le small large)
    (env : Env base context) : ∀ {args : Ctx} (refs : Refs args)
    (argEnv : Env base (args ++ context)),
    refs.env? small env = some argEnv → refs.env? large env = some argEnv
  | _, .nil, _, held => held
  | _, .cons row rest, _, held => by
      simp only [Refs.env?, bind_some] at held ⊢
      obtain ⟨value, valueHeld, below, belowHeld, same⟩ := held
      exact ⟨value, le _ _ _ valueHeld, below, Refs.env?_mono le env rest below belowHeld, same⟩

/-- A row's value at a reading of the rows it mentions. -/
def Row.value? (values : Lookup) (env : Env base context) :
    (row : Row context) → Option (row.ty.denote base)
  | .leaf _ refs _ body pure _ =>
      (refs.env? values env).map fun argEnv => body.eval base pure argEnv
  | .add left right =>
      (values left .real).bind fun first => (values right .real).map fun second =>
        Problib.Real.Construction.Dedekind.add first second
  | .mul left right =>
      (values left .real).bind fun first => (values right .real).map fun second =>
        Problib.Real.Construction.Dedekind.mul first second
  | .single entry => (values entry .real).map fun first => [first]
  | .scale factor list =>
      (values factor .real).bind fun first => (values list (.list .real)).map fun second =>
        second.map (Problib.Real.Construction.Dedekind.mul first)
  | .addPadded left right =>
      (values left (.list .real)).bind fun first =>
        (values right (.list .real)).map fun second =>
          RePPL.Distributions.GaussianVector.addPadded first second

theorem Row.value?_mono {small large : Lookup} (le : Lookup.le small large)
    (env : Env base context) (row : Row context) (value : row.ty.denote base)
    (held : row.value? small env = some value) : row.value? large env = some value := by
  cases row with
  | leaf args refs ty body pure whole =>
      obtain ⟨argEnv, argHeld, same⟩ := map_some.mp held
      exact map_some.mpr ⟨argEnv, Refs.env?_mono le env refs argEnv argHeld, same⟩
  | single entry =>
      obtain ⟨first, firstHeld, same⟩ := map_some.mp held
      exact map_some.mpr ⟨first, le _ _ _ firstHeld, same⟩
  | add left right | mul left right | scale left right | addPadded left right =>
      obtain ⟨first, firstHeld, second, secondHeld, same⟩ := bind_map_some.mp held
      exact bind_map_some.mpr ⟨first, le _ _ _ firstHeld, second, le _ _ _ secondHeld, same⟩

/-- The rows' values at an environment of the context. Rows are listed newest
first, and each is read at the values of the rows after it in the list. -/
def Valued (env : Env base context) :
    (rows : List (Row context)) → Env base (types rows ++ context) → Prop
  | [] => fun (ρ : Env base context) => ρ = env
  | row :: rest => fun (ρ : row.ty.denote base × Env base (types rest ++ context)) =>
      Valued env rest ρ.2 ∧
        row.value? (lookup (types rest) rest.length ρ.2) env = some ρ.1

/-- An environment over the rows' `let`s without the rows. -/
def dropEnv : (done : Ctx) → Env base (done ++ context) → Env base context
  | [] => fun (ρ : Env base context) => ρ
  | head :: rest => fun (ρ : head.denote base × Env base (rest ++ context)) => dropEnv rest ρ.2

theorem Valued.drop (env : Env base context) : ∀ (rows : List (Row context))
    (ρ : Env base (types rows ++ context)), Valued env rows ρ → dropEnv (types rows) ρ = env
  | [], _, held => held
  | _ :: rest, ρ, held => by
      obtain ⟨value, below⟩ := ρ
      obtain ⟨restHeld, -⟩ := held
      exact Valued.drop env rest below restHeld

/-! ### Numbering -/

/-- The number of a row equal to `row` among `count` rows listed newest
first. -/
def find (row : Row context) : List (Row context) → Nat → Option Nat
  | [], _ => none
  | head :: rest, count =>
      if head.same row then some (count - 1) else find row rest (count - 1)

/-- A found row is read at the value `row` denotes, in any reading that
extends the table's. -/
theorem find_value (env : Env base context) (row : Row context) (wanted : row.ty.denote base) :
    ∀ (rows : List (Row context)) (index : Nat) (ρ : Env base (types rows ++ context))
      (large : Lookup), find row rows rows.length = some index → Valued env rows ρ →
      Lookup.le (lookup (types rows) rows.length ρ) large →
      row.value? large env = some wanted → large index row.ty = some wanted
  | [], _, _, _, found, _, _, _ => by
      rw [find] at found
      cases found
  | head :: rest, index, ρ, large, found, held, le, value => by
      obtain ⟨stored, below⟩ := ρ
      obtain ⟨restHeld, headHeld⟩ := held
      have grows : Lookup.le (lookup (types rest) rest.length below) large :=
        fun index ty result read =>
          le index ty result
            (lookup_grow (types rest) rest.length head.ty stored below index ty result read)
      rw [find, List.length_cons, Nat.add_sub_cancel] at found
      by_cases same : head.same row = true
      · simp only [same, ↓reduceIte] at found
        have equal := Row.same_sound head row same
        subst equal
        have headLarge := Row.value?_mono grows env head stored headHeld
        have agree : stored = wanted := Option.some.inj (headLarge.symm.trans value)
        rw [← Option.some.inj found, ← agree]
        exact le _ _ _ (lookup_new (types rest) rest.length head.ty stored below)
      · simp only [same] at found
        exact find_value env row wanted rest index below large found restHeld grows value

/-- A found row has a value, and its number is read at it. -/
theorem find_reads (env : Env base context) (row : Row context) :
    ∀ (rows : List (Row context)) (index : Nat) (ρ : Env base (types rows ++ context)),
      find row rows rows.length = some index → Valued env rows ρ →
      ∃ wanted, row.value? (lookup (types rows) rows.length ρ) env = some wanted ∧
        lookup (types rows) rows.length ρ index row.ty = some wanted
  | [], _, _, found, _ => by
      rw [find] at found
      cases found
  | head :: rest, index, ρ, found, held => by
      obtain ⟨stored, below⟩ := ρ
      obtain ⟨restHeld, headHeld⟩ := held
      have grows := lookup_grow (types rest) rest.length head.ty stored below
      rw [find, List.length_cons, Nat.add_sub_cancel] at found
      by_cases same : head.same row = true
      · simp only [same, ↓reduceIte] at found
        have equal := Row.same_sound head row same
        subst equal
        rw [← Option.some.inj found]
        exact ⟨stored, Row.value?_mono grows env head stored headHeld,
          lookup_new (types rest) rest.length head.ty stored below⟩
      · simp only [same] at found
        obtain ⟨wanted, valued, read⟩ := find_reads env row rest index below found restHeld
        exact ⟨wanted, Row.value?_mono grows env row wanted valued, grows _ _ _ read⟩

end

end Table

/-- The rows made so far, newest first, with their count. -/
structure Table (context : Ctx) where
  rows : List (Table.Row context)
  count : Nat
  counted : count = rows.length

namespace Table

variable {context : Ctx}

def empty : Table context := ⟨[], 0, rfl⟩

/-- The number of the row equal to `row`, or `row` added as the newest row.
The scan reads each row once. -/
def intern (table : Table context) (row : Row context) : Nat × Table context :=
  match find row table.rows table.count with
  | some index => (index, table)
  | none =>
      (table.count, ⟨row :: table.rows, table.count + 1, congrArg (· + 1) table.counted⟩)

noncomputable section

/-- Interning changes no row's value, and the number it returns is read at
the value the row denotes. -/
theorem intern_spec (env : Env base context) (table : Table context) (row : Row context)
    {index : Nat} {grown : Table context} (interned : table.intern row = (index, grown))
    (ρ' : Env base (types grown.rows ++ context)) (held : Valued env grown.rows ρ') :
    ∃ ρ : Env base (types table.rows ++ context), Valued env table.rows ρ ∧
      Lookup.le (lookup (types table.rows) table.count ρ)
        (lookup (types grown.rows) grown.count ρ') ∧
      ∀ wanted, row.value? (lookup (types grown.rows) grown.count ρ') env = some wanted →
        lookup (types grown.rows) grown.count ρ' index row.ty = some wanted := by
  obtain ⟨rows, count, counted⟩ := table
  subst counted
  simp only [intern] at interned
  split at interned
  next position found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj interned
    exact ⟨ρ', held, fun _ _ _ read => read, fun wanted value =>
      find_value env row wanted rows _ ρ' _ found held (fun _ _ _ read => read) value⟩
  next missing =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj interned
    obtain ⟨stored, below⟩ := ρ'
    obtain ⟨restHeld, rowHeld⟩ := held
    refine ⟨below, restHeld, lookup_grow (types rows) rows.length row.ty stored below,
      fun wanted value => ?_⟩
    have raised := Row.value?_mono
      (lookup_grow (types rows) rows.length row.ty stored below) env row stored rowHeld
    rw [← Option.some.inj (raised.symm.trans value)]
    exact lookup_new (types rows) rows.length row.ty stored below

/-- In a valuation of the table interning leaves, the row has a value and the
returned number is read at it. -/
theorem intern_reads (env : Env base context) (table : Table context) (row : Row context)
    {index : Nat} {grown : Table context} (interned : table.intern row = (index, grown))
    (ρ' : Env base (types grown.rows ++ context)) (held : Valued env grown.rows ρ') :
    ∃ wanted, row.value? (lookup (types grown.rows) grown.count ρ') env = some wanted ∧
      lookup (types grown.rows) grown.count ρ' index row.ty = some wanted := by
  obtain ⟨rows, count, counted⟩ := table
  subst counted
  simp only [intern] at interned
  split at interned
  next position found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj interned
    exact find_reads env row rows _ ρ' found held
  next missing =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj interned
    obtain ⟨stored, below⟩ := ρ'
    obtain ⟨restHeld, rowHeld⟩ := held
    exact ⟨stored, Row.value?_mono (lookup_grow (types rows) rows.length row.ty stored below)
      env row stored rowHeld, lookup_new (types rows) rows.length row.ty stored below⟩

/-- A table with values still has values after a row that denotes one is
interned. -/
theorem intern_valued (env : Env base context) (table : Table context) (row : Row context)
    {index : Nat} {grown : Table context} (interned : table.intern row = (index, grown))
    (ρ : Env base (types table.rows ++ context)) (held : Valued env table.rows ρ)
    (wanted : row.ty.denote base)
    (value : row.value? (lookup (types table.rows) table.count ρ) env = some wanted) :
    ∃ ρ' : Env base (types grown.rows ++ context), Valued env grown.rows ρ' := by
  obtain ⟨rows, count, counted⟩ := table
  subst counted
  simp only [intern] at interned
  split at interned
  next position found =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj interned
    exact ⟨ρ, held⟩
  next missing =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj interned
    exact ⟨(wanted, ρ), And.intro held value⟩

end

/-! ### The rows as `let`s -/

def weakenBy : (done : Ctx) → {ty : Ty} → Var context ty → Var (done ++ context) ty
  | [], _, boundVar => boundVar
  | _ :: rest, _, boundVar => .tail (weakenBy rest boundVar)

def consRename {source target : Ctx} {bound : Ty} (head : Var target bound)
    (rest : (ty : Ty) → Var source ty → Var target ty) :
    (ty : Ty) → Var (bound :: source) ty → Var target ty
  | _, .head => head
  | _, .tail boundVar => rest _ boundVar

def asRenaming {source target : Ctx} (rename : (ty : Ty) → Var source ty → Var target ty) :
    Renaming source target :=
  fun {ty} boundVar => rename ty boundVar

/-- A leaf's variables as the variables of the rows it mentions. -/
def refsRename (done : Ctx) (count : Nat) : {args : Ctx} → Refs args →
    Option ((ty : Ty) → Var (args ++ context) ty → Var (done ++ context) ty)
  | _, .nil => some fun _ boundVar => weakenBy (context := context) done boundVar
  | _, .cons (ty := head) row rest =>
      (rowVar done count row head).bind fun first =>
        (refsRename done count rest).map fun others => consRename first others

/-- A row's term over the rows bound before it. -/
def rowTerm (done : Ctx) (count : Nat) : (row : Row context) → Option (Val (done ++ context) row.ty)
  | .leaf _ refs _ body _ _ =>
      (refsRename done count refs).map fun rename => body.rename (asRenaming rename)
  | .add left right =>
      (rowVar done count left .real).bind fun first =>
        (rowVar done count right .real).map fun second =>
          (Phrase.binary .realAdd (.var first) (.var second) : Val (done ++ context) .real)
  | .mul left right =>
      (rowVar done count left .real).bind fun first =>
        (rowVar done count right .real).map fun second =>
          (Phrase.binary .realMul (.var first) (.var second) : Val (done ++ context) .real)
  | .single entry =>
      (rowVar done count entry .real).map fun first =>
        (Phrase.listCons (.var first) .listNil : Val (done ++ context) (.list .real))
  | .scale factor list =>
      (rowVar done count factor .real).bind fun first =>
        (rowVar done count list (.list .real)).map fun second =>
          (Phrase.app (.app scaleFn (.var first)) (.var second) :
            Val (done ++ context) (.list .real))
  | .addPadded left right =>
      (rowVar done count left (.list .real)).bind fun first =>
        (rowVar done count right (.list .real)).map fun second =>
          (Phrase.app (.app addPaddedFn (.var first)) (.var second) :
            Val (done ++ context) (.list .real))

/-- The rows as a chain of `let`s around a term stated over all of them, the
oldest row outermost. -/
def wrap : (rows : List (Row context)) → (count : Nat) → {result : Ty} →
    Val (types rows ++ context) result → Option (Val context result)
  | [], _, _, body => some body
  | row :: rest, count, _, body =>
      (rowTerm (types rest) (count - 1) row).bind fun definition =>
        wrap rest (count - 1) (.app (.lam body) definition)

theorem rowTerm_pure (done : Ctx) (count : Nat) (row : Row context)
    (term : Val (done ++ context) row.ty) (held : rowTerm done count row = some term) :
    Pure term := by
  cases row with
  | leaf args refs ty body pure whole =>
      obtain ⟨rename, -, rfl⟩ := map_some.mp held
      exact (Phrase.admitted_rename body (asRenaming rename)).trans pure
  | single entry =>
      obtain ⟨first, -, rfl⟩ := map_some.mp held
      rfl
  | add left right | mul left right | scale left right | addPadded left right =>
      obtain ⟨first, -, second, -, rfl⟩ := bind_map_some.mp held
      rfl

/-- The chain is pure when the term it wraps is. -/
theorem wrap_pure : ∀ (rows : List (Row context)) (count : Nat) {result : Ty}
    (body : Val (types rows ++ context) result) (term : Val context result),
    wrap rows count body = some term → result.total = true → Pure body → Pure term
  | [], _, _, body, term, held, _, pure => by
      rw [wrap] at held
      cases held
      exact pure
  | row :: rest, count, result, body, term, held, whole, pure => by
      rw [wrap] at held
      obtain ⟨definition, definitionHeld, held⟩ := bind_some.mp held
      refine wrap_pure rest (count - 1) _ term held whole ?_
      have definitionPure := rowTerm_pure (types rest) (count - 1) row definition definitionHeld
      show ((row.ty.total && (result.total && body.admitted)) && definition.admitted) = true
      simp only [Bool.and_eq_true]
      exact ⟨⟨row.total, whole, pure⟩, definitionPure⟩

noncomputable section

theorem get_weakenBy : ∀ (done : Ctx) {ty : Ty} (boundVar : Var context ty)
    (ρ : Env base (done ++ context)),
    (weakenBy done boundVar).get base ρ = boundVar.get base (dropEnv done ρ)
  | [], _, _, _ => rfl
  | _ :: rest, _, boundVar, ρ => by
      obtain ⟨value, below⟩ := ρ
      exact get_weakenBy rest boundVar below

/-- A leaf's renaming reads the environment its term is valued in. -/
theorem refsRename_env (done : Ctx) (count : Nat) (ρ : Env base (done ++ context)) :
    ∀ {args : Ctx} (refs : Refs args)
      (rename : (ty : Ty) → Var (args ++ context) ty → Var (done ++ context) ty),
      refsRename done count refs = some rename →
      refs.env? (lookup done count ρ) (dropEnv done ρ) =
        some (Renaming.eval base (asRenaming rename) ρ)
  | _, .nil, rename, held => by
      rw [refsRename] at held
      cases held
      refine congrArg some (Env.ext base _ _ ?_)
      intro ty boundVar
      simp only [Renaming.eval, Var.get_tabulate, asRenaming]
      exact (get_weakenBy done boundVar ρ).symm
  | _, .cons row rest, rename, held => by
      simp only [refsRename, bind_some, map_some] at held
      obtain ⟨first, firstHeld, others, othersHeld, rfl⟩ := held
      have below := refsRename_env done count ρ rest others othersHeld
      simp only [Refs.env?, bind_some]
      exact ⟨first.get base ρ, lookup_of_rowVar ρ firstHeld, _, below, rfl⟩

theorem refsRename_defined (done : Ctx) (count : Nat) (ρ : Env base (done ++ context))
    (env : Env base context) : ∀ {args : Ctx} (refs : Refs args)
    (argEnv : Env base (args ++ context)), refs.env? (lookup done count ρ) env = some argEnv →
    ∃ rename, refsRename (context := context) done count refs = some rename
  | _, .nil, _, _ => ⟨_, rfl⟩
  | _, .cons row rest, _, held => by
      simp only [Refs.env?, bind_some] at held
      obtain ⟨value, valueHeld, below, belowHeld, -⟩ := held
      obtain ⟨first, firstHeld⟩ := rowVar_of_lookup valueHeld
      obtain ⟨others, othersHeld⟩ := refsRename_defined done count ρ env rest below belowHeld
      refine ⟨consRename first others, ?_⟩
      simp only [refsRename, bind_some, map_some]
      exact ⟨first, firstHeld, others, othersHeld, rfl⟩

/-- A row's term evaluates to the row's value. -/
theorem rowTerm_value (done : Ctx) (count : Nat) (ρ : Env base (done ++ context))
    (row : Row context) (term : Val (done ++ context) row.ty)
    (held : rowTerm done count row = some term) (pure : Pure term) :
    row.value? (lookup done count ρ) (dropEnv done ρ) = some (term.eval base pure ρ) := by
  cases row with
  | leaf args refs ty body bodyPure whole =>
      obtain ⟨rename, renameHeld, rfl⟩ := map_some.mp held
      exact map_some.mpr ⟨_, refsRename_env done count ρ refs rename renameHeld,
        (congrFun (Phrase.eval_rename base body (asRenaming rename) pure) ρ).symm⟩
  | add left right | mul left right =>
      obtain ⟨first, firstHeld, second, secondHeld, rfl⟩ := bind_map_some.mp held
      exact bind_map_some.mpr
        ⟨_, lookup_of_rowVar ρ firstHeld, _, lookup_of_rowVar ρ secondHeld, rfl⟩
  | single entry =>
      obtain ⟨first, firstHeld, rfl⟩ := map_some.mp held
      exact map_some.mpr ⟨_, lookup_of_rowVar ρ firstHeld, rfl⟩
  | scale factor list =>
      obtain ⟨first, firstHeld, second, secondHeld, rfl⟩ := bind_map_some.mp held
      exact bind_map_some.mpr ⟨_, lookup_of_rowVar ρ firstHeld, _, lookup_of_rowVar ρ secondHeld,
        (scaleFn_eval ρ (Pure.left (Pure.left pure)) _ _).symm⟩
  | addPadded left right =>
      obtain ⟨first, firstHeld, second, secondHeld, rfl⟩ := bind_map_some.mp held
      exact bind_map_some.mpr ⟨_, lookup_of_rowVar ρ firstHeld, _, lookup_of_rowVar ρ secondHeld,
        (addPaddedFn_eval ρ (Pure.left (Pure.left pure)) _ _).symm⟩

theorem rowTerm_defined (done : Ctx) (count : Nat) (ρ : Env base (done ++ context))
    (env : Env base context) (row : Row context) (value : row.ty.denote base)
    (held : row.value? (lookup done count ρ) env = some value) :
    ∃ term, rowTerm done count row = some term := by
  cases row with
  | leaf args refs ty body pure whole =>
      obtain ⟨argEnv, argHeld, -⟩ := map_some.mp held
      obtain ⟨rename, renameHeld⟩ := refsRename_defined done count ρ env refs argEnv argHeld
      exact ⟨_, map_some.mpr ⟨rename, renameHeld, rfl⟩⟩
  | single entry =>
      obtain ⟨first, firstHeld, -⟩ := map_some.mp held
      obtain ⟨found, foundHeld⟩ := rowVar_of_lookup firstHeld
      exact ⟨_, map_some.mpr ⟨found, foundHeld, rfl⟩⟩
  | add left right | mul left right | scale left right | addPadded left right =>
      obtain ⟨first, firstHeld, second, secondHeld, -⟩ := bind_map_some.mp held
      obtain ⟨one, oneHeld⟩ := rowVar_of_lookup firstHeld
      obtain ⟨other, otherHeld⟩ := rowVar_of_lookup secondHeld
      exact ⟨_, bind_map_some.mpr ⟨one, oneHeld, other, otherHeld, rfl⟩⟩

/-- The chain evaluates to the wrapped term at the rows' values. -/
theorem wrap_eval (env : Env base context) : ∀ (rows : List (Row context)) {result : Ty}
    (body : Val (types rows ++ context) result) (term : Val context result),
    wrap rows rows.length body = some term → ∀ pure : Pure term,
      ∃ (ρ : Env base (types rows ++ context)) (bodyPure : Pure body),
        Valued env rows ρ ∧ term.eval base pure env = body.eval base bodyPure ρ
  | [], _, body, term, held, pure => by
      rw [wrap] at held
      cases held
      exact ⟨env, pure, rfl, rfl⟩
  | row :: rest, _, body, term, held, pure => by
      rw [wrap, List.length_cons, Nat.add_sub_cancel] at held
      obtain ⟨definition, definitionHeld, held⟩ := bind_some.mp held
      obtain ⟨below, letPure, restHeld, same⟩ := wrap_eval env rest _ term held pure
      have definitionPure : Pure definition := Pure.right letPure
      have valued := rowTerm_value (types rest) rest.length below row definition definitionHeld
        definitionPure
      rw [Valued.drop env rest below restHeld] at valued
      exact ⟨(definition.eval base definitionPure below, below),
        Pure.right (Pure.right (Pure.left letPure)), And.intro restHeld valued, same⟩

/-- A table with values has its chain. -/
theorem wrap_defined (env : Env base context) : ∀ (rows : List (Row context)) {result : Ty}
    (body : Val (types rows ++ context) result) (ρ : Env base (types rows ++ context)),
    Valued env rows ρ → ∃ term, wrap rows rows.length body = some term
  | [], _, body, _, _ => ⟨body, rfl⟩
  | row :: rest, _, body, ρ, held => by
      obtain ⟨stored, below⟩ := ρ
      obtain ⟨restHeld, rowHeld⟩ := held
      obtain ⟨definition, definitionHeld⟩ :=
        rowTerm_defined (types rest) rest.length below env row stored rowHeld
      obtain ⟨term, termHeld⟩ :=
        wrap_defined env rest (.app (.lam body) definition) below restHeld
      refine ⟨term, ?_⟩
      rw [wrap, List.length_cons, Nat.add_sub_cancel]
      exact bind_some.mpr ⟨definition, definitionHeld, termHeld⟩

end

/-! ### A leaf over the rows it mentions

A term lowered under several bound rows mentions few of them. `prune` drops the
rest, so that the same term under two different sets of bound rows is the same
row. One walk of the term marks the rows it mentions; the renaming that drops
the others is then checked by `renameOption`, so a wrong mark costs sharing and
never a wrong value.
-/

def position : {scope : Ctx} → {ty : Ty} → Var scope ty → Nat
  | _, _, .head => 0
  | _, _, .tail boundVar => position boundVar + 1

/-- Mark each of the first `seen.size` variables below `depth` binders that
the phrase mentions. -/
def marks : {scope : Ctx} → {judgment : Judgment} → Phrase scope judgment → Nat →
    Array Bool → Array Bool
  | _, _, .var boundVar, depth, seen =>
      if depth ≤ position boundVar then seen.setIfInBounds (position boundVar - depth) true
      else seen
  | _, _, .unit, _, seen | _, _, .bool _, _, seen | _, _, .atom _, _, seen
  | _, _, .nat _, _, seen | _, _, .real _, _, seen | _, _, .nnrat _, _, seen
  | _, _, .positive _, _, seen | _, _, .interval _, _, seen | _, _, .literal _ _, _, seen
  | _, _, .nullary _, _, seen | _, _, .listNil, _, seen | _, _, .argsNil, _, seen => seen
  | _, _, .projectFirst child, depth, seen | _, _, .projectSecond child, depth, seen
  | _, _, .inl child, depth, seen | _, _, .inr child, depth, seen
  | _, _, .unary _ child, depth, seen | _, _, .reduce _ _ child, depth, seen
  | _, _, .listView child, depth, seen | _, _, .ret child, depth, seen
  | _, _, .realFn _ child, depth, seen | _, _, .prim _ child, depth, seen
  | _, _, .lift child, depth, seen | _, _, .score child, depth, seen
  | _, _, .normalize child, depth, seen | _, _, .thunk child, depth, seen
  | _, _, .force child, depth, seen => marks child depth seen
  | _, _, .atomEq left right, depth, seen | _, _, .indexEq left right, depth, seen
  | _, _, .indexArith _ left right, depth, seen | _, _, .pair left right, depth, seen
  | _, _, .app left right, depth, seen | _, _, .binary _ left right, depth, seen
  | _, _, .tensorIndex left right, depth, seen | _, _, .listCons left right, depth, seen
  | _, _, .argsCons left right, depth, seen => marks right depth (marks left depth seen)
  | _, _, .ite first second third, depth, seen | _, _, .listFold first second third, depth, seen =>
      marks third depth (marks second depth (marks first depth seen))
  | _, _, .lam body, depth, seen | _, _, .tabulate body, depth, seen
  | _, _, .superpose _ body, depth, seen | _, _, .mem _ body, depth, seen
  | _, _, .recur body, depth, seen => marks body (depth + 1) seen
  | _, _, .valueSumCases scrutinee left right, depth, seen
  | _, _, .sumCases scrutinee left right, depth, seen =>
      marks right (depth + 1) (marks left (depth + 1) (marks scrutinee depth seen))
  | _, _, .bind source body, depth, seen | _, _, .vmap source body, depth, seen =>
      marks body (depth + 1) (marks source depth seen)

def skipHead {source target : Ctx} {bound : Ty} (reading : Finite.PartialRenaming source target) :
    Finite.PartialRenaming (bound :: source) target
  | _, .head => none
  | _, .tail boundVar => reading boundVar

theorem keep_inverse {source target : Ctx} {bound : Ty}
    (reading : Finite.PartialRenaming source target)
    (back : (ty : Ty) → Var target ty → Var source ty)
    (inverse : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → back ty image = boundVar) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty) (image : Var (bound :: target) ty),
      Finite.PartialRenaming.lift reading boundVar = some image →
      consRename .head (fun ty inner => .tail (back ty inner)) ty image = boundVar
  | _, .head, _, held => by
      have same : some Var.head = some _ := held
      cases same
      rfl
  | _, .tail inner, _, held => by
      have mapped : (reading inner).map Var.tail = some _ := held
      obtain ⟨found, foundHeld, rfl⟩ := map_some.mp mapped
      exact congrArg Var.tail (inverse inner found foundHeld)

theorem skip_inverse {source target : Ctx} {bound : Ty}
    (reading : Finite.PartialRenaming source target)
    (back : (ty : Ty) → Var target ty → Var source ty)
    (inverse : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → back ty image = boundVar) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty) (image : Var target ty),
      skipHead reading boundVar = some image → Var.tail (back ty image) = boundVar
  | _, .head, image, held => by
      have absurd : (none : Option (Var target _)) = some image := held
      cases absurd
  | _, .tail inner, image, held => congrArg Var.tail (inverse inner image held)

/-- Some of a leaf's rows, the renaming onto them, and the renaming back. -/
structure Pruned (context : Ctx) {args : Ctx} (refs : Refs args) where
  kept : Ctx
  kepts : Refs kept
  reading : Finite.PartialRenaming (args ++ context) (kept ++ context)
  back : (ty : Ty) → Var (kept ++ context) ty → Var (args ++ context) ty
  inverse : ∀ {ty : Ty} (boundVar : Var (args ++ context) ty) (image : Var (kept ++ context) ty),
    reading boundVar = some image → back ty image = boundVar
  envs : ∀ (values : Lookup) (env : Env base context) (argEnv : Env base (args ++ context)),
    refs.env? values env = some argEnv →
    kepts.env? values env = some (Renaming.eval base (asRenaming back) argEnv)

def Pruned.none : Pruned context Refs.nil where
  kept := []
  kepts := .nil
  reading := fun boundVar => some boundVar
  back := fun _ boundVar => boundVar
  inverse := fun _ _ held => (Option.some.inj held).symm
  envs := by
    intro values env argEnv held
    have same : some env = some argEnv := held
    cases same
    refine congrArg some (Env.ext base _ _ ?_)
    intro ty boundVar
    simp only [Renaming.eval, Var.get_tabulate, asRenaming]

def Pruned.keep {ty : Ty} {tys : Ctx} (row : Nat) {rest : Refs tys}
    (below : Pruned context rest) : Pruned context (Refs.cons (ty := ty) row rest) where
  kept := ty :: below.kept
  kepts := .cons row below.kepts
  reading := Finite.PartialRenaming.lift below.reading
  back := consRename .head fun ty inner => .tail (below.back ty inner)
  inverse := keep_inverse below.reading below.back below.inverse
  envs := by
    intro values env argEnv held
    simp only [Refs.env?, bind_some] at held ⊢
    obtain ⟨value, valueHeld, others, othersHeld, same⟩ := held
    cases same
    exact ⟨value, valueHeld, _, below.envs values env others othersHeld, rfl⟩

def Pruned.skip {ty : Ty} {tys : Ctx} (row : Nat) {rest : Refs tys}
    (below : Pruned context rest) : Pruned context (Refs.cons (ty := ty) row rest) where
  kept := below.kept
  kepts := below.kepts
  reading := skipHead below.reading
  back := fun ty inner => .tail (below.back ty inner)
  inverse := skip_inverse below.reading below.back below.inverse
  envs := by
    intro values env argEnv held
    simp only [Refs.env?, bind_some] at held
    obtain ⟨value, valueHeld, others, othersHeld, same⟩ := held
    cases same
    exact below.envs values env others othersHeld

/-- Keep the rows `used` marks, by their place in `refs`. -/
def pruneArgs (used : Nat → Bool) : {args : Ctx} → (refs : Refs args) → Nat → Pruned context refs
  | _, .nil, _ => .none
  | _, .cons row rest, place =>
      if used place then .keep row (pruneArgs used rest (place + 1))
      else .skip row (pruneArgs used rest (place + 1))

theorem pure_of_renameOption {source target : Ctx} {judgment : Judgment}
    (reading : Finite.PartialRenaming source target) (back : Renaming target source)
    (smaller : Phrase target judgment) (body : Phrase source judgment) (pure : Pure body)
    (inverse : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → back image = boundVar)
    (held : Finite.renameOption body reading = some smaller) : Pure smaller := by
  have same := Finite.rename_of_renameOption body reading back inverse held
  subst same
  exact (Phrase.admitted_rename smaller back).symm.trans pure

/-- A pure term over the rows it mentions and the context. -/
structure Leaf (context : Ctx) (ty : Ty) where
  args : Ctx
  refs : Refs args
  body : Val (args ++ context) ty
  pure : Pure body

def Leaf.row {ty : Ty} (leaf : Leaf context ty) (whole : ty.total = true) : Row context :=
  .leaf leaf.args leaf.refs ty leaf.body leaf.pure whole

/-- The leaf over `pruned`'s rows when the term mentions no other row. -/
def pruneWith {ty : Ty} (leaf : Leaf context ty) (pruned : Pruned context leaf.refs) :
    (result : Option (Val (pruned.kept ++ context) ty)) →
    Finite.renameOption leaf.body pruned.reading = result → Leaf context ty
  | some smaller, held =>
      ⟨pruned.kept, pruned.kepts, smaller,
        pure_of_renameOption pruned.reading (asRenaming pruned.back) smaller leaf.body leaf.pure
          pruned.inverse held⟩
  | none, _ => leaf

/-- The leaf over the rows its term mentions alone. -/
def prune {ty : Ty} (leaf : Leaf context ty) : Leaf context ty :=
  let seen := marks leaf.body 0 (Array.replicate leaf.args.length false)
  pruneWith leaf (pruneArgs (fun place => seen.getD place false) leaf.refs 0) _ rfl

noncomputable section

theorem eval_of_renameOption {source target : Ctx} {ty : Ty}
    (reading : Finite.PartialRenaming source target) (back : Renaming target source)
    (smaller : Val target ty) (body : Val source ty) (pure : Pure body)
    (inverse : ∀ {ty : Ty} (boundVar : Var source ty) (image : Var target ty),
      reading boundVar = some image → back image = boundVar)
    (held : Finite.renameOption body reading = some smaller) (smallPure : Pure smaller)
    (ρ : Env base source) :
    smaller.eval base smallPure (Renaming.eval base back ρ) = body.eval base pure ρ := by
  have same := Finite.rename_of_renameOption body reading back inverse held
  subst same
  exact (congrFun (Phrase.eval_rename base smaller back pure) ρ).symm

theorem pruneWith_value {ty : Ty} (leaf : Leaf context ty) (pruned : Pruned context leaf.refs)
    (values : Lookup) (env : Env base context) (argEnv : Env base (leaf.args ++ context))
    (held : leaf.refs.env? values env = some argEnv) :
    ∀ (result : Option (Val (pruned.kept ++ context) ty))
      (found : Finite.renameOption leaf.body pruned.reading = result),
      ∃ smallEnv, (pruneWith leaf pruned result found).refs.env? values env = some smallEnv ∧
        (pruneWith leaf pruned result found).body.eval base
          (pruneWith leaf pruned result found).pure smallEnv =
            leaf.body.eval base leaf.pure argEnv
  | some smaller, found =>
      ⟨_, pruned.envs values env argEnv held,
        eval_of_renameOption pruned.reading (asRenaming pruned.back) smaller leaf.body leaf.pure
          pruned.inverse found _ argEnv⟩
  | none, _ => ⟨argEnv, held, rfl⟩

/-- A pruned leaf is valued wherever the leaf is, at the same value. -/
theorem prune_value {ty : Ty} (leaf : Leaf context ty) (values : Lookup)
    (env : Env base context) (argEnv : Env base (leaf.args ++ context))
    (held : leaf.refs.env? values env = some argEnv) :
    ∃ smallEnv, (prune leaf).refs.env? values env = some smallEnv ∧
      (prune leaf).body.eval base (prune leaf).pure smallEnv =
        leaf.body.eval base leaf.pure argEnv :=
  pruneWith_value leaf _ values env argEnv held _ rfl

end

end Table

end RePPL.Ag.Elimination
