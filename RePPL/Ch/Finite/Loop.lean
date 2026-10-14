import RePPL.Ch.Finite.Recur
import RePPL.Ch.HigherOrder.Fold.Code
import Trust.Claim

/-! # Tables through a fold

`table?` gives no table at `force`, so it refuses every `foldM`: the fold runs
its step under a binder for the rest of the fold, a thunk, and a thunk denotes
`Empty` in the finite base. `loopTable?` walks a program's spine as `table?`
does, and at a fold over a list it evaluates, it tables one element at a time:

- a phrase the walker's partial renaming erases, and `table?` tables, is that
  table;
- a bind composes its source and continuation through `bindTable?`, a case
  split takes the branch its scrutinee selects, and `lift` and `normalize`
  read their body;
- a fold starts from its state's Dirac table and binds each element's step in
  turn. The step is walked with the fold's rest binder erased, so it is tabled
  at an environment that exists, and a fold in the step is walked the same
  way. The end of the list binds the fold's last code.

Between elements the table is compacted when the state's type has a decided
equality (`sameAt?`): a row whose weight is the rational zero is dropped and
rows with equal states are merged, their weights summed. A fold refuses when
the compacted state table after one of its elements has more rows than the
walker's cap, `maxRows` unless given. The cap is checked only there: it does
not bound allocation, work, the table a step builds before compaction, or the
table the fold returns. The walk is bounded by its fuel, the depth of folds and
spine it may enter.

`RePPL.Ch.Finite.Sound.Loop` proves the table represents the program's law.
The walker does not enter `superpose`, `vmap` or `recur`, and `derive` does not
read it.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite

/-- The default cap: the most rows a fold's compacted state table may hold
after an element. -/
def maxRows : Nat := 1048576

/-- The depth of spine and folds `loopTable?` enters. -/
def loopFuel : Nat := 256

/-- A decided equality on a type's finite carrier, where it has one. -/
def sameAt? : (ty : Ty) → Option (DecidableEq (ty.denote base))
  | .unit => some (inferInstanceAs (DecidableEq Unit))
  | .bool => some (inferInstanceAs (DecidableEq Bool))
  | .atom => some (inferInstanceAs (DecidableEq String))
  | .nat => some (inferInstanceAs (DecidableEq Nat))
  | .real => some (inferInstanceAs (DecidableEq Term))
  | .nnreal => some (inferInstanceAs (DecidableEq NNTerm))
  | .positive => some (inferInstanceAs (DecidableEq PosTerm))
  | .unitInterval => some (inferInstanceAs (DecidableEq UnitTerm))
  | .index shape => some (inferInstanceAs (DecidableEq (Shape.Index shape)))
  | .product left right => (sameAt? left).bind fun first =>
      (sameAt? right).bind fun second => some (@instDecidableEqProd _ _ first second)
  | .sum left right => (sameAt? left).bind fun first =>
      (sameAt? right).bind fun second => some (@instDecidableEqSum _ _ first second)
  | .list element => (sameAt? element).bind fun inner => some (@instDecidableEqList _ inner)
  | _ => none

/-- Compact a table whose carrier has a decided equality. -/
def compactAt (ty : Ty) (table : Table (ty.denote base)) : Table (ty.denote base) :=
  match sameAt? ty with
  | some same => @Table.compact _ same table
  | none => table

/-- Bind each element's step in turn, compacting after each. A compacted
table with more than `cap` rows refuses. -/
def foldRows {state element : Type} (cap : Nat) (compactRows : Table state → Table state)
    (step : element → state → Option (Table state)) : List element → Table state →
      Option (Table state)
  | [], table => some table
  | value :: rest, table => (bindTable? table (step value)).bind fun next =>
      let next := compactRows next
      if next.weights.length ≤ cap then foldRows cap compactRows step rest next else none

/-- The erasure inside a fold's element: the state and element stay, the rest
binder goes. -/
def restDrop {current context : Ctx} {element state rest : Ty}
    (drop : PartialRenaming current context) :
    PartialRenaming (state :: rest :: element :: current) (state :: element :: context)
  | _, .head => some .head
  | _, .tail .head => none
  | _, .tail (.tail .head) => some (.tail .head)
  | _, .tail (.tail (.tail boundVar)) => (fun found => .tail (.tail found)) <$> drop boundVar

/-- A fold read off its code: `start` folded over `values` by `step`, then
`last` at the final state. `HigherOrder.foldM` is one at `last := return`. -/
structure FoldView (current : Ctx) (grade : Grade) (result : Ty) where
  element : Ty
  state : Ty
  step : Code (state :: .arrow state (.thunk grade result) :: element :: current) grade state
  last : Code (state :: current) grade result
  values : Val current (.list element)
  start : Val current state

namespace FoldView

variable {current : Ctx} {grade : Grade} {result : Ty} (view : FoldView current grade result)

/-- After an element's step, the rest of the fold from the state it leaves. -/
def next : Code (view.state :: view.state :: .arrow view.state (.thunk grade result) ::
    view.element :: current) grade result :=
  .force (.app (.var (.tail (.tail .head))) (.var .head))

/-- One element: the step, then the rest. -/
def cons : Val current (.arrow view.element (.arrow (.arrow view.state (.thunk grade result))
    (.arrow view.state (.thunk grade result)))) :=
  .lam (.lam (.lam (.thunk (HigherOrder.Fold.seq view.step view.next))))

/-- The end of the list: the last code. -/
def done : Val current (.arrow view.state (.thunk grade result)) := .lam (.thunk view.last)

/-- The code a fold view reads. -/
def phrase : Code current grade result :=
  .force (.app (.listFold view.cons view.done view.values) view.start)

end FoldView

/-- The fold a code is, when it is one. -/
def foldView? : {current : Ctx} → {grade : Grade} → {result : Ty} →
    (phrase : Code current grade result) →
      Option {view : FoldView current grade result // view.phrase = phrase}
  | _, _, _, .force (.app (.listFold (.lam (.lam (.lam (.thunk
      (.bind (first := first) (left := left) (right := right) step next))))) (.lam (.thunk last)) values) start) =>
      match first, left, right, step, next, last with
      | _, .prob, .prob, step, .force (.app (.var (.tail (.tail .head))) (.var .head)), last =>
          some ⟨⟨_, _, step, last, values, start⟩, rfl⟩
      | _, .sfin, .sfin, step, .force (.app (.var (.tail (.tail .head))) (.var .head)), last =>
          some ⟨⟨_, _, step, last, values, start⟩, rfl⟩
      | _, _, _, _, _, _ => none
  | _, _, _, _ => none

/-- A walker of codes: the table of a code under an erasure. -/
abbrev Walker : Type :=
  {context current : Ctx} → {grade : Grade} → {ty : Ty} →
    PartialRenaming current context → Code current grade ty → Env base context →
      Option (Table (ty.denote base))

/-- The table of a fold: the start's Dirac table, each element's step bound in
turn and compacted, then the last code, each walked by `walk`. -/
def foldTable? (cap : Nat) (walk : Walker) {context current : Ctx} {grade : Grade} {result : Ty}
    (drop : PartialRenaming current context) (view : FoldView current grade result)
    (environment : Env base context) : Option (Table (result.denote base)) :=
  (renameOption view.values drop).bind fun values =>
    (renameOption view.start drop).bind fun start =>
      if readable : Pure values ∧ Pure start then
        if accepts values readable.1 environment && accepts start readable.2 environment then
          (foldRows cap (compactAt view.state)
            (fun value state => walk (restDrop drop) view.step (state, value, environment))
            (values.eval base readable.1 environment)
            (Table.dirac (start.eval base readable.2 environment))).bind fun table =>
              bindTable? table fun state => walk drop.lift view.last (state, environment)
        else none
      else none

/-- The table `table?` gives a code once `drop` erases it. -/
def leafTable? {context current : Ctx} {grade : Grade} {ty : Ty}
    (drop : PartialRenaming current context) (phrase : Code current grade ty)
    (environment : Env base context) : Option (Table (ty.denote base)) :=
  (renameOption phrase drop).bind fun closed => (table? closed environment : Option _)

/-- The table of a code through its folds, with `drop` erasing the rest binders
of the folds it is inside. Where `table?` tables the erased code, that is the
table. -/
def walkTable? (cap : Nat) : Nat → {context current : Ctx} → {grade : Grade} → {ty : Ty} →
    PartialRenaming current context → Code current grade ty → Env base context →
      Option (Table (ty.denote base))
  | fuel + 1, _, _, _, _, drop, phrase@(.bind source continuation), environment =>
      (leafTable? drop phrase environment).or
        ((walkTable? cap fuel drop source environment).bind fun sourceTable =>
          bindTable? sourceTable fun value =>
            walkTable? cap fuel drop.lift continuation (value, environment))
  | fuel + 1, _, _, _, _, drop, phrase@(.lift body), environment =>
      (leafTable? drop phrase environment).or (walkTable? cap fuel drop body environment)
  | fuel + 1, _, _, _, _, drop, phrase@(.normalize body), environment =>
      (leafTable? drop phrase environment).or
        ((walkTable? cap fuel drop body environment).bind Table.normalize?)
  | fuel + 1, _, _, _, _, drop, phrase@(.sumCases scrutinee first second), environment =>
      (leafTable? drop phrase environment).or
        ((renameOption scrutinee drop).bind fun erased =>
          if readable : Pure erased then
            if accepts erased readable environment then
              match erased.eval base readable environment with
              | .inl value => walkTable? cap fuel drop.lift first (value, environment)
              | .inr value => walkTable? cap fuel drop.lift second (value, environment)
            else none
          else none)
  | fuel + 1, _, _, _, _, drop, phrase@(.force _), environment =>
      (leafTable? drop phrase environment).or ((foldView? phrase).bind fun view =>
        foldTable? cap (walkTable? cap fuel) drop view.1 environment)
  | _, _, _, _, _, drop, phrase, environment => leafTable? drop phrase environment
termination_by structural fuel => fuel

/-- The table of a code through its folds, at `loopFuel` and at `cap`. -/
def loopTable? {context : Ctx} {grade : Grade} {ty : Ty} (phrase : Code context grade ty)
    (environment : Env base context) (cap : Nat := maxRows) : Option (Table (ty.denote base)) :=
  walkTable? cap loopFuel (fun boundVar => some boundVar) phrase environment

end RePPL.Ch.Finite
