module

public import RePPL.Choir.Semantics.Value

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Semantics.Control

open RePPL.Ch RePPL.Ch.Syntax.Type.Fold RePPL.Ch.Syntax.Type
open Probability.Discrete

/-- Where a draw's grade boundary is: the operations before the first
`church.ret`, that operation, and the operations after it. -/
def splitRet : List Dialect.Op → Option (List Dialect.Op × Dialect.Op × List Dialect.Op)
  | [] => none
  | op :: rest =>
      match op.mnemonic with
      | .ret => some ([], op, rest)
      | _ =>
          match splitRet rest with
          | none => none
          | some (before, terminator, after) => some (op :: before, terminator, after)

theorem splitRet_reconstruct :
    (operations before : List Dialect.Op) →
      (terminator : Dialect.Op) →
      (after : List Dialect.Op) →
      splitRet operations = some (before, terminator, after) →
      operations = before ++ terminator :: after ∧ terminator.mnemonic = .ret
  | [], _, _, _, found => by cases found
  | head :: rest, before, terminator, after, found => by
      unfold splitRet at found
      split at found
      · rename_i returned
        cases found
        exact ⟨rfl, returned⟩
      · cases separated : splitRet rest with
        | none => rw [separated] at found; cases found
        | some parts =>
            obtain ⟨prefixOps, lastOp, tailOps⟩ := parts
            rw [separated] at found
            obtain ⟨equal, named⟩ := splitRet_reconstruct rest prefixOps lastOp tailOps separated
            cases found
            exact ⟨congrArg (List.cons head) equal, named⟩

structure UniformCut where
  split : List Dialect.Op → Option (List Dialect.Op × Dialect.Op × List Dialect.Op)
  reconstruct : ∀ operations before terminator after,
    split operations = some (before, terminator, after) →
      operations = before ++ terminator :: after ∧ terminator.mnemonic = .ret

namespace UniformCut

abbrev first : UniformCut := ⟨splitRet, splitRet_reconstruct⟩

def quiet (operation : Dialect.Op) : Bool :=
  operation.mnemonic.effect.quiet

def throughValues : UniformCut where
  split operations := do
    let (after, endOp, before) ← splitRet (operations.takeWhile quiet).reverse
    return (before.reverse, endOp, after.reverse ++ operations.dropWhile quiet)
  reconstruct operations before terminator after found := by
    obtain ⟨⟨later, returned, earlier⟩, separated, same⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨parts, named⟩ := splitRet_reconstruct _ _ _ _ separated
    cases Option.some.inj same
    refine ⟨?_, named⟩
    have front := congrArg List.reverse parts
    simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] at front
    have both := List.takeWhile_append_dropWhile (p := quiet) (l := operations)
    simpa only [front, List.append_assoc, List.cons_append] using both.symm

theorem sizes (cut : UniformCut) (operations : List Dialect.Op)
    {before : List Dialect.Op} {terminator : Dialect.Op} {after : List Dialect.Op}
    (found : cut.split operations = some (before, terminator, after)) :
    Dialect.Op.sizes after < Dialect.Op.sizes operations := by
  rw [(cut.reconstruct _ _ _ _ found).1]
  clear found
  induction before with
  | nil =>
      have positive := Dialect.Op.size_positive terminator
      simp only [List.nil_append, Dialect.Op.sizes_cons]
      omega
  | cons op rest smaller =>
      simp only [List.cons_append, Dialect.Op.sizes_cons]
      omega

end UniformCut

theorem splitRet_sizes (ops : List Dialect.Op) {before : List Dialect.Op} {terminator : Dialect.Op}
    {after : List Dialect.Op} (found : splitRet ops = some (before, terminator, after)) :
    Dialect.Op.sizes after < Dialect.Op.sizes ops :=
  UniformCut.first.sizes ops found

/-! ### The bounded state walk

A `church.state_loop` starts from its explicit initial operand. Its region
receives the current state; a left outcome supplies the next state and a right
outcome supplies the answer. `Finite.Table.stateWithin?` keeps the successful
mass through at most the operation's bound, including missing mass in a nested
step table. Unit-state retries use this same operation and walk.
-/

/-- The state-loop budget: its one attribute. -/
def boundOf : List (String × Dialect.Attr) → Option Nat
  | [("bound", .int value)] => if 0 ≤ value then some value.toNat else none
  | _ => none

/-! ### The categorical draw

`church.categorical` has a finite measure, so unlike the uniform it extends the
store with a value at every lane of its law, as `church.vmap` does at every
table. Its law is the term evaluator's, `Finite.categoricalTable?`, which is
`laneDraw` over the term carrier: lane `i` at weight `w_i / W` at a total `W`
decided positive, every lane at `1 / count` at a total decided zero, and no law
at a total whose sign the terms do not decide. -/

/-- A state loop whose attributes carry a bound runs within that many
attempts. -/
theorem loops_of_boundOf {attributes : List (String × Dialect.Attr)} {count : Nat}
    (found : boundOf attributes = some count) :
    Dialect.Loops.of attributes = some (.within count) := by
  unfold boundOf at found
  unfold Dialect.Loops.of
  split at found
  · split at found
    · cases found
      simp_all
    · cases found
  · cases found

/-- A forward fold of a measure-valued step over a list: the step at the
first element from `state`, then the rest from each state it reaches. This is
the law of a `church.data_chain` over a list, the ordered kernel of the step. -/
@[runtime_only] def iterateTable? {element state : Type}
    (step : element → state → Option (Exact.Table state)) :
    List element → state → Option (Exact.Table state)
  | [], current => some (Exact.Table.dirac current)
  | head :: tail, current =>
      (step head current).bind fun table =>
        Exact.Table.Bind.bindTable? table (iterateTable? step tail)

/-! ### The measure layer

A code operation is measure valued. `church.ret` is the identity on values at a
grade boundary and stays in the deterministic layer; `church.case` selects a
region; `church.categorical` binds `Finite.categoricalTable?` at its weights;
`church.vmap` is the independent product of its region over the shape, in the
same `Shape.product` fold the finite output graph uses; and
`church.uniform` integrates the tree its grade boundary closes; and
`church.state_loop` is `Finite.Table.stateWithin?` of its region from its operand; and
`church.fail` is the empty table, so a run that reaches it keeps no row and the
native call refuses with domain there. Sequencing is the block itself, which is
why the mirror has no `bind` operation and this layer has no clause for one. -/

inductive RunResult where
  | uniform
  | categorical (count : Nat)
  | vmap (shape : Shape) (element : Ty)
  | other

def runResultAlgebra :
    TyFold.Lazy.Algebra (fun _ => RunResult) (fun _ => Unit) (fun _ => Unit) where
  unit := .other
  bool := .other
  atom := .other
  nat := .other
  real := fun domain => if domain == .unitInterval then .uniform else .other
  index := fun shape =>
    match shape with
    | [count] => .categorical count
    | _ => .other
  product := fun _ _ _ _ => .other
  sum := fun _ _ _ _ => .other
  arrow := fun _ _ _ _ => .other
  tensor := fun shape element _ => .vmap shape element
  thunk := fun _ _ _ => .other
  data := fun _ _ _ _ => .other
  fieldsNil := ()
  fieldsCons := fun _ _ _ _ => ()
  listNil := ()
  listCons := fun _ _ _ _ => ()

def runResult (ty : Ty) : RunResult := TyFold.Lazy.walk runResultAlgebra ty

end RePPL.Choir.Semantics.Control
