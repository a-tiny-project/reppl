module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Lower
meta import Trust.Claim

@[expose] public section

/-! Module well-formedness, and that `emitUnchecked` produces it.

A `church` module is an arbitrary tree of operands, and an operand is a de
Bruijn level. Nothing in `RePPL/Choir/Dialect.lean` stops a module from naming
a level no operation ever defined. Such a module has no meaning -- every store
lookup in `RePPL/Choir/Semantics.lean` misses and the semantics answers `none`
-- so the semantics does not need this predicate to be total. The lowering does
need it, because "the bytes decode" and "the operands resolve" are different
claims and only the second one is about the program.

Well-formedness here is the scope discipline and nothing else: every operand
names a level an earlier operation defined, and an operation spends exactly the
levels `Op.levels` says it spends. Types are not checked. The reason is that
the type discipline is already carried by the source: `emitUnchecked` is a recursion over
an intrinsically typed `Phrase`, so a lowered operation's operands have the
types its result type implies by construction, and the semantics reads every
operand back at the type it expects anyway.
-/

set_option autoImplicit false

namespace RePPL.Choir.Lower.Wellformed

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

variable {budget : Dialect.Loops}

/-! ### The predicate

`defined` counts the levels already defined where the operation appears, which
is the operation's own level. An operand must be strictly below it. An
operation's regions start one level later, because Choir gives an operation its
own value id before it enters them. -/

mutual

/-- Every operand of this operation names an earlier level, and so does every
operand inside its regions. -/
def _root_.RePPL.Choir.Dialect.Op.scoped : Nat → Dialect.Op → Bool
  | defined, .mk _ operands _ _ regions =>
      operands.all (fun operand => decide (operand < defined)) &&
        Dialect.Region.scopedOf (defined + 1) regions

/-- A region's block argument takes its first level and its body follows, and
the level it yields is one its body defined. -/
def _root_.RePPL.Choir.Dialect.Region.scoped : Nat → Dialect.Region → Bool
  | defined, .mk argument body result =>
      Dialect.Op.scopedOf (defined + (if argument.isSome then 1 else 0)) body &&
        decide (result < defined + (if argument.isSome then 1 else 0) + Dialect.Op.levelsOf body)

def _root_.RePPL.Choir.Dialect.Op.scopedOf : Nat → List Dialect.Op → Bool
  | _, [] => true
  | defined, op :: rest =>
      Dialect.Op.scoped defined op && Dialect.Op.scopedOf (defined + op.levels) rest

def _root_.RePPL.Choir.Dialect.Region.scopedOf : Nat → List Dialect.Region → Bool
  | _, [] => true
  | defined, region :: rest =>
      Dialect.Region.scoped defined region && Dialect.Region.scopedOf (defined + region.levels) rest

end

/-- A module is well formed when its entry region is scoped from level one.
Level zero is the `church.program` operation the writer wraps the entry region
in, and Choir gives that operation its value id before it enters the region. An
open program's entry takes one block argument, which spends level one. -/
def _root_.RePPL.Choir.Dialect.Module.scoped (module : Dialect.Module) : Bool :=
  Dialect.Region.scoped 1 module.entry

/-! ### Concatenation

`emitUnchecked` builds an operation list by appending the lists its subphrases emit, so
both `Op.levelsOf` and `Op.scopedOf` have to see through an append. -/

theorem _root_.RePPL.Choir.Dialect.Op.levelsOf_append :
    (left right : List Dialect.Op) →
      Dialect.Op.levelsOf (left ++ right) = Dialect.Op.levelsOf left + Dialect.Op.levelsOf right
  | [], right => by simp [Dialect.Op.levelsOf]
  | op :: rest, right => by
      simp only [List.cons_append, Dialect.Op.levelsOf, Dialect.Op.levelsOf_append rest right]
      omega

theorem _root_.RePPL.Choir.Dialect.Op.scopedOf_append :
    (left right : List Dialect.Op) →
      (defined : Nat) →
      Dialect.Op.scopedOf defined (left ++ right) =
        (Dialect.Op.scopedOf defined left &&
          Dialect.Op.scopedOf (defined + Dialect.Op.levelsOf left) right)
  | [], right, defined => by simp [Dialect.Op.scopedOf, Dialect.Op.levelsOf]
  | op :: rest, right, defined => by
      simp only [List.cons_append, Dialect.Op.scopedOf, Dialect.Op.levelsOf,
        Dialect.Op.scopedOf_append rest right (defined + op.levels), Bool.and_assoc,
        show defined + op.levels + Dialect.Op.levelsOf rest = defined + (op.levels + Dialect.Op.levelsOf rest) from
          Nat.add_assoc _ _ _]

/-! ### What `emitUnchecked` produces

The statement has three parts, and all three are needed to carry the induction.
The operations are scoped at the counter they were emitted from; the counter
advances by exactly the levels those operations spend, which is the second half
of the issue's well-formedness; and the level `emitUnchecked` hands back is below the
counter it hands back, which is what lets the next operation name it.

`admitted` is a hypothesis because the eight refused constructors emit nothing
and hand back the counter unchanged, so the third part is false of them. That
is not a gap: `lower` refuses them, and `lower_not_lowerable` says so. -/

/-- The level or levels a judgment's lowering hands back are below a bound. A
value and a computation hand back one level; an argument tuple hands back one
per argument. -/
def Bounded : (judgment : Judgment) → Lowered judgment → Nat → Prop
  | .val _, level, bound => Nat.lt level bound
  | .code _ _, level, bound => Nat.lt level bound
  | .args _, levels, bound => List.all levels (fun level => decide (level < bound)) = true

/-- A de Bruijn variable's position is inside its context. -/
theorem varIndex_lt :
    {context : Ctx} →
      {ty : Ty} →
      (bound : Var context ty) →
      Fragment.varIndex bound < context.length
  | _, _, .head => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, .tail outer => Nat.succ_lt_succ (varIndex_lt outer)

theorem scopedOf_singleton (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (defined : Nat)
    (inScope : ∀ operand ∈ operands, operand < defined) :
    Dialect.Op.scopedOf defined [.mk mnemonic operands result attributes []] = true := by
  simp only [Dialect.Op.scopedOf, Dialect.Op.scoped, Dialect.Region.scopedOf, Bool.and_true,
    List.all_eq_true, decide_eq_true_eq]
  exact inScope

theorem levelsOf_singleton (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) :
    Dialect.Op.levelsOf [.mk mnemonic operands result attributes []] = 1 :=
  rfl

/-- What one phrase's lowering establishes at one scope and counter. -/
def Emitted [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat) : Prop :=
  Dialect.Op.scopedOf next (emitUnchecked budget phrase scope next).2.1 = true ∧
    (emitUnchecked budget phrase scope next).2.2 =
      next + Dialect.Op.levelsOf (emitUnchecked budget phrase scope next).2.1 ∧
    Bounded judgment (emitUnchecked budget phrase scope next).1
      (emitUnchecked budget phrase scope next).2.2

theorem Emitted.growth [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} {scope : List Nat} {next : Nat}
    (emitted : Emitted budget phrase scope next) :
    next ≤ (emitUnchecked budget phrase scope next).2.2 := by
  rw [emitted.2.1]
  omega

/-! ### The shapes `emitUnchecked` builds

`emitUnchecked` assembles an operation list in a handful of shapes: a literal, a run of
subphrases followed by one operation naming their levels, one operation holding
a region, and the two shapes that mix them. Each shape is proved well formed
once here, so the induction below is one application per constructor rather
than one append argument per constructor. -/

/-- What one emitted run establishes: its operations are scoped where it
started, its counter advanced by exactly what they spend, and the level it
hands back is below that counter. -/
def Shaped (ops : List Dialect.Op) (level next final : Nat) : Prop :=
  Dialect.Op.scopedOf next ops = true ∧ final = next + Dialect.Op.levelsOf ops ∧ level < final

theorem scopedOf_binder (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (argument : Ty) (bodyOps : List Dialect.Op)
    (bodyResult defined : Nat) (operandsInScope : ∀ operand ∈ operands, operand < defined)
    (bodyInScope : Dialect.Op.scopedOf (defined + 2) bodyOps = true)
    (bodyBound : bodyResult < defined + 2 + Dialect.Op.levelsOf bodyOps) :
    Dialect.Op.scopedOf defined
        [.mk mnemonic operands result attributes [.mk (some argument) bodyOps bodyResult]] =
      true := by
  simp only [Dialect.Op.scopedOf, Dialect.Op.scoped, Dialect.Region.scopedOf, Dialect.Region.scoped,
    Bool.and_eq_true, List.all_eq_true, Option.isSome_some, decide_eq_true_eq, and_true, ite_true]
  exact ⟨operandsInScope, bodyInScope, by omega⟩

theorem scopedOf_case (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (left right : Ty)
    (leftOps rightOps : List Dialect.Op)
    (scrutineeLevel leftResult rightResult defined afterLeft : Nat)
    (scrutineeBound : scrutineeLevel < defined)
    (leftInScope : Dialect.Op.scopedOf (defined + 2) leftOps = true)
    (leftCount : afterLeft = defined + 2 + Dialect.Op.levelsOf leftOps)
    (leftBound : leftResult < afterLeft)
    (rightInScope : Dialect.Op.scopedOf (afterLeft + 1) rightOps = true)
    (rightBound : rightResult < afterLeft + 1 + Dialect.Op.levelsOf rightOps) :
    Dialect.Op.scopedOf defined
        [.mk mnemonic [scrutineeLevel] result attributes
            [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]] =
      true := by
  simp only [Dialect.Op.scopedOf, Dialect.Op.scoped, Dialect.Region.scopedOf, Dialect.Region.scoped,
    Dialect.Region.levels, Bool.and_eq_true, List.all_cons, List.all_nil, Option.isSome_some,
    decide_eq_true_eq, and_true, ite_true]
  refine ⟨scrutineeBound, ⟨leftInScope, by omega⟩, ?_, ?_⟩
  · rw [show defined + 1 + (1 + Dialect.Op.levelsOf leftOps) + 1 = afterLeft + 1 by omega]
    exact rightInScope
  · omega

theorem levelsOf_binder (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (argument : Ty) (bodyOps : List Dialect.Op)
    (bodyResult : Nat) :
    Dialect.Op.levelsOf
        [.mk mnemonic operands result attributes [.mk (some argument) bodyOps bodyResult]] =
      2 + Dialect.Op.levelsOf bodyOps := by
  simp only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf, Dialect.Region.levels,
    Option.isSome_some, ite_true]
  omega

theorem levelsOf_case (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (left right : Ty)
    (leftOps rightOps : List Dialect.Op) (leftResult rightResult : Nat) :
    Dialect.Op.levelsOf
        [.mk mnemonic operands result attributes
            [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]] =
      3 + Dialect.Op.levelsOf leftOps + Dialect.Op.levelsOf rightOps := by
  simp only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf, Dialect.Region.levels,
    Option.isSome_some, ite_true]
  omega

theorem shaped_literal (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (next : Nat) :
    Shaped [.mk mnemonic [] result attributes []] next next (next + 1) :=
  ⟨scopedOf_singleton _ _ _ _ _ (by simp), by rw [levelsOf_singleton], by omega⟩

/-- A natural reads nothing and spends one level. -/
theorem naturalOp_levels (value : Nat) : (naturalOp value).levels = 1 := by
  simp only [naturalOp, Dialect.Op.levels, Dialect.Region.levelsOf, Nat.add_zero]

theorem naturalOp_scoped (value defined : Nat) :
    Dialect.Op.scoped defined (naturalOp value) = true := by
  simp only [naturalOp, Dialect.Op.scoped, Dialect.Region.scopedOf, List.all_nil, Bool.and_self]

/-- The naturals of an index literal read nothing and spend one level each. -/
theorem naturals_scoped (values : List Nat) :
    ∀ defined,
      Dialect.Op.scopedOf defined (values.map naturalOp) = true ∧
        Dialect.Op.levelsOf (values.map naturalOp) = values.length := by
  induction values with
  | nil =>
      intro defined
      simp only [List.map_nil, Dialect.Op.scopedOf, Dialect.Op.levelsOf, List.length_nil, and_self]
  | cons value rest induction =>
      intro defined
      obtain ⟨restScoped, restLevels⟩ := induction (defined + 1)
      simp only [List.map_cons, Dialect.Op.scopedOf, Dialect.Op.levelsOf, naturalOp_scoped,
        naturalOp_levels, Bool.true_and, List.length_cons]
      exact ⟨restScoped, by rw [restLevels]; omega⟩

/-- An index literal: one natural per axis, then the `index` reading them. -/
theorem shaped_index (shape : Shape) (value : Shape.Index shape) (next : Nat) :
    Shaped
      ((indexCoordinates shape value).map naturalOp ++
        [.mk .index (List.range' next shape.length) (.index shape) [] []])
      (next + shape.length) next (next + shape.length + 1) := by
  obtain ⟨inScope, levels⟩ := naturals_scoped (indexCoordinates shape value) next
  rw [indexCoordinates_length] at levels
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨inScope, ?_⟩
    rw [levels]
    refine scopedOf_singleton _ _ _ _ _ fun operand member => ?_
    rw [List.mem_range'_1] at member
    omega
  · simp only [Dialect.Op.levelsOf_append, levelsOf_singleton, levels]
    omega

theorem shaped_one (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (ops : List Dialect.Op) (level next middle : Nat)
    (opsInScope : Dialect.Op.scopedOf next ops = true)
    (count : middle = next + Dialect.Op.levelsOf ops) (bound : level < middle) :
    Shaped (ops ++ [.mk mnemonic [level] result attributes []]) middle next (middle + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨opsInScope, ?_⟩
    rw [← count]
    exact scopedOf_singleton _ _ _ _ _ (by simp; omega)
  · simp only [Dialect.Op.levelsOf_append, levelsOf_singleton]
    omega

theorem shaped_two (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (leftOps rightOps : List Dialect.Op)
    (leftLevel rightLevel next middle final : Nat)
    (leftInScope : Dialect.Op.scopedOf next leftOps = true)
    (leftCount : middle = next + Dialect.Op.levelsOf leftOps) (leftBound : leftLevel < middle)
    (rightInScope : Dialect.Op.scopedOf middle rightOps = true)
    (rightCount : final = middle + Dialect.Op.levelsOf rightOps) (rightBound : rightLevel < final) :
    Shaped (leftOps ++ rightOps ++ [.mk mnemonic [leftLevel, rightLevel] result attributes []])
      final next (final + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Dialect.Op.levelsOf_append, Bool.and_eq_true]
    refine ⟨⟨leftInScope, ?_⟩, ?_⟩
    · rw [← leftCount]
      exact rightInScope
    · rw [show next + (Dialect.Op.levelsOf leftOps + Dialect.Op.levelsOf rightOps) = final by omega]
      refine scopedOf_singleton _ _ _ _ _ ?_
      intro operand member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · omega
      · omega
  · simp only [Dialect.Op.levelsOf_append, levelsOf_singleton]
    omega

theorem shaped_three (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (firstOps secondOps thirdOps : List Dialect.Op)
    (firstLevel secondLevel thirdLevel next afterFirst afterSecond final : Nat)
    (firstInScope : Dialect.Op.scopedOf next firstOps = true)
    (firstCount : afterFirst = next + Dialect.Op.levelsOf firstOps)
    (firstBound : firstLevel < afterFirst)
    (secondInScope : Dialect.Op.scopedOf afterFirst secondOps = true)
    (secondCount : afterSecond = afterFirst + Dialect.Op.levelsOf secondOps)
    (secondBound : secondLevel < afterSecond)
    (thirdInScope : Dialect.Op.scopedOf afterSecond thirdOps = true)
    (thirdCount : final = afterSecond + Dialect.Op.levelsOf thirdOps)
    (thirdBound : thirdLevel < final) :
    Shaped
      (firstOps ++
        secondOps ++
        thirdOps ++
        [.mk mnemonic [firstLevel, secondLevel, thirdLevel] result attributes []])
      final next (final + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Dialect.Op.levelsOf_append, Bool.and_eq_true]
    refine ⟨⟨⟨firstInScope, ?_⟩, ?_⟩, ?_⟩
    · rw [← firstCount]
      exact secondInScope
    · rw [show next + (Dialect.Op.levelsOf firstOps + Dialect.Op.levelsOf secondOps) =
          afterSecond by omega]
      exact thirdInScope
    · rw [show next +
            (Dialect.Op.levelsOf firstOps +
              Dialect.Op.levelsOf secondOps +
              Dialect.Op.levelsOf thirdOps) = final by omega]
      refine scopedOf_singleton _ _ _ _ _ ?_
      intro operand member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · omega
      · omega
      · omega
  · simp only [Dialect.Op.levelsOf_append, levelsOf_singleton]
    omega

/-- The shape a primitive application builds: an argument tuple, then one
operation naming every argument's level. -/
theorem shaped_arguments (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (ops : List Dialect.Op) (levels : List Nat)
    (next middle : Nat) (opsInScope : Dialect.Op.scopedOf next ops = true)
    (count : middle = next + Dialect.Op.levelsOf ops) (bound : ∀ level ∈ levels, level < middle) :
    Shaped (ops ++ [.mk mnemonic levels result attributes []]) middle next (middle + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨opsInScope, ?_⟩
    rw [← count]
    exact scopedOf_singleton _ _ _ _ _ bound
  · simp only [Dialect.Op.levelsOf_append, levelsOf_singleton]
    omega

/-- The shape an abstraction builds: one operation whose single region binds
the block argument at the level after the operation's own. -/
theorem shaped_binder (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (argument : Ty) (bodyOps : List Dialect.Op)
    (bodyResult next final : Nat) (bodyInScope : Dialect.Op.scopedOf (next + 2) bodyOps = true)
    (bodyCount : final = next + 2 + Dialect.Op.levelsOf bodyOps) (bodyBound : bodyResult < final) :
    Shaped [.mk mnemonic [] result attributes [.mk (some argument) bodyOps bodyResult]] next next
      final := by
  refine ⟨scopedOf_binder _ _ _ _ _ _ _ _ (by simp) bodyInScope (by omega), ?_, by omega⟩
  rw [levelsOf_binder]
  omega

/-- The shape vectorization builds: the values, then one operation naming their
level and holding one region. -/
theorem shaped_mapped (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (argument : Ty) (valueOps bodyOps : List Dialect.Op)
    (valueLevel bodyResult next self final : Nat)
    (valuesInScope : Dialect.Op.scopedOf next valueOps = true)
    (valueCount : self = next + Dialect.Op.levelsOf valueOps) (valueBound : valueLevel < self)
    (bodyInScope : Dialect.Op.scopedOf (self + 2) bodyOps = true)
    (bodyCount : final = self + 2 + Dialect.Op.levelsOf bodyOps) (bodyBound : bodyResult < final) :
    Shaped
      (valueOps ++
        [.mk mnemonic [valueLevel] result attributes [.mk (some argument) bodyOps bodyResult]])
      self next final := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨valuesInScope, ?_⟩
    rw [← valueCount]
    refine scopedOf_binder _ _ _ _ _ _ _ _ ?_ bodyInScope (by omega)
    intro operand member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    omega
  · simp only [Dialect.Op.levelsOf_append, levelsOf_binder]
    omega

/-- A `foldM`'s region opens on the pair of the element and the state:
it projects both, then runs the step. -/
theorem scopedOf_projected (element state : Ty) (stepOps : List Dialect.Op) (argument defined : Nat)
    (argumentBound : argument < defined)
    (stepInScope : Dialect.Op.scopedOf (defined + 2) stepOps = true) :
    Dialect.Op.scopedOf defined
        (.mk .first [argument] element [] [] :: .mk .second [argument] state [] [] :: stepOps) =
      true := by
  show (Dialect.Op.scoped defined (.mk .first [argument] element [] []) &&
      (Dialect.Op.scoped (defined + 1) (.mk .second [argument] state [] []) &&
        Dialect.Op.scopedOf (defined + 2) stepOps)) = true
  simp only [Dialect.Op.scoped, Dialect.Region.scopedOf, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_true_eq, stepInScope, Bool.and_eq_true]
  omega

/-- The shape a `foldM` builds: the initial code, the list where one is held, a
unit capture, then one chain naming them and holding the cons region, which
projects the element and the state from the capture's pair. -/
theorem shaped_chain (mnemonic : Dialect.Mnemonic) (operands : List Nat) (result element state : Ty)
    (initialOps rowsOps stepOps : List Dialect.Op) (stepResult next middle self final : Nat)
    (operandsBound : ∀ operand ∈ operands, operand < self + 1)
    (initialInScope : Dialect.Op.scopedOf next initialOps = true)
    (initialCount : middle = next + Dialect.Op.levelsOf initialOps)
    (rowsInScope : Dialect.Op.scopedOf middle rowsOps = true)
    (rowsCount : self = middle + Dialect.Op.levelsOf rowsOps)
    (stepInScope : Dialect.Op.scopedOf (self + 6) stepOps = true)
    (stepCount : final = self + 6 + Dialect.Op.levelsOf stepOps) (stepBound : stepResult < final) :
    Shaped
      (initialOps ++
        rowsOps ++
        [.mk .unit [] .unit [] [],
          .mk mnemonic operands result []
            [.mk (some (.product .unit (.product element state)))
                (.mk .second [self + 2] (.product element state) [] [] ::
                  .mk .first [self + 3] element [] [] ::
                  .mk .second [self + 3] state [] [] ::
                  stepOps)
                stepResult]])
      (self + 1) next final := by
  have projected :=
    scopedOf_projected element state stepOps (self + 3) (self + 4)
      (by omega) (by rw [show self + 4 + 2 = self + 6 by omega]; exact stepInScope)
  have body : Dialect.Op.scopedOf (self + 3)
        (.mk .second [self + 2] (.product element state) [] [] ::
          .mk .first [self + 3] element [] [] ::
          .mk .second [self + 3] state [] [] ::
          stepOps) = true := by
    show (Dialect.Op.scoped (self + 3) (.mk .second [self + 2] (.product element state) [] []) &&
        Dialect.Op.scopedOf (self + 4)
          (.mk .first [self + 3] element [] [] :: .mk .second [self + 3] state [] [] :: stepOps)) =
      true
    simp only [Dialect.Op.scoped, Dialect.Region.scopedOf, List.all_cons, List.all_nil,
      Bool.and_true, decide_eq_true_eq, projected]
    omega
  have chain :=
    scopedOf_binder mnemonic operands result []
      (.product .unit (.product element state)) _ stepResult (self + 1) operandsBound
      (by rw [show self + 1 + 2 = self + 3 by omega]; exact body)
      (by simp only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf]; omega)
  have unit : Dialect.Op.scoped self (.mk .unit [] .unit [] []) = true := by
    simp [Dialect.Op.scoped, Dialect.Region.scopedOf]
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Dialect.Op.levelsOf_append, Bool.and_eq_true]
    refine ⟨⟨initialInScope, ?_⟩, ?_⟩
    · rw [← initialCount]
      exact rowsInScope
    · rw [show next + (Dialect.Op.levelsOf initialOps + Dialect.Op.levelsOf rowsOps) = self by
          omega]
      show (Dialect.Op.scoped self (.mk .unit [] .unit [] []) && Dialect.Op.scopedOf (self + 1) _) =
        true
      rw [unit, chain]
      rfl
  · simp only [Dialect.Op.levelsOf_append]
    simp only [Dialect.Op.levelsOf, Dialect.Op.levels, Dialect.Region.levelsOf,
      Dialect.Region.levels, Option.isSome_some, ite_true]
    omega

/-- The shape a case builds: the scrutinee, then one operation naming its level
and holding two regions, the second starting where the first ended. -/
theorem shaped_case (mnemonic : Dialect.Mnemonic) (result : Ty)
    (attributes : List (String × Dialect.Attr)) (left right : Ty)
    (scrutineeOps leftOps rightOps : List Dialect.Op)
    (scrutineeLevel leftResult rightResult next self afterLeft final : Nat)
    (scrutineeInScope : Dialect.Op.scopedOf next scrutineeOps = true)
    (scrutineeCount : self = next + Dialect.Op.levelsOf scrutineeOps)
    (scrutineeBound : scrutineeLevel < self)
    (leftInScope : Dialect.Op.scopedOf (self + 2) leftOps = true)
    (leftCount : afterLeft = self + 2 + Dialect.Op.levelsOf leftOps)
    (leftBound : leftResult < afterLeft)
    (rightInScope : Dialect.Op.scopedOf (afterLeft + 1) rightOps = true)
    (rightCount : final = afterLeft + 1 + Dialect.Op.levelsOf rightOps)
    (rightBound : rightResult < final) :
    Shaped
      (scrutineeOps ++
        [.mk mnemonic [scrutineeLevel] result attributes
            [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]])
      self next final := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Dialect.Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨scrutineeInScope, ?_⟩
    rw [← scrutineeCount]
    exact scopedOf_case _ _ _ _ _ _ _ _ _ _ _ _ scrutineeBound leftInScope leftCount leftBound
      rightInScope (by omega)
  · simp only [Dialect.Op.levelsOf_append, levelsOf_case]
    omega

theorem bounded_cons {scope : List Nat} {head next other : Nat} (headBound : head < other)
    (growth : next ≤ other) (bounded : ∀ level ∈ scope, level < next) :
    ∀ level ∈ head :: scope, level < other := by
  intro level member
  rcases List.mem_cons.mp member with rfl | inner
  · exact headBound
  · exact Nat.lt_of_lt_of_le (bounded level inner) growth

/-- The shape sequencing builds: two runs and no operation of their own. A
variable and a `bind` are the two constructors that emit nothing. -/
theorem shaped_sequence (leftOps rightOps : List Dialect.Op) (level next middle final : Nat)
    (leftInScope : Dialect.Op.scopedOf next leftOps = true)
    (leftCount : middle = next + Dialect.Op.levelsOf leftOps)
    (rightInScope : Dialect.Op.scopedOf middle rightOps = true)
    (rightCount : final = middle + Dialect.Op.levelsOf rightOps) (bound : level < final) :
    Shaped (leftOps ++ rightOps) level next final := by
  refine ⟨?_, ?_, bound⟩
  · simp only [Dialect.Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨leftInScope, ?_⟩
    rw [← leftCount]
    exact rightInScope
  · simp only [Dialect.Op.levelsOf_append]
    omega

/-! ### `emitUnchecked` lowers to a well-formed module

One induction over `Phrase`, one shape per constructor. The seven refused
constructors are closed by their own `Lowerable` clause, and a `recur` lowers
only as the guarded loop. -/

def TotalScope (context : Ctx) (scope : List Nat) (next : Nat) : Prop :=
  ∀ {ty : Ty} (bound : Var context ty),
    ty.total = true → scope.getD (Fragment.varIndex bound) 0 < next

theorem TotalScope.mono {context : Ctx} {scope : List Nat} {next other : Nat}
    (growth : next ≤ other) (bounded : TotalScope context scope next) :
    TotalScope context scope other :=
  fun bound total => Nat.lt_of_lt_of_le (bounded bound total) growth

theorem TotalScope.cons {context : Ctx} {scope : List Nat} {ty : Ty} {head next other : Nat}
    (headBound : head < other) (growth : next ≤ other) (bounded : TotalScope context scope next) :
    TotalScope (ty :: context) (head :: scope) other := by
  intro result bound total
  cases bound with
  | head => exact headBound
  | tail bound => exact Nat.lt_of_lt_of_le (bounded bound total) growth

abbrev EmitsScopedTotal [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  ∀ (scope : List Nat) (next : Nat),
    Fragment.Lowerable phrase = true →
      TotalScope context scope next →
      Emitted budget phrase scope next

/-- What `emit_lowerable_scoped` proves of a phrase. -/
abbrev EmitsScoped [Fusion.Fusions] (budget : Dialect.Loops) {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Prop :=
  ∀ (scope : List Nat) (next : Nat),
    Fragment.Lowerable phrase = true →
      context.length ≤ scope.length →
      (∀ level ∈ scope, level < next) →
      Emitted budget phrase scope next

theorem emittedStateStep [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (body : Fragment.StateBody phrase = true)
    (step : Fragment.WithSource (fun _ _ phrase => EmitsScoped budget phrase) phrase)
    {scope : List Nat} {next : Nat} (long : context.length ≤ scope.length)
    (bounded : ∀ level ∈ scope, level < next) :
    Shaped (emitStateStep budget phrase scope next).2.1 (emitStateStep budget phrase scope next).1
      next (emitStateStep budget phrase scope next).2.2 := by
  cases phrase with
  | bind source continuation =>
      have body : (Fragment.Lowerable source && Fragment.StateTail continuation) = true := body
      simp only [Bool.and_eq_true] at body
      have step : EmitsScoped budget source := step
      have emitted := step scope next body.1 long bounded
      exact ⟨emitted.1, emitted.2.1, emitted.2.2⟩
  | _ => nomatch Fragment.stateBody_ctorIdx body

theorem emittedStateStepTotal [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (body : Fragment.StateBody phrase = true)
    (step : Fragment.WithSource (fun _ _ phrase => EmitsScopedTotal budget phrase) phrase)
    {scope : List Nat} {next : Nat} (bounded : TotalScope context scope next) :
    Shaped (emitStateStep budget phrase scope next).2.1 (emitStateStep budget phrase scope next).1
      next (emitStateStep budget phrase scope next).2.2 := by
  cases phrase with
  | bind source continuation =>
      have body : (Fragment.Lowerable source && Fragment.StateTail continuation) = true := body
      simp only [Bool.and_eq_true] at body
      have step : EmitsScopedTotal budget source := step
      have emitted := step scope next body.1 bounded
      exact ⟨emitted.1, emitted.2.1, emitted.2.2⟩
  | _ => nomatch Fragment.stateBody_ctorIdx body

theorem emittedStateLoopTotal [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (loop : Fragment.StateLoop phrase = true)
    (step : Fragment.WithSource (fun _ _ phrase => EmitsScopedTotal budget phrase) phrase)
    {scope : List Nat} {next : Nat} (bounded : TotalScope context scope next) :
    Shaped (emitStateLoop budget phrase scope next).2.1 (emitStateLoop budget phrase scope next).1
      next (emitStateLoop budget phrase scope next).2.2 := by
  cases phrase with
  | @fix _ _ result init body =>
      have loop : (Fragment.StateLayout (result := result) init && Fragment.StateBody body) =
          true := loop
      simp only [Fragment.StateLayout, Fragment.StateLayoutAt, Bool.and_eq_true] at loop
      obtain ⟨⟨initLowered, -, -, -, -⟩, shaped⟩ := loop
      have step : EmitsScopedTotal budget init ∧ Fragment.WithSource _ body := step
      have initEmitted := step.1 scope next (Fragment.lowerable_of_lowered _ initLowered) bounded
      have initGrowth := initEmitted.growth
      have stepShaped := emittedStateStepTotal body shaped step.2
        (scope := ((emitUnchecked budget init scope next).2.2 + 1) :: 0 :: scope)
        (next := (emitUnchecked budget init scope next).2.2 + 2)
        (TotalScope.cons (next := (emitUnchecked budget init scope next).2.2 + 2)
          (by omega)
          (by omega)
          (TotalScope.cons (next := (emitUnchecked budget init scope next).2.2 + 2)
            (by omega) (by omega) (bounded.mono (by omega))))
      simp only [choir_emit, Reading.stateLoop, Reading.step]
      exact shaped_mapped _ _ _ _ _ _ _ _ _ _ _ initEmitted.1 initEmitted.2.1 initEmitted.2.2
        stepShaped.1 stepShaped.2.1 stepShaped.2.2
  | _ => nomatch Fragment.stateLoop_ctorIdx loop

/-- `emitUnchecked` lowers the whole lowered fragment to a well-formed module. A child
that `Lowerable` asks to be admitted is lowerable too, by
`lowerable_of_lowered`, so one induction covers both. A loop's region is its
attempt's lowering one level past the loop's own, and the attempt may hold
loops of its own. -/
theorem emit_lowerable_scoped_total [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (scope : List Nat) (next : Nat),
      Fragment.Lowerable phrase = true →
        TotalScope context scope next →
        Emitted budget phrase scope next := by
  induction phrase using Fragment.Phrase.loop_induction with
  | var bound =>
      intro scope next admitted bounded
      refine ⟨rfl, by simp [choir_emit, Dialect.Op.levelsOf], ?_⟩
      show Nat.lt _ _
      simp only [choir_emit]
      exact bounded bound (by simpa only [phrase_walk] using admitted)
  | unit =>
      intro scope next _ _
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_literal _ _ _ _
  | literal form value =>
      intro scope next lowerable _
      cases form with
      | index shape =>
          simp only [Emitted, choir_emit, literalOps, Bounded]
          exact shaped_index shape value next
      | bool | nat | real _ | atom | tensor =>
          simp only [Emitted, choir_emit, literalOps, Bounded]
          exact shaped_literal _ _ _ _
  | nullary op =>
      intro scope next _ _
      cases op with
      | pi =>
          have literal := shaped_literal .real (.real .all) (rational 0) next
          simp only [Emitted, choir_emit, nullaryOps, Bounded]
          exact shaped_one _ _ _ _ _ _ _ literal.1 literal.2.1 literal.2.2
      | positions shape =>
          simp only [Emitted, choir_emit, nullaryOps, Bounded]
          exact shaped_literal .positions (.list (.index shape)) [] next
  | atomEq left right leftInduction rightInduction
  | indexEq left right leftInduction rightInduction
  | indexArith _ left right leftInduction rightInduction
  | pair left right leftInduction rightInduction
  | binary _ left right leftInduction rightInduction
  | app left right leftInduction rightInduction
  | tensorIndex left right leftInduction rightInduction
  | dotGeneral _ _ _ left right leftInduction rightInduction =>
      intro scope next admitted bounded
      have leftEmitted :=
        leftInduction scope next (Fragment.lowerable_of_lowered _ (Pure.left admitted)) bounded
      have rightEmitted := rightInduction scope _
        (Fragment.lowerable_of_lowered _ (Pure.right admitted))
        (TotalScope.mono leftEmitted.growth bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_two _ _ _ _ _ _ _ _ _ _ leftEmitted.1 leftEmitted.2.1 leftEmitted.2.2
        rightEmitted.1 rightEmitted.2.1 rightEmitted.2.2
  | unary _ child induction =>
      intro scope next admitted bounded
      have childEmitted := induction scope next (Fragment.lowerable_of_lowered _ admitted) bounded
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | reduce _ _ child induction | ret child induction =>
      intro scope next admitted bounded
      have childEmitted := induction scope next (Fragment.lowerable_of_lowered _ admitted) bounded
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | roll child induction | unroll child _ induction =>
      intro scope next admitted bounded
      have childEmitted :=
        induction scope next (Fragment.lowerable_of_lowered _ (Pure.right admitted)) bounded
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | fold algebra tree _ algebraInduction treeInduction =>
      intro scope next admitted bounded
      have algebraEmitted := algebraInduction scope next
        (Fragment.lowerable_of_lowered _ (Pure.left (Pure.right (Pure.right admitted)))) bounded
      have treeEmitted := treeInduction scope _
        (Fragment.lowerable_of_lowered _ (Pure.right (Pure.right (Pure.right admitted))))
        (bounded.mono algebraEmitted.growth)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_two _ _ _ _ _ _ _ _ _ _ algebraEmitted.1 algebraEmitted.2.1 algebraEmitted.2.2
        treeEmitted.1 treeEmitted.2.1 treeEmitted.2.2
  | projectFirst child induction
  | projectSecond child induction
  | inl child induction
  | inr child induction =>
      intro scope next admitted bounded
      have childEmitted := induction scope next
        (Fragment.lowerable_of_lowered _ (Pure.right (Pure.right admitted))) bounded
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | ite condition onTrue onFalse conditionInduction trueInduction falseInduction
  | scatterAdd _ condition onTrue onFalse conditionInduction trueInduction falseInduction =>
      intro scope next admitted bounded
      have conditionEmitted :=
        conditionInduction scope next (Fragment.lowerable_of_lowered _ (Pure.left admitted)) bounded
      have trueEmitted := trueInduction scope _
        (Fragment.lowerable_of_lowered _ (Pure.left (Pure.right admitted)))
        (TotalScope.mono conditionEmitted.growth bounded)
      have falseEmitted := falseInduction scope _
        (Fragment.lowerable_of_lowered _ (Pure.right (Pure.right admitted)))
        (TotalScope.mono (Nat.le_trans conditionEmitted.growth trueEmitted.growth) bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_three _ _ _ _ _ _ _ _ _ _ _ _ _ conditionEmitted.1 conditionEmitted.2.1
        conditionEmitted.2.2 trueEmitted.1 trueEmitted.2.1 trueEmitted.2.2 falseEmitted.1
        falseEmitted.2.1 falseEmitted.2.2
  | lam body induction =>
      intro scope next admitted bounded
      have bodyEmitted := induction ((next + 1) :: scope) (next + 2)
        (Fragment.lowerable_of_lowered _ (Pure.right (Pure.right admitted)))
        (TotalScope.cons (by omega) (by omega) bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_binder _ _ _ _ _ _ _ _ bodyEmitted.1 bodyEmitted.2.1 bodyEmitted.2.2
  | tabulate body induction =>
      intro scope next admitted bounded
      have bodyEmitted := induction ((next + 1) :: scope) (next + 2)
        (Fragment.lowerable_of_lowered _ admitted) (TotalScope.cons (by omega) (by omega) bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_binder _ _ _ _ _ _ _ _ bodyEmitted.1 bodyEmitted.2.1 bodyEmitted.2.2
  | valueSumCases scrutinee onLeft onRight scrutineeInduction leftInduction rightInduction =>
      intro scope next admitted bounded
      have scrutineeEmitted :=
        scrutineeInduction scope next (Fragment.lowerable_of_lowered _ (Pure.left admitted)) bounded
      have leftEmitted := leftInduction
        (((emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
        ((emitUnchecked budget scrutinee scope next).2.2 + 2)
        (Fragment.lowerable_of_lowered _ (Pure.left (Pure.right admitted)))
        (TotalScope.cons (by omega) (Nat.le_trans scrutineeEmitted.growth (by omega)) bounded)
      have rightEmitted := rightInduction
        ((emitUnchecked budget onLeft
            (((emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
        ((emitUnchecked budget onLeft
            (((emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)
        (Fragment.lowerable_of_lowered _ (Pure.right (Pure.right admitted)))
        (TotalScope.cons
          (by omega)
          (Nat.le_trans scrutineeEmitted.growth
            (Nat.le_trans (by omega) (Nat.le_trans leftEmitted.growth (by omega))))
          bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scrutineeEmitted.1 scrutineeEmitted.2.1
        scrutineeEmitted.2.2 leftEmitted.1 leftEmitted.2.1 leftEmitted.2.2 rightEmitted.1
        rightEmitted.2.1 rightEmitted.2.2
  | prim primitive arguments induction =>
      intro scope next admitted bounded
      have lowered : arguments.lowered = true := by simpa only [phrase_walk] using admitted
      have argumentsEmitted :=
        induction scope next (Fragment.lowerable_of_lowered _ lowered) bounded
      have listed := argumentsEmitted.2.2
      simp only [Bounded, List.all_eq_true, decide_eq_true_eq] at listed
      cases primitive <;>
        (try cases ‹ExecutionRequirement _›) <;>
        simp only [Emitted, choir_emit, Bounded, primOps] <;>
        exact shaped_arguments _ _ _ _ _ _ _ argumentsEmitted.1 argumentsEmitted.2.1 listed
  | argsNil =>
      intro scope next _ _
      exact ⟨rfl, by simp [choir_emit, Dialect.Op.levelsOf], by simp [choir_emit, Bounded]⟩
  | argsCons first rest firstInduction restInduction =>
      intro scope next admitted bounded
      have firstEmitted :=
        firstInduction scope next (Fragment.lowerable_of_lowered _ (Pure.left admitted)) bounded
      have restEmitted := restInduction scope _
        (Fragment.lowerable_of_lowered _ (Pure.right admitted))
        (TotalScope.mono firstEmitted.growth bounded)
      refine ⟨?_, ?_, ?_⟩
      · simp only [choir_emit, Dialect.Op.scopedOf_append, Bool.and_eq_true]
        refine ⟨firstEmitted.1, ?_⟩
        rw [← firstEmitted.2.1]
        exact restEmitted.1
      · have firstCount := firstEmitted.2.1
        have restCount := restEmitted.2.1
        show (emitUnchecked budget rest scope (emitUnchecked budget first scope next).2.2).2.2 =
          next +
            Dialect.Op.levelsOf ((emitUnchecked budget first scope next).2.1 ++
              (emitUnchecked budget rest scope (emitUnchecked budget first scope next).2.2).2.1)
        rw [Dialect.Op.levelsOf_append]
        omega
      · simp only [choir_emit, Bounded, List.all_cons, List.all_eq_true, Bool.and_eq_true]
        have firstBound : Nat.lt (emitUnchecked budget first scope next).1
            (emitUnchecked budget first scope next).2.2 := firstEmitted.2.2
        have listed := restEmitted.2.2
        simp only [Bounded, List.all_eq_true, decide_eq_true_eq] at listed
        exact ⟨decide_eq_true (Nat.lt_of_lt_of_le firstBound restEmitted.growth),
          fun level member => decide_eq_true (listed level member)⟩
  | bind source body sourceInduction bodyInduction returnedInduction =>
      intro scope next lowerable bounded
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      have ordinary (miss : Fusion.Fusions.fuses (.bind source body) = false) : Emitted budget
          (.bind source body) scope next := by
        have sourceEmitted := sourceInduction scope next lowerable.1 bounded
        have bodyEmitted := bodyInduction ((emitUnchecked budget source scope next).1 :: scope)
          (emitUnchecked budget source scope next).2.2 lowerable.2
          (TotalScope.cons sourceEmitted.2.2 sourceEmitted.growth bounded)
        simp only [Emitted, emit_bind_of_miss _ _ _ miss, Bounded]
        exact shaped_sequence _ _ _ _ _ _ sourceEmitted.1 sourceEmitted.2.1 bodyEmitted.1
          bodyEmitted.2.1 bodyEmitted.2.2
      cases source with
      | ret weights =>
          cases found : Fusion.Fusions.fused? body with
          | none => exact ordinary (by simp [Fusion.Fusions.fuses_ret, found])
          | some fused =>
              have weightsNative : Fragment.Native weights := lowerable.1
              have weightsEmitted := returnedInduction scope next
                (Fragment.lowerable_of_lowered weights weightsNative) bounded
              simp only [Emitted, emit_bind_of_fused _ _ _ found, Bounded, Fusion.Fused.op]
              exact shaped_one _ _ _ _ _ _ _ weightsEmitted.1 weightsEmitted.2.1 weightsEmitted.2.2
      | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))
  | sumCases scrutinee onLeft onRight scrutineeInduction leftInduction rightInduction =>
      intro scope next lowerable bounded
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      have scrutineeEmitted :=
        scrutineeInduction scope next (Fragment.lowerable_of_lowered _ lowerable.1) bounded
      have leftEmitted := leftInduction
        (((emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
        ((emitUnchecked budget scrutinee scope next).2.2 + 2) lowerable.2.1
        (TotalScope.cons (by omega) (Nat.le_trans scrutineeEmitted.growth (by omega)) bounded)
      have rightEmitted := rightInduction
        ((emitUnchecked budget onLeft
            (((emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
        ((emitUnchecked budget onLeft
            (((emitUnchecked budget scrutinee scope next).2.2 + 1) :: scope)
            ((emitUnchecked budget scrutinee scope next).2.2 + 2)).2.2 + 1)
        lowerable.2.2
        (TotalScope.cons
          (by omega)
          (Nat.le_trans scrutineeEmitted.growth
            (Nat.le_trans (by omega) (Nat.le_trans leftEmitted.growth (by omega))))
          bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scrutineeEmitted.1 scrutineeEmitted.2.1
        scrutineeEmitted.2.2 leftEmitted.1 leftEmitted.2.1 leftEmitted.2.2 rightEmitted.1
        rightEmitted.2.1 rightEmitted.2.2
  | vmap values body valuesInduction bodyInduction =>
      intro scope next lowerable bounded
      simp only [phrase_walk, Bool.and_eq_true] at lowerable
      have valuesEmitted :=
        valuesInduction scope next (Fragment.lowerable_of_lowered _ lowerable.1) bounded
      have bodyEmitted := bodyInduction
        (((emitUnchecked budget values scope next).2.2 + 1) :: scope)
        ((emitUnchecked budget values scope next).2.2 + 2) lowerable.2
        (TotalScope.cons (by omega) (Nat.le_trans valuesEmitted.growth (by omega)) bounded)
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_mapped _ _ _ _ _ _ _ _ _ _ _ valuesEmitted.1 valuesEmitted.2.1 valuesEmitted.2.2
        bodyEmitted.1 bodyEmitted.2.1 bodyEmitted.2.2
  | foldM initial step rows initialInduction stepInduction rowsInduction =>
      rename_i _ element state _
      intro scope next lowerable bounded
      obtain ⟨_, _, initialLowerable, stepLowerable, rowsLowered⟩ :=
        Fragment.lowerable_foldM lowerable
      have initialEmitted := initialInduction scope next initialLowerable bounded
      have rowsEmitted := rowsInduction scope _ (Fragment.lowerable_of_lowered _ rowsLowered)
        (bounded.mono initialEmitted.growth)
      let self :=
        (emitUnchecked budget rows scope (emitUnchecked budget initial scope next).2.2).2.2
      have growth : next ≤ self := Nat.le_trans initialEmitted.growth rowsEmitted.growth
      have stepEmitted := stepInduction ((self + 4) :: (self + 5) :: scope) (self + 6)
        stepLowerable
        (TotalScope.cons (by omega) (Nat.le_refl _)
          (TotalScope.cons (by omega) (Nat.le_refl _)
            (TotalScope.mono (other := self + 6) (by omega) bounded)))
      have initialBound : Nat.lt (emitUnchecked budget initial scope next).1
          (emitUnchecked budget initial scope next).2.2 := initialEmitted.2.2
      have rowsBound : Nat.lt
          (emitUnchecked budget rows scope (emitUnchecked budget initial scope next).2.2).1
          self := rowsEmitted.2.2
      have rowsGrowth := rowsEmitted.growth
      by_cases listed : positional rows = true
      · let held := (emitUnchecked budget initial scope next).2.2
        have heldEmitted := stepInduction ((held + 4) :: (held + 5) :: scope) (held + 6)
          stepLowerable
          (TotalScope.cons (by omega) (Nat.le_refl _)
            (TotalScope.cons (by omega) (Nat.le_refl _)
              (TotalScope.mono (other := held + 6)
                (by have := initialEmitted.growth; omega) bounded)))
        simp only [Emitted, choir_emit, Bounded, listed, ↓reduceIte]
        have shaped := shaped_chain .shapeChain
          [(emitUnchecked budget initial scope next).1, held] state element state _ [] _ _ _ _ held _
          (by
            intro operand member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl
            · exact Nat.lt_succ_of_lt initialBound
            · exact Nat.lt_succ_self _)
          initialEmitted.1 initialEmitted.2.1 rfl rfl
          heldEmitted.1 heldEmitted.2.1 heldEmitted.2.2
        rw [List.append_nil] at shaped
        exact shaped
      · simp only [Emitted, choir_emit, Bounded, listed]
        exact shaped_chain .dataChain _ _ _ _ _ _ _ _ _ _ _ _
          (by
            intro operand member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl
            · exact Nat.lt_succ_of_lt rowsBound
            · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le initialBound rowsGrowth)
            · exact Nat.lt_succ_self _)
          initialEmitted.1 initialEmitted.2.1 rowsEmitted.1 rowsEmitted.2.1 stepEmitted.1
          stepEmitted.2.1 stepEmitted.2.2
  | score _ | superpose _ _ _ | mem _ _ _ | memRec _ _ _ _ _ _ | thunk _ _ | force _ _ | fix _ _ _ _
  | rankFix _ _ _ _ _ _ _
  | normalizeTotal _ _ =>
      intro _ _ lowerable _
      simp [phrase_walk] at lowerable
  | fail =>
      intro scope next _ _
      simp only [Emitted, choir_emit, Bounded]
      exact shaped_literal _ _ _ _
  | lift code induction =>
      intro scope next lowerable bounded
      simp only [phrase_walk] at lowerable
      have codeEmitted := induction scope next lowerable bounded
      simpa only [Emitted, choir_emit, Bounded] using codeEmitted
  | promote code induction step =>
      intro scope next lowerable bounded
      rcases Fragment.lowerable_promote lowerable with ⟨fixed, loop⟩ | ⟨plain, codeLowerable⟩
      · have shaped := emittedStateLoopTotal code loop step bounded
        simp only [Emitted, emit_promote, Bounded, fixed, ite_true]
        exact ⟨shaped.1, shaped.2.1, shaped.2.2⟩
      · have codeEmitted := induction scope next codeLowerable bounded
        simpa only [Emitted, emit_promote, Bounded, plain, Bool.false_eq_true,
          ite_false] using codeEmitted

@[trust_claim] theorem emit_lowerable_scoped [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (scope : List Nat) (next : Nat),
      Fragment.Lowerable phrase = true →
        context.length ≤ scope.length →
        (∀ level ∈ scope, level < next) →
        Emitted budget phrase scope next := by
  intro scope next lowerable long bounded
  apply emit_lowerable_scoped_total phrase scope next lowerable
  intro ty bound _
  have inRange := Nat.lt_of_lt_of_le (varIndex_lt bound) long
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange]
  exact bounded _ (List.getElem_mem inRange)

/-- Every lowered phrase lowers to a well-formed module. -/
@[trust_claim] theorem emit_scoped [Fusion.Fusions] {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (scope : List Nat) (next : Nat)
    (lowered : phrase.lowered = true) (long : context.length ≤ scope.length)
    (bounded : ∀ level ∈ scope, level < next) : Emitted budget phrase scope next :=
  emit_lowerable_scoped phrase scope next (Fragment.lowerable_of_lowered phrase lowered) long
    bounded

/-! ### The lowered module

`lowerModule` starts its counter at one, because the writer wraps the entry
region in a `church.program` operation and that operation takes level zero. -/

@[trust_claim] theorem lowerModule_moduleOf [Fusion.Fusions] {result : Ty} (code : ⊢ Prob result)
    (lowered : code.lowered = true) : lowerModule code = some (moduleOf 0 code) := by
  simp only [lowerModule, moduleOf, lowered, ite_eq_left]

/-- Every operand of a lowered module names a level an earlier operation
defined, and the counter advanced by exactly the levels those operations
spend. -/
@[trust_claim] theorem moduleOf_scoped [Fusion.Fusions] {result : Ty} (code : ⊢ Prob result)
    (lowerable : Fragment.Lowerable code = true) : (moduleOf budget code).scoped = true := by
  have emitted := emit_lowerable_scoped (budget := budget) code [] 1 lowerable (by simp) (by simp)
  simp only [Dialect.Module.scoped, moduleOf, Dialect.Region.scoped, Option.isSome_none,
    Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false, Nat.add_zero]
  refine ⟨emitted.1, ?_⟩
  have count := emitted.2.1
  have bound : Nat.lt (emitUnchecked budget code [] 1).1 (emitUnchecked budget code [] 1).2.2 :=
    emitted.2.2
  rw [count] at bound
  exact bound

/-- An open program's module is scoped from its argument's level. -/
@[trust_claim] theorem moduleAt_scoped [Fusion.Fusions] {argument result : Ty}
    (code : [argument] ⊢ Prob result) (lowerable : Fragment.Lowerable code = true) :
    (moduleAt budget code).scoped = true := by
  have emitted := emit_lowerable_scoped (budget := budget) code [1] 2 lowerable (by simp) (by simp)
  simp only [Dialect.Module.scoped, moduleAt, Dialect.Region.scoped, Option.isSome_some,
    Bool.and_eq_true, decide_eq_true_eq, ite_true]
  refine ⟨emitted.1, ?_⟩
  have count := emitted.2.1
  have bound : Nat.lt (emitUnchecked budget code [1] 2).1 (emitUnchecked budget code [1] 2).2.2 :=
    emitted.2.2
  rw [count] at bound
  exact bound

@[trust_claim] theorem lowerModule_scoped [Fusion.Fusions] {result : Ty} (code : ⊢ Prob result)
    {module : Dialect.Module} (lowered : lowerModule code = some module) :
    module.scoped = true := by
  by_cases native : code.lowered = true
  · rw [lowerModule_moduleOf code native] at lowered
    rw [← Option.some.inj lowered]
    exact moduleOf_scoped (budget := 0) code (Fragment.lowerable_of_lowered code native)
  · simp only [Bool.not_eq_true] at native
    simp [lowerModule, native] at lowered

/-- Successful preparation lowers exactly when its returned code is
structurally lowerable. A preparation refusal has no module. -/
theorem lowerWithin_prepared [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty} (code : ⊢ Prob result) :
    lowerWithin budget code = (Dialect.Region.prepareRegions code).toOption.bind fun prepared =>
      if Fragment.Lowerable prepared = true then some (moduleOf budget prepared) else none := by
  unfold lowerWithin lowerWithinResult
  cases Dialect.Region.prepareRegions code with
  | error reason => rfl
  | ok prepared =>
      by_cases lowerable : Fragment.Lowerable prepared = true <;>
        simp only [lowerable, Bool.false_eq_true, ite_true, ite_false, Except.toOption,
          Option.bind_some]

theorem lowerWithinAt_prepared [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) :
    lowerWithinAt budget code = (Dialect.Region.prepareRegions code).toOption.bind fun prepared =>
      if Fragment.Lowerable prepared = true then some (moduleAt budget prepared) else none := by
  unfold lowerWithinAt lowerWithinAtResult
  cases Dialect.Region.prepareRegions code with
  | error reason => rfl
  | ok prepared =>
      by_cases lowerable : Fragment.Lowerable prepared = true <;>
        simp only [lowerable, Bool.false_eq_true, ite_true, ite_false, Except.toOption,
          Option.bind_some]

/-- Asking whether a program lowers checks preparation and its structural
predicate without emitting the module. A refused preparation answers false. -/
@[trust_claim] theorem lowerWithin_isSome [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty}
    (code : ⊢ Prob result) :
    (lowerWithin budget code).isSome =
      ((Dialect.Region.prepareRegions code).toOption.map Fragment.Lowerable).getD false := by
  rw [lowerWithin_prepared]
  cases prepared : Dialect.Region.prepareRegions code with
  | error reason => rfl
  | ok code =>
      simp only [Except.toOption, Option.bind_some, Option.map_some, Option.getD_some]
      cases Fragment.Lowerable code <;> rfl

@[trust_claim] theorem lowerWithinAt_isSome [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) :
    (lowerWithinAt budget code).isSome =
      ((Dialect.Region.prepareRegions code).toOption.map Fragment.Lowerable).getD false := by
  rw [lowerWithinAt_prepared]
  cases prepared : Dialect.Region.prepareRegions code with
  | error reason => rfl
  | ok code =>
      simp only [Except.toOption, Option.bind_some, Option.map_some, Option.getD_some]
      cases Fragment.Lowerable code <;> rfl

/-- A program whose prepared code is lowerable lowers to that code's module. -/
@[trust_claim] theorem lowerWithin_prepare [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty}
    (code : ⊢ Prob result) (lowerable : Fragment.Lowerable (Thunk.prepare code) = true) :
    lowerWithin budget code = some (moduleOf budget (Thunk.prepare code)) := by
  simp only [lowerWithin_prepared, Dialect.Region.prepareRegions_of_lowerable lowerable,
    Except.toOption, Option.bind_some, lowerable, ite_true]

@[trust_claim] theorem lowerWithinAt_prepare [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) (lowerable : Fragment.Lowerable (Thunk.prepare code) = true) :
    lowerWithinAt budget code = some (moduleAt budget (Thunk.prepare code)) := by
  simp only [lowerWithinAt_prepared, Dialect.Region.prepareRegions_of_lowerable lowerable,
    Except.toOption, Option.bind_some, lowerable, ite_true]

@[trust_claim] theorem lowerWithin_moduleOf [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty}
    (code : ⊢ Prob result) (lowerable : Fragment.Lowerable code = true) :
    lowerWithin budget code = some (moduleOf budget code) := by
  have prepared :=
    lowerWithin_prepare budget code ((Thunk.prepare_of_lowerable lowerable).symm ▸ lowerable)
  rwa [Thunk.prepare_of_lowerable lowerable] at prepared

@[trust_claim] theorem lowerWithinAt_moduleAt [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) (lowerable : Fragment.Lowerable code = true) :
    lowerWithinAt budget code = some (moduleAt budget code) := by
  have prepared :=
    lowerWithinAt_prepare budget code ((Thunk.prepare_of_lowerable lowerable).symm ▸ lowerable)
  rwa [Thunk.prepare_of_lowerable lowerable] at prepared

/-- Every module the state-loop lowering produces is well formed. -/
@[trust_claim] theorem lowerWithin_scoped [Fusion.Fusions] (budget : Dialect.Loops) {result : Ty}
    (code : ⊢ Prob result) {module : Dialect.Module}
    (lowered : lowerWithin budget code = some module) : module.scoped = true := by
  rw [lowerWithin_prepared] at lowered
  cases preparation : Dialect.Region.prepareRegions code with
  | error reason =>
      simp only [preparation, Except.toOption, Option.bind_none] at lowered
      cases lowered
  | ok prepared =>
      simp only [preparation, Except.toOption, Option.bind_some] at lowered
      split at lowered
      · next lowerable =>
          rw [← Option.some.inj lowered]
          exact moduleOf_scoped prepared lowerable
      · cases lowered

@[trust_claim] theorem lowerWithinAt_scoped [Fusion.Fusions] (budget : Dialect.Loops) {argument result : Ty}
    (code : [argument] ⊢ Prob result) {module : Dialect.Module}
    (lowered : lowerWithinAt budget code = some module) : module.scoped = true := by
  rw [lowerWithinAt_prepared] at lowered
  cases preparation : Dialect.Region.prepareRegions code with
  | error reason =>
      simp only [preparation, Except.toOption, Option.bind_none] at lowered
      cases lowered
  | ok prepared =>
      simp only [preparation, Except.toOption, Option.bind_some] at lowered
      split at lowered
      · next lowerable =>
          rw [← Option.some.inj lowered]
          exact moduleAt_scoped prepared lowerable
      · cases lowered

end RePPL.Choir.Lower.Wellformed
