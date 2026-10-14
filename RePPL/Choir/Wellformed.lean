import RePPL.Choir.Lower
import RePPL.Choir.Semantics
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Module well-formedness, and that `emit` produces it.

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
the type discipline is already carried by the source: `emit` is a recursion over
an intrinsically typed `Phrase`, so a lowered operation's operands have the
types its result type implies by construction, and the semantics reads every
operand back at the type it expects anyway.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-! ### The predicate

`defined` counts the levels already defined where the operation appears, which
is the operation's own level. An operand must be strictly below it. An
operation's regions start one level later, because Choir gives an operation its
own value id before it enters them. -/

mutual

/-- Every operand of this operation names an earlier level, and so does every
operand inside its regions. -/
def Op.scoped : Nat → Op → Bool
  | defined, .mk _ operands _ _ regions =>
      operands.all (fun operand => decide (operand < defined)) &&
        Region.scopedOf (defined + 1) regions

/-- A region's block argument takes its first level and its body follows, and
the level it yields is one its body defined. -/
def Region.scoped : Nat → Region → Bool
  | defined, .mk argument body result =>
      Op.scopedOf (defined + (if argument.isSome then 1 else 0)) body &&
        decide (result <
          defined + (if argument.isSome then 1 else 0) + Op.levelsOf body)

def Op.scopedOf : Nat → List Op → Bool
  | _, [] => true
  | defined, op :: rest => Op.scoped defined op && Op.scopedOf (defined + op.levels) rest

def Region.scopedOf : Nat → List Region → Bool
  | _, [] => true
  | defined, region :: rest =>
      Region.scoped defined region && Region.scopedOf (defined + region.levels) rest

end

/-- A module is well formed when its entry region is scoped from level one.
Level zero is the `church.program` operation the writer wraps the entry region
in, and Choir gives that operation its value id before it enters the region. An
open program's entry takes one block argument, which spends level one. -/
def Module.scoped (module : Module) : Bool :=
  Region.scoped 1 module.entry

/-! ### Concatenation

`emit` builds an operation list by appending the lists its subphrases emit, so
both `Op.levelsOf` and `Op.scopedOf` have to see through an append. -/

theorem Op.levelsOf_append : (left right : List Op) →
    Op.levelsOf (left ++ right) = Op.levelsOf left + Op.levelsOf right
  | [], right => by simp [Op.levelsOf]
  | op :: rest, right => by
      simp only [List.cons_append, Op.levelsOf, Op.levelsOf_append rest right]
      omega

theorem Op.scopedOf_append : (left right : List Op) → (defined : Nat) →
    Op.scopedOf defined (left ++ right) =
      (Op.scopedOf defined left && Op.scopedOf (defined + Op.levelsOf left) right)
  | [], right, defined => by simp [Op.scopedOf, Op.levelsOf]
  | op :: rest, right, defined => by
      simp only [List.cons_append, Op.scopedOf, Op.levelsOf,
        Op.scopedOf_append rest right (defined + op.levels), Bool.and_assoc,
        show defined + op.levels + Op.levelsOf rest = defined + (op.levels + Op.levelsOf rest) from
          Nat.add_assoc _ _ _]

/-! ### What `emit` produces

The statement has three parts, and all three are needed to carry the induction.
The operations are scoped at the counter they were emitted from; the counter
advances by exactly the levels those operations spend, which is the second half
of the issue's well-formedness; and the level `emit` hands back is below the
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
theorem varIndex_lt : {context : Ctx} → {ty : Ty} → (bound : Var context ty) →
    varIndex bound < context.length
  | _, _, .head => Nat.succ_le_succ (Nat.zero_le _)
  | _, _, .tail outer => Nat.succ_lt_succ (varIndex_lt outer)

theorem bounded_of_le {scope : List Nat} {next other : Nat} (growth : next ≤ other)
    (bounded : ∀ level ∈ scope, level < next) : ∀ level ∈ scope, level < other :=
  fun level member => Nat.lt_of_lt_of_le (bounded level member) growth

theorem scopedOf_singleton (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Attr)) (defined : Nat)
    (inScope : ∀ operand ∈ operands, operand < defined) :
    Op.scopedOf defined [.mk mnemonic operands result attributes []] = true := by
  simp only [Op.scopedOf, Op.scoped, Region.scopedOf, Bool.and_true, List.all_eq_true,
    decide_eq_true_eq]
  exact inScope

theorem levelsOf_singleton (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Attr)) :
    Op.levelsOf [.mk mnemonic operands result attributes []] = 1 :=
  rfl

/-- What one phrase's lowering establishes at one scope and counter. -/
def Emitted (budget : Nat) {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (scope : List Nat) (next : Nat) : Prop :=
  Op.scopedOf next (emit budget phrase scope next).2.1 = true ∧
    (emit budget phrase scope next).2.2 = next + Op.levelsOf (emit budget phrase scope next).2.1 ∧
    Bounded judgment (emit budget phrase scope next).1 (emit budget phrase scope next).2.2

theorem Emitted.growth {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} {scope : List Nat} {next : Nat}
    (emitted : Emitted budget phrase scope next) : next ≤ (emit budget phrase scope next).2.2 := by
  rw [emitted.2.1]
  omega

/-! ### The shapes `emit` builds

`emit` assembles an operation list in a handful of shapes: a literal, a run of
subphrases followed by one operation naming their levels, one operation holding
a region, and the two shapes that mix them. Each shape is proved well formed
once here, so the induction below is one application per constructor rather
than one append argument per constructor. -/

/-- What one emitted run establishes: its operations are scoped where it
started, its counter advanced by exactly what they spend, and the level it
hands back is below that counter. -/
def Shaped (ops : List Op) (level next final : Nat) : Prop :=
  Op.scopedOf next ops = true ∧ final = next + Op.levelsOf ops ∧ level < final

theorem scopedOf_binder (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Attr)) (argument : Ty) (bodyOps : List Op)
    (bodyResult defined : Nat)
    (operandsInScope : ∀ operand ∈ operands, operand < defined)
    (bodyInScope : Op.scopedOf (defined + 2) bodyOps = true)
    (bodyBound : bodyResult < defined + 2 + Op.levelsOf bodyOps) :
    Op.scopedOf defined [.mk mnemonic operands result attributes
      [.mk (some argument) bodyOps bodyResult]] = true := by
  simp only [Op.scopedOf, Op.scoped, Region.scopedOf, Region.scoped, Bool.and_eq_true,
    List.all_eq_true, Option.isSome_some, decide_eq_true_eq, and_true, ite_true]
  exact ⟨operandsInScope, bodyInScope, by omega⟩

theorem scopedOf_case (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (left right : Ty) (leftOps rightOps : List Op)
    (scrutineeLevel leftResult rightResult defined afterLeft : Nat)
    (scrutineeBound : scrutineeLevel < defined)
    (leftInScope : Op.scopedOf (defined + 2) leftOps = true)
    (leftCount : afterLeft = defined + 2 + Op.levelsOf leftOps)
    (leftBound : leftResult < afterLeft)
    (rightInScope : Op.scopedOf (afterLeft + 1) rightOps = true)
    (rightBound : rightResult < afterLeft + 1 + Op.levelsOf rightOps) :
    Op.scopedOf defined [.mk mnemonic [scrutineeLevel] result attributes
      [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]] = true := by
  simp only [Op.scopedOf, Op.scoped, Region.scopedOf, Region.scoped, Region.levels,
    Bool.and_eq_true, List.all_cons, List.all_nil, Option.isSome_some, decide_eq_true_eq,
    and_true, ite_true]
  refine ⟨scrutineeBound, ⟨leftInScope, by omega⟩, ?_, ?_⟩
  · rw [show defined + 1 + (1 + Op.levelsOf leftOps) + 1 = afterLeft + 1 by omega]
    exact rightInScope
  · omega

theorem levelsOf_binder (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Attr)) (argument : Ty) (bodyOps : List Op) (bodyResult : Nat) :
    Op.levelsOf [.mk mnemonic operands result attributes
      [.mk (some argument) bodyOps bodyResult]] = 2 + Op.levelsOf bodyOps := by
  simp only [Op.levelsOf, Op.levels, Region.levelsOf, Region.levels, Option.isSome_some, ite_true]
  omega

theorem levelsOf_case (mnemonic : Mnemonic) (operands : List Nat) (result : Ty)
    (attributes : List (String × Attr)) (left right : Ty) (leftOps rightOps : List Op)
    (leftResult rightResult : Nat) :
    Op.levelsOf [.mk mnemonic operands result attributes
      [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]] =
      3 + Op.levelsOf leftOps + Op.levelsOf rightOps := by
  simp only [Op.levelsOf, Op.levels, Region.levelsOf, Region.levels, Option.isSome_some, ite_true]
  omega

theorem shaped_literal (mnemonic : Mnemonic) (result : Ty)
    (attributes : List (String × Attr)) (next : Nat) :
    Shaped [.mk mnemonic [] result attributes []] next next (next + 1) :=
  ⟨scopedOf_singleton _ _ _ _ _ (by simp), by rw [levelsOf_singleton], by omega⟩

/-- A natural reads nothing and spends one level. -/
theorem naturalOp_levels (value : Nat) : (naturalOp value).levels = 1 := by
  simp only [naturalOp, Op.levels, Region.levelsOf, Nat.add_zero]

theorem naturalOp_scoped (value defined : Nat) : Op.scoped defined (naturalOp value) = true := by
  simp only [naturalOp, Op.scoped, Region.scopedOf, List.all_nil, Bool.and_self]

/-- The naturals of an index literal read nothing and spend one level each. -/
theorem naturals_scoped (values : List Nat) :
    ∀ defined, Op.scopedOf defined (values.map naturalOp) = true ∧
      Op.levelsOf (values.map naturalOp) = values.length := by
  induction values with
  | nil =>
      intro defined
      simp only [List.map_nil, Op.scopedOf, Op.levelsOf, List.length_nil, and_self]
  | cons value rest induction =>
      intro defined
      obtain ⟨restScoped, restLevels⟩ := induction (defined + 1)
      simp only [List.map_cons, Op.scopedOf, Op.levelsOf, naturalOp_scoped, naturalOp_levels,
        Bool.true_and, List.length_cons]
      exact ⟨restScoped, by rw [restLevels]; omega⟩

/-- An index literal: one natural per axis, then the `index` reading them. -/
theorem shaped_index (shape : Shape) (value : Shape.Index shape) (next : Nat) :
    Shaped ((indexCoordinates shape value).map naturalOp ++
        [.mk .index (List.range' next shape.length) (.index shape) [] []])
      (next + shape.length) next (next + shape.length + 1) := by
  obtain ⟨inScope, levels⟩ := naturals_scoped (indexCoordinates shape value) next
  rw [indexCoordinates_length] at levels
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨inScope, ?_⟩
    rw [levels]
    refine scopedOf_singleton _ _ _ _ _ fun operand member => ?_
    rw [List.mem_range'_1] at member
    omega
  · simp only [Op.levelsOf_append, levelsOf_singleton, levels]
    omega

theorem shaped_one (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (ops : List Op) (level next middle : Nat)
    (opsInScope : Op.scopedOf next ops = true) (count : middle = next + Op.levelsOf ops)
    (bound : level < middle) :
    Shaped (ops ++ [.mk mnemonic [level] result attributes []]) middle next (middle + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨opsInScope, ?_⟩
    rw [← count]
    exact scopedOf_singleton _ _ _ _ _ (by simp; omega)
  · simp only [Op.levelsOf_append, levelsOf_singleton]
    omega

theorem shaped_two (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (leftOps rightOps : List Op) (leftLevel rightLevel next middle final : Nat)
    (leftInScope : Op.scopedOf next leftOps = true)
    (leftCount : middle = next + Op.levelsOf leftOps) (leftBound : leftLevel < middle)
    (rightInScope : Op.scopedOf middle rightOps = true)
    (rightCount : final = middle + Op.levelsOf rightOps) (rightBound : rightLevel < final) :
    Shaped (leftOps ++ rightOps ++
      [.mk mnemonic [leftLevel, rightLevel] result attributes []]) final next (final + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Op.levelsOf_append, Bool.and_eq_true]
    refine ⟨⟨leftInScope, ?_⟩, ?_⟩
    · rw [← leftCount]
      exact rightInScope
    · rw [show next + (Op.levelsOf leftOps + Op.levelsOf rightOps) = final by omega]
      refine scopedOf_singleton _ _ _ _ _ ?_
      intro operand member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · omega
      · omega
  · simp only [Op.levelsOf_append, levelsOf_singleton]
    omega

theorem shaped_three (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (firstOps secondOps thirdOps : List Op)
    (firstLevel secondLevel thirdLevel next afterFirst afterSecond final : Nat)
    (firstInScope : Op.scopedOf next firstOps = true)
    (firstCount : afterFirst = next + Op.levelsOf firstOps) (firstBound : firstLevel < afterFirst)
    (secondInScope : Op.scopedOf afterFirst secondOps = true)
    (secondCount : afterSecond = afterFirst + Op.levelsOf secondOps)
    (secondBound : secondLevel < afterSecond)
    (thirdInScope : Op.scopedOf afterSecond thirdOps = true)
    (thirdCount : final = afterSecond + Op.levelsOf thirdOps) (thirdBound : thirdLevel < final) :
    Shaped (firstOps ++ secondOps ++ thirdOps ++
      [.mk mnemonic [firstLevel, secondLevel, thirdLevel] result attributes []])
      final next (final + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Op.levelsOf_append, Bool.and_eq_true]
    refine ⟨⟨⟨firstInScope, ?_⟩, ?_⟩, ?_⟩
    · rw [← firstCount]
      exact secondInScope
    · rw [show next + (Op.levelsOf firstOps + Op.levelsOf secondOps) = afterSecond by omega]
      exact thirdInScope
    · rw [show next + (Op.levelsOf firstOps + Op.levelsOf secondOps +
        Op.levelsOf thirdOps) = final by omega]
      refine scopedOf_singleton _ _ _ _ _ ?_
      intro operand member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · omega
      · omega
      · omega
  · simp only [Op.levelsOf_append, levelsOf_singleton]
    omega

/-- The shape a primitive application builds: an argument tuple, then one
operation naming every argument's level. -/
theorem shaped_arguments (mnemonic : Mnemonic) (result : Ty)
    (attributes : List (String × Attr)) (ops : List Op) (levels : List Nat)
    (next middle : Nat) (opsInScope : Op.scopedOf next ops = true)
    (count : middle = next + Op.levelsOf ops) (bound : ∀ level ∈ levels, level < middle) :
    Shaped (ops ++ [.mk mnemonic levels result attributes []]) middle next (middle + 1) := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨opsInScope, ?_⟩
    rw [← count]
    exact scopedOf_singleton _ _ _ _ _ bound
  · simp only [Op.levelsOf_append, levelsOf_singleton]
    omega

/-- The shape an abstraction builds: one operation whose single region binds
the block argument at the level after the operation's own. -/
theorem shaped_binder (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (argument : Ty) (bodyOps : List Op) (bodyResult next final : Nat)
    (bodyInScope : Op.scopedOf (next + 2) bodyOps = true)
    (bodyCount : final = next + 2 + Op.levelsOf bodyOps) (bodyBound : bodyResult < final) :
    Shaped [.mk mnemonic [] result attributes [.mk (some argument) bodyOps bodyResult]]
      next next final := by
  refine ⟨scopedOf_binder _ _ _ _ _ _ _ _ (by simp) bodyInScope (by omega), ?_, by omega⟩
  rw [levelsOf_binder]
  omega

/-- The shape vectorization builds: the values, then one operation naming their
level and holding one region. -/
theorem shaped_mapped (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (argument : Ty) (valueOps bodyOps : List Op)
    (valueLevel bodyResult next self final : Nat)
    (valuesInScope : Op.scopedOf next valueOps = true)
    (valueCount : self = next + Op.levelsOf valueOps) (valueBound : valueLevel < self)
    (bodyInScope : Op.scopedOf (self + 2) bodyOps = true)
    (bodyCount : final = self + 2 + Op.levelsOf bodyOps) (bodyBound : bodyResult < final) :
    Shaped (valueOps ++ [.mk mnemonic [valueLevel] result attributes
      [.mk (some argument) bodyOps bodyResult]]) self next final := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨valuesInScope, ?_⟩
    rw [← valueCount]
    refine scopedOf_binder _ _ _ _ _ _ _ _ ?_ bodyInScope (by omega)
    intro operand member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl
    omega
  · simp only [Op.levelsOf_append, levelsOf_binder]
    omega

/-- A forward fold's region opens on the pair of the element and the state:
it projects both, then runs the step. -/
theorem scopedOf_projected (element state : Ty) (stepOps : List Op) (argument defined : Nat)
    (argumentBound : argument < defined) (stepInScope : Op.scopedOf (defined + 2) stepOps = true) :
    Op.scopedOf defined (.mk .first [argument] element [] [] ::
      .mk .second [argument] state [] [] :: stepOps) = true := by
  show (Op.scoped defined (.mk .first [argument] element [] []) &&
    (Op.scoped (defined + 1) (.mk .second [argument] state [] []) &&
      Op.scopedOf (defined + 2) stepOps)) = true
  simp only [Op.scoped, Region.scopedOf, List.all_cons, List.all_nil, Bool.and_true,
    decide_eq_true_eq, stepInScope, Bool.and_eq_true]
  omega

/-- The shape a forward fold builds: the list, the start, then one operation
naming both and holding one region over their pair. -/
theorem shaped_iterate (mnemonic : Mnemonic) (result element state : Ty)
    (attributes : List (String × Attr)) (valuesOps startOps stepOps : List Op)
    (valuesLevel startLevel stepResult next middle self final : Nat)
    (valuesInScope : Op.scopedOf next valuesOps = true)
    (valuesCount : middle = next + Op.levelsOf valuesOps) (valuesBound : valuesLevel < middle)
    (startInScope : Op.scopedOf middle startOps = true)
    (startCount : self = middle + Op.levelsOf startOps) (startBound : startLevel < self)
    (stepInScope : Op.scopedOf (self + 4) stepOps = true)
    (stepCount : final = self + 4 + Op.levelsOf stepOps) (stepBound : stepResult < final) :
    Shaped (valuesOps ++ startOps ++ [.mk mnemonic [startLevel, valuesLevel] result attributes
      [.mk (some (.product element state)) (.mk .first [self + 1] element [] [] ::
        .mk .second [self + 1] state [] [] :: stepOps) stepResult]]) self next final := by
  have body := scopedOf_projected element state stepOps (self + 1) (self + 2) (by omega)
    (by rw [show self + 2 + 2 = self + 4 by omega]; exact stepInScope)
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Op.levelsOf_append, Bool.and_eq_true]
    refine ⟨⟨valuesInScope, ?_⟩, ?_⟩
    · rw [← valuesCount]
      exact startInScope
    · rw [show next + (Op.levelsOf valuesOps + Op.levelsOf startOps) = self by omega]
      refine scopedOf_binder _ _ _ _ _ _ _ _ ?_ body ?_
      · intro operand member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> omega
      · simp only [Op.levelsOf, Op.levels, Region.levelsOf]
        omega
  · simp only [Op.levelsOf_append, levelsOf_binder]
    simp only [Op.levelsOf, Op.levels, Region.levelsOf]
    omega

/-- The shape a case builds: the scrutinee, then one operation naming its level
and holding two regions, the second starting where the first ended. -/
theorem shaped_case (mnemonic : Mnemonic) (result : Ty) (attributes : List (String × Attr))
    (left right : Ty) (scrutineeOps leftOps rightOps : List Op)
    (scrutineeLevel leftResult rightResult next self afterLeft final : Nat)
    (scrutineeInScope : Op.scopedOf next scrutineeOps = true)
    (scrutineeCount : self = next + Op.levelsOf scrutineeOps)
    (scrutineeBound : scrutineeLevel < self)
    (leftInScope : Op.scopedOf (self + 2) leftOps = true)
    (leftCount : afterLeft = self + 2 + Op.levelsOf leftOps) (leftBound : leftResult < afterLeft)
    (rightInScope : Op.scopedOf (afterLeft + 1) rightOps = true)
    (rightCount : final = afterLeft + 1 + Op.levelsOf rightOps)
    (rightBound : rightResult < final) :
    Shaped (scrutineeOps ++ [.mk mnemonic [scrutineeLevel] result attributes
      [.mk (some left) leftOps leftResult, .mk (some right) rightOps rightResult]])
      self next final := by
  refine ⟨?_, ?_, by omega⟩
  · simp only [Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨scrutineeInScope, ?_⟩
    rw [← scrutineeCount]
    exact scopedOf_case _ _ _ _ _ _ _ _ _ _ _ _ scrutineeBound leftInScope leftCount
      leftBound rightInScope (by omega)
  · simp only [Op.levelsOf_append, levelsOf_case]
    omega

theorem bounded_cons {scope : List Nat} {head next other : Nat}
    (headBound : head < other) (growth : next ≤ other)
    (bounded : ∀ level ∈ scope, level < next) :
    ∀ level ∈ head :: scope, level < other := by
  intro level member
  rcases List.mem_cons.mp member with rfl | inner
  · exact headBound
  · exact Nat.lt_of_lt_of_le (bounded level inner) growth

/-- The shape sequencing builds: two runs and no operation of their own. A
variable and a `bind` are the two constructors that emit nothing. -/
theorem shaped_sequence (leftOps rightOps : List Op) (level next middle final : Nat)
    (leftInScope : Op.scopedOf next leftOps = true)
    (leftCount : middle = next + Op.levelsOf leftOps)
    (rightInScope : Op.scopedOf middle rightOps = true)
    (rightCount : final = middle + Op.levelsOf rightOps) (bound : level < final) :
    Shaped (leftOps ++ rightOps) level next final := by
  refine ⟨?_, ?_, bound⟩
  · simp only [Op.scopedOf_append, Bool.and_eq_true]
    refine ⟨leftInScope, ?_⟩
    rw [← leftCount]
    exact rightInScope
  · simp only [Op.levelsOf_append]
    omega

/-! ### `emit` lowers to a well-formed module

One induction over `Phrase`, one shape per constructor. The seven refused
constructors are closed by their own `Lowerable` clause, and a `recur` lowers
only as the guarded loop. -/

/-- A forward fold whose list, start and step lower well formed lowers well
formed: the step's region binds the pair, its two projections, and the
continuation's slot, which nothing lowered reads. -/
theorem emitted_iterate {context : Ctx} {element state result after : Ty} {left right : Grade}
    {step : Code (state :: .arrow state (.thunk (Grade.join left right) result) :: element :: context)
      left after}
    {rest : Code (after :: state :: .arrow state (.thunk (Grade.join left right) result) ::
      element :: context) right result}
    {done : Val context (.arrow state (.thunk (Grade.join left right) result))}
    {values : Val context (.list element)} {start : Val context state}
    (valuesInduction : ∀ (scope : List Nat) (next : Nat), Lowerable values = true →
      context.length ≤ scope.length → (∀ level ∈ scope, level < next) →
        Emitted budget values scope next)
    (startInduction : ∀ (scope : List Nat) (next : Nat), Lowerable start = true →
      context.length ≤ scope.length → (∀ level ∈ scope, level < next) →
        Emitted budget start scope next)
    (stepInduction : ∀ (scope : List Nat) (next : Nat), Lowerable step = true →
      (state :: .arrow state (.thunk (Grade.join left right) result) :: element :: context).length ≤
        scope.length → (∀ level ∈ scope, level < next) → Emitted budget step scope next)
    (valuesLowered : values.lowered = true) (startLowered : start.lowered = true)
    (stepLowered : step.lowered = true) {scope : List Nat} {next : Nat}
    (long : context.length ≤ scope.length) (bounded : ∀ level ∈ scope, level < next) :
    Emitted budget (Phrase.force
      (.app (.listFold (.lam (.lam (.lam (.thunk (.bind step rest))))) done values) start))
      scope next := by
  have valuesEmitted := valuesInduction scope next (lowerable_of_lowered _ valuesLowered) long bounded
  have valuesGrowth := valuesEmitted.growth
  have startEmitted := startInduction scope (emit budget values scope next).2.2
    (lowerable_of_lowered _ startLowered) long
    (fun level member => Nat.lt_of_lt_of_le (bounded level member) valuesGrowth)
  have startGrowth := startEmitted.growth
  have stepEmitted := stepInduction
    (((emit budget start scope (emit budget values scope next).2.2).2.2 + 3) :: 0 ::
      ((emit budget start scope (emit budget values scope next).2.2).2.2 + 2) :: scope)
    ((emit budget start scope (emit budget values scope next).2.2).2.2 + 4)
    (lowerable_of_lowered _ stepLowered) (by simp only [List.length_cons]; omega)
    (bounded_cons (by omega) (by omega)
      (bounded_cons (other := (emit budget start scope (emit budget values scope next).2.2).2.2 + 4)
        (by omega) (by omega)
        (bounded_cons (other := (emit budget start scope (emit budget values scope next).2.2).2.2 + 4)
          (by omega) (by omega) bounded)))
  simp only [Emitted, emit, Bounded]
  exact shaped_iterate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valuesEmitted.1 valuesEmitted.2.1
    valuesEmitted.2.2 startEmitted.1 startEmitted.2.1 startEmitted.2.2 stepEmitted.1
    stepEmitted.2.1 stepEmitted.2.2

/-- `emit` lowers the whole lowered fragment to a well-formed module. A child
that `Lowerable` asks to be admitted is lowerable too, by
`lowerable_of_lowered`, so one induction covers both. A loop's region is its
attempt's lowering one level past the loop's own, and the attempt may hold
loops of its own. -/
@[trust_claim] theorem emit_lowerable_scoped {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) :
    ∀ (scope : List Nat) (next : Nat), Lowerable phrase = true →
      context.length ≤ scope.length → (∀ level ∈ scope, level < next) →
      Emitted budget phrase scope next := by
  induction phrase using Phrase.loop_induction with
  | var bound =>
      intro scope next _ long bounded
      refine ⟨rfl, by simp [emit, Op.levelsOf], ?_⟩
      show Nat.lt _ _
      simp only [emit]
      have inRange : varIndex bound < scope.length :=
        Nat.lt_of_lt_of_le (varIndex_lt bound) long
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inRange]
      exact bounded _ (List.getElem_mem inRange)
  | listNil | unit | bool _ | atom _ | nat _ | real _ | nnrat _ | positive _ | interval _ =>
      intro scope next _ _ _
      simp only [Emitted, emit, Bounded]
      exact shaped_literal _ _ _ _
  | literal form value =>
      intro scope next lowerable _ _
      cases form with
      | index shape =>
          simp only [Emitted, emit, literalOps, Bounded]
          exact shaped_index shape value next
      | tensor =>
          simp only [Emitted, emit, literalOps, Bounded]
          exact shaped_literal _ _ _ _
  | nullary op =>
      intro scope next _ _ _
      cases op
      have literal := shaped_literal .real .real (rational 0) next
      simp only [Emitted, emit, nullaryOps, Bounded]
      exact shaped_one _ _ _ _ _ _ _ literal.1 literal.2.1 literal.2.2
  | atomEq left right leftInduction rightInduction
  | indexEq left right leftInduction rightInduction
  | indexArith _ left right leftInduction rightInduction
  | pair left right leftInduction rightInduction
  | listCons left right leftInduction rightInduction
  | binary _ left right leftInduction rightInduction
  | app left right leftInduction rightInduction
  | tensorIndex left right leftInduction rightInduction =>
      intro scope next admitted long bounded
      have leftEmitted := leftInduction scope next
        (lowerable_of_lowered _ (Pure.left admitted)) long bounded
      have rightEmitted := rightInduction scope _
        (lowerable_of_lowered _ (Pure.right admitted)) long
        (bounded_of_le leftEmitted.growth bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_two _ _ _ _ _ _ _ _ _ _ leftEmitted.1 leftEmitted.2.1 leftEmitted.2.2
        rightEmitted.1 rightEmitted.2.1 rightEmitted.2.2
  | unary _ child induction =>
      intro scope next admitted long bounded
      have childEmitted := induction scope next
        (lowerable_of_lowered _ admitted) long bounded
      simp only [Emitted, emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | reduce _ _ child induction
  | listView child induction | ret child induction
  | realFn _ child induction =>
      intro scope next admitted long bounded
      have childEmitted := induction scope next (lowerable_of_lowered _ admitted) long bounded
      simp only [Emitted, emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | projectFirst child induction | projectSecond child induction | inl child induction
  | inr child induction =>
      intro scope next admitted long bounded
      have childEmitted := induction scope next
        (lowerable_of_lowered _ (Pure.right (Pure.right admitted))) long bounded
      simp only [Emitted, emit, Bounded]
      exact shaped_one _ _ _ _ _ _ _ childEmitted.1 childEmitted.2.1 childEmitted.2.2
  | ite condition onTrue onFalse conditionInduction trueInduction falseInduction
  | listFold condition onTrue onFalse conditionInduction trueInduction falseInduction =>
      intro scope next admitted long bounded
      have conditionEmitted := conditionInduction scope next
        (lowerable_of_lowered _ (Pure.left admitted)) long bounded
      have trueEmitted := trueInduction scope _
        (lowerable_of_lowered _ (Pure.left (Pure.right admitted))) long
        (bounded_of_le conditionEmitted.growth bounded)
      have falseEmitted := falseInduction scope _
        (lowerable_of_lowered _ (Pure.right (Pure.right admitted))) long
        (bounded_of_le (Nat.le_trans conditionEmitted.growth trueEmitted.growth) bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_three _ _ _ _ _ _ _ _ _ _ _ _ _ conditionEmitted.1 conditionEmitted.2.1
        conditionEmitted.2.2 trueEmitted.1 trueEmitted.2.1 trueEmitted.2.2
        falseEmitted.1 falseEmitted.2.1 falseEmitted.2.2
  | lam body induction =>
      intro scope next admitted long bounded
      have bodyEmitted := induction ((next + 1) :: scope) (next + 2)
        (lowerable_of_lowered _ (Pure.right (Pure.right admitted))) (Nat.succ_le_succ long)
        (bounded_cons (by omega) (by omega) bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_binder _ _ _ _ _ _ _ _ bodyEmitted.1 bodyEmitted.2.1 bodyEmitted.2.2
  | tabulate body induction =>
      intro scope next admitted long bounded
      have bodyEmitted := induction ((next + 1) :: scope) (next + 2)
        (lowerable_of_lowered _ admitted)
        (Nat.succ_le_succ long) (bounded_cons (by omega) (by omega) bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_binder _ _ _ _ _ _ _ _ bodyEmitted.1 bodyEmitted.2.1 bodyEmitted.2.2
  | valueSumCases scrutinee onLeft onRight scrutineeInduction leftInduction rightInduction =>
      intro scope next admitted long bounded
      have scrutineeEmitted := scrutineeInduction scope next
        (lowerable_of_lowered _ (Pure.left admitted)) long bounded
      have leftEmitted := leftInduction (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2)
          (lowerable_of_lowered _ (Pure.left (Pure.right admitted)))
        (Nat.succ_le_succ long)
        (bounded_cons (by omega) (Nat.le_trans scrutineeEmitted.growth (by omega)) bounded)
      have rightEmitted := rightInduction
        ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
        ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)
        (lowerable_of_lowered _ (Pure.right (Pure.right admitted))) (Nat.succ_le_succ long)
        (bounded_cons (by omega)
          (Nat.le_trans scrutineeEmitted.growth
            (Nat.le_trans (by omega) (Nat.le_trans leftEmitted.growth (by omega)))) bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scrutineeEmitted.1 scrutineeEmitted.2.1
        scrutineeEmitted.2.2 leftEmitted.1 leftEmitted.2.1 leftEmitted.2.2
        rightEmitted.1 rightEmitted.2.1 rightEmitted.2.2
  | prim primitive arguments induction =>
      intro scope next admitted long bounded
      have lowered : arguments.lowered = true := by
        simpa [Lowerable, Phrase.lowered] using admitted
      have argumentsEmitted := induction scope next
        (lowerable_of_lowered _ lowered) long bounded
      have listed := argumentsEmitted.2.2
      simp only [Bounded, List.all_eq_true, decide_eq_true_eq] at listed
      cases primitive <;>
        simp only [Emitted, emit, Bounded, primOps] <;>
        exact shaped_arguments _ _ _ _ _ _ _ argumentsEmitted.1 argumentsEmitted.2.1 listed
  | argsNil =>
      intro scope next _ _ _
      exact ⟨rfl, by simp [emit, Op.levelsOf], by simp [emit, Bounded]⟩
  | argsCons first rest firstInduction restInduction =>
      intro scope next admitted long bounded
      have firstEmitted := firstInduction scope next
        (lowerable_of_lowered _ (Pure.left admitted)) long bounded
      have restEmitted := restInduction scope _ (lowerable_of_lowered _ (Pure.right admitted)) long
        (bounded_of_le firstEmitted.growth bounded)
      refine ⟨?_, ?_, ?_⟩
      · simp only [emit, Op.scopedOf_append, Bool.and_eq_true]
        refine ⟨firstEmitted.1, ?_⟩
        rw [← firstEmitted.2.1]
        exact restEmitted.1
      · have firstCount := firstEmitted.2.1
        have restCount := restEmitted.2.1
        show (emit budget rest scope (emit budget first scope next).2.2).2.2 =
          next + Op.levelsOf ((emit budget first scope next).2.1 ++
            (emit budget rest scope (emit budget first scope next).2.2).2.1)
        rw [Op.levelsOf_append]
        omega
      · simp only [emit, Bounded, List.all_cons, List.all_eq_true, Bool.and_eq_true]
        have firstBound : Nat.lt (emit budget first scope next).1 (emit budget first scope next).2.2 :=
          firstEmitted.2.2
        have listed := restEmitted.2.2
        simp only [Bounded, List.all_eq_true, decide_eq_true_eq] at listed
        exact ⟨decide_eq_true (Nat.lt_of_lt_of_le firstBound restEmitted.growth),
          fun level member => decide_eq_true (listed level member)⟩
  | bind source body sourceInduction bodyInduction returnedInduction =>
      intro scope next lowerable long bounded
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      have ordinary (miss : RePPL.Distributions.Categorical.call? (.bind source body) = none) :
          Emitted budget (.bind source body) scope next := by
        have sourceEmitted := sourceInduction scope next lowerable.1 long bounded
        have bodyEmitted := bodyInduction ((emit budget source scope next).1 :: scope)
          (emit budget source scope next).2.2 lowerable.2 (Nat.succ_le_succ long)
          (bounded_cons sourceEmitted.2.2 sourceEmitted.growth bounded)
        simp only [Emitted, emit_bind_of_miss _ _ _ miss, Bounded]
        exact shaped_sequence _ _ _ _ _ _ sourceEmitted.1 sourceEmitted.2.1 bodyEmitted.1
          bodyEmitted.2.1 bodyEmitted.2.2
      cases source with
      | ret weights =>
          cases found : RePPL.Distributions.Categorical.tail? body with
          | none => exact ordinary (by simp [RePPL.Distributions.Categorical.call?, found])
          | some tail =>
              have weightsNative : Native weights := lowerable.1
              have weightsEmitted := returnedInduction scope next
                (lowerable_of_lowered weights weightsNative) long bounded
              simp only [Emitted, emit_bind_of_tail _ _ _ tail found, Bounded]
              exact shaped_one _ _ _ _ _ _ _ weightsEmitted.1 weightsEmitted.2.1
                weightsEmitted.2.2
      | _ => exact ordinary (by (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›))
  | sumCases scrutinee onLeft onRight scrutineeInduction leftInduction rightInduction =>
      intro scope next lowerable long bounded
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      have scrutineeEmitted := scrutineeInduction scope next
        (lowerable_of_lowered _ lowerable.1) long bounded
      have leftEmitted := leftInduction (((emit budget scrutinee scope next).2.2 + 1) :: scope)
        ((emit budget scrutinee scope next).2.2 + 2) lowerable.2.1 (Nat.succ_le_succ long)
        (bounded_cons (by omega) (Nat.le_trans scrutineeEmitted.growth (by omega)) bounded)
      have rightEmitted := rightInduction
        ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.2 :: scope)
        ((emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
          ((emit budget scrutinee scope next).2.2 + 2)).2.2 + 1)
        lowerable.2.2 (Nat.succ_le_succ long)
        (bounded_cons (by omega)
          (Nat.le_trans scrutineeEmitted.growth
            (Nat.le_trans (by omega) (Nat.le_trans leftEmitted.growth (by omega)))) bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_case _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ scrutineeEmitted.1 scrutineeEmitted.2.1
        scrutineeEmitted.2.2 leftEmitted.1 leftEmitted.2.1 leftEmitted.2.2
        rightEmitted.1 rightEmitted.2.1 rightEmitted.2.2
  | vmap values body valuesInduction bodyInduction =>
      intro scope next lowerable long bounded
      simp only [Lowerable, Bool.and_eq_true] at lowerable
      have valuesEmitted := valuesInduction scope next
        (lowerable_of_lowered _ lowerable.1) long bounded
      have bodyEmitted := bodyInduction (((emit budget values scope next).2.2 + 1) :: scope)
        ((emit budget values scope next).2.2 + 2) lowerable.2 (Nat.succ_le_succ long)
        (bounded_cons (by omega) (Nat.le_trans valuesEmitted.growth (by omega)) bounded)
      simp only [Emitted, emit, Bounded]
      exact shaped_mapped _ _ _ _ _ _ _ _ _ _ _ valuesEmitted.1 valuesEmitted.2.1
        valuesEmitted.2.2 bodyEmitted.1 bodyEmitted.2.1 bodyEmitted.2.2
  | recur body _ sourceInduction =>
      intro scope next lowerable long bounded
      cases body with
      | bind source continuation =>
          simp only [Lowerable, Bool.and_eq_true] at lowerable
          have sourceEmitted := sourceInduction (0 :: scope) (next + 1)
            lowerable.2.2.1 (Nat.succ_le_succ long)
            (bounded_cons (by omega) (by omega) bounded)
          have shape : emit budget (Phrase.recur (Phrase.bind source continuation)) scope next =
              (next, [.mk .loop [] _ [("bound", .int budget)]
                  [.mk none (emit budget source (0 :: scope) (next + 1)).2.1
                    (emit budget source (0 :: scope) (next + 1)).1]],
                (emit budget source (0 :: scope) (next + 1)).2.2) := rfl
          unfold Emitted at sourceEmitted ⊢
          rw [shape]
          rcases found : emit budget source (0 :: scope) (next + 1) with ⟨level, ops, final⟩
          rw [found] at sourceEmitted
          obtain ⟨wellScoped, count, below⟩ := sourceEmitted
          have below : Nat.lt level final := below
          simp only at wellScoped count ⊢
          refine ⟨?_, ?_, ?_⟩
          · simp only [Op.scopedOf, Op.scoped, Region.scopedOf, Region.scoped, List.all_nil,
              Option.isSome_none, Bool.true_and, Bool.and_true, Bool.and_eq_true,
              decide_eq_true_eq, Bool.false_eq_true, ite_false, Nat.add_zero]
            refine ⟨wellScoped, ?_⟩
            rw [count] at below
            exact below
          · simp only [Op.levelsOf, Op.levels, Region.levelsOf, Region.levels,
              Option.isSome_none, Bool.false_eq_true, ite_false]
            omega
          · show Nat.lt next final
            rw [count]
            show next < next + 1 + Op.levelsOf ops
            omega
      | _ => simp [Lowerable] at lowerable
  | force value _ iterated =>
      intro scope next lowerable long bounded
      cases_iterate value as step rest done values start then
        obtain ⟨startInduction, valuesInduction, stepInduction⟩ := iterated
        obtain ⟨_, _, _, startLowered, _, valuesLowered, _, _, _, stepLowered, _⟩ :=
          lowerable_iterate lowerable
        exact emitted_iterate valuesInduction startInduction stepInduction valuesLowered
          startLowered stepLowered long bounded
      else simp [Lowerable, IsForwardFold, IsFoldChain, IsFoldCons, IsFoldStep, UnderLam,
        UnderThunk] at lowerable
  | lift _ _ | score _ | normalize _ | superpose _ _ _ | mem _ _ _ | thunk _ _ =>
      intro _ _ lowerable _ _
      simp [Lowerable, Phrase.lowered] at lowerable

/-- Every lowered phrase lowers to a well-formed module. -/
@[trust_claim] theorem emit_scoped {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment)
    (scope : List Nat) (next : Nat) (lowered : phrase.lowered = true)
    (long : context.length ≤ scope.length) (bounded : ∀ level ∈ scope, level < next) :
    Emitted budget phrase scope next :=
  emit_lowerable_scoped phrase scope next (lowerable_of_lowered phrase lowered) long bounded

/-- A fused library call keeps the generic scope and counter discipline. -/
@[trust_claim] theorem emit_categorical_scoped {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) (scope : List Nat) (next : Nat)
    (native : Native weights) (long : context.length ≤ scope.length)
    (bounded : ∀ level ∈ scope, level < next) :
    Emitted budget (RePPL.Distributions.Categorical.code count weights) scope next :=
  emit_scoped _ scope next ((categorical_lowered weights).trans native) long bounded

/-! ### The lowered module

`lowerModule` starts its counter at one, because the writer wraps the entry
region in a `church.program` operation and that operation takes level zero. -/

@[trust_claim] theorem lowerModule_moduleOf {result : Ty} (code : ⊢ Prob result)
    (lowered : code.lowered = true) : lowerModule code = some (moduleOf 0 code) := by
  simp only [lowerModule, moduleOf, lowered, ite_eq_left]

/-- Every operand of a lowered module names a level an earlier operation
defined, and the counter advanced by exactly the levels those operations
spend. -/
@[trust_claim] theorem moduleOf_scoped {result : Ty} (code : ⊢ Prob result)
    (lowerable : Lowerable code = true) : (moduleOf budget code).scoped = true := by
  have emitted := emit_lowerable_scoped (budget := budget) code [] 1 lowerable (by simp) (by simp)
  simp only [Module.scoped, moduleOf, Region.scoped, Option.isSome_none, Bool.and_eq_true,
    decide_eq_true_eq, Bool.false_eq_true, ite_false, Nat.add_zero]
  refine ⟨emitted.1, ?_⟩
  have count := emitted.2.1
  have bound : Nat.lt (emit budget code [] 1).1 (emit budget code [] 1).2.2 := emitted.2.2
  rw [count] at bound
  exact bound

/-- An open program's module is scoped from its argument's level. -/
@[trust_claim] theorem moduleAt_scoped {argument result : Ty} (code : [argument] ⊢ Prob result)
    (lowerable : Lowerable code = true) : (moduleAt budget code).scoped = true := by
  have emitted := emit_lowerable_scoped (budget := budget) code [1] 2 lowerable (by simp)
    (by simp)
  simp only [Module.scoped, moduleAt, Region.scoped, Option.isSome_some, Bool.and_eq_true,
    decide_eq_true_eq, ite_true]
  refine ⟨emitted.1, ?_⟩
  have count := emitted.2.1
  have bound : Nat.lt (emit budget code [1] 2).1 (emit budget code [1] 2).2.2 := emitted.2.2
  rw [count] at bound
  exact bound

@[trust_claim] theorem lowerModule_scoped {result : Ty} (code : ⊢ Prob result)
    {module : Module} (lowered : lowerModule code = some module) : module.scoped = true := by
  by_cases native : code.lowered = true
  · rw [lowerModule_moduleOf code native] at lowered
    rw [← Option.some.inj lowered]
    exact moduleOf_scoped (budget := 0) code (lowerable_of_lowered code native)
  · simp only [Bool.not_eq_true] at native
    simp [lowerModule, native] at lowered

/-- A program lowers to its prepared code's module exactly when that code is
lowerable. -/
theorem lowerWithin_prepared (budget : Nat) {result : Ty} (code : ⊢ Prob result) :
    lowerWithin budget code =
      if Lowerable (Region.prepareRegions code) = true then
        some (moduleOf budget (Region.prepareRegions code))
      else none :=
  rfl

theorem lowerWithinAt_prepared (budget : Nat) {argument result : Ty}
    (code : [argument] ⊢ Prob result) :
    lowerWithinAt budget code =
      if Lowerable (Region.prepareRegions code) = true then
        some (moduleAt budget (Region.prepareRegions code))
      else none :=
  rfl

/-- A program lowers exactly when its prepared code is lowerable; asking does
not emit the module. -/
@[trust_claim] theorem lowerWithin_isSome (budget : Nat) {result : Ty} (code : ⊢ Prob result) :
    (lowerWithin budget code).isSome = Lowerable (Region.prepareRegions code) := by
  rw [lowerWithin_prepared]
  cases Lowerable (Region.prepareRegions code) <;> rfl

@[trust_claim] theorem lowerWithinAt_isSome (budget : Nat) {argument result : Ty}
    (code : [argument] ⊢ Prob result) :
    (lowerWithinAt budget code).isSome = Lowerable (Region.prepareRegions code) := by
  rw [lowerWithinAt_prepared]
  cases Lowerable (Region.prepareRegions code) <;> rfl

/-- A program whose prepared code is lowerable lowers to that code's module. -/
@[trust_claim] theorem lowerWithin_prepare (budget : Nat) {result : Ty} (code : ⊢ Prob result)
    (lowerable : Lowerable (Thunk.prepare code) = true) :
    lowerWithin budget code = some (moduleOf budget (Thunk.prepare code)) := by
  simp only [lowerWithin_prepared, Region.prepareRegions_of_lowerable lowerable, lowerable,
    ite_true]

@[trust_claim] theorem lowerWithinAt_prepare (budget : Nat) {argument result : Ty}
    (code : [argument] ⊢ Prob result) (lowerable : Lowerable (Thunk.prepare code) = true) :
    lowerWithinAt budget code = some (moduleAt budget (Thunk.prepare code)) := by
  simp only [lowerWithinAt_prepared, Region.prepareRegions_of_lowerable lowerable, lowerable,
    ite_true]

@[trust_claim] theorem lowerWithin_moduleOf (budget : Nat) {result : Ty} (code : ⊢ Prob result)
    (lowerable : Lowerable code = true) :
    lowerWithin budget code = some (moduleOf budget code) := by
  have prepared := lowerWithin_prepare budget code
    ((Thunk.prepare_of_lowerable lowerable).symm ▸ lowerable)
  rwa [Thunk.prepare_of_lowerable lowerable] at prepared

@[trust_claim] theorem lowerWithinAt_moduleAt (budget : Nat) {argument result : Ty}
    (code : [argument] ⊢ Prob result) (lowerable : Lowerable code = true) :
    lowerWithinAt budget code = some (moduleAt budget code) := by
  have prepared := lowerWithinAt_prepare budget code
    ((Thunk.prepare_of_lowerable lowerable).symm ▸ lowerable)
  rwa [Thunk.prepare_of_lowerable lowerable] at prepared

/-- Every module the loop-carrying lowering produces is well formed. -/
@[trust_claim] theorem lowerWithin_scoped (budget : Nat) {result : Ty} (code : ⊢ Prob result)
    {module : Module} (lowered : lowerWithin budget code = some module) :
    module.scoped = true := by
  rw [lowerWithin_prepared] at lowered
  split at lowered
  · next lowerable =>
      rw [← Option.some.inj lowered]
      exact moduleOf_scoped (Region.prepareRegions code) lowerable
  · cases lowered

@[trust_claim] theorem lowerWithinAt_scoped (budget : Nat) {argument result : Ty}
    (code : [argument] ⊢ Prob result) {module : Module}
    (lowered : lowerWithinAt budget code = some module) : module.scoped = true := by
  rw [lowerWithinAt_prepared] at lowered
  split at lowered
  · next lowerable =>
      rw [← Option.some.inj lowered]
      exact moduleAt_scoped (Region.prepareRegions code) lowerable
  · cases lowered

end RePPL.Choir
