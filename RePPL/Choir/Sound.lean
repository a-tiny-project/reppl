import RePPL.Choir.Sound.Draw
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! Every phrase's lowering is sound.

The induction over computations, on top of the value induction and the draw
fragment, and the module theorems it delivers: a lowered module's measure, read
back, is related to the finite output graph's, and at an arrow-free result type
it is that measure decoded.

The case, the bind and the map are lemmas of their own, `realizes_case`,
`realizes_bind` and `realizes_vmap`. Each is stated against whatever measure its
parts realize from a `Placed` start, not against the finite graph's table, so a
part that is a guarded loop can supply one too.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open RePPL.Distributions
open Problib.Probability

/-- A level that reads at one type reads at no other. -/
theorem read_other {store : Store} {level : Nat} {ty other : Ty} {value : Value ty}
    (read : store.read level ty = some value) (different : other ≠ ty) :
    store.read level other = none := by
  unfold Store.read at read ⊢
  cases found : store level with
  | none => rfl
  | some entry =>
      rw [found] at read
      dsimp only at read ⊢
      split at read
      · rename_i same
        exact dite_eq_right fun again => different (again.symm.trans same)
      · cases read

-- The attempt budget every `church.loop` of one lowering carries.
variable {budget : Nat}

/-- A code realizes its measure `mu` at every placement in one environment. -/
abbrev RealizesAt (budget : Nat) {context : Ctx} {grade : Grade} {ty : Ty}
    (code : Code context grade ty) (environment : Env Finite.base context)
    (mu : Finite.Table (ty.denote Finite.base)) : Prop :=
  ∀ (scope : List Nat) (next : Nat) (store : Store),
    Placed scope next store environment → Realizes budget code scope next store mu

/-- A region whose body is a code placed at the region's block argument runs to
answers linked to what that code realizes. The argument takes a level past the
frame, and the body starts one level above it, as `runRegion` runs every region
that has an argument. `church.case` runs one such region and `church.vmap` one
per index. -/
theorem region_linked {context : Ctx} {argument result : Ty} {grade : Grade}
    {code : Code (argument :: context) grade result} {scope : List Nat} {next level : Nat}
    {store final : Store} {environment : Env Finite.base context}
    {carried : Value argument} {value : argument.denote Finite.base}
    {mu : Finite.Table (result.denote Finite.base)}
    (realizes : RealizesAt budget code (value, environment) mu)
    (placed : Placed scope next store environment) (grown : Extends store final next)
    (above : next ≤ level) (related : Related argument carried value) :
    ∃ answers, runRegion final level
        (.mk (some argument) (emit budget code (level :: scope) (level + 1)).2.1
          (emit budget code (level :: scope) (level + 1)).1) ⟨argument, carried⟩ result
        = some answers ∧ Linked (Related result) answers mu := by
  obtain ⟨measure, ran, _, reaches, relatedStores⟩ :=
    realizes (level :: scope) (level + 1) _ (placed.cons grown above related)
  obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence ran
  refine ⟨answersOf result _ stored, ?_,
    linked_of_same (answersOf_same storedSame) (linked_answersOf reaches relatedStores)⟩
  rw [runRegion]
  simp only [Region.body, Region.result]
  rw [storedRan, Option.bind_some]
  exact bindTable?_answersOf (readable_of_same storedSame (readable_of_reaches reaches))

/-- A case realizes what the branch its scrutinee selects realizes. The left
region takes the payload one level past the case's own, the right one past the
left region, and both finish by writing the answer at the case's level. -/
theorem realizes_case {context : Ctx} {left right result : Ty} {grade : Grade}
    (scrutinee : context ⊢ left ⊕ right) (onLeft : Code (left :: context) grade result)
    (onRight : Code (right :: context) grade result) (pure : Native scrutinee)
    (scrutineeSound : Sound budget scrutinee) (leftLowerable : Lowerable onLeft = true)
    {scope : List Nat} {next : Nat} {store : Store} {environment : Env Finite.base context}
    {mu : Finite.Table (result.denote Finite.base)}
    (placed : Placed scope next store environment)
    (leftRealizes : ∀ value, scrutinee.eval Finite.base (Native.pure pure) environment = .inl value →
      RealizesAt budget onLeft (value, environment) mu)
    (rightRealizes : ∀ value, scrutinee.eval Finite.base (Native.pure pure) environment = .inr value →
      RealizesAt budget onRight (value, environment) mu) :
    Realizes budget (Code.sumCases scrutinee onLeft onRight) scope next store mu := by
  obtain ⟨final, carried, ran, read, related, grown⟩ :=
    scrutineeSound pure scope next store environment placed.long placed.fresh placed.agrees
  have emitted := emit_scoped (budget := budget) scrutinee scope next pure placed.long
    placed.fresh
  have leftEmitted := emit_lowerable_scoped (budget := budget) onLeft
    (((emit budget scrutinee scope next).2.2 + 1) :: scope)
    ((emit budget scrutinee scope next).2.2 + 2) leftLowerable
    (by simpa using Nat.succ_le_succ placed.long)
    (by
      intro level member
      have := emitted.growth
      rcases List.mem_cons.mp member with rfl | tail
      · omega
      · have := placed.fresh level tail
        omega)
  simp only [Realizes, emit]
  cases carried with
  | inl stored =>
      cases semantic : scrutinee.eval Finite.base (Native.pure pure) environment with
      | inr _ => rw [semantic] at related; exact related.elim
      | inl value =>
          rw [semantic] at related
          obtain ⟨answers, region, linked⟩ := region_linked (leftRealizes value semantic)
            placed grown (Nat.le_succ_of_le emitted.growth) related
          refine realizes_answers (emit_quiet scrutinee scope next) ran grown emitted.2.1
            (fun rest => ?_) linked
          simp only [runOps, Region.argument, read, Option.bind_some, region, Op.levels,
            Region.levelsOf, Nat.add_zero, Nat.add_assoc]
  | inr stored =>
      cases semantic : scrutinee.eval Finite.base (Native.pure pure) environment with
      | inl _ => rw [semantic] at related; exact related.elim
      | inr value =>
          rw [semantic] at related
          obtain ⟨answers, region, linked⟩ := region_linked (rightRealizes value semantic)
            (level := (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
              ((emit budget scrutinee scope next).2.2 + 2)).2.2)
            placed grown (by have := emitted.growth; have := leftEmitted.growth; omega) related
          refine realizes_answers (emit_quiet scrutinee scope next) ran grown emitted.2.1
            (fun rest => ?_) linked
          have count := leftEmitted.2.1
          simp only [runOps, Region.argument, read, Option.bind_some, Region.levels,
            Option.isSome_some, ite_true]
          rw [show (emit budget scrutinee scope next).2.2 + 1 +
              (1 + Op.levelsOf (emit budget onLeft
                (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                ((emit budget scrutinee scope next).2.2 + 2)).2.1)
            = (emit budget onLeft (((emit budget scrutinee scope next).2.2 + 1) :: scope)
                ((emit budget scrutinee scope next).2.2 + 2)).2.2 by omega,
            region, Option.bind_some]
          simp only [Op.levels, Region.levelsOf, Region.levels, Option.isSome_some, ite_true,
            Nat.add_zero, Nat.add_assoc]

/-- A bind realizes its source's measure bound to the body's. The body is placed
at the level its source wrote, from each store the source reached, and realizes
the kernel there at every value the source carries. -/
theorem realizes_bind {context : Ctx} {first result : Ty} {leftGrade rightGrade : Grade}
    (source : Code context leftGrade first) (body : Code (first :: context) rightGrade result)
    (miss : Categorical.call? (.bind source body) = none)
    (lowerable : Lowerable source = true)
    {scope : List Nat} {next : Nat} {store : Store} {environment : Env Finite.base context}
    {sourceMu : Finite.Table (first.denote Finite.base)}
    {continuation : first.denote Finite.base → Finite.Table (result.denote Finite.base)}
    (placed : Placed scope next store environment)
    (sourceRealizes : Realizes budget source scope next store sourceMu)
    (bodyRealizes : ∀ value, Supported sourceMu value →
      RealizesAt budget body (value, environment) (continuation value)) :
    Realizes budget (Code.bind source body) scope next store (sourceMu.bind continuation) := by
  obtain ⟨sourceStores, sourceSeq, sourceGrown, sourceReaches, sourceRelated⟩ := sourceRealizes
  have sourceEmitted := emit_lowerable_scoped (budget := budget) source scope next lowerable
    placed.long placed.fresh
  have bodyAt : ∀ row ∈ sourceStores.weights, ∃ value, Supported sourceMu value ∧
      Realizes budget body ((emit budget source scope next).1 :: scope)
        (emit budget source scope next).2.2 row.1 (continuation value) := by
    intro row member
    obtain ⟨carried, value, read, related, supported⟩ := sourceReaches row member
    exact ⟨value, supported, bodyRealizes value supported _ _ _
      (placed.bind (sourceGrown row member) sourceEmitted.growth sourceEmitted.2.2 read related)⟩
  refine ⟨Finite.Table.bind sourceStores
      (fun mid => runOpsOr mid (emit budget source scope next).2.2
        (emit budget body ((emit budget source scope next).1 :: scope)
          (emit budget source scope next).2.2).2.1), ?_, ?_, ?_, ?_⟩
  · intro rest kernel each
    simp only [emit_bind_of_miss _ _ _ miss] at each ⊢
    rw [List.append_assoc]
    -- From each store the source reaches, the body and everything after it run to
    -- the body's stores bound to the kernel, up to the reals the weights denote.
    have bodyRuns : ∀ row ∈ sourceStores.weights, ∃ ran,
        runOps row.1 (next + Op.levelsOf (emit budget source scope next).2.1)
          ((emit budget body ((emit budget source scope next).1 :: scope)
            (emit budget source scope next).2.2).2.1 ++ rest) = some ran ∧
        Finite.Table.Same ran
          ((runOpsOr row.1 (emit budget source scope next).2.2
            (emit budget body ((emit budget source scope next).1 :: scope)
              (emit budget source scope next).2.2).2.1).bind kernel) := by
      intro row member
      obtain ⟨_, _, bodyStores, bodySeq, _, _, _⟩ := bodyAt row member
      obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence bodySeq
      have identified := runOpsOr_of_runOps storedRan
      rw [← sourceEmitted.2.1]
      obtain ⟨ran, found, same⟩ := bodySeq rest kernel fun inner inside => by
        obtain ⟨twin, twinIn, name⟩ := storedSame.symm.mem inside
        rw [← identified] at twinIn
        obtain ⟨weight, carriedRow⟩ :=
          mem_bind_of_mem (fun mid => runOpsOr mid (emit budget source scope next).2.2
              (emit budget body ((emit budget source scope next).1 :: scope)
                (emit budget source scope next).2.2).2.1)
            sourceStores.weights row member twin twinIn
        have step := each (twin.1, weight) carriedRow
        simp only [Op.levelsOf_append, ← Nat.add_assoc] at step
        rw [← sourceEmitted.2.1, name] at step
        exact step
      refine ⟨ran, found, same.trans ?_⟩
      rw [identified]
      exact (Finite.Table.Same.bind storedSame fun _ _ => Finite.Table.Same.refl _).symm
    obtain ⟨ran, found, same⟩ := sourceSeq _
      (fun mid => runOpsOr mid (next + Op.levelsOf (emit budget source scope next).2.1)
        ((emit budget body ((emit budget source scope next).1 :: scope)
          (emit budget source scope next).2.2).2.1 ++ rest))
      (fun row member => by
        obtain ⟨_, found, _⟩ := bodyRuns row member
        rw [found, runOpsOr_of_runOps found])
    refine ⟨ran, found, same.trans ?_⟩
    refine (Finite.Table.Same.bind (Finite.Table.Same.refl sourceStores)
      fun row member => ?_).trans (Finite.Table.Same.bind_assoc sourceStores _ kernel).symm
    obtain ⟨_, found, same⟩ := bodyRuns row member
    rw [runOpsOr_of_runOps found]
    exact same
  · refine mem_bind _ (fun reached => Extends store reached next) sourceStores.weights ?_
    intro row member inner inside
    obtain ⟨_, _, bodyStores, bodySeq, bodyGrown, _, _⟩ := bodyAt row member
    obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence bodySeq
    rw [runOpsOr_of_runOps storedRan] at inside
    obtain ⟨twin, twinIn, name⟩ := storedSame.mem inside
    rw [← name]
    exact extends_trans sourceEmitted.growth (sourceGrown row member) (bodyGrown twin twinIn)
  · simp only [emit_bind_of_miss _ _ _ miss]
    refine mem_bind _ (fun reached : Store => ∃ (carried : Value result)
      (semantic : result.denote Finite.base),
        reached.read (emit budget body ((emit budget source scope next).1 :: scope)
          (emit budget source scope next).2.2).1 result = some carried ∧
        Related result carried semantic ∧ Supported (sourceMu.bind continuation) semantic)
      sourceStores.weights ?_
    intro row member inner inside
    obtain ⟨_, supported, bodyStores, bodySeq, _, bodyReaches, _⟩ := bodyAt row member
    obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence bodySeq
    rw [runOpsOr_of_runOps storedRan] at inside
    obtain ⟨twin, twinIn, name⟩ := storedSame.mem inside
    rw [← name]
    obtain ⟨answer, semantic, answerRead, answerPair, answerSupported⟩ :=
      bodyReaches twin twinIn
    exact ⟨answer, semantic, answerRead, answerPair, supported_bind supported answerSupported⟩
  · simp only [emit_bind_of_miss _ _ _ miss]
    intro atStored atSemantic agreement
    rw [Finite.Table.integral_bind, Finite.Table.integral_bind]
    refine sourceRelated _ _ fun mid grownMid carried value supported read pair => ?_
    obtain ⟨bodyStores, bodySeq, _, _, bodyRelated⟩ := bodyRealizes value supported _ _ _
      (placed.bind grownMid sourceEmitted.growth sourceEmitted.2.2 read pair)
    obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence bodySeq
    rw [runOpsOr_of_runOps storedRan, storedSame.integral]
    refine bodyRelated _ atSemantic fun reached grownReached answer semantic answerSupported
      answerRead answerPair => ?_
    exact agreement reached (extends_trans sourceEmitted.growth grownMid grownReached) answer
      semantic (supported_bind supported answerSupported) answerRead answerPair

/-- A map realizes the product of what its body realizes at each index. Every
index runs the one region, at the level past the map's own, on that index's
entry of the table the values wrote. -/
theorem realizes_vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
    (values : context ⊢ argument^shape) (body : Code (argument :: context) grade result)
    (pure : Native values) (valuesSound : Sound budget values)
    {scope : List Nat} {next : Nat} {store : Store} {environment : Env Finite.base context}
    {tables : Shape.Index shape → Option (Finite.Table (result.denote Finite.base))}
    {mu : Finite.Table ((ty% result^shape).denote Finite.base)}
    (placed : Placed scope next store environment)
    (bodyRealizes : ∀ index innerMu, tables index = some innerMu →
      RealizesAt budget body (values.eval Finite.base (Native.pure pure) environment index, environment)
        innerMu)
    (found : Shape.product Finite.tableReturn Finite.tableBind shape tables = some mu) :
    Realizes budget (Code.vmap values body) scope next store mu := by
  obtain ⟨final, carried, ran, read, related, grown⟩ :=
    valuesSound pure scope next store environment placed.long placed.fresh placed.agrees
  have emitted := emit_scoped (budget := budget) values scope next pure placed.long placed.fresh
  obtain ⟨answers, product, linked⟩ :=
    product_linked (Related result) shape
      (fun index => runRegion final ((emit budget values scope next).2.2 + 1)
        (.mk (some argument)
          (emit budget body (((emit budget values scope next).2.2 + 1) :: scope)
            ((emit budget values scope next).2.2 + 2)).2.1
          (emit budget body (((emit budget values scope next).2.2 + 1) :: scope)
            ((emit budget values scope next).2.2 + 2)).1)
        ⟨argument, carried index⟩ result)
      tables
      (fun index innerMu table => region_linked (bodyRealizes index innerMu table) placed grown
        (Nat.le_succ_of_le emitted.growth) (related index))
      mu found
  simp only [Realizes, emit]
  refine realizes_answers (ty := .tensor shape result) (emit_quiet values scope next) ran grown
    emitted.2.1 (fun rest => ?_) linked
  simp only [runOps, Region.argument, read, Option.bind_some, product, Op.levels,
    Region.levelsOf, Nat.add_zero]
  rfl

/-- A computation that lowers to one value's operations and then one operation
writing its answer realizes the point mass at that answer. A `ret` and a library
call are both of this shape. -/
theorem realizes_dirac {context : Ctx} {valueTy result : Ty} {grade : Grade}
    {code : Code context grade result} (value : context ⊢ valueTy) (pure : Native value)
    (valueSound : Sound budget value) (mnemonic : Mnemonic)
    (semantic : valueTy.denote Finite.base → result.denote Finite.base)
    (step : ∀ (store : Store) (level counter : Nat) (carried : Value valueTy)
        (value : valueTy.denote Finite.base),
        store.read level valueTy = some carried → Related valueTy carried value →
        ∃ answer, evalOp store counter (.mk mnemonic [level] result [] []) = some ⟨result, answer⟩ ∧
          Related result answer (semantic value))
    (quiet : ∀ level, Quiet (.mk mnemonic [level] result [] []))
    (shape : ∀ scope next, emit budget code scope next =
      ((emit budget value scope next).2.2,
        (emit budget value scope next).2.1 ++
          [.mk mnemonic [(emit budget value scope next).1] result [] []],
        (emit budget value scope next).2.2 + 1))
    (scope : List Nat) (next : Nat) (store : Store) (environment : Env Finite.base context)
    (placed : Placed scope next store environment) :
    Realizes budget code scope next store
      (Finite.Table.dirac (semantic (value.eval Finite.base (Native.pure pure) environment))) := by
  obtain ⟨final, carried, ran, read, related, grown⟩ :=
    sound_unary (resultTy := result) valueSound pure
      (fun level => .mk mnemonic [level] result [] []) semantic step
      scope next store environment placed.long placed.fresh placed.agrees
  have allQuiet : ∀ op ∈ (emit budget value scope next).2.1 ++
      [(.mk mnemonic [(emit budget value scope next).1] result [] [] : Op)], Quiet op := by
    intro op member
    rcases List.mem_append.mp member with child | last
    · exact emit_quiet value scope next op child
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
      subst last
      exact quiet _
  have carriedRow : (semantic (value.eval Finite.base (Native.pure pure) environment),
      Finite.NNTerm.one) ∈ (Finite.Table.dirac
        (semantic (value.eval Finite.base (Native.pure pure) environment))).weights :=
    List.mem_singleton_self _
  have only : ∀ row ∈ (Finite.Table.dirac final).weights, row = (final, Finite.NNTerm.one) :=
    fun row member => List.mem_singleton.mp member
  refine ⟨Finite.Table.dirac final, ?_, ?_, ?_, ?_⟩
  · intro rest kernel each
    simp only [shape] at each ⊢
    refine ⟨kernel final, ?_, (Finite.Table.Same.dirac_bind final kernel).symm⟩
    rw [runOps_append_quiet _ allQuiet _ _ _ _ ran]
    exact each (final, Finite.NNTerm.one) (List.mem_singleton_self _)
  · intro row member
    rw [only row member]
    exact grown
  · intro row member
    rw [only row member]
    exact ⟨carried, _, by simp only [shape]; exact read, related, ⟨_, carriedRow, rfl⟩⟩
  · intro atStored atSemantic agreement
    rw [Finite.Table.integral_dirac, Finite.Table.integral_dirac]
    exact agreement final grown carried _ ⟨_, carriedRow, rfl⟩ (by simp only [shape]; exact read)
      related

/-- A table is linked to itself at an index type, where the relation is
equality. -/
@[trust_claim] theorem linked_index {shape : Shape} (table : Finite.Table (Shape.Index shape)) :
    Linked (Related (.index shape)) table table := by
  refine ⟨fun atLeft atRight agreement => ?_, fun row member => ⟨row.1, rfl, row, member, rfl⟩⟩
  exact Finite.Table.integral_congr table fun row member =>
    agreement row.1 row.1 ⟨row, member, rfl⟩ rfl

/-- A categorical draw realizes the term evaluator's table of its weights. The
weights' operations leave a tensor related to the evaluated weights, which at
`ℝ≥0` is equal to them, and `church.categorical` binds the evaluator's own
`Finite.categoricalTable?` at that tensor. -/
@[trust_claim] theorem realizes_categorical {context : Ctx} {count : Nat} {nonzero : NeZero count}
    {positive : Bool}
    (weights : context ⊢ ℝ≥0^[count]) (pure : Native weights)
    (pureArguments : Native (Phrase.argsCons weights Phrase.argsNil))
    (argumentsSound : Sound budget (Phrase.argsCons weights Phrase.argsNil))
    {scope : List Nat} {next : Nat} {store : Store} {environment : Env Finite.base context}
    {mu : Finite.Table (Shape.Index [count])}
    (placed : Placed scope next store environment)
    (found : Finite.categoricalTable? count
      (weights.eval Finite.base (Native.pure pure) environment) = some mu) :
    Realizes budget (Phrase.prim (.categorical count nonzero positive) (.argsCons weights .argsNil))
      scope next store mu := by
  obtain ⟨final, ran, ⟨⟨carried, read, related⟩, _⟩, grown⟩ :=
    argumentsSound pureArguments scope next store environment placed.long placed.fresh
      placed.agrees
  have emitted := emit_scoped (budget := budget) (Phrase.argsCons weights Phrase.argsNil)
    scope next pureArguments placed.long placed.fresh
  have same : carried = weights.eval Finite.base (Native.pure pure) environment :=
    funext fun index => related index
  subst same
  have readWeights : final.read (emit budget weights scope next).1 (.tensor [count] .nnreal) =
      some (weights.eval Finite.base (Native.pure pure) environment) := read
  exact realizes_answers (ty := .index [count]) (answers := mu)
    (before := (emit budget (Phrase.argsCons weights Phrase.argsNil) scope next).2.1)
    (op := .mk .categorical (emit budget (Phrase.argsCons weights Phrase.argsNil) scope next).1
      (.index [count]) (categoricalAttributes positive) [])
    (level := (emit budget (Phrase.argsCons weights Phrase.argsNil) scope next).2.2)
    (emit_quiet (budget := budget) (Phrase.argsCons weights Phrase.argsNil) scope next) ran grown
    emitted.2.1
    (fun rest => by
      show runOps final _ (.mk .categorical [(emit budget weights scope next).1]
        (.index [count]) (categoricalAttributes positive) [] :: rest) = _
      simp only [runOps, readWeights, Option.bind_some, found, Op.levels, Region.levelsOf,
        Nat.add_zero] <;> rfl)
    (linked_index mu)

/-- The checked library call realizes the categorical table at its runtime weights. -/
@[trust_claim] theorem realizes_categorical_call {context : Ctx} {count : Nat} [NeZero count]
    (weights : Val context (.tensor [count] .nnreal)) (pure : Native weights)
    (weightsSound : Sound budget weights)
    {scope : List Nat} {next : Nat} {store : Store} {environment : Env Finite.base context}
    {mu : Finite.Table (Shape.Index [count])}
    (placed : Placed scope next store environment)
    (found : Finite.categoricalTable? count
      (weights.eval Finite.base (Native.pure pure) environment) = some mu) :
    Realizes budget (Categorical.code count weights) scope next store mu := by
  obtain ⟨final, carried, ran, read, related, grown⟩ :=
    weightsSound pure scope next store environment placed.long placed.fresh placed.agrees
  have emitted := emit_scoped (budget := budget) weights scope next pure placed.long placed.fresh
  have same : carried = weights.eval Finite.base (Native.pure pure) environment :=
    funext fun index => related index
  subst same
  simp only [Realizes, emit_categorical_call]
  exact realizes_answers (ty := .index [count]) (answers := mu)
    (before := (emit budget weights scope next).2.1)
    (op := .mk .categorical [(emit budget weights scope next).1] (.index [count]) [] [])
    (level := (emit budget weights scope next).2.2)
    (emit_quiet (budget := budget) weights scope next) ran grown emitted.2.1
    (fun rest => by
      simp only [runOps, read, Option.bind_some, found, Op.levels, Region.levelsOf,
        Nat.add_zero] <;> rfl)
    (linked_index mu)

/-- Every phrase's lowering is sound at its own judgment. -/
theorem emit_sound {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : Sound budget phrase := by
  induction phrase using Phrase.loop_induction with
  -- The force case stays vacuous only because `Finite.table?` answers `none` at
  -- a force: a forward fold lowers, through `Lowerable`, to `list_iterate`, but
  -- the finite graph gives it no table, so this chain says nothing about it and
  -- the law chain (`codeLawful_iterate`) covers it.
  | lift _ _ | score _ | normalize _ | superpose _ _ _ | mem _ _ _ | force _ _ | recur _ _ _ =>
      intro admitted
      exact absurd admitted (by simp [Phrase.lowered])
  | prim primitive arguments argumentsSound =>
      intro admitted draws scope next store environment mu placed found
      cases primitive with
      | uniform => simp [Finite.table?, Finite.primTable?] at found
      | categorical count nonzero positive =>
          cases arguments with
          | argsCons weights rest =>
              cases rest with
              | argsNil =>
                  have pureArguments : Native (Phrase.argsCons weights Phrase.argsNil) := admitted
                  have pure : Native weights := Ch.Pure.left pureArguments
                  haveI : NeZero count := nonzero
                  change Finite.table? (Code.categorical weights positive) environment = some mu at found
                  cases accepted : Finite.accepts weights (Native.pure pure) environment with
                  | false =>
                      rw [Finite.table?_categorical_of_refused weights (Native.pure pure)
                        environment accepted] at found
                      cases found
                  | true =>
                      rw [Finite.table?_categorical weights (Native.pure pure) environment
                        accepted] at found
                      exact realizes_categorical weights pure pureArguments argumentsSound
                        placed found
  | @realFn valueContext function argument argumentSound =>
      intro admitted draws scope next store environment mu placed found
      have pure : Native argument := admitted
      cases accepted : Finite.accepts argument (Native.pure pure) environment with
      | false =>
          rw [Finite.table?_realFn_of_refused function argument (Native.pure pure) environment
            accepted] at found
          cases found
      | true =>
      rw [Finite.table?_realFn function argument (Native.pure pure) environment accepted] at found
      obtain rfl := Option.some.inj found
      exact realizes_dirac (result := .real) (code := .realFn function argument) argument pure
        argumentSound (realMnemonic function)
        (Finite.RealFunction.term function)
        (fun store level counter carried semantic read related => by
          simp only [Related] at related
          subst related
          refine ⟨_, ?_, rfl⟩
          cases function
          · simp only [realMnemonic, evalOp, read, Option.map_some]
          · simp only [realMnemonic, evalOp, read, read_other (other := .positive) read (by decide),
              Option.map_some, Option.map_none]
            rfl
          · simp only [realMnemonic, evalOp, read, Option.map_some]
          · simp only [realMnemonic, evalOp, Finite.RealFunction.term])
        (fun _ => quiet_mk (by cases function <;> decide)) (fun _ _ => rfl)
        scope next store environment placed
  | @ret valueContext result value valueSound =>
      intro admitted draws scope next store environment mu placed found
      have pure : Native value := admitted
      cases accepted : Finite.accepts value (Native.pure pure) environment with
      | false =>
          rw [Finite.table?_ret_of_refused value (Native.pure pure) environment accepted] at found
          cases found
      | true =>
      rw [Finite.table?_ret value (Native.pure pure) environment accepted] at found
      obtain rfl := Option.some.inj found
      exact realizes_dirac value pure valueSound .ret id
        (fun store level counter carried semantic read related =>
          ⟨carried, by simp [evalOp, read], related⟩)
        (fun _ => quiet_mk (by decide)) (fun _ _ => rfl)
        scope next store environment placed
  | @sumCases valueContext left right result grade scrutinee onLeft onRight
      scrutineeSound leftSound rightSound =>
      intro admitted draws scope next store environment mu placed found
      have pure : Native scrutinee := Ch.Pure.left admitted
      cases accepted : Finite.accepts scrutinee (Native.pure pure) environment with
      | false =>
          rw [Finite.table?_sumCases_of_refused scrutinee onLeft onRight (Native.pure pure)
            environment accepted] at found
          cases found
      | true =>
      simp only [Finite.table?, dite_eq_left (Native.pure pure), accepted, ite_true] at found
      refine realizes_case scrutinee onLeft onRight pure scrutineeSound
        (lowerable_of_lowered _ (Ch.Pure.left (Ch.Pure.right admitted))) placed
        (fun value semantic scope next store placed => ?_)
        (fun value semantic scope next store placed => ?_)
      · rw [semantic] at found
        exact leftSound (Ch.Pure.left (Ch.Pure.right admitted)) draws.1 scope next store _ mu
          placed found
      · rw [semantic] at found
        exact rightSound (Ch.Pure.right (Ch.Pure.right admitted)) draws.2 scope next store _ mu
          placed found
  | @bind valueContext first result leftGrade rightGrade source body
      sourceSound bodySound weightsSound =>
      intro admitted draws scope next store environment mu placed found
      by_cases hit : (Categorical.call? (.bind source body)).isSome = true
      · cases source with
        | ret weights =>
            cases viewed : Categorical.tail? body with
            | none => simp [Categorical.call?, viewed] at hit
            | some tail =>
                obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
                obtain rfl := eq_of_heq same
                letI : NeZero count := nonzero
                have pure : Native weights := (categorical_lowered weights).symm.trans admitted
                change Finite.table? (Categorical.code count weights) environment = some mu at found
                rw [Finite.table?_call] at found
                cases accepted : Finite.accepts weights (Native.pure pure) environment with
                | false =>
                    rw [Finite.table?_categorical_of_refused weights (Native.pure pure)
                      environment accepted] at found
                    cases found
                | true =>
                    rw [Finite.table?_categorical weights (Native.pure pure)
                      environment accepted] at found
                    exact realizes_categorical_call weights pure weightsSound placed found
        | _ => (try cases ‹Prim›) <;> repeat' (first | cases hit | cases ‹Grade›)
      have miss : Categorical.call? (.bind source body) = none := by
        cases viewed : Categorical.call? (.bind source body) with
        | none => rfl
        | some view => simp [viewed] at hit
      simp only [DrawsByThreshold, miss, Option.isSome_none, Bool.false_eq_true, ite_false] at draws
      have parts : source.lowered = true ∧ body.lowered = true := by
        simpa [Ch.Phrase.lowered] using admitted
      cases sourceTable :
          (Finite.table? source environment :
            Option (Finite.Table (first.denote Finite.base))) with
      | none =>
          rw [Finite.table?_bind_of_uniform source body environment sourceTable] at found
          cases source with
          | prim primitive arguments =>
              cases primitive with
              | uniform =>
                  cases arguments with
                  | argsNil =>
                      cases draws.1 IsUniform.draw with
                      | flip literal =>
                          obtain rfl : Finite.Table.ofFinite (Finite.thresholdMeasure literal) = mu :=
                            Option.some.inj found
                          exact sound_threshold literal next store
                      | tree decodes =>
                          exact sound_decoder decodes parts.2 scope next store environment mu
                            placed.long placed.fresh placed.agrees
                            (by rw [← uniformBindTable?_tree decodes environment]; exact found)
                  | _ =>
                      exact absurd (show (none : Option _) = some mu from found) (by simp)
              | categorical =>
                  exact absurd (show (none : Option _) = some mu from found) (by simp)
          | _ =>
              exact absurd (show (none : Option _) = some mu from found) (by simp)
      | some sourceMeasure =>
          rw [Finite.table?_bind_of_miss source body environment miss,
            Finite.composedTable?_of_source source body environment sourceTable] at found
          obtain ⟨weights⟩ := sourceMeasure
          rw [bindTable?_eq_bind _ weights mu found]
          refine realizes_bind source body miss (lowerable_of_lowered _ parts.1) placed
            (sourceSound parts.1 draws.2.1 scope next store environment _ placed sourceTable)
            fun value supported scope next store placed => ?_
          obtain ⟨row, member, rfl⟩ := supported
          obtain ⟨innerMu, table⟩ := bindTable?_mem _ weights mu found row member
          simp only [table, Option.getD_some]
          exact bodySound parts.2 draws.2.2 scope next store _ innerMu placed table
  | @vmap valueContext shape argument result grade values body valuesSound bodySound =>
      intro admitted draws scope next store environment mu placed found
      have pure : Native values := Ch.Pure.left admitted
      cases accepted : Finite.accepts values (Native.pure pure) environment with
      | false =>
          rw [Finite.table?_vmap_of_refused values (Native.pure pure) body environment
            accepted] at found
          cases found
      | true =>
      rw [Finite.table?_vmap values (Native.pure pure) body environment accepted] at found
      exact realizes_vmap values body pure valuesSound placed
        (fun index innerMu table scope next store placed =>
          bodySound (Ch.Pure.right admitted) draws scope next store _ innerMu placed table)
        found
  | _ => first | exact sound_of_value _ | exact sound_of_args _

/-- A realization at the module's start delivers the theorem, at every result
type.

Nothing here is about `emit`: `moduleOf` starts the entry body at level one with
an empty store and an empty scope, and `Realizes` says exactly what that run
produces. The conclusion is the relation and not `≈ₘ`, because a
probabilistic result of arrow type is related to the graph's answer and cannot be
equal to it: no total function is recoverable from the partial one a region
computes. -/
theorem related_of_realizes {result : Ty} (code : ⊢ Prob result)
    {mu : Finite.Table (result.denote Finite.base)}
    (realizes : Realizes budget code [] 1 Store.empty mu) :
    ∃ nu, runModule result (moduleOf budget code) = some nu ∧ RelatedMeasure result nu mu := by
  obtain ⟨measure, sequences, _, reaches, related⟩ := realizes
  obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence sequences
  refine ⟨answersOf result (emit budget code [] 1).1 stored, ?_, ?_⟩
  · rw [runModule, moduleOf]
    simp only [Region.argument, Region.body, Region.result]
    rw [storedRan]
    exact bindTable?_answersOf (readable_of_same storedSame (readable_of_reaches reaches))
  · exact relatedMeasure_of_agreeing
      (linked_of_same (answersOf_same storedSame) (linked_answersOf reaches related)).1

/-- A closed program starts with no variable and nothing stored. -/
theorem placed_empty : Placed (context := []) [] 1 Store.empty () :=
  ⟨by simp, by simp, agrees_empty [] Store.empty⟩

/-- An open program starts with its one variable at the entry's argument. -/
theorem placed_argument {argument : Ty} (stored : Value argument)
    (value : argument.denote Finite.base) (related : Related argument stored value) :
    Placed (context := [argument]) [1] 2 (Store.empty.set 1 ⟨argument, stored⟩)
      (value, ()) where
  long := by simp
  fresh := by simp
  agrees := by
    intro ty bound
    cases bound with
    | head => exact ⟨stored, Store.read_set_self _ _ _ _, related⟩
    | tail bound => nomatch bound

/-- A realization at an open module's start delivers the open theorem. -/
theorem related_at_of_realizes {argument result : Ty} (code : [argument] ⊢ Prob result)
    (stored : Value argument) {mu : Finite.Table (result.denote Finite.base)}
    (realizes : Realizes budget code [1] 2 (Store.empty.set 1 ⟨argument, stored⟩) mu) :
    ∃ nu, runModuleAt result (moduleAt budget code) ⟨argument, stored⟩ = some nu ∧
      RelatedMeasure result nu mu := by
  obtain ⟨measure, sequences, _, reaches, related⟩ := realizes
  obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence sequences
  refine ⟨answersOf result (emit budget code [1] 2).1 stored, ?_, ?_⟩
  · rw [runModuleAt, moduleAt]
    simp only [Region.argument, runRegion, Region.body, Region.result]
    rw [storedRan]
    exact bindTable?_answersOf (readable_of_same storedSame (readable_of_reaches reaches))
  · exact relatedMeasure_of_agreeing
      (linked_of_same (answersOf_same storedSame) (linked_answersOf reaches related)).1

/-- The theorem, at every result type: a lowered module's measure over stores,
read back, is related to the finite output graph's measure. -/
@[trust_claim] theorem lower_related {result : Ty} (code : ⊢ Prob result)
    (admitted : code.lowered = true) (draws : DrawsByThreshold code)
    {mu : Finite.Table (result.denote Finite.base)}
    (out : Finite.Out code () mu) :
    ∃ nu, runModule result (moduleOf budget code) = some nu ∧ RelatedMeasure result nu mu :=
  related_of_realizes code (emit_sound code admitted draws [] 1 Store.empty () mu placed_empty out)

/-- The open theorem: an open program's module, run at an argument related to
the one the environment holds, is related to the finite output graph's measure
there. -/
@[trust_claim] theorem lower_at_related {argument result : Ty} (code : [argument] ⊢ Prob result)
    (admitted : code.lowered = true) (draws : DrawsByThreshold code)
    (stored : Value argument) (value : argument.denote Finite.base)
    (related : Related argument stored value)
    {mu : Finite.Table (result.denote Finite.base)}
    (out : Finite.Out code (value, ()) mu) :
    ∃ nu, runModuleAt result (moduleAt budget code) ⟨argument, stored⟩ = some nu ∧
      RelatedMeasure result nu mu :=
  related_at_of_realizes code stored
    (emit_sound code admitted draws [1] 2 _ (value, ()) mu
      (placed_argument stored value related) out)

/-- And at an arrow-free result type it is the graph's own measure, decoded. -/
@[trust_claim] theorem lower_sound {result : Ty} (ground : Ground result = true)
    (code : ⊢ Prob result) (admitted : code.lowered = true)
    (draws : DrawsByThreshold code)
    {mu : Finite.Table (result.denote Finite.base)}
    (out : Finite.Out code () mu) :
    ∃ nu, runModule result (moduleOf budget code) = some nu ∧
      Equivalent (nu.map (decode result)) (mu.map some) := by
  obtain ⟨nu, ran, related⟩ := lower_related code admitted draws out
  exact ⟨nu, ran, equivalent_of_relatedMeasure ground related⟩

end RePPL.Choir
