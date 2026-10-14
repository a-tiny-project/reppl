import RePPL.Choir.Sound
import RePPL.Ch.Finite.Retry
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! The guarded loop's lowering, related to its attempt's finite output graph.

`Code.loop attempt` lowers to one `church.loop` whose region is the attempt's
own lowering and whose `bound` attribute is the lowering's budget. The finite
graph refuses `recur`, so `emit_sound` says nothing about the loop. This module
states what does hold. The loop op realizes `Finite.Table.acceptedWithin` of
what its attempt realizes, at every code position (`loop_realizes`). The
attempt may hold loops of its own.

`Within` is the budgeted table of the whole lowerable fragment, loops anywhere
among binds, cases, and maps, and `lowerable_sound` says the lowering realizes
it. `lowerWithin_related` and its open and decoded forms are the module
theorems, and the one-loop theorems are their instances.
`Finite.table?_retry` computes the table of `Code.retry attempt budget` from
the attempt's, and `lowerWithin_loop_retry` reads the loop's module as the
accepted part of that table.
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch
open RePPL.Distributions
open Problib.Probability

variable {budget : Nat}

/-- A loop lowers to one operation whose region is its attempt's lowering. The
attempt is emitted under the loop's own thunk, whose level it never reads. -/
theorem emit_loop {context : Ctx} {ty : Ty} (attempt : context ⊢ Prob (Option ty))
    (scope : List Nat) (next : Nat) :
    emit budget (Code.loop attempt) scope next =
      (next, [.mk .loop [] ty [("bound", .int budget)]
          [.mk none (emit budget attempt scope (next + 1)).2.1
            (emit budget attempt scope (next + 1)).1]],
        (emit budget attempt scope (next + 1)).2.2) := by
  rw [← emit_weaken attempt (Code.loopThunk ty) 0 scope (next + 1)]
  rfl

theorem boundOf_budget (budget : Nat) : boundOf [("bound", .int budget)] = some budget := by
  simp [boundOf]

/-- The loop op runs its region once from the store the loop starts from, reads
the region's outcome, and continues from each accepted payload. -/
theorem runOps_loop (store : Store) (next : Nat) (ty : Ty) (body : List Op) (yielded : Nat)
    (rest : List Op) :
    runOps store next
        (.mk .loop [] ty [("bound", .int budget)] [.mk none body yielded] :: rest) =
      (runOps store (next + 1) body).bind fun measure =>
        (Finite.bindTable? measure fun final =>
            (final.read yielded (ty% Option ty)).map Finite.Table.dirac).bind fun outcomes =>
          Finite.bindTable? (Finite.Table.acceptedWithin outcomes budget) fun answer =>
            runOps (store.set next ⟨ty, answer⟩) (next + (1 + Op.levelsOf body)) rest := by
  rw [runOps.eq_6, boundOf_budget]

/-- Linked outcomes give linked accepted parts, at every count. The count
recursion is `bind` on both sides with the same case split, so the relation
passes through `agreeing_bind` and `reaching_bind` once per attempt. -/
theorem linked_acceptedWithin {ty : Ty} {outcomes : Finite.Table (Value (ty% Option ty))}
    {mu : Finite.Table ((ty% Option ty).denote Finite.base)}
    (linked : Linked (Related (ty% Option ty)) outcomes mu) :
    (count : Nat) →
      Linked (Related ty) (Finite.Table.acceptedWithin outcomes count) (Finite.Table.acceptedWithin mu count)
  | 0 => ⟨fun _ _ _ => rfl, fun _ member => nomatch member⟩
  | count + 1 => by
      have inner := linked_acceptedWithin linked count
      refine ⟨agreeing_bind linked.1 fun value semantic _ pair => ?_,
        reaching_bind linked.2 fun value semantic pair => ?_⟩
      · cases value <;> cases semantic <;> simp only [Related] at pair
        · exact inner.1
        · exact agreeing_dirac _ _ _ pair
      · cases value <;> cases semantic <;> simp only [Related] at pair
        · exact inner.2
        · exact reaching_dirac _ _ _ pair

/-- The loop op lemma. At every code position, a loop around an attempt that
realizes `mu` realizes the accepted part of `budget` attempts of `mu`. The
attempt may hold loops of its own: its region is its own lowering, run from
the store the loop starts from. -/
@[trust_claim] theorem loop_realizes {context : Ctx} {ty : Ty} (attempt : context ⊢ Prob (Option ty))
    (scope : List Nat) (next : Nat) (store : Store) (environment : Env Finite.base context)
    {mu : Finite.Table ((ty% Option ty).denote Finite.base)}
    (placed : Placed scope next store environment)
    (realizes : RealizesAt budget attempt environment mu) :
    Realizes budget (Code.loop attempt) scope next store (Finite.Table.acceptedWithin mu budget) := by
  obtain ⟨stores, sequences, _, reaches, related⟩ :=
    realizes scope (next + 1) store
      ⟨placed.long, fun level member => Nat.lt_succ_of_lt (placed.fresh level member),
        placed.agrees⟩
  obtain ⟨stored, storedRan, storedSame⟩ := runOps_of_sequence sequences
  rw [Realizes, emit_loop]
  refine realizes_answers (before := []) (by simp) (by simp [evalOps]) (extends_refl store next) rfl
    (fun rest => ?_) (linked_acceptedWithin
      (linked_of_same (answersOf_same storedSame) (linked_answersOf reaches related)) budget)
  rw [runOps_loop, storedRan, Option.bind_some,
    bindTable?_answersOf (readable_of_same storedSame (readable_of_reaches reaches)),
    Option.bind_some]
  simp only [Op.levels, Region.levelsOf, Region.levels, Option.isSome_none, Bool.false_eq_true,
    ite_false, Nat.zero_add, Nat.add_zero]

/-! ### The lowerable fragment at a budget -/

/-- The budgeted table a lowered module computes. It extends `Finite.table?` to
guarded loops at an attempt budget, and is a specification of the lowering, not
a second semantics: `Within budget code environment mu` says that `code`,
lowered with every loop trying its attempt at most `budget` times, computes `mu`
in `environment`.

Where a code holds no loop, it is `Finite.table?` itself. A loop contributes the
accepted part of `budget` attempts of its attempt's budgeted table, so an
attempt may hold loops. Bind, case, and map compose those parts as `table?`
composes its own. Like `table?`, a case reads its scrutinee and a map its values
only where `Finite.accepts` does: an undecided comparison gives no table here,
where the finite reading of it would be the wrong branch.

Against the code's meaning ⟦code⟧, it falls short by the mass of running out.
For one loop whose attempt accepts with probability `a`, the accepted part is
`1 - (1 - a)^budget` times the loop's kernel, and the missing mass is
`(1 - a)^budget`. Deficits add across compositions. That bound is the boundary
of this relation, and nothing here states it.

A bind, a map, and a case carry `Lowerable` for a child the derivation may
never reach: the body at values the source never produces, and the branch the
scrutinee does not take. So every code with a budgeted table lowers. -/
inductive Within (budget : Nat) : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    Code context grade ty → Env Finite.base context → Finite.Table (ty.denote Finite.base) →
    Prop where
  | admitted {context : Ctx} {grade : Grade} {ty : Ty} {code : Code context grade ty}
      {environment : Env Finite.base context} {mu : Finite.Table (ty.denote Finite.base)} :
      code.lowered = true → DrawsByThreshold code →
      Finite.table? code environment = some mu → Within budget code environment mu
  | loop {context : Ctx} {ty : Ty} {attempt : context ⊢ Prob (Option ty)}
      {environment : Env Finite.base context}
      {outcomes : Finite.Table ((ty% Option ty).denote Finite.base)} :
      Within budget attempt environment outcomes → ty.total = true →
      Within budget (Code.loop attempt) environment (Finite.Table.acceptedWithin outcomes budget)
  | bind {context : Ctx} {first result : Ty} {leftGrade rightGrade : Grade}
      {source : Code context leftGrade first} {body : Code (first :: context) rightGrade result}
      {environment : Env Finite.base context}
      {sourceMu : Finite.Table (first.denote Finite.base)}
      {continuation : first.denote Finite.base → Finite.Table (result.denote Finite.base)} :
      Within budget source environment sourceMu → Lowerable body = true →
      (∀ value, Supported sourceMu value →
        Within budget body (value, environment) (continuation value)) →
      Within budget (Code.bind source body) environment (sourceMu.bind continuation)
  | caseLeft {context : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : context ⊢ left ⊕ right} {onLeft : Code (left :: context) grade result}
      {onRight : Code (right :: context) grade result} {environment : Env Finite.base context}
      {value : left.denote Finite.base} {mu : Finite.Table (result.denote Finite.base)}
      (pure : Native scrutinee) :
      Finite.accepts scrutinee (Native.pure pure) environment = true →
      scrutinee.eval Finite.base (Native.pure pure) environment = .inl value →
      Within budget onLeft (value, environment) mu → Lowerable onRight = true →
      Within budget (Code.sumCases scrutinee onLeft onRight) environment mu
  | caseRight {context : Ctx} {left right result : Ty} {grade : Grade}
      {scrutinee : context ⊢ left ⊕ right} {onLeft : Code (left :: context) grade result}
      {onRight : Code (right :: context) grade result} {environment : Env Finite.base context}
      {value : right.denote Finite.base} {mu : Finite.Table (result.denote Finite.base)}
      (pure : Native scrutinee) :
      Finite.accepts scrutinee (Native.pure pure) environment = true →
      scrutinee.eval Finite.base (Native.pure pure) environment = .inr value →
      Lowerable onLeft = true → Within budget onRight (value, environment) mu →
      Within budget (Code.sumCases scrutinee onLeft onRight) environment mu
  | vmap {context : Ctx} {shape : Shape} {argument result : Ty} {grade : Grade}
      {values : context ⊢ argument^shape}
      {body : Code (argument :: context) grade result} {environment : Env Finite.base context}
      {tables : Shape.Index shape → Option (Finite.Table (result.denote Finite.base))}
      {mu : Finite.Table ((ty% result^shape).denote Finite.base)}
      (pure : Native values) : Finite.accepts values (Native.pure pure) environment = true →
      Lowerable body = true →
      (∀ index part, tables index = some part →
        Within budget body (values.eval Finite.base (Native.pure pure) environment index, environment) part) →
      Shape.product Finite.tableReturn Finite.tableBind shape tables = some mu →
      Within budget (Code.vmap values body) environment mu

/-- A leaf keeps its admitted table; a bind either keeps that table or has a source. -/
theorem Within.head {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} {environment : Env Finite.base context}
    {mu : Finite.Table (ty.denote Finite.base)} (within : Within budget code environment mu) :
    (code.lowered = true ∧ Finite.table? code environment = some mu) ∨
      match code with
      | .bind source _ => ∃ sourceMu, Within budget source environment sourceMu
      | .ret _ | .prim _ _ => False
      | _ => True := by
  cases within with
  | admitted native _ found => exact Or.inl ⟨native, found⟩
  | bind source _ _ => exact Or.inr ⟨_, source⟩
  | _ => exact Or.inr trivial

/-- A continuous draw has no budgeted finite derivation on its own. -/
theorem Within.uniform_false {context : Ctx} {environment : Env Finite.base context}
    {mu : Finite.Table (Ty.unitInterval.denote Finite.base)}
    (within : Within budget Uniform environment mu) : False := by
  have found := (within.head.resolve_right id).2
  simp [Uniform, Finite.table?, Finite.primTable?] at found

/-- The unbound categorical continuation has no independent finite derivation. -/
theorem Within.beneath_false {context : Ctx} {count : Nat} [NeZero count]
    {environment : Env Finite.base (.tensor [count] .nnreal :: context)}
    {mu : Finite.Table (Shape.Index [count])}
    (within : Within budget (Categorical.beneath (count := count)) environment mu) : False := by
  rcases within.head with ⟨_, found⟩ | ⟨_, source⟩
  · rw [Finite.table?_categorical_beneath (count := count)] at found; cases found
  · exact source.uniform_false

/-- Existing composed bind derivations use the general emission path. -/
theorem Within.bind_miss {context : Ctx} {first result : Ty} {left right : Grade}
    {source : Code context left first} {body : Code (first :: context) right result}
    {environment : Env Finite.base context} {sourceMu : Finite.Table (first.denote Finite.base)}
    {continuation : first.denote Finite.base → Finite.Table (result.denote Finite.base)}
    (sourceWithin : Within budget source environment sourceMu)
    (each : ∀ value, Supported sourceMu value → Within budget body (value, environment) (continuation value)) :
    Categorical.call? (.bind source body) = none := by
  cases source with
  | ret weights =>
      cases viewed : Categorical.tail? body with
      | none => simp [Categorical.call?, viewed]
      | some tail =>
          obtain ⟨count, nonzero, rfl, rfl, rfl, same⟩ := tail
          obtain rfl := eq_of_heq same
          letI : NeZero count := nonzero
          obtain ⟨native, found⟩ := sourceWithin.head.resolve_right id
          have pure : Native weights := native
          cases accepted : Finite.accepts weights (Native.pure pure) environment with
          | false => rw [Finite.table?_ret_of_refused weights _ environment accepted] at found; cases found
          | true =>
              rw [Finite.table?_ret weights _ environment accepted] at found
              cases found
              exact False.elim (Within.beneath_false (each _
                ⟨(weights.eval Finite.base (Native.pure pure) environment, Finite.NNTerm.one),
                  by simp [Finite.Table.dirac], rfl⟩))
  | _ => (try cases ‹Prim›) <;> repeat' (first | rfl | cases ‹Grade›)

/-- Every code with a budgeted table lowers. -/
@[trust_claim] theorem lowerable_of_within {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} {environment : Env Finite.base context}
    {mu : Finite.Table (ty.denote Finite.base)} (within : Within budget code environment mu) :
    Lowerable code = true := by
  induction within with
  | admitted admitted _ _ => exact lowerable_of_lowered _ admitted
  | loop _ total attempt => exact loop_lowerable _ attempt total
  | bind _ body _ source _ => simp [Lowerable, source, body]
  | caseLeft pure _ _ _ right left => simp [Lowerable, pure, left, right]
  | caseRight pure _ _ left _ right => simp [Lowerable, pure, left, right]
  | vmap pure _ body _ _ _ => simp [Lowerable, pure, body]

/-- The lowering realizes the budgeted table: every lowerable code with a
budgeted table realizes it from every placement. Its admitted parts are
`emit_sound`, its loops `loop_realizes`, and bind, case, and map are the lemmas
`emit_sound` itself is built from. -/
@[trust_claim] theorem lowerable_sound {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} {environment : Env Finite.base context}
    {mu : Finite.Table (ty.denote Finite.base)} (within : Within budget code environment mu) :
    RealizesAt budget code environment mu := by
  induction within with
  | @admitted _ _ _ code _ _ admitted draws found =>
      exact fun scope next store placed =>
        emit_sound (budget := budget) code admitted draws scope next store _ _ placed found
  | loop _ _ attemptRealizes =>
      exact fun scope next store placed =>
        loop_realizes _ scope next store _ placed attemptRealizes
  | bind source _ each sourceRealizes bodyRealizes =>
      exact fun scope next store placed =>
        realizes_bind _ _ (Within.bind_miss source each) (lowerable_of_within source) placed
          (sourceRealizes scope next store placed) bodyRealizes
  | caseLeft pure _ evaluated onLeft _ leftRealizes =>
      refine fun scope next store placed =>
        realizes_case _ _ _ pure (emit_sound _) (lowerable_of_within onLeft) placed
          (fun other taken => ?_) (fun other taken => ?_)
      · rw [evaluated] at taken
        cases taken
        exact leftRealizes
      · rw [evaluated] at taken
        cases taken
  | caseRight pure _ evaluated onLeft _ rightRealizes =>
      refine fun scope next store placed =>
        realizes_case _ _ _ pure (emit_sound _) onLeft placed
          (fun other taken => ?_) (fun other taken => ?_)
      · rw [evaluated] at taken
        cases taken
      · rw [evaluated] at taken
        cases taken
        exact rightRealizes
  | vmap pure _ _ _ found bodyRealizes =>
      exact fun scope next store placed =>
        realizes_vmap _ _ pure (emit_sound _) placed bodyRealizes found

/-- The closed module theorem. A closed program with a budgeted table lowers,
and its module's measure, read back, is related to that table. -/
@[trust_claim] theorem lowerWithin_related {result : Ty} {code : ⊢ Prob result}
    {mu : Finite.Table (result.denote Finite.base)} (within : Within budget code () mu) :
    ∃ nu, lowerWithin budget code = some (moduleOf budget code) ∧
      runModule result (moduleOf budget code) = some nu ∧ RelatedMeasure result nu mu := by
  obtain ⟨nu, ran, related⟩ :=
    related_of_realizes code (lowerable_sound within [] 1 Store.empty placed_empty)
  exact ⟨nu, lowerWithin_moduleOf budget code (lowerable_of_within within), ran, related⟩

/-- At an arrow-free result type the relation is the budgeted table itself,
decoded. -/
@[trust_claim] theorem lowerWithin_sound {result : Ty} (ground : Ground result = true)
    {code : ⊢ Prob result} {mu : Finite.Table (result.denote Finite.base)}
    (within : Within budget code () mu) :
    ∃ nu, lowerWithin budget code = some (moduleOf budget code) ∧
      runModule result (moduleOf budget code) = some nu ∧
      Equivalent (nu.map (decode result)) (mu.map some) := by
  obtain ⟨nu, lowered, ran, related⟩ := lowerWithin_related within
  exact ⟨nu, lowered, ran, equivalent_of_relatedMeasure ground related⟩

/-- The open module theorem: an open program's module, run at an argument
related to the one the environment holds, is related to its budgeted table
there. -/
@[trust_claim] theorem lowerWithinAt_related {argument result : Ty} {code : [argument] ⊢ Prob result}
    (stored : Value argument) (value : argument.denote Finite.base)
    (related : Related argument stored value) {mu : Finite.Table (result.denote Finite.base)}
    (within : Within budget code (value, ()) mu) :
    ∃ nu, lowerWithinAt budget code = some (moduleAt budget code) ∧
      runModuleAt result (moduleAt budget code) ⟨argument, stored⟩ = some nu ∧
      RelatedMeasure result nu mu := by
  obtain ⟨nu, ran, relatedMeasure⟩ := related_at_of_realizes code stored
    (lowerable_sound within [1] 2 _ (placed_argument stored value related))
  exact ⟨nu, lowerWithinAt_moduleAt budget code (lowerable_of_within within), ran,
    relatedMeasure⟩

/-- The module theorem. A closed loop around an admitted attempt with a finite
table lowers, and its module's measure, read back, is related to the accepted
part of `budget` attempts of that table. -/
@[trust_claim] theorem lowerWithin_loop_related {ty : Ty} (attempt : ⊢ Prob (Option ty))
    (admitted : attempt.lowered = true) (total : ty.total = true)
    (draws : DrawsByThreshold attempt)
    {mu : Finite.Table ((ty% Option ty).denote Finite.base)}
    (out : Finite.Out attempt () mu) :
    ∃ nu, lowerWithin budget (Code.loop attempt) = some (moduleOf budget (Code.loop attempt)) ∧
      runModule ty (moduleOf budget (Code.loop attempt)) = some nu ∧
      RelatedMeasure ty nu (Finite.Table.acceptedWithin mu budget) :=
  lowerWithin_related (.loop (.admitted admitted draws out) total)

/-- At an arrow-free payload the relation is the accepted part itself, decoded. -/
@[trust_claim] theorem lowerWithin_loop_sound {ty : Ty} (ground : Ground ty = true)
    (attempt : ⊢ Prob (Option ty))
    (admitted : attempt.lowered = true) (total : ty.total = true)
    (draws : DrawsByThreshold attempt)
    {mu : Finite.Table ((ty% Option ty).denote Finite.base)}
    (out : Finite.Out attempt () mu) :
    ∃ nu, lowerWithin budget (Code.loop attempt) = some (moduleOf budget (Code.loop attempt)) ∧
      runModule ty (moduleOf budget (Code.loop attempt)) = some nu ∧
      Equivalent (nu.map (decode ty)) ((Finite.Table.acceptedWithin mu budget).map some) :=
  lowerWithin_sound ground (.loop (.admitted admitted draws out) total)

/-- An arrow-free type is tabular: the term evaluator reads every value of it. -/
@[trust_claim] theorem tabular_of_ground : (ty : Ty) → Ground ty = true → Finite.tabular ty = true
  | .product left right, ground | .sum left right, ground => by
      simp only [Ground, Bool.and_eq_true] at ground
      simp only [Finite.tabular, tabular_of_ground left ground.1,
        tabular_of_ground right ground.2, Bool.and_self]
  | .tensor _ element, ground | .list element, ground => by
      simp only [Finite.tabular]
      exact tabular_of_ground element ground
  | .arrow _ _, ground | .thunk _ _, ground => by simp [Ground] at ground
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .real, _ | .nnreal, _ | .positive, _
  | .unitInterval, _ | .index _, _ => rfl

/-- The loop's module means the accepted part of `Code.retry attempt budget`:
integrating any payload integrand against the module's measure, decoded,
integrates it against the retry's finite table with nothing at the exhausted
outcome. -/
@[trust_claim] theorem lowerWithin_loop_retry {ty : Ty} (ground : Ground ty = true)
    (attempt : ⊢ Prob (Option ty))
    (admitted : attempt.lowered = true) (total : ty.total = true)
    (draws : DrawsByThreshold attempt)
    {mu : Finite.Table ((ty% Option ty).denote Finite.base)}
    (out : Finite.Out attempt () mu) :
    ∃ nu retried, lowerWithin budget (Code.loop attempt) =
        some (moduleOf budget (Code.loop attempt)) ∧
      runModule ty (moduleOf budget (Code.loop attempt)) = some nu ∧
      Finite.table? (Code.retry attempt budget) () = some retried ∧
      ∀ integrand : ty.denote Finite.base → Finite.NNTerm,
        ((nu.map (decode ty)).integral fun decoded => decoded.elim Finite.NNTerm.zero integrand).denote =
          (retried.integral (Sum.elim (fun _ => Finite.NNTerm.zero) integrand)).denote := by
  obtain ⟨nu, lowered, ran, equivalent⟩ :=
    lowerWithin_loop_sound ground attempt admitted total draws out
  refine ⟨nu, Finite.Table.retryWithin mu budget, lowered, ran,
    Finite.table?_retry attempt total (tabular_of_ground ty ground) () out budget,
    fun integrand => (equivalent _).trans ?_⟩
  rw [Finite.Table.integral_map]
  exact (Finite.Table.integral_retryWithin mu integrand budget).symm

/-- The open loop, run at an argument related to the environment's: the module
the Gaussian's shape lowers to. Its measure, decoded, is the accepted part of
`Code.retry attempt budget`'s table in that environment. -/
@[trust_claim] theorem lowerWithinAt_loop_retry {argument ty : Ty} (ground : Ground ty = true)
    (attempt : [argument] ⊢ Prob (Option ty))
    (admitted : attempt.lowered = true) (total : ty.total = true)
    (draws : DrawsByThreshold attempt)
    (stored : Value argument) (value : argument.denote Finite.base)
    (related : Related argument stored value)
    {mu : Finite.Table ((ty% Option ty).denote Finite.base)}
    (out : Finite.Out attempt (value, ()) mu) :
    ∃ nu retried, lowerWithinAt budget (Code.loop attempt) =
        some (moduleAt budget (Code.loop attempt)) ∧
      runModuleAt ty (moduleAt budget (Code.loop attempt)) ⟨argument, stored⟩ = some nu ∧
      Finite.table? (Code.retry attempt budget) (value, ()) = some retried ∧
      ∀ integrand : ty.denote Finite.base → Finite.NNTerm,
        ((nu.map (decode ty)).integral fun decoded => decoded.elim Finite.NNTerm.zero integrand).denote =
          (retried.integral (Sum.elim (fun _ => Finite.NNTerm.zero) integrand)).denote := by
  obtain ⟨nu, lowered, ran, relatedMeasure⟩ :=
    lowerWithinAt_related stored value related (.loop (.admitted admitted draws out) total)
  refine ⟨nu, Finite.Table.retryWithin mu budget, lowered, ran,
    Finite.table?_retry attempt total (tabular_of_ground ty ground) (value, ()) out budget,
    fun integrand => (equivalent_of_relatedMeasure ground relatedMeasure _).trans ?_⟩
  rw [Finite.Table.integral_map]
  exact (Finite.Table.integral_retryWithin mu integrand budget).symm

end RePPL.Choir
