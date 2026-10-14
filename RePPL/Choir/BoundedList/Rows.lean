import RePPL.Choir.BoundedList.Enter
import RePPL.Choir.Sound.Carried
import RePPL.Choir.Sound.Draw

/-! Every store a module's measure carries is one a finished tagged run ends in.

`Cover` relates the deterministic evaluator to the tagged runs the bound is
stated over. A module's meaning is a measure, built by `runOps`: a categorical
draw runs the rest of its block at every lane, a code case, a `vmap` and a loop
bind the table of a region, a forward fold binds its region's table once per
element, and a uniform draw grows a decision tree and
integrates it. This module carries the coverage through each of those. A row
of the measure `runOps` returns, at any weight, is the erasure of a store some
`CompleteBlock` finishes in.

The tagged run binds a marker at a uniform draw's level, where the evaluator
leaves the level undefined. The two stores erase alike only when that level
was undefined before, so the measure layer carries `Fresh`: every level from
the next one on is unbound. A closure's body needs no such premise. It runs
through `evalOps`, which has no answer at a uniform draw.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-! ### Fresh levels -/

/-- No level from `next` on is bound. -/
def Fresh (store : TaggedStore) (next : Nat) : Prop :=
  ∀ level, next ≤ level → store level = none

theorem Fresh.mono {store : TaggedStore} {next later : Nat} (fresh : Fresh store next)
    (order : next ≤ later) : Fresh store later :=
  fun level above => fresh level (Nat.le_trans order above)

/-- Binding a level below `next` leaves the levels from `next` on unbound. -/
theorem Fresh.set {store : TaggedStore} {level next : Nat} {tagged : Tagged}
    (fresh : Fresh store next) (below : level < next) : Fresh (store.set level tagged) next := by
  intro probe above
  have other : probe ≠ level := by omega
  simp only [TaggedStore.set, other, ↓reduceIte]
  exact fresh probe above

/-- A draw's marker at an unbound level changes nothing the evaluator reads. -/
theorem erase_mark {store : TaggedStore} {level : Nat} (entry : Entry)
    (unset : store level = none) : (store.set level (entry, .draw)).erase = store.erase := by
  funext probe
  by_cases same : probe = level
  · subst same
    simp [TaggedStore.erase, TaggedStore.set, unset]
  · simp [TaggedStore.erase, TaggedStore.set, same]

theorem levels_positive (op : Op) : 0 < op.levels := by
  cases op
  simp only [Op.levels]
  omega

/-- A finished block binds only the levels it spends. -/
theorem frame : (ops : List Op) → ∀ {store finished : TaggedStore} {next : Nat},
    CompleteBlock store next ops finished →
    ∀ level, level < next ∨ next + Op.levelsOf ops ≤ level → finished level = store level
  | [], _, _, _, done, _, _ => by
      cases done
      rfl
  | op :: rest, store, finished, next, done, level, away => by
      have positive := levels_positive op
      simp only [Op.levelsOf] at away
      have other : level ≠ next := by omega
      cases done with
      | cons first others =>
          rw [frame rest others level (by omega)]
          simp only [TaggedStore.set, other, ↓reduceIte]
      | draw others =>
          simp only [Op.levels, Region.levelsOf] at away
          rw [frame rest others level (by omega)]
          simp only [TaggedStore.set, other, ↓reduceIte]

/-- Two finished runs, the second from where the first ends, are one. -/
theorem block_join {rest : List Op} {final : TaggedStore} :
    (before : List Op) → ∀ {store middle : TaggedStore} {next : Nat},
    CompleteBlock store next before middle →
    CompleteBlock middle (next + Op.levelsOf before) rest final →
    CompleteBlock store next (before ++ rest) final
  | [], _, _, _, done, later => by
      cases done
      simpa only [Op.levelsOf, Nat.add_zero, List.nil_append] using later
  | _ :: others, _, _, _, done, later => by
      cases done with
      | cons step remaining =>
          exact .cons step (block_join others remaining
            (by simpa only [Op.levelsOf, Nat.add_assoc] using later))
      | draw remaining =>
          exact .draw (block_join others remaining
            (by simpa only [Op.levelsOf, Op.levels, Region.levelsOf, Nat.add_zero,
              Nat.add_assoc] using later))

/-! ### What the checker and the evaluator say at a grade boundary -/

/-- A grade boundary splits its block around a `ret`. -/
theorem splitRet_eq : (ops : List Op) → ∀ {before : List Op} {terminator : Op}
    {after : List Op}, splitRet ops = some (before, terminator, after) →
    ops = before ++ terminator :: after ∧ terminator.mnemonic = .ret
  | [], _, _, _, found => by simp [splitRet] at found
  | op :: rest, before, terminator, after, found => by
      simp only [splitRet] at found
      split at found
      · rename_i closes
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, rfl⟩ := found
        exact ⟨rfl, closes⟩
      · split at found
        · cases found
        · rename_i recursed
          simp only [Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl, rfl⟩ := found
          obtain ⟨same, closes⟩ := splitRet_eq rest recursed
          exact ⟨congrArg (List.cons op) same, closes⟩

/-- A finished `ret` has no region, so it spends one level. -/
theorem ret_flat {store : TaggedStore} {next : Nat} {op : Op} {tagged : Tagged}
    (step : CompleteOp store next op tagged) (closes : op.mnemonic = .ret) : op.levels = 1 := by
  cases step with
  | atomic flat _ _ _ =>
      cases op
      simp only [Op.regions] at flat
      subst flat
      simp [Op.levels, Region.levelsOf]
  | left kind _ _ _ _ _ | right kind _ _ _ _ _ =>
      rcases kind with rfl | rfl <;> simp [Op.mnemonic] at closes
  | _ => simp [Op.mnemonic] at closes

/-- The checker's success on a block is its success on a prefix, on the
operation the prefix reaches, and on the rest, the last two at one depth below
the block's. -/
theorem operations_cut {capacity : Nat} {op : Op} {rest : List Op} {final : Environment} :
    (before : List Op) → (fuel : Nat) → (environment : Environment) → (next : Nat) →
    operations fuel capacity environment next (before ++ op :: rest) = some final →
    ∃ depth between summary, depth < fuel ∧
      operations fuel capacity environment next before = some between ∧
      operation depth capacity between (next + Op.levelsOf before) op = some summary ∧
      operations depth capacity (between.set (next + Op.levelsOf before) summary)
        (next + Op.levelsOf before + op.levels) rest = some final
  | [], 0, _, _, checked => by simp [operations] at checked
  | [], fuel + 1, environment, next, checked => by
      simp only [List.nil_append, operations, Option.bind_eq_bind, Option.bind_eq_some_iff]
        at checked
      obtain ⟨summary, onOp, onRest⟩ := checked
      exact ⟨fuel, environment, summary, Nat.lt_succ_self fuel, by simp [operations],
        by simpa only [Op.levelsOf, Nat.add_zero] using onOp,
        by simpa only [Op.levelsOf, Nat.add_zero] using onRest⟩
  | _ :: others, 0, _, _, checked => by simp [operations] at checked
  | first :: others, fuel + 1, environment, next, checked => by
      simp only [List.cons_append, operations, Option.bind_eq_bind, Option.bind_eq_some_iff]
        at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      obtain ⟨depth, between, summary, below, onOthers, onOp, later⟩ :=
        operations_cut others fuel _ _ onRest
      exact ⟨depth, between, summary, Nat.lt_succ_of_lt below,
        by simp only [operations, Option.bind_eq_bind, onFirst, Option.bind_some, onOthers],
        by simpa only [Op.levelsOf, Nat.add_assoc] using onOp,
        by simpa only [Op.levelsOf, Nat.add_assoc] using later⟩

/-- Outside its five measure clauses `runOps` is the deterministic step. -/
theorem runOps_plain {store : Store} {next : Nat} {op : Op} {rest : List Op}
    (drawn : ∀ attributes, op ≠ .mk .uniform [] .unitInterval attributes [])
    (chosen : ∀ weights count attributes,
      op ≠ .mk .categorical [weights] (.index [count]) attributes [])
    (branched : ∀ scrutinee result attributes onLeft onRight,
      op ≠ .mk .codeCase [scrutinee] result attributes [onLeft, onRight])
    (mapped : ∀ values shape element attributes region,
      op ≠ .mk .vmap [values] (.tensor shape element) attributes [region])
    (looped : ∀ result attributes body yielded,
      op ≠ .mk .loop [] result attributes [.mk none body yielded])
    (iterated : ∀ initial values result attributes region,
      op ≠ .mk .listIterate [initial, values] result attributes [region]) :
    runOps store next (op :: rest) =
      (evalOp store next op).bind fun entry =>
        runOps (store.set next entry) (next + op.levels) rest := by
  apply runOps.eq_8
  all_goals
    intros
    rename_i same
    cases same
    first
      | exact drawn _ rfl
      | exact chosen _ _ _ rfl
      | exact branched _ _ _ _ _ rfl
      | exact mapped _ _ _ _ _ rfl
      | exact looped _ _ _ _ rfl
      | exact iterated _ _ _ _ _ rfl

/-! ### Under a live draw -/

theorem plain_step {fuel capacity next : Nat} {environment : Environment} {store : TaggedStore}
    {op : Op} {summary : Summary} {grown : Step Store} {source : Store}
    (checked : operation fuel capacity environment next op = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (ran : (evalOp store.erase next op).map (fun entry => Step.leaf (store.erase.set next entry))
      = some grown)
    (leaf : source ∈ grown.leaves) :
    ∃ entry origin, CompleteOp store next op (entry, origin) ∧ Clean origin ∧
      source = store.erase.set next entry := by
  obtain ⟨entry, evaluated, rfl⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨origin, step, clean⟩ := (covered fuel).1 capacity environment store next op summary
    entry checked related tidy evaluated
  have only : source ∈ [store.erase.set next entry] := leaf
  rw [List.mem_singleton] at only
  exact ⟨entry, origin, step, clean, only⟩

/-- A leaf one operation grows under a live draw is a finished step: either
answer of a comparison against the draw, or the deterministic result. -/
theorem step_covered {fuel capacity draw next : Nat} {environment : Environment}
    {store : TaggedStore} {op : Op} {summary : Summary} {marker : Entry} {grown : Step Store}
    {source : Store} (checked : operation fuel capacity environment next op = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (live : store draw = some (marker, .draw))
    (ran : symOp draw store.erase next op = some grown) (leaf : source ∈ grown.leaves) :
    ∃ entry origin, CompleteOp store next op (entry, origin) ∧ Clean origin ∧
      source = store.erase.set next entry := by
  unfold symOp at ran
  split at ran
  · rename_i left right attributes
    by_cases drawn : left = draw
    · subst drawn
      rw [ite_eq_left rfl] at ran
      obtain ⟨threshold, read, rfl⟩ := Option.map_eq_some_iff.mp ran
      have two : source = store.erase.set next ⟨.bool, true⟩ ∨
          source = store.erase.set next ⟨.bool, false⟩ := by
        simpa [Step.leaves] using leaf
      rcases two with same | same
      · exact ⟨_, .data, .compare true live read, .data, same⟩
      · exact ⟨_, .data, .compare false live read, .data, same⟩
    · rw [ite_eq_right drawn] at ran
      exact plain_step checked related tidy ran leaf
  · exact plain_step checked related tidy ran leaf

/-- Every leaf of the tree a block grows under a live draw is the erasure of a
finished tagged run of that block. -/
theorem leaf_covered {capacity draw : Nat} {marker : Entry} {middle : Store} :
    (ops : List Op) → ∀ {fuel next : Nat} {environment final : Environment}
      {store : TaggedStore} {tree : Step Store},
      operations fuel capacity environment next ops = some final →
      EnvRelated environment store → Tidy store → store draw = some (marker, .draw) →
      draw < next → symOps draw next ops (.leaf store.erase) = some tree →
      middle ∈ tree.leaves →
      ∃ tagged, CompleteBlock store next ops tagged ∧ tagged.erase = middle ∧ Tidy tagged
  | [], _, _, _, _, store, _, _, _, tidy, _, _, grown, leaf => by
      rw [symOps_nil] at grown
      cases grown
      have only : middle ∈ [store.erase] := leaf
      rw [List.mem_singleton] at only
      exact ⟨store, .nil, only.symm, tidy⟩
  | _ :: _, 0, _, _, _, _, _, checked, _, _, _, _, _, _ => by simp [operations] at checked
  | op :: rest, fuel + 1, next, environment, final, store, tree, checked, related, tidy, live,
      below, grown, leaf => by
      simp only [operations, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      rw [symOps_cons, bindM_leaf] at grown
      obtain ⟨stepped, ranFirst, ranRest⟩ := Option.bind_eq_some_iff.mp grown
      rw [symOps_graft] at ranRest
      obtain ⟨source, place, sub, ranSub, within⟩ := bindM_leaves _ stepped ranRest middle leaf
      have ranSub : symOps draw (next + op.levels) rest (.leaf source) = some sub := ranSub
      obtain ⟨entry, origin, step, clean, rfl⟩ :=
        step_covered onFirst related tidy live ranFirst place
      have described := ((sound fuel).1 capacity environment store next op answer onFirst
        related).1 _ step
      rw [← erase_set store next entry clean.live] at ranSub
      have positive := levels_positive op
      obtain ⟨tagged, others, same, done⟩ := leaf_covered rest onRest
        (related.set described next) (tidy.put (fun _ => clean) next)
        (by simp only [TaggedStore.set, Nat.ne_of_lt below, ↓reduceIte]; exact live)
        (by omega) ranSub within
      exact ⟨tagged, .cons step others, same, done⟩

/-! ### What the induction on the fuel carries -/

def RowsBlock (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (ops : List Op) (final : Environment) (table : Finite.Table Store) (middle : Store),
    operations fuel capacity environment next ops = some final → EnvRelated environment store →
    Tidy store → Fresh store next → runOps store.erase next ops = some table →
    Supported table middle →
    ∃ finished, CompleteBlock store next ops finished ∧ finished.erase = middle ∧
      Tidy finished

def RowsRegion (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (body : Region) (argument summary : Summary) (entry : Entry) (origin : Origin) (result : Ty)
    (table : Finite.Table (Value result)) (answer : Value result),
    region fuel capacity environment next body argument = some summary →
    EnvRelated environment store → Covers argument (entry, origin) →
    body.argument.isSome = true → Tidy store → Clean origin → Fresh store (next + 1) →
    runRegion store.erase next body entry result = some table → Supported table answer →
    Yields (store.set next (entry, origin)) (next + 1) body ⟨result, answer⟩

/-- One measure operation finished at a row, and the rest of its block carries
the store that row leaves. -/
abbrev Stepped (store : TaggedStore) (next : Nat) (op : Op) (rest : List Op) (middle : Store) :
    Prop :=
  ∃ entry origin after, CompleteOp store next op (entry, origin) ∧ Clean origin ∧
    runOps (store.erase.set next entry) (next + op.levels) rest = some after ∧
    Supported after middle

/-- A value a block's measure yields is yielded by a finished tagged run. -/
theorem block_yields {fuel capacity next yielded : Nat} {environment final : Environment}
    {store : TaggedStore} {body : List Op} {result : Ty} {table : Finite.Table (Value result)}
    {answer : Value result} (onBlock : RowsBlock fuel)
    (checked : operations fuel capacity environment next body = some final)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : ((runOps store.erase next body).bind fun measure =>
      Finite.bindTable? measure fun last =>
        (last.read yielded result).map Finite.Table.dirac) = some table)
    (row : Supported table answer) :
    ∃ finished origin, CompleteBlock store next body finished ∧
      finished yielded = some (⟨result, answer⟩, origin) ∧ Clean origin := by
  obtain ⟨measure, ranBody, bound⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨last, single, held, read, inside⟩ := bindTable_supported bound row
  obtain ⟨value, found, rfl⟩ := Option.map_eq_some_iff.mp read
  obtain rfl := dirac_supported inside
  obtain ⟨finished, done, rfl, finishedTidy⟩ := onBlock capacity environment store next body
    final measure last checked related tidy fresh ranBody held
  obtain ⟨origin, inFinal, -, clean⟩ := finishedTidy.read found
  exact ⟨finished, origin, done, inFinal, clean⟩

/-! ### One measure operation of each kind -/

theorem categorical_rows {store : TaggedStore} {next weights count : Nat}
    {attributes : List (String × Attr)} {rest : List Op} {table : Finite.Table Store}
    {middle : Store}
    (ran : runOps store.erase next
      (.mk .categorical [weights] (.index [count]) attributes [] :: rest) = some table)
    (row : Supported table middle) :
    Stepped store next (.mk .categorical [weights] (.index [count]) attributes []) rest
      middle := by
  rw [runOps] at ran
  obtain ⟨_, -, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨law, -, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨lane, after, -, ranRest, inside⟩ := bindTable_supported ran row
  exact ⟨_, .data, after, .categorical lane, .data,
    by simpa [Op.levels, Region.levelsOf] using ranRest, inside⟩

set_option maxHeartbeats 400000 in
theorem case_rows {fuel capacity next scrutinee : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)}
    {onLeft onRight : Region} {rest : List Op} {summary : Summary} {table : Finite.Table Store}
    {middle : Store} (onRegion : RowsRegion fuel)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .codeCase [scrutinee] result attributes [onLeft, onRight]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : runOps store.erase next
      (.mk .codeCase [scrutinee] result attributes [onLeft, onRight] :: rest) = some table)
    (row : Supported table middle) :
    Stepped store next (.mk .codeCase [scrutinee] result attributes [onLeft, onRight]) rest
      middle := by
  obtain ⟨first, second, left, right, inEnvironment, -, armedLeft, armedRight, -⟩ :=
    case_checked (.inr rfl) checked
  cases boundLeft : onLeft.argument with
  | none => cases boundRight : onRight.argument <;> simp [runOps, boundLeft, boundRight] at ran
  | some domain =>
      cases boundRight : onRight.argument with
      | none => simp [runOps, boundLeft, boundRight] at ran
      | some other =>
          simp only [runOps, boundLeft, boundRight] at ran
          obtain ⟨value, read, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨measure, ranArm, ran⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨answer, after, held, ranRest, inside⟩ := bindTable_supported ran row
          obtain ⟨origin, inStore, -, clean⟩ := tidy.read read
          have spent : runOps (store.erase.set next ⟨result, answer⟩)
              (next + (Op.mk .codeCase [scrutinee] result attributes [onLeft, onRight]).levels)
              rest = some after := by
            simpa [Op.levels, Region.levelsOf, Nat.add_assoc] using ranRest
          cases related _ _ _ inEnvironment inStore with
          | inl active =>
              obtain ⟨finished, yielded, done, inFinal, yieldedClean⟩ := onRegion capacity
                environment store (next + 1) onLeft first left _ _ result measure answer
                (armedLeft (present active)) related active (by simp [boundLeft]) tidy
                clean.payload (fresh.mono (by omega)) ranArm held
              exact ⟨_, yielded, after, .left (.inr rfl) boundLeft inStore done inFinal rfl,
                yieldedClean, spent, inside⟩
          | inr active =>
              obtain ⟨finished, yielded, done, inFinal, yieldedClean⟩ := onRegion capacity
                environment store (next + 1 + onLeft.levels) onRight second right _ _ result
                measure answer (armedRight (present active)) related active
                (by simp [boundRight]) tidy clean.payload (fresh.mono (by omega)) ranArm held
              exact ⟨_, yielded, after, .right (.inr rfl) boundRight inStore done inFinal rfl,
                yieldedClean, spent, inside⟩

set_option maxHeartbeats 400000 in
/-- The checker's one lane check at a `vmap`, with the tensor it maps. -/
theorem map_checked {fuel capacity next values : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element argument : Ty}
    {attributes : List (String × Attr)} {body : Region} {summary : Summary}
    {source : Value (.tensor shape argument)}
    (checked : operation (fuel + 1) capacity environment next
      (.mk .vmap [values] (.tensor shape element) attributes [body]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (read : store.erase.read values (.tensor shape argument) = some source) :
    ∃ origin item lanes, store values = some (⟨.tensor shape argument, source⟩, origin) ∧
      Clean origin ∧ ∀ index,
        region fuel capacity environment (next + 1) body item = some lanes ∧
        Covers item (⟨argument, source index⟩, origin.lane shape index) := by
  obtain ⟨origin, inStore, -, clean⟩ := tidy.read read
  cases inEnvironment : environment values with
  | none => simp [operation, inEnvironment] at checked
  | some found =>
      cases found with
      | tensor item =>
          simp only [operation, inEnvironment, Option.bind_eq_bind, Option.pure_def,
            Option.bind_some] at checked
          obtain ⟨lanes, -, -, onBody⟩ := lanes_checked checked
          cases related _ _ _ inEnvironment inStore with
          | tensor each =>
              exact ⟨origin, item, lanes, inStore, clean,
                fun index => ⟨onBody index, each index⟩⟩
      | _ => simp [operation, inEnvironment] at checked

theorem map_rows {fuel capacity next values : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element : Ty} {attributes : List (String × Attr)}
    {body : Region} {rest : List Op} {summary : Summary} {table : Finite.Table Store}
    {middle : Store} (onRegion : RowsRegion fuel)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .vmap [values] (.tensor shape element) attributes [body]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : runOps store.erase next
      (.mk .vmap [values] (.tensor shape element) attributes [body] :: rest) = some table)
    (row : Supported table middle) :
    Stepped store next (.mk .vmap [values] (.tensor shape element) attributes [body]) rest
      middle := by
  cases bound : body.argument with
  | none => simp [runOps, bound] at ran
  | some argument =>
      simp only [runOps, bound] at ran
      obtain ⟨source, read, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨measure, built, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨answer, after, held, ranRest, inside⟩ := bindTable_supported ran row
      obtain ⟨origin, item, lanes, inStore, clean, each⟩ :=
        map_checked checked related tidy read
      have lane : ∀ index, ∃ pair : TaggedStore × Origin,
          CompleteBlock
            (store.set (next + 1) (⟨argument, source index⟩, origin.lane shape index))
            (next + 2) body.body pair.1 ∧
          pair.1 body.result = some (⟨element, answer index⟩, pair.2) ∧ Clean pair.2 := by
        intro index
        obtain ⟨single, ranLane, carried⟩ := product_supported shape built held index
        obtain ⟨finished, yielded, done, inFinal, yieldedClean⟩ := onRegion capacity environment
          store (next + 1) body item lanes _ _ element single (answer index) (each index).1
          related (each index).2 (by simp [bound]) tidy (clean.lane shape index)
          (fresh.mono (by omega)) ranLane carried
        exact ⟨(finished, yielded), done, inFinal, yieldedClean⟩
      obtain ⟨choice, chosen⟩ := Classical.axiomOfChoice lane
      exact ⟨_, _, after,
        .vmap bound inStore (fun index => (chosen index).1) (fun index => (chosen index).2.1),
        .lanes fun index => (chosen index).2.2,
        by simpa [Op.levels, Region.levelsOf] using ranRest, inside⟩

theorem loop_rows {fuel capacity next yielded : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {body rest : List Op}
    {summary : Summary} {table : Finite.Table Store} {middle : Store} (onBlock : RowsBlock fuel)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .loop [] result attributes [.mk none body yielded]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : runOps store.erase next
      (.mk .loop [] result attributes [.mk none body yielded] :: rest) = some table)
    (row : Supported table middle) :
    Stepped store next (.mk .loop [] result attributes [.mk none body yielded]) rest middle := by
  simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at checked
  obtain ⟨final, onBody, -⟩ := checked
  cases budget : boundOf attributes with
  | none => simp [runOps, budget] at ran
  | some bound =>
      simp only [runOps, budget] at ran
      obtain ⟨measure, ranBody, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨outcomes, read, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨payload, after, accepted, ranRest, inside⟩ := bindTable_supported ran row
      obtain ⟨finished, origin, attempt, inFinal, clean⟩ := block_yields onBlock onBody related
        tidy (fresh.mono (Nat.le_succ next))
        (Option.bind_eq_some_iff.mpr ⟨measure, ranBody, read⟩)
        (accepted_supported bound accepted)
      exact ⟨_, origin.payload, after, .loop attempt inFinal, clean.payload,
        by simpa [Op.levels, Region.levelsOf, Region.levels] using ranRest, inside⟩

/-- Every row of a forward fold's table ends a finished chain of the region,
each step from a state the checker's call at that step covers. -/
theorem iterated_rows {capacity next : Nat} {environment : Environment} {store : TaggedStore}
    {body : Region} {element state : Ty} (related : EnvRelated environment store)
    (tidy : Tidy store) (fresh : Fresh store (next + 1))
    (bound : body.argument = some (.product element state))
    (carried : elementCarried element = true) :
    (list : List (Value element)) → ∀ {fuel length : Nat} {current summary : Summary}
      {start : Value state} {origin : Origin} {table : Finite.Table (Value state)}
      {answer : Value state}, (∀ depth, depth ≤ fuel → RowsRegion depth) →
    iterate fuel capacity environment next body element length current = some summary →
    list.length ≤ length → Covers current (⟨state, start⟩, origin) → Clean origin →
    iterateTable? (fun head now =>
      runRegion store.erase next body ⟨.product element state, (head, now)⟩ state) list start =
      some table → Supported table answer →
    ∃ ending, Iterated store next body element state list (start, origin) (answer, ending) ∧
      Clean ending
  | [], _, _, _, _, _, _, _, _, _, _, _, _, clean, ran, row => by
      simp only [iterateTable?, Option.some.injEq] at ran
      subst ran
      obtain rfl := dirac_supported row
      exact ⟨_, .empty, clean⟩
  | _ :: _, _, 0, _, _, _, _, _, _, _, _, short, _, _, _, _ => by
      simp at short
  | _ :: _, 0, _ + 1, _, _, _, _, _, _, _, checked, _, _, _, _, _ => by
      simp [iterate] at checked
  | head :: tail, fuel + 1, length + 1, current, summary, start, origin, table, answer, onRegion,
      checked, short, covered, clean, ran, row => by
      simp only [iterate, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨headSummary, profiled, stepSummary, ranBody, joined, unified, rest⟩ := checked
      simp only [iterateTable?] at ran
      obtain ⟨measure, ranStep, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨middle, after, held, ranTail, inside⟩ := bindTable_supported ran row
      have argument : Covers (.pair headSummary current)
          (⟨.product element state, (head, start)⟩, .pair .data origin) :=
        .pair (profile_covers 0 element headSummary profiled head .data
          (carried_within 0 element carried head)) covered
      obtain ⟨finished, yielded, done, inFinal, yieldedClean⟩ := onRegion fuel (Nat.le_succ fuel)
        capacity environment store next body _ stepSummary _ _ state measure middle ranBody related
        argument (by simp [bound]) tidy (.pair .data clean) fresh ranStep held
      have reached := ((sound fuel).2.2.1 capacity environment store next body _ stepSummary _
        ranBody related argument (by simp [bound])).1 finished _ done inFinal
      obtain ⟨ending, chain, ended⟩ := iterated_rows related tidy fresh bound carried tail
        (fun depth small => onRegion depth (Nat.le_succ_of_le small)) rest
        (by simpa using short) (join_right reached unified) yieldedClean ranTail inside
      exact ⟨ending, .visit done inFinal chain, ended⟩

theorem iterate_rows {fuel capacity next initial values : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {body : Region}
    {rest : List Op} {summary : Summary} {table : Finite.Table Store} {middle : Store}
    (onRegion : ∀ depth, depth ≤ fuel → RowsRegion depth)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .listIterate [initial, values] result attributes [body]) = some summary)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : runOps store.erase next
      (.mk .listIterate [initial, values] result attributes [body] :: rest) = some table)
    (row : Supported table middle) :
    Stepped store next (.mk .listIterate [initial, values] result attributes [body]) rest
      middle := by
  cases bound : body.argument with
  | none => simp [runOps, bound] at ran
  | some argument =>
      cases argument with
      | product element state =>
          by_cases same : state = result
          · subst same
            simp only [runOps, bound, dite_true] at ran
            obtain ⟨list, read, ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨start, seedRead, ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨measure, built, ran⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨answer, after, held, ranRest, inside⟩ := bindTable_supported ran row
            obtain ⟨valuesOrigin, inStore, -, -⟩ := tidy.read read
            obtain ⟨origin, seedStore, seen, clean⟩ := tidy.read seedRead
            obtain ⟨length, current, answerSummary, inValues, inInitial, iterated, -⟩ :=
              iterate_checked bound checked
            cases related _ _ _ inValues inStore with
            | list carried bounded =>
                obtain ⟨ending, chain, ended⟩ := iterated_rows related tidy
                  (fresh.mono (by omega)) bound carried list onRegion iterated bounded
                  (related _ _ _ inInitial seedStore) clean built held
                exact ⟨_, ending, after, .iterate bound inStore seen chain, ended,
                  by simpa [Op.levels, Region.levelsOf] using ranRest, inside⟩
          · simp [runOps, bound, same] at ran
      | _ => simp [runOps, bound] at ran

set_option maxHeartbeats 400000 in
/-- A uniform draw: the tree its grade boundary closes is covered leaf by
leaf, the `ret` finishes at each leaf, and the rest of the block runs from the
store that leaves. -/
theorem uniform_rows {fuel capacity next : Nat} {environment final : Environment}
    {store : TaggedStore} {attributes : List (String × Attr)} {rest : List Op}
    {answer : Summary} {table : Finite.Table Store} {middle : Store}
    (below : ∀ depth, depth ≤ fuel → RowsBlock depth)
    (onFirst : operation fuel capacity environment next
      (.mk .uniform [] .unitInterval attributes []) = some answer)
    (onRest : operations fuel capacity (environment.set next answer)
      (next + (Op.mk .uniform [] .unitInterval attributes []).levels) rest = some final)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : runOps store.erase next (.mk .uniform [] .unitInterval attributes [] :: rest) =
      some table)
    (row : Supported table middle) :
    ∃ finished, CompleteBlock store next (.mk .uniform [] .unitInterval attributes [] :: rest)
      finished ∧ finished.erase = middle ∧ Tidy finished := by
  cases uniform_checked onFirst
  have levels : next + (Op.mk .uniform [] .unitInterval attributes []).levels = next + 1 := by
    simp [Op.levels, Region.levelsOf]
  rw [levels] at onRest
  cases separated : splitRet rest with
  | none =>
      rw [runOps] at ran
      split at ran
      · cases ran
      · rename_i found
        rw [separated] at found
        cases found
  | some triple =>
      obtain ⟨before, terminator, after⟩ := triple
      rw [runOps_uniform store.erase next attributes rest before after terminator separated]
        at ran
      obtain ⟨grown, ranTree, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨tree, ranFirst, ranClose⟩ := Option.bind_eq_some_iff.mp ranTree
      obtain ⟨measure, integrated, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨closed, later, held, ranAfter, inside⟩ := bindTable_supported ran row
      obtain ⟨source, place, mapped⟩ :=
        mapM_leaves _ tree ranClose closed (integrate_supported integrated held)
      obtain ⟨entry, evaluated, rfl⟩ := Option.map_eq_some_iff.mp mapped
      obtain ⟨parted, closes⟩ := splitRet_eq rest separated
      subst parted
      have marked : EnvRelated (environment.set next .plain)
          (store.set next (⟨.unit, ()⟩, .draw)) := related.set (.plain rfl) next
      have kept : Tidy (store.set next (⟨.unit, ()⟩, .draw)) :=
        tidy.put (fun live => absurd rfl live) next
      have same : (store.set next (⟨.unit, ()⟩, .draw)).erase = store.erase :=
        erase_mark _ (fresh next (Nat.le_refl next))
      have live : (store.set next (⟨.unit, ()⟩, .draw)) next =
          some (⟨.unit, ()⟩, .draw) := by simp [TaggedStore.set]
      rw [← same] at ranFirst
      obtain ⟨depth, between, summary, small, onBefore, onClose, onAfter⟩ :=
        operations_cut before fuel _ _ onRest
      obtain ⟨tagged, front, rfl, tidied⟩ := leaf_covered before onBefore marked kept live
        (Nat.lt_succ_self next) ranFirst place
      have described := (operations_preserve onBefore marked).1 tagged front
      obtain ⟨origin, step, clean⟩ := (covered depth).1 capacity between tagged _ terminator
        summary entry onClose described tidied evaluated
      have single := ret_flat step closes
      have positive := levels_positive terminator
      have late : Fresh tagged (next + 1 + Op.levelsOf before) := by
        intro level above
        rw [frame before front level (.inr above)]
        exact (fresh.mono (Nat.le_succ next)).set (Nat.lt_succ_self next) level (by omega)
      have covers := ((sound depth).1 capacity between tagged _ terminator summary onClose
        described).1 _ step
      obtain ⟨finished, others, erased, done⟩ := below depth (Nat.le_of_lt small) capacity _
        (tagged.set (next + 1 + Op.levelsOf before) (entry, origin)) _ after final later middle
        onAfter (described.set covers _) (tidied.put (fun _ => clean) _)
        ((late.mono (Nat.le_add_right _ _)).set (by omega))
        (by rw [erase_set tagged _ entry clean.live, single]; exact ranAfter) inside
      exact ⟨finished, .draw (block_join before front (.cons step others)), erased, done⟩

/-! ### The induction on the fuel -/

theorem region_rows {fuel : Nat} (onBlock : RowsBlock fuel) : RowsRegion (fuel + 1) := by
  intro capacity environment store next body argument summary entry origin result table answer
    checked related covered bound tidy clean fresh ran row
  cases fit : fits capacity argument with
  | false => simp [region, fit] at checked
  | true =>
      simp only [region, fit, bound, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨final, onBody, -⟩ := checked
      rw [runRegion, ← erase_set store next entry clean.live] at ran
      exact block_yields onBlock onBody (related.set covered next)
        (tidy.put (fun _ => clean) next) (fresh.set (Nat.lt_succ_self next)) ran row

set_option maxHeartbeats 400000 in
theorem block_rows {fuel : Nat}
    (below : ∀ depth, depth ≤ fuel → RowsBlock depth ∧ RowsRegion depth) :
    RowsBlock (fuel + 1) := by
  intro capacity environment store next ops final table middle checked related tidy fresh ran row
  cases ops with
  | nil =>
      rw [runOps] at ran
      cases ran
      obtain rfl := dirac_supported row
      exact ⟨store, .nil, rfl, tidy⟩
  | cons op rest =>
      simp only [operations, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨answer, onFirst, onRest⟩ := checked
      by_cases drawn : ∃ attributes, op = .mk .uniform [] .unitInterval attributes []
      · obtain ⟨attributes, rfl⟩ := drawn
        exact uniform_rows (fun depth small => (below depth small).1) onFirst onRest related tidy
          fresh ran row
      have stepped : Stepped store next op rest middle := by
        cases fuel with
        | zero => simp [operation] at onFirst
        | succ inner =>
            obtain ⟨onBlock, onRegion⟩ := below inner (Nat.le_succ inner)
            by_cases chosen : ∃ weights count attributes,
                op = .mk .categorical [weights] (.index [count]) attributes []
            · obtain ⟨_, _, _, rfl⟩ := chosen
              exact categorical_rows ran row
            by_cases branched : ∃ scrutinee result attributes onLeft onRight,
                op = .mk .codeCase [scrutinee] result attributes [onLeft, onRight]
            · obtain ⟨_, _, _, _, _, rfl⟩ := branched
              exact case_rows onRegion onFirst related tidy fresh ran row
            by_cases mapped : ∃ values shape element attributes region,
                op = .mk .vmap [values] (.tensor shape element) attributes [region]
            · obtain ⟨_, _, _, _, _, rfl⟩ := mapped
              exact map_rows onRegion onFirst related tidy fresh ran row
            by_cases looped : ∃ result attributes body yielded,
                op = .mk .loop [] result attributes [.mk none body yielded]
            · obtain ⟨_, _, _, _, rfl⟩ := looped
              exact loop_rows onBlock onFirst related tidy fresh ran row
            by_cases iterated : ∃ initial values result attributes region,
                op = .mk .listIterate [initial, values] result attributes [region]
            · obtain ⟨_, _, _, _, _, rfl⟩ := iterated
              exact iterate_rows (fun depth small => (below depth (Nat.le_succ_of_le small)).2)
                onFirst related tidy fresh ran row
            rw [runOps_plain (fun a same => drawn ⟨a, same⟩)
              (fun a b c same => chosen ⟨a, b, c, same⟩)
              (fun a b c d e same => branched ⟨a, b, c, d, e, same⟩)
              (fun a b c d e same => mapped ⟨a, b, c, d, e, same⟩)
              (fun a b c d same => looped ⟨a, b, c, d, same⟩)
              (fun a b c d e same => iterated ⟨a, b, c, d, e, same⟩)] at ran
            obtain ⟨entry, evaluated, ranRest⟩ := Option.bind_eq_some_iff.mp ran
            obtain ⟨origin, step, clean⟩ := (covered (inner + 1)).1 capacity environment store
              next op answer entry onFirst related tidy evaluated
            exact ⟨entry, origin, table, step, clean, ranRest, row⟩
      obtain ⟨entry, origin, after, step, clean, ranRest, inside⟩ := stepped
      have described := ((sound fuel).1 capacity environment store next op answer onFirst
        related).1 _ step
      rw [← erase_set store next entry clean.live] at ranRest
      have positive := levels_positive op
      obtain ⟨finished, others, erased, done⟩ := (below fuel (Nat.le_refl fuel)).1 capacity _ _
        _ rest final after middle onRest (related.set described next)
        (tidy.put (fun _ => clean) next)
        ((fresh.mono (Nat.le_add_right next op.levels)).set (by omega)) ranRest inside
      exact ⟨finished, .cons step others, erased, done⟩

/-- Where the checker accepts, every row of the measure is a finished tagged
run. -/
theorem rows : (fuel : Nat) → ∀ depth, depth ≤ fuel → RowsBlock depth ∧ RowsRegion depth
  | 0, depth, small => by
      obtain rfl : depth = 0 := by omega
      refine ⟨?_, ?_⟩
      · intro capacity environment store next ops final table middle checked related tidy fresh
          ran row
        cases ops with
        | nil =>
            rw [runOps] at ran
            cases ran
            obtain rfl := dirac_supported row
            exact ⟨store, .nil, rfl, tidy⟩
        | cons op rest => simp [operations] at checked
      · intro capacity environment store next body argument summary entry origin result table
          answer checked
        simp [region] at checked
  | fuel + 1, depth, small => by
      by_cases last : depth = fuel + 1
      · subst last
        exact ⟨block_rows (rows fuel), region_rows (rows fuel fuel (Nat.le_refl fuel)).1⟩
      · exact rows fuel depth (by omega)

/-! ### Prefixes -/

/-- A prefix of an accepted block whose measure the evaluator returns: every
store that measure carries is the erasure of a finished tagged run of the
prefix, whatever follows it, and the run leaves the later levels unbound. -/
@[trust_claim] theorem rows_covered {fuel capacity next : Nat} {environment final : Environment}
    {store : TaggedStore} {before rest : List Op} {table : Finite.Table Store} {middle : Store}
    (checked : operations fuel capacity environment next (before ++ rest) = some final)
    (related : EnvRelated environment store) (tidy : Tidy store) (fresh : Fresh store next)
    (ran : runOps store.erase next before = some table) (row : Supported table middle) :
    ∃ tagged, CompleteBlock store next before tagged ∧ tagged.erase = middle ∧ Tidy tagged ∧
      Fresh tagged (next + Op.levelsOf before) := by
  obtain ⟨-, between, onBefore, -⟩ := operations_split before fuel environment next checked
  obtain ⟨tagged, done, same, tidied⟩ := (rows fuel fuel (Nat.le_refl fuel)).1 capacity
    environment store next before between table middle onBefore related tidy fresh ran row
  refine ⟨tagged, done, same, tidied, fun level above => ?_⟩
  rw [frame before done level (.inr above)]
  exact fresh level (by omega)

/-- Under a live draw below the block, every leaf a prefix grows is the
erasure of a finished tagged run of the prefix, and that run keeps the draw's
marker. The leaves are read before integration, so none is dropped for its
weight. -/
@[trust_claim] theorem leaves_covered {fuel capacity draw next : Nat}
    {environment final : Environment} {store : TaggedStore} {before rest : List Op}
    {marker : Entry} {tree : Step Store} {middle : Store}
    (checked : operations fuel capacity environment next (before ++ rest) = some final)
    (related : EnvRelated environment store) (tidy : Tidy store)
    (live : store draw = some (marker, .draw)) (below : draw < next)
    (grown : symOps draw next before (.leaf store.erase) = some tree)
    (leaf : middle ∈ tree.leaves) :
    ∃ tagged, CompleteBlock store next before tagged ∧ tagged.erase = middle ∧ Tidy tagged ∧
      tagged draw = some (marker, .draw) := by
  obtain ⟨-, between, onBefore, -⟩ := operations_split before fuel environment next checked
  obtain ⟨tagged, done, same, tidied⟩ :=
    leaf_covered before onBefore related tidy live below grown leaf
  exact ⟨tagged, done, same, tidied, (frame before done draw (.inl below)).trans live⟩

end RePPL.Choir.BoundedList.Reach
