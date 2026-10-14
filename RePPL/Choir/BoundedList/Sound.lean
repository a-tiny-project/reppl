import RePPL.Choir.BoundedList.Reach

/-! The checker's transfers describe what each operation produces.

Each lemma takes the checker's own answer on one operation and one completed
execution of that operation, and concludes that the answer describes the
result. The induction over the checker's fuel assembles them.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-- A level the evaluator sees holds the same entry in the tagged store. -/
theorem erase_some {store : TaggedStore} {level : Nat} {entry : Entry}
    (found : store.erase level = some entry) : ∃ origin, store level = some (entry, origin) := by
  unfold TaggedStore.erase at found
  split at found
  · cases found
  · cases found
    exact ⟨_, by assumption⟩
  · cases found

/-- A typed read the evaluator makes succeeds at the same value in the tagged
store. -/
theorem erase_read {store : TaggedStore} {level : Nat} {ty : Ty} {value : Value ty}
    (found : store.erase.read level ty = some value) :
    ∃ origin, store level = some (⟨ty, value⟩, origin) := by
  unfold Store.read at found
  split at found
  · cases found
  · rename_i entry inStore
    obtain ⟨origin, tagged⟩ := erase_some inStore
    cases entry with
    | mk actual stored =>
        split at found
        · rename_i same
          dsimp only at same
          subst same
          cases found
          exact ⟨origin, tagged⟩
        · cases found

/-- What the checker and the evaluator both read at a level is described. -/
theorem read_covered {environment : Environment} {store : TaggedStore} {level : Nat} {ty : Ty}
    {value : Value ty} {summary : Summary} (related : EnvRelated environment store)
    (inEnvironment : environment level = some summary)
    (found : store.erase.read level ty = some value) :
    ∃ origin, store level = some (⟨ty, value⟩, origin) ∧
      Covers summary (⟨ty, value⟩, origin) := by
  obtain ⟨origin, tagged⟩ := erase_read found
  exact ⟨origin, tagged, related level summary _ inEnvironment tagged⟩

set_option maxHeartbeats 400000 in
theorem nil_covers {environment : Environment} {store : TaggedStore} {next : Nat} {element : Ty}
    {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (checked : direct environment next (.mk .listNil [] (.list element) attributes []) =
      some summary)
    (step : CompleteOp store next (.mk .listNil [] (.list element) attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.some.injEq] at ran
      subst ran
      simp only [direct] at checked
      split at checked
      · rename_i carried
        cases checked
        exact .list carried (Nat.le_refl 0)
      · cases checked

set_option maxHeartbeats 400000 in
theorem cons_covers {environment : Environment} {store : TaggedStore} {next head tail : Nat}
    {element : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .listCons [head, tail] (.list element) attributes []) =
      some summary)
    (step : CompleteOp store next (.mk .listCons [head, tail] (.list element) attributes [])
      tagged) : Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ran
      obtain ⟨first, _, rest, read, rfl⟩ := ran
      cases carried : elementCarried element with
      | false => simp [direct, carried] at checked
      | true =>
          cases inEnvironment : environment tail with
          | none => simp [direct, carried, inEnvironment] at checked
          | some found =>
              obtain ⟨_, _, covered⟩ := read_covered related inEnvironment read
              cases covered with
              | plain listCarried => simp [elementCarried] at listCarried
              | list _ bounded =>
                  simp [direct, carried, inEnvironment] at checked
                  subst checked
                  exact .list carried (Nat.succ_le_succ bounded)

set_option maxHeartbeats 400000 in
theorem ret_covers {environment : Environment} {store : TaggedStore} {next child : Nat}
    {result : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .ret [child] result attributes []) = some summary)
    (step : CompleteOp store next (.mk .ret [child] result attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.map_eq_some_iff] at ran
      obtain ⟨value, read, rfl⟩ := ran
      simp only [direct] at checked
      obtain ⟨origin, inStore, covered⟩ := read_covered related checked read
      simpa only [flow, TaggedStore.origin, inStore] using covered

set_option maxHeartbeats 400000 in
theorem view_covers {environment : Environment} {store : TaggedStore} {next child : Nat}
    {element other : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next
      (.mk .listView [child] (.sum .unit (.product element (.list other))) attributes []) =
      some summary)
    (step : CompleteOp store next
      (.mk .listView [child] (.sum .unit (.product element (.list other))) attributes [])
      tagged) : Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp] at ran
      split at ran
      · rename_i same
        subst same
        simp only [Option.map_eq_some_iff] at ran
        obtain ⟨values, read, rfl⟩ := ran
        cases inEnvironment : environment child with
        | none => simp [direct, inEnvironment] at checked
        | some found =>
            obtain ⟨_, _, covered⟩ := read_covered related inEnvironment read
            cases covered with
            | plain listCarried => simp [elementCarried] at listCarried
            | @list _ _ bound _ carried bounded =>
                by_cases zero : bound = 0
                · simp [direct, inEnvironment, zero] at checked
                  subst checked
                  cases values with
                  | nil => exact .inl (.plain rfl)
                  | cons head rest => simp [zero] at bounded
                · cases profiled : profile 0 element with
                  | none => simp [direct, inEnvironment, zero, profiled] at checked
                  | some headSummary =>
                      simp [direct, inEnvironment, zero, profiled] at checked
                      subst checked
                      cases values with
                      | nil => exact .inl (.plain rfl)
                      | cons head rest =>
                          exact .inr (.pair
                            (profile_covers 0 element headSummary profiled head _
                              (carried_within 0 element carried head))
                            (.list carried (show rest.length ≤ bound - 1 by
                              simp only [List.length_cons] at bounded
                              omega)))
      · cases ran

set_option maxHeartbeats 400000 in
theorem pair_covers {environment : Environment} {store : TaggedStore} {next first second : Nat}
    {left right : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next
      (.mk .pair [first, second] (.product left right) attributes []) = some summary)
    (step : CompleteOp store next (.mk .pair [first, second] (.product left right) attributes [])
      tagged) : Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ran
      obtain ⟨head, readHead, rest, readRest, rfl⟩ := ran
      cases onFirst : environment first with
      | none => simp [direct, onFirst] at checked
      | some firstSummary =>
          cases onSecond : environment second with
          | none => simp [direct, onFirst, onSecond] at checked
          | some secondSummary =>
              simp [direct, onFirst, onSecond] at checked
              subst checked
              obtain ⟨_, inFirst, coveredFirst⟩ := read_covered related onFirst readHead
              obtain ⟨_, inSecond, coveredSecond⟩ := read_covered related onSecond readRest
              exact .pair
                (by simpa only [flow, Origin.left, TaggedStore.origin, inFirst] using coveredFirst)
                (by simpa only [flow, Origin.right, TaggedStore.origin, inSecond]
                  using coveredSecond)

set_option maxHeartbeats 400000 in
theorem inl_covers {environment : Environment} {store : TaggedStore} {next child : Nat}
    {left right : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .inl [child] (.sum left right) attributes []) =
      some summary)
    (step : CompleteOp store next (.mk .inl [child] (.sum left right) attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.map_eq_some_iff] at ran
      obtain ⟨value, read, rfl⟩ := ran
      cases inEnvironment : environment child with
      | none => simp [direct, inEnvironment] at checked
      | some found =>
          simp [direct, inEnvironment] at checked
          subst checked
          obtain ⟨_, inStore, covered⟩ := read_covered related inEnvironment read
          exact .inl (by simpa only [flow, Origin.payload, TaggedStore.origin, inStore]
            using covered)

set_option maxHeartbeats 400000 in
theorem inr_covers {environment : Environment} {store : TaggedStore} {next child : Nat}
    {left right : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .inr [child] (.sum left right) attributes []) =
      some summary)
    (step : CompleteOp store next (.mk .inr [child] (.sum left right) attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.map_eq_some_iff] at ran
      obtain ⟨value, read, rfl⟩ := ran
      cases inEnvironment : environment child with
      | none => simp [direct, inEnvironment] at checked
      | some found =>
          simp [direct, inEnvironment] at checked
          subst checked
          obtain ⟨_, inStore, covered⟩ := read_covered related inEnvironment read
          exact .inr (by simpa only [flow, Origin.payload, TaggedStore.origin, inStore]
            using covered)

set_option maxHeartbeats 400000 in
theorem select_covers {environment : Environment} {store : TaggedStore}
    {next condition onTrue onFalse : Nat} {result : Ty} {attributes : List (String × Attr)}
    {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store) (checked : direct environment next
      (.mk .select [condition, onTrue, onFalse] result attributes []) = some summary)
    (step : CompleteOp store next (.mk .select [condition, onTrue, onFalse] result attributes [])
      tagged) : Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ran
      obtain ⟨flag, readFlag, value, read, rfl⟩ := ran
      cases whenTrue : environment onTrue with
      | none => simp [direct, whenTrue] at checked
      | some trueSummary =>
          cases whenFalse : environment onFalse with
          | none => simp [direct, whenTrue, whenFalse] at checked
          | some falseSummary =>
              simp [direct, whenTrue, whenFalse] at checked
              cases flag with
              | true =>
                  obtain ⟨_, inStore, covered⟩ := read_covered related whenTrue read
                  have joined := join_left covered checked
                  simpa only [flow, readFlag, TaggedStore.origin, inStore] using joined
              | false =>
                  obtain ⟨_, inStore, covered⟩ := read_covered related whenFalse read
                  have joined := join_right covered checked
                  simpa only [flow, readFlag, TaggedStore.origin, inStore] using joined

set_option maxHeartbeats 400000 in
theorem lam_covers {environment : Environment} {store : TaggedStore} {next : Nat}
    {argument result : Ty} {attributes : List (String × Attr)} {region : Region}
    {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store) (checked : direct environment next
      (.mk .lam [] (.arrow argument result) attributes [region]) = some summary)
    (step : CompleteOp store next (.mk .lam [] (.arrow argument result) attributes [region])
      tagged) : Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed => cases flat
  | lam bound =>
      simp [direct] at checked
      subst checked
      exact .closure bound related

/-- A region-free scalar operation yields a value of its declared, carried
type. -/
theorem scalar_covers {store : TaggedStore} {next : Nat} {op : Op} {summary : Summary}
    {tagged : Tagged} (flag : headOperation next op = true)
    (profiled : profile 0 op.result = some summary) (step : CompleteOp store next op tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      rename_i entry
      simp only [headOperation, Bool.and_eq_true] at flag
      cases entry with
      | mk ty value =>
          dsimp only at typed
          subst typed
          exact profile_covers 0 _ _ profiled value _ (carried_within 0 _ flag.1.1.1 value)
  | compare answer live read =>
      simp only [Op.result, profile, Option.some.injEq] at profiled
      subst profiled
      exact .plain rfl
  | _ => simp [headOperation, Op.regions, Op.mnemonic] at flag

set_option maxHeartbeats 400000 in
theorem first_covers {environment : Environment} {store : TaggedStore} {next child : Nat}
    {result : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .first [child] result attributes []) = some summary)
    (step : CompleteOp store next (.mk .first [child] result attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.bind_eq_some_iff] at ran
      obtain ⟨entry, found, projected⟩ := ran
      obtain ⟨origin, inStore⟩ := erase_some found
      cases inEnvironment : environment child with
      | none => simp [direct, inEnvironment] at checked
      | some childSummary =>
          have covered := related child childSummary _ inEnvironment inStore
          cases covered with
          | plain carried =>
              split at projected
              · rename_i left right value
                split at projected
                · rename_i same
                  subst same
                  cases projected
                  simp only [elementCarried, Bool.and_eq_true] at carried
                  simp [direct, inEnvironment, carried.1] at checked
                  subst checked
                  exact .plain carried.1
                · cases projected
              · cases projected
          | pair onLeft onRight =>
              simp only at projected
              split at projected
              · rename_i same
                subst same
                cases projected
                simp [direct, inEnvironment] at checked
                subst checked
                simpa only [flow, TaggedStore.origin, inStore] using onLeft
              · cases projected
          | _ => simp [direct, inEnvironment] at checked

set_option maxHeartbeats 400000 in
theorem second_covers {environment : Environment} {store : TaggedStore} {next child : Nat}
    {result : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .second [child] result attributes []) = some summary)
    (step : CompleteOp store next (.mk .second [child] result attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.bind_eq_some_iff] at ran
      obtain ⟨entry, found, projected⟩ := ran
      obtain ⟨origin, inStore⟩ := erase_some found
      cases inEnvironment : environment child with
      | none => simp [direct, inEnvironment] at checked
      | some childSummary =>
          have covered := related child childSummary _ inEnvironment inStore
          cases covered with
          | plain carried =>
              split at projected
              · rename_i left right value
                split at projected
                · rename_i same
                  subst same
                  cases projected
                  simp only [elementCarried, Bool.and_eq_true] at carried
                  simp [direct, inEnvironment, carried.2] at checked
                  subst checked
                  exact .plain carried.2
                · cases projected
              · cases projected
          | pair onLeft onRight =>
              simp only at projected
              split at projected
              · rename_i same
                subst same
                cases projected
                simp [direct, inEnvironment] at checked
                subst checked
                simpa only [flow, TaggedStore.origin, inStore] using onRight
              · cases projected
          | _ => simp [direct, inEnvironment] at checked

set_option maxHeartbeats 400000 in
theorem index_covers {environment : Environment} {store : TaggedStore} {next tensor index : Nat}
    {result : Ty} {attributes : List (String × Attr)} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store)
    (checked : direct environment next (.mk .tensorIndex [tensor, index] result attributes []) =
      some summary)
    (step : CompleteOp store next (.mk .tensorIndex [tensor, index] result attributes []) tagged) :
    Covers summary tagged := by
  cases step with
  | atomic flat plain ran typed =>
      simp only [evalOp, Option.bind_eq_some_iff] at ran
      obtain ⟨entry, found, projected⟩ := ran
      obtain ⟨origin, inStore⟩ := erase_some found
      cases inEnvironment : environment tensor with
      | none => simp [direct, inEnvironment] at checked
      | some tensorSummary =>
          have covered := related tensor tensorSummary _ inEnvironment inStore
          cases covered with
          | tensor each =>
              simp only at projected
              split at projected
              · rename_i same
                subst same
                simp only [Option.map_eq_some_iff] at projected
                obtain ⟨coordinate, readIndex, rfl⟩ := projected
                simp [direct, inEnvironment] at checked
                subst checked
                simpa only [flow, inStore, readIndex] using each coordinate
              · cases projected
          | _ => simp [direct, inEnvironment] at checked

/-- The checker's direct transfer describes the result of every region-free
operation it accepts. -/
@[trust_claim] theorem direct_sound {environment : Environment} {store : TaggedStore}
    {next : Nat} {op : Op} {summary : Summary} {tagged : Tagged}
    (related : EnvRelated environment store) (checked : direct environment next op = some summary)
    (step : CompleteOp store next op tagged) : Covers summary tagged := by
  have original := checked
  unfold direct at checked
  split at checked
  all_goals first
    | exact nil_covers original step
    | exact cons_covers related original step
    | exact view_covers related original step
    | exact inl_covers related original step
    | exact inr_covers related original step
    | exact index_covers related original step
    | exact pair_covers related original step
    | exact first_covers related original step
    | exact second_covers related original step
    | exact select_covers related original step
    | exact ret_covers related original step
    | exact lam_covers related original step
    | cases checked
    | (split at checked
       · exact scalar_covers (by assumption) checked step
       · cases checked)

end RePPL.Choir.BoundedList.Reach
