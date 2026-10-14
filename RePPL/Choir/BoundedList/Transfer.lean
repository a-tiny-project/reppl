import RePPL.Choir.BoundedList.Sound

/-! What the list checker's success on one operation means.

Each lemma takes the checker's answer on one kind of operation, and the
meaning of the checker's calls on smaller fuel as hypotheses. It concludes
that the answer describes every result of the operation and that everything
the operation produces is within the capacity. The induction on the fuel
discharges the hypotheses.
-/

set_option autoImplicit false

namespace RePPL.Choir.BoundedList.Reach

open RePPL.Ch RePPL.Choir.BoundedList.Analysis

/-- Every list the value holds is within the capacity. -/
abbrev Bounded (capacity : Nat) (tagged : Tagged) : Prop :=
  Within capacity tagged.1.ty tagged.1.value

/-- A summary describes every result of the operation, and everything the
operation produces is within the capacity. -/
abbrev Kept (capacity : Nat) (store : TaggedStore) (next : Nat) (op : Op)
    (summary : Summary) : Prop :=
  (∀ tagged, CompleteOp store next op tagged → Covers summary tagged) ∧
    ∀ tagged, OccursOp store next op tagged → Bounded capacity tagged

/-- The same for a region's body, from the store its caller binds. -/
abbrev Ran (capacity : Nat) (store : TaggedStore) (next : Nat) (body : Region)
    (summary : Summary) : Prop :=
  (∀ finished tagged, CompleteBlock store next body.body finished →
      finished body.result = some tagged → Covers summary tagged) ∧
    ∀ tagged, OccursBlock store next body.body tagged → Bounded capacity tagged

/-- Both calls of one fold visit stay within the capacity. -/
abbrev Visit (capacity level : Nat) (region : Region) (captured : TaggedStore) (element : Ty)
    (head : Value element) (accumulator : Tagged) : Prop :=
  (∀ tagged, OccursBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2)
      region.body tagged → Bounded capacity tagged) ∧
    ∀ first curried innerLevel innerRegion (innerCaptured : TaggedStore) tagged,
      CompleteBlock (captured.set (level + 1) (⟨element, head⟩, .data)) (level + 2) region.body
        first →
      first region.result = some (curried, .closure innerLevel innerRegion innerCaptured) →
      OccursBlock (innerCaptured.set (innerLevel + 1) accumulator) (innerLevel + 2)
        innerRegion.body tagged → Bounded capacity tagged

/-- A summary describes every accumulator of a fold over the list, and every
visit stays within the capacity. -/
abbrev Folds (capacity level : Nat) (region : Region) (captured : TaggedStore) (element : Ty)
    (list : List (Value element)) (start : Tagged) (summary : Summary) : Prop :=
  (∀ answer, Folded (.closure level region captured) element list start answer →
      Covers summary answer) ∧
    ∀ front head back accumulator, list = front ++ head :: back →
      Folded (.closure level region captured) element back start accumulator →
      Visit capacity level region captured element head accumulator

def OpSound (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat) (op : Op)
    (summary : Summary), operation fuel capacity environment next op = some summary →
    EnvRelated environment store → Kept capacity store next op summary

def BlockSound (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (ops : List Op) (final : Environment),
    operations fuel capacity environment next ops = some final → EnvRelated environment store →
    (∀ finished, CompleteBlock store next ops finished → EnvRelated final finished) ∧
      ∀ tagged, OccursBlock store next ops tagged → Bounded capacity tagged

def RegionSound (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (body : Region) (argument summary : Summary) (value : Tagged),
    region fuel capacity environment next body argument = some summary →
    EnvRelated environment store → Covers argument value → body.argument.isSome = true →
    Ran capacity (store.set next value) (next + 1) body summary

def ApplySound (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (function argument summary : Summary) (entry : Entry) (level : Nat)
    (body : Region) (captured : TaggedStore) (value : Tagged),
    Analysis.apply fuel capacity function argument = some summary →
    Covers function (entry, .closure level body captured) → Covers argument value →
    Ran capacity (captured.set (level + 1) value) (level + 2) body summary

def FoldSound (fuel : Nat) : Prop :=
  ∀ (capacity length : Nat) (function initial summary : Summary) (level : Nat) (region : Region)
    (captured : TaggedStore) (element range : Ty) (stepValue : Value (.arrow element range))
    (list : List (Value element)) (start : Tagged),
    fold fuel capacity length function initial = some summary →
    Covers function (⟨.arrow element range, stepValue⟩, .closure level region captured) →
    elementCarried element = true → list.length ≤ length → Covers initial start →
    Folds capacity level region captured element list start summary

/-- A summary describes every state a forward fold of the region over the list
ends in, and every step stays within the capacity. -/
abbrev Iterates (capacity : Nat) (store : TaggedStore) (next : Nat) (body : Region)
    (element state : Ty) (list : List (Value element)) (start : Value state × Origin)
    (summary : Summary) : Prop :=
  (∀ answer, Iterated store next body element state list start answer →
      Covers summary (⟨state, answer.1⟩, answer.2)) ∧
    ∀ front head back current tagged, list = front ++ head :: back →
      Iterated store next body element state front start current →
      OccursBlock (store.set next (⟨.product element state, (head, current.1)⟩,
        .pair .data current.2)) (next + 1) body.body tagged → Bounded capacity tagged

def IterateSound (fuel : Nat) : Prop :=
  ∀ (capacity : Nat) (environment : Environment) (store : TaggedStore) (next : Nat)
    (body : Region) (element state : Ty) (length : Nat) (current summary : Summary)
    (list : List (Value element)) (start : Value state × Origin),
    iterate fuel capacity environment next body element length current = some summary →
    EnvRelated environment store → body.argument = some (.product element state) →
    elementCarried element = true → list.length ≤ length →
    Covers current (⟨state, start.1⟩, start.2) →
    Iterates capacity store next body element state list start summary

/-! ### What the pieces share -/

theorem present {summary : Summary} {tagged : Tagged} (covered : Covers summary tagged) :
    summary ≠ .absent := by
  intro same
  subst same
  cases covered

theorem visible_some {store : TaggedStore} {level : Nat} {tagged : Tagged}
    (seen : store.visible level = some tagged) : store level = some tagged := by
  cases found : store level with
  | none => simp [TaggedStore.visible, found] at seen
  | some value =>
      obtain ⟨entry, origin⟩ := value
      cases origin <;> simp [TaggedStore.visible, found] at seen <;> (subst seen; rfl)

theorem EnvRelated.empty : EnvRelated Environment.empty (fun _ => none) := by
  intro probe summary tagged found
  simp [Environment.empty] at found

/-- Every result has its operation's declared type. -/
theorem complete_typed {store : TaggedStore} {next : Nat} {op : Op} {tagged : Tagged}
    (step : CompleteOp store next op tagged) : tagged.1.ty = op.result := by
  cases step <;> first | rfl | assumption | simpa [Op.result]

theorem plain_covers {store : TaggedStore} {next : Nat} {op : Op} {tagged : Tagged}
    (carried : elementCarried op.result = true) (step : CompleteOp store next op tagged) :
    Covers .plain tagged := by
  obtain ⟨entry, origin⟩ := tagged
  exact .plain (by rw [show entry.ty = op.result from complete_typed step]; exact carried)

theorem lanes_cover {item : Summary} {shape : Shape} {element : Ty}
    {table : Shape.Index shape → Value element} {origins : Shape.Index shape → Origin}
    (each : ∀ index, Covers item (⟨element, table index⟩, origins index)) :
    Covers (.tensor item) (⟨.tensor shape element, table⟩, .lanes shape origins) :=
  .tensor fun index => by simpa [Origin.lane] using each index

/-- A shape with a zero extent has no index. -/
theorem index_absurd :
    (shape : Shape) → shape.foldr (· * ·) 1 = 0 → Shape.Index shape → False
  | [], empty, _ => by simp at empty
  | extent :: rest, empty, index => by
      have pair : Fin extent × Shape.Index rest := index
      simp only [List.foldr_cons, Nat.mul_eq_zero] at empty
      rcases empty with none | deeper
      · have small := pair.1.isLt
        omega
      · exact index_absurd rest deeper pair.2

theorem snoc_cases {α : Type} :
    (list : List α) → list = [] ∨ ∃ front last, list = front ++ [last]
  | [] => .inl rfl
  | head :: tail => by
      rcases snoc_cases tail with empty | ⟨front, last, same⟩
      · exact .inr ⟨[], head, by simp [empty]⟩
      · exact .inr ⟨head :: front, last, by simp [same]⟩

/-- A fold over an append is a fold over the back, then one over the front. -/
theorem folded_append {step : Origin} {element : Ty} {start answer : Tagged} :
    (front back : List (Value element)) → Folded step element (front ++ back) start answer →
    ∃ middle, Folded step element back start middle ∧ Folded step element front middle answer
  | [], _, folded => ⟨answer, folded, .empty⟩
  | head :: front, back, folded => by
      have whole : Folded step element (head :: (front ++ back)) start answer := folded
      cases whole with
      | visit suffix headCall partialCall tailCall yielded =>
          obtain ⟨middle, onBack, onFront⟩ := folded_append front back suffix
          exact ⟨middle, onBack, .visit onFront headCall partialCall tailCall yielded⟩

/-! ### The checker's own guards -/

theorem kept_fits {capacity : Nat} {answer summary : Summary}
    (kept : (if fits capacity answer = true then some answer else none) = some summary) :
    summary = answer ∧ fits capacity answer = true := by
  split at kept
  · exact ⟨(Option.some.inj kept).symm, by assumption⟩
  · cases kept

/-- A tensor's lanes are checked once, unless it has none. -/
theorem lanes_checked {capacity : Nat} {shape : Shape} {body : Option Summary}
    {summary : Summary}
    (checked : (if shape.foldr (· * ·) 1 = 0 then
        (if fits capacity (.tensor .absent) = true then some (Summary.tensor .absent) else none)
      else body.bind fun item =>
        if fits capacity (.tensor item) = true then some (Summary.tensor item) else none) =
      some summary) :
    ∃ item, summary = .tensor item ∧ fits capacity summary = true ∧
      (Shape.Index shape → body = some item) := by
  split at checked
  · obtain ⟨same, fit⟩ := kept_fits checked
    exact ⟨.absent, same, same ▸ fit, fun index =>
      (index_absurd shape (by assumption) index).elim⟩
  · simp only [Option.bind_eq_some_iff] at checked
    obtain ⟨item, onBody, kept⟩ := checked
    obtain ⟨same, fit⟩ := kept_fits kept
    exact ⟨item, same, same ▸ fit, fun _ => onBody⟩

set_option maxHeartbeats 400000 in
theorem case_checked {fuel capacity next scrutinee : Nat} {environment : Environment}
    {mnemonic : Mnemonic} {result : Ty} {attributes : List (String × Attr)}
    {onLeft onRight : Region} {summary : Summary}
    (kind : mnemonic = .valueCase ∨ mnemonic = .codeCase)
    (checked : operation (fuel + 1) capacity environment next
      (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) = some summary) :
    ∃ first second left right, environment scrutinee = some (.choice first second) ∧
      fits capacity summary = true ∧
      (first ≠ .absent →
        region fuel capacity environment (next + 1) onLeft first = some left) ∧
      (second ≠ .absent →
        region fuel capacity environment (next + 1 + onLeft.levels) onRight second =
          some right) ∧
      join left right = some summary := by
  obtain rfl | rfl := kind <;>
    (cases inEnvironment : environment scrutinee with
     | none => simp [operation, inEnvironment] at checked
     | some found =>
         cases found with
         | choice first second =>
             simp only [operation, inEnvironment, Option.bind_eq_bind, Option.pure_def,
               Option.bind_some] at checked
             split at checked
             · split at checked
               · simp only [Option.bind_eq_some_iff] at checked
                 obtain ⟨answer, joined, kept⟩ := checked
                 obtain ⟨same, fit⟩ := kept_fits kept
                 subst same
                 exact ⟨_, _, .absent, .absent, rfl, fit,
                   fun present => absurd (by first | rfl | assumption) present,
                   fun present => absurd (by first | rfl | assumption) present, joined⟩
               · simp only [Option.bind_eq_some_iff] at checked
                 obtain ⟨right, armedRight, answer, joined, kept⟩ := checked
                 obtain ⟨same, fit⟩ := kept_fits kept
                 subst same
                 exact ⟨_, _, .absent, right, rfl, fit,
                   fun present => absurd (by first | rfl | assumption) present,
                   fun _ => armedRight, joined⟩
             · simp only [Option.bind_eq_some_iff] at checked
               obtain ⟨left, armedLeft, rest⟩ := checked
               split at rest
               · simp only [Option.bind_eq_some_iff] at rest
                 obtain ⟨answer, joined, kept⟩ := rest
                 obtain ⟨same, fit⟩ := kept_fits kept
                 subst same
                 exact ⟨_, _, left, .absent, rfl, fit, fun _ => armedLeft,
                   fun present => absurd (by first | rfl | assumption) present, joined⟩
               · simp only [Option.bind_eq_some_iff] at rest
                 obtain ⟨right, armedRight, answer, joined, kept⟩ := rest
                 obtain ⟨same, fit⟩ := kept_fits kept
                 subst same
                 exact ⟨_, _, left, right, rfl, fit, fun _ => armedLeft, fun _ => armedRight,
                   joined⟩
         | _ => simp [operation, inEnvironment] at checked)

/-! ### One operation of each kind -/

theorem flat_kept {capacity next : Nat} {environment : Environment} {store : TaggedStore}
    {op : Op} {summary : Summary} (related : EnvRelated environment store)
    (fit : fits capacity summary = true) (flat : direct environment next op = some summary) :
    Kept capacity store next op summary := by
  have covers : ∀ tagged, CompleteOp store next op tagged → Covers summary tagged :=
    fun _ step => direct_sound related flat step
  refine ⟨covers, fun tagged occurs => ?_⟩
  cases occurs with
  | result finished => exact covers_within (covers _ finished) fit
  | left kind =>
      obtain rfl | rfl := kind <;> simp [direct, headOperation, Op.regions, Op.mnemonic] at flat
  | right kind =>
      obtain rfl | rfl := kind <;> simp [direct, headOperation, Op.regions, Op.mnemonic] at flat
  | _ => simp [direct, headOperation, Op.regions, Op.mnemonic] at flat

set_option maxHeartbeats 400000 in
theorem app_kept {fuel capacity next function argument : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {summary : Summary}
    (onApply : ApplySound fuel) (related : EnvRelated environment store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .app [function, argument] result attributes []) = some summary) :
    Kept capacity store next (.mk .app [function, argument] result attributes []) summary := by
  simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at checked
  obtain ⟨onFunction, inFunction, onArgument, inArgument, answer, applied, kept⟩ := checked
  obtain ⟨same, fit⟩ := kept_fits kept
  subst same
  have called : ∀ {entry : Entry} {level : Nat} {region : Region} {captured : TaggedStore}
      {value : Tagged}, store function = some (entry, .closure level region captured) →
      store.visible argument = some value →
      Ran capacity (captured.set (level + 1) value) (level + 2) region summary :=
    fun read seen => onApply capacity onFunction onArgument summary _ _ _ _ _ applied
      (related _ _ _ inFunction read) (related _ _ _ inArgument (visible_some seen))
  have covers : ∀ tagged, CompleteOp store next
      (.mk .app [function, argument] result attributes []) tagged → Covers summary tagged := by
    intro tagged step
    cases step with
    | atomic flat direct ran typed => simp [Op.mnemonic] at direct
    | app callee operand body yielded typed => exact (called callee operand).1 _ _ body yielded
  refine ⟨covers, fun tagged occurs => ?_⟩
  cases occurs with
  | result finished => exact covers_within (covers _ finished) fit
  | call read operand inner => exact (called read operand).2 _ inner

theorem case_kept {fuel capacity next scrutinee : Nat} {environment : Environment}
    {store : TaggedStore} {mnemonic : Mnemonic} {result : Ty}
    {attributes : List (String × Attr)} {onLeft onRight : Region} {summary : Summary}
    (onRegion : RegionSound fuel) (related : EnvRelated environment store)
    (kind : mnemonic = .valueCase ∨ mnemonic = .codeCase)
    (checked : operation (fuel + 1) capacity environment next
      (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) = some summary) :
    Kept capacity store next (.mk mnemonic [scrutinee] result attributes [onLeft, onRight])
      summary := by
  obtain ⟨first, second, left, right, inEnvironment, fit, armedLeft, armedRight, joined⟩ :=
    case_checked kind checked
  have viaLeft : ∀ {domain other : Ty} {value : Value domain} {origin : Origin},
      store scrutinee = some (⟨.sum domain other, Sum.inl value⟩, origin) →
      onLeft.argument = some domain →
      Ran capacity (store.set (next + 1) (⟨domain, value⟩, origin.payload)) (next + 1 + 1)
        onLeft left := by
    intro domain other value origin scrutinized bound
    cases related _ _ _ inEnvironment scrutinized with
    | inl active =>
        exact onRegion capacity environment store (next + 1) onLeft first left _
          (armedLeft (present active)) related active (by simp [bound])
  have viaRight : ∀ {domain other : Ty} {value : Value other} {origin : Origin},
      store scrutinee = some (⟨.sum domain other, Sum.inr value⟩, origin) →
      onRight.argument = some other →
      Ran capacity (store.set (next + 1 + onLeft.levels) (⟨other, value⟩, origin.payload))
        (next + 1 + onLeft.levels + 1) onRight right := by
    intro domain other value origin scrutinized bound
    cases related _ _ _ inEnvironment scrutinized with
    | inr active =>
        exact onRegion capacity environment store (next + 1 + onLeft.levels) onRight second right
          _ (armedRight (present active)) related active (by simp [bound])
  have covers : ∀ tagged, CompleteOp store next
      (.mk mnemonic [scrutinee] result attributes [onLeft, onRight]) tagged →
      Covers summary tagged := by
    intro tagged step
    cases step with
    | atomic flat direct ran typed => cases flat
    | left kind bound scrutinized body yielded typed =>
        exact join_left ((viaLeft scrutinized bound).1 _ _ body yielded) joined
    | right kind bound scrutinized body yielded typed =>
        exact join_right ((viaRight scrutinized bound).1 _ _ body yielded) joined
  refine ⟨covers, fun tagged occurs => ?_⟩
  cases occurs with
  | result finished => exact covers_within (covers _ finished) fit
  | left kind bound scrutinized inner => exact (viaLeft scrutinized bound).2 _ inner
  | right kind bound scrutinized inner => exact (viaRight scrutinized bound).2 _ inner

set_option maxHeartbeats 400000 in
theorem tabulate_kept {fuel capacity next : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element : Ty} {attributes : List (String × Attr)}
    {body : Region} {summary : Summary} (onRegion : RegionSound fuel)
    (related : EnvRelated environment store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .tabulate [] (.tensor shape element) attributes [body]) = some summary) :
    Kept capacity store next (.mk .tabulate [] (.tensor shape element) attributes [body])
      summary := by
  simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_some] at checked
  obtain ⟨item, rfl, fit, onBody⟩ := lanes_checked checked
  have lane := fun (index : Shape.Index shape) (bound : body.argument = some (.index shape)) =>
    onRegion capacity environment store (next + 1) body .plain item
      (⟨.index shape, index⟩, .data) (onBody index) related (.plain rfl) (by simp [bound])
  have covers : ∀ tagged, CompleteOp store next
      (.mk .tabulate [] (.tensor shape element) attributes [body]) tagged →
      Covers (.tensor item) tagged := by
    intro tagged step
    cases step with
    | atomic flat direct ran typed => cases flat
    | tabulate bound bodies yielded =>
        exact lanes_cover fun index => (lane index bound).1 _ _ (bodies index) (yielded index)
  refine ⟨covers, fun tagged occurs => ?_⟩
  cases occurs with
  | result finished => exact covers_within (covers _ finished) fit
  | tabulated bound index inner => exact (lane index bound).2 _ inner

set_option maxHeartbeats 400000 in
theorem vmap_kept {fuel capacity next values : Nat} {environment : Environment}
    {store : TaggedStore} {shape : Shape} {element : Ty} {attributes : List (String × Attr)}
    {body : Region} {summary : Summary} (onRegion : RegionSound fuel)
    (related : EnvRelated environment store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .vmap [values] (.tensor shape element) attributes [body]) = some summary) :
    Kept capacity store next (.mk .vmap [values] (.tensor shape element) attributes [body])
      summary := by
  cases inEnvironment : environment values with
  | none => simp [operation, inEnvironment] at checked
  | some found =>
      cases found with
      | tensor source =>
          simp only [operation, inEnvironment, Option.bind_eq_bind, Option.pure_def,
            Option.bind_some] at checked
          obtain ⟨item, rfl, fit, onBody⟩ := lanes_checked checked
          have lane : ∀ {argument : Ty} {table : Value (.tensor shape argument)}
              {origin : Origin} (index : Shape.Index shape), body.argument = some argument →
              store values = some (⟨.tensor shape argument, table⟩, origin) →
              Ran capacity
                (store.set (next + 1) (⟨argument, table index⟩, origin.lane shape index))
                (next + 1 + 1) body item := by
            intro argument table origin index bound read
            cases related _ _ _ inEnvironment read with
            | tensor each =>
                exact onRegion capacity environment store (next + 1) body source item _
                  (onBody index) related (each index) (by simp [bound])
          have covers : ∀ tagged, CompleteOp store next
              (.mk .vmap [values] (.tensor shape element) attributes [body]) tagged →
              Covers (.tensor item) tagged := by
            intro tagged step
            cases step with
            | atomic flat direct ran typed => cases flat
            | vmap bound mapped bodies yielded =>
                exact lanes_cover fun index =>
                  (lane index bound mapped).1 _ _ (bodies index) (yielded index)
          refine ⟨covers, fun tagged occurs => ?_⟩
          cases occurs with
          | result finished => exact covers_within (covers _ finished) fit
          | mapped bound read index inner => exact (lane index bound read).2 _ inner
      | _ => simp [operation, inEnvironment] at checked

set_option maxHeartbeats 400000 in
theorem loop_kept {fuel capacity next yielded : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {body : List Op}
    {summary : Summary} (onBlock : BlockSound fuel) (related : EnvRelated environment store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .loop [] result attributes [.mk none body yielded]) = some summary) :
    Kept capacity store next (.mk .loop [] result attributes [.mk none body yielded])
      summary := by
  simp only [operation, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff] at checked
  obtain ⟨final, onBody, found, inFinal, matched⟩ := checked
  split at matched <;> try (cases matched; done)
  obtain ⟨same, fit⟩ := kept_fits matched
  subst same
  have inside := onBlock capacity environment store (next + 1) body final onBody related
  have covers : ∀ tagged, CompleteOp store next
      (.mk .loop [] result attributes [.mk none body yielded]) tagged →
      Covers summary tagged := by
    intro tagged step
    cases step with
    | atomic flat direct ran typed => cases flat
    | loop attempt accepted =>
        cases inside.1 _ attempt _ _ _ inFinal accepted with
        | inr active => exact active
  refine ⟨covers, fun tagged occurs => ?_⟩
  cases occurs with
  | result finished => exact covers_within (covers _ finished) fit
  | attempt inner => exact inside.2 _ inner

set_option maxHeartbeats 400000 in
theorem fold_kept {fuel capacity next step initial values : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {summary : Summary}
    (onFold : FoldSound fuel) (related : EnvRelated environment store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .listFold [step, initial, values] result attributes []) = some summary) :
    Kept capacity store next (.mk .listFold [step, initial, values] result attributes [])
      summary := by
  cases inValues : environment values with
  | none => simp [operation, inValues] at checked
  | some found =>
      cases found with
      | list length =>
          simp only [operation, inValues, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
            Option.bind_eq_some_iff] at checked
          obtain ⟨onStart, inInitial, function, inStep, answer, folded, kept⟩ := checked
          obtain ⟨same, fit⟩ := kept_fits kept
          subst same
          have visits : ∀ {element range : Ty} {stepValue : Value (.arrow element range)}
              {level : Nat} {region : Region} {captured : TaggedStore}
              {list : List (Value element)} {origin : Origin} {start : Tagged},
              store values = some (⟨.list element, list⟩, origin) →
              store step = some (⟨.arrow element range, stepValue⟩,
                .closure level region captured) →
              store.visible initial = some start →
              Folds capacity level region captured element list start summary := by
            intro element range stepValue level region captured list origin start source stepper
              seed
            cases related _ _ _ inValues source with
            | list carried bounded =>
                exact onFold capacity length function onStart summary level region captured
                  element range stepValue list start folded (related _ _ _ inStep stepper)
                  carried bounded (related _ _ _ inInitial (visible_some seed))
          have covers : ∀ tagged, CompleteOp store next
              (.mk .listFold [step, initial, values] result attributes []) tagged →
              Covers summary tagged := by
            intro tagged ran
            cases ran with
            | atomic flat direct ran typed => simp [Op.mnemonic] at direct
            | fold source stepper seed run typed =>
                cases related _ _ _ inStep stepper with
                | plain carried => simp [elementCarried] at carried
                | closure bound snapshot => exact (visits source stepper seed).1 _ run
          refine ⟨covers, fun tagged occurs => ?_⟩
          cases occurs with
          | result finished => exact covers_within (covers _ finished) fit
          | foldHead source stepper seed suffix inner =>
              exact ((visits source stepper seed).2 _ _ _ _ rfl suffix).1 _ inner
          | foldTail source stepper seed suffix headCall partialCall inner =>
              exact ((visits source stepper seed).2 _ _ _ _ rfl suffix).2 _ _ _ _ _ _ headCall
                partialCall inner
      | _ => simp [operation, inValues] at checked

/-- The checker's one fold at a `list_iterate`, from the start's summary. -/
theorem iterate_checked {fuel capacity next initial values : Nat} {environment : Environment}
    {element state : Ty} {attributes : List (String × Attr)} {body : Region} {summary : Summary}
    (bound : body.argument = some (.product element state))
    (checked : operation (fuel + 1) capacity environment next
      (.mk .listIterate [initial, values] state attributes [body]) = some summary) :
    ∃ length current answer, environment values = some (.list length) ∧
      environment initial = some current ∧
      iterate fuel capacity environment (next + 1) body element length current = some answer ∧
      (if fits capacity answer = true then some answer else none) = some summary := by
  cases inValues : environment values with
  | none => simp [operation, inValues] at checked
  | some found =>
      cases found with
      | list length =>
          simp only [operation, inValues, bound, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
            Option.bind_eq_some_iff] at checked
          obtain ⟨current, inInitial, answer, iterated, kept⟩ := checked
          exact ⟨length, current, answer, rfl, inInitial, iterated, kept⟩
      | _ => simp [operation, inValues] at checked

set_option maxHeartbeats 400000 in
theorem iterate_kept {fuel capacity next initial values : Nat} {environment : Environment}
    {store : TaggedStore} {result : Ty} {attributes : List (String × Attr)} {body : Region}
    {summary : Summary} (onIterate : IterateSound fuel) (related : EnvRelated environment store)
    (checked : operation (fuel + 1) capacity environment next
      (.mk .listIterate [initial, values] result attributes [body]) = some summary) :
    Kept capacity store next (.mk .listIterate [initial, values] result attributes [body])
      summary := by
  cases bound : body.argument with
  | none =>
      (cases inValues : environment values with
        | none => simp [operation, inValues] at checked
        | some found => cases found <;> simp [operation, inValues, bound] at checked)
  | some argument =>
      cases argument with
      | product element state =>
          by_cases same : state = result
          · subst same
            obtain ⟨length, current, answer, inValues, inInitial, iterated, kept⟩ :=
              iterate_checked bound checked
            obtain ⟨same, fit⟩ := kept_fits kept
            subst same
            have runs : ∀ {other : Ty} {list : List (Value other)} {origin seeded : Origin}
                {seed : Value state},
                body.argument = some (.product other state) →
                store values = some (⟨.list other, list⟩, origin) →
                store.visible initial = some (⟨state, seed⟩, seeded) →
                Iterates capacity store (next + 1) body other state list (seed, seeded)
                  summary := by
              intro other list origin seeded seed declared source seen
              obtain rfl : element = other := by
                rw [bound] at declared
                cases declared
                rfl
              cases related _ _ _ inValues source with
              | list carried bounded =>
                  exact onIterate capacity environment store (next + 1) body element state length
                    current summary list (seed, seeded) iterated related bound carried bounded
                    (related _ _ _ inInitial (visible_some seen))
            have covers : ∀ tagged, CompleteOp store next
                (.mk .listIterate [initial, values] state attributes [body]) tagged →
                Covers summary tagged := by
              intro tagged step
              cases step with
              | atomic flat => simp [Op.regions] at flat
              | iterate declared source seed run => exact (runs declared source seed).1 _ run
            refine ⟨covers, fun tagged occurs => ?_⟩
            cases occurs with
            | result finished => exact covers_within (covers _ finished) fit
            | iterated declared source seed visited inner =>
                exact (runs declared source seed).2 _ _ _ _ _ rfl visited inner
          · (cases inValues : environment values with
              | none => simp [operation, inValues] at checked
              | some found => cases found <;> simp [operation, inValues, bound, same] at checked)
      | _ =>
          (cases inValues : environment values with
            | none => simp [operation, inValues] at checked
            | some found => cases found <;> simp [operation, inValues, bound] at checked)

end RePPL.Choir.BoundedList.Reach
