import RePPL.Ch.Finite.Retry
import RePPL.Ch.TypeNotation
import Trust.Claim

/-! # Depth tables for `recur`

`table?` gives no table at `force` or `recur`, because a thunk denotes `Empty`
in the finite base and a recursive body's context has no environment. A body
still has a table one depth at a time. The walker below drops the recursive
thunk from the context through a partial renaming, as `RecurScope` does, and
reads each call of the recursion as the table of the depth before:

- a child that does not mention the thunk is `table?` of the dropped child;
- a force of the recursive thunk is the previous depth's table;
- a bind composes its source and continuation through `bindTable?`;
- a case split evaluates its dropped, pure scrutinee and takes the branch;
- every other open phrase has no table, as `UnsupportedRecurBody` has no
  reading.

`recurTable? body γ depth` starts from the zero table and applies the walker
`depth` times at `γ`. It is a sub-measure with term weights and is never
normalized. `RePPL.Ch.Finite.Sound.Recur` proves that it is the `depth`-th fuel
unrolling of the body's positive reading.
-/

set_option autoImplicit false

namespace RePPL.Ch.Finite


/-- The table of a phrase that has none: `none` at code, and the unit at
values and argument tuples. -/
def JTable.none : (judgment : Judgment) → JTable judgment
  | .code _ _ => Option.none
  | .val _ => ⟨⟩
  | .args _ => ⟨⟩

/-- A force of the recursive thunk reads the previous depth's table. A force of
any other thunk has no table. -/
def callTable? {current : Ctx} {grade : Grade} {ty : Ty}
    (again : Var current (.thunk grade ty)) (previous : Table (ty.denote base)) :
    {callGrade : Grade} → {callTy : Ty} → Val current (.thunk callGrade callTy) →
      Option (Table (callTy.denote base))
  | callGrade, callTy, .var boundVar =>
      if sameGrade : callGrade = grade then
        if sameTy : callTy = ty then by
          subst sameGrade sameTy
          exact if boundVar = again then some previous else Option.none
        else Option.none
      else Option.none
  | _, _, _ => Option.none

/-- A body's table one depth up, with each call of the recursion read as
`previous`. `drop` erases the recursive thunk from the context, and `again` is
the thunk's variable. -/
def recurStepTable? {grade : Grade} {ty : Ty} (previous : Table (ty.denote base)) :
    {context current : Ctx} → {judgment : Judgment} →
      PartialRenaming current context → Var current (.thunk grade ty) →
      Phrase current judgment → Env base context → JTable judgment
  | _, _, _, drop, again, phrase, environment =>
      match renameOption phrase drop with
      | some closed => table? closed environment
      | none =>
          match phrase with
          | .bind source continuation =>
              (recurStepTable? previous drop again source environment : Option _).bind
                fun sourceMeasure => bindTable? sourceMeasure fun value =>
                  recurStepTable? previous drop.lift again.tail continuation (value, environment)
          | .sumCases scrutinee first second =>
              match renameOption scrutinee drop with
              | some erased =>
                  if readable : Pure erased then
                    if accepts erased readable environment then
                      match erased.eval base readable environment with
                      | .inl value =>
                          recurStepTable? previous drop.lift again.tail first (value, environment)
                      | .inr value =>
                          recurStepTable? previous drop.lift again.tail second (value, environment)
                    else Option.none
                  else Option.none
              | none => Option.none
          | .force value => callTable? again previous value
          | _ => JTable.none _
termination_by structural _ _ _ _ _ phrase => phrase

/-- The depth-`depth` table of `recur body` at `environment`: zero at depth 0,
and the body's table over the previous depth after that. -/
def recurTable? {context : Ctx} {grade : Grade} {ty : Ty}
    (body : Code (.thunk grade ty :: context) grade ty) (environment : Env base context) :
    Nat → Option (Table (ty.denote base))
  | 0 => some 0
  | depth + 1 => (recurTable? body environment depth).bind fun previous =>
      (recurStepTable? previous dropping .head body environment : Option _)

/-! ### Equations -/

@[trust_claim] theorem callTable?_again {current : Ctx} {grade : Grade} {ty : Ty}
    (again : Var current (.thunk grade ty)) (previous : Table (ty.denote base)) :
    callTable? again previous (.var again) = some previous := by
  unfold callTable?
  rw [callTable?.match_1.eq_1, dite_eq_left rfl, dite_eq_left rfl]
  exact ite_eq_left rfl

/-- A phrase that does not mention the recursive thunk has its own table. -/
@[trust_claim] theorem recurStepTable?_closed {grade : Grade} {ty : Ty}
    (previous : Table (ty.denote base)) {context current : Ctx}
    {judgment : Judgment} (drop : PartialRenaming current context)
    (again : Var current (.thunk grade ty)) (phrase : Phrase current judgment)
    (environment : Env base context) {closed : Phrase context judgment}
    (found : renameOption phrase drop = some closed) :
    recurStepTable? previous drop again phrase environment = table? closed environment := by
  conv => lhs; rw [recurStepTable?.eq_def]
  simp only [found]

/-- An open bind composes its source's table with its continuation's. -/
@[trust_claim] theorem recurStepTable?_bind {grade : Grade} {ty : Ty}
    (previous : Table (ty.denote base)) {context current : Ctx}
    {left right : Grade} {first result : Ty} (drop : PartialRenaming current context)
    (again : Var current (.thunk grade ty)) (source : Code current left first)
    (continuation : Code (first :: current) right result)
    (environment : Env base context)
    (mentions : renameOption (Code.bind source continuation) drop = none) :
    (recurStepTable? previous drop again (Code.bind source continuation) environment :
        Option _) =
      (recurStepTable? previous drop again source environment : Option _).bind
        fun sourceMeasure => bindTable? sourceMeasure fun value =>
          recurStepTable? previous drop.lift again.tail continuation (value, environment) := by
  conv => lhs; rw [recurStepTable?.eq_def]
  simp only [mentions]

/-- An open case split takes the branch its dropped scrutinee selects. -/
@[trust_claim] theorem recurStepTable?_sumCases {grade : Grade} {ty : Ty}
    (previous : Table (ty.denote base)) {context current : Ctx}
    {left right result : Ty} {childGrade : Grade} (drop : PartialRenaming current context)
    (again : Var current (.thunk grade ty)) (scrutinee : current ⊢ left ⊕ right)
    (first : Code (left :: current) childGrade result)
    (second : Code (right :: current) childGrade result)
    (environment : Env base context)
    (mentions : renameOption (Code.sumCases scrutinee first second) drop = none)
    {erased : context ⊢ left ⊕ right} (found : renameOption scrutinee drop = some erased)
    (pure : Pure erased) (accepted : accepts erased pure environment = true) :
    (recurStepTable? previous drop again (Code.sumCases scrutinee first second) environment :
        Option _) =
      match erased.eval base pure environment with
      | .inl value => recurStepTable? previous drop.lift again.tail first (value, environment)
      | .inr value =>
          recurStepTable? previous drop.lift again.tail second (value, environment) := by
  conv => lhs; rw [recurStepTable?.eq_def]
  simp only [mentions, found, dite_eq_left pure, accepted, if_true]

/-- Open sum cases on a scrutinee the checker refuses have no table. -/
@[trust_claim] theorem recurStepTable?_sumCases_of_refused {grade : Grade} {ty : Ty}
    (previous : Table (ty.denote base)) {context current : Ctx}
    {left right result : Ty} {childGrade : Grade} (drop : PartialRenaming current context)
    (again : Var current (.thunk grade ty)) (scrutinee : current ⊢ left ⊕ right)
    (first : Code (left :: current) childGrade result)
    (second : Code (right :: current) childGrade result)
    (environment : Env base context)
    (mentions : renameOption (Code.sumCases scrutinee first second) drop = none)
    {erased : context ⊢ left ⊕ right} (found : renameOption scrutinee drop = some erased)
    (pure : Pure erased) (refused : accepts erased pure environment = false) :
    (recurStepTable? previous drop again (Code.sumCases scrutinee first second) environment :
        Option _) = none := by
  conv => lhs; rw [recurStepTable?.eq_def]
  simp only [mentions, found, dite_eq_left pure, refused]
  rfl

/-- An open force is a call of the recursion, or has no table. -/
@[trust_claim] theorem recurStepTable?_force {grade : Grade} {ty : Ty}
    (previous : Table (ty.denote base)) {context current : Ctx}
    {callGrade : Grade} {callTy : Ty} (drop : PartialRenaming current context)
    (again : Var current (.thunk grade ty)) (value : Val current (.thunk callGrade callTy))
    (environment : Env base context)
    (mentions : renameOption (Code.force value) drop = none) :
    (recurStepTable? previous drop again (Code.force value) environment : Option _) =
      callTable? again previous value := by
  conv => lhs; rw [recurStepTable?.eq_def]
  simp only [mentions]

end RePPL.Ch.Finite
