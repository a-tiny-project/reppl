module

public import RePPL.Distributions.Functions.List
public import RePPL.Ch.Meaning.Fold.Laws
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List.Along

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open RePPL.Ch.Meaning.Space.Types (space environment)
open RePPL.Ch.Meaning.FirstOrder.List (decode encode decode_encode)

variable {Γ c : Ctx} {ε κ γ ρ α β : Ty}

theorem cases_safe {left right : Ty} {scrutinee : Val Γ (.sum left right)}
    {first : Val (left :: Γ) ρ} {second : Val (right :: Γ) ρ}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) :
    Safe (Phrase.valueSumCases scrutinee first second) Measure.Set.univ :=
  Safe.valueSumCasesOn scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
    (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)

/-- A match on a list's view, at the empty list, is its first branch. -/
theorem view_nil {values : Val Γ (.list ε)} {empty : Val (.unit :: Γ) ρ}
    {cell : Val (.product ε (.list ε) :: Γ) ρ}
    (safe : Safe (Phrase.valueSumCases (Phrase.listView values) empty cell) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (emptySafe : Safe empty Measure.Set.univ)
    (cellSafe : Safe cell Measure.Set.univ) (input : (environment Γ).Carrier)
    (none : decode (meaning values valuesSafe input) = []) :
    meaning (Phrase.valueSumCases (Phrase.listView values) empty cell) safe input =
      meaning empty emptySafe ((), input) := by
  rw [Safe.Values.valueSumCases_apply _ _ _ safe (Safe.listView valuesSafe) emptySafe cellSafe,
    Space.Operations.sumCases_apply,
    Safe.Values.listView_apply _ (Safe.listView valuesSafe) valuesSafe, none]

/-- A match on a list's view, at a cell, is its second branch at the head and
the tail. -/
theorem view_cons {values : Val Γ (.list ε)} {empty : Val (.unit :: Γ) ρ}
    {cell : Val (.product ε (.list ε) :: Γ) ρ}
    (safe : Safe (Phrase.valueSumCases (Phrase.listView values) empty cell) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (emptySafe : Safe empty Measure.Set.univ)
    (cellSafe : Safe cell Measure.Set.univ) (input : (environment Γ).Carrier)
    {head : (space ε).Carrier} {tail : List (space ε).Carrier}
    (some : decode (meaning values valuesSafe input) = head :: tail) :
    meaning (Phrase.valueSumCases (Phrase.listView values) empty cell) safe input =
      meaning cell cellSafe ((head, encode tail), input) := by
  rw [Safe.Values.valueSumCases_apply _ _ _ safe (Safe.listView valuesSafe) emptySafe cellSafe,
    Space.Operations.sumCases_apply,
    Safe.Values.listView_apply _ (Safe.listView valuesSafe) valuesSafe, some]

theorem tailOf_safe {values : Val Γ (.list ε)} (valuesSafe : Safe values Measure.Set.univ) :
    Safe (tailOf values) Measure.Set.univ :=
  cases_safe (Safe.listView valuesSafe) Safe.listNil (Safe.projectSecond (Safe.var _))

/-- `tailOf values` means the tail of the list `values` means. -/
theorem tailOf_apply {values : Val Γ (.list ε)} (safe : Safe (tailOf values) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (input : (environment Γ).Carrier) :
    meaning (tailOf values) safe input = encode (decode (meaning values valuesSafe input)).tail := by
  have shaped : Safe (Phrase.valueSumCases (Phrase.listView values) Phrase.listNil
      (Phrase.projectSecond (Phrase.var .head))) Measure.Set.univ := safe
  show meaning (Phrase.valueSumCases (Phrase.listView values) Phrase.listNil
    (Phrase.projectSecond (Phrase.var .head))) shaped input = _
  cases split : decode (meaning values valuesSafe input) with
  | nil =>
      exact (view_nil shaped valuesSafe Safe.listNil (Safe.projectSecond (Safe.var _)) input
        split).trans (Safe.Rules.listNil_apply _ _)
  | cons head tail =>
      refine (view_cons shaped valuesSafe Safe.listNil (Safe.projectSecond (Safe.var _)) input
        split).trans ?_
      rw [Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply]
      rfl

section Along

/-- A consumer of a list of keys: what a fold over the elements builds. -/
abbrev Consumer (κ γ : Ty) : Ty := .arrow (.list κ) (.list γ)

/-- Where one output is read: the key and the keys after it, the keys, the
consumer of the elements after this one, the element. -/
abbrev CellCtx (Γ : Ctx) (ε κ γ : Ty) : Ctx :=
  .product κ (.list κ) :: .list κ :: Consumer κ γ :: ε :: Γ

@[reducible] def cell (out : Val (CellCtx Γ ε κ γ) γ) : Val (CellCtx Γ ε κ γ) (.list γ) :=
  ch% rest, keys, head ⊢ out :: rest head.2

@[reducible] def body (out : Val (CellCtx Γ ε κ γ) γ) :
    Val (.list κ :: Consumer κ γ :: ε :: Γ) (.list γ) :=
  ch% keys ⊢ match listView keys with
  | none => []
  | some head => cell out

@[reducible] def step (out : Val (CellCtx Γ ε κ γ) γ) :
    Val Γ (.arrow ε (.arrow (Consumer κ γ) (Consumer κ γ))) := ch% fun element rest keys => body out

@[reducible] def start : Val Γ (Consumer κ γ) := ch% fun keys => []

/-- **Two lists read side by side.** One output per element that has a key at
its position, in order, stopping at the shorter list: a fold over the elements
builds a consumer of the keys. `out` reads the element and its key. -/
def along (out : Val (CellCtx Γ ε κ γ) γ) (elements : Val Γ (.list ε)) (keys : Val Γ (.list κ)) :
    Val Γ (.list γ) := ch% (foldr (step out) start elements) keys

variable {out : Val (CellCtx Γ ε κ γ) γ} {elements : Val Γ (.list ε)} {keys : Val Γ (.list κ)}

theorem cell_safe (outSafe : Safe out Measure.Set.univ) : Safe (cell out) Measure.Set.univ :=
  Safe.listCons outSafe (Safe.app (Safe.var _) (Safe.projectSecond (Safe.var _)))

theorem body_safe (outSafe : Safe out Measure.Set.univ) : Safe (body out) Measure.Set.univ :=
  cases_safe (Safe.listView (Safe.var _)) Safe.listNil (cell_safe outSafe)

theorem step_safe (outSafe : Safe out Measure.Set.univ) : Safe (step out) Measure.Set.univ :=
  Safe.lam (Safe.lam (Safe.lam (body_safe outSafe)))

theorem start_safe : Safe (start (Γ := Γ) (κ := κ) (γ := γ)) Measure.Set.univ :=
  Safe.lam Safe.listNil

theorem along_safe (outSafe : Safe out Measure.Set.univ)
    (elementsSafe : Safe elements Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ) :
    Safe (along out elements keys) Measure.Set.univ :=
  Safe.app (Safe.listFold (step_safe outSafe) start_safe elementsSafe) keysSafe

theorem step_nil (outSafe : Safe out Measure.Set.univ) (safe : Safe (step out) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space ε).Carrier)
    (rest : (space (Consumer κ γ)).Carrier) (left : (space (.list κ)).Carrier)
    (none : decode left = []) :
    meaning (step out) safe input element rest left = encode [] := by
  rw [Safe.Values.lam_apply _ safe (Safe.lam (Safe.lam (body_safe outSafe))),
    Safe.Values.lam_apply _ _ (Safe.lam (body_safe outSafe)),
    Safe.Values.lam_apply _ _ (body_safe outSafe)]
  exact (view_nil (body_safe outSafe) (Safe.var _) Safe.listNil (cell_safe outSafe)
    (left, rest, element, input) (by rw [Safe.Values.var_apply]; exact none)).trans
      (Safe.Rules.listNil_apply _ _)

theorem step_cons (outSafe : Safe out Measure.Set.univ) (safe : Safe (step out) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space ε).Carrier)
    (rest : (space (Consumer κ γ)).Carrier) (left : (space (.list κ)).Carrier)
    {key : (space κ).Carrier} {more : List (space κ).Carrier} (some : decode left = key :: more) :
    meaning (step out) safe input element rest left =
      encode (meaning out outSafe ((key, encode more), left, rest, element, input) ::
        decode (rest (encode more))) := by
  rw [Safe.Values.lam_apply _ safe (Safe.lam (Safe.lam (body_safe outSafe))),
    Safe.Values.lam_apply _ _ (Safe.lam (body_safe outSafe)),
    Safe.Values.lam_apply _ _ (body_safe outSafe)]
  refine (view_cons (body_safe outSafe) (Safe.var _) Safe.listNil (cell_safe outSafe)
    (left, rest, element, input) (head := key) (tail := more)
    (by rw [Safe.Values.var_apply]; exact some)).trans ?_
  rw [Safe.Rules.listCons_apply _ _ (cell_safe outSafe) outSafe
      (Safe.app (Safe.var _) (Safe.projectSecond (Safe.var _))),
    Safe.Values.app_apply _ _ _ (Safe.var _) (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Values.var_apply, Safe.Values.var_apply]
  all_goals rfl

/-- **What `along` means.** When `out` means `read` of the element and its key,
`along out elements keys` means the two lists read side by side by `read`. -/
theorem along_apply (outSafe : Safe out Measure.Set.univ)
    (safe : Safe (along out elements keys) Measure.Set.univ)
    (elementsSafe : Safe elements Measure.Set.univ) (keysSafe : Safe keys Measure.Set.univ)
    (input : (environment Γ).Carrier)
    (read : (space ε).Carrier → (space κ).Carrier → (space γ).Carrier)
    (reads : ∀ element key more left rest,
      meaning out outSafe ((key, encode more), left, rest, element, input) = read element key) :
    decode (meaning (along out elements keys) safe input) =
      List.zipWith read (decode (meaning elements elementsSafe input))
        (decode (meaning keys keysSafe input)) := by
  have stepSafe : Safe (step out) Measure.Set.univ := step_safe outSafe
  have startSafe : Safe (start (Γ := Γ) (κ := κ) (γ := γ)) Measure.Set.univ := start_safe
  show decode (meaning (Phrase.app (Phrase.listFold (step out) start elements) keys) safe input) = _
  rw [Safe.Values.app_apply _ _ safe (Safe.listFold stepSafe startSafe elementsSafe) keysSafe,
    Safe.Values.listFold_apply _ _ _ _ stepSafe startSafe elementsSafe]
  generalize decode (meaning elements elementsSafe input) = list
  generalize meaning keys keysSafe input = left
  induction list generalizing left with
  | nil =>
      simp only [List.foldr_nil]
      rw [Safe.Values.lam_apply _ startSafe Safe.listNil, Safe.Rules.listNil_apply, decode_encode]
      all_goals rfl
  | cons element list holds =>
      simp only [List.foldr_cons]
      cases split : decode left with
      | nil =>
          rw [step_nil outSafe stepSafe input element _ left split, decode_encode]
          all_goals rfl
      | cons key more =>
          rw [step_cons outSafe stepSafe input element _ left split, decode_encode, reads, holds,
            decode_encode]
          all_goals rfl

end Along

theorem zipWith_left {A B : Type} : ∀ (values : List A) (budget : List B),
    List.zipWith (fun value _ => value) values budget = values.take budget.length
  | [], _ => by simp only [List.zipWith_nil_left, List.take_nil]
  | _ :: _, [] => rfl
  | value :: values, _ :: budget => congrArg (List.cons value) (zipWith_left values budget)

theorem tail_drop {A : Type} : ∀ (count : Nat) (values : List A),
    (values.drop count).tail = values.drop (count + 1)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | count + 1, _ :: values => tail_drop count values

section Take

@[reducible] def takeForm : Val (.list α :: .list β :: c) (.list α) :=
  ch% budget, values ⊢ along (fun value rest keys head => value) values budget

theorem takeAlongFn_safe : Safe (takeAlongFn (c := c) (α := α) (β := β)) Measure.Set.univ :=
  Safe.lam (Safe.lam (along_safe (Safe.var _) (Safe.var _) (Safe.var _)))

/-- `takeAlongFn budget values` means `values.take budget.length`. -/
theorem takeAlongFn_apply (safe : Safe (takeAlongFn (c := c) (α := α) (β := β)) Measure.Set.univ)
    (input : (environment c).Carrier) (budget : (space (.list β)).Carrier)
    (values : (space (.list α)).Carrier) :
    decode (meaning takeAlongFn safe input budget values) =
      (decode values).take (decode budget).length := by
  have outSafe : Safe (Phrase.var (.tail (.tail (.tail .head))) :
      Val (CellCtx (.list α :: .list β :: c) α β α) α) Measure.Set.univ := Safe.var _
  have inner : Safe (takeForm (c := c) (α := α) (β := β)) Measure.Set.univ :=
    along_safe outSafe (Safe.var _) (Safe.var _)
  have shaped : Safe (Phrase.lam (Phrase.lam (takeForm (c := c) (α := α) (β := β))))
      Measure.Set.univ := safe
  show decode (meaning (Phrase.lam (Phrase.lam takeForm)) shaped input budget values) = _
  rw [Safe.Values.lam_apply _ shaped (Safe.lam inner), Safe.Values.lam_apply _ _ inner,
    along_apply outSafe inner (Safe.var _) (Safe.var _) (values, budget, input)
      (fun value _ => value) (fun _ _ _ _ _ => Safe.Values.var_apply _ _ _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  exact zipWith_left _ _

end Take

section Drop

@[reducible] def dropStep : Val Γ (.arrow κ (.arrow (.list γ) (.list γ))) :=
  ch% fun spent remaining => tailOf remaining

theorem dropStep_safe : Safe (dropStep (Γ := Γ) (κ := κ) (γ := γ)) Measure.Set.univ :=
  Safe.lam (Safe.lam (tailOf_safe (Safe.var _)))

theorem dropStep_apply (safe : Safe (dropStep (Γ := Γ) (κ := κ) (γ := γ)) Measure.Set.univ)
    (input : (environment Γ).Carrier) (spent : (space κ).Carrier)
    (remaining : (space (.list γ)).Carrier) :
    meaning (dropStep (Γ := Γ) (κ := κ) (γ := γ)) safe input spent remaining =
      encode (decode remaining).tail := by
  have tailSafe : Safe (tailOf (Phrase.var .head) : Val (.list γ :: κ :: Γ) (.list γ))
      Measure.Set.univ := tailOf_safe (Safe.var _)
  rw [Safe.Values.lam_apply _ safe (Safe.lam tailSafe), Safe.Values.lam_apply _ _ tailSafe,
    tailOf_apply tailSafe (Safe.var _), Safe.Values.var_apply]
  all_goals rfl

theorem drop_fold (safe : Safe (dropStep (Γ := Γ) (κ := κ) (γ := γ)) Measure.Set.univ)
    (input : (environment Γ).Carrier) (values : (space (.list γ)).Carrier) :
    ∀ budget : List (space κ).Carrier,
      decode (budget.foldr (fun spent remaining => meaning dropStep safe input spent remaining)
        values) = (decode values).drop budget.length
  | [] => rfl
  | spent :: budget => by
      simp only [List.foldr_cons]
      rw [dropStep_apply, decode_encode, drop_fold safe input values budget]
      exact tail_drop _ _

@[reducible] def dropForm : Val (.list α :: .list β :: c) (.list α) :=
  ch% budget, values ⊢ foldr dropStep values budget

theorem dropAlongFn_safe : Safe (dropAlongFn (c := c) (α := α) (β := β)) Measure.Set.univ :=
  Safe.lam (Safe.lam (Safe.listFold dropStep_safe (Safe.var _) (Safe.var _)))

/-- `dropAlongFn budget values` means `values.drop budget.length`. -/
theorem dropAlongFn_apply (safe : Safe (dropAlongFn (c := c) (α := α) (β := β)) Measure.Set.univ)
    (input : (environment c).Carrier) (budget : (space (.list β)).Carrier)
    (values : (space (.list α)).Carrier) :
    decode (meaning dropAlongFn safe input budget values) =
      (decode values).drop (decode budget).length := by
  have stepSafe : Safe (dropStep (Γ := .list α :: .list β :: c) (κ := β) (γ := α))
      Measure.Set.univ := dropStep_safe
  have inner : Safe (dropForm (c := c) (α := α) (β := β)) Measure.Set.univ :=
    Safe.listFold stepSafe (Safe.var _) (Safe.var _)
  have shaped : Safe (Phrase.lam (Phrase.lam (dropForm (c := c) (α := α) (β := β))))
      Measure.Set.univ := safe
  show decode (meaning (Phrase.lam (Phrase.lam dropForm)) shaped input budget values) = _
  rw [Safe.Values.lam_apply _ shaped (Safe.lam inner), Safe.Values.lam_apply _ _ inner,
    Safe.Values.listFold_apply _ _ _ inner stepSafe (Safe.var _) (Safe.var _),
    Safe.Values.var_apply, Safe.Values.var_apply]
  exact drop_fold stepSafe (values, budget, input) values (decode budget)

end Drop

section Zip

@[reducible] def zipForm : Val (.list α :: .list β :: c) (.list (.product β α)) :=
  ch% rows, values ⊢ along (fun row rest keys head => (row, head.1)) rows values

theorem zipAlongFn_safe : Safe (zipAlongFn (c := c) (α := α) (β := β)) Measure.Set.univ :=
  Safe.lam (Safe.lam (along_safe (Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _)))
    (Safe.var _) (Safe.var _)))

/-- `zipAlongFn rows values` means `rows.zip values`. -/
theorem zipAlongFn_apply (safe : Safe (zipAlongFn (c := c) (α := α) (β := β)) Measure.Set.univ)
    (input : (environment c).Carrier) (rows : (space (.list β)).Carrier)
    (values : (space (.list α)).Carrier) :
    decode (meaning zipAlongFn safe input rows values) = (decode rows).zip (decode values) := by
  have outSafe : Safe (Phrase.pair (Phrase.var (.tail (.tail (.tail .head))))
      (Phrase.projectFirst (Phrase.var .head)) :
        Val (CellCtx (.list α :: .list β :: c) β α (.product β α)) (.product β α))
      Measure.Set.univ := Safe.pair (Safe.var _) (Safe.projectFirst (Safe.var _))
  have inner : Safe (zipForm (c := c) (α := α) (β := β)) Measure.Set.univ :=
    along_safe outSafe (Safe.var _) (Safe.var _)
  have shaped : Safe (Phrase.lam (Phrase.lam (zipForm (c := c) (α := α) (β := β))))
      Measure.Set.univ := safe
  show decode (meaning (Phrase.lam (Phrase.lam zipForm)) shaped input rows values) = _
  rw [Safe.Values.lam_apply _ shaped (Safe.lam inner), Safe.Values.lam_apply _ _ inner,
    along_apply outSafe inner (Safe.var _) (Safe.var _) (values, rows, input) Prod.mk
      (fun element key more left rest => by
        rw [Safe.Rules.pair_apply _ _ outSafe (Safe.var _) (Safe.projectFirst (Safe.var _)),
          Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply,
          Safe.Values.var_apply]
        all_goals rfl),
    Safe.Values.var_apply, Safe.Values.var_apply]
  all_goals rfl

end Zip

section Applied

variable {budget rows : Val Γ (.list β)} {values : Val Γ (.list α)}

/-- `values.take budget.length`, applied. -/
def takeAlong (budget : Val Γ (.list β)) (values : Val Γ (.list α)) : Val Γ (.list α) :=
  ch% takeAlongFn budget values

/-- `values.drop budget.length`, applied. -/
def dropAlong (budget : Val Γ (.list β)) (values : Val Γ (.list α)) : Val Γ (.list α) :=
  ch% dropAlongFn budget values

/-- `rows.zip values`, applied. -/
def zipAlong (rows : Val Γ (.list β)) (values : Val Γ (.list α)) : Val Γ (.list (.product β α)) :=
  ch% zipAlongFn rows values

/-- Certifies that taking a prefix of `values` up to `budget.length` is
semantically safe whenever both list expressions are safe. -/
@[safe_rule] theorem takeAlong_safe (budgetSafe : Safe budget Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (takeAlong budget values) Measure.Set.univ :=
  Safe.app (Safe.app takeAlongFn_safe budgetSafe) valuesSafe

/-- Certifies that dropping `budget.length` leading elements from `values` is
semantically safe whenever both list expressions are safe. -/
@[safe_rule] theorem dropAlong_safe (budgetSafe : Safe budget Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (dropAlong budget values) Measure.Set.univ :=
  Safe.app (Safe.app dropAlongFn_safe budgetSafe) valuesSafe

/-- Certifies that pairing elements of `rows` and `values` positionwise is
semantically safe whenever both list expressions are safe. -/
@[safe_rule] theorem zipAlong_safe (rowsSafe : Safe rows Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (zipAlong rows values) Measure.Set.univ :=
  Safe.app (Safe.app zipAlongFn_safe rowsSafe) valuesSafe

/-- `takeAlong budget values` means the values' meaning cut at the length of
the budget's. -/
theorem takeAlong_apply (safe : Safe (takeAlong budget values) Measure.Set.univ)
    (budgetSafe : Safe budget Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    decode (meaning (takeAlong budget values) safe input) =
      (decode (meaning values valuesSafe input)).take
        (decode (meaning budget budgetSafe input)).length := by
  show decode (meaning (Phrase.app (Phrase.app takeAlongFn budget) values) safe input) = _
  rw [Safe.Values.app_apply _ _ safe (Safe.app takeAlongFn_safe budgetSafe) valuesSafe,
    Safe.Values.app_apply _ _ _ takeAlongFn_safe budgetSafe]
  exact takeAlongFn_apply _ _ _ _

/-- `dropAlong budget values` means the values' meaning past the length of the
budget's. -/
theorem dropAlong_apply (safe : Safe (dropAlong budget values) Measure.Set.univ)
    (budgetSafe : Safe budget Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    decode (meaning (dropAlong budget values) safe input) =
      (decode (meaning values valuesSafe input)).drop
        (decode (meaning budget budgetSafe input)).length := by
  show decode (meaning (Phrase.app (Phrase.app dropAlongFn budget) values) safe input) = _
  rw [Safe.Values.app_apply _ _ safe (Safe.app dropAlongFn_safe budgetSafe) valuesSafe,
    Safe.Values.app_apply _ _ _ dropAlongFn_safe budgetSafe]
  exact dropAlongFn_apply _ _ _ _

/-- `zipAlong rows values` means the rows' meaning zipped with the values'. -/
theorem zipAlong_apply (safe : Safe (zipAlong rows values) Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    decode (meaning (zipAlong rows values) safe input) =
      (decode (meaning rows rowsSafe input)).zip (decode (meaning values valuesSafe input)) := by
  show decode (meaning (Phrase.app (Phrase.app zipAlongFn rows) values) safe input) = _
  rw [Safe.Values.app_apply _ _ safe (Safe.app zipAlongFn_safe rowsSafe) valuesSafe,
    Safe.Values.app_apply _ _ _ zipAlongFn_safe rowsSafe]
  exact zipAlongFn_apply _ _ _ _

/-- **A list is its rows before a block, the block, and the rows after it.**
The two budgets are lists read for their lengths, and no condition relates
them to the values: past the end the block is empty. -/
theorem split_apply {before : Val Γ (.list β)} {width : Val Γ (.list κ)}
    (beforeSafe : Safe before Measure.Set.univ) (widthSafe : Safe width Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (input : (environment Γ).Carrier) :
    decode (meaning values valuesSafe input) =
      decode (meaning (takeAlong before values) (takeAlong_safe beforeSafe valuesSafe) input) ++
          decode (meaning (takeAlong width (dropAlong before values))
            (takeAlong_safe widthSafe (dropAlong_safe beforeSafe valuesSafe)) input) ++
        decode (meaning (dropAlong width (dropAlong before values))
          (dropAlong_safe widthSafe (dropAlong_safe beforeSafe valuesSafe)) input) := by
  rw [takeAlong_apply _ beforeSafe valuesSafe input,
    takeAlong_apply _ widthSafe (dropAlong_safe beforeSafe valuesSafe) input,
    dropAlong_apply _ widthSafe (dropAlong_safe beforeSafe valuesSafe) input,
    dropAlong_apply _ beforeSafe valuesSafe input, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

/-- The same split, of values read under one more binder. -/
theorem split_weaken {bound : Ty} {before : Val Γ (.list β)} {width : Val Γ (.list κ)}
    (beforeSafe : Safe before Measure.Set.univ) (widthSafe : Safe width Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ)
    (weakSafe : Safe (values.weaken bound) Measure.Set.univ) (point : (space bound).Carrier)
    (input : (environment Γ).Carrier) :
    decode (meaning (values.weaken bound) weakSafe (point, input)) =
      decode (meaning (takeAlong before values) (takeAlong_safe beforeSafe valuesSafe) input) ++
          decode (meaning (takeAlong width (dropAlong before values))
            (takeAlong_safe widthSafe (dropAlong_safe beforeSafe valuesSafe)) input) ++
        decode (meaning (dropAlong width (dropAlong before values))
          (dropAlong_safe widthSafe (dropAlong_safe beforeSafe valuesSafe)) input) := by
  exact (congrArg decode
    (Safe.Meaning.rename_at values valuesSafe (Syntax.Binding.Renaming.weaken bound) weakSafe
      (point, input) input fun _ => rfl)).trans
    (split_apply beforeSafe widthSafe valuesSafe input)

end Applied

end RePPL.Distributions.Functions.List.Along
