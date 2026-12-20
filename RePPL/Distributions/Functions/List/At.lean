module

public import RePPL.Distributions.Functions.List.Along
import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Functions.List.At

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning
open RePPL.Ch.Meaning.Safe.Meaning (meaning)
open RePPL.Ch.Meaning.Space.Types (space environment)
open RePPL.Ch.Meaning.FirstOrder.List (decode encode decode_encode)

universe a b

section Host

def walk {A : Type a} {B : Type b} (next : Nat → A → List B → List B) :
    Nat → List A → List B
  | _, [] => []
  | position, value :: values => next position value (walk next (position + 1) values)

theorem walk_below {A : Type a} (count : Nat) : ∀ (position : Nat) (values : List A),
    walk (fun place value tail => cond (Nat.blt place count) (value :: tail) tail) position
        values =
      values.take (count - position)
  | position, [] => by
      rw [List.take_nil]
      all_goals rfl
  | position, value :: values => by
      have recurse := walk_below count (position + 1) values
      show cond (Nat.blt position count)
          (value ::
            walk (fun place value tail => cond (Nat.blt place count) (value :: tail) tail)
              (position + 1) values)
          (walk (fun place value tail => cond (Nat.blt place count) (value :: tail) tail)
            (position + 1) values) =
        (value :: values).take (count - position)
      rw [recurse]
      cases chosen : Nat.blt position count with
      | true =>
          have below : position < count := Nat.le_of_ble_eq_true chosen
          have gap : count - position = count - (position + 1) + 1 := by omega
          rw [gap]
          all_goals rfl
      | false =>
          have above : ¬ position < count := fun below =>
            absurd (chosen.symm.trans (Nat.ble_eq_true_of_le below)) (by decide)
          have spent : count - position = 0 := by omega
          have gone : count - (position + 1) = 0 := by omega
          rw [spent, gone]
          all_goals rfl

theorem walk_reached {A : Type a} (count : Nat) : ∀ (position : Nat) (values : List A),
    walk (fun place value tail => cond (Nat.blt count (place + 1)) (value :: tail) tail) position
        values =
      values.drop (count - position)
  | position, [] => by
      rw [List.drop_nil]
      all_goals rfl
  | position, value :: values => by
      have recurse := walk_reached count (position + 1) values
      show cond (Nat.blt count (position + 1))
          (value ::
            walk (fun place value tail => cond (Nat.blt count (place + 1)) (value :: tail) tail)
              (position + 1) values)
          (walk (fun place value tail => cond (Nat.blt count (place + 1)) (value :: tail) tail)
            (position + 1) values) =
        (value :: values).drop (count - position)
      rw [recurse]
      cases chosen : Nat.blt count (position + 1) with
      | true =>
          have reached : count < position + 1 := Nat.le_of_ble_eq_true chosen
          have spent : count - position = 0 := by omega
          have gone : count - (position + 1) = 0 := by omega
          rw [spent, gone]
          all_goals rfl
      | false =>
          have below : ¬ count < position + 1 := fun reached =>
            absurd (chosen.symm.trans (Nat.ble_eq_true_of_le reached)) (by decide)
          have gap : count - position = count - (position + 1) + 1 := by omega
          rw [gap]
          all_goals rfl

theorem walk_all {A : Type a} : ∀ (position : Nat) (values : List A),
    walk (fun place _ tail => place :: tail) position values =
      List.range' position values.length
  | _, [] => rfl
  | position, _ :: values => congrArg (List.cons position) (walk_all (position + 1) values)

end Host

variable {Γ : Ctx} {α γ : Ty}

abbrev Counter (γ : Ty) : Ty := .arrow .nat (.list γ)

abbrev PlaceCtx (Γ : Ctx) (α γ : Ty) : Ctx := .nat :: Counter γ :: α :: Γ

@[reducible] def step (body : Val (PlaceCtx Γ α γ) (.list γ)) :
    Val Γ (.arrow α (.arrow (Counter γ) (Counter γ))) := ch% fun element rest position => body

@[reducible] def start : Val Γ (Counter γ) := ch% fun position => []

def walkAt (body : Val (PlaceCtx Γ α γ) (.list γ)) (values : Val Γ (.list α)) :
    Val Γ (.list γ) := ch% (foldr (step body) start values) 0

section Walk

variable {body : Val (PlaceCtx Γ α γ) (.list γ)} {values : Val Γ (.list α)}

theorem step_safe (bodySafe : Safe body Measure.Set.univ) : Safe (step body) Measure.Set.univ :=
  Safe.lam (Safe.lam (Safe.lam bodySafe))

theorem start_safe : Safe (start (Γ := Γ) (γ := γ)) Measure.Set.univ :=
  Safe.lam Safe.listNil

theorem walkAt_safe (bodySafe : Safe body Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (walkAt body values) Measure.Set.univ :=
  Safe.app (Safe.listFold (step_safe bodySafe) start_safe valuesSafe) (Safe.nat 0)

theorem step_apply (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (step body) Measure.Set.univ) (input : (environment Γ).Carrier)
    (element : (space α).Carrier) (rest : (space (Counter γ)).Carrier)
    (position : (space .nat).Carrier) :
    meaning (step body) safe input element rest position =
      meaning body bodySafe (position, rest, element, input) := by
  rw [Safe.Values.lam_apply _ safe (Safe.lam (Safe.lam bodySafe)),
    Safe.Values.lam_apply _ _ (Safe.lam bodySafe), Safe.Values.lam_apply _ _ bodySafe]

theorem fold_apply (bodySafe : Safe body Measure.Set.univ)
    (stepSafe : Safe (step body) Measure.Set.univ)
    (startSafe : Safe (start (Γ := Γ) (γ := γ)) Measure.Set.univ)
    (input : (environment Γ).Carrier)
    (next : Nat → (space α).Carrier → List (space γ).Carrier → List (space γ).Carrier)
    (bodies : ∀ (position : (space .nat).Carrier) (rest : (space (Counter γ)).Carrier)
      (element : (space α).Carrier),
      decode (meaning body bodySafe (position, rest, element, input)) =
        next position element (decode (rest (Nat.succ position)))) :
    ∀ (list : List (space α).Carrier) (position : (space .nat).Carrier),
      decode
          (list.foldr (fun head rest => meaning (step body) stepSafe input head rest)
            (meaning start startSafe input) position) =
        walk next position list
  | [], position => by
      show decode (meaning (start (Γ := Γ) (γ := γ)) startSafe input position) = _
      rw [Safe.Values.lam_apply _ startSafe Safe.listNil, Safe.Rules.listNil_apply, decode_encode]
      all_goals rfl
  | element :: list, position => by
      show decode
          (meaning (step body) stepSafe input element
            (list.foldr (fun head rest => meaning (step body) stepSafe input head rest)
              (meaning start startSafe input))
            position) = _
      rw [step_apply bodySafe stepSafe input element _ position, bodies,
        fold_apply bodySafe stepSafe startSafe input next bodies list (Nat.succ position)]
      all_goals rfl

theorem walkAt_apply (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (walkAt body values) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (input : (environment Γ).Carrier)
    (next : Nat → (space α).Carrier → List (space γ).Carrier → List (space γ).Carrier)
    (bodies : ∀ (position : (space .nat).Carrier) (rest : (space (Counter γ)).Carrier)
      (element : (space α).Carrier),
      decode (meaning body bodySafe (position, rest, element, input)) =
        next position element (decode (rest (Nat.succ position)))) :
    decode (meaning (walkAt body values) safe input) =
      walk next 0 (decode (meaning values valuesSafe input)) := by
  have stepSafe : Safe (step body) Measure.Set.univ := step_safe bodySafe
  have startSafe : Safe (start (Γ := Γ) (γ := γ)) Measure.Set.univ := start_safe
  show decode
    (meaning (Phrase.app (Phrase.listFold (step body) start values) (Phrase.nat 0)) safe input) = _
  rw [Safe.Values.app_apply _ _ safe (Safe.listFold stepSafe startSafe valuesSafe) (Safe.nat 0),
    Safe.Values.listFold_apply _ _ _ _ stepSafe startSafe valuesSafe, Safe.Rules.nat_apply]
  exact fold_apply bodySafe stepSafe startSafe input next bodies _ (0 : Nat)

end Walk

section Bodies

variable {test : Val (PlaceCtx Γ α γ) .bool} {out : Val (PlaceCtx Γ α γ) γ}

@[reducible] def ahead : Val (PlaceCtx Γ α γ) .nat := ch% position ⊢ position + 1

@[reducible] def later : Val (PlaceCtx Γ α γ) (.list γ) := ch% rest, position ⊢ rest ahead

@[reducible] def cell (out : Val (PlaceCtx Γ α γ) γ) : Val (PlaceCtx Γ α γ) (.list γ) :=
  ch% out :: later

@[reducible] def kept (test : Val (PlaceCtx Γ α γ) .bool) (out : Val (PlaceCtx Γ α γ) γ) :
    Val (PlaceCtx Γ α γ) (.list γ) := ch% if test then cell out else later

theorem ahead_safe : Safe (ahead (Γ := Γ) (α := α) (γ := γ)) Measure.Set.univ :=
  Safe.binary _ (Safe.var _) (Safe.nat 1)

theorem later_safe : Safe (later (Γ := Γ) (α := α) (γ := γ)) Measure.Set.univ :=
  Safe.app (Safe.var _) ahead_safe

theorem cell_safe (outSafe : Safe out Measure.Set.univ) : Safe (cell out) Measure.Set.univ :=
  Safe.listCons outSafe later_safe

theorem kept_safe (testSafe : Safe test Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
    Safe (kept test out) Measure.Set.univ :=
  Safe.ite testSafe (cell_safe outSafe) later_safe

theorem ahead_apply (safe : Safe (ahead (Γ := Γ) (α := α) (γ := γ)) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space α).Carrier)
    (rest : (space (Counter γ)).Carrier) (position : (space .nat).Carrier) :
    meaning (ahead (Γ := Γ) (α := α) (γ := γ)) safe (position, rest, element, input) =
      Nat.succ position := by
  rw [Safe.Values.binary_apply _ _ _ safe (Safe.var _) (Safe.nat 1), Safe.Rules.nat_apply,
    Safe.Values.var_apply]
  all_goals rfl

theorem later_apply (safe : Safe (later (Γ := Γ) (α := α) (γ := γ)) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space α).Carrier)
    (rest : (space (Counter γ)).Carrier) (position : (space .nat).Carrier) :
    meaning (later (Γ := Γ) (α := α) (γ := γ)) safe (position, rest, element, input) =
      rest (Nat.succ position) := by
  rw [Safe.Values.app_apply _ _ safe (Safe.var _) ahead_safe,
    ahead_apply ahead_safe input element rest position, Safe.Values.var_apply]
  all_goals rfl

theorem cell_apply (outSafe : Safe out Measure.Set.univ)
    (safe : Safe (cell out) Measure.Set.univ) (input : (environment Γ).Carrier)
    (element : (space α).Carrier) (rest : (space (Counter γ)).Carrier)
    (position : (space .nat).Carrier) :
    decode (meaning (cell out) safe (position, rest, element, input)) =
      meaning out outSafe (position, rest, element, input) ::
        decode (rest (Nat.succ position)) := by
  rw [Safe.Rules.listCons_apply _ _ safe outSafe later_safe, decode_encode,
    later_apply later_safe input element rest position]

theorem decode_cond (chosen : Bool) (head : (space γ).Carrier)
    (tail : (space (.list γ)).Carrier) :
    decode (cond chosen (encode (head :: decode tail)) tail) =
      cond chosen (head :: decode tail) (decode tail) :=
  match chosen with
  | true => decode_encode _
  | false => rfl

theorem kept_apply (testSafe : Safe test Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (safe : Safe (kept test out) Measure.Set.univ) (input : (environment Γ).Carrier)
    (element : (space α).Carrier) (rest : (space (Counter γ)).Carrier)
    (position : (space .nat).Carrier) :
    decode (meaning (kept test out) safe (position, rest, element, input)) =
      cond (meaning test testSafe (position, rest, element, input))
        (meaning out outSafe (position, rest, element, input) :: decode (rest (Nat.succ position)))
        (decode (rest (Nat.succ position))) := by
  rw [Safe.Values.ite_apply _ _ _ safe testSafe (cell_safe outSafe) later_safe,
    Safe.Rules.listCons_apply _ _ (cell_safe outSafe) outSafe later_safe,
    later_apply later_safe input element rest position, decode_cond]

end Bodies

section Tests

variable {count : Val Γ .nat}

@[reducible] def lifted (count : Val Γ .nat) : Val (PlaceCtx Γ α γ) .nat :=
  ch% element, rest, position ⊢ count

@[reducible] def below (count : Val Γ .nat) : Val (PlaceCtx Γ α γ) .bool :=
  ch% position ⊢ position < lifted count

@[reducible] def reached (count : Val Γ .nat) : Val (PlaceCtx Γ α γ) .bool :=
  ch% lifted count < ahead

theorem lifted_safe (countSafe : Safe count Measure.Set.univ) :
    Safe (lifted (α := α) (γ := γ) count) Measure.Set.univ :=
  Safe.rename _ _ countSafe

theorem below_safe (countSafe : Safe count Measure.Set.univ) :
    Safe (below (α := α) (γ := γ) count) Measure.Set.univ :=
  Safe.binary _ (Safe.var _) (lifted_safe countSafe)

theorem reached_safe (countSafe : Safe count Measure.Set.univ) :
    Safe (reached (α := α) (γ := γ) count) Measure.Set.univ :=
  Safe.binary _ (lifted_safe countSafe) ahead_safe

theorem lifted_apply (countSafe : Safe count Measure.Set.univ)
    (safe : Safe (lifted (α := α) (γ := γ) count) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space α).Carrier)
    (rest : (space (Counter γ)).Carrier) (position : (space .nat).Carrier) :
    meaning (lifted (α := α) (γ := γ) count) safe (position, rest, element, input) =
      meaning count countSafe input := by
  exact Safe.Meaning.rename_at count countSafe _ safe (position, rest, element, input)
    input fun _ => rfl

theorem below_apply (countSafe : Safe count Measure.Set.univ)
    (safe : Safe (below (α := α) (γ := γ) count) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space α).Carrier)
    (rest : (space (Counter γ)).Carrier) (position : (space .nat).Carrier) :
    meaning (below (α := α) (γ := γ) count) safe (position, rest, element, input) =
      Nat.blt position (meaning count countSafe input) := by
  have liftedSafe : Safe (lifted (α := α) (γ := γ) count) Measure.Set.univ :=
    lifted_safe countSafe
  rw [Safe.Values.binary_apply _ _ _ safe (Safe.var _) liftedSafe, Safe.Values.var_apply,
    lifted_apply countSafe liftedSafe input element rest position]
  all_goals rfl

theorem reached_apply (countSafe : Safe count Measure.Set.univ)
    (safe : Safe (reached (α := α) (γ := γ) count) Measure.Set.univ)
    (input : (environment Γ).Carrier) (element : (space α).Carrier)
    (rest : (space (Counter γ)).Carrier) (position : (space .nat).Carrier) :
    meaning (reached (α := α) (γ := γ) count) safe (position, rest, element, input) =
      Nat.blt (meaning count countSafe input) (Nat.succ position) := by
  have liftedSafe : Safe (lifted (α := α) (γ := γ) count) Measure.Set.univ :=
    lifted_safe countSafe
  rw [Safe.Values.binary_apply _ _ _ safe liftedSafe ahead_safe,
    lifted_apply countSafe liftedSafe input element rest position,
    ahead_apply ahead_safe input element rest position]
  all_goals rfl

end Tests

section Applied

variable {count before width : Val Γ .nat} {values : Val Γ (.list α)}

/-- Keeps the first `count` elements of `values` inside a Church expression. -/
def takeAt (count : Val Γ .nat) (values : Val Γ (.list α)) : Val Γ (.list α) :=
  ch% walkAt (fun element rest position => kept (below count) element) values

/-- Drops the first `count` elements of `values` inside a Church expression. -/
def dropAt (count : Val Γ .nat) (values : Val Γ (.list α)) : Val Γ (.list α) :=
  ch% walkAt (fun element rest position => kept (reached count) element) values

/-- Produces the zero-based position indices `[0, 1, ..., values.length - 1]`
matching the length of `values`. -/
def indicesOf (values : Val Γ (.list α)) : Val Γ (.list .nat) :=
  ch% walkAt (fun element rest position => position :: later) values

/-- Certifies that taking the first `count` elements of `values` is
semantically safe whenever both expressions are safe. -/
@[safe_rule] theorem takeAt_safe (countSafe : Safe count Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (takeAt count values) Measure.Set.univ :=
  walkAt_safe (kept_safe (below_safe countSafe) (Safe.var _)) valuesSafe

/-- Certifies that dropping the first `count` elements of `values` is
semantically safe whenever both expressions are safe. -/
@[safe_rule] theorem dropAt_safe (countSafe : Safe count Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) : Safe (dropAt count values) Measure.Set.univ :=
  walkAt_safe (kept_safe (reached_safe countSafe) (Safe.var _)) valuesSafe

/-- Certifies that building the index list `[0, ..., values.length - 1]` is
semantically safe whenever `values` is safe. -/
@[safe_rule] theorem indicesOf_safe (valuesSafe : Safe values Measure.Set.univ) :
    Safe (indicesOf values) Measure.Set.univ :=
  walkAt_safe (cell_safe (Safe.var _)) valuesSafe

theorem takeAt_apply (safe : Safe (takeAt count values) Measure.Set.univ)
    (countSafe : Safe count Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    decode (meaning (takeAt count values) safe input) =
      (decode (meaning values valuesSafe input)).take (meaning count countSafe input) := by
  have testSafe : Safe (below (α := α) (γ := α) count) Measure.Set.univ := below_safe countSafe
  have outSafe : Safe (Phrase.var (.tail (.tail .head)) : Val (PlaceCtx Γ α α) α)
      Measure.Set.univ := Safe.var _
  have bodySafe : Safe
      (kept (below count) (Phrase.var (.tail (.tail .head)) : Val (PlaceCtx Γ α α) α))
      Measure.Set.univ := kept_safe testSafe outSafe
  have bodies : ∀ (position : (space .nat).Carrier) (rest : (space (Counter α)).Carrier)
      (element : (space α).Carrier),
      decode
          (meaning
            (kept (below count) (Phrase.var (.tail (.tail .head)) : Val (PlaceCtx Γ α α) α))
            bodySafe (position, rest, element, input)) =
        cond (Nat.blt position (meaning count countSafe input))
          (element :: decode (rest (Nat.succ position))) (decode (rest (Nat.succ position))) :=
    fun position rest element => by
      rw [kept_apply testSafe outSafe bodySafe input element rest position,
        below_apply countSafe testSafe input element rest position, Safe.Values.var_apply]
      all_goals rfl
  refine (walkAt_apply bodySafe safe valuesSafe input
    (fun place value tail => cond (Nat.blt place (meaning count countSafe input)) (value :: tail)
      tail)
    bodies).trans ?_
  rw [walk_below (meaning count countSafe input) 0, Nat.sub_zero]

theorem dropAt_apply (safe : Safe (dropAt count values) Measure.Set.univ)
    (countSafe : Safe count Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    decode (meaning (dropAt count values) safe input) =
      (decode (meaning values valuesSafe input)).drop (meaning count countSafe input) := by
  have testSafe : Safe (reached (α := α) (γ := α) count) Measure.Set.univ :=
    reached_safe countSafe
  have outSafe : Safe (Phrase.var (.tail (.tail .head)) : Val (PlaceCtx Γ α α) α)
      Measure.Set.univ := Safe.var _
  have bodySafe : Safe
      (kept (reached count) (Phrase.var (.tail (.tail .head)) : Val (PlaceCtx Γ α α) α))
      Measure.Set.univ := kept_safe testSafe outSafe
  have bodies : ∀ (position : (space .nat).Carrier) (rest : (space (Counter α)).Carrier)
      (element : (space α).Carrier),
      decode
          (meaning
            (kept (reached count) (Phrase.var (.tail (.tail .head)) : Val (PlaceCtx Γ α α) α))
            bodySafe (position, rest, element, input)) =
        cond (Nat.blt (meaning count countSafe input) (Nat.succ position))
          (element :: decode (rest (Nat.succ position))) (decode (rest (Nat.succ position))) :=
    fun position rest element => by
      rw [kept_apply testSafe outSafe bodySafe input element rest position,
        reached_apply countSafe testSafe input element rest position, Safe.Values.var_apply]
      all_goals rfl
  refine (walkAt_apply bodySafe safe valuesSafe input
    (fun place value tail =>
      cond (Nat.blt (meaning count countSafe input) (place + 1)) (value :: tail) tail)
    bodies).trans ?_
  rw [walk_reached (meaning count countSafe input) 0, Nat.sub_zero]

theorem indicesOf_apply (safe : Safe (indicesOf values) Measure.Set.univ)
    (valuesSafe : Safe values Measure.Set.univ) (input : (environment Γ).Carrier) :
    decode (meaning (indicesOf values) safe input) =
      List.range' 0 (decode (meaning values valuesSafe input)).length := by
  have outSafe : Safe (Phrase.var .head : Val (PlaceCtx Γ α .nat) .nat) Measure.Set.univ :=
    Safe.var _
  have bodySafe : Safe (cell (Phrase.var .head : Val (PlaceCtx Γ α .nat) .nat))
      Measure.Set.univ := cell_safe outSafe
  have bodies : ∀ (position : (space .nat).Carrier) (rest : (space (Counter .nat)).Carrier)
      (element : (space α).Carrier),
      decode
          (meaning (cell (Phrase.var .head : Val (PlaceCtx Γ α .nat) .nat)) bodySafe
            (position, rest, element, input)) =
        position :: decode (rest (Nat.succ position)) :=
    fun position rest element => by
      rw [cell_apply outSafe bodySafe input element rest position, Safe.Values.var_apply]
      all_goals rfl
  exact (walkAt_apply bodySafe safe valuesSafe input (fun place _ tail => place :: tail)
    bodies).trans (walk_all 0 _)

theorem splitAt_apply (beforeSafe : Safe before Measure.Set.univ)
    (widthSafe : Safe width Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (input : (environment Γ).Carrier) :
    decode (meaning values valuesSafe input) =
      decode (meaning (takeAt before values) (takeAt_safe beforeSafe valuesSafe) input) ++
          decode (meaning (takeAt width (dropAt before values))
            (takeAt_safe widthSafe (dropAt_safe beforeSafe valuesSafe)) input) ++
        decode (meaning (dropAt width (dropAt before values))
          (dropAt_safe widthSafe (dropAt_safe beforeSafe valuesSafe)) input) := by
  rw [takeAt_apply _ beforeSafe valuesSafe input,
    takeAt_apply _ widthSafe (dropAt_safe beforeSafe valuesSafe) input,
    dropAt_apply _ widthSafe (dropAt_safe beforeSafe valuesSafe) input,
    dropAt_apply _ beforeSafe valuesSafe input, List.append_assoc, List.take_append_drop,
    List.take_append_drop]

theorem splitAt_weaken {bound : Ty} (beforeSafe : Safe before Measure.Set.univ)
    (widthSafe : Safe width Measure.Set.univ) (valuesSafe : Safe values Measure.Set.univ)
    (weakSafe : Safe (values.weaken bound) Measure.Set.univ) (point : (space bound).Carrier)
    (input : (environment Γ).Carrier) :
    decode (meaning (values.weaken bound) weakSafe (point, input)) =
      decode (meaning (takeAt before values) (takeAt_safe beforeSafe valuesSafe) input) ++
          decode (meaning (takeAt width (dropAt before values))
            (takeAt_safe widthSafe (dropAt_safe beforeSafe valuesSafe)) input) ++
        decode (meaning (dropAt width (dropAt before values))
          (dropAt_safe widthSafe (dropAt_safe beforeSafe valuesSafe)) input) :=
  (congrArg decode
    (Safe.Meaning.rename_at values valuesSafe (Syntax.Binding.Renaming.weaken bound) weakSafe
      (point, input) input fun _ => rfl)).trans
    (splitAt_apply beforeSafe widthSafe valuesSafe input)

end Applied

end RePPL.Distributions.Functions.List.At
