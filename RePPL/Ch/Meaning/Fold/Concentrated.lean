module

public import RePPL.Ch.Meaning.Fold.Hoist

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Concentrated

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.FirstOrder.Fold (kernel kernel_cons_apply)
open RePPL.Ch.Meaning.Fold.Collect (Log)
open RePPL.Ch.Meaning.Fold.Split (plate plate_embed listLog)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn record record_safe recorded record_step)

universe a

section Log

variable {S C : Space.{0, 0} SFinite.realSource} {α : Type a}

/-- Two lists agree rowwise: they have one length, and `good` holds of every
item with the value at its position. -/
def Rowwise {β : Type a} {γ : Type} (good : β → γ → Prop) (items : List β) (values : List γ) :
    Prop :=
  items.length = values.length ∧ ∀ pair, pair ∈ items.zip values → good pair.1 pair.2

theorem Rowwise.nil {β : Type a} {γ : Type} {good : β → γ → Prop} : Rowwise good [] [] :=
  ⟨rfl, fun _ inside => nomatch inside⟩

theorem Rowwise.cons {β : Type a} {γ : Type} {good : β → γ → Prop} {item : β} {value : γ}
    {items : List β} {values : List γ} (here : good item value) (rest : Rowwise good items values) :
    Rowwise good (item :: items) (value :: values) :=
  ⟨congrArg Nat.succ rest.1, fun pair inside => by
    cases inside with
    | head => exact here
    | tail _ inner => exact rest.2 pair inner⟩

/-- The log after writing the values in order, from a starting log. -/
def writes (log : Log S C) (start : S.Carrier) (values : List C.Carrier) : S.Carrier :=
  values.foldl (fun point value => log.write (point, value)) start

/-- **A collecting plate writes good values.** When the block at each listed
item is concentrated on `good item`, the plate from a starting log is
concentrated on the logs that write, in order, one good value per item. -/
theorem plate_concentrated (log : Log S C) (block : α → SFinite.Law C)
    (good : α → C.Carrier → Prop) (items : List α)
    (each : ∀ item, item ∈ items → SFinite.Concentrated (block item) (good item))
    (start : S.Carrier) :
    SFinite.Concentrated (kernel (fun item => log.step (block item)) items start)
      fun final => ∃ values, Rowwise good items values ∧ final = writes log start values := by
  induction items generalizing start with
  | nil => exact SFinite.concentrated_pure start ⟨[], Rowwise.nil, rfl⟩
  | cons item items holds =>
      rw [kernel_cons_apply, Log.step_apply]
      apply SFinite.concentrated_bind_on
      apply SFinite.concentrated_bind_on
      apply SFinite.concentrated_mono (each item (List.mem_cons_self ..))
      intro value here
      show SFinite.Concentrated (SFinite.pure S (log.write (start, value))) _
      apply SFinite.concentrated_pure
      apply SFinite.concentrated_mono (holds (fun other inside => each other (List.mem_cons_of_mem _ inside))
        (log.write (start, value)))
      intro final found
      obtain ⟨values, all, same⟩ := found
      exact ⟨value :: values, Rowwise.cons here all, same⟩

end Log

variable {context : Ctx} {left right : Grade} {element item : Ty} {α : Type a}

theorem decode_writes (start : (space (.list item)).Carrier) (values : List (space item).Carrier) :
    FirstOrder.List.decode (writes (listLog item) start values) =
      FirstOrder.List.decode start ++ values := by
  induction values generalizing start with
  | nil => exact (List.append_nil _).symm
  | cons value values holds =>
      show FirstOrder.List.decode (writes (listLog item) (Split.write (start, value)) values) = _
      rw [holds, Split.write_apply, FirstOrder.List.decode_encode, List.append_assoc]
      rfl

/-- A plate that collects a list is concentrated on the lists whose entries are
good, one per item in order. -/
theorem listPlate_concentrated (block : α → SFinite.Law (space item))
    (good : α → (space item).Carrier → Prop) (items : List α)
    (each : ∀ row, row ∈ items → SFinite.Concentrated (block row) (good row)) :
    SFinite.Concentrated
      (kernel (fun row => (listLog item).step (block row)) items (FirstOrder.List.encode []))
      fun log => Rowwise good items (FirstOrder.List.decode log) :=
  SFinite.concentrated_mono
    (plate_concentrated (listLog item) block good items each (FirstOrder.List.encode []))
    fun final found => by
      obtain ⟨values, all, same⟩ := found
      rw [same, decode_writes, FirstOrder.List.decode_encode, List.nil_append]
      exact all

variable {draw : Code (element :: context) left item} {rows : Val context (.list element)}

/-- **The recorded draws are good at their rows.** When the draw at each listed
row is concentrated on `good row`, the plate of `record draw` over the rows is
concentrated on the lists that pair each row, in order, with a good draw. -/
theorem record_concentrated (drawSafe : Safe draw Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ)
    (safe : Safe (plate (record (right := right) draw) rows) Measure.Set.univ)
    (input : (environment context).Carrier)
    (good : (space element).Carrier → (space item).Carrier → Prop)
    (each : ∀ value, value ∈ FirstOrder.List.decode (meaning rows rowsSafe input) →
      SFinite.Concentrated
        (Space.Monad.Laws.embed left (space item) (meaning draw drawSafe (value, input)))
        (good value)) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed (Grade.join left right) (space (.list (Drawn element item)))
        (meaning (plate (record (right := right) draw) rows) safe input))
      fun log => Rowwise
        (fun value (drawn : (space element).Carrier × (space item).Carrier) =>
          drawn.1 = value ∧ good value drawn.2)
        (FirstOrder.List.decode (meaning rows rowsSafe input)) (FirstOrder.List.decode log) := by
  have stepSafe : Safe (record (right := right) draw) Measure.Set.univ := record_safe drawSafe
  rw [plate_embed stepSafe rowsSafe safe input,
    show Rule.Fold.stepKernel (record (right := right) draw) stepSafe input =
      fun value => (listLog (Drawn element item)).step (recorded draw drawSafe input value) from
      funext (record_step drawSafe stepSafe input)]
  apply listPlate_concentrated
  intro value inside
  apply SFinite.concentrated_bind_on
  apply SFinite.concentrated_mono (each value inside)
  intro drawn here
  show SFinite.Concentrated (SFinite.pure (space (Drawn element item)) (value, drawn)) _
  exact SFinite.concentrated_pure _ ⟨rfl, here⟩

theorem rows_of_recorded {good : (space element).Carrier → (space item).Carrier → Prop} :
    ∀ (values : List (space element).Carrier)
      (log : List ((space element).Carrier × (space item).Carrier)),
      Rowwise (fun value drawn => drawn.1 = value ∧ good value drawn.2) values log →
        log.map Prod.fst = values
  | [], [], _ => rfl
  | [], _ :: _, all => nomatch all.1
  | _ :: _, [], all => nomatch all.1
  | value :: values, drawn :: log, all =>
      congr (congrArg List.cons (all.2 (value, drawn) (List.Mem.head _)).1)
        (rows_of_recorded values log
          ⟨Nat.succ.inj all.1, fun pair inside => all.2 pair (List.Mem.tail _ inside)⟩)

/-- The recorded draws name the rows: the plate of `record draw` over the rows
is concentrated on the lists whose first components are the rows. -/
theorem record_rows (drawSafe : Safe draw Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ)
    (safe : Safe (plate (record (right := right) draw) rows) Measure.Set.univ)
    (input : (environment context).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed (Grade.join left right) (space (.list (Drawn element item)))
        (meaning (plate (record (right := right) draw) rows) safe input))
      fun log => (FirstOrder.List.decode log).map
          (Prod.fst : (space element).Carrier × (space item).Carrier → (space element).Carrier) =
        FirstOrder.List.decode (meaning rows rowsSafe input) :=
  SFinite.concentrated_mono
    (record_concentrated drawSafe rowsSafe safe input (fun _ _ => True) fun _ _ =>
      SFinite.concentrated_of_forall _ fun _ => trivial)
    fun _ all => rows_of_recorded (good := fun _ _ => True) _ _ all

/-- `record_rows` on the plate read as its kernel. -/
theorem recorded_rows (drawSafe : Safe draw Measure.Set.univ) (rowsSafe : Safe rows Measure.Set.univ)
    (input : (environment context).Carrier) :
    SFinite.Concentrated
      (kernel (Rule.Fold.stepKernel (record (right := right) draw) (record_safe drawSafe) input)
        (FirstOrder.List.decode (meaning rows rowsSafe input)) (FirstOrder.List.encode []))
      fun log => (FirstOrder.List.decode log).map
          (Prod.fst : (space element).Carrier × (space item).Carrier → (space element).Carrier) =
        FirstOrder.List.decode (meaning rows rowsSafe input) := by
  rw [← plate_embed (record_safe drawSafe) rowsSafe
    (Split.plate_safe (record_safe drawSafe) rowsSafe) input]
  exact record_rows (right := right) drawSafe rowsSafe _ input

end RePPL.Ch.Meaning.Fold.Concentrated
