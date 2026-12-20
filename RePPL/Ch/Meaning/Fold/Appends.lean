module

public import RePPL.Ch.Meaning.Fold.Concentrated
public import RePPL.Ch.Meaning.Fold.Conditional
public import RePPL.Ch.Meaning.Fold.Lands

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Appends

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (append kernel kernel_cons_apply)
open RePPL.Ch.Meaning.FirstOrder.List (decode encode decode_encode)
open RePPL.Ch.Meaning.Fold.Split (listLog)
open RePPL.Ch.Meaning.Fold.Writes (wrote)
open RePPL.Ch.Meaning.Fold.Hoist (Drawn record record_safe replay replay_safe replay_embed
  replayKernel)
open RePPL.Ch.Meaning.Fold.Conditional (Record Others others others_embed inner inner_safe
  inner_embed conditional conditionalThen past)
open RePPL.Ch.Meaning.Fold.Concentrated (recorded_rows)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)
open RePPL.Ch.Meaning.Fold.Lands (Lands lands_unit lands_bind)

universe a

section Judgment

variable {target : Ctx} {item : Ty}

/-- **A turn that appends its label.** The code lands on the list the variable
`log` holds with the value of the variable `label` appended. A weight leaves
the judgment alone; a turn that returns anything else has no derivation. -/
def Appends {grade : Grade} (log : Var target (.list item)) (label : Var target item)
    (code : Code target grade (.list item)) (safe : Safe code Measure.Set.univ) : Prop :=
  Lands (fun input result => result = encode (decode (lookup log input) ++ [lookup label input]))
    code safe

/-- Returning `log ++ [label]` appends the label. -/
theorem appends_unit {grade : Grade} (log : Var target (.list item)) (label : Var target item)
    (safe : Safe (unit (grade := grade) (wrote log (.var label))) Measure.Set.univ) :
    Appends log label (unit (grade := grade) (wrote log (.var label))) safe := by
  have wroteSafe : Safe (wrote log (.var label)) Measure.Set.univ :=
    append_safe (Safe.var _) (Safe.listCons (Safe.var _) Safe.listNil)
  refine lands_unit
    (goal := fun input result =>
      result = encode (decode (lookup log input) ++ [lookup label input]))
    wroteSafe safe fun input => ?_
  show meaning (wrote log (.var label)) wroteSafe input = _
  refine (append_apply wroteSafe (Safe.var _) (Safe.listCons (Safe.var _) Safe.listNil)
    input).trans ?_
  rw [Safe.Values.var_apply, Safe.Rules.listCons_apply _ _ _ (Safe.var _) Safe.listNil,
    decode_encode, Safe.Rules.listNil_apply, decode_encode, Safe.Values.var_apply]
  rfl

/-- A bind appends the label when its continuation does, whatever it binds. -/
theorem appends_bind {left right : Grade} {first : Ty} (log : Var target (.list item))
    (label : Var target item) {drawn : Code target left first}
    {body : Code (first :: target) right (.list item)}
    (drawnSafe : Safe drawn Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (bodyAppends : Appends (.tail log) (.tail label) body bodySafe)
    (safe : Safe (Phrase.bind drawn body) Measure.Set.univ) :
    Appends log label (Phrase.bind drawn body) safe :=
  lands_bind
    (goal := fun input result =>
      result = encode (decode (lookup log input) ++ [lookup label input]))
    drawnSafe bodySafe bodyAppends safe

end Judgment

variable {context : Ctx} {left right : Grade} {element item tables : Ty}

/-- The two records the other sites hold have the rows of their sites. -/
def Rows (front later : Val context (.list element)) (frontSafe : Safe front Measure.Set.univ)
    (laterSafe : Safe later Measure.Set.univ) (input : (environment context).Carrier)
    (value : (space (Others element item)).Carrier) : Prop :=
  (decode value.1).map
      (Prod.fst : (space element).Carrier × (space item).Carrier → (space element).Carrier) =
      decode (meaning front frontSafe input) ∧
    (decode value.2).map
      (Prod.fst : (space element).Carrier × (space item).Carrier → (space element).Carrier) =
      decode (meaning later laterSafe input)

/-- The other sites' draws are concentrated on records with their sites' rows. -/
theorem others_rows {draw : Code (element :: context) left item}
    {front later : Val context (.list element)} (drawSafe : Safe draw Measure.Set.univ)
    (frontSafe : Safe front Measure.Set.univ) (laterSafe : Safe later Measure.Set.univ)
    (safe : Safe (others (right := right) draw front later) Measure.Set.univ)
    (input : (environment context).Carrier) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed (Grade.join left right) (space (Others element item))
        (meaning (others (right := right) draw front later) safe input))
      (Rows front later frontSafe laterSafe input) := by
  rw [others_embed drawSafe frontSafe laterSafe safe input]
  apply SFinite.concentrated_bind_on
  apply SFinite.concentrated_mono (recorded_rows (right := right) drawSafe frontSafe input)
  intro before frontRows
  rw [Collect.bindContext_constant]
  apply SFinite.concentrated_bind_on
  apply SFinite.concentrated_mono (recorded_rows (right := right) drawSafe laterSafe input)
  intro behind laterRows
  rw [Collect.curry_unit]
  exact SFinite.concentrated_pure _ (And.intro frontRows laterRows)

section Reads

variable {state result : Ty} {finishGrade : Grade}

/-- **A continuation whose result tells the state it was given.** The
continuation lands on results from which the value `back` computes that state.
A model that returns its labels beside other things has this. -/
def Reads (finish : Code (state :: tables :: context) finishGrade result)
    (finishSafe : Safe finish Measure.Set.univ) (back : Val (result :: context) state)
    (backSafe : Safe back Measure.Set.univ) : Prop :=
  Lands
    (fun (point : (environment (state :: tables :: context)).Carrier) told =>
      meaning back backSafe (told, point.2.2) = point.1)
    finish finishSafe

/-- A returned value tells the state when `back` computes the state from it. -/
theorem reads_unit {value : Val (state :: tables :: context) result}
    {back : Val (result :: context) state} (valueSafe : Safe value Measure.Set.univ)
    (backSafe : Safe back Measure.Set.univ)
    (safe : Safe (unit (grade := finishGrade) value) Measure.Set.univ)
    (same : ∀ (held : (space state).Carrier) (table : (space tables).Carrier)
      (input : (environment context).Carrier),
      meaning back backSafe (meaning value valueSafe (held, table, input), input) = held) :
    Reads (unit (grade := finishGrade) value) safe back backSafe :=
  lands_unit
    (goal := fun (point : (environment (state :: tables :: context)).Carrier) told =>
      meaning back backSafe (told, point.2.2) = point.1)
    valueSafe safe fun point => same point.1 point.2.1 point.2.2

/-- A returned pair whose first component is the state tells it by that
component: `return (labels, ..)`. -/
theorem reads_first {other : Ty} {second : Val (state :: tables :: context) other}
    (secondSafe : Safe second Measure.Set.univ)
    (safe : Safe (unit (grade := finishGrade) (Phrase.pair (.var .head) second))
      Measure.Set.univ) :
    Reads (unit (grade := finishGrade) (Phrase.pair (.var .head) second)) safe
      (Phrase.projectFirst (.var .head)) (Safe.projectFirst (Safe.var _)) := by
  have pairSafe : Safe
      (Phrase.pair (.var .head) second : Val (state :: tables :: context) (.product state other))
      Measure.Set.univ := Safe.pair (Safe.var _) secondSafe
  refine reads_unit pairSafe _ safe fun held table input => ?_
  rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _), Safe.Values.var_apply]
  show (meaning (Phrase.pair (.var .head) second) pairSafe (held, table, input)).1 = held
  rw [Safe.Rules.pair_apply _ _ _ (Safe.var _) secondSafe]
  exact (Safe.Values.var_apply (context := state :: tables :: context) Var.head (Safe.var _)
    (held, table, input)).trans rfl

end Reads

end RePPL.Ch.Meaning.Fold.Appends
