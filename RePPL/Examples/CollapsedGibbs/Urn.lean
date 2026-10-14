import RePPL.Examples.CollapsedFilter.Urn
import RePPL.Examples.PitmanYorFilter
import RePPL.Examples.PitmanYor.Seating
import RePPL.Examples.CollapsedGibbs.Church

set_option autoImplicit false

/-! # The urn's seating law

The urn seats items into the slots of an assignment: item `i` draws a lane from
the Pitman–Yor seat weights of the seating its first `i` slots spell, and writes
the lane's label at its slot. The categorical seating draws the same lanes at
the same weights and appends each label to a list. The urn over the first
`count` items is therefore the categorical seating of `count` items written into
the slots (`urn_seating`). The step needs the list to have `count` labels, since
only then do the slots spell it back, and the categorical seating puts no mass
anywhere else (`seating_concentrated`).

The categorical seating's law is the measure its rational table represents
(`seating_lawMeasure`). At `θ = 1`, `d = 1/2`, while the horizon has a lane for
every item, the table's mass at a list is the list's partition probability when
the list is a canonical partition of `count` items, and zero otherwise
(`seatingTable_mass`).
-/

namespace RePPL.Examples.CollapsedGibbs

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Examples.PitmanYor
open RePPL.Examples.CollapsedFilter (urnUpTo seatStep seatStep_bind seatStep_interpretable
  urnUpTo_interpretable chainCode_append take_finRange_succ interpret_eq_of seatAt_apply)
open Problib Problib.QuasiBorel

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

variable (horizon : Nat)

/-! ### The draw -/

/-- The law of the lane the seat weights at a seating draw. -/
noncomputable def lane (seating : List Nat) : SFinite.Law (space (.index [horizon + 1])) :=
  Laws.embed .prob _ (interpret (Distributions.Categorical.code (horizon + 1) (seatWeights horizon))
    (Distributions.Categorical.code_interpretable (Interpretable.of_pure (seatWeights_pure horizon))) (seating, ()))

/-- The urn's chooser at a seating draws a lane at the seating's weights and
returns its label. -/
theorem choose_bind {context : Ctx} (seating : List Nat) (outer : (environment context).Carrier)
    {target : Space SFinite.realSource} (chosen : Hom (space (.product .nat .unit)) (SFinite.object target))
    (labelled : Hom (space (.index [horizon + 1])) (SFinite.object target))
    (spec : ∀ index : Shape.Index [horizon + 1], labelled index = chosen (index.1.val, ())) :
    SFinite.bind (Laws.embed .sfin _ (interpret (PitmanYor.choose horizon) (PitmanYor.choose_interpretable horizon)
        (seating, outer))) chosen = SFinite.bind (lane horizon seating) labelled := by
  have chooseI := PitmanYor.choose_interpretable (context := context) horizon
  have bindI : Interpretable (Phrase.bind (left := .prob) (right := .prob)
      (Distributions.Categorical.code (horizon + 1) ((seatWeights horizon).rename seatingScope))
      (.ret (.pair (.tensorIndex (laneLabels horizon) (.var .head)) .unit))) := chooseI
  change SFinite.bind (Laws.embed .prob _ (interpret _ bindI (seating, outer))) chosen = _
  rw [show Laws.embed .prob _ (interpret _ bindI (seating, outer)) = _
    from interpret_bind_embed (left := .prob) (right := .prob) _ _ bindI (seating, outer), SFinite.bind_assoc]
  refine SFinite.bind_congr ?_ fun index => (Eq.trans ?_ (spec index).symm)
  · unfold lane
    rw [Distributions.Categorical.code_law, Distributions.Categorical.code_law,
      interpret_rename_at (seatWeights horizon) (Interpretable.of_pure (seatWeights_pure horizon)) seatingScope
        bindI.1.1 (seating, outer) (seating, ()) fun boundVar => by
          cases boundVar with | head => rfl | tail rest => cases rest]
  · show SFinite.bind (Laws.embed .prob _ (Laws.unit .prob _ (index.1.val, ()))) chosen = _
    rw [Laws.embed_unit, SFinite.pure_bind]

/-! ### The categorical seating -/

theorem seating_interpretable (count : Nat) : Interpretable (categoricalSeating horizon count) := by
  obtain ⟨interpretable, _⟩ := interpret_conservative (categoricalSeating_reading horizon count)
  exact interpretable

/-- The law of the categorical seating of `count` items. -/
noncomputable def seating (count : Nat) : SFinite.Law (space (.list .nat)) :=
  Laws.embed .prob _ (interpret (categoricalSeating horizon count) (seating_interpretable horizon count) ())

/-- The categorical seating's law is the measure its rational table represents. -/
theorem seating_lawMeasure (count : Nat) :
    lawMeasure .prob (.list .nat) (interpret (categoricalSeating horizon count)
      (seating_interpretable horizon count) ()) = Finite.embedMeasure (.list .nat) (seatingTable horizon count) := by
  obtain ⟨_, equal⟩ := interpret_conservative (categoricalSeating_reading horizon count)
  exact (equal ()).trans (categoricalSeating_law horizon count _)

theorem seating_zero : seating horizon 0 = SFinite.pure (space (.list .nat)) [] :=
  Laws.embed_unit _ _

/-- One more item draws a lane at the seating and appends its label. -/
theorem seating_succ (count : Nat) :
    seating horizon (count + 1) = SFinite.bind (seating horizon count)
      (Hom.comp (Laws.embed .prob _) (Hom.comp (interpret (categoricalSeatStep horizon)
        (seating_interpretable horizon (count + 1)).2) (Space.pair (Hom.identity _)
          (Hom.constant _ (environment []) ())))) :=
  interpret_bind_embed (left := .prob) (right := .prob) _ _ (seating_interpretable horizon (count + 1)) ()

/-- Appending reads the seating and the lane's label. -/
theorem seatAppend_apply (interpretable : Interpretable (seatAppend horizon)) (seating : List Nat)
    (index : Shape.Index [horizon + 1]) :
    interpret (seatAppend horizon) interpretable (index, (seating, ())) = seating ++ [index.1.val] := by
  exact (interpret_appendAt (context := [.index [horizon + 1], .list .nat]) (.var (.tail .head))
    (.tensorIndex (laneLabels horizon) (.var .head)) (by trivial) (by trivial) interpretable
    (index, (seating, ()))).trans rfl

/-- The step at a seating binds the lane, at the seating with its label appended. -/
theorem seatStep_lane (seating : List Nat) (interpretable : Interpretable (categoricalSeatStep horizon))
    {target : Space SFinite.realSource} (kernel : Hom (space (.list .nat)) (SFinite.object target))
    (appended : Hom (space (.index [horizon + 1])) (SFinite.object target))
    (spec : ∀ index : Shape.Index [horizon + 1], appended index = kernel (seating ++ [index.1.val])) :
    SFinite.bind (Laws.embed .prob _ (interpret (categoricalSeatStep horizon) interpretable (seating, ()))) kernel =
      SFinite.bind (lane horizon seating) appended := by
  rw [show Laws.embed .prob _ (interpret (categoricalSeatStep horizon) interpretable (seating, ())) = _
    from interpret_bind_embed (left := .prob) (right := .prob) _ _ interpretable (seating, ()), SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun index => (Eq.trans ?_ (spec index).symm)
  change SFinite.bind (Laws.embed .prob _ (Laws.unit .prob _ (interpret (seatAppend horizon) _
    (index, (seating, ()))))) kernel = _
  rw [Laws.embed_unit, SFinite.pure_bind]
  exact congrArg kernel (seatAppend_apply horizon _ seating index)

theorem length_snoc {list : List Nat} {count : Nat} (length : list.length = count) (label : Nat) :
    (list ++ [label]).length = count + 1 := by
  rw [List.length_append, length]
  rfl

/-- A law concentrated on a predicate is concentrated on every weaker one. -/
theorem concentrated_mono {domain : Space SFinite.realSource} {law : SFinite.Law domain}
    {holds weaker : domain.Carrier → Prop} (concentrated : SFinite.Concentrated law holds)
    (implies : ∀ point, holds point → weaker point) : SFinite.Concentrated law weaker :=
  fun first second agree => concentrated first second fun point here => agree point (implies point here)

/-- The categorical seating of `count` items lists `count` labels. -/
theorem seating_concentrated : ∀ count, SFinite.Concentrated (seating horizon count) (·.length = count)
  | 0 => by
      rw [seating_zero]
      intro first second agree
      exact (SFinite.pure_bind _ first).trans ((agree [] rfl).trans (SFinite.pure_bind _ second).symm)
  | count + 1 => by
      rw [seating_succ]
      refine SFinite.concentrated_bind_on _ _ (concentrated_mono (seating_concentrated count) fun list length => ?_)
      intro _ first second agree
      have appendI : Interpretable (seatAppend horizon) := Interpretable.of_pure rfl
      let appended : Hom (space (.index [horizon + 1])) (space (.list .nat)) :=
        Hom.comp (interpret (seatAppend horizon) appendI)
          (Space.pair (Hom.identity _) (Hom.constant _ (environment [.list .nat]) (list, ())))
      have stepI : Interpretable (categoricalSeatStep horizon) := (seating_interpretable horizon (count + 1)).2
      refine (seatStep_lane horizon list stepI first (Hom.comp first appended) fun index =>
          congrArg first (seatAppend_apply horizon appendI list index)).trans
        (Eq.trans ?_ (seatStep_lane horizon list stepI second (Hom.comp second appended) fun index =>
          congrArg second (seatAppend_apply horizon appendI list index)).symm)
      refine SFinite.bind_congr rfl fun index => agree _ ?_
      exact (congrArg List.length (seatAppend_apply horizon appendI list index)).trans (length_snoc length _)

/-! ### The urn -/

variable (n : Nat)

/-- The assignment whose slots hold a list's labels, zero past its end. -/
noncomputable def slots : Hom (space (.list .nat)) (space (Assignment (n + 1))) :=
  Hom.comp (interpret (Church.tensorOf n (.var .head) : Val [.list .nat] _)
    (Interpretable.of_pure rfl))
    (Space.pair (Hom.identity _) (Hom.constant _ (environment []) ()))

theorem slots_apply (list : List Nat) (index : Shape.Index [n + 1]) :
    slots n list index = list.getD index.1.val 0 := by
  have pure : Pure (Church.tensorOf n (.var .head) : Val [.list .nat] _) := rfl
  have carried := toAtomic_interpret (context := [.list .nat])
    (environment := ⟨Semantics.FirstOrder.list .nat, trivial⟩)
    (Semantics.FirstOrder.tensor [n + 1] .nat)
    (Church.tensorOf n (.var .head)) pure (Interpretable.of_pure pure) (list, ())
  rw [Church.tensorOf_eval n _ pure rfl] at carried
  have back := congrArg (ofAtomic (Semantics.FirstOrder.tensor [n + 1] .nat)) carried
  rw [ofAtomic_toAtomic] at back
  refine (congrArg (fun tensor : (space (Assignment (n + 1))).Carrier => tensor index) back).trans ?_
  exact congrArg (fun list : List Nat => list.getD index.1.val 0) (List.map_id' list)

/-- A list of `count` labels is what the first `count` slots spell. -/
theorem slots_spell (list : List Nat) {count : Nat} (length : list.length = count) (fits : count ≤ n + 1) :
    ((List.finRange (n + 1)).take count).map (fun item => slots n list (item, ())) = list := by
  subst length
  apply List.ext_getElem (by simp; omega)
  intro index _ inside
  simp [slots_apply, List.getElem?_eq_getElem inside]

/-- Writing a label at slot `count` of a list of `count` labels appends it. -/
theorem slots_append (list : List Nat) (item : Fin (n + 1)) (length : list.length = item.val) (label : Nat)
    (index : Shape.Index [n + 1]) :
    (if index = (item, ()) then label else slots n list index) = slots n (list ++ [label]) index := by
  rw [slots_apply n (list ++ [label])]
  by_cases same : index = (item, ())
  · subst same
    rw [ite_eq_left rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq length)]
    simp [length]
  · rw [ite_eq_right same, slots_apply]
    have differ : index.1.val ≠ item.val := fun equal => same (Prod.ext (Fin.ext equal) rfl)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge index.1.val list.length with before | after
    · rw [List.getElem?_append_left before]
    · rw [List.getElem?_append_right after, List.getElem?_eq_none after,
        List.getElem?_eq_none (by simp; omega)]

variable {context : Ctx}

/-- Seating item `i` after a list of `i` labels written into the slots is the
categorical step written into the slots. -/
theorem seatStep_slots (item : Fin (n + 1)) (list : List Nat) (length : list.length = item.val)
    (outer : (environment context).Carrier) (catI : Interpretable (categoricalSeatStep horizon)) :
    Laws.embed .sfin _ (interpret (seatStep (PitmanYor.choose horizon) item)
        (seatStep_interpretable (PitmanYor.choose_interpretable horizon) item) (slots n list, outer)) =
      SFinite.map (slots n) (Laws.embed .prob _ (interpret (categoricalSeatStep horizon) catI (list, ()))) := by
  have chooserI := PitmanYor.choose_interpretable (context := context) horizon
  have appendI : Interpretable (seatAppend horizon) := Interpretable.of_pure rfl
  let appended : Hom (space (.index [horizon + 1])) (SFinite.object (space (Assignment (n + 1)))) :=
    Hom.comp (SFinite.unit _) (Hom.comp (slots n) (Hom.comp (interpret (seatAppend horizon) appendI)
      (Space.pair (Hom.identity _) (Hom.constant _ (environment [.list .nat]) (list, ())))))
  let chosen : Hom (space (.product .nat .unit)) (SFinite.object (space (Assignment (n + 1)))) :=
    Hom.comp (SFinite.unit _) (Hom.comp (interpret (CollapsedFilter.seated (context := context) item)
      (CollapsedFilter.seated_interpretable item)) (Space.pair (Hom.identity _)
        (Hom.constant _ (environment (Assignment (n + 1) :: context)) (slots n list, outer))))
  refine (SFinite.bind_unit _).symm.trans ((seatStep_bind chooserI item (slots n list) outer (SFinite.unit _)
    chosen fun _ => rfl).trans ?_)
  refine Eq.trans ?_ (seatStep_lane horizon list catI (Hom.comp (SFinite.unit _) (slots n)) appended fun index =>
    congrArg (fun list => SFinite.unit _ (slots n list)) (seatAppend_apply horizon appendI list index)).symm
  refine (choose_bind horizon _ outer chosen appended fun index => ?_).trans ?_
  · refine congrArg (SFinite.unit _) (Hom.ext fun slot => ?_)
    refine (congrArg (fun list => slots n list slot) (seatAppend_apply horizon appendI list index)).trans ?_
    refine (slots_append n list item length _ slot).symm.trans ?_
    exact (seatAt_apply (current := .product .nat .unit :: Assignment (n + 1) :: context)
      (assignment := .var (.tail .head)) (key := .projectFirst (.var .head)) (by trivial) (by trivial) item
      (CollapsedFilter.seated_interpretable item) ((index.1.val, ()), (slots n list, outer)) slot).symm
  · rw [slots_spell n list length (Nat.le_of_lt item.isLt)]

/-- The urn over the first `count` items is the categorical seating of `count`
items written into the slots. -/
@[trust_claim] theorem urn_seating (outer : (environment context).Carrier) (count : Nat) (fits : count ≤ n + 1) :
      Laws.embed .sfin _ (interpret (urnUpTo (PitmanYor.choose horizon) (context := context) (n := n + 1) count)
          (urnUpTo_interpretable (PitmanYor.choose_interpretable horizon) count) outer) =
        SFinite.map (slots n) (seating horizon count) := by
  induction count with
  | zero =>
      have zero : urnUpTo (PitmanYor.choose horizon) (context := context) (n := n + 1) 0 =
          Phrase.lift (Phrase.ret (.tabulate (.nat 0))) := rfl
      have liftI : Interpretable (Phrase.lift (Phrase.ret (.tabulate (.nat 0) : Val context (Assignment (n + 1))))) := by
        parts
      rw [seating_zero]
      refine Eq.trans ?_ (SFinite.map_pure (slots n) ([] : List Nat)).symm
      rw [congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of zero _ liftI), interpret_lift_ret]
      exact congrArg (SFinite.pure _) (Hom.ext fun index => (slots_apply n [] index).symm)
  | succ count urn =>
      have chooserI := PitmanYor.choose_interpretable (context := context) horizon
      let item : Fin (n + 1) := ⟨count, by omega⟩
      have stepI := seatStep_interpretable chooserI item
      have bindI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
          (urnUpTo (PitmanYor.choose horizon) (context := context) (n := n + 1) count)
          (seatStep (PitmanYor.choose horizon) item)) :=
        ⟨urnUpTo_interpretable chooserI count, stepI⟩
      have same : urnUpTo (PitmanYor.choose horizon) (context := context) (n := n + 1) (count + 1) =
          Phrase.bind (left := .sfin) (right := .sfin) (urnUpTo (PitmanYor.choose horizon) count)
            (seatStep (PitmanYor.choose horizon) item) := by
        unfold urnUpTo
        rw [take_finRange_succ (by omega), chainCode_append]
      rw [congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of same _ bindI),
        show Laws.embed .sfin _ (interpret _ bindI outer) = _
          from interpret_bind_embed (left := .sfin) (right := .sfin) _ _ bindI outer,
        urn (by omega), SFinite.bind_map, seating_succ, SFinite.map_bind]
      refine seating_concentrated horizon count _ _ fun list length => ?_
      exact seatStep_slots horizon n item list length outer (seating_interpretable horizon (count + 1)).2

end RePPL.Examples.CollapsedGibbs
