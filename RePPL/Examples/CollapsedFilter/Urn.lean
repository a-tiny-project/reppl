import RePPL.Ch.HigherOrder.MemoChain
import RePPL.Examples.CollapsedFilter.Assignment

set_option autoImplicit false

/-! # The urn first

Appendix D's mixture draws the table of means, then seats each item from the
seating so far, reads the mean at its label and scores the item there. No step
reads the table except through its score, so every score can wait until the
urn has seated every item (`chain_deferred`). The table is then drawn after the
urn by one exchange, and what remains is the table of means as a memo block
after the urn (`mixture_joint`): Unit A's form, with the urn as its allocation
and a view that reads the seating and the occupied tables' means back off the
assignment and the entries.

The urn records each item's label at the item's slot of an assignment. Item
`i` draws from the seating that the first `i` slots spell, so the urn's code at
item `i` reads `i` slots: `O(n²)` code over `n` items.
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.QuasiBorel

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-! ### Laws -/

/-- Scaling a bind scales the law of each draw. -/
theorem scale_bind_kernel {left right : Space SFinite.realSource} (weight : Real.ENNReal)
    (law : SFinite.Law left) (kernel scaled : Hom left (SFinite.object right))
    (each : ∀ point, scaled point = SFinite.scale right (weight, kernel point)) :
    SFinite.scale right (weight, SFinite.bind law kernel) = SFinite.bind law scaled := by
  have scored : SFinite.scale right (weight, SFinite.bind law kernel) =
      SFinite.bind (SFinite.score weight) (Hom.constant _ (SFinite.object right) (SFinite.bind law kernel)) :=
    (SFinite.score_bind weight (Hom.constant (Space.terminal SFinite.realSource) (SFinite.object right)
      (SFinite.bind law kernel))).symm
  refine scored.trans (Laws.bind_exchange (SFinite.score weight) law (Hom.comp kernel (Space.second _ _))
    (Hom.constant (Space.terminal SFinite.realSource) (SFinite.object right) (SFinite.bind law kernel)) scaled
    (fun _ => congrArg (SFinite.bind law) (Hom.ext fun _ => rfl)) fun point => ?_)
  refine (each point).trans ?_
  exact (SFinite.score_bind weight (Hom.constant (Space.terminal SFinite.realSource) (SFinite.object right)
    (kernel point))).symm.trans
    (congrArg (SFinite.bind (SFinite.score weight)) (Hom.ext fun _ => rfl))

/-- A score followed by code scales the code's law by the weight. -/
theorem interpret_score_bind {current : Ctx} {result : Ty} (weight : Val current .nnreal)
    (body : Code (.unit :: current) .sfin result)
    (interpretable : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) (.score weight) body))
    (input : (environment current).Carrier) :
    interpret (Phrase.bind (left := .sfin) (right := .sfin) (.score weight) body) interpretable input =
      SFinite.scale (space result) (Real.ENNReal.finite (interpret weight interpretable.1 input),
        interpret body interpretable.2 ((), input)) := by
  refine (interpret_bind_embed (left := .sfin) (right := .sfin) (.score weight) body interpretable input).trans ?_
  change SFinite.bind (scoreValue (interpret weight interpretable.1 input)) _ = _
  rw [scoreValue_apply, SFinite.bind_map, SFinite.score_bind]
  rfl

/-- A chain one input longer is the shorter chain followed by the input's step. -/
theorem chainCode_append {context : Ctx} {state : Ty} {input : Type}
    (step : input → Code (state :: context) .sfin state) (inputs : List input) (last : input)
    (initial : Code context .sfin state) :
    chainCode step (inputs ++ [last]) initial =
      Phrase.bind (left := .sfin) (right := .sfin) (chainCode step inputs initial) (step last) := by
  unfold chainCode
  rw [List.foldl_append]
  rfl

/-- The first `count + 1` items are the first `count` and item `count`. -/
theorem take_finRange_succ {n count : Nat} (below : count < n) :
    (List.finRange n).take (count + 1) = (List.finRange n).take count ++ [⟨count, below⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using below), List.getElem_finRange]
  rfl

/-- Agreement of a renaming with an environment, variable by variable. -/
local macro "agree" : tactic => `(tactic| repeat' first | rfl | cases ‹Var _ _›)

/-- Equal phrases read alike. -/
theorem interpret_eq_of {current : Ctx} {judgment : Judgment} {first second : Phrase current judgment}
    (same : first = second) (firstI : Interpretable first) (secondI : Interpretable second) :
    interpret first firstI = interpret second secondI := by
  subst same
  rfl

/-- The first `count` items come before item `count`. -/
theorem lt_of_mem_take {n count : Nat} {item : Fin n} (member : item ∈ (List.finRange n).take count) :
    item.val < count := by
  obtain ⟨index, bound, same⟩ := List.mem_take_iff_getElem.mp member
  subst same
  simp only [List.getElem_finRange, Fin.val_cast] at *
  omega

/-! ### The urn -/

section Urn

variable {context : Ctx} {n : Nat} (chooser : Code (.list .nat :: context) .sfin (.product .nat .unit))

/-- The chooser reads the seating the items before `item` spell. -/
def seatingSubst (item : Fin n) : Substitution (.list .nat :: context) (Assignment n :: context)
  | _, .head => seatingOf (.var .head) item.val
  | _, .tail boundVar => .var (.tail boundVar)

/-- The assignment with the chosen label at `item`'s slot. -/
abbrev seated (item : Fin n) : Val (.product .nat .unit :: Assignment n :: context) (Assignment n) :=
  seatAt (.var (.tail .head)) item (.projectFirst (.var .head))

/-- Seat one item: choose its label from the seating of the items before it,
and record the label at its slot. -/
def seatStep (item : Fin n) : Code (Assignment n :: context) .sfin (Assignment n) :=
  Phrase.bind (left := .sfin) (right := .sfin) (chooser.subst (seatingSubst item)) (.lift (.ret (seated item)))

/-- The assignment before any item is seated. -/
def unseated : Code context .sfin (Assignment n) := .lift (.ret (.tabulate (.nat 0)))

/-- The urn over the first `count` items. -/
def urnUpTo (count : Nat) : Code context .sfin (Assignment n) :=
  chainCode (seatStep chooser) ((List.finRange n).take count) unseated

variable {chooser} (chooserI : Interpretable chooser)

theorem seatingSubst_images (item : Fin n) :
    SubstitutionInterpretable (seatingSubst (context := context) item) := fun boundVar => by
  cases boundVar with
  | head => exact keysOf_interpretable (by parts) _
  | tail => parts

theorem seated_interpretable (item : Fin n) : Interpretable (seated (context := context) item) :=
  seatAt_interpretable (by parts) (by parts) item

include chooserI in
theorem seatStep_interpretable (item : Fin n) : Interpretable (seatStep chooser item) :=
  ⟨chooserI.subst _ (seatingSubst_images item), seated_interpretable item⟩

include chooserI in
theorem urnUpTo_interpretable (count : Nat) : Interpretable (urnUpTo chooser (n := n) count) :=
  chainCode_interpretable _ _ _ (by parts) fun item _ => seatStep_interpretable chooserI item

/-- Seating one item chooses its label from the seating of the items before it
and records the label at the item's slot. -/
theorem seatStep_bind (item : Fin n) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom (space (Assignment n)) (SFinite.object target))
    (chosen : Hom (space (.product .nat .unit)) (SFinite.object target))
    (spec : ∀ choice, chosen choice =
      kernel (interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)))) :
    SFinite.bind (Laws.embed .sfin _
        (interpret (seatStep chooser item) (seatStep_interpretable chooserI item) (assignment, outer))) kernel =
      SFinite.bind (Laws.embed .sfin _ (interpret chooser chooserI
        (((List.finRange n).take item.val).map (fun other => assignment (other, ())), outer))) chosen := by
  have liftI : Interpretable (Phrase.lift (Phrase.ret (seated (context := context) item))) :=
    seated_interpretable item
  rw [show Laws.embed .sfin _ (interpret (seatStep chooser item) (seatStep_interpretable chooserI item)
      (assignment, outer)) = _ from interpret_bind_embed (left := .sfin) (right := .sfin) _ _
      (seatStep_interpretable chooserI item) (assignment, outer), SFinite.bind_assoc]
  refine SFinite.bind_congr (congrArg (Laws.embed .sfin _) (interpret_subst_at chooser chooserI _
    (seatingSubst_images item) _ _ _ fun boundVar => by
      cases boundVar with
      | head => exact keysOf_apply (by parts) _ _ _
      | tail => rfl)) fun choice => ?_
  refine Eq.trans ?_ (spec choice).symm
  change SFinite.bind (Laws.embed .sfin _ (interpret (Phrase.lift (Phrase.ret (seated item))) liftI
    (choice, (assignment, outer)))) kernel = _
  rw [interpret_lift_ret]
  exact SFinite.pure_bind _ kernel

end Urn

/-! ### Deferring the scores of a chain of the Pitman–Yor form -/

section Deferral

variable {context : Ctx} {input : Type} {result observed : Ty} {n : Nat}
  (m : MemoChain context input .unit result (.list .nat) observed)

/-- One step of a memo chain over seatings chooses a label, reads the table at
it, and continues. -/
theorem sourceStep_bind (y : input) (chooseI : Interpretable (m.choose y)) (nextI : Interpretable (m.next y))
    (seating : List Nat) (table : (space (.arrow .nat result)).Carrier) (outer : (environment context).Carrier)
    {target : Space SFinite.realSource} (kernel : Hom (space (.list .nat)) (SFinite.object target)) :
    ∃ chosen : Hom (space (.product .nat .unit)) (SFinite.object target),
      (∀ choice : (space (.product .nat .unit)).Carrier, chosen choice =
        SFinite.bind (Laws.embed .sfin _ (interpret (m.next y) nextI (table choice.1, (choice, (seating, outer)))))
          kernel) ∧
      SFinite.bind (Laws.embed .sfin _ (interpret (m.sourceStep y) (m.sourceStep_interpretable chooseI nextI)
          (seating, (table, outer)))) kernel =
        SFinite.bind (Laws.embed .sfin _ (interpret (m.choose y) chooseI (seating, outer))) chosen := by
  refine ⟨Hom.comp (SFinite.extend kernel) (Hom.comp (Laws.embed .sfin _) (Hom.comp
    (interpret (m.sourceRead y) (m.sourceRead_interpretable nextI))
    (Space.pair (Hom.identity _) (Hom.constant _ _ (seating, (table, outer)))))), fun choice => ?_, ?_⟩
  · change SFinite.bind (Laws.embed .sfin _ (interpret (m.sourceRead y) (m.sourceRead_interpretable nextI)
      (choice, (seating, (table, outer))))) kernel = _
    rw [show Laws.embed .sfin _ (interpret (m.sourceRead y) (m.sourceRead_interpretable nextI)
        (choice, (seating, (table, outer)))) = _ from interpret_bind_embed (left := .prob) (right := .sfin) _ _
        (m.sourceRead_interpretable nextI) (choice, (seating, (table, outer))),
      SFinite.bind_assoc, interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
    exact congrArg (SFinite.bind · kernel) (congrArg (Laws.embed .sfin _) (interpret_rename_at (m.next y) nextI _ _ _ _
      fun boundVar => by agree))
  · rw [show Laws.embed .sfin _ (interpret (m.sourceStep y) (m.sourceStep_interpretable chooseI nextI)
        (seating, (table, outer))) = _ from interpret_bind_embed (left := .sfin) (right := .sfin) _ (m.sourceRead y)
        (m.sourceStep_interpretable chooseI nextI) (seating, (table, outer)), SFinite.bind_assoc]
    exact SFinite.bind_congr (congrArg (Laws.embed .sfin _) (interpret_rename_at (m.choose y) chooseI
      (Renaming.lift (Renaming.weaken _)) _ (seating, (table, outer)) (seating, outer) fun boundVar => by
        cases boundVar <;> rfl)) fun _ => rfl

variable (chooser : Code (.list .nat :: context) .sfin (.product .nat .unit))
  (score : input → Val (result :: context) .nnreal) (inputs : Fin n → input)

/-- An item's score reads the table at the item's key. -/
def tableRead (item : Fin n) :
    Substitution (result :: context) (Assignment n :: .arrow .nat result :: context)
  | _, .head => .app (.var (.tail .head)) (MemoBlock.itemKey (.var .head) item)
  | _, .tail boundVar => .var (.tail (.tail boundVar))

/-- The scores of the first `count` items, at the table's values at their keys. -/
def scoresUpTo (count : Nat) : Val (Assignment n :: .arrow .nat result :: context) .nnreal :=
  MemoBlock.productOver ((List.finRange n).take count) fun item => (score (inputs item)).subst (tableRead item)

/-- The urn over the first `count` items, then one score of their product, as a
seating. -/
def deferred (count : Nat) : Code (.arrow .nat result :: context) .sfin (.list .nat) :=
  Phrase.bind (left := .sfin) (right := .sfin) ((urnUpTo chooser count).weaken _)
    (Phrase.bind (left := .sfin) (right := .sfin) (.score (scoresUpTo score inputs count))
      ((Phrase.lift (Phrase.ret (seatingOf (.var .head) count))).weaken .unit))

/-- The chain's steps over the first `count` items, after the table. -/
def chainUpTo (count : Nat) : Code (.arrow .nat result :: context) .sfin (.list .nat) :=
  chainCode m.sourceStep (((List.finRange n).take count).map inputs) (m.start.weaken _)

/-- The observation reads the seating the `n` items spell. -/
def observeSubst : Substitution (.list .nat :: .arrow .nat result :: context)
    (Assignment n :: .arrow .nat result :: context)
  | _, .head => seatingOf (.var .head) n
  | _, .tail boundVar => .var (.tail boundVar)

/-- After the urn and the table: one score of every item's score, then the
observation of the seating and the table. -/
def urnTail : Code (Assignment n :: .arrow .nat result :: context) .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score (scoresUpTo score inputs n))
    ((Phrase.lift (Phrase.ret (m.observe.subst observeSubst))).weaken .unit)

/-- The urn first: seat every item, draw the table, score, and observe. -/
def urnFirst : Code context .sfin observed :=
  Phrase.bind (left := .sfin) (right := .sfin) (urnUpTo chooser n)
    (Phrase.bind (left := .prob) (right := .sfin) ((Phrase.mem .nat m.body).weaken _)
      ((urnTail m score inputs).rename Laws.swap))

variable {m chooser score inputs} (chooserI : Interpretable chooser)
  (scoreI : ∀ item, Interpretable (score (inputs item)))

theorem tableRead_images (item : Fin n) :
    SubstitutionInterpretable (tableRead (result := result) (context := context) item) := fun boundVar => by
  cases boundVar with
  | head => parts
  | tail => parts

include scoreI in
theorem scoresUpTo_interpretable (count : Nat) : Interpretable (scoresUpTo score inputs count) :=
  MemoBlock.productOver_interpretable _ fun item => (scoreI _).subst _ (tableRead_images item)

include chooserI scoreI in
theorem deferred_interpretable (count : Nat) : Interpretable (deferred chooser score inputs count) :=
  ⟨(urnUpTo_interpretable chooserI count).rename _, scoresUpTo_interpretable scoreI count,
    Interpretable.rename (phrase := Phrase.lift (Phrase.ret (seatingOf (.var .head) count)))
      (show Interpretable (Phrase.lift (Phrase.ret (seatingOf (current := Assignment n :: .arrow .nat result :: context)
        (.var .head) count))) from keysOf_interpretable (by parts) _) _⟩

theorem chainUpTo_interpretable (startI : Interpretable m.start)
    (chooseI : ∀ item, Interpretable (m.choose (inputs item))) (nextI : ∀ item, Interpretable (m.next (inputs item)))
    (count : Nat) : Interpretable (chainUpTo m inputs count) :=
  chainCode_interpretable _ _ _ (startI.rename _) fun y member => by
    obtain ⟨item, _, same⟩ := List.mem_map.mp member
    exact same ▸ m.sourceStep_interpretable (chooseI item) (nextI item)

/-- The scores of the first `count` items read the table at their keys. -/
theorem scoresUpTo_apply (count : Nat) (assignment : (space (Assignment n)).Carrier)
    (table : (space (.arrow .nat result)).Carrier) (outer : (environment context).Carrier) :
    Real.ENNReal.finite (interpret (scoresUpTo score inputs count) (scoresUpTo_interpretable scoreI count)
        (assignment, (table, outer))) =
      Measure.Pi.massProduct ((List.finRange n).take count) fun item =>
        Real.ENNReal.finite (interpret (score (inputs item)) (scoreI _) (table (assignment (item, ())), outer)) :=
  (MemoBlock.finite_productOver _ _ (fun item => (scoreI _).subst _ (tableRead_images item)) _ _).trans
    (Measure.Pi.massProduct_congr fun item _ => congrArg Real.ENNReal.finite
      (interpret_subst_at (score (inputs item)) (scoreI _) _ (tableRead_images item) _ _ _ fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail => rfl))

/-- The deferred program is the urn followed, at each assignment, by the
product of the scores and the seating. -/
theorem deferred_law (count : Nat) (table : (space (.arrow .nat result)).Carrier)
    (outer : (environment context).Carrier) :
    ∃ kernel : Hom (space (Assignment n)) (SFinite.object (space (.list .nat))),
      (∀ assignment : (space (Assignment n)).Carrier, kernel assignment =
        SFinite.scale _ (Measure.Pi.massProduct ((List.finRange n).take count) (fun item =>
            Real.ENNReal.finite (interpret (score (inputs item)) (scoreI _) (table (assignment (item, ())), outer))),
          SFinite.pure _ (((List.finRange n).take count).map fun item => assignment (item, ())))) ∧
      Laws.embed .sfin _ (interpret (deferred chooser score inputs count) (deferred_interpretable chooserI scoreI count)
          (table, outer)) =
        SFinite.bind (Laws.embed .sfin _ (interpret (urnUpTo chooser count) (urnUpTo_interpretable chooserI count)
          outer)) kernel := by
  have deferredI := deferred_interpretable (inputs := inputs) chooserI scoreI count
  have liftI : Interpretable (Phrase.lift (Phrase.ret (seatingOf
      (current := Assignment n :: .arrow .nat result :: context) (.var .head) count))) :=
    keysOf_interpretable (by parts) _
  have tailI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) (.score (scoresUpTo score inputs count))
      ((Phrase.lift (Phrase.ret (seatingOf (.var .head) count))).weaken .unit)) :=
    ⟨scoresUpTo_interpretable scoreI count, liftI.rename _⟩
  refine ⟨Hom.comp (Laws.embed .sfin _) (Hom.comp (interpret _ tailI)
    (Space.pair (Hom.identity _) (Hom.constant _ _ (table, outer)))), fun assignment => ?_, ?_⟩
  · change Laws.embed .sfin _ (interpret (Phrase.bind (left := .sfin) (right := .sfin)
      (.score (scoresUpTo score inputs count))
      ((Phrase.lift (Phrase.ret (seatingOf (.var .head) count))).weaken .unit)) tailI
      (assignment, (table, outer))) = _
    rw [show Laws.embed .sfin _ (interpret (Phrase.bind (left := .sfin) (right := .sfin)
        (.score (scoresUpTo score inputs count))
        ((Phrase.lift (Phrase.ret (seatingOf (.var .head) count))).weaken .unit)) tailI
        (assignment, (table, outer))) = _ from interpret_score_bind _ _ tailI _,
      scoresUpTo_apply scoreI,
      show interpret ((Phrase.lift (Phrase.ret (seatingOf (current := Assignment n :: .arrow .nat result :: context)
          (.var .head) count))).weaken .unit) tailI.2 ((), (assignment, (table, outer))) =
        interpret _ liftI (assignment, (table, outer)) from
        interpret_rename_at _ liftI _ _ _ _ (fun _ => rfl), interpret_lift_ret]
    exact congrArg (fun seating => SFinite.scale _ (_, SFinite.pure _ seating))
      (keysOf_apply (by parts) _ _ _)
  · rw [show Laws.embed .sfin _ (interpret (deferred chooser score inputs count) deferredI (table, outer)) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ deferredI (table, outer)]
    exact SFinite.bind_congr (congrArg (Laws.embed .sfin _) (interpret_rename_at _
      (urnUpTo_interpretable chooserI count) _ _ _ outer fun _ => rfl)) fun _ => rfl

include chooserI scoreI in
/-- Before any table is drawn the chain's scores wait: at every table, the
chain over the first `count` items is the urn over them followed by one score
of their product. The premises are the Pitman–Yor form: a step chooses its
label with `chooser` from the seating, and continues by scoring the value it
read and appending the label. -/
theorem chain_deferred (startI : Interpretable m.start)
    (chooseI : ∀ item, Interpretable (m.choose (inputs item))) (nextI : ∀ item, Interpretable (m.next (inputs item)))
    (starts : ∀ outer, Laws.embed .sfin _ (interpret m.start startI outer) = SFinite.pure (space (.list .nat)) [])
    (chooses : ∀ item point, Laws.embed .sfin _ (interpret (m.choose (inputs item)) (chooseI item) point) =
      Laws.embed .sfin _ (interpret chooser chooserI point))
    (scores : ∀ item value choice (seating : List Nat) outer, Laws.embed .sfin _
      (interpret (m.next (inputs item)) (nextI item) (value, (choice, (seating, outer)))) =
        SFinite.scale _ (Real.ENNReal.finite (interpret (score (inputs item)) (scoreI _) (value, outer)),
          SFinite.pure _ (seating ++ ([choice.1] : List Nat))))
    (table : (space (.arrow .nat result)).Carrier) (outer : (environment context).Carrier) :
    ∀ count, count ≤ n →
      Laws.embed .sfin _ (interpret (chainUpTo m inputs count) (chainUpTo_interpretable startI chooseI nextI count)
          (table, outer)) =
        Laws.embed .sfin _ (interpret (deferred chooser score inputs count)
          (deferred_interpretable chooserI scoreI count) (table, outer))
  | 0, _ => by
    obtain ⟨kernel, spec, law⟩ := deferred_law (inputs := inputs) chooserI scoreI 0 table outer
    refine (congrArg (Laws.embed .sfin _) (interpret_rename_at m.start startI (Renaming.weaken _) _
      (table, outer) outer (fun _ => rfl))).trans ((starts outer).trans (Eq.trans ?_ law.symm))
    have zeroI : Interpretable (Phrase.lift (Phrase.ret (Phrase.tabulate (context := context) (shape := [n])
        (Phrase.nat 0)))) := by parts
    change SFinite.pure _ [] = SFinite.bind (Laws.embed .sfin _ (interpret (Phrase.lift (Phrase.ret
      (Phrase.tabulate (context := context) (shape := [n]) (Phrase.nat 0)))) zeroI outer)) kernel
    rw [interpret_lift_ret]
    refine Eq.trans ?_ (SFinite.pure_bind _ kernel).symm
    rw [spec]
    exact (SFinite.scale_one _).symm
  | count + 1, fits => by
    have below : count < n := fits
    let item : Fin n := ⟨count, below⟩
    have listed := take_finRange_succ below
    have chainI := chainUpTo_interpretable startI chooseI nextI count
    have stepI := m.sourceStep_interpretable (chooseI item) (nextI item)
    have chainStep : chainUpTo m inputs (count + 1) =
        Phrase.bind (left := .sfin) (right := .sfin) (chainUpTo m inputs count) (m.sourceStep (inputs item)) := by
      unfold chainUpTo
      rw [listed, List.map_append, List.map_cons, List.map_nil]
      exact chainCode_append _ _ _ _
    have urnI := urnUpTo_interpretable chooserI (n := n) count
    have seatI := seatStep_interpretable chooserI item
    have urnStep : urnUpTo chooser (count + 1) =
        Phrase.bind (left := .sfin) (right := .sfin) (urnUpTo chooser count) (seatStep chooser item) := by
      unfold urnUpTo
      rw [listed]
      exact chainCode_append _ _ _ _
    obtain ⟨before, beforeSpec, beforeLaw⟩ := deferred_law (inputs := inputs) chooserI scoreI count table outer
    obtain ⟨after, afterSpec, afterLaw⟩ := deferred_law (inputs := inputs) chooserI scoreI (count + 1) table outer
    let sourceKernel := Hom.comp (Laws.embed .sfin (space (.list .nat))) (Hom.comp
      (interpret (m.sourceStep (inputs item)) stepI)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (table, outer))))
    refine (congrArg (fun law => Laws.embed .sfin _ (law (table, outer)))
      (interpret_eq_of chainStep _ (And.intro chainI stepI))).trans ?_
    rw [show Laws.embed .sfin _ (interpret (Phrase.bind (left := .sfin) (right := .sfin) (chainUpTo m inputs count)
        (m.sourceStep (inputs item))) (And.intro chainI stepI) (table, outer)) = _ from
        interpret_bind_embed (left := .sfin) (right := .sfin) (chainUpTo m inputs count) (m.sourceStep (inputs item))
          (And.intro chainI stepI) (table, outer),
      chain_deferred startI chooseI nextI starts chooses scores table outer count (Nat.le_of_lt below),
      beforeLaw, afterLaw,
      congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of urnStep _ (And.intro urnI seatI)),
      show Laws.embed .sfin _ (interpret (Phrase.bind (left := .sfin) (right := .sfin) (urnUpTo chooser count)
        (seatStep chooser item)) (And.intro urnI seatI) outer) = _ from
        interpret_bind_embed (left := .sfin) (right := .sfin) (urnUpTo chooser count) (seatStep chooser item)
          (And.intro urnI seatI) outer,
      SFinite.bind_assoc, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun assignment => ?_
    change SFinite.bind (before assignment) _ = SFinite.bind (Laws.embed .sfin _
      (interpret (seatStep chooser item) seatI (assignment, outer))) after
    let seating := ((List.finRange n).take count).map fun other => assignment (other, ())
    obtain ⟨chosen, chosenSpec, chosenLaw⟩ := sourceStep_bind m (inputs item) (chooseI item) (nextI item)
      seating table outer (SFinite.unit (space (.list .nat)))
    rw [beforeSpec, ← SFinite.scale_bind]
    refine (congrArg (fun law => SFinite.scale _ (_, law)) (SFinite.pure_bind (domain := space (.list .nat))
      seating sourceKernel)).trans ?_
    change SFinite.scale _ (_, Laws.embed .sfin _ (interpret (m.sourceStep (inputs item)) stepI
      (seating, (table, outer)))) = _
    rw [← SFinite.bind_unit (Laws.embed .sfin _ (interpret (m.sourceStep (inputs item)) stepI
      (seating, (table, outer)))), chosenLaw, chooses item,
      seatStep_bind chooserI item assignment outer after (Hom.comp after (Hom.comp
        (interpret (seated item) (seated_interpretable item))
        (Space.pair (Hom.identity _) (Hom.constant _ _ (assignment, outer))))) fun _ => rfl]
    refine (scale_bind_kernel _ _ chosen (Hom.comp (SFinite.scale _) (Space.pair (Hom.constant _ _ _) chosen))
      fun _ => rfl).trans (SFinite.bind_congr rfl fun choice => ?_)
    change SFinite.scale _ (_, chosen choice) =
      after (interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)))
    have slots := seatAt_apply (current := .product .nat .unit :: Assignment n :: context) (by parts) (by parts)
      item (seated_interpretable item) (choice, (assignment, outer))
    rw [chosenSpec, SFinite.bind_unit, scores, SFinite.scale_scale, afterSpec, listed,
      Measure.Pi.massProduct_append, List.map_append]
    have kept : ∀ other ∈ (List.finRange n).take count,
        interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)) (other, ()) =
          assignment (other, ()) := fun other member => by
      rw [slots, ite_eq_right fun same => Nat.lt_irrefl count (by
        have earlier := lt_of_mem_take member
        rwa [show other = item from congrArg Prod.fst same] at earlier)]
      rfl
    have written : interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)) (item, ()) =
        choice.1 := by
      rw [slots, ite_eq_left rfl]
      rfl
    have weights : (Measure.Pi.massProduct ((List.finRange n).take count) fun other => Real.ENNReal.finite
        (interpret (score (inputs other)) (scoreI _) (table (interpret (seated item) (seated_interpretable item)
          (choice, (assignment, outer)) (other, ())), outer))) =
        Measure.Pi.massProduct ((List.finRange n).take count) fun other => Real.ENNReal.finite
          (interpret (score (inputs other)) (scoreI _) (table (assignment (other, ())), outer)) :=
      Measure.Pi.massProduct_congr fun other member => by rw [kept other member]
    have seats : (((List.finRange n).take count).map fun other =>
        interpret (seated item) (seated_interpretable item) (choice, (assignment, outer)) (other, ())) = seating :=
      List.map_congr_left kept
    rw [Measure.Pi.massProduct_cons, Measure.Pi.massProduct_nil, Real.ENNReal.mul_one, List.map_cons, List.map_nil,
      written, weights, seats]
    rfl

theorem observeSubst_images :
    SubstitutionInterpretable (observeSubst (n := n) (result := result) (context := context)) := fun boundVar => by
  cases boundVar with
  | head => exact keysOf_interpretable (by parts) _
  | tail => parts

include scoreI in
theorem urnTail_interpretable (observeI : Interpretable m.observe) :
    Interpretable (urnTail m score inputs) :=
  ⟨scoresUpTo_interpretable scoreI n, Interpretable.rename (phrase := Phrase.lift (Phrase.ret
    (m.observe.subst observeSubst))) (show Interpretable (Phrase.lift (Phrase.ret (m.observe.subst
      (observeSubst (n := n))))) from observeI.subst _ observeSubst_images) _⟩

/-- A ready chain's chooser at an item. -/
theorem chooseAt (ready : m.Ready ((List.finRange n).map inputs)) (item : Fin n) :
    Interpretable (m.choose (inputs item)) :=
  ready.choose _ (List.mem_map_of_mem (List.mem_finRange item))

/-- A ready chain's continuation at an item. -/
theorem nextAt (ready : m.Ready ((List.finRange n).map inputs)) (item : Fin n) :
    Interpretable (m.next (inputs item)) :=
  ready.next _ (List.mem_map_of_mem (List.mem_finRange item))

include chooserI scoreI in
theorem urnFirst_interpretable (ready : m.Ready ((List.finRange n).map inputs)) :
    Interpretable (urnFirst m chooser score inputs) :=
  ⟨urnUpTo_interpretable chooserI n, (Interpretable.mem_firstOrder .nat ready.body ready.firstOrder).rename _,
    (urnTail_interpretable scoreI ready.observe).rename _⟩

include chooserI scoreI in
/-- A chain of the Pitman–Yor form has the law of the urn first: seat every
item, then draw the table, score every item at its key, and observe. The table
moves past the urn by one exchange, once `chain_deferred` has moved every score
to the end. -/
theorem source_urnFirst (ready : m.Ready ((List.finRange n).map inputs))
    (starts : ∀ outer, Laws.embed .sfin _ (interpret m.start ready.start outer) = SFinite.pure (space (.list .nat)) [])
    (chooses : ∀ item point, Laws.embed .sfin _ (interpret (m.choose (inputs item)) (chooseAt ready item) point) =
      Laws.embed .sfin _ (interpret chooser chooserI point))
    (scores : ∀ item value choice (seating : List Nat) outer, Laws.embed .sfin _
      (interpret (m.next (inputs item)) (nextAt ready item) (value, (choice, (seating, outer)))) =
        SFinite.scale _ (Real.ENNReal.finite (interpret (score (inputs item)) (scoreI _) (value, outer)),
          SFinite.pure _ (seating ++ ([choice.1] : List Nat))))
    (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (m.source ((List.finRange n).map inputs)) (MemoChain.source_interpretable ready)
        outer) =
      Laws.embed .sfin _ (interpret (urnFirst m chooser score inputs) (urnFirst_interpretable chooserI scoreI ready)
        outer) := by
  have memI := Interpretable.mem_firstOrder .nat ready.body ready.firstOrder
  have urnI := urnUpTo_interpretable chooserI (n := n) n
  have tailI := urnTail_interpretable (m := m) (inputs := inputs) scoreI ready.observe
  have exchanged := interpret_bind_exchange (Phrase.mem .nat m.body) (urnUpTo chooser n) (urnTail m score inputs)
    memI urnI tailI
  refine Eq.trans ?_ ((congrArg (fun law => Laws.embed .sfin _ (law outer)) exchanged).trans
    (Laws.embed_transport _ _ outer))
  have restI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
      ((urnUpTo chooser n).weaken (.arrow .nat result)) (urnTail m score inputs)) := ⟨urnI.rename _, tailI⟩
  have swappedI : Interpretable (Phrase.bind (left := .prob) (right := .sfin) (Phrase.mem .nat m.body)
      (Phrase.bind (left := .sfin) (right := .sfin) ((urnUpTo chooser n).weaken (.arrow .nat result))
        (urnTail m score inputs))) := ⟨memI, restI⟩
  rw [show Laws.embed .sfin _ (interpret _ (MemoChain.source_interpretable ready) outer) = _ from
      interpret_bind_embed (left := .prob) (right := .sfin) _ _ (MemoChain.source_interpretable ready) outer,
    show Laws.embed .sfin _ (interpret _ swappedI outer) = _ from
      interpret_bind_embed (left := .prob) (right := .sfin) _ _ swappedI outer]
  refine SFinite.bind_congr rfl fun table => ?_
  have chainI := chainUpTo_interpretable (inputs := inputs) ready.start (chooseAt ready) (nextAt ready) n
  have whole : chainUpTo m inputs n = chainCode m.sourceStep ((List.finRange n).map inputs) (m.start.weaken _) := by
    unfold chainUpTo
    rw [List.take_of_length_le (by rw [List.length_finRange]; exact Nat.le_refl n)]
  have observeI : Interpretable (Phrase.ret m.observe) := ready.observe
  have wholeI : Interpretable (chainCode m.sourceStep ((List.finRange n).map inputs) (m.start.weaken _)) :=
    whole ▸ chainI
  have innerI : Interpretable (Phrase.bind (left := .sfin) (right := .prob)
      (chainCode m.sourceStep ((List.finRange n).map inputs) (m.start.weaken _)) (.ret m.observe)) :=
    And.intro wholeI observeI
  change Laws.embed .sfin _ (interpret _ innerI (table, outer)) = Laws.embed .sfin _ (interpret _ restI (table, outer))
  rw [show Laws.embed .sfin _ (interpret _ innerI (table, outer)) = _ from
    interpret_bind_embed (left := .sfin) (right := .prob) _ _ innerI (table, outer)]
  obtain ⟨kernel, spec, law⟩ := deferred_law (inputs := inputs) chooserI scoreI n table outer
  rw [← congrArg (fun law => Laws.embed .sfin _ (law (table, outer))) (interpret_eq_of whole chainI wholeI),
    chain_deferred chooserI scoreI ready.start (chooseAt ready) (nextAt ready) starts chooses scores table outer n
      (Nat.le_refl n), law, SFinite.bind_assoc,
    show Laws.embed .sfin _ (interpret _ restI (table, outer)) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ restI (table, outer)]
  refine SFinite.bind_congr (congrArg (Laws.embed .sfin _) (interpret_rename_at _ urnI
    (Renaming.weaken (.arrow .nat result)) (urnI.rename _) (table, outer) outer fun _ => rfl)).symm
    fun assignment => ?_
  change SFinite.bind (kernel assignment) _ = Laws.embed .sfin _ (interpret (urnTail m score inputs) tailI
    (assignment, (table, outer)))
  have liftI : Interpretable (Phrase.lift (Phrase.ret (m.observe.subst (observeSubst (n := n))))) :=
    ready.observe.subst _ observeSubst_images
  rw [spec, ← SFinite.scale_bind, show Laws.embed .sfin _ (interpret (urnTail m score inputs) tailI
      (assignment, (table, outer))) = _ from interpret_score_bind _ _ tailI _, scoresUpTo_apply scoreI,
    show interpret ((Phrase.lift (Phrase.ret (m.observe.subst (observeSubst (n := n))))).weaken .unit) tailI.2
        ((), (assignment, (table, outer))) = interpret _ liftI (assignment, (table, outer)) from
      interpret_rename_at _ liftI _ _ _ _ (fun _ => rfl), interpret_lift_ret]
  refine congrArg (fun law => SFinite.scale _ (_, law)) ((SFinite.pure_bind _ _).trans ?_)
  change Laws.embed .prob _ (interpret (Phrase.ret m.observe) observeI (_, (table, outer))) = _
  rw [interpret_ret_apply, Laws.embed_unit]
  exact congrArg (SFinite.pure _) (interpret_subst_at m.observe ready.observe _ observeSubst_images _ _ _
    fun boundVar => by
      cases boundVar with
      | head => exact keysOf_apply (by parts) _ _ _
      | tail => rfl).symm

end Deferral

end RePPL.Examples.CollapsedFilter
