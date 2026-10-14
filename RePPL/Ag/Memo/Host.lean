import RePPL.Ag.Memo.Separate
import RePPL.Ch.HigherOrder.MemoChain
import Trust.Claim

set_option autoImplicit false

/-! # A fold source over host values as its memo chain

`foldSource_host` reads a fold source over a list of host values as the source
of a memo chain (`MemoChain.source`). The chain and the fold's pieces must agree
as programs. The chain's choice at each value is the fold's choice, and its next
step is the fold's score and update (`hostItem`) with the value in place of the
element (`elementAt`).

The step's law is proved from those two equations. The choice agrees by the
first. By the second, the score and update read the same past the table at the
value as with the value in place (`pastTable_elementAt`). Each fold step is then
the chain's source step (`foldStep_sourceStep`), and the fold is the chain
(`foldSource_ofList`). Every program here is a variable, so nothing unfolds a
denotation.
-/

namespace RePPL.Ag.Memo

open Problib Problib.QuasiBorel
open RePPL.Ch RePPL.Ch.HigherOrder

variable {context : Ctx} {input : Type} {aux choice result element state observed : Ty}

/-- The step's continuation before the table is bound: score the weight, then
return the update. -/
abbrev hostItem (weight : Val (result :: choice :: element :: state :: context) .nnreal)
    (update : Val (.unit :: result :: choice :: element :: state :: context) state) :
    Code (result :: choice :: element :: state :: context) .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score weight) (.lift (.ret update))

/-- Past the table, beneath the read value, the choice, the element and the
state. -/
abbrev pastTable : Renaming (result :: choice :: element :: state :: context)
    (result :: choice :: element :: state :: .arrow .nat result :: context) :=
  Renaming.lift (Renaming.lift (Renaming.lift (Renaming.lift (Renaming.weaken _))))

/-- The fold step whose choice is `hostChoose`, read at the table, and whose
score and update are written before the table is bound. -/
abbrev hostStep (hostChoose : Code (state :: context) .sfin (.product .nat aux))
    (weight : Val (result :: .product .nat aux :: element :: state :: context) .nnreal)
    (update : Val (.unit :: result :: .product .nat aux :: element :: state :: context) state) :
    Code (element :: state :: .arrow .nat result :: context) .sfin state :=
  foldStep ((hostChoose.rename (Renaming.lift (Renaming.weaken _))).weaken element)
    (.app (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head)))
    (weight.rename pastTable) (update.rename (Renaming.lift pastTable))

/-- A host value in place of the step's element. -/
def elementAt (y : Val context element) :
    Ch.Substitution (result :: choice :: element :: state :: context)
      (result :: choice :: state :: context) :=
  MemoChain.consSubst (.var .head) (MemoChain.consSubst (.var (.tail .head))
    (MemoChain.consSubst (y.rename fun boundVar => .tail (.tail (.tail boundVar)))
      fun boundVar => .var (.tail (.tail boundVar))))

theorem elementAt_interpretable {y : Val context element} (yI : Interpretable y) :
    SubstitutionInterpretable (elementAt (result := result) (choice := choice) (state := state) y)
  | _, .head => trivial
  | _, .tail .head => trivial
  | _, .tail (.tail .head) => yI.rename _
  | _, .tail (.tail (.tail _)) => trivial

private theorem interpret_eq_of {judgment : Judgment} {first second : Phrase context judgment}
    (same : first = second) (firstI : Interpretable first) (secondI : Interpretable second)
    (point : (environment context).Carrier) :
    interpret first firstI point = interpret second secondI point := by
  subst same
  rfl

/-- A score and update written before the table is bound read the same past the
table, at a host value, as with the value in place of the element. -/
theorem pastTable_elementAt (weight : Val (result :: choice :: element :: state :: context) .nnreal)
    (update : Val (.unit :: result :: choice :: element :: state :: context) state)
    (weightI : Interpretable weight) (updateI : Interpretable update) (y : Val context element)
    (yI : Interpretable y) (pastI : Interpretable (hostItem (weight.rename pastTable)
      (update.rename (Renaming.lift pastTable))))
    (placedI : Interpretable ((hostItem weight update).subst (elementAt y)))
    (tab : (space (.arrow .nat result)).Carrier) (input : (environment context).Carrier)
    (value : (space result).Carrier) (choiceValue : (space choice).Carrier)
    (current : (space state).Carrier) :
    interpret (hostItem (weight.rename pastTable) (update.rename (Renaming.lift pastTable))) pastI
        (value, choiceValue, interpret (y.weaken (.arrow .nat result)) (yI.rename _) (tab, input),
          current, tab, input) =
      interpret ((hostItem weight update).subst (elementAt y)) placedI
        (value, choiceValue, current, input) := by
  have point : interpret (y.weaken (.arrow .nat result)) (yI.rename _) (tab, input) =
      interpret y yI input :=
    interpret_rename_at y yI _ _ _ input fun _ => rfl
  refine (interpret_rename_at (hostItem weight update) ⟨weightI, updateI⟩ pastTable pastI _
      (value, choiceValue, interpret y yI input, current, input) fun boundVar => ?_).trans
    (interpret_subst_at (hostItem weight update) ⟨weightI, updateI⟩ (elementAt y)
      (elementAt_interpretable yI) placedI _ _ fun boundVar => ?_).symm
  · cases boundVar with
    | head => rfl
    | tail rest => cases rest with
      | head => rfl
      | tail rest => cases rest with
        | head => exact point
        | tail rest => cases rest with
          | head => rfl
          | tail _ => rfl
  · cases boundVar with
    | head => rfl
    | tail rest => cases rest with
      | head => rfl
      | tail rest => cases rest with
        | head => exact interpret_rename_at y yI _ _ _ input fun _ => rfl
        | tail _ => rfl

/-- A fold step whose choice is a memo chain's, and whose score and update agree
with the chain's next step, is the chain's source step. -/
theorem foldStep_sourceStep (m : MemoChain context input aux result state observed) (y : input)
    (hostChoose : Code (state :: context) .sfin (.product .nat aux))
    (chooseIs : m.choose y = hostChoose)
    (weight : Val (result :: .product .nat aux :: element :: state :: .arrow .nat result :: context)
      .nnreal)
    (update : Val (.unit :: result :: .product .nat aux :: element :: state ::
      .arrow .nat result :: context) state)
    (chooseI : Interpretable hostChoose) (nextI : Interpretable (m.next y))
    (weightI : Interpretable weight) (updateI : Interpretable update)
    (point : (space element).Carrier) (tab : (space (.arrow .nat result)).Carrier)
    (input : (environment context).Carrier)
    (nextEq : ∀ value choiceValue current,
      interpret (hostItem weight update) ⟨weightI, updateI⟩
          (value, choiceValue, point, current, tab, input) =
        interpret (m.next y) nextI (value, choiceValue, current, input))
    (current : (space state).Carrier)
    (stepI : Interpretable (foldStep ((hostChoose.rename (Renaming.lift (Renaming.weaken _))).weaken
      element) (.app (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head))) weight update))
    (sourceI : Interpretable (m.sourceStep y)) :
    interpret (foldStep ((hostChoose.rename (Renaming.lift (Renaming.weaken _))).weaken element)
        (.app (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head))) weight update) stepI
        (point, current, tab, input) =
      interpret (m.sourceStep y) sourceI (current, tab, input) := by
  subst chooseIs
  refine (interpret_bind_sfin_apply _ _ _ _).trans
    ((SFinite.bind_congr (interpret_rename_at _ (chooseI.rename _) (Renaming.weaken element) _ _ _
      fun _ => rfl) fun choiceValue => ?_).trans (interpret_bind_sfin_apply _ _ _ _).symm)
  refine (interpret_bind_embed (left := .prob) (right := .sfin)
    (.ret (.app (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var .head))))
    (hostItem weight update) ⟨⟨trivial, trivial⟩, weightI, updateI⟩ _).trans
    (Eq.trans ?_ (interpret_bind_embed (left := .prob) (right := .sfin) _ _
      (m.sourceRead_interpretable nextI) _).symm)
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind, interpret_ret_apply, Laws.embed_unit,
    SFinite.pure_bind]
  exact (nextEq _ _ _).trans (interpret_rename_at _ nextI _ (nextI.rename _) _ _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail rest => cases rest with
      | head => rfl
      | tail rest => cases rest with
        | head => rfl
        | tail _ => rfl).symm

/-- A fold source over host values is its memo chain's source, when each fold
step at a host value is the chain's source step there. -/
theorem foldSource_ofList (m : MemoChain context input aux result state observed)
    (step : Code (element :: state :: .arrow .nat result :: context) .sfin state)
    (value : input → Val context element) (ys : List input)
    (startI : Interpretable (m.start.weaken (.arrow .nat result))) (stepI : Interpretable step)
    (valuesI : ∀ y ∈ ys.map fun y => (value y).weaken (.arrow .nat result), Interpretable y)
    (stepsI : ∀ y ∈ ys, Interpretable (m.sourceStep y))
    (stepEq : ∀ (tab : (space (.arrow .nat result)).Carrier) (input : (environment context).Carrier) y
      (member : y ∈ ys) current,
      interpret step stepI (interpret ((value y).weaken (.arrow .nat result))
          (valuesI _ (List.mem_map_of_mem member)) (tab, input), current, tab, input) =
        interpret (m.sourceStep y) (stepsI y member) (current, tab, input))
    (sourceI : Interpretable (foldSource (.mem .nat m.body) (m.start.weaken (.arrow .nat result)) step
      (Fold.ofList (ys.map fun y => (value y).weaken (.arrow .nat result))) m.observe))
    (hostI : Interpretable (m.source ys)) (input : (environment context).Carrier) :
    interpret (foldSource (.mem .nat m.body) (m.start.weaken (.arrow .nat result)) step
        (Fold.ofList (ys.map fun y => (value y).weaken (.arrow .nat result))) m.observe) sourceI input =
      interpret (m.source ys) hostI input := by
  refine (interpret_bind_embed (left := .prob) (right := .sfin) _ _ sourceI input).trans
    ((SFinite.bind_congr rfl fun tab => ?_).trans
      (interpret_bind_embed (left := .prob) (right := .sfin) _ _ hostI input).symm)
  refine (interpret_bind_embed (left := .sfin) (right := .prob) _ _ sourceI.2 (tab, input)).trans
    (Eq.trans ?_ (interpret_bind_embed (left := .sfin) (right := .prob) _ _ hostI.2 _).symm)
  exact SFinite.bind_congr
    (interpret_foldM_ofList _ step (fun y => (value y).weaken (.arrow .nat result)) m.sourceStep ys
      startI stepI valuesI stepsI (tab, input) (stepEq tab input) sourceI.2.1 hostI.2.1) fun _ => rfl

/-- The host rule. A fold source over host values is its memo chain's source,
when the chain's choice at each value is the fold's choice and its next step is
the fold's score and update with the value in place of the element. Both
agreements are equations between programs. The rest is interpretability. -/
@[trust_claim] theorem foldSource_host (m : MemoChain context input aux result state observed)
    (hostChoose : Code (state :: context) .sfin (.product .nat aux))
    (weight : Val (result :: .product .nat aux :: element :: state :: context) .nnreal)
    (update : Val (.unit :: result :: .product .nat aux :: element :: state :: context) state)
    (value : input → Val context element) (ys : List input)
    (chooseIs : ∀ y ∈ ys, m.choose y = hostChoose)
    (nextIs : ∀ y ∈ ys, m.next y = (hostItem weight update).subst (elementAt (value y)))
    (startI : Interpretable m.start) (chooseI : Interpretable hostChoose)
    (weightI : Interpretable weight) (updateI : Interpretable update)
    (valueI : ∀ y ∈ ys, Interpretable (value y))
    (sourceI : Interpretable (foldSource (.mem .nat m.body) (m.start.weaken (.arrow .nat result))
      (hostStep hostChoose weight update)
      (Fold.ofList (ys.map fun y => (value y).weaken (.arrow .nat result))) m.observe))
    (hostI : Interpretable (m.source ys)) (input : (environment context).Carrier) :
    interpret (foldSource (.mem .nat m.body) (m.start.weaken (.arrow .nat result))
        (hostStep hostChoose weight update)
        (Fold.ofList (ys.map fun y => (value y).weaken (.arrow .nat result))) m.observe) sourceI input =
      interpret (m.source ys) hostI input := by
  have placedI : ∀ y ∈ ys, Interpretable ((hostItem weight update).subst (elementAt (value y))) :=
    fun y member => (show Interpretable (hostItem weight update) from ⟨weightI, updateI⟩).subst _
      (elementAt_interpretable (valueI y member))
  have nextI : ∀ y ∈ ys, Interpretable (m.next y) := fun y member =>
    nextIs y member ▸ placedI y member
  have pastI : Interpretable (hostItem (weight.rename pastTable)
      (update.rename (Renaming.lift pastTable))) := ⟨weightI.rename _, updateI.rename _⟩
  have valuesI : ∀ y ∈ ys.map fun y => (value y).weaken (.arrow .nat result), Interpretable y :=
    fun y member => by
      obtain ⟨z, zMember, rfl⟩ := List.mem_map.mp member
      exact (valueI z zMember).rename _
  have stepsI : ∀ y ∈ ys, Interpretable (m.sourceStep y) := fun y member =>
    m.sourceStep_interpretable (chooseIs y member ▸ chooseI) (nextI y member)
  have stepI : Interpretable (hostStep hostChoose weight update) :=
    foldStep_interpretable ((chooseI.rename _).rename _) (by exact ⟨trivial, trivial⟩)
      (weightI.rename _) (updateI.rename _)
  exact foldSource_ofList m (hostStep hostChoose weight update) value ys (startI.rename _) stepI
    valuesI stepsI
    (fun tab input y member current => foldStep_sourceStep m y hostChoose (chooseIs y member)
      _ _ chooseI (nextI y member) (weightI.rename _) (updateI.rename _) _ tab input
      (fun value choiceValue current =>
        (pastTable_elementAt weight update weightI updateI _ (valueI y member) pastI
          (placedI y member) tab input value choiceValue current).trans
        (interpret_eq_of (nextIs y member).symm _ _ _))
      current _ (stepsI y member))
    sourceI hostI input

end RePPL.Ag.Memo
