import RePPL.Ag.Memo.Plan
import RePPL.Ag.Memo.ReadView
import Trust.Claim

/-! # A step's read list

`singleRead?` reads a step that reads its table once. A step may read the
table at several keys, or at one key twice. `readList?` reads the step's
weight, with the step's read in place, as its read view: the keys of its reads
in order with repeats kept, and the likelihood at the values read there. A
read whose value the weight drops is gone from the weight with the read in
place, so it is dropped.

A weight that folds over a list of keys, reading the table only at the fold's
key, is one atom whose read list is that runtime list. `foldRead?` reads it.

`perKey?` passes a view whose atom reads one key to the per-key product, and
refuses any other with its coupled atom: the keys it reads and the likelihood
that couples them.
-/

set_option autoImplicit false

namespace RePPL.Ag.Memo

open Ch Ch.HigherOrder

/-! ### Entries of a list -/

section Entries

variable {current : Ctx} {ty : Ty}

/-- The list past its head. The empty list stays empty. -/
def listTail (list : Val current (.list ty)) : Val current (.list ty) :=
  .valueSumCases (.listView list) .listNil (.projectSecond (.var .head))

/-- The entry at a position, and the fallback past the end. -/
def listAt (fallback : Canonical ty) : Nat → Val current (.list ty) → Val current ty
  | 0, list => .valueSumCases (.listView list) (fallback.inContext _) (.projectFirst (.var .head))
  | position + 1, list => listAt fallback position (listTail list)

/-- Keys at the positions below a count, as a list value. -/
def keysOf : (count : Nat) → (Fin count → Val current ty) → Val current (.list ty)
  | 0, _ => .listNil
  | count + 1, keys => .listCons (keys 0) (keysOf count fun position => keys position.succ)

theorem listTail_interpretable {list : Val current (.list ty)} (listI : Interpretable list) :
    Interpretable (listTail list) :=
  And.intro listI (And.intro trivial trivial)

theorem listAt_interpretable (fallback : Canonical ty) :
    (position : Nat) → {list : Val current (.list ty)} → Interpretable list →
      Interpretable (listAt fallback position list)
  | 0, _, listI => And.intro listI (And.intro (fallback.interpretable.rename _) trivial)
  | position + 1, _, listI => listAt_interpretable fallback position (listTail_interpretable listI)

theorem keysOf_interpretable : (count : Nat) → {keys : Fin count → Val current ty} →
    (∀ position, Interpretable (keys position)) → Interpretable (keysOf count keys)
  | 0, _, _ => trivial
  | count + 1, _, keysI => And.intro (keysI 0) (keysOf_interpretable count fun position => keysI position.succ)

/-- A case on a list's view reads the branch of the list's shape. -/
theorem interpret_listCases {result : Ty} (list : Val current (.list ty)) (empty : Val (.unit :: current) result)
    (nonempty : Val (.product ty (.list ty) :: current) result)
    (interpretable : Interpretable (Phrase.valueSumCases (.listView list) empty nonempty))
    (listI : Interpretable list) (emptyI : Interpretable empty) (nonemptyI : Interpretable nonempty)
    (input : (environment current).Carrier) :
    interpret (.valueSumCases (.listView list) empty nonempty) interpretable input =
      match interpret list listI input with
      | [] => interpret empty emptyI ((), input)
      | head :: rest => interpret nonempty nonemptyI ((head, rest), input) := by
  change sumCases (interpret (.listView list) interpretable.1) (interpret empty interpretable.2.1)
    (interpret nonempty interpretable.2.2) input = _
  rw [sumCases_apply, interpret_listView]
  have same : interpret list interpretable.1 input = interpret list listI input := rfl
  rw [same]
  cases interpret list listI input <;> rfl

theorem interpret_listTail {list : Val current (.list ty)} (listI : Interpretable list)
    (input : (environment current).Carrier) :
    interpret (listTail list) (listTail_interpretable listI) input = (interpret list listI input).tail := by
  refine (interpret_listCases (result := .list ty) list .listNil (.projectSecond (.var .head))
    (listTail_interpretable listI) listI trivial trivial input).trans ?_
  cases interpret list listI input <;> rfl

/-- A closed value reads the same beneath every context. -/
theorem interpret_inContext (fallback : Canonical ty) (input : (environment current).Carrier) :
    interpret (fallback.inContext current) (fallback.interpretable.rename _) input =
      interpret fallback.value fallback.interpretable () :=
  interpret_rename_at fallback.value fallback.interpretable _ _ input () fun boundVar => nomatch boundVar

/-- The entry at a position of the list, or the fallback past its end. -/
theorem interpret_listAt (fallback : Canonical ty) (input : (environment current).Carrier) :
    (position : Nat) → {list : Val current (.list ty)} → (listI : Interpretable list) →
      interpret (listAt fallback position list) (listAt_interpretable fallback position listI) input =
        (interpret list listI input).getD position (interpret fallback.value fallback.interpretable ())
  | 0, list, listI => by
      refine (interpret_listCases (result := ty) list (fallback.inContext _) (.projectFirst (.var .head))
        (listAt_interpretable fallback 0 listI) listI (fallback.interpretable.rename _) trivial input).trans ?_
      cases interpret list listI input with
      | nil => exact interpret_inContext (current := .unit :: current) fallback ((), input)
      | cons => rfl
  | position + 1, list, listI => by
      refine (interpret_listAt fallback input position (listTail_interpretable listI)).trans ?_
      rw [interpret_listTail listI]
      cases interpret list listI input <;> simp

theorem interpret_keysOf (input : (environment current).Carrier) :
    (count : Nat) → {keys : Fin count → Val current ty} → (keysI : ∀ position, Interpretable (keys position)) →
      interpret (keysOf count keys) (keysOf_interpretable count keysI) input =
        List.ofFn fun position => interpret (keys position) (keysI position) input
  | 0, _, _ => rfl
  | count + 1, keys, keysI => by
      rw [List.ofFn_succ]
      exact congrArg (interpret (keys 0) (keysI 0) input :: ·)
        (interpret_keysOf input count fun position => keysI position.succ)

theorem getD_ofFn {α : Type} {count : Nat} (values : Fin count → α) (fallback : α) (position : Fin count) :
    (List.ofFn values).getD position.1 fallback = values position := by
  simp [List.getD_eq_getElem?_getD, position.2]

end Entries

/-! ### The read sites at a point -/

section Sites

variable {result : Ty} {outer target : Ctx}

/-- The point above the enclosing context that gives each site its value. -/
def sitesPoint : (count : Nat) → (Fin count → (space result).Carrier) → (environment outer).Carrier →
    (environment (Sites count result outer)).Carrier
  | 0, _, outerPoint => outerPoint
  | count + 1, values, outerPoint => (values 0, sitesPoint count (fun position => values position.succ) outerPoint)

theorem sitesSubst_interpretable : (count : Nat) → (images : Fin count → Val target result) →
    (∀ position, Interpretable (images position)) → (rest : Ch.Substitution outer target) →
    SubstitutionInterpretable rest → SubstitutionInterpretable (sitesSubst count images rest)
  | 0, _, _, _, restI => fun boundVar => restI boundVar
  | count + 1, images, imagesI, rest, restI => fun boundVar => match boundVar with
    | .head => imagesI 0
    | .tail boundVar => sitesSubst_interpretable count (fun position => images position.succ)
        (fun position => imagesI position.succ) rest restI boundVar

/-- A substitution of the sites agrees with the point that gives each site its
image's value. -/
theorem sitesSubst_agree {point : (environment target).Carrier} {outerPoint : (environment outer).Carrier}
    (rest : Ch.Substitution outer target) (restI : SubstitutionInterpretable rest)
    (outerAt : ∀ {ty : Ty} (boundVar : Var outer ty),
      interpret (rest boundVar) (restI boundVar) point = lookup boundVar outerPoint) :
    (count : Nat) → (images : Fin count → Val target result) → (imagesI : ∀ position, Interpretable (images position)) →
    (values : Fin count → (space result).Carrier) →
    (∀ position, interpret (images position) (imagesI position) point = values position) →
    ∀ {ty : Ty} (boundVar : Var (Sites count result outer) ty),
      interpret (sitesSubst count images rest boundVar) (sitesSubst_interpretable count images imagesI rest restI boundVar)
          point =
        lookup boundVar (sitesPoint count values outerPoint)
  | 0, _, _, _, _ => fun boundVar => outerAt boundVar
  | count + 1, images, imagesI, values, siteAt => fun boundVar => match boundVar with
    | .head => siteAt 0
    | .tail boundVar => sitesSubst_agree rest restI outerAt count (fun position => images position.succ)
        (fun position => imagesI position.succ) (fun position => values position.succ)
        (fun position => siteAt position.succ) boundVar

end Sites

variable {context : Ctx} {element state choice key value : Ty}

theorem interpret_of_eq {current : Ctx} {judgment : Judgment} {first second : Phrase current judgment}
    (same : first = second) (firstI : Interpretable first) (secondI : Interpretable second)
    (input : (environment current).Carrier) :
    interpret first firstI input = interpret second secondI input := by
  subst same
  rfl

/-- The read plan of a weight in `ret`, through the plan's abstracted weight. -/
theorem plan_subst {outer : Ctx} {ty : Ty} {weight : Val (.arrow key value :: outer) ty}
    {plan : ReadPlan outer key value .prob ty}
    (planned : readPlan? (.ret weight : Code _ .prob ty) = some plan)
    {abstracted : Val (Sites (plan.count + 1) value outer) ty} (shape : plan.abstracted = .ret abstracted) :
    abstracted.subst plan.readSubst = weight := by
  have substituted := readPlan_subst planned
  rw [shape] at substituted
  injection substituted

theorem readSubst_interpretable {outer : Ctx} {grade : Grade} {ty : Ty} {plan : ReadPlan outer key value grade ty}
    (keysI : ∀ position, Interpretable (plan.keys position)) : SubstitutionInterpretable plan.readSubst :=
  by
    unfold ReadPlan.readSubst
    refine sitesSubst_interpretable _ _ ?_ _ ?_
    · intro position
      exact And.intro trivial ((keysI position).rename _)
    · intro _ _
      trivial

/-- An abstracted weight at the table's values at its sites' keys. -/
theorem interpret_readSubst {outer : Ctx} {ty : Ty} {plan : ReadPlan outer key value .prob ty}
    (keysI : ∀ position, Interpretable (plan.keys position))
    {abstracted : Val (Sites (plan.count + 1) value outer) ty} (abstractedI : Interpretable abstracted)
    (substitutedI : Interpretable (abstracted.subst plan.readSubst))
    (tab : (space (.arrow key value)).Carrier) (input : (environment outer).Carrier) :
    interpret (abstracted.subst plan.readSubst) substitutedI (tab, input) =
      interpret abstracted abstractedI (sitesPoint (plan.count + 1)
        (fun position => tab (interpret (plan.keys position) (keysI position) input)) input) :=
  interpret_subst_at abstracted abstractedI plan.readSubst (readSubst_interpretable keysI) substitutedI _ _
    (sitesSubst_agree (result := value) (outer := outer) (target := .arrow key value :: outer)
      (point := (tab, input)) (outerPoint := input) (fun {_} boundVar => .var (.tail boundVar))
      (fun _ => trivial) (fun _ => rfl) (plan.count + 1)
      (fun position => .app (.var .head) ((plan.keys position).weaken (.arrow key value)))
      (fun position => And.intro trivial ((keysI position).rename _))
      (fun position => tab (interpret (plan.keys position) (keysI position) input))
      fun position => congrArg tab (interpret_rename_at (plan.keys position) (keysI position)
        (Renaming.weaken _) ((keysI position).rename _) (tab, input) input fun _ => rfl))

theorem belowAgree (choiceValue : (space choice).Carrier) (elementValue : (space element).Carrier)
    (stateValue : (space state).Carrier) (tab : (space (.arrow key value)).Carrier)
    (input : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (choice :: element :: state :: context) ty),
      lookup (StepReads.keysBelow (key := key) (value := value) boundVar)
          (choiceValue, elementValue, stateValue, tab, input) =
        lookup boundVar (choiceValue, elementValue, stateValue, input)
  | _, .head => rfl
  | _, .tail .head => rfl
  | _, .tail (.tail .head) => rfl
  | _, .tail (.tail (.tail _)) => rfl

/-! ### Reads at keys of the step -/

/-- The step's choice, element and state, with the table above them. -/
def tableFirst :
    Renaming (choice :: element :: state :: .arrow key value :: context)
      (.arrow key value :: choice :: element :: state :: context) :=
  fun {_} boundVar => match boundVar with
    | .head => .tail .head
    | .tail rest => match rest with
      | .head => .tail (.tail .head)
      | .tail rest => match rest with
        | .head => .tail (.tail (.tail .head))
        | .tail rest => match rest with
          | .head => .head
          | .tail boundVar => .tail (.tail (.tail (.tail boundVar)))

theorem tableFirst_lookup (choiceValue : (space choice).Carrier) (elementValue : (space element).Carrier)
    (stateValue : (space state).Carrier) (tab : (space (.arrow key value)).Carrier)
    (input : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (choice :: element :: state :: .arrow key value :: context) ty),
      lookup (tableFirst boundVar) (tab, choiceValue, elementValue, stateValue, input) =
        lookup boundVar (choiceValue, elementValue, stateValue, tab, input)
  | _, .head => rfl
  | _, .tail .head => rfl
  | _, .tail (.tail .head) => rfl
  | _, .tail (.tail (.tail .head)) => rfl
  | _, .tail (.tail (.tail (.tail _))) => rfl

/-- A step's reads at keys of its choice, element and state: the key of each
site, and the weight with each read replaced by its site's variable. -/
structure ReadList (context : Ctx) (element state choice key value : Ty) where
  count : Nat
  keys : Fin count → Val (choice :: element :: state :: context) key
  abstracted : Val (Sites count value (choice :: element :: state :: context)) .nnreal
  fallback : Canonical value

namespace ReadList

variable (list : ReadList context element state choice key value)

/-- The likelihood's images: each site reads the entry of the value list at its
position. -/
abbrev entryImages : Fin list.count → Val (.list value :: choice :: element :: state :: context) value :=
  fun position => listAt list.fallback position.1 (.var .head)

/-- Each site reads the entry of the value list at its position. -/
def entries :
    Ch.Substitution (Sites list.count value (choice :: element :: state :: context))
      (.list value :: choice :: element :: state :: context) :=
  sitesSubst list.count list.entryImages fun boundVar => .var (.tail boundVar)

/-- The step's reads: the sites' keys in order, and the abstracted weight at
the values read. -/
def reads : StepReads context element state choice key value where
  keys := keysOf list.count list.keys
  likelihood := list.abstracted.subst list.entries

/-- The parts of a read list are interpretable. -/
structure Ready : Prop where
  keys : ∀ position, Interpretable (list.keys position)
  abstracted : Interpretable list.abstracted

variable {list}

theorem entries_interpretable : SubstitutionInterpretable list.entries :=
  sitesSubst_interpretable list.count list.entryImages
    (fun position => listAt_interpretable list.fallback position.1 trivial) (fun {_} boundVar => .var (.tail boundVar))
    fun _ => trivial

theorem Ready.reads (ready : list.Ready) : list.reads.Ready :=
  ⟨keysOf_interpretable list.count ready.keys, ready.abstracted.subst _ entries_interpretable⟩

/-- The abstracted weight at the entries of the values read. -/
theorem interpret_entries (abstractedI : Interpretable list.abstracted)
    (substitutedI : Interpretable (list.abstracted.subst list.entries))
    (values : Fin list.count → (space value).Carrier)
    (outer : (environment (choice :: element :: state :: context)).Carrier) :
    interpret (list.abstracted.subst list.entries) substitutedI (List.ofFn values, outer) =
      interpret list.abstracted abstractedI (sitesPoint list.count values outer) :=
  interpret_subst_at list.abstracted abstractedI list.entries entries_interpretable substitutedI _ _
    (sitesSubst_agree (result := value) (outer := choice :: element :: state :: context)
      (target := .list value :: choice :: element :: state :: context)
      (point := (List.ofFn values, outer)) (outerPoint := outer)
      (fun {_} boundVar => .var (.tail boundVar)) (fun _ => trivial) (fun _ => rfl) list.count list.entryImages
      (fun position => listAt_interpretable list.fallback position.1 trivial) values fun position =>
      (interpret_listAt (current := .list value :: choice :: element :: state :: context) list.fallback
        (List.ofFn values, outer) position.1
        (list := (Phrase.var Var.head : Val (.list value :: choice :: element :: state :: context) (.list value)))
        trivial).trans (getD_ofFn values _ position))

end ReadList

@[trust_claim] def fallbackRefusal : String :=
  "read list: the table's value type has no closed value for an entry past the end of the values read"

@[trust_claim] def readsRefusal : String :=
  "read list: the weight uses the table other than by reads at keys of the step"

/-- Read a step's weight, with its read in place, as its read list, or refuse
at a use of the table that is not a read at a key of the step. -/
def readList? (weight : Val (choice :: element :: state :: .arrow key value :: context) .nnreal) :
    Except String (ReadList context element state choice key value) :=
  match Canonical.synthesize? value with
  | none => .error fallbackRefusal
  | some fallback =>
      match Finite.renameOption weight keyDrop with
      | some below => .ok ⟨0, Fin.elim0, below, fallback⟩
      | none =>
          match readPlan? (.ret (weight.rename tableFirst) : Code _ .prob .nnreal) with
          | none => .error readsRefusal
          | some plan =>
              match plan.abstracted with
              | .ret abstracted => .ok ⟨plan.count + 1, plan.keys, abstracted, fallback⟩
              | _ => .error readsRefusal

variable {weight : Val (choice :: element :: state :: .arrow key value :: context) .nnreal}

/-- An accepted weight is its read list's weight, at every point. -/
@[trust_claim] theorem readList_agree {list : ReadList context element state choice key value}
    (viewed : readList? weight = .ok list) (ready : list.Ready) (weightI : Interpretable weight)
    (point : (environment (choice :: element :: state :: .arrow key value :: context)).Carrier) :
    interpret weight weightI point = interpret list.reads.weight ready.reads.weight point := by
  obtain ⟨choiceValue, elementValue, stateValue, tab, input⟩ := point
  refine Eq.trans ?_ (StepReads.interpret_weight ready.reads tab input (elementValue, stateValue, choiceValue)).symm
  unfold StepReads.stepWeight
  obtain ⟨keysI, abstractedI⟩ := ready
  unfold readList? at viewed
  split at viewed
  · cases viewed
  rename_i fallback _
  split at viewed
  · -- No read: the weight does not mention the table.
    rename_i below dropped
    cases viewed
    have renamed := Finite.rename_of_renameOption weight _ _ keyDrop_inverse dropped
    subst renamed
    exact (interpret_rename_at below abstractedI StepReads.keysBelow weightI _ _
      (belowAgree choiceValue elementValue stateValue tab input)).trans
      (ReadList.interpret_entries (list := ⟨0, Fin.elim0, below, fallback⟩) abstractedI _ Fin.elim0 _).symm
  split at viewed
  · cases viewed
  rename_i plan planned
  split at viewed
  · rename_i abstracted shape
    cases viewed
    have substituted := plan_subst planned shape
    refine (interpret_rename_at weight weightI tableFirst (weightI.rename _) _ _
      (tableFirst_lookup choiceValue elementValue stateValue tab input)).symm.trans ?_
    refine (interpret_of_eq substituted.symm (weightI.rename _)
      (abstractedI.subst _ (readSubst_interpretable keysI)) _).trans ?_
    refine (interpret_readSubst keysI abstractedI _ tab _).trans ?_
    have keysAt := interpret_keysOf (current := choice :: element :: state :: context)
      (choiceValue, elementValue, stateValue, input) (plan.count + 1) keysI
    refine Eq.trans ?_ (congrArg (fun keys => interpret (abstracted.subst
        (ReadList.entries ⟨plan.count + 1, plan.keys, abstracted, fallback⟩))
      (abstractedI.subst _ ReadList.entries_interpretable)
      (keys.map tab, choiceValue, elementValue, stateValue, input)) keysAt).symm
    rw [List.map_ofFn]
    exact (ReadList.interpret_entries (list := ⟨plan.count + 1, plan.keys, abstracted, fallback⟩) abstractedI _
      _ _).symm
  · cases viewed

/-! ### A fold over a list of keys -/

/-- A step that folds over a list of keys and reads the table only at the
fold's key: the keys, the fold's start, and its step with each read replaced
by a site's variable and the fold's key dropped. -/
structure FoldRead (context : Ctx) (element state choice key value : Ty) where
  keys : Val (choice :: element :: state :: context) (.list key)
  initial : Val (choice :: element :: state :: context) .nnreal
  count : Nat
  step : Val (Sites count value (.nnreal :: choice :: element :: state :: context)) .nnreal

/-- The accumulator and the enclosing context beneath the likelihood fold's
value and the value list. -/
def foldRest {acc : Ty} :
    Ch.Substitution (acc :: choice :: element :: state :: context)
      (acc :: value :: .list value :: choice :: element :: state :: context) :=
  fun {_} boundVar => match boundVar with
    | .head => .var .head
    | .tail boundVar => .var (.tail (.tail (.tail boundVar)))

theorem foldRest_interpretable {acc : Ty} :
    SubstitutionInterpretable (foldRest (context := context) (element := element) (state := state)
      (choice := choice) (value := value) (acc := acc)) := by
  intro _ boundVar
  cases boundVar <;> trivial

/-- Each site of a fold's step reads the value the fold binds. -/
def foldStepImages {acc : Ty} (count : Nat) :
    Ch.Substitution (Sites count value (acc :: choice :: element :: state :: context))
      (acc :: value :: .list value :: choice :: element :: state :: context) :=
  sitesSubst count (fun _ => .var (.tail .head)) foldRest

theorem foldStepImages_interpretable {acc : Ty} (count : Nat) :
    SubstitutionInterpretable (foldStepImages (context := context) (element := element) (state := state)
      (choice := choice) (value := value) (acc := acc) count) :=
  sitesSubst_interpretable count
    (fun _ => (.var (.tail .head) : Val (acc :: value :: .list value :: choice :: element :: state :: context) value))
    (fun _ => trivial) _ foldRest_interpretable

namespace FoldRead

variable (fold : FoldRead context element state choice key value)

/-- The likelihood fold's images: each site reads the value the fold binds. -/
abbrev siteImages : Fin fold.count →
    Val (.nnreal :: value :: .list value :: choice :: element :: state :: context) value :=
  fun _ => .var (.tail .head)

/-- Each site reads the value the likelihood's fold binds. -/
def stepImages :
    Ch.Substitution (Sites fold.count value (.nnreal :: choice :: element :: state :: context))
      (.nnreal :: value :: .list value :: choice :: element :: state :: context) :=
  foldStepImages fold.count

/-- The fold's reads: the runtime list of keys, and the same fold over the
values read. -/
def reads : StepReads context element state choice key value where
  keys := fold.keys
  likelihood := .listFold (.lam (.lam (fold.step.subst fold.stepImages))) (fold.initial.weaken _) (.var .head)

/-- The parts of a fold read are interpretable. -/
structure Ready : Prop where
  keys : Interpretable fold.keys
  initial : Interpretable fold.initial
  step : Interpretable fold.step

variable {fold}

theorem stepImages_interpretable : SubstitutionInterpretable fold.stepImages :=
  foldStepImages_interpretable fold.count

theorem Ready.reads (ready : fold.Ready) : fold.reads.Ready :=
  ⟨ready.keys, ⟨ready.step.subst _ stepImages_interpretable, ready.initial.rename _, trivial⟩⟩

end FoldRead

@[trust_claim] def foldRefusal : String :=
  "read list: the fold reads the table other than at its own key, or its keys or start read the table"

/-- Drop the fold's key from the fold's step, above its sites. -/
def foldKeyDrop {outer : Ctx} {acc : Ty} : (count : Nat) →
    Finite.PartialRenaming (Sites count value (acc :: key :: outer)) (Sites count value (acc :: outer))
  | 0 => Finite.PartialRenaming.lift Finite.dropping
  | count + 1 => Finite.PartialRenaming.lift (foldKeyDrop count)

/-- Put the fold's key back beneath the fold's step. -/
def foldKeyBack {outer : Ctx} {acc : Ty} : (count : Nat) →
    Renaming (Sites count value (acc :: outer)) (Sites count value (acc :: key :: outer))
  | 0 => Renaming.lift (Renaming.weaken key)
  | count + 1 => Renaming.lift (foldKeyBack count)

theorem foldKeyDrop_inverse {outer : Ctx} {acc : Ty} : (count : Nat) →
    ∀ {ty : Ty} (boundVar : Var (Sites count value (acc :: key :: outer)) ty) (image : Var _ ty),
      foldKeyDrop count boundVar = some image → foldKeyBack (key := key) count image = boundVar
  | 0 => lift_inverse dropping_inverse
  | count + 1 => lift_inverse (foldKeyDrop_inverse count)

theorem foldKeyBack_lookup {outer : Ctx} {acc : Ty} (total : (space acc).Carrier) (at_ : (space key).Carrier)
    (rest : (environment outer).Carrier) :
    (count : Nat) → (values : Fin count → (space value).Carrier) →
    ∀ {ty : Ty} (boundVar : Var (Sites count value (acc :: outer)) ty),
      lookup (foldKeyBack (key := key) count boundVar) (sitesPoint count values (total, at_, rest)) =
        lookup boundVar (sitesPoint count values (total, rest))
  | 0, _, _, .head => rfl
  | 0, _, _, .tail _ => rfl
  | _ + 1, _, _, .head => rfl
  | count + 1, values, _, .tail boundVar =>
      foldKeyBack_lookup total at_ rest count (fun position => values position.succ) boundVar

/-- The table first, above the fold's accumulator and key. -/
def foldTableFirst {acc : Ty} :
    Renaming (acc :: key :: choice :: element :: state :: .arrow key value :: context)
      (.arrow key value :: acc :: key :: choice :: element :: state :: context) :=
  fun {_} boundVar => match boundVar with
    | .head => .tail .head
    | .tail rest => match rest with
      | .head => .tail (.tail .head)
      | .tail rest => match rest with
        | .head => .tail (.tail (.tail .head))
        | .tail rest => match rest with
          | .head => .tail (.tail (.tail (.tail .head)))
          | .tail rest => match rest with
            | .head => .tail (.tail (.tail (.tail (.tail .head))))
            | .tail rest => match rest with
              | .head => .head
              | .tail boundVar => .tail (.tail (.tail (.tail (.tail (.tail boundVar)))))

theorem foldTableFirst_lookup {acc : Ty} (total : (space acc).Carrier) (at_ : (space key).Carrier)
    (choiceValue : (space choice).Carrier) (elementValue : (space element).Carrier)
    (stateValue : (space state).Carrier) (tab : (space (.arrow key value)).Carrier)
    (input : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (acc :: key :: choice :: element :: state :: .arrow key value :: context) ty),
      lookup (foldTableFirst boundVar) (tab, total, at_, choiceValue, elementValue, stateValue, input) =
        lookup boundVar (total, at_, choiceValue, elementValue, stateValue, tab, input)
  | _, .head => rfl
  | _, .tail .head => rfl
  | _, .tail (.tail .head) => rfl
  | _, .tail (.tail (.tail .head)) => rfl
  | _, .tail (.tail (.tail (.tail .head))) => rfl
  | _, .tail (.tail (.tail (.tail (.tail .head)))) => rfl
  | _, .tail (.tail (.tail (.tail (.tail (.tail _))))) => rfl

/-- The fold's key variable, and nothing else, has an image. -/
def foldKeyVar {outer : Ctx} {acc : Ty} : Finite.PartialRenaming (acc :: key :: outer) [key] :=
  fun {_} boundVar => match boundVar with
    | .head => none
    | .tail rest => match rest with
      | .head => some .head
      | .tail _ => none

/-- Whether a site's key is the fold's key. -/
def foldKey? {outer : Ctx} {acc : Ty} (at_ : Val (acc :: key :: outer) key) : Bool :=
  match varOf? at_ with
  | some boundVar => (foldKeyVar boundVar).isSome
  | none => false

/-- Every site reads the fold's key. -/
def allFoldKeys? {outer : Ctx} {acc : Ty} : (count : Nat) → (Fin count → Val (acc :: key :: outer) key) → Bool
  | 0, _ => true
  | count + 1, keys => foldKey? (keys 0) && allFoldKeys? count fun position => keys position.succ

theorem foldKey?_eq {outer : Ctx} {acc : Ty} {at_ : Val (acc :: key :: outer) key} (found : foldKey? at_ = true) :
    at_ = .var (.tail .head) := by
  unfold foldKey? at found
  cases viewed : varOf? at_ with
  | none => rw [viewed] at found; cases found
  | some boundVar =>
      rw [viewed] at found
      rw [varOf?_some viewed]
      cases boundVar with
      | head => cases found
      | tail rest =>
          cases rest with
          | head => rfl
          | tail _ => cases found

theorem allFoldKeys?_eq {outer : Ctx} {acc : Ty} : (count : Nat) → {keys : Fin count → Val (acc :: key :: outer) key} →
    allFoldKeys? count keys = true → ∀ position, keys position = .var (.tail .head)
  | 0, _, _, position => position.elim0
  | count + 1, _, found, position => by
      have both := Bool.and_eq_true_iff.mp found
      cases position using Fin.cases with
      | zero => exact foldKey?_eq both.1
      | succ position => exact allFoldKeys?_eq count both.2 position

/-- A fold's step that reads the table only at the fold's key: the step with
each read replaced by a site's variable and the fold's key dropped, or `none`. -/
def foldStep? {acc : Ty} (step : Val (acc :: key :: choice :: element :: state :: .arrow key value :: context) acc) :
    Option ((count : Nat) × Val (Sites count value (acc :: choice :: element :: state :: context)) acc) :=
  match readPlan? (.ret (step.rename foldTableFirst) : Code _ .prob acc) with
  | none => none
  | some plan =>
      if allFoldKeys? (plan.count + 1) plan.keys then
        match plan.abstracted with
        | .ret abstracted =>
            match Finite.renameOption abstracted (foldKeyDrop (plan.count + 1)) with
            | some dropped => some ⟨plan.count + 1, dropped⟩
            | none => none
        | _ => none
      else none

/-- An accepted step at a key, beneath the table, is its dropped step at the
table's value there. Folds and sums over keys share this. -/
theorem foldStep?_agree {acc : Ty}
    {step : Val (acc :: key :: choice :: element :: state :: .arrow key value :: context) acc}
    {count : Nat} {dropped : Val (Sites count value (acc :: choice :: element :: state :: context)) acc}
    (found : foldStep? step = some ⟨count, dropped⟩) (stepI : Interpretable step)
    (droppedI : Interpretable dropped) (total : (space acc).Carrier) (at_ : (space key).Carrier)
    (values : (space (.list value)).Carrier) (choiceValue : (space choice).Carrier)
    (elementValue : (space element).Carrier) (stateValue : (space state).Carrier)
    (tab : (space (.arrow key value)).Carrier) (input : (environment context).Carrier) :
    interpret step stepI (total, at_, choiceValue, elementValue, stateValue, tab, input) =
      interpret (dropped.subst (foldStepImages count)) (droppedI.subst _ (foldStepImages_interpretable count))
        (total, tab at_, values, choiceValue, elementValue, stateValue, input) := by
  unfold foldStep? at found
  split at found
  · cases found
  rename_i plan planned
  split at found
  · rename_i allKeys
    split at found
    · rename_i abstracted shape
      split at found
      · rename_i dropped stepDropped
        cases found
        have abstractedRenamed := Finite.rename_of_renameOption abstracted _ _
          (foldKeyDrop_inverse (key := key) (plan.count + 1)) stepDropped
        have substituted := plan_subst planned shape
        have sameKey := allFoldKeys?_eq _ allKeys
        have abstractedI : Interpretable abstracted := abstractedRenamed ▸ droppedI.rename _
        have planKeysI : ∀ position, Interpretable (plan.keys position) := fun position =>
          (sameKey position).symm ▸ (trivial : Interpretable
            (Phrase.var (Var.tail Var.head) : Val (acc :: key :: choice :: element :: state :: context) key))
        let outer : (environment (choice :: element :: state :: context)).Carrier :=
          (choiceValue, elementValue, stateValue, input)
        refine (interpret_rename_at step stepI foldTableFirst (stepI.rename _) _ _
          (foldTableFirst_lookup total at_ choiceValue elementValue stateValue tab input)).symm.trans ?_
        refine (interpret_of_eq substituted.symm (stepI.rename _)
          (abstractedI.subst _ (readSubst_interpretable planKeysI)) _).trans ?_
        refine (interpret_readSubst planKeysI abstractedI _ tab _).trans ?_
        refine (congrArg (fun read => interpret abstracted abstractedI (sitesPoint (plan.count + 1) read
          (total, at_, outer)))
          (funext fun position => congrArg tab (interpret_of_eq (sameKey position) (planKeysI position)
            (trivial : Interpretable (Phrase.var (Var.tail Var.head) :
              Val (acc :: key :: choice :: element :: state :: context) key)) _))).trans ?_
        refine (interpret_of_eq abstractedRenamed.symm abstractedI (droppedI.rename _) _).trans ?_
        refine (interpret_rename_at dropped droppedI (foldKeyBack (plan.count + 1)) (droppedI.rename _) _ _
          (foldKeyBack_lookup total at_ outer (plan.count + 1) fun _ => tab at_)).trans ?_
        exact (interpret_subst_at dropped droppedI (foldStepImages (plan.count + 1))
          (foldStepImages_interpretable _) _ _ _ (sitesSubst_agree (result := value)
            (outer := acc :: choice :: element :: state :: context)
            (target := acc :: value :: .list value :: choice :: element :: state :: context)
            (point := (total, tab at_, values, outer)) (outerPoint := (total, outer))
            foldRest foldRest_interpretable (fun boundVar => by cases boundVar <;> rfl)
            (plan.count + 1) (fun _ => .var (.tail .head)) (fun _ => trivial) (fun _ => tab at_)
            fun _ => rfl)).symm
      · cases found
    · cases found
  · cases found

/-- Read a fold over a list of keys whose step reads the table only at the
fold's key, or refuse. -/
def foldRead? (step : Val (.nnreal :: key :: choice :: element :: state :: .arrow key value :: context) .nnreal)
    (initial : Val (choice :: element :: state :: .arrow key value :: context) .nnreal)
    (keys : Val (choice :: element :: state :: .arrow key value :: context) (.list key)) :
    Except String (FoldRead context element state choice key value) :=
  match Finite.renameOption keys keyDrop with
  | none => .error foldRefusal
  | some keysBelow =>
      match Finite.renameOption initial keyDrop with
      | none => .error foldRefusal
      | some initialBelow =>
          match foldStep? step with
          | none => .error foldRefusal
          | some ⟨count, dropped⟩ => .ok ⟨keysBelow, initialBelow, count, dropped⟩

/-- The fold's weight. -/
abbrev foldWeight (step : Val (.nnreal :: key :: choice :: element :: state :: .arrow key value :: context) .nnreal)
    (initial : Val (choice :: element :: state :: .arrow key value :: context) .nnreal)
    (keys : Val (choice :: element :: state :: .arrow key value :: context) (.list key)) :
    Val (choice :: element :: state :: .arrow key value :: context) .nnreal :=
  .listFold (.lam (.lam step)) initial keys

/-- An accepted fold is its reads' weight, at every point. -/
@[trust_claim] theorem foldRead_agree
    {step : Val (.nnreal :: key :: choice :: element :: state :: .arrow key value :: context) .nnreal}
    {initial : Val (choice :: element :: state :: .arrow key value :: context) .nnreal}
    {keys : Val (choice :: element :: state :: .arrow key value :: context) (.list key)}
    {fold : FoldRead context element state choice key value} (folded : foldRead? step initial keys = .ok fold)
    (ready : fold.Ready) (weightI : Interpretable (foldWeight step initial keys))
    (point : (environment (choice :: element :: state :: .arrow key value :: context)).Carrier) :
    interpret (foldWeight step initial keys) weightI point = interpret fold.reads.weight ready.reads.weight point := by
  obtain ⟨choiceValue, elementValue, stateValue, tab, input⟩ := point
  refine Eq.trans ?_ (StepReads.interpret_weight ready.reads tab input (elementValue, stateValue, choiceValue)).symm
  unfold StepReads.stepWeight
  unfold foldRead? at folded
  split at folded
  · cases folded
  rename_i keysBelow keysDropped
  split at folded
  · cases folded
  rename_i initialBelow initialDropped
  split at folded
  · cases folded
  rename_i count dropped stepFound
  cases folded
  obtain ⟨keysI, initialI, droppedI⟩ := ready
  have keysRenamed := Finite.rename_of_renameOption keys _ _ keyDrop_inverse keysDropped
  have initialRenamed := Finite.rename_of_renameOption initial _ _ keyDrop_inverse initialDropped
  have stepI : Interpretable step := weightI.1
  let outer : (environment (choice :: element :: state :: context)).Carrier :=
    (choiceValue, elementValue, stateValue, input)
  let found : FoldRead context element state choice key value := ⟨keysBelow, initialBelow, count, dropped⟩
  have stepAt : ∀ (at_ : (space key).Carrier) (total : (space .nnreal).Carrier),
      interpret step stepI (total, at_, choiceValue, elementValue, stateValue, tab, input) =
        interpret (dropped.subst found.stepImages) (droppedI.subst _ (FoldRead.stepImages_interpretable (fold := found)))
          (total, tab at_, ((interpret keysBelow keysI outer).map tab), choiceValue, elementValue, stateValue, input) :=
    fun at_ total => foldStep?_agree stepFound stepI droppedI total at_ _ choiceValue elementValue stateValue tab input
  subst keysRenamed initialRenamed
  have keysAt : interpret (keysBelow.rename StepReads.keysBelow) weightI.2.2
      (choiceValue, elementValue, stateValue, tab, input) = interpret keysBelow keysI outer :=
    interpret_rename_at keysBelow keysI StepReads.keysBelow _ _ outer
      (belowAgree choiceValue elementValue stateValue tab input)
  have initialAt : interpret (initialBelow.rename StepReads.keysBelow) weightI.2.1
      (choiceValue, elementValue, stateValue, tab, input) = interpret initialBelow initialI outer :=
    interpret_rename_at initialBelow initialI StepReads.keysBelow _ _ outer
      (belowAgree choiceValue elementValue stateValue tab input)
  have initialWeak : interpret (initialBelow.weaken (.list value)) (initialI.rename _) (((interpret keysBelow keysI outer).map tab), outer) =
      interpret initialBelow initialI outer :=
    interpret_rename_at initialBelow initialI (Renaming.weaken (.list value)) (initialI.rename _) (((interpret keysBelow keysI outer).map tab), outer) outer
      fun _ => rfl
  refine (interpret_listFold _ _ _ weightI _).trans (Eq.trans ?_ (interpret_listFold _ _ _ _ _).symm)
  change List.foldr (fun (at_ : (space key).Carrier) (total : (space .nnreal).Carrier) => interpret step stepI (total, at_, choiceValue, elementValue, stateValue,
        tab, input))
      (interpret (initialBelow.rename StepReads.keysBelow) weightI.2.1
        (choiceValue, elementValue, stateValue, tab, input))
      (interpret (keysBelow.rename StepReads.keysBelow) weightI.2.2
        (choiceValue, elementValue, stateValue, tab, input)) =
    List.foldr (fun (read : (space value).Carrier) (total : (space .nnreal).Carrier) => interpret (dropped.subst found.stepImages)
        (droppedI.subst _ (FoldRead.stepImages_interpretable (fold := found))) (total, read, ((interpret keysBelow keysI outer).map tab), outer))
      (interpret (initialBelow.weaken (.list value)) (initialI.rename _) (((interpret keysBelow keysI outer).map tab), outer)) ((interpret keysBelow keysI outer).map tab)
  rw [keysAt, initialAt, initialWeak]
  exact (congrArg (fun step => List.foldr step _ (interpret keysBelow keysI outer))
    (funext fun at_ => funext fun total => stepAt at_ total)).trans
    (List.foldr_map (f := fun at_ => tab at_) (g := fun (read : (space value).Carrier)
      (total : (space .nnreal).Carrier) => interpret (dropped.subst found.stepImages)
        (droppedI.subst _ (FoldRead.stepImages_interpretable (fold := found)))
        (total, read, (interpret keysBelow keysI outer).map tab, outer))).symm

/-! ### A sum over a list of keys -/

/-- A weight that applies an outer weight to a sum over a list of keys, whose
summand reads the table only at the sum's key: the keys, the outer weight, and
the sum's step with each read replaced by a site's variable and the sum's key
dropped. -/
structure SumRead (context : Ctx) (element state choice key value : Ty) where
  keys : Val (choice :: element :: state :: context) (.list key)
  outer : Val (.real :: choice :: element :: state :: context) .nnreal
  count : Nat
  step : Val (Sites count value (.real :: choice :: element :: state :: context)) .real

namespace SumRead

variable (sum : SumRead context element state choice key value)

/-- The sum over the values read, by the same step. -/
def total : Val (.list value :: choice :: element :: state :: context) .real :=
  .listFold (.lam (.lam (sum.step.subst (foldStepImages sum.count)))) (.real 0) (.var .head)

/-- The sum's reads: the runtime list of keys, and the outer weight at the sum
over the values read. -/
def reads : StepReads context element state choice key value where
  keys := sum.keys
  likelihood := (sum.outer.rename (Renaming.lift (Renaming.weaken (.list value)))).subst
    (Ch.Substitution.single sum.total)

/-- The parts of a sum read are interpretable. -/
structure Ready : Prop where
  keys : Interpretable sum.keys
  outer : Interpretable sum.outer
  step : Interpretable sum.step

variable {sum}

theorem total_interpretable (ready : sum.Ready) : Interpretable sum.total :=
  ⟨ready.step.subst _ (foldStepImages_interpretable _), trivial, trivial⟩

theorem Ready.reads (ready : sum.Ready) : sum.reads.Ready :=
  ⟨ready.keys, (ready.outer.rename _).subst _ (SubstitutionInterpretable.single (total_interpretable ready))⟩

end SumRead

@[trust_claim] def sumRefusal : String :=
  "read list: the sum reads the table other than at its own key, or its keys or outer weight read the table"

/-- A sum's step: the summand at the key, added to the running sum. -/
abbrev sumStep (summand : Val (key :: choice :: element :: state :: .arrow key value :: context) .real) :
    Val (.real :: key :: choice :: element :: state :: .arrow key value :: context) .real :=
  .realAdd (summand.weaken .real) (.var .head)

/-- A weight that applies `outer` to a sum over a list of keys. -/
abbrev sumWeight (outer : Val (.real :: choice :: element :: state :: .arrow key value :: context) .nnreal)
    (summand : Val (key :: choice :: element :: state :: .arrow key value :: context) .real)
    (keys : Val (choice :: element :: state :: .arrow key value :: context) (.list key)) :
    Val (choice :: element :: state :: .arrow key value :: context) .nnreal :=
  outer.subst (Ch.Substitution.single (Fold.sumOver keys summand))

/-- Read an outer weight at a sum over a list of keys whose summand reads the
table only at the sum's key, or refuse. -/
def sumRead? (outer : Val (.real :: choice :: element :: state :: .arrow key value :: context) .nnreal)
    (summand : Val (key :: choice :: element :: state :: .arrow key value :: context) .real)
    (keys : Val (choice :: element :: state :: .arrow key value :: context) (.list key)) :
    Except String (SumRead context element state choice key value) :=
  match Finite.renameOption keys keyDrop with
  | none => .error sumRefusal
  | some keysBelow =>
      match Finite.renameOption outer (Finite.PartialRenaming.lift keyDrop) with
      | none => .error sumRefusal
      | some outerBelow =>
          match foldStep? (sumStep summand) with
          | none => .error sumRefusal
          | some ⟨count, step⟩ => .ok ⟨keysBelow, outerBelow, count, step⟩

/-- An accepted sum is its reads' weight, at every point. -/
@[trust_claim] theorem sumRead_agree
    {outer : Val (.real :: choice :: element :: state :: .arrow key value :: context) .nnreal}
    {summand : Val (key :: choice :: element :: state :: .arrow key value :: context) .real}
    {keys : Val (choice :: element :: state :: .arrow key value :: context) (.list key)}
    {sum : SumRead context element state choice key value} (summed : sumRead? outer summand keys = .ok sum)
    (ready : sum.Ready) (summandI : Interpretable summand)
    (weightI : Interpretable (sumWeight outer summand keys))
    (point : (environment (choice :: element :: state :: .arrow key value :: context)).Carrier) :
    interpret (sumWeight outer summand keys) weightI point = interpret sum.reads.weight ready.reads.weight point := by
  obtain ⟨choiceValue, elementValue, stateValue, tab, input⟩ := point
  refine Eq.trans ?_ (StepReads.interpret_weight ready.reads tab input (elementValue, stateValue, choiceValue)).symm
  unfold StepReads.stepWeight
  unfold sumRead? at summed
  split at summed
  · cases summed
  rename_i keysBelow keysDropped
  split at summed
  · cases summed
  rename_i outerBelow outerDropped
  split at summed
  · cases summed
  rename_i count step stepFound
  cases summed
  obtain ⟨keysI, outerI, stepI⟩ := ready
  have keysRenamed := Finite.rename_of_renameOption keys _ _ keyDrop_inverse keysDropped
  have outerRenamed := Finite.rename_of_renameOption outer _ _ (lift_inverse keyDrop_inverse) outerDropped
  let below : (environment (choice :: element :: state :: context)).Carrier :=
    (choiceValue, elementValue, stateValue, input)
  let found : SumRead context element state choice key value := ⟨keysBelow, outerBelow, count, step⟩
  have foundReady : found.Ready := ⟨keysI, outerI, stepI⟩
  have sumStepI : Interpretable (sumStep summand) := ⟨summandI.rename _, trivial⟩
  subst keysRenamed outerRenamed
  have sumI : Interpretable (Fold.sumOver (keysBelow.rename StepReads.keysBelow) summand) :=
    Fold.sumOver_interpretable (keysI.rename _) summandI
  have keysAt : interpret (keysBelow.rename StepReads.keysBelow) (keysI.rename _)
      (choiceValue, elementValue, stateValue, tab, input) = interpret keysBelow keysI below :=
    interpret_rename_at keysBelow keysI StepReads.keysBelow _ _ below
      (belowAgree choiceValue elementValue stateValue tab input)
  -- The outer weight at the sum, beneath the table and above it.
  refine (interpret_subst_at _ (outerI.rename _) _ (SubstitutionInterpretable.single sumI) weightI _ _
    (single_agreement _ sumI _)).trans ?_
  refine (interpret_rename_at outerBelow outerI _ (outerI.rename _) _ (_, below) fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar => exact belowAgree choiceValue elementValue stateValue tab input boundVar).trans ?_
  refine Eq.trans ?_ (interpret_subst_at (outerBelow.rename (Renaming.lift (Renaming.weaken (.list value))))
    (outerI.rename _) (Ch.Substitution.single found.total)
    (SubstitutionInterpretable.single (SumRead.total_interpretable foundReady)) _ _ _
    (single_agreement found.total (SumRead.total_interpretable foundReady) _)).symm
  refine Eq.trans ?_ (interpret_rename_at outerBelow outerI (Renaming.lift (Renaming.weaken (.list value)))
    (outerI.rename _) _ (_, below) fun boundVar => by cases boundVar <;> rfl).symm
  refine congrArg (fun total => interpret outerBelow outerI (total, below)) ?_
  -- The sum over the keys at the table is the sum over the values read.
  refine (interpret_listFold _ _ _ sumI _).trans (Eq.trans ?_ (interpret_listFold _ _ _ _ _).symm)
  rw [keysAt]
  refine Eq.trans ?_ (List.foldr_map (f := tab) (l := interpret keysBelow keysI below)).symm
  exact congrArg (fun step => List.foldr step _ _) (funext fun at_ => funext fun total =>
    foldStep?_agree stepFound sumStepI stepI total at_ _ choiceValue elementValue stateValue tab input)

/-! ### The law of the reads' view -/

section Law

variable {observed : Ty} {block : Code context .prob (.arrow key value)} {start : Code context .sfin state}
  {r : Recorder context element state choice}
  {observe : Val (state :: .arrow key value :: context) observed} {ys : Val context (.list element)}

/-- A separated fold whose step weight is its reads' weight has the law of the
reads' view program. -/
theorem interpret_tableTarget_reads {reads : StepReads context element state choice key value}
    (readsReady : reads.Ready) (ready : TableReady block start r weight observe ys)
    (agree : ∀ point, interpret weight ready.weight point = interpret reads.weight readsReady.weight point)
    (input : (environment context).Carrier) :
    interpret (tableTarget block start r weight observe ys) ready.target input =
      interpret (reads.view.program (foldM (Recorder.traceInitial start) r.traceStep ys) block
          (observe.subst (StepReads.observeAt (element := element) (choice := choice))))
        (readsReady.view.program ready.target.1 ready.block
          (ready.observe.subst _ (StepReads.observeAt_interpretable (element := element) (choice := choice))))
        input :=
  have viewReady : TableReady block start r reads.weight observe ys := { ready with weight := readsReady.weight }
  (tableTarget_congr ready viewReady agree input).trans (read_view_sound readsReady viewReady input)

end Law

/-! ### The per-key product's single reads -/

/-- An atom whose likelihood couples the values it reads: the keys it reads,
and the likelihood at them. -/
structure CoupledAtom (context : Ctx) (element state choice key value : Ty) where
  keys : Val (choice :: element :: state :: context) (.list key)
  likelihood : Val (.list value :: choice :: element :: state :: context) .nnreal

/-- The one key of a view whose atom reads one key, or the atom that couples
its reads. -/
def perKey? (reads : StepReads context element state choice key value) :
    Except (CoupledAtom context element state choice key value) (Val (choice :: element :: state :: context) key) :=
  match reads.keys with
  | .listCons at_ .listNil => .ok at_
  | _ => .error ⟨reads.keys, reads.likelihood⟩

end RePPL.Ag.Memo
