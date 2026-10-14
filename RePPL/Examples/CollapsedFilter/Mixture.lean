import RePPL.Examples.CollapsedFilter.Urn
import RePPL.Examples.CollapsedFilter.Conjugate

set_option autoImplicit false

/-! # Appendix D's mixture as a memo block after the urn

`PitmanYor.chain` has the form `chain_deferred` asks for: it starts from the
empty seating, every step draws its label from the seat weights, and every
step scores the item's likelihood at the mean read and appends the label. So
the mixture is the urn of the seat weights, then the table of means as Unit A's
memo block, then a view (`mixture_joint`). The view reads the seating off the
assignment, and each occupied table's mean off the entry of the first item
seated at it.
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.QuasiBorel

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-- A label used first is a label of the seating. -/
theorem mem_of_mem_firstUse : ∀ {seating : List Nat} {key : Nat},
    key ∈ PitmanYor.firstUse seating → key ∈ seating
  | [], _, member => member
  | _ :: _, _, member => by
    rcases List.mem_cons.mp member with same | rest
    · exact List.mem_cons.mpr (.inl same)
    · exact List.mem_cons_of_mem _ (mem_of_mem_firstUse (List.mem_filter.mp rest).1)

/-! ### The view -/

section View

variable {context : Ctx} {n : Nat}

/-- The value at the key at the head: the entry of the first listed item the
assignment sends to the key, and zero when there is none. -/
def entryAt (items : List (Fin n)) : Val (.nat :: .product (Assignment n) (.tensor [n] .real) :: context) .real :=
  items.foldr (fun item rest => .ite
    (.natEq (MemoBlock.itemKey (.projectFirst (.var (.tail .head))) item) (.var .head))
    (.tensorIndex (.projectSecond (.var (.tail .head))) (.literal (.index [n]) (item, ()))) rest) (.real 0)

/-- The table read off the entries. -/
def tableSubst : Substitution (.arrow .nat .real :: context) (.product (Assignment n) (.tensor [n] .real) :: context)
  | _, .head => .lam (entryAt (List.finRange n))
  | _, .tail boundVar => .var (.tail boundVar)

/-- The observation reads the seating off the assignment and the table off the entries. -/
def viewSubst : Substitution (.list .nat :: .arrow .nat .real :: context)
    (.product (Assignment n) (.tensor [n] .real) :: context)
  | _, .head => seatingOf (.projectFirst (.var .head)) n
  | _, .tail boundVar => tableSubst boundVar

/-- The seating and the occupied tables' means, read off the assignment and the entries. -/
def view : Val (.product (Assignment n) (.tensor [n] .real) :: context) (.product (.list .nat) (.list .real)) :=
  PitmanYor.observe.subst viewSubst

theorem entryAt_interpretable : ∀ items : List (Fin n), Interpretable (entryAt (context := context) items)
  | [] => True.intro
  | _ :: rest => by
    have restI : Interpretable (entryAt (context := context) rest) := entryAt_interpretable rest
    parts

theorem viewSubst_images : SubstitutionInterpretable (viewSubst (n := n) (context := context)) := fun boundVar => by
  cases boundVar with
  | head => exact keysOf_interpretable (by parts) _
  | tail rest => cases rest with
    | head => exact entryAt_interpretable _
    | tail => parts

theorem view_interpretable : Interpretable (view (n := n) (context := context)) :=
  PitmanYor.observe_interpretable.subst _ viewSubst_images

/-- The entry at a key is the value every listed item at the key holds, when
some listed item is at the key. -/
theorem entryAt_apply (key : Nat) (pair : (space (.product (Assignment n) (.tensor [n] .real))).Carrier)
    (outer : (environment context).Carrier) (value : (space .real).Carrier) :
    ∀ (items : List (Fin n)) (interpretable : Interpretable (entryAt items)),
      (∀ item ∈ items, pair.1 (item, ()) = key → pair.2 (item, ()) = value) →
      key ∈ items.map (fun item => pair.1 (item, ())) →
      interpret (entryAt items) interpretable (key, (pair, outer)) = value
  | [], _, _, member => absurd member List.not_mem_nil
  | item :: rest, interpretable, agrees, member => by
    refine (MemoBlock.interpret_ite_apply interpretable (by parts) (by parts) (entryAt_interpretable rest) _).trans ?_
    show cond (Nat.beq (pair.1 (item, ())) key) (pair.2 (item, ()))
      (interpret (entryAt rest) (entryAt_interpretable rest) (key, (pair, outer))) = value
    cases decided : Nat.beq (pair.1 (item, ())) key
    · refine entryAt_apply key pair outer value rest _ (fun other held => agrees other (List.mem_cons_of_mem _ held)) ?_
      rcases List.mem_cons.mp member with same | held
      · exact absurd same.symm (Nat.ne_of_beq_eq_false decided)
      · exact held
    · exact agrees item List.mem_cons_self (Nat.eq_of_beq_eq_true decided)

/-- The view of the block's return is the seating the assignment spells and the
table's values at its labels in first-use order. -/
theorem view_returned (table : (space (.arrow .nat .real)).Carrier) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret view view_interpretable (interpret (MemoBlock.returned (context := context) (result := .real))
        MemoBlock.returned_interpretable (table, (assignment, outer)), outer) =
      (((List.finRange n).take n).map fun item => assignment (item, ()),
        (PitmanYor.firstUse (((List.finRange n).take n).map fun item => assignment (item, ()))).map
          fun key => table key) := by
  have lamI : Interpretable (Phrase.lam (entryAt (context := context) (List.finRange n))) := entryAt_interpretable _
  refine (interpret_subst_at PitmanYor.observe PitmanYor.observe_interpretable _ viewSubst_images view_interpretable
    _ (((List.finRange n).take n).map fun item => assignment (item, ()), (interpret _ lamI
      (interpret MemoBlock.returned MemoBlock.returned_interpretable (table, (assignment, outer)), outer), outer))
    fun boundVar => ?_).trans ?_
  · cases boundVar with
    | head => exact keysOf_apply (by parts) _ _ _
    | tail rest => cases rest with
      | head => rfl
      | tail => rfl
  · rw [PitmanYor.observe_apply]
    refine congrArg (Prod.mk _) (List.map_congr_left fun key member => ?_)
    exact entryAt_apply key _ outer (table key) _ _ (fun item _ same => congrArg (fun key => table key) same)
      (List.map_subset _ (List.take_subset n _) (mem_of_mem_firstUse member))

end View

/-! ### The urn first is the block after the urn -/

section Joint

variable {context : Ctx} {input : Type} {result observed : Ty} {n : Nat}
  {m : MemoChain context input .unit result (.list .nat) observed} {b : MemoBlock context n result}
  {chooser : Code (.list .nat :: context) .sfin (.product .nat .unit)} {score : input → Val (result :: context) .nnreal}
  {inputs : Fin n → input} {view : Val (.product (Assignment n) (.tensor [n] result) :: context) observed}
  (chooserI : Interpretable chooser) (scoreI : ∀ item, Interpretable (score (inputs item)))
  (ready : m.Ready ((List.finRange n).map inputs)) (blockReady : b.Ready) (viewI : Interpretable view)

include chooserI in
/-- The urn first is the block after the urn, viewed, when the block draws the
chain's table, scores each item as the chain does, and the view observes what
the chain observes. -/
theorem urnFirst_joint (same : b.body = m.body)
    (weights : ∀ (table : (space (.arrow .nat result)).Carrier) (assignment : (space (Assignment n)).Carrier)
      (outer : (environment context).Carrier),
      (Measure.Pi.massProduct (List.finRange n) fun item => Real.ENNReal.finite
        (interpret (score (inputs item)) (scoreI item) (table (assignment (item, ())), outer))) =
      Measure.Pi.massProduct (List.finRange n) fun item => Real.ENNReal.finite
        (interpret (b.score item) (blockReady.score item) (table (assignment (item, ())), (assignment, outer))))
    (views : ∀ (table : (space (.arrow .nat result)).Carrier) (assignment : (space (Assignment n)).Carrier)
      (outer : (environment context).Carrier),
      interpret m.observe ready.observe (((List.finRange n).take n).map fun item => assignment (item, ()),
        (table, outer)) =
      interpret view viewI (interpret MemoBlock.returned MemoBlock.returned_interpretable
        (table, (assignment, outer)), outer))
    (viewedI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) (b.joint (urnUpTo chooser n))
      (.lift (.ret view)))) (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (urnFirst m chooser score inputs) (urnFirst_interpretable chooserI scoreI ready)
        outer) =
      Laws.embed .sfin _ (interpret (Phrase.bind (left := .sfin) (right := .sfin) (b.joint (urnUpTo chooser n))
        (.lift (.ret view))) viewedI outer) := by
  have sourceI := MemoBlock.source_interpretable blockReady
  have firstI := urnFirst_interpretable chooserI scoreI ready
  have tailI := urnTail_interpretable (m := m) (inputs := inputs) scoreI ready.observe
  have jointI : Interpretable (b.joint (urnUpTo chooser n)) := ⟨urnUpTo_interpretable chooserI n, sourceI⟩
  rw [show Laws.embed .sfin _ (interpret _ firstI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) (urnUpTo chooser n) _ firstI outer,
    show Laws.embed .sfin _ (interpret _ viewedI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) _ _ viewedI outer,
    show Laws.embed .sfin _ (interpret _ jointI outer) = _ from
      interpret_bind_embed (left := .sfin) (right := .sfin) (urnUpTo chooser n) _ jointI outer,
    SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun assignment => ?_
  have liftI : Interpretable (Phrase.lift (Phrase.ret view)) := viewI
  let viewKernel := Hom.comp (Laws.embed .sfin (space observed)) (Hom.comp (interpret (Phrase.lift (Phrase.ret view))
    liftI) (Space.pair (Hom.identity _) (Hom.constant _ (environment context) outer)))
  have innerI : Interpretable (Phrase.bind (left := .prob) (right := .sfin)
      ((Phrase.mem .nat m.body).weaken (Assignment n)) ((urnTail m score inputs).rename Laws.swap)) := firstI.2
  have memI := Interpretable.mem_firstOrder .nat ready.body ready.firstOrder
  change Laws.embed .sfin _ (interpret _ innerI (assignment, outer)) =
    SFinite.bind (Laws.embed .sfin _ (interpret b.source sourceI (assignment, outer))) viewKernel
  rw [show Laws.embed .sfin _ (interpret _ innerI (assignment, outer)) = _ from
      interpret_bind_embed (left := .prob) (right := .sfin) _ _ innerI (assignment, outer),
    show Laws.embed .sfin _ (interpret b.source sourceI (assignment, outer)) = _ from
      interpret_bind_embed (left := .prob) (right := .sfin) _ _ sourceI (assignment, outer),
    SFinite.bind_assoc]
  refine SFinite.bind_congr (congrArg (Laws.embed .prob _) ((interpret_rename_at (Phrase.mem .nat m.body) memI
    (Renaming.weaken _) innerI.1 (assignment, outer) outer fun _ => rfl).trans ((congrArg (fun law => law outer)
      (interpret_eq_of (congrArg (Phrase.mem .nat) same.symm) memI (Interpretable.mem_firstOrder .nat blockReady.body
        blockReady.firstOrder))).trans (interpret_rename_at (Phrase.mem .nat b.body) _ (Renaming.weaken _) sourceI.1
          (assignment, outer) outer fun _ => rfl).symm))) fun table => ?_
  have scoredI : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) (.score b.weight)
      ((Phrase.lift (Phrase.ret MemoBlock.returned)).weaken .unit)) := sourceI.2
  have returnedI : Interpretable (Phrase.lift (Phrase.ret (MemoBlock.returned (context := context) (n := n)
    (result := result)))) := MemoBlock.returned_interpretable
  have observeI : Interpretable (Phrase.lift (Phrase.ret (m.observe.subst (observeSubst (n := n))))) :=
    ready.observe.subst _ observeSubst_images
  change Laws.embed .sfin _ (interpret _ innerI.2 (table, (assignment, outer))) =
    SFinite.bind (Laws.embed .sfin _ (interpret _ scoredI (table, (assignment, outer)))) viewKernel
  rw [interpret_rename_at _ tailI Laws.swap innerI.2 _ (assignment, (table, outer))
      (Laws.swap_agreement table assignment outer),
    show Laws.embed .sfin _ (interpret _ tailI (assignment, (table, outer))) = _ from interpret_score_bind _ _ tailI _,
    scoresUpTo_apply scoreI,
    show interpret _ tailI.2 ((), (assignment, (table, outer))) = interpret _ observeI (assignment, (table, outer)) from
      interpret_rename_at _ observeI _ _ _ _ (fun _ => rfl),
    interpret_lift_ret,
    show Laws.embed .sfin _ (interpret _ scoredI (table, (assignment, outer))) = _ from
      interpret_score_bind _ _ scoredI _,
    MemoBlock.finite_weight blockReady,
    show interpret _ scoredI.2 ((), (table, (assignment, outer))) = interpret _ returnedI (table, (assignment, outer))
      from interpret_rename_at _ returnedI _ _ _ _ (fun _ => rfl),
    interpret_lift_ret, ← SFinite.scale_bind,
    List.take_of_length_le (l := List.finRange n) (by rw [List.length_finRange]; exact Nat.le_refl n),
    weights table assignment outer]
  refine congrArg (fun law => SFinite.scale _ (_, law)) (Eq.trans ?_ (SFinite.pure_bind _ viewKernel).symm)
  change SFinite.pure _ _ = Laws.embed .sfin _ (interpret (Phrase.lift (Phrase.ret view)) liftI
    (interpret MemoBlock.returned returnedI (table, (assignment, outer)), outer))
  rw [interpret_lift_ret]
  refine congrArg (SFinite.pure _) ((interpret_subst_at m.observe ready.observe _ observeSubst_images observeI
    (assignment, (table, outer)) (((List.finRange n).take n).map fun item => assignment (item, ()), (table, outer))
    fun boundVar => ?_).trans (views table assignment outer))
  cases boundVar with
  | head => exact keysOf_apply (by parts) _ _ _
  | tail => rfl

end Joint

/-! ### The mixture -/

section Mixture

variable {context : Ctx} {n : Nat} (horizon : Nat) (priorVariance likelihoodVariance : Val context .positive)
  (observations : Fin n → Val context .real)

/-- An item's likelihood of its observation at the value at the head. -/
def itemLikelihood (observation : Val context .real) : Val (.real :: context) .nnreal :=
  PitmanYor.itemWeight.subst (PitmanYor.itemSite (observation.weaken .real) (.var .head)
    (likelihoodVariance.weaken .real))

/-- The urn, the table of means as a memo block after it, and the view. -/
def viewed : Code context .sfin (.product (.list .nat) (.list .real)) :=
  Phrase.bind (left := .sfin) (right := .sfin)
    ((block priorVariance likelihoodVariance observations).joint (urnUpTo (PitmanYor.choose horizon) n))
    (.lift (.ret view))

theorem ofFn_eq_map : List.ofFn observations = (List.finRange n).map observations := by
  apply List.ext_getElem <;> simp

variable {priorVariance likelihoodVariance observations}
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include likelihoodI in
theorem itemLikelihood_interpretable {observation : Val context .real} (observationI : Interpretable observation) :
    Interpretable (itemLikelihood likelihoodVariance observation) :=
  itemCall_interpretable (observationI.rename _) (by parts) (likelihoodI.rename _)

include priorI likelihoodI observationsI in
theorem viewed_interpretable : Interpretable (viewed horizon priorVariance likelihoodVariance observations) :=
  ⟨⟨urnUpTo_interpretable (PitmanYor.choose_interpretable horizon) n,
    MemoBlock.source_interpretable (block_ready priorI likelihoodI observationsI)⟩, view_interpretable⟩

include priorI likelihoodI observationsI in
theorem mapped_ready :
    (PitmanYor.chain horizon priorVariance likelihoodVariance).Ready ((List.finRange n).map observations) :=
  PitmanYor.chain_ready horizon priorI likelihoodI _ fun _ member => by
    obtain ⟨item, _, same⟩ := List.mem_map.mp member
    exact same ▸ observationsI item

include priorI likelihoodI observationsI in
theorem mixture_interpretable :
    Interpretable (PitmanYor.mixture horizon priorVariance likelihoodVariance (List.ofFn observations)) := by
  rw [PitmanYor.mixture, ofFn_eq_map]
  exact MemoChain.source_interpretable (mapped_ready horizon priorI likelihoodI observationsI)

include likelihoodI in
/-- The item's likelihood reads as the Gaussian density of its observation. -/
theorem itemLikelihood_apply {observation : Val context .real} (observationI : Interpretable observation)
    (interpretable : Interpretable (itemLikelihood likelihoodVariance observation)) (value : (space .real).Carrier)
    (outer : (environment context).Carrier) :
    interpret (itemLikelihood likelihoodVariance observation) interpretable (value, outer) =
      Analysis.Gaussian.density value (interpret likelihoodVariance likelihoodI outer).val
        (interpret observation observationI outer) := by
  refine (itemWeight_call _ _ _ (observationI.rename _) (by parts) (likelihoodI.rename _) _ _).trans ?_
  rw [interpret_rename_at observation observationI (Renaming.weaken .real) _ (value, outer) outer fun _ => rfl,
    interpret_rename_at likelihoodVariance likelihoodI (Renaming.weaken .real) _ (value, outer) outer fun _ => rfl]
  rfl

include likelihoodI observationsI in
/-- The block's score reads as the same density. -/
theorem blockScore_apply (ready : (block priorVariance likelihoodVariance observations).Ready) (item : Fin n)
    (value : (space .real).Carrier) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret ((block priorVariance likelihoodVariance observations).score item) (ready.score item)
        (value, (assignment, outer)) =
      Analysis.Gaussian.density value (interpret likelihoodVariance likelihoodI outer).val
        (interpret (observations item) (observationsI item) outer) := by
  refine (itemWeight_call _ _ _ ((observationsI item).rename _) (by parts) (likelihoodI.rename _) _ _).trans ?_
  rw [interpret_rename_at (observations item) (observationsI item) beneathValue _ (value, (assignment, outer)) outer
      fun _ => rfl,
    interpret_rename_at likelihoodVariance likelihoodI beneathValue _ (value, (assignment, outer)) outer fun _ => rfl]
  rfl

include likelihoodI in
/-- A step of the mixture scores the item's likelihood at the mean read and
appends the chosen label. -/
theorem next_law {observation : Val context .real} (observationI : Interpretable observation)
    (nextI : Interpretable (PitmanYor.next likelihoodVariance observation)) (value : (space .real).Carrier)
    (choice : (space (.product .nat .unit)).Carrier) (seating : List Nat) (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (PitmanYor.next likelihoodVariance observation) nextI
        (value, (choice, (seating, outer)))) =
      SFinite.scale _ (Real.ENNReal.finite (interpret (itemLikelihood likelihoodVariance observation)
          (itemLikelihood_interpretable likelihoodI observationI) (value, outer)),
        SFinite.pure _ (seating ++ ([choice.1] : List Nat))) := by
  have bound : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
      (Phrase.score (PitmanYor.itemScore likelihoodVariance observation))
      (Phrase.lift (Phrase.ret PitmanYor.seatedNext))) := nextI
  have appended := interpret_appendAt (context := .unit :: .real :: .product .nat .unit :: .list .nat :: context)
    (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var (.tail (.tail .head)))) (by trivial) (by trivial)
    bound.2 ((), (value, (choice, (seating, outer))))
  have weight : interpret (PitmanYor.itemScore likelihoodVariance observation) bound.1
      (value, (choice, (seating, outer))) = interpret (itemLikelihood likelihoodVariance observation)
        (itemLikelihood_interpretable likelihoodI observationI) (value, outer) := by
    have observation₁ := observationI.rename (Renaming.weaken (.list .nat))
    have observation₂ := observation₁.rename (Renaming.weaken (.product .nat .unit))
    have variance₁ := likelihoodI.rename (Renaming.weaken (.list .nat))
    have variance₂ := variance₁.rename (Renaming.weaken (.product .nat .unit))
    refine (itemWeight_call _ _ _ (observation₂.rename _) (by parts) (variance₂.rename _) bound.1 _).trans ?_
    rw [itemLikelihood_apply likelihoodI observationI,
      interpret_rename_at _ observation₂ (Renaming.weaken .real) _ _ (choice, (seating, outer)) fun _ => rfl,
      interpret_rename_at _ observation₁ (Renaming.weaken _) _ _ (seating, outer) fun _ => rfl,
      interpret_rename_at _ observationI (Renaming.weaken _) _ _ outer fun _ => rfl,
      interpret_rename_at _ variance₂ (Renaming.weaken .real) _ _ (choice, (seating, outer)) fun _ => rfl,
      interpret_rename_at _ variance₁ (Renaming.weaken _) _ _ (seating, outer) fun _ => rfl,
      interpret_rename_at _ likelihoodI (Renaming.weaken _) _ _ outer fun _ => rfl]
    rfl
  change Laws.embed .sfin _ (interpret (Phrase.bind (left := .sfin) (right := .sfin)
      (Phrase.score (PitmanYor.itemScore likelihoodVariance observation))
      (Phrase.lift (Phrase.ret PitmanYor.seatedNext))) bound (value, (choice, (seating, outer)))) = _
  rw [interpret_score_bind _ _ bound, interpret_lift_ret, weight]
  exact congrArg (fun list => SFinite.scale (space (.list .nat)) (_, SFinite.pure _ list)) appended

include priorI likelihoodI observationsI in
/-- Appendix D's mixture is the urn of the seat weights, then the table of means
as a memo block, then the view. -/
theorem mixture_joint (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret (PitmanYor.mixture horizon priorVariance likelihoodVariance (List.ofFn observations))
        (mixture_interpretable horizon priorI likelihoodI observationsI) outer) =
      Laws.embed .sfin _ (interpret (viewed horizon priorVariance likelihoodVariance observations)
        (viewed_interpretable horizon priorI likelihoodI observationsI) outer) := by
  have ready := mapped_ready horizon priorI likelihoodI observationsI
  have chooserI := PitmanYor.choose_interpretable (context := context) horizon
  have scoreI : ∀ item, Interpretable (itemLikelihood likelihoodVariance (observations item)) :=
    fun item => itemLikelihood_interpretable likelihoodI (observationsI item)
  have blockReady := block_ready priorI likelihoodI observationsI
  refine (congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_eq_of
    (congrArg (PitmanYor.chain horizon priorVariance likelihoodVariance).source (ofFn_eq_map observations)) _
    (MemoChain.source_interpretable ready))).trans ((source_urnFirst chooserI scoreI ready
      (fun outer => congrArg (fun law => Laws.embed .sfin _ (law outer)) (interpret_lift_ret _ ready.start))
      (fun _ _ => rfl) (fun item => next_law likelihoodI (observationsI item) _) outer).trans ?_)
  exact urnFirst_joint (m := PitmanYor.chain horizon priorVariance likelihoodVariance)
    (b := block priorVariance likelihoodVariance observations) (chooser := PitmanYor.choose horizon)
    (score := itemLikelihood likelihoodVariance) (inputs := observations) (view := view) chooserI scoreI ready
    blockReady view_interpretable rfl
    (fun _ _ _ => Measure.Pi.massProduct_congr fun item _ => by
      rw [itemLikelihood_apply likelihoodI (observationsI item), blockScore_apply likelihoodI observationsI blockReady])
    (fun table assignment outer => (PitmanYor.observe_apply _ _ _ _).trans (view_returned table assignment outer).symm)
    (viewed_interpretable horizon priorI likelihoodI observationsI) outer

end Mixture

end RePPL.Examples.CollapsedFilter
