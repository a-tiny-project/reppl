import RePPL.Examples.Gaussian
import RePPL.Examples.PitmanYor
import RePPL.Distributions.Categorical.Law
import RePPL.Ch.HigherOrder.MemoChain.Observe
import RePPL.Ch.HigherOrder.Conservativity
import RePPL.Ag.Memo.Chain
import RePPL.Ag.Templates.Prefixes
import RePPL.Ag.Templates.ExactBlock

/-! # A Pitman–Yor mixture over memoized table means

The mixture seats one item per step. A step draws a lane from the seat weights
of the seating so far, reads the mean of the lane's table from a memo table of
Gaussian means, scores the item's likelihood at that mean, and appends the
lane's label to the seating. The constituents below are the fields of a memo
chain: `means`, `start`, `choose`, `next` and `observe`. None of them tests the
seating: each is total at every state, and a seating's validity is a property
of the chain from the empty start. `mixture_cached` states that the chain which
carries a keyed cache and returns its values has the mixture's law.

`observeCached` is the observation read from a keyed cache with no memo table.
-/

set_option autoImplicit false

namespace RePPL.Examples.PitmanYor

open RePPL.Ch
open RePPL.Distributions.Normal.Polar.Family (gaussian gaussianMeaning)

variable (n : Nat) {context : Ctx}

/-- The item's likelihood at a table's mean, read as a weight. -/
ch def itemWeight (observation : ℝ) (latent : ℝ) (variance : ℝ>0) ⊢ ℝ≥0 :=
  toNNReal (Distributions.Normal.likelihood observation latent variance)

/-- `itemWeight`'s arguments in a context. -/
def itemSite (observation latent : Val context .real) (variance : Val context .positive) :
    Substitution [.positive, .real, .real] context
  | _, .head => variance
  | _, .tail .head => latent
  | _, .tail (.tail .head) => observation

/-- Read the seating at the head of a longer context. -/
def seatingScope : Renaming [.list .nat] (.list .nat :: context)
  | _, .head => .head

/-- A table's mean: a draw from the prior at mean zero, whatever the key. -/
def means (priorVariance : Val context .positive) : Code (.nat :: context) .prob .real :=
  gaussian.subst (Gaussian.callSite (.pair (.real 0) (priorVariance.weaken .nat)))

/-- The empty seating. -/
def start : Code context .sfin (.list .nat) := .lift (.ret .listNil)

/-- Draw a lane from the seating's weights and read the table at its label. -/
def choose : Code (.list .nat :: context) .sfin (.product .nat .unit) :=
  .lift (Phrase.bind (left := .prob) (right := .prob)
    (Distributions.Categorical.code (n + 1) ((seatWeights n).rename seatingScope))
    (.ret (.pair (.tensorIndex (laneLabels n) (.var .head)) .unit)))

/-- The item's weight at the mean read. The context holds the mean, the choice
and the seating. -/
def itemScore (likelihoodVariance : Val context .positive) (observation : Val context .real) :
    Val (.real :: .product .nat .unit :: .list .nat :: context) .nnreal :=
  itemWeight.subst (itemSite (((observation.weaken _).weaken _).weaken _) (.var .head)
    (((likelihoodVariance.weaken _).weaken _).weaken _))

/-- The seating with the chosen label appended, beneath the score's unit. -/
def seatedNext :
    Val (.unit :: .real :: .product .nat .unit :: .list .nat :: context) (.list .nat) :=
  HigherOrder.appendAt (.var (.tail (.tail (.tail .head))))
    (.projectFirst (.var (.tail (.tail .head))))

/-- Score the item at the mean read and append the chosen label. -/
def next (likelihoodVariance : Val context .positive) (observation : Val context .real) :
    Code (.real :: .product .nat .unit :: .list .nat :: context) .sfin (.list .nat) :=
  Phrase.bind (left := .sfin) (right := .sfin)
    (.score (itemScore likelihoodVariance observation)) (.lift (.ret seatedNext))

/-- A list of labels without the label bound beneath it. -/
def withoutLabel : Val (.list .nat :: .nat :: context) (.list .nat) :=
  .listFold (.lam (.lam (.ite (.natEq (.var (.tail .head)) (.var (.tail (.tail (.tail .head)))))
    (.var .head) (.listCons (.var (.tail .head)) (.var .head))))) .listNil (.var .head)

/-- The seating's distinct labels, in the order they were first used. -/
def labels : Val (.list .nat :: context) (.list .nat) :=
  .listFold (.lam (.lam (.listCons (.var (.tail .head)) withoutLabel))) .listNil (.var .head)

/-- The seating and the table's means at its labels, in first-use order. -/
def observe : Val (.list .nat :: .arrow .nat .real :: context)
    (.product (.list .nat) (.list .real)) :=
  .pair (.var .head) (.listFold (.lam (.lam (.listCons
    (.app (.var (.tail (.tail (.tail .head)))) (.var (.tail .head))) (.var .head))))
    .listNil labels)

/-- The seating and the cache's values in order, with no memo table. -/
def observeCached : Val (.product (.list .nat) (HigherOrder.cacheTy .real) :: context)
    (.product (.list .nat) (.list .real)) :=
  .pair (.projectFirst (.var .head))
    (.listFold (.lam (.lam (.listCons (.projectSecond (.var (.tail .head))) (.var .head))))
      .listNil (.projectSecond (.var .head)))

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

theorem start_interpretable : HigherOrder.Interpretable (start (context := context)) := by parts

theorem choose_interpretable : HigherOrder.Interpretable (choose n (context := context)) :=
  ⟨Distributions.Categorical.code_interpretable
    ((HigherOrder.Interpretable.of_pure (seatWeights_pure n)).rename seatingScope), by parts⟩

theorem observeCached_interpretable :
    HigherOrder.Interpretable (observeCached (context := context)) := by parts

/-- The prior draw reads as a law because its kernel reading does. -/
theorem means_interpretable {priorVariance : Val context .positive}
    (varianceI : HigherOrder.Interpretable priorVariance) :
    HigherOrder.Interpretable (means priorVariance) := by
  obtain ⟨loopI, _⟩ := HigherOrder.interpret_conservative gaussianMeaning
  exact loopI.subst _ fun boundVar => by
    cases boundVar with
    | head => exact ⟨trivial, varianceI.rename _⟩
    | tail rest => exact nomatch rest

theorem next_interpretable {likelihoodVariance : Val context .positive}
    {observation : Val context .real} (varianceI : HigherOrder.Interpretable likelihoodVariance)
    (observationI : HigherOrder.Interpretable observation) :
    HigherOrder.Interpretable (next likelihoodVariance observation) := by
  refine ⟨?_, HigherOrder.appendAt_interpretable (by trivial) (by trivial)⟩
  unfold itemScore
  exact (HigherOrder.Interpretable.of_pure (phrase := itemWeight) rfl).subst _ fun boundVar => by
    cases boundVar with
    | head => exact ((varianceI.rename _).rename _).rename _
    | tail rest => cases rest with
      | head => exact trivial
      | tail rest => cases rest with
        | head => exact ((observationI.rename _).rename _).rename _
        | tail rest => exact nomatch rest

theorem observe_interpretable : HigherOrder.Interpretable (observe (context := context)) := by
  parts

/-! ### The seating's labels in first-use order -/

/-- A seating's distinct labels, in the order they were first used. -/
def firstUse : List Nat → List Nat
  | [] => []
  | label :: seating => label :: (firstUse seating).filter (fun other => decide (other ≠ label))

/-- Seating one more item adds its label when the label is new. -/
theorem firstUse_append (label : Nat) : ∀ seating : List Nat,
    firstUse (seating ++ [label]) =
      if label ∈ firstUse seating then firstUse seating else firstUse seating ++ [label]
  | [] => by simp [firstUse]
  | head :: seating => by
      have step := firstUse_append label seating
      by_cases held : label ∈ firstUse seating <;> by_cases same : label = head
      · subst same
        simp [firstUse, step, held, List.mem_filter]
      · simp [firstUse, step, held, same, List.mem_filter]
      · subst same
        simp [firstUse, step, held, List.filter_append, List.mem_filter]
      · simp [firstUse, step, held, same, List.filter_append, List.mem_filter]

/-- First-use order lists each label once. -/
theorem firstUse_nodup : ∀ seating : List Nat, (firstUse seating).Nodup
  | [] => List.nodup_nil
  | label :: seating => by
      refine List.nodup_cons.mpr ⟨fun member => ?_, ?_⟩
      · simpa using (List.mem_filter.mp member).2
      · exact (firstUse_nodup seating).sublist (List.filter_sublist ..)

/-- A valid seating's labels in first-use order are its tables in order. -/
@[trust_claim] theorem firstUse_valid {seating : List Nat} (valid : Valid seating) :
    firstUse seating = List.range (tables seating) := by
  induction valid with
  | nil => rfl
  | @snoc seating label _ bound induction =>
      rw [firstUse_append, induction, tables_snoc]
      by_cases held : label < tables seating
      · rw [ite_eq_left (List.mem_range.mpr held), Nat.max_eq_left (by omega)]
      · have next : label = tables seating := by omega
        rw [ite_eq_right (by simpa using held), next, Nat.max_eq_right (by omega), List.range_succ]

theorem withoutLabel_apply
    (interpretable : HigherOrder.Interpretable (withoutLabel (context := context)))
    (rest : List Nat) (label : Nat) (input : (HigherOrder.environment context).Carrier) :
    HigherOrder.interpret withoutLabel interpretable (rest, (label, input)) =
      rest.filter (fun other => decide (other ≠ label)) := by
  refine (HigherOrder.interpret_listFold _ _ _ interpretable (rest, (label, input))).trans ?_
  show List.foldr (fun other kept => match Nat.beq other label with
    | true => kept
    | false => other :: kept) [] rest = _
  induction rest with
  | nil => rfl
  | cons other rest induction =>
      show (match Nat.beq other label with
        | true => List.foldr _ [] rest
        | false => other :: List.foldr _ [] rest) = _
      rw [induction]
      cases same : Nat.beq other label
      · exact (List.filter_cons_of_pos (by simpa using Nat.ne_of_beq_eq_false same)).symm
      · exact (List.filter_cons_of_neg (by simpa using Nat.eq_of_beq_eq_true same)).symm

theorem labels_apply (interpretable : HigherOrder.Interpretable (labels (context := context)))
    (seating : List Nat) (input : (HigherOrder.environment context).Carrier) :
    HigherOrder.interpret labels interpretable (seating, input) = firstUse seating := by
  refine (HigherOrder.interpret_listFold _ _ _ interpretable (seating, input)).trans ?_
  refine Eq.trans (b := List.foldr (fun label rest =>
    label :: rest.filter fun other => decide (other ≠ label)) [] seating) ?_ ?_
  · exact congrArg (fun step => List.foldr step [] seating) (funext fun label => funext fun rest =>
      congrArg (label :: ·)
        (withoutLabel_apply (context := .list .nat :: context) (by parts) rest label
          (seating, input)))
  · clear interpretable
    induction seating with
    | nil => rfl
    | cons label seating induction =>
        exact congrArg (fun rest => label :: rest.filter fun other => decide (other ≠ label))
          induction

theorem observe_apply (interpretable : HigherOrder.Interpretable (observe (context := context)))
    (seating : List Nat) (table : (HigherOrder.space (.arrow .nat .real)).Carrier)
    (input : (HigherOrder.environment context).Carrier) :
    HigherOrder.interpret observe interpretable (seating, (table, input)) =
      (seating, (firstUse seating).map fun key => table key) := by
  refine congrArg (Prod.mk seating) ?_
  refine (HigherOrder.interpret_listFold (context := .list .nat :: .arrow .nat .real :: context)
    _ _ _ _ (seating, (table, input))).trans ?_
  rw [labels_apply]
  show List.foldr (fun key rest => table key :: rest) [] (firstUse seating) = _
  generalize firstUse seating = keys
  induction keys with
  | nil => rfl
  | cons key keys induction => exact congrArg (table key :: ·) induction

theorem observeCached_apply
    (interpretable : HigherOrder.Interpretable (observeCached (context := context)))
    (seating : List Nat) (cache : HigherOrder.Cache .real)
    (input : (HigherOrder.environment context).Carrier) :
    HigherOrder.interpret observeCached interpretable ((seating, cache), input) =
      (seating, cache.map Prod.snd) := by
  refine congrArg (Prod.mk seating) ?_
  refine (HigherOrder.interpret_listFold
    (context := .product (.list .nat) (HigherOrder.cacheTy .real) :: context)
    _ _ _ _ ((seating, cache), input)).trans ?_
  show List.foldr (fun entry rest => entry.2 :: rest) [] cache = _
  induction cache with
  | nil => rfl
  | cons entry cache induction => exact congrArg (entry.2 :: ·) induction

/-- The mixture as a memo chain over its observations: one read of the table of
means per item. -/
def chain (priorVariance likelihoodVariance : Val context .positive) :
    HigherOrder.MemoChain context (Val context .real) .unit .real (.list .nat)
      (.product (.list .nat) (.list .real)) where
  body := means priorVariance
  start := start
  choose _ := choose n
  next := next likelihoodVariance
  observe := observe

/-- The Pitman–Yor mixture at horizon `n`: draw the table of means, seat each
observation in turn, and return the seating with the occupied tables' means. -/
def mixture (priorVariance likelihoodVariance : Val context .positive)
    (observations : List (Val context .real)) :
    Code context .sfin (.product (.list .nat) (.list .real)) :=
  (chain n priorVariance likelihoodVariance).source observations

/-- The chain's constituents read as laws whenever the variances and the
observations do. -/
theorem chain_ready {priorVariance likelihoodVariance : Val context .positive}
    (priorI : HigherOrder.Interpretable priorVariance)
    (likelihoodI : HigherOrder.Interpretable likelihoodVariance)
    (observations : List (Val context .real))
    (observationsI : ∀ observation ∈ observations, HigherOrder.Interpretable observation) :
    (chain n priorVariance likelihoodVariance).Ready observations :=
  ⟨means_interpretable priorI, .real, start_interpretable, fun _ _ => choose_interpretable n,
    fun observation member => next_interpretable likelihoodI (observationsI observation member),
    observe_interpretable⟩

/-! ### The cache alone carries the means -/

section Cached

open Problib Problib.QuasiBorel

/-- The cache's keys are the seating's labels in first-use order. -/
abbrev Seen (seating : List Nat) (cache : HigherOrder.Cache .real) : Prop :=
  cache.map Prod.fst = firstUse seating

/-- A read keeps the cache's keys at the seating's labels when the key read is
the label seated. -/
theorem Seen.step {seating : List Nat} {cache : HigherOrder.Cache .real}
    (holds : Seen seating cache) (key : Nat) (value : (HigherOrder.space .real).Carrier) :
    Seen (seating ++ [key]) (HigherOrder.cacheStep cache key value) :=
  (HigherOrder.cacheStep_keys cache key value).trans ((congrArg
    (fun held : List Nat => if key ∈ held then held else held ++ [key]) holds).trans
    (firstUse_append key seating).symm)

/-- The step's continuation seats the chosen label after the seating. -/
theorem next_seated {likelihoodVariance : Val context .positive} {observation : Val context .real}
    (nextI : HigherOrder.Interpretable (next likelihoodVariance observation))
    (value : (HigherOrder.space .real).Carrier)
    (choice : (HigherOrder.space (.product .nat .unit)).Carrier) (seating : List Nat)
    (input : (HigherOrder.environment context).Carrier) {after : List Nat → Prop}
    (here : after (seating ++ ([choice.1] : List Nat))) :
    SFinite.Concentrated (HigherOrder.interpret (next likelihoodVariance observation) nextI
      (value, (choice, (seating, input)))) after := by
  have bound : HigherOrder.Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
      (Phrase.score (itemScore likelihoodVariance observation))
      (Phrase.lift (Phrase.ret seatedNext))) := nextI
  intro _ first second agree
  refine HigherOrder.concentrated_bind_embed (left := .sfin) (right := .sfin) _ _ bound
    (value, (choice, (seating, input))) (fun point => ?_) first second agree
  have appended := HigherOrder.interpret_appendAt
    (context := .unit :: .real :: .product .nat .unit :: .list .nat :: context)
    (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var (.tail (.tail .head))))
    (by trivial) (by trivial) bound.2 (point, (value, (choice, (seating, input))))
  intro _ first second agree
  exact HigherOrder.concentrated_lift_ret seatedNext bound.2
    (point, (value, (choice, (seating, input)))) (holds := after) (appended ▸ here) first second
    agree

section Premises

variable {priorVariance likelihoodVariance : Val context .positive}
  {observations : List (Val context .real)}
  (ready : (chain n priorVariance likelihoodVariance).Ready observations)

/-- The start is seen: the empty seating with the empty cache. -/
theorem seen_start (input : (HigherOrder.environment context).Carrier) :
    SFinite.Concentrated (HigherOrder.interpret
      (chain n priorVariance likelihoodVariance).start ready.start input) (Seen · []) :=
  HigherOrder.concentrated_lift_ret (context := context) .listNil ready.start input
    (holds := (Seen · [])) rfl

/-- A step keeps the cache keyed by the seating's labels. -/
theorem seen_next (observation : Val context .real) (member : observation ∈ observations)
    (value : (HigherOrder.space .real).Carrier)
    (choice : (HigherOrder.space (.product .nat .unit)).Carrier)
    (seating : (HigherOrder.space (.list .nat)).Carrier) (cache : HigherOrder.Cache .real)
    (input : (HigherOrder.environment context).Carrier) (holds : Seen seating cache)
    (_ : ∀ held, HigherOrder.cacheRead cache choice.1 = .inl held → value = held) :
    SFinite.Concentrated (HigherOrder.interpret
      ((chain n priorVariance likelihoodVariance).next observation) (ready.next observation member)
      (value, (choice, (seating, input))))
      (Seen · (HigherOrder.cacheStep cache choice.1 value)) := by
  intro _ first second agree
  exact next_seated (ready.next observation member) value choice seating input
    (after := fun state => Seen state (HigherOrder.cacheStep cache choice.1 value))
    (Seen.step holds choice.1 value) first second agree

/-- At a seen state the observation reads only cached keys. -/
theorem seen_observe (seating : (HigherOrder.space (.list .nat)).Carrier)
    (cache : HigherOrder.Cache .real) (input : (HigherOrder.environment context).Carrier)
    (table : (HigherOrder.space (.arrow .nat .real)).Carrier) (holds : Seen seating cache) :
    HigherOrder.interpret (chain n priorVariance likelihoodVariance).observe ready.observe
        (seating, (HigherOrder.overlay cache table, input)) =
      HigherOrder.interpret observeCached observeCached_interpretable ((seating, cache), input) :=
  (observe_apply ready.observe seating (HigherOrder.overlay cache table) input).trans
    ((congrArg (Prod.mk seating)
      ((congrArg (List.map fun key => HigherOrder.overlay cache table key) holds).symm.trans
        (HigherOrder.overlay_keys (holds ▸ firstUse_nodup seating) table))).trans
      (observeCached_apply observeCached_interpretable seating cache input).symm)

end Premises

/-- The chain that carries a keyed cache of means and returns the cache's
values, with no memo table, has the mixture's law. It holds for every list of
observations, with no premise on a seating. -/
@[trust_claim] theorem mixture_cached {priorVariance likelihoodVariance : Val context .positive}
    (priorI : HigherOrder.Interpretable priorVariance)
    (likelihoodI : HigherOrder.Interpretable likelihoodVariance)
    (observations : List (Val context .real))
    (observationsI : ∀ observation ∈ observations, HigherOrder.Interpretable observation) :
    HigherOrder.interpret
        ((chain n priorVariance likelihoodVariance).cached observeCached observations)
        (HigherOrder.MemoChain.cached_interpretable
          (chain_ready n priorI likelihoodI observations observationsI)
          observeCached_interpretable) =
      HigherOrder.interpret (mixture n priorVariance likelihoodVariance observations)
        (HigherOrder.MemoChain.source_interpretable
          (chain_ready n priorI likelihoodI observations observationsI)) :=
  have ready := chain_ready n priorI likelihoodI observations observationsI
  HigherOrder.MemoChain.memChain_observe observations ready observeCached
    observeCached_interpretable Seen (seen_start n ready) (seen_next n ready) (seen_observe n ready)

/-! ### The states the chain reaches -/

/-- The weights the chooser reads at a seating are the seating's weights. -/
theorem choose_weights
    (interpretable : HigherOrder.Interpretable
      ((seatWeights n).rename (seatingScope (context := context))))
    (seating : List Nat) (input : (HigherOrder.environment context).Carrier) (lane : Lane n) :
    HigherOrder.interpret ((seatWeights n).rename seatingScope) interpretable (seating, input)
      lane = weightsAt n seating lane := by
  rw [HigherOrder.interpret_rename_at (seatWeights n)
    (HigherOrder.Interpretable.of_pure (seatWeights_pure n)) seatingScope interpretable
    (seating, input) (seating, ()) (fun boundVar => by
      cases boundVar with | head => rfl | tail rest => cases rest)]
  exact HigherOrder.meaning_related (seatWeights n) (seatWeights_pure n) (seating, ())
    (seating, ()) ⟨by induction seating with
      | nil => exact .nil
      | cons head tail rest => exact .cons rfl rest, trivial⟩ lane

/-- From a valid seating the chooser draws only labels that keep it valid. -/
theorem choose_valid {seating : List Nat} (valid : Valid seating)
    (chooseI : HigherOrder.Interpretable (choose n (context := context)))
    (input : (HigherOrder.environment context).Carrier) :
    SFinite.Concentrated (HigherOrder.interpret (choose n) chooseI (seating, input))
      fun choice => Valid (seating ++ ([choice.1] : List Nat)) := by
  intro _ first second agree
  refine Distributions.Categorical.lift_support ((seatWeights n).rename seatingScope)
    (.ret (.pair (.tensorIndex (laneLabels n) (.var .head)) .unit)) chooseI (seating, input)
    (weightsAt n seating) (fun lane => choose_weights n _ seating input lane)
    (fun zero => seatWeights_zero valid ((⟨0, Nat.succ_pos n⟩, ()) : Lane n) rfl
      (Problib.Inference.weight_eq_zero (lanes := Semantics.indexLanes (n + 1))
        (draws := fun lane => ((), weightsAt n seating lane)) zero _))
    (fun lane supported => ?_) first second agree
  show SFinite.Concentrated (HigherOrder.Laws.embed .prob
    (HigherOrder.space (.product .nat .unit))
    (HigherOrder.Laws.unit .prob _ (lane.1.val, ()))) _
  rw [HigherOrder.Laws.embed_unit]
  intro _ first second agree
  exact SFinite.concentrated_pure _ (seatWeights_valid valid lane supported) first second agree

/-- A state after `count` items: that many labels in a valid seating, and the
cache keyed by them. -/
abbrev Reached (count : Nat) (state : List Nat × HigherOrder.Cache .real) : Prop :=
  state.1.length = count ∧ Valid state.1 ∧ Seen state.1 state.2

/-- A chain over seatings reaches only valid seatings with a cache keyed by
their labels, one label per item, when its start is empty, its chooser keeps a
valid seating valid, and its continuation seats the chosen label. -/
theorem reached_of {input : Type} {observed : Ty}
    (m : HigherOrder.MemoChain context input .unit .real (.list .nat) observed)
    (inputs : List input) (ready : m.Ready inputs)
    (x : (HigherOrder.environment context).Carrier)
    (start : SFinite.Concentrated (HigherOrder.interpret m.start ready.start x) (· = []))
    (chooses : ∀ y (member : y ∈ inputs) (seating : List Nat), Valid seating →
      SFinite.Concentrated (HigherOrder.interpret (m.choose y) (ready.choose y member)
        (seating, x)) fun choice => Valid (seating ++ ([choice.1] : List Nat)))
    (seats : ∀ y (member : y ∈ inputs) (value : (HigherOrder.space .real).Carrier)
      (choice : (HigherOrder.space (.product .nat .unit)).Carrier) (seating : List Nat)
      (after : List Nat → Prop), after (seating ++ ([choice.1] : List Nat)) →
      SFinite.Concentrated (HigherOrder.interpret (m.next y) (ready.next y member)
        (value, (choice, (seating, x)))) after) :
    SFinite.Concentrated (HigherOrder.interpret
      (HigherOrder.chainCode m.targetStep inputs m.targetStart)
      (HigherOrder.chainCode_interpretable _ inputs _
        (HigherOrder.MemoChain.targetStart_interpretable ready)
        (HigherOrder.MemoChain.steps_interpretable ready)) x)
      (Reached inputs.length) := by
  intro _ first second agree
  refine HigherOrder.chainCode_concentrated m.targetStep x inputs m.targetStart
    (HigherOrder.MemoChain.targetStart_interpretable ready)
    (HigherOrder.MemoChain.steps_interpretable ready) Reached ?_
    (fun y member count state held => ?_) first second agree
  · rw [show HigherOrder.interpret m.targetStart
        (HigherOrder.MemoChain.targetStart_interpretable ready) x = _ from
      HigherOrder.interpret_bind_embed (left := .sfin) (right := .prob) m.start
        (.ret (.pair (.var .head) .listNil))
        (HigherOrder.MemoChain.targetStart_interpretable ready) x]
    intro _ first second agree
    refine SFinite.concentrated_bind_on _ _ ?_ first second agree
    intro _ first second agree
    refine start first second fun state same => agree state ?_
    subst same
    show SFinite.Concentrated (HigherOrder.Laws.embed .prob
      (HigherOrder.space (HigherOrder.Carried (.list .nat) .real))
      (HigherOrder.Laws.unit .prob _ ([], []))) _
    rw [HigherOrder.Laws.embed_unit]
    intro _ first second agree
    exact SFinite.concentrated_pure _ ⟨rfl, .nil, rfl⟩ first second agree
  · obtain ⟨seating, cache⟩ : List Nat × HigherOrder.Cache .real := state
    intro _ first second agree
    exact m.targetStep_concentrated ready.body y (ready.choose y member) (ready.next y member)
      seating cache x (good := fun choice => Valid (seating ++ ([choice.1] : List Nat)))
      (by
        intro _ first second agree
        exact chooses y member seating held.2.1 first second agree)
      (fun choice value kept => by
        intro _ first second agree
        exact seats y member value choice seating
          (fun state => Reached (count + 1) (state, HigherOrder.cacheStep cache choice.1 value))
          ⟨List.length_append.trans (congrArg (· + 1) held.1), kept,
            Seen.step held.2.2 choice.1 value⟩ first second agree)
      first second agree

/-- From the empty start, every state the cached mixture reaches holds one label
per observation in a valid seating, and a cache keyed by its labels. -/
theorem chain_reached {priorVariance likelihoodVariance : Val context .positive}
    (priorI : HigherOrder.Interpretable priorVariance)
    (likelihoodI : HigherOrder.Interpretable likelihoodVariance)
    (observations : List (Val context .real))
    (observationsI : ∀ observation ∈ observations, HigherOrder.Interpretable observation)
    (input : (HigherOrder.environment context).Carrier) :
    SFinite.Concentrated (HigherOrder.interpret
      (HigherOrder.chainCode (chain n priorVariance likelihoodVariance).targetStep observations
        (chain n priorVariance likelihoodVariance).targetStart)
      (HigherOrder.chainCode_interpretable _ observations _
        (HigherOrder.MemoChain.targetStart_interpretable
          (chain_ready n priorI likelihoodI observations observationsI))
        (HigherOrder.MemoChain.steps_interpretable
          (chain_ready n priorI likelihoodI observations observationsI))) input)
      (Reached observations.length) := by
  have ready := chain_ready n priorI likelihoodI observations observationsI
  intro _ first second agree
  refine reached_of (chain n priorVariance likelihoodVariance) observations ready input
    (HigherOrder.concentrated_lift_ret (context := context) .listNil ready.start input
      (holds := (· = [])) rfl)
    (fun observation member seating valid => by
      intro _ first second agree
      exact choose_valid n valid (ready.choose observation member) input first second agree)
    (fun observation member value choice seating after here => by
      intro _ first second agree
      exact next_seated (ready.next observation member) value choice seating input here first
        second agree)
    first second agree

end Cached

/-! ### The filter over an open step -/

section Filter

open Problib.Measure RePPL.Ch.Semantics RePPL.Ag RePPL.Ag.Continuous RePPL.Ag.Templates

theorem stateType : FirstOrder (HigherOrder.Carried (.list .nat) .real) :=
  FirstOrder.of_isSome rfl

theorem observedType : FirstOrder (.product (.list .nat) (.list .real)) :=
  FirstOrder.of_isSome rfl

variable {α : Type} {source : Space α} {environment : FirstOrderContext context}
  {encoding : Encoding source environment} {count : Nat} [NeZero count]
  {priorVariance likelihoodVariance : Val context .positive}

/-- The observation as a pure value, its evidence from the builder alone. -/
noncomputable def observation :
    ChurchValue (FirstOrderContext.cons stateType environment) observedType :=
  ⟨observeCached, (ValueEvidence.build? _ _ observeCached).reconstruct
    (buildablePremise observeCached rfl _ _)⟩

/-- The first cached state at unit weight: the empty seating, then the empty
cache beside it. -/
noncomputable def first : Encoded.ChurchWeightedSamplerAnswer source environment stateType
    (chain n priorVariance likelihoodVariance).targetStart encoding :=
  weightedMapAnswer (currentType := .list .nat) (liftWeighted (by derive))
    (.pair (.var .head) .listNil)

/-- The filter for the mixture over any properly weighted step: sequential
Monte Carlo along the cached chain, each lane observed through its cache. This
unit establishes the composition. The step's answer is the caller's. -/
@[trust_claim] noncomputable def filter
    (priorI : HigherOrder.Interpretable priorVariance)
    (likelihoodI : HigherOrder.Interpretable likelihoodVariance)
    (observations : List (Val context .real))
    (observationsI : ∀ observation ∈ observations, HigherOrder.Interpretable observation)
    (extend : ∀ observation ∈ observations, Encoded.ChurchWeightedStepAnswer source environment
      stateType stateType ((chain n priorVariance likelihoodVariance).targetStep observation)
      encoding)
    (nonempty : 0 < observations.length) :
    Encoded.ChurchWeightedPopulationAnswer source environment observedType count
      (mixture n priorVariance likelihoodVariance observations) encoding :=
  have ready := chain_ready n priorI likelihoodI observations observationsI
  let extendAttached : ∀ item : {observation // observation ∈ observations},
      Encoded.ChurchWeightedStepAnswer source environment stateType stateType
        ((chain n priorVariance likelihoodVariance).targetStep item.1) encoding :=
    fun item => extend item.1 item.2
  let attached : Encoded.ChurchWeightedPopulationAnswer source environment stateType count
      (Templates.chain (chain n priorVariance likelihoodVariance).targetStart
        (fun item => (chain n priorVariance likelihoodVariance).targetStep item.1)
        observations.attach) encoding :=
    prefixSMC (first n) extendAttached none (by rw [List.length_attach]; exact nonempty)
  have same : Templates.chain (chain n priorVariance likelihoodVariance).targetStart
      (fun item : {observation // observation ∈ observations} =>
        (chain n priorVariance likelihoodVariance).targetStep item.1) observations.attach =
      Templates.chain (chain n priorVariance likelihoodVariance).targetStart
        (chain n priorVariance likelihoodVariance).targetStep observations :=
    Templates.chain_attach _ _ _
  let population : Encoded.ChurchWeightedPopulationAnswer source environment stateType count
      (Templates.chain (chain n priorVariance likelihoodVariance).targetStart
        (chain n priorVariance likelihoodVariance).targetStep observations) encoding :=
    Answer.retarget same attached
  memAdaptiveCached observations ready observeCached observeCached_interpretable Seen
    (seen_start n ready) (seen_next n ready) (seen_observe n ready)
    (observed (observation (environment := environment)) population)

/-- With no observation the filter is the first state's population, resampled
once and observed: the same answer type at the empty list. -/
@[trust_claim] noncomputable def unobserved
    (priorI : HigherOrder.Interpretable priorVariance)
    (likelihoodI : HigherOrder.Interpretable likelihoodVariance) :
    Encoded.ChurchWeightedPopulationAnswer source environment observedType count
      (mixture n priorVariance likelihoodVariance []) encoding :=
  have ready := chain_ready n priorI likelihoodI [] (fun _ member => nomatch member)
  memAdaptiveCached [] ready observeCached observeCached_interpretable Seen
    (seen_start n ready) (seen_next n ready) (seen_observe n ready)
    (observed (observation (environment := environment))
      (smc (first n (encoding := encoding))
        (resample (law_meaning (first n (source := source) (encoding := encoding))))))

end Filter

/-! ### The filter as a program

`filter`'s exhibit written out over its steps' samplers, so a caller can lower
and run what the answer delivers. -/

section Program

open RePPL.Ag RePPL.Ag.Continuous

/-- The state a lane carries: the seating and the keyed cache. -/
abbrev Seated : Ty := HigherOrder.Carried (.list .nat) .real

/-- What a lane is observed as: the seating and the occupied tables' means. -/
abbrev Observed : Ty := .product (.list .nat) (.list .real)

/-- A step's sampler: the next state and its weight, from the state. -/
abbrev StepProgram (context : Ctx) : Type :=
  Code (Seated :: context) .prob (.product Seated .nnreal)

variable (count : Nat) [NeZero count]

/-- The first state's draw at unit weight: the empty seating, the empty cache. -/
def firstProgram : Code context .prob (.product Seated .nnreal) :=
  Weighted.weightedMap (weightedProgram (.ret .listNil) (.nnrat 1)) (.pair (.var .head) .listNil)

/-- One item's move: resample, then extend every lane by the step's sampler. -/
def moveProgram (step : StepProgram context) :
    Code (populationTy count Seated :: context) .prob (populationTy count Seated) :=
  thenProgram (resampleProgram count) (laneProgram count (Weighted.reweightCode step))

/-- The moves of one item and of those after it, in order. -/
def movesProgram (step : StepProgram context) : List (StepProgram context) →
    Code (populationTy count Seated :: context) .prob (populationTy count Seated)
  | [] => moveProgram count step
  | next :: rest => thenProgram (moveProgram count step) (movesProgram next rest)

/-- The filter's program over one step's sampler and those after it: the first
state in every lane, one move an item, and every lane observed through its
cache. `filter`'s exhibit is this program at its steps' exhibits. -/
def filterProgram (step : StepProgram context) (rest : List (StepProgram context)) :
    Code context .prob (populationTy count Observed) :=
  Phrase.bind (left := .prob) (right := .prob) (Phrase.bind (left := .prob) (right := .prob)
    (replicateProgram count firstProgram) (movesProgram count step rest))
    (lanewiseProgram count observeCached)

/-- A run's summary of a population: its mean weight, and the lengths of its
lanes' seatings added up. It is not part of what `filter` delivers. -/
def runSummary : Val (populationTy count Observed :: context) (.product .nnreal .real) :=
  .pair (meanWeightValue count) (.reduce .sum .real (.tabulate (.listFold
    (.lam (.lam (.realAdd (.var .head) (.real 1)))) (.real 0)
    (.projectFirst (.projectFirst (.tensorIndex (.var (.tail .head)) (.var .head)))))))

/-- The filter's program followed by the run's summary, whose two scalars are
what a native caller reads. The summary is the caller's, not the answer's. -/
def filterRun (step : StepProgram context) (rest : List (StepProgram context)) :
    Code context .prob (.product .nnreal .real) :=
  Phrase.bind (left := .prob) (right := .prob) (filterProgram count step rest)
    (.ret (runSummary count))

end Program

end RePPL.Examples.PitmanYor
