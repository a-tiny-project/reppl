import RePPL.Examples.PitmanYorFilter
import RePPL.Ag.Memo.Collapse

set_option autoImplicit false

/-! # The Gaussian certificate at one key

A key's state is the Normal parameters of its mean and the evidence so far.
Each item the assignment sends to the key updates the state by one conjugate
step: the posterior parameters after its observation, and the evidence times
its predictive density. The prior scored by the items' likelihoods is the final
evidence times the Normal law at the final parameters, at every number of
items, because each step is `unnormalizedPosterior_apply`.
-/

namespace RePPL.Examples.CollapsedFilter

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ag
open Problib Problib.QuasiBorel
open RePPL.Distributions.Normal.Polar.Family (gaussian gaussianMeaning gaussian_law_at)

/-- Closes `Interpretable` goals whose leaves are the hypotheses or `True`. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-- A call of `gaussian` reads as the Normal law at its argument. -/
theorem gaussian_call_law {current : Ctx} (argument : Val current (.product .real .positive))
    (argumentI : Interpretable argument)
    (callI : Interpretable (gaussian.subst (Gaussian.callSite argument)))
    (input : (environment current).Carrier) :
    lawMeasure .prob .real (interpret (gaussian.subst (Gaussian.callSite argument)) callI input) =
      Distributions.Normal.kernel (Distributions.Normal.decode (interpret argument argumentI input)) := by
  obtain ⟨gaussianI, law⟩ := interpret_conservative gaussianMeaning
  rw [interpret_subst_at gaussian gaussianI _ (fun boundVar => by
      cases boundVar with
      | head => exact argumentI
      | tail rest => exact nomatch rest) callI input (interpret argument argumentI input, ())
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest => exact nomatch rest), law]
  exact gaussian_law_at _

/-- A call of `gaussian` at any substitution reads as the Normal law at the
substituted argument. -/
theorem gaussian_subst_law {current : Ctx} (substitution : Ch.Substitution [.product .real .positive] current)
    (images : SubstitutionInterpretable substitution) (callI : Interpretable (gaussian.subst substitution))
    (input : (environment current).Carrier) :
    lawMeasure .prob .real (interpret (gaussian.subst substitution) callI input) =
      Distributions.Normal.kernel (Distributions.Normal.decode
        (interpret (substitution .head) (images .head) input)) := by
  obtain ⟨gaussianI, law⟩ := interpret_conservative gaussianMeaning
  rw [interpret_subst_at gaussian gaussianI substitution images callI input
      (interpret (substitution .head) (images .head) input, ())
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest => exact nomatch rest), law]
  exact gaussian_law_at _

open Problib.Real Problib.Real.Construction.Dedekind Problib.Analysis in
/-- The item weight reads as the Gaussian density of the observation. -/
theorem itemWeight_apply (itemI : Interpretable PitmanYor.itemWeight)
    (variance : (space .positive).Carrier) (latent observation : (space .real).Carrier) :
    interpret PitmanYor.itemWeight itemI (variance, latent, observation, ()) =
      Analysis.Gaussian.density latent variance.val observation := by
  have evaluated := toAtomic_interpret_ofAtomic
    (Semantics.FirstOrderContext.cons .positive (Semantics.FirstOrderContext.cons .real
      (Semantics.FirstOrderContext.cons (context := []) .real True.intro))) .nnreal PitmanYor.itemWeight rfl itemI
    (variance, latent, observation, ())
  refine evaluated.trans ?_
  apply Real.NNReal.ext
  rw [Analysis.Gaussian.density_toReal]
  show div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) variance.val) pi))).val =
    div _ (sqrt (NNReal.ofReal (mul (mul (selection.ofRat 2) pi) variance.val))).toReal
  rw [mul_assoc, mul_comm variance.val pi, ← mul_assoc]
  rfl

/-- A call of `itemWeight` reads as the Gaussian density at its arguments. -/
theorem itemWeight_call {current : Ctx} (observation latent : Val current .real)
    (variance : Val current .positive) (observationI : Interpretable observation)
    (latentI : Interpretable latent) (varianceI : Interpretable variance)
    (callI : Interpretable (PitmanYor.itemWeight.subst (PitmanYor.itemSite observation latent variance)))
    (input : (environment current).Carrier) :
    interpret (PitmanYor.itemWeight.subst (PitmanYor.itemSite observation latent variance)) callI input =
      Analysis.Gaussian.density (interpret latent latentI input) (interpret variance varianceI input).val
        (interpret observation observationI input) := by
  have itemI : Interpretable PitmanYor.itemWeight := Interpretable.of_pure (phrase := PitmanYor.itemWeight) rfl
  rw [interpret_subst_at PitmanYor.itemWeight itemI _ (fun boundVar => by
      cases boundVar with
      | head => exact varianceI
      | tail rest => cases rest with
        | head => exact latentI
        | tail rest => cases rest with
          | head => exact observationI
          | tail rest => exact nomatch rest) callI input
      (interpret variance varianceI input, interpret latent latentI input,
        interpret observation observationI input, ())
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest => cases rest with
          | head => rfl
          | tail rest => cases rest with
            | head => rfl
            | tail rest => exact nomatch rest)]
  exact itemWeight_apply itemI _ _ _

/-! ### Iterated conjugacy -/

section Iterate

open Problib.Real Problib.Real.Construction.Dedekind Problib.Measure Problib.Measure.Measure
open Problib.Measure.Real
open RePPL.Distributions

/-- A key's state: the Normal parameters of its mean and the evidence so far. -/
abbrev State : Ty := .product (.product .real .positive) .nnreal

/-- The conjugate problem at a key's parameters, the likelihood variance and
one observation. -/
@[reducible] def problem (parameters : Normal.Typed) (variance : (space .positive).Carrier)
    (observation : Carrier) : Normal.Conjugate.Parameters :=
  ⟨((observation, parameters.1), (parameters.2.val, variance.val)), parameters.2.property, variance.property⟩

/-- One observation's step on a key's state: the posterior parameters, and the
evidence times the observation's predictive density. -/
noncomputable def update (variance : (space .positive).Carrier) (state : (space State).Carrier)
    (observation : Carrier) : (space State).Carrier :=
  ((Normal.Conjugate.posteriorMeanValue (problem state.1 variance observation),
      ⟨Normal.Conjugate.posteriorVarianceValue (problem state.1 variance observation),
        (Normal.Conjugate.posteriorParameters (problem state.1 variance observation)).property⟩),
    NNReal.mul state.2 (Normal.Conjugate.evidence (problem state.1 variance observation)))

/-- The step at an item with key `itemKey`: `update` when the item's key is
`key`, and the state otherwise. -/
noncomputable def updateAt (variance : (space .positive).Carrier) (observation : Carrier) (itemKey key : Nat)
    (state : (space State).Carrier) : (space State).Carrier :=
  if itemKey = key then update variance state observation else state

variable {n : Nat} (variance : (space .positive).Carrier) (observations : Fin n → Carrier)
  (keys : Fin n → Nat) (key : Nat)

/-- The state after the listed items the keys send to `key`, in order. -/
noncomputable def foldAt (items : List (Fin n)) (state : (space State).Carrier) : (space State).Carrier :=
  items.foldl (fun state item => updateAt variance (observations item) (keys item) key state) state

/-- The listed items' likelihood at a latent mean, over the items the keys send
to `key`. -/
noncomputable def likelihoodAt (items : List (Fin n)) (latent : Carrier) : ENNReal :=
  Pi.massProduct items fun item =>
    if keys item = key then ENNReal.finite (Analysis.Gaussian.density latent variance.val (observations item))
    else ENNReal.one

omit variance observations keys key in
theorem density_measurable (variance observation : Carrier) :
    ENNRealMeasurable borel fun latent => ENNReal.finite (Analysis.Gaussian.density latent variance observation) :=
  ENNRealMeasurable.comp (map := fun triple : (Carrier × Carrier) × Carrier =>
      ENNReal.finite (Analysis.Gaussian.density triple.1.1 triple.1.2 triple.2))
    (before := fun latent => ((latent, variance), observation)) Analysis.Gaussian.density_measurable
    (Space.pair_measurable (Space.pair_measurable (MeasurableMap.identity borel)
      (MeasurableMap.constant _ borel variance)) (MeasurableMap.constant _ borel observation))

theorem likelihoodAt_measurable (items : List (Fin n)) :
    ENNRealMeasurable borel (likelihoodAt variance observations keys key items) :=
  Pi.massProduct_measurable items fun item _ => by
    by_cases keyed : keys item = key
    · simp only [keyed, ite_true]
      exact density_measurable _ _
    · simp only [keyed, ite_false]
      exact ENNRealMeasurable.constant _ _

omit variance observations keys key in
/-- Reweighting a scaled measure scales the reweighted measure. -/
theorem withDensity_smul {alpha : Type} {base : Space alpha} (measure : Measure base) (factor : ENNReal)
    {density : alpha → ENNReal} (measurable : ENNRealMeasurable base density) :
    (smul factor measure).withDensity density = smul factor (measure.withDensity density) := by
  rw [← withDensity_const, Measure.withDensity_withDensity _ (ENNRealMeasurable.constant _ _) measurable,
    smul_withDensity _ _ measurable]

omit observations keys key in
/-- One observation: the Normal law scored by its likelihood is the evidence
times the Normal law at the posterior parameters. -/
theorem update_law (state : (space State).Carrier) (observation : Carrier) :
    (Normal.kernel (Normal.decode state.1)).withDensity
        (fun latent => ENNReal.finite (Analysis.Gaussian.density latent variance.val observation)) =
      smul (ENNReal.finite (Normal.Conjugate.evidence (problem state.1 variance observation)))
        (Normal.kernel (Normal.decode (update variance state observation).1)) :=
  Normal.Conjugate.unnormalizedPosterior_apply (problem state.1 variance observation)

/-- Every number of items: the scaled Normal law scored by the items' likelihood
is the final evidence times the Normal law at the final parameters. -/
@[trust_claim] theorem foldAt_law (items : List (Fin n)) (state : (space State).Carrier) :
    smul (ENNReal.finite state.2)
        ((Normal.kernel (Normal.decode state.1)).withDensity (likelihoodAt variance observations keys key items)) =
      smul (ENNReal.finite (foldAt variance observations keys key items state).2)
        (Normal.kernel (Normal.decode (foldAt variance observations keys key items state).1)) := by
  induction items generalizing state with
  | nil =>
      show smul _ ((Normal.kernel _).withDensity fun _ => ENNReal.one) = _
      rw [withDensity_one]
      rfl
  | cons item rest induction =>
      by_cases keyed : keys item = key
      · have unfolded : likelihoodAt variance observations keys key (item :: rest) = fun latent =>
            ENNReal.mul (ENNReal.finite (Analysis.Gaussian.density latent variance.val (observations item)))
              (likelihoodAt variance observations keys key rest latent) :=
          funext fun latent => congrArg (fun first => ENNReal.mul first
            (likelihoodAt variance observations keys key rest latent)) (ite_eq_left keyed)
        have stepped : foldAt variance observations keys key (item :: rest) state =
            foldAt variance observations keys key rest (update variance state (observations item)) :=
          congrArg (foldAt variance observations keys key rest) (ite_eq_left keyed)
        rw [unfolded, ← Measure.withDensity_withDensity _ (density_measurable _ _)
            (likelihoodAt_measurable variance observations keys key rest),
          update_law, withDensity_smul _ _ (likelihoodAt_measurable variance observations keys key rest),
          smul_smul, stepped]
        exact induction (update variance state (observations item))
      · have unfolded : likelihoodAt variance observations keys key (item :: rest) =
            likelihoodAt variance observations keys key rest :=
          funext fun latent => (congrArg (fun first => ENNReal.mul first
            (likelihoodAt variance observations keys key rest latent)) (ite_eq_right keyed)).trans
            (ENNReal.one_mul _)
        have stepped : foldAt variance observations keys key (item :: rest) state =
            foldAt variance observations keys key rest state :=
          congrArg (foldAt variance observations keys key rest) (ite_eq_right keyed)
        rw [unfolded, stepped]
        exact induction state

end Iterate

/-! ### The state in Church -/

section Church

variable {context : Ctx} {n : Nat}

/-- The state above the observation and the likelihood variance. -/
abbrev stateAt {rest : Ctx} : Val (.real :: .positive :: State :: rest) State := .var (.tail (.tail .head))

/-- The mean of the state's parameters. -/
abbrev stateMean {rest : Ctx} : Val (.real :: .positive :: State :: rest) .real := .projectFirst (.projectFirst stateAt)

/-- The variance of the state's parameters. -/
abbrev stateVariance {rest : Ctx} : Val (.real :: .positive :: State :: rest) .positive :=
  .projectSecond (.projectFirst stateAt)

/-- The predictive variance: the state's variance plus the likelihood variance. -/
abbrev summedVariance {rest : Ctx} : Val (.real :: .positive :: State :: rest) .positive :=
  .positiveAdd stateVariance (.var (.tail .head))

/-- The conjugate step at the observation and the likelihood variance above
the state: the posterior parameters, and the evidence times the observation's
predictive density. -/
def updateCore {rest : Ctx} : Val (.real :: .positive :: State :: rest) State :=
  .pair
    (.pair
      (.realDivPositive
        (.realAdd (.realMul (.positiveToReal stateVariance) (.var .head))
          (.realMul (.positiveToReal (.var (.tail .head))) stateMean))
        summedVariance)
      (.positiveDiv (.positiveMul stateVariance (.var (.tail .head))) summedVariance))
    (.nnrealMul (.projectSecond stateAt)
      (PitmanYor.itemWeight.subst (PitmanYor.itemSite (.var .head) stateMean summedVariance)))

/-- One item's step: the conjugate step when the assignment sends the item to
the key, and the state otherwise. -/
def stepCore (item : Fin n) :
    Val (.real :: .positive :: State :: .nat :: Assignment n :: context) State :=
  .ite (.natEq (MemoBlock.itemKey (.var (.tail (.tail (.tail (.tail .head))))) item)
      (.var (.tail (.tail (.tail .head)))))
    updateCore stateAt

/-- The outer context beneath a key's state, the key and the assignment. -/
def beneath : Renaming context (State :: .nat :: Assignment n :: context) :=
  fun boundVar => .tail (.tail (.tail boundVar))

/-- The outer context beneath the likelihood variance, a key's state, the key
and the assignment. -/
def beneathVariance : Renaming context (.positive :: State :: .nat :: Assignment n :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail boundVar)))

variable (likelihoodVariance : Val context .positive) (observations : Fin n → Val context .real)

/-- One item's step on the state at the head. -/
def step (item : Fin n) : Val (State :: .nat :: Assignment n :: context) State :=
  .app (.lam (.app (.lam (stepCore item)) ((observations item).rename beneathVariance)))
    (likelihoodVariance.rename beneath)

/-- The state after the listed items, in order, from `start`. -/
def stateAfter (items : List (Fin n)) (start : Val (.nat :: Assignment n :: context) State) :
    Val (.nat :: Assignment n :: context) State :=
  items.foldl (fun state item => .app (.lam (step likelihoodVariance observations item)) state) start

variable {likelihoodVariance observations}

theorem itemCall_interpretable {current : Ctx} {observation latent : Val current .real}
    {variance : Val current .positive} (observationI : Interpretable observation)
    (latentI : Interpretable latent) (varianceI : Interpretable variance) :
    Interpretable (PitmanYor.itemWeight.subst (PitmanYor.itemSite observation latent variance)) :=
  (Interpretable.of_pure (phrase := PitmanYor.itemWeight) rfl).subst _ fun boundVar => by
    cases boundVar with
    | head => exact varianceI
    | tail rest => cases rest with
      | head => exact latentI
      | tail rest => cases rest with
        | head => exact observationI
        | tail rest => exact nomatch rest

theorem updateCore_interpretable {rest : Ctx} : Interpretable (updateCore (rest := rest)) :=
  ⟨by parts, by parts, itemCall_interpretable (by parts) (by parts) (by parts)⟩

theorem stepCore_interpretable (item : Fin n) :
    Interpretable (stepCore (context := context) item) :=
  ⟨by parts, updateCore_interpretable, by parts⟩

theorem step_interpretable (varianceI : Interpretable likelihoodVariance)
    (observationsI : ∀ item, Interpretable (observations item)) (item : Fin n) :
    Interpretable (step likelihoodVariance observations item) :=
  ⟨⟨stepCore_interpretable item, (observationsI item).rename _⟩, varianceI.rename _⟩

theorem stateAfter_interpretable (varianceI : Interpretable likelihoodVariance)
    (observationsI : ∀ item, Interpretable (observations item)) (items : List (Fin n))
    {start : Val (.nat :: Assignment n :: context) State} (startI : Interpretable start) :
    Interpretable (stateAfter likelihoodVariance observations items start) := by
  induction items generalizing start with
  | nil => exact startI
  | cons item rest induction =>
      exact induction ⟨step_interpretable varianceI observationsI item, startI⟩

/-- The conjugate step reads as `update`. -/
theorem updateCore_apply {rest : Ctx} (interpretable : Interpretable (updateCore (rest := rest)))
    (observation : (space .real).Carrier) (variance : (space .positive).Carrier)
    (state : (space State).Carrier) (outer : (environment rest).Carrier) :
    interpret updateCore interpretable (observation, (variance, (state, outer))) =
      update variance state observation :=
  Prod.ext rfl (congrArg (Real.NNReal.mul state.2)
    (itemWeight_call (.var .head) stateMean summedVariance (by parts) (by parts) (by parts)
      (itemCall_interpretable (by parts) (by parts) (by parts)) (observation, (variance, (state, outer)))))

/-- One item's step reads as `update` when the assignment sends the item to
the key. -/
theorem stepCore_apply {item : Fin n} (interpretable : Interpretable (stepCore (context := context) item))
    (observation : (space .real).Carrier) (variance : (space .positive).Carrier)
    (state : (space State).Carrier) (key : Nat) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret (stepCore item) interpretable (observation, (variance, (state, (key, (assignment, outer))))) =
      updateAt variance observation (assignment (item, ())) key state := by
  refine (MemoBlock.interpret_ite_apply interpretable (by parts) updateCore_interpretable (by parts) _).trans ?_
  show cond (Nat.beq (assignment (item, ())) key) (interpret updateCore _ _) state = _
  cases decided : Nat.beq (assignment (item, ())) key
  · exact (ite_eq_right (Nat.ne_of_beq_eq_false decided)).symm
  · exact (updateCore_apply _ _ _ _ _).trans (ite_eq_left (Nat.eq_of_beq_eq_true decided)).symm

/-- The step reads the observation and the likelihood variance in the outer
context. -/
theorem step_apply (varianceI : Interpretable likelihoodVariance)
    (observationsI : ∀ item, Interpretable (observations item)) (item : Fin n)
    (interpretable : Interpretable (step likelihoodVariance observations item))
    (state : (space State).Carrier) (key : Nat) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    interpret (step likelihoodVariance observations item) interpretable (state, (key, (assignment, outer))) =
      updateAt (interpret likelihoodVariance varianceI outer)
        (interpret (observations item) (observationsI item) outer) (assignment (item, ())) key state := by
  have varianceRead := interpret_rename_at likelihoodVariance varianceI beneath (varianceI.rename beneath)
    (state, (key, (assignment, outer))) outer fun _ => rfl
  have observationRead := interpret_rename_at (observations item) (observationsI item) beneathVariance
    ((observationsI item).rename beneathVariance)
    (interpret likelihoodVariance varianceI outer, (state, (key, (assignment, outer)))) outer fun _ => rfl
  change interpret (stepCore item) (stepCore_interpretable item)
      (interpret ((observations item).rename beneathVariance) ((observationsI item).rename beneathVariance)
          (interpret (likelihoodVariance.rename beneath) (varianceI.rename beneath)
            (state, (key, (assignment, outer))), (state, (key, (assignment, outer)))),
        (interpret (likelihoodVariance.rename beneath) (varianceI.rename beneath)
          (state, (key, (assignment, outer))), (state, (key, (assignment, outer))))) = _
  rw [varianceRead, observationRead]
  exact stepCore_apply _ _ _ _ _ _ _

/-- The state after the listed items reads as `foldAt` from the start's reading. -/
theorem stateAfter_apply (varianceI : Interpretable likelihoodVariance)
    (observationsI : ∀ item, Interpretable (observations item)) (items : List (Fin n))
    {start : Val (.nat :: Assignment n :: context) State} (startI : Interpretable start)
    (interpretable : Interpretable (stateAfter likelihoodVariance observations items start))
    (key : Nat) (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    interpret (stateAfter likelihoodVariance observations items start) interpretable (key, (assignment, outer)) =
      foldAt (interpret likelihoodVariance varianceI outer)
        (fun item => interpret (observations item) (observationsI item) outer)
        (fun item => assignment (item, ())) key items (interpret start startI (key, (assignment, outer))) := by
  induction items generalizing start with
  | nil => rfl
  | cons item rest induction =>
      exact (induction (start := .app (.lam (step likelihoodVariance observations item)) start)
          ⟨step_interpretable varianceI observationsI item, startI⟩ interpretable).trans
        (congrArg (foldAt (interpret likelihoodVariance varianceI outer)
            (fun item => interpret (observations item) (observationsI item) outer)
            (fun item => assignment (item, ())) key rest)
          (step_apply varianceI observationsI item (step_interpretable varianceI observationsI item) _ _ _ _))

theorem stepCore_pure (item : Fin n) : Pure (stepCore (context := context) item) := rfl

theorem step_pure (varianceP : Pure likelihoodVariance) (observationsP : ∀ item, Pure (observations item))
    (item : Fin n) : Pure (step likelihoodVariance observations item) := by
  simp [Ch.Pure, step, Phrase.admitted, Phrase.admitted_rename, stepCore_pure item, varianceP, observationsP item,
    Ty.total]

theorem stateAfter_pure (varianceP : Pure likelihoodVariance) (observationsP : ∀ item, Pure (observations item))
    (items : List (Fin n)) {start : Val (.nat :: Assignment n :: context) State} (startP : Pure start) :
    Pure (stateAfter likelihoodVariance observations items start) := by
  induction items generalizing start with
  | nil => exact startP
  | cons item rest induction =>
      exact induction (start := .app (.lam (step likelihoodVariance observations item)) start)
        (by simp [Ch.Pure, Phrase.admitted, step_pure varianceP observationsP item, startP, Ty.total])

end Church

/-! ### The table of means as a memo block -/

section Block

open Problib.Real Problib.Measure Problib.Measure.Measure
open RePPL.Distributions

variable {context : Ctx} {n : Nat} (priorVariance likelihoodVariance : Val context .positive)
  (observations : Fin n → Val context .real)

/-- The outer context beneath a value and the assignment. -/
def beneathValue {head : Ty} : Renaming context (head :: Assignment n :: context) :=
  fun boundVar => .tail (.tail boundVar)

/-- Appendix D's table of means as a memo block over `n` items: the prior at
every key, and each item's likelihood of its observation at the value. -/
def block : MemoBlock context n .real where
  body := PitmanYor.means priorVariance
  score item := PitmanYor.itemWeight.subst (PitmanYor.itemSite ((observations item).rename beneathValue)
    (.var .head) (likelihoodVariance.rename beneathValue))

/-- The prior state at a key: the prior's parameters and unit evidence. -/
def priorState : Val (.nat :: Assignment n :: context) State :=
  .pair (.pair (.real 0) (priorVariance.rename beneathValue)) (.nnrat 1)

/-- A key's state after every item. -/
def finalState : Val (.nat :: Assignment n :: context) State :=
  stateAfter likelihoodVariance observations (List.finRange n) (priorState priorVariance)

/-- A key's mass: the evidence of the items at the key. -/
def keyMass : Val (.nat :: Assignment n :: context) .nnreal :=
  .projectSecond (finalState priorVariance likelihoodVariance observations)

/-- A key's posterior: the Normal law at the final parameters. -/
def keyPosterior : Code (.nat :: Assignment n :: context) .prob .real :=
  gaussian.subst (Gaussian.callSite (.projectFirst (finalState priorVariance likelihoodVariance observations)))

variable {priorVariance likelihoodVariance observations}
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

include priorI likelihoodI observationsI in
theorem block_ready : (block priorVariance likelihoodVariance observations).Ready where
  body := PitmanYor.means_interpretable priorI
  firstOrder := .real
  score item := itemCall_interpretable ((observationsI item).rename _) (by parts) (likelihoodI.rename _)

include priorI in
theorem priorState_interpretable : Interpretable (priorState (n := n) priorVariance) :=
  ⟨⟨True.intro, priorI.rename _⟩, True.intro⟩

include priorI likelihoodI observationsI in
theorem finalState_interpretable :
    Interpretable (finalState priorVariance likelihoodVariance observations) :=
  stateAfter_interpretable likelihoodI observationsI _ (priorState_interpretable priorI)

include priorI likelihoodI observationsI in
theorem keyMass_interpretable : Interpretable (keyMass priorVariance likelihoodVariance observations) :=
  finalState_interpretable priorI likelihoodI observationsI

include priorI likelihoodI observationsI in
theorem keyPosterior_interpretable :
    Interpretable (keyPosterior priorVariance likelihoodVariance observations) := by
  obtain ⟨gaussianI, _⟩ := interpret_conservative gaussianMeaning
  exact gaussianI.subst _ fun boundVar => by
    cases boundVar with
    | head => exact finalState_interpretable priorI likelihoodI observationsI
    | tail rest => exact nomatch rest

/-- At every key, the prior scored by the likelihoods of the items at the key is
the key's mass times its posterior: one conjugate step per item, at any number
of items. -/
@[trust_claim] theorem block_scored (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier)
    (key : Nat) :
    Laws.embed .sfin (space .real) (interpret (block priorVariance likelihoodVariance observations).localScored
        (MemoBlock.localScored_interpretable (block_ready priorI likelihoodI observationsI)) (key, (assignment, outer))) =
      QuasiBorel.SFinite.scale (space .real)
        (ENNReal.finite (interpret (keyMass priorVariance likelihoodVariance observations)
          (keyMass_interpretable priorI likelihoodI observationsI) (key, (assignment, outer))),
        Laws.embed .prob (space .real) (interpret (keyPosterior priorVariance likelihoodVariance observations)
          (keyPosterior_interpretable priorI likelihoodI observationsI) (key, (assignment, outer)))) := by
  refine MemoBlock.localScored_of_lawMeasure (block_ready priorI likelihoodI observationsI)
    (keyMass_interpretable priorI likelihoodI observationsI) (keyPosterior_interpretable priorI likelihoodI observationsI)
    assignment outer key ?_
  have startI := priorState_interpretable (n := n) priorI
  have finalRead := stateAfter_apply likelihoodI observationsI (List.finRange n) startI
    (finalState_interpretable priorI likelihoodI observationsI) key assignment outer
  have bodyLaw : lawMeasure .prob .real (interpret (block priorVariance likelihoodVariance observations).body'
      (MemoBlock.body'_interpretable (block_ready priorI likelihoodI observationsI)) (key, (assignment, outer))) =
        Normal.kernel (Normal.decode (interpret (priorState priorVariance) startI (key, (assignment, outer))).1) := by
    have meansI := PitmanYor.means_interpretable priorI
    have read : interpret (block priorVariance likelihoodVariance observations).body'
        (MemoBlock.body'_interpretable (block_ready priorI likelihoodI observationsI)) (key, (assignment, outer)) =
          interpret (PitmanYor.means priorVariance) meansI (key, outer) :=
      interpret_rename_at _ meansI _ _ _ _ fun boundVar => by cases boundVar <;> rfl
    rw [read]
    refine (gaussian_call_law (.pair (.real 0) (priorVariance.weaken .nat)) ⟨True.intro, priorI.rename _⟩
      meansI (key, outer)).trans ?_
    have weakened := interpret_rename_at priorVariance priorI (Renaming.weaken Ty.nat) (priorI.rename _)
      ((key, outer) : (environment (.nat :: context)).Carrier) outer fun _ => rfl
    have lowered := interpret_rename_at priorVariance priorI (beneathValue (n := n) (head := .nat))
      (priorI.rename _) ((key, (assignment, outer)) : (environment (.nat :: Assignment n :: context)).Carrier)
      outer fun _ => rfl
    show Normal.kernel (Normal.decode (_, interpret (priorVariance.rename (Renaming.weaken Ty.nat)) _ _)) =
      Normal.kernel (Normal.decode (_, interpret (priorVariance.rename beneathValue) _ _))
    rw [weakened, lowered]
    rfl
  have scoreRead : ∀ item (value : (space .real).Carrier),
      ENNReal.finite (interpret ((block priorVariance likelihoodVariance observations).score item)
          ((block_ready priorI likelihoodI observationsI).score item) (value, (assignment, outer))) =
        ENNReal.finite (Analysis.Gaussian.density value (interpret likelihoodVariance likelihoodI outer).val
          (interpret (observations item) (observationsI item) outer)) := fun item value => by
    refine congrArg ENNReal.finite ((itemWeight_call _ _ _ ((observationsI item).rename beneathValue) (by parts)
      (likelihoodI.rename beneathValue) _ _).trans ?_)
    rw [interpret_rename_at likelihoodVariance likelihoodI beneathValue _ _ outer (fun _ => rfl),
      interpret_rename_at (observations item) (observationsI item) beneathValue _ _ outer (fun _ => rfl)]
    rfl
  have finalLaw := foldAt_law (interpret likelihoodVariance likelihoodI outer)
    (fun item => interpret (observations item) (observationsI item) outer)
    (fun item => assignment (item, ())) key (List.finRange n)
    (interpret (priorState priorVariance) startI (key, (assignment, outer)))
  rw [show ENNReal.finite (interpret (priorState priorVariance) startI (key, (assignment, outer))).2 = ENNReal.one
    from MemoBlock.finite_one (current := .nat :: Assignment n :: context) (key, (assignment, outer)),
    one_smul] at finalLaw
  have posteriorLaw : lawMeasure .prob .real (interpret (keyPosterior priorVariance likelihoodVariance observations)
      (keyPosterior_interpretable priorI likelihoodI observationsI) (key, (assignment, outer))) =
        Normal.kernel (Normal.decode (interpret (finalState priorVariance likelihoodVariance observations)
          (finalState_interpretable priorI likelihoodI observationsI) (key, (assignment, outer))).1) :=
    gaussian_call_law _ (finalState_interpretable priorI likelihoodI observationsI) _ _
  rw [bodyLaw]
  refine Eq.trans ?_ (finalLaw.trans ?_)
  · exact congrArg (Measure.withDensity _) (funext fun value =>
      congrArg (Pi.massProduct _) (funext fun item =>
        congrArg (fun weight => @ite _ (assignment (item, ()) = key) (instDecidableEqNat _ _) weight ENNReal.one)
          (scoreRead item value)))
  · exact (congrArg (fun state : (space State).Carrier =>
      smul (ENNReal.finite state.2) (Normal.kernel (Normal.decode state.1))) finalRead.symm).trans
        (congrArg (smul _) posteriorLaw.symm)

omit priorI likelihoodI observationsI in
theorem priorState_pure (priorP : Pure priorVariance) : Pure (priorState (n := n) priorVariance) := by
  simp [Ch.Pure, priorState, Phrase.admitted, Phrase.admitted_rename, priorP]

omit priorI likelihoodI observationsI in
theorem keyMass_pure (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
    (observationsP : ∀ item, Pure (observations item)) :
    Pure (keyMass priorVariance likelihoodVariance observations) := by
  simpa [Ch.Pure, keyMass, finalState, Phrase.admitted, Ty.total] using
    stateAfter_pure likelihoodP observationsP (List.finRange n) (priorState_pure priorP)

/-- The block factorizes at every key, used or not. -/
theorem block_factorizes :
    (block priorVariance likelihoodVariance observations).Factorizes
      (block_ready priorI likelihoodI observationsI)
      (keyMass priorVariance likelihoodVariance observations) (keyMass_interpretable priorI likelihoodI observationsI)
      (keyPosterior priorVariance likelihoodVariance observations)
      (keyPosterior_interpretable priorI likelihoodI observationsI) :=
  fun assignment outer key _ => block_scored priorI likelihoodI observationsI assignment outer key

/-- The block's mass and posterior at every key: the final evidence, and the
Normal law at the final parameters. -/
noncomputable def keyAnswers (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
    (observationsP : ∀ item, Pure (observations item)) :
    Continuous.Law.IntegralAnswer (Hom.identity _) (block priorVariance likelihoodVariance observations).localScored
        (fun _ => ENNReal.one) ×
      Answer (churchLawSubject (.nat :: Assignment n :: context) .sfin .real)
        (Templates.posteriorRequest (.nat :: Assignment n :: context) .real)
        (block priorVariance likelihoodVariance observations).localScored :=
  Templates.scoredAnswers (block_ready priorI likelihoodI observationsI)
    (keyMass_pure priorP likelihoodP observationsP) (keyPosterior_interpretable priorI likelihoodI observationsI)
    fun ⟨key, assignment, outer⟩ => block_scored priorI likelihoodI observationsI assignment outer key

end Block

end RePPL.Examples.CollapsedFilter
