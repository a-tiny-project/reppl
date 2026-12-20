module
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import Examples.Studies.PitmanYorFilter.Model
public import Examples.Studies.CollapsedFilter.Support.Block
public import Examples.Studies.CollapsedFilter.Support.Assignment
public import RePPL.Distributions.Normal.Statistic

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! # The Gaussian certificate at one key

A key's state is the Normal parameters of its mean and the evidence so far.
Each item the assignment sends to the key updates the state by one conjugate
step: the posterior parameters after its observation, and the evidence times
its predictive density. The prior scored by the items' likelihoods is the final
evidence times the Normal law at the final parameters, at every number of
items, because each step is `unnormalizedPosterior_apply`.
-/

namespace Examples.Studies.CollapsedFilter.Conjugate

open RePPL

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Space.Operations RePPL.Ch.Meaning.Safe.Call RePPL.Ch.Meaning.Safe.Meaning Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values RePPL.Ch.Meaning.Safe.Tactic RePPL.Inference.Core.Law RePPL.Inference.Exact.Law RePPL.Inference.Core
open Probability Probability.QuasiBorel
open Probability.Measure (Set)
open RePPL.Distributions.Normal.Polar.Family.Kernel (parameterEnvironment)
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe gaussian_kernel_at)
open RePPL.Distributions.Normal.Statistic (State problem update update_law)

/-- The sampler's law at every input is its safe reading's kernel there. -/
theorem gaussian_reading (input : (environment [.product (.real .all) (.real .positive)]).Carrier) :
    lawMeasure .prob (.real .all) (meaning gaussian gaussian_safe input) =
      (⟨gaussian_safe⟩ : FirstOrderInterpretation parameterEnvironment (.real .all) gaussian).kernel
        (toAtomicEnvironment parameterEnvironment input) := by
  rw [FirstOrderInterpretation.kernel_apply, ofAtomicEnvironment_toAtomicEnvironment]

/-- A call of `gaussian` reads as the Normal law at its argument. -/
theorem gaussian_call_law {current : Ctx}
    (argument : Val current (.product (.real .all) (.real .positive)))
    (argumentS : Safe argument Set.univ)
    (callS : Safe (gaussian.subst (callSite argument)) Set.univ)
    (input : (environment current).Carrier) :
    lawMeasure .prob (.real .all) (meaning (gaussian.subst (callSite argument)) callS input) =
      (Distributions.Normal.kernel
          (Distributions.Normal.decode (meaning argument argumentS input))).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  rw [subst_at gaussian gaussian_safe _ (fun boundVar => by
        cases boundVar with
        | head => exact argumentS
        | tail rest => exact nomatch rest) callS input (meaning argument argumentS input, ())
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest => exact nomatch rest), gaussian_reading]
  exact gaussian_kernel_at _ _

/-- A call of `gaussian` at any substitution reads as the Normal law at the
substituted argument. -/
theorem gaussian_subst_law {current : Ctx}
    (substitution : Substitution [.product (.real .all) (.real .positive)] current)
    (images : ∀ {ty : Ty} (boundVar : Var [.product (.real .all) (.real .positive)] ty),
      Safe (substitution boundVar) Set.univ)
    (callS : Safe (gaussian.subst substitution) Set.univ) (input : (environment current).Carrier) :
    lawMeasure .prob (.real .all) (meaning (gaussian.subst substitution) callS input) =
      (Distributions.Normal.kernel
          (Distributions.Normal.decode (meaning (substitution .head) (images .head) input))).map
        Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
  have same : (@substitution : Substitution [.product (.real .all) (.real .positive)] current) =
      @callSite current (.product (.real .all) (.real .positive)) (substitution .head) := by
    funext ty boundVar
    cases boundVar with
    | head => rfl
    | tail rest => exact nomatch rest
  have codeSame := congrArg
    (fun selected : Substitution [.product (.real .all) (.real .positive)] current =>
      gaussian.subst selected)
    same
  have selectedS : Safe (gaussian.subst (callSite (substitution .head))) Set.univ := Eq.mp
    (congrArg (fun code : Code current .prob (.real .all) => Safe code Set.univ) codeSame) callS
  have transport : ∀ (first second : Code current .prob (.real .all)) (equal : first = second)
      (firstS : Safe first Set.univ) (secondS : Safe second Set.univ),
      meaning first firstS input = meaning second secondS input := by
    intro first second equal firstS secondS
    cases equal
    rfl
  exact (congrArg (lawMeasure .prob (.real .all)) (transport _ _ codeSame callS selectedS)).trans
    (gaussian_call_law (substitution .head) (images .head) selectedS input)

open Probability.Real Probability.Real.Construction.Dedekind Probability.Analysis in
/-- The item weight reads as the Gaussian density of the observation. -/
theorem itemWeight_apply (itemS : Safe PitmanYorFilter.Model.itemWeight Set.univ)
    (variance : (space (.real .positive)).Carrier)
    (latent observation : (space (.real .all)).Carrier) :
    meaning PitmanYorFilter.Model.itemWeight itemS (variance, latent, observation, ()) =
      Analysis.Gaussian.density latent.val variance.val observation.val := by
  have evaluated := toAtomic_meaning_ofAtomic
    (Carrier.Space.FirstOrderContext.cons (.real .positive)
      (Carrier.Space.FirstOrderContext.cons (.real .all)
        (Carrier.Space.FirstOrderContext.cons (context := []) (.real .all) True.intro)))
    (.real .nonneg) PitmanYorFilter.Model.itemWeight rfl itemS (variance, latent, observation, ())
  refine evaluated.trans ?_
  have callEval := Measurable.Substitution.eval_subst_pure
    (target := [.real .positive, .real .all, .real .all])
    (value := Distributions.Normal.VarianceLikelihood.likelihood) rfl
    (Assignment.cons (.var .head) (Assignment.cons (.var (.tail .head))
      (Assignment.cons (.var (.tail (.tail .head))) Assignment.nil))).substitution
    (by
      intro _ boundVar
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar => exact nomatch boundVar)
    rfl (variance, latent, observation, ())
  simp only [PitmanYorFilter.Model.itemWeight, phrase_eval]
  change UnaryOp.eval Carrier.Base.base (.widen (e := .nonneg) rfl)
      (Phrase.eval Carrier.Base.base (Distributions.Normal.VarianceLikelihood.likelihood.subst
        (Assignment.cons (.var .head) (Assignment.cons (.var (.tail .head))
          (Assignment.cons (.var (.tail (.tail .head))) Assignment.nil))).substitution) _ _) = _
  refine (congrArg (UnaryOp.eval Carrier.Base.base (.widen (e := .nonneg) rfl)) callEval).trans ?_
  simp only [Substitution.eval, Env.tabulate, Assignment.substitution, Assignment.get_cons_head,
    Assignment.get_cons_tail, phrase_eval, Var.get]
  exact Distributions.Normal.VarianceLikelihood.likelihood_eval _ variance latent observation

/-- A call of `itemWeight` reads as the Gaussian density at its arguments. -/
theorem itemWeight_call {current : Ctx} (observation latent : Val current (.real .all))
    (variance : Val current (.real .positive)) (observationS : Safe observation Set.univ)
    (latentS : Safe latent Set.univ) (varianceS : Safe variance Set.univ)
    (callS : Safe
      (PitmanYorFilter.Model.itemWeight.subst
        (PitmanYorFilter.Model.itemSite observation latent variance))
      Set.univ)
    (input : (environment current).Carrier) :
    meaning
        (PitmanYorFilter.Model.itemWeight.subst
          (PitmanYorFilter.Model.itemSite observation latent variance))
        callS input =
      Analysis.Gaussian.density (meaning latent latentS input).val
        (meaning variance varianceS input).val (meaning observation observationS input).val := by
  have itemS : Safe PitmanYorFilter.Model.itemWeight Set.univ :=
    Safe.of_pure (phrase := PitmanYorFilter.Model.itemWeight) rfl _
  rw [subst_at PitmanYorFilter.Model.itemWeight itemS _ (fun boundVar => by
        cases boundVar with
        | head => exact varianceS
        | tail rest =>
            cases rest with
            | head => exact latentS
            | tail rest =>
                cases rest with
                | head => exact observationS
                | tail rest => exact nomatch rest) callS input
      (meaning variance varianceS input, meaning latent latentS input,
        meaning observation observationS input, ())
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest =>
            cases rest with
            | head => rfl
            | tail rest =>
                cases rest with
                | head => rfl
                | tail rest => exact nomatch rest)]
  exact itemWeight_apply itemS _ _ _

/-! ### Iterated conjugacy -/

section Iterate

open Probability.Real Probability.Real.Construction.Dedekind Probability.Measure Probability.Measure.Measure
open Probability.Measure.Real
open RePPL.Distributions

/-- The step at an item with key `itemKey`: `update` when the item's key is
`key`, and the state otherwise. -/
noncomputable def updateAt (variance : (space (.real .positive)).Carrier) (observation : Carrier)
    (itemKey key : Nat) (state : (space State).Carrier) : (space State).Carrier :=
  if itemKey = key then update variance state observation else state

variable {n : Nat} (variance : (space (.real .positive)).Carrier) (observations : Fin n → Carrier)
  (keys : Fin n → Nat) (key : Nat)

/-- The state after the listed items the keys send to `key`, in order. -/
noncomputable def foldAt (items : List (Fin n)) (state : (space State).Carrier) :
    (space State).Carrier :=
  items.foldl (fun state item => updateAt variance (observations item) (keys item) key state) state

/-- The listed items' likelihood at a latent mean, over the items the keys send
to `key`. -/
noncomputable def likelihoodAt (items : List (Fin n)) (latent : Carrier) : ENNReal :=
  Pi.massProduct items fun item =>
    if keys item = key then
      ENNReal.finite (Analysis.Gaussian.density latent variance.val (observations item))
    else ENNReal.one

theorem likelihoodAt_measurable (items : List (Fin n)) :
    ENNRealMeasurable borel (likelihoodAt variance observations keys key items) :=
  Pi.massProduct_measurable items fun item _ => by
    by_cases keyed : keys item = key
    · simp only [keyed, ite_true]
      exact Distributions.Normal.Statistic.density_measurable variance _
    · simp only [keyed, ite_false]
      exact ENNRealMeasurable.constant _ _

/-- The observations the listed items send to `key`, in order. -/
def keyed (items : List (Fin n)) : List Carrier :=
  (items.filter fun item => keys item = key).map observations

theorem foldAt_eq (items : List (Fin n)) (state : (space State).Carrier) :
    foldAt variance observations keys key items state =
      (keyed observations keys key items).foldl (update variance) state := by
  induction items generalizing state with
  | nil => rfl
  | cons item rest induction =>
      by_cases same : keys item = key
      · simp only [foldAt, keyed, List.foldl_cons, updateAt, same, List.filter_cons, decide_true,
          ite_true, List.map_cons] at induction ⊢
        exact induction _
      · simp only [foldAt, keyed, List.foldl_cons, updateAt, same, List.filter_cons, decide_false,
          ite_false] at induction ⊢
        exact induction _

theorem likelihoodAt_eq (items : List (Fin n)) :
    likelihoodAt variance observations keys key items =
      Distributions.Normal.Statistic.likelihood variance (keyed observations keys key items) := by
  funext latent
  induction items with
  | nil => rfl
  | cons item rest induction =>
      by_cases same : keys item = key
      · have rest' : keyed observations keys key (item :: rest) =
            observations item :: keyed observations keys key rest := by
          simp only [keyed, List.filter_cons, same, decide_true, ite_true, List.map_cons]
        rw [rest']
        exact (congrArg
            (fun first =>
              ENNReal.mul first (likelihoodAt variance observations keys key rest latent))
            (ite_eq_left same)).trans
          (congrArg (ENNReal.mul _) induction)
      · have rest' : keyed observations keys key (item :: rest) =
            keyed observations keys key rest := by
          simp only [keyed, List.filter_cons, same, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [rest']
        exact ((congrArg
              (fun first =>
                ENNReal.mul first (likelihoodAt variance observations keys key rest latent))
              (ite_eq_right same)).trans
            (ENNReal.one_mul _)).trans
          induction

/-- Every number of items: the scaled Normal law scored by the items' likelihood
is the final evidence times the Normal law at the final parameters. -/
@[trust_claim] theorem foldAt_law (items : List (Fin n)) (state : (space State).Carrier) :
    smul (ENNReal.finite state.2)
        ((Normal.kernel (Normal.decode state.1)).withDensity
          (likelihoodAt variance observations keys key items)) =
      smul (ENNReal.finite (foldAt variance observations keys key items state).2)
        (Normal.kernel (Normal.decode (foldAt variance observations keys key items state).1)) := by
  rw [likelihoodAt_eq, foldAt_eq]
  exact Distributions.Normal.Statistic.foldl_update_law variance _ state

end Iterate

/-! ### The state in Church -/

section Church

variable {context : Ctx} {n : Nat}

section StateSelector

variable {rest : Ctx}

/-- The state above the observation and the likelihood variance. -/
@[reducible] ch def stateAt over rest (state : (ℝ × ℝ>0) × ℝ≥0)
    (variance : ℝ>0) (observation : ℝ) ⊢ (ℝ × ℝ>0) × ℝ≥0 := state

end StateSelector

/-- The mean of the state's parameters. -/
abbrev stateMean {rest : Ctx} :
    Val ((.real .all) :: (.real .positive) :: State :: rest) (.real .all) :=
  ch% state, variance, observation ⊢ state.1.1

abbrev stateVariance {rest : Ctx} :
    Val ((.real .all) :: (.real .positive) :: State :: rest) (.real .positive) :=
  ch% state, variance, observation ⊢ state.1.2

abbrev summedVariance {rest : Ctx} :
    Val ((.real .all) :: (.real .positive) :: State :: rest) (.real .positive) :=
  ch% state, variance, observation ⊢ stateVariance + variance

def updateCore {rest : Ctx} : Val ((.real .all) :: (.real .positive) :: State :: rest) State :=
  let observation : Val ((.real .all) :: (.real .positive) :: State :: rest) (.real .all) :=
    ch% state, variance, observation ⊢ observation
  let likelihood := PitmanYorFilter.Model.itemWeight.subst
    (PitmanYorFilter.Model.itemSite observation stateMean summedVariance)
  ch% state, variance, observation ⊢
    ((((toReal stateVariance * observation + toReal variance * stateMean) / summedVariance,
      (stateVariance * variance) / summedVariance)), state.2 * likelihood)

def stepCore :
    Val
      ((.real .all) :: (.real .positive) :: State :: .index [n] :: .nat :: Assignment n :: context)
      State :=
  ch% assignment, key, item, state, variance, observation ⊢
    if assignment[item] == key then updateCore else stateAt

/-- The outer context beneath the accumulator, coordinate, key and assignment. -/
def beneath : Renaming context (State :: .index [n] :: .nat :: Assignment n :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail boundVar)))

/-- The same context beneath the likelihood variance. -/
def beneathVariance :
    Renaming context
      ((.real .positive) :: State :: .index [n] :: .nat :: Assignment n :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail (.tail boundVar))))

variable (likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all)))

/-- One fixed update reads the observation at its runtime coordinate. -/
def step : Val (State :: .index [n] :: .nat :: Assignment n :: context) State :=
  ch% assignment, key, item, state ⊢
    let variance := likelihoodVariance
    let observation := observations[item]
    stepCore

abbrev stateUpdate : (context, Assignment n, ℕ) ⊢ Fin [n] → State → State :=
  ch% fun item state => step likelihoodVariance observations

abbrev advanceState : (context, Assignment n, ℕ) ⊢
    Fin [n] → State × List (Fin [n]) → State × List (Fin [n]) :=
  let update := stateUpdate likelihoodVariance observations
  ch% fun tick held =>
    match listView held.2 with
    | inl _ => held
    | inr payload => (update payload.1 held.1, payload.2)

/-- One data fold consumes the remaining coordinates from the front. Its
state and remaining list are first-order data, and each input supplies one tick. -/
def stateAfter (items : Val (.nat :: Assignment n :: context) (.list (.index [n])))
    (start : Val (.nat :: Assignment n :: context) State) :
    Val (.nat :: Assignment n :: context) State :=
  let advance := advanceState likelihoodVariance observations
  ch% (foldr advance (start, items) items).1

variable {likelihoodVariance observations}

theorem itemCall_safe {current : Ctx} {observation latent : Val current (.real .all)}
    {variance : Val current (.real .positive)} (observationS : Safe observation Set.univ)
    (latentS : Safe latent Set.univ) (varianceS : Safe variance Set.univ) :
    Safe
      (PitmanYorFilter.Model.itemWeight.subst
        (PitmanYorFilter.Model.itemSite observation latent variance))
      Set.univ :=
  Safe.subst PitmanYorFilter.Model.itemWeight _ (fun boundVar => by
      cases boundVar with
      | head => exact varianceS
      | tail rest =>
          cases rest with
          | head => exact latentS
          | tail rest =>
              cases rest with
              | head => exact observationS
              | tail rest => exact nomatch rest)
    (Safe.of_pure (phrase := PitmanYorFilter.Model.itemWeight) rfl _)

theorem updateCore_safe {rest : Ctx} : Safe (updateCore (rest := rest)) Set.univ :=
  Safe.pair (by safe) (Safe.binary _ (by safe) (itemCall_safe (by safe) (by safe) (by safe)))

theorem stepCore_safe : Safe (stepCore (context := context) (n := n)) Set.univ :=
  Safe.ite (by safe) updateCore_safe (by safe)

theorem step_safe (varianceS : Safe likelihoodVariance Set.univ)
    (observationsS : Safe observations Set.univ) :
    Safe (step likelihoodVariance observations) Set.univ :=
  Safe.app
    (Safe.lam (Safe.app (Safe.lam stepCore_safe)
      (Safe.tensorIndex (Safe.rename _ _ observationsS) (Safe.var _))))
    (Safe.rename _ _ varianceS)

section StateAfterSafe

-- Consume the update reading rather than unfolding its scalar implementation.
attribute [local irreducible] step stepCore updateCore

theorem stateAfter_safe (varianceS : Safe likelihoodVariance Set.univ)
    (observationsS : Safe observations Set.univ)
    {items : Val (.nat :: Assignment n :: context) (.list (.index [n]))}
    (itemsS : Safe items Set.univ) {start : Val (.nat :: Assignment n :: context) State}
    (startS : Safe start Set.univ) :
    Safe (stateAfter likelihoodVariance observations items start) Set.univ := by
  let held : Ty := .product State (.list (.index [n]))
  let payload : Ty := .product (.index [n]) (.list (.index [n]))
  let updateCode := stateUpdate likelihoodVariance observations
  let scope : Renaming (.nat :: Assignment n :: context)
      (payload :: held :: .index [n] :: .nat :: Assignment n :: context) := fun boundVar =>
        .tail (.tail (.tail boundVar))
  let advance := advanceState likelihoodVariance observations
  have updateS : Safe updateCode Set.univ := Safe.lam (Safe.lam (step_safe varianceS observationsS))
  have underS : Safe (updateCode.rename scope) Set.univ := Safe.rename _ scope updateS
  change Safe (.projectFirst (.listFold advance (.pair start items) items)) Set.univ
  have advanceS : Safe advance Set.univ := Safe.lam (Safe.lam (by safe))
  exact Safe.projectFirst (Safe.listFold advanceS (Safe.pair startS itemsS) itemsS)

end StateAfterSafe

/-- The conjugate step reads as `update`. -/
theorem updateCore_apply {rest : Ctx} (safe : Safe (updateCore (rest := rest)) Set.univ)
    (observation : (space (.real .all)).Carrier) (variance : (space (.real .positive)).Carrier)
    (state : (space State).Carrier) (outer : (environment rest).Carrier) :
    meaning updateCore safe (observation, (variance, (state, outer))) =
      update variance state observation.val := by
  refine (pair_apply _ _ safe safe.pair_first safe.pair_second _).trans (Prod.ext ?_ ?_)
  · simp (disch := safe) only [meaning_simps]
    rfl
  · refine (binary_apply _ _ _ safe.pair_second
        (by safe) (itemCall_safe (by safe) (by safe) (by safe)) _).trans
      ?_
    rw [itemWeight_call (.var .head) stateMean summedVariance (by safe) (by safe) (by safe) _ _]
    simp (disch := safe) only [meaning_simps]
    rfl

/-- The runtime coordinate selects the key whose conjugate state changes. -/
theorem stepCore_apply (safe : Safe (stepCore (context := context) (n := n)) Set.univ)
    (observation : (space (.real .all)).Carrier) (variance : (space (.real .positive)).Carrier)
    (state : (space State).Carrier) (item : Shape.Index [n]) (key : Nat)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    meaning stepCore safe (observation, variance, state, item, key, assignment, outer) =
      updateAt variance observation.val (assignment item) key state := by
  refine (ite_apply _ _ _ safe (by safe) updateCore_safe (by safe) _).trans ?_
  simp (disch := safe) only [meaning_simps]
  show cond (Nat.beq (assignment item) key) (meaning updateCore _ _) state = _
  cases decided : Nat.beq (assignment item) key
  · exact (ite_eq_right (Nat.ne_of_beq_eq_false decided)).symm
  · exact (updateCore_apply _ _ _ _ _).trans (ite_eq_left (Nat.eq_of_beq_eq_true decided)).symm

/-- The row-open step reads one runtime tensor entry and the outer variance. -/
theorem step_apply (varianceS : Safe likelihoodVariance Set.univ)
    (observationsS : Safe observations Set.univ)
    (safe : Safe (step likelihoodVariance observations) Set.univ) (state : (space State).Carrier)
    (item : Shape.Index [n]) (key : Nat) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    meaning (step likelihoodVariance observations) safe (state, item, key, assignment, outer) =
      updateAt (meaning likelihoodVariance varianceS outer)
        (meaning observations observationsS outer item).val (assignment item) key state := by
  have varianceRenamed := Safe.rename likelihoodVariance (beneath (n := n)) varianceS
  have observationsRenamed := Safe.rename observations (beneathVariance (n := n)) observationsS
  have varianceRead := rename_at likelihoodVariance varianceS beneath varianceRenamed
    (state, item, key, assignment, outer) outer (fun _ => rfl)
  have observationRead := rename_at observations observationsS beneathVariance observationsRenamed
    (meaning likelihoodVariance varianceS outer, state, item, key, assignment, outer) outer
    (fun _ => rfl)
  have bodyS : Safe
      (Phrase.app (Phrase.lam stepCore)
        (.tensorIndex (observations.rename beneathVariance) (.var (.tail (.tail .head)))))
      Set.univ :=
    Safe.app (Safe.lam stepCore_safe) (Safe.tensorIndex observationsRenamed (Safe.var _))
  refine (app_apply _ _ safe safe.app_function safe.app_argument _).trans ?_
  refine (lam_apply _ safe.app_function bodyS _ _).trans ?_
  refine (app_apply _ _ bodyS bodyS.app_function bodyS.app_argument _).trans ?_
  refine (lam_apply _ bodyS.app_function stepCore_safe _ _).trans ?_
  refine (stepCore_apply _ _ _ _ _ _ _ _).trans ?_
  erw [tensorIndex_apply _ _ _ observationsRenamed (Safe.var _), var_apply, varianceRead,
    observationRead]
  rfl

section StateAfterReading

-- Expose the semantic list carrier to local reading rewrites.
attribute [local implicit_reducible] Probability.QuasiBorel.Space.list
-- The fold reading composes the proved update rather than expanding its density.
attribute [local irreducible] step stepCore updateCore

/-- One induction reads the data fold as the existing ordered `foldAt` law. -/
theorem stateAfter_apply (varianceS : Safe likelihoodVariance Set.univ)
    (observationsS : Safe observations Set.univ)
    {items : Val (.nat :: Assignment n :: context) (.list (.index [n]))}
    (itemsS : Safe items Set.univ) {start : Val (.nat :: Assignment n :: context) State}
    (startS : Safe start Set.univ)
    (safe : Safe (stateAfter likelihoodVariance observations items start) Set.univ) (key : Nat)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    meaning (stateAfter likelihoodVariance observations items start) safe (key, assignment, outer) =
      foldAt (meaning likelihoodVariance varianceS outer)
        (fun item => (meaning observations observationsS outer (item, ())).val)
        (fun item => assignment (item, ())) key
        ((FirstOrder.List.decode (meaning items itemsS (key, assignment, outer))).map Prod.fst)
        (meaning start startS (key, assignment, outer)) := by
  let held : Ty := .product State (.list (.index [n]))
  let payload : Ty := .product (.index [n]) (.list (.index [n]))
  let updateCode := stateUpdate likelihoodVariance observations
  let scope : Renaming (.nat :: Assignment n :: context)
      (payload :: held :: .index [n] :: .nat :: Assignment n :: context) := fun boundVar =>
        .tail (.tail (.tail boundVar))
  let choice : Val (payload :: held :: .index [n] :: .nat :: Assignment n :: context) held :=
    ch% held, payload ⊢ ((updateCode.rename scope) payload.1 held.1, payload.2)
  let cases : Val (held :: .index [n] :: .nat :: Assignment n :: context) held :=
    ch% held ⊢ match listView held.2 with
      | inl _ => held
      | inr payload => choice
  let advance := advanceState likelihoodVariance observations
  have stepS : Safe (step likelihoodVariance observations) Set.univ :=
    step_safe varianceS observationsS
  have innerS : Safe (Phrase.lam (step likelihoodVariance observations)) Set.univ := Safe.lam stepS
  have updateS : Safe updateCode Set.univ := Safe.lam innerS
  have underS : Safe (updateCode.rename scope) Set.univ := Safe.rename _ scope updateS
  have choiceS : Safe choice Set.univ := by safe
  have casesS : Safe cases Set.univ := Safe.valueSumCases (by safe) (by safe) choiceS
  have middleS : Safe (Phrase.lam cases) Set.univ := Safe.lam casesS
  have advanceS : Safe advance Set.univ := Safe.lam middleS
  let input := (key, assignment, outer)
  let transition : (space held).Carrier → (space held).Carrier := fun current =>
    match FirstOrder.List.decode current.2 with
    | [] => current
    | item :: remaining =>
        (updateAt (meaning likelihoodVariance varianceS outer)
            (meaning observations observationsS outer item).val (assignment item) key current.1,
          FirstOrder.List.encode remaining)
  have one (tick : Shape.Index [n]) (current : (space held).Carrier) : meaning advance advanceS
        input tick current = transition current := by
    refine (congrArg (fun function : (space (.arrow held held)).Carrier => function current)
        (lam_apply _ advanceS middleS input tick)).trans
      ?_
    refine (lam_apply _ middleS casesS (tick, input) current).trans ?_
    refine (valueSumCases_apply _ _ _ casesS
        (by safe) (by safe) choiceS (current, tick, input)).trans
      ?_
    rw [sumCases_apply, listView_apply _ _ (Safe.projectSecond (Safe.var _)),
      projectSecond_apply _ _ (Safe.var _), var_apply, lookup_head]
    obtain ⟨state, remaining⟩ := current
    simp only [transition]
    cases decoded : FirstOrder.List.decode remaining with
    | nil => exact var_apply _ _ _
    | cons item rest =>
        simp (disch := safe) only [choice, meaning_simps]
        change (meaning (updateCode.rename scope) underS
          ((item, FirstOrder.List.encode rest), (state, remaining), tick, key, assignment, outer)
          item state, FirstOrder.List.encode rest) = _
        have reading := rename_at updateCode updateS scope underS
          ((item, FirstOrder.List.encode rest), (state, remaining), tick, key, assignment, outer)
          input (fun _ => rfl)
        rw [reading]
        refine Prod.ext ?_ rfl
        refine (congrArg (fun function : (space (.arrow State State)).Carrier => function state)
            (lam_apply _ updateS innerS input item)).trans
          ?_
        refine (lam_apply _ innerS stepS (item, input) state).trans ?_
        exact step_apply varianceS observationsS stepS state item key assignment outer
  have commute : ∀ (ticks : List (Shape.Index [n])) (current : (space held).Carrier),
      transition (ticks.foldr (fun _ accumulated => transition accumulated) current) =
        ticks.foldr (fun _ accumulated => transition accumulated) (transition current) := by
    intro ticks
    induction ticks with
    | nil => intro current; rfl
    | cons tick ticks ih =>
        intro current
        exact congrArg transition (ih current)
  have all : ∀ (values : List (Shape.Index [n])) (state : (space State).Carrier)
      (remaining : (space (.list (.index [n]))).Carrier),
      FirstOrder.List.decode remaining = values →
        (values.foldr (fun _ accumulated => transition accumulated) (state, remaining)).1 =
          foldAt (meaning likelihoodVariance varianceS outer)
            (fun item => (meaning observations observationsS outer (item, ())).val)
            (fun item => assignment (item, ())) key (values.map Prod.fst) state := by
    intro values
    induction values with
    | nil => intro state remaining _; rfl
    | cons item values ih =>
        intro state remaining decoded
        have first : transition (state, remaining) =
            (updateAt (meaning likelihoodVariance varianceS outer)
                (meaning observations observationsS outer item).val (assignment item) key state,
              FirstOrder.List.encode (element := .index [n]) values) := by
          simp only [transition, decoded]
        change (transition (values.foldr (fun _ accumulated => transition accumulated)
          (state, remaining))).1 = _
        rw [commute, first]
        obtain ⟨coordinate, terminal⟩ := item
        cases terminal
        exact ih _ _ (FirstOrder.List.decode_encode _)
  let folding := Phrase.listFold advance (.pair start items) items
  have foldingS : Safe folding Set.univ := Safe.listFold advanceS (Safe.pair startS itemsS) itemsS
  refine (projectFirst_apply folding _ foldingS input).trans ?_
  rw [listFold_apply advance (.pair start items) items foldingS advanceS (Safe.pair startS itemsS)
      itemsS input,
    pair_apply _ _ (Safe.pair startS itemsS) startS itemsS input]
  change ((FirstOrder.List.decode (meaning items itemsS input)).foldr
    (fun tick current => meaning advance advanceS input tick current)
    (meaning start startS input, meaning items itemsS input)).1 = _
  have stepReads : (fun tick current => meaning advance advanceS input tick current) =
      (fun _ current => transition current) := by
    funext tick current
    exact one tick current
  rw [stepReads]
  exact all _ _ _ rfl

end StateAfterReading

theorem stepCore_pure : Pure (stepCore (context := context) (n := n)) := rfl

theorem step_pure (varianceP : Pure likelihoodVariance) (observationsP : Pure observations) :
    Pure (step likelihoodVariance observations) := by
  simp [Syntax.Core.Pure, step, Phrase.admitted, Phrase.admitted_rename, stepCore_pure, varianceP,
    observationsP, Ty.total]

theorem stateAfter_pure (varianceP : Pure likelihoodVariance) (observationsP : Pure observations)
    {items : Val (.nat :: Assignment n :: context) (.list (.index [n]))} (itemsP : Pure items)
    {start : Val (.nat :: Assignment n :: context) State} (startP : Pure start) :
    Pure (stateAfter likelihoodVariance observations items start) := by
  have viewP : Pure (Phrase.listView (Phrase.projectSecond (Phrase.var Var.head) : Val
    (.product State (.list (.index [n])) :: .index [n] :: .nat :: Assignment n :: context)
    (.list (.index [n])))) := Surface.Derived.List.viewValue_pure rfl
  simp [Syntax.Core.Pure, stateAfter, advanceState, stateUpdate, Phrase.admitted, Phrase.admitted_rename,
    step_pure varianceP observationsP, itemsP, startP, Ty.total, State, Fields.total_step,
    FieldList.total_step, (viewP : Phrase.admitted _ = true)]

end Church

/-! ### The table of means as a memo block -/

section Block

attribute [local irreducible] stateAfter earlierItems

open Probability.Real Probability.Measure Probability.Measure.Measure
open RePPL.Distributions

variable {context : Ctx} {n : Nat}
  (priorVariance likelihoodVariance : Val context (.real .positive))
  (observations : Val context (.tensor [n] (.real .all))) (active : Val context (.index [n + 1]))

/-- The outer context beneath a value and the assignment. -/
def beneathValue {head : Ty} : Renaming context (head :: Assignment n :: context) :=
  fun boundVar => .tail (.tail boundVar)

/-- The collapsed-filter example's table of means as a memo block over `n` items: the prior at
every key, and each item's likelihood of its observation at the value. -/
def block : MemoBlock context n (.real .all) where
  body := PitmanYorFilter.Model.means priorVariance
  score item :=
    let before : Val context .bool := ch% (itemPrecedes (n := n) (m := n + 1)) item active
    let observation : Val context (.real .all) := ch% observations[item]
    let latent : Val (.real .all :: Assignment n :: context) (.real .all) :=
      ch% assignment, latent ⊢ latent
    let likelihood := PitmanYorFilter.Model.itemWeight.subst (PitmanYorFilter.Model.itemSite
      (observation.rename beneathValue) latent (likelihoodVariance.rename beneathValue))
    ch% if before.rename beneathValue then likelihood else 1

/-- The prior state at a key: the prior's parameters and unit evidence. -/
def priorState : Val (.nat :: Assignment n :: context) State :=
  ch% ((0, priorVariance.rename beneathValue), 1)

/-- A key's state after every item. -/
def finalState : Val (.nat :: Assignment n :: context) State :=
  let items : Val context (.list (.index [n])) :=
    ch% (earlierItems (n := n) (m := n + 1)) (itemCoordinates n) active
  stateAfter likelihoodVariance observations (items.rename beneathValue) (priorState priorVariance)

/-- A key's mass: the evidence of the items at the key. -/
def keyMass : Val (.nat :: Assignment n :: context) (.real .nonneg) :=
  ch% (finalState priorVariance likelihoodVariance observations active).2

/-- A key's posterior: the Normal law at the final parameters. -/
def keyPosterior : Code (.nat :: Assignment n :: context) .prob (.real .all) :=
  ch% gaussian (finalState priorVariance likelihoodVariance observations active).1

variable {priorVariance likelihoodVariance observations active}
  (priorS : Safe priorVariance Set.univ) (likelihoodS : Safe likelihoodVariance Set.univ)
  (observationsS : Safe observations Set.univ) (activeS : Safe active Set.univ)

include priorS likelihoodS observationsS activeS in
theorem block_ready :
    MemoBlock.Ready (block priorVariance likelihoodVariance observations active) where
  body := PitmanYorFilter.Model.means_safe priorS
  firstOrder := (.real .all)
  score item :=
    Safe.ite (Safe.rename _ _ (slotActive_safe activeS item))
      (itemCall_safe
        (Safe.rename _ _
          (show Safe (Val.tensorIndex observations (.literal (.index [n]) (item, ()))) Set.univ
            from Safe.tensorIndex observationsS
              (by safe)))
        (Safe.var _) (Safe.rename _ _ likelihoodS))
      (by safe)

include priorS in
theorem priorState_safe : Safe (priorState (n := n) priorVariance) Set.univ :=
  Safe.pair (Safe.pair (by safe) (Safe.rename _ _ priorS)) (by safe)

include priorS likelihoodS observationsS activeS in
theorem finalState_safe :
    Safe (finalState priorVariance likelihoodVariance observations active) Set.univ :=
  stateAfter_safe likelihoodS observationsS
    (Safe.rename _ beneathValue (activeCoordinates_safe activeS)) (priorState_safe priorS)

include priorS likelihoodS observationsS activeS in
theorem keyMass_safe :
    Safe (keyMass priorVariance likelihoodVariance observations active) Set.univ :=
  Safe.projectSecond (finalState_safe priorS likelihoodS observationsS activeS)

include priorS likelihoodS observationsS activeS in
theorem keyPosterior_safe :
    Safe (keyPosterior priorVariance likelihoodVariance observations active) Set.univ :=
  Safe.subst gaussian _ (fun boundVar => by
      cases boundVar with
      | head => exact Safe.projectFirst (finalState_safe priorS likelihoodS observationsS activeS)
      | tail rest => exact nomatch rest) gaussian_safe

/-- Inactive schema slots contribute the unit likelihood. -/
theorem blockScore_apply
    (ready : MemoBlock.Ready (block priorVariance likelihoodVariance observations active))
    (item : Fin n) (value : (space (.real .all)).Carrier)
    (assignment : (space (Assignment n)).Carrier) (outer : (environment context).Carrier) :
    meaning ((block priorVariance likelihoodVariance observations active).score item)
        (ready.score item) (value, assignment, outer) =
      if item.val < (meaning active activeS outer).1.val then
        Analysis.Gaussian.density value.val (meaning likelihoodVariance likelihoodS outer).val
          (meaning observations observationsS outer (item, ())).val
      else .one := by
  have observedS : Safe (Val.tensorIndex observations (.literal (.index [n]) (item, ())))
      Set.univ := Safe.tensorIndex observationsS (by safe)
  have countS :=
    Safe.rename _ (beneathValue (n := n) (head := (.real .all))) (slotActive_safe activeS item)
  have weightS := itemCall_safe
    (latent := (.var .head : Val ((.real .all) :: Assignment n :: context) (.real .all)))
    (Safe.rename _ beneathValue observedS) (Safe.var _) (Safe.rename _ beneathValue likelihoodS)
  have countAt := rename_at _ (slotActive_safe activeS item) beneathValue countS
    (value, assignment, outer) outer (fun _ => rfl)
  have density := itemWeight_call
    ((Val.tensorIndex observations (.literal (.index [n]) (item, ()))).rename beneathValue)
    (.var .head : Val ((.real .all) :: Assignment n :: context) (.real .all))
    (likelihoodVariance.rename beneathValue) (Safe.rename _ beneathValue observedS) (Safe.var _)
    (Safe.rename _ beneathValue likelihoodS) weightS (value, assignment, outer)
  rw [rename_at likelihoodVariance likelihoodS beneathValue _ _ outer (fun _ => rfl),
    rename_at (.tensorIndex observations (.literal (.index [n]) (item, ()))) observedS beneathValue
      _ _ outer (fun _ => rfl)] at density
  refine (ite_apply _ _ _ (ready.score item) countS weightS (by safe) _).trans ?_
  change cond
      ((meaning
        ((((itemPrecedes (n := n) (m := n + 1)).subst Substitution.empty).app
          (.literal (.index [n]) (item, ()))).app active |>.rename beneathValue)
        countS).apply (value, assignment, outer))
      ((meaning _ weightS).apply (value, assignment, outer)) _ = _
  rw [countAt, slotActive_apply activeS item outer, density]
  simp (disch := safe) only [meaning_simps]
  change cond (decide (item.val < (meaning active activeS outer).1.val))
    (Analysis.Gaussian.density value.val (meaning likelihoodVariance likelihoodS outer).val
      (meaning observations observationsS outer (item, ())).val) (NNReal.ofRat 1 (by decide)) = _
  by_cases selected : item.val < (meaning active activeS outer).1.val <;>
    simp only [selected, NNReal.ofRat_one] <;>
    rfl

/-- Masking the inactive lanes is the product over the selected prefix. -/
theorem massProduct_active (count : Nat) (factor : Fin n → ENNReal) :
    Pi.massProduct (List.finRange n)
        (fun item => if item.val < count then factor item else ENNReal.one) =
      Pi.massProduct ((List.finRange n).take count) factor := by
  have filter : ∀ items : List (Fin n),
      Pi.massProduct items (fun item => if item.val < count then factor item else ENNReal.one) =
        Pi.massProduct (items.filter (fun item => decide (item.val < count))) factor := by
    intro items
    induction items with
    | nil => rfl
    | cons item items ih =>
        by_cases selected : item.val < count
        · simp [Pi.massProduct_cons, selected, ih]
        · simp [Pi.massProduct_cons, selected, ENNReal.one_mul, ih]
  rw [filter, coordinates_filter_lt]

/-- The conjugate state reads exactly the runtime prefix selected by the count. -/
theorem finalState_apply (key : Nat) (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    meaning (finalState priorVariance likelihoodVariance observations active)
        (finalState_safe priorS likelihoodS observationsS activeS) (key, assignment, outer) =
      foldAt (meaning likelihoodVariance likelihoodS outer)
        (fun item => (meaning observations observationsS outer (item, ())).val)
        (fun item => assignment (item, ())) key
        ((List.finRange n).take (meaning active activeS outer).1.val)
        (meaning (priorState priorVariance) (priorState_safe priorS) (key, assignment, outer)) := by
  have selectedS :=
    Safe.rename _ (beneathValue (n := n) (head := .nat)) (activeCoordinates_safe activeS)
  have finalRead := stateAfter_apply likelihoodS observationsS selectedS (priorState_safe priorS)
    (finalState_safe priorS likelihoodS observationsS activeS) key assignment outer
  have selectedRead : meaning
        (((Phrase.app
            (Phrase.app ((earlierItems).subst RePPL.Ch.Syntax.Binding.Substitution.empty) (itemCoordinates n))
            active)).rename
          (beneathValue (n := n) (head := .nat)))
        selectedS (key, assignment, outer) =
      FirstOrder.List.encode (element := .index [n])
        (((List.finRange n).take (meaning active activeS outer).1.val).map
          (fun item => (item, ()))) :=
    (rename_at _ (activeCoordinates_safe activeS) beneathValue selectedS _ outer
        (fun _ => rfl)).trans
      (activeCoordinates_apply activeS outer)
  rw [selectedRead, FirstOrder.List.decode_encode] at finalRead
  simp only [List.map_map, Function.comp_def, List.map_id'] at finalRead
  exact finalRead

/-- At every key, the prior scored by the likelihoods of the items at the key is
the key's mass times its posterior: one conjugate step per item, at any number
of items. -/
@[trust_claim] theorem block_scored (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) (key : Nat) :
    Laws.embed .sfin (space (.real .all))
        (meaning (block priorVariance likelihoodVariance observations active).localScored
          (MemoBlock.localScored_safe (block_ready priorS likelihoodS observationsS activeS))
          (key, (assignment, outer))) =
      QuasiBorel.SFinite.scale (space (.real .all))
        (ENNReal.finite (meaning (keyMass priorVariance likelihoodVariance observations active)
            (keyMass_safe priorS likelihoodS observationsS activeS) (key, (assignment, outer))),
          Laws.embed .prob (space (.real .all))
            (meaning (keyPosterior priorVariance likelihoodVariance observations active)
              (keyPosterior_safe priorS likelihoodS observationsS activeS)
              (key, (assignment, outer)))) := by
  have ready := block_ready priorS likelihoodS observationsS activeS
  have massS : Safe (keyMass priorVariance likelihoodVariance observations active) Set.univ :=
    keyMass_safe priorS likelihoodS observationsS activeS
  have posteriorS : Safe (keyPosterior priorVariance likelihoodVariance observations active)
      Set.univ := keyPosterior_safe priorS likelihoodS observationsS activeS
  have carrierLaw :
      (lawMeasure .prob (block_ready priorS likelihoodS observationsS activeS).firstOrder
              (meaning (block priorVariance likelihoodVariance observations active).body'
                (MemoBlock.body'_safe (block_ready priorS likelihoodS observationsS activeS))
                (key, (assignment, outer)))).withDensity
            (Pi.localScore (ι := Nat) (fun item => assignment (item, ()))
              (fun item value =>
                ENNReal.finite (meaning
                  ((block priorVariance likelihoodVariance observations active).score item)
                  ((block_ready priorS likelihoodS observationsS activeS).score item)
                  (ofAtomic (block_ready priorS likelihoodS observationsS activeS).firstOrder value,
                    (assignment, outer))))
              key) =
          Measure.smul
            (ENNReal.finite (meaning (keyMass priorVariance likelihoodVariance observations active)
              (keyMass_safe priorS likelihoodS observationsS activeS) (key, (assignment, outer))))
            (lawMeasure .prob (block_ready priorS likelihoodS observationsS activeS).firstOrder
              (meaning (keyPosterior priorVariance likelihoodVariance observations active)
                (keyPosterior_safe priorS likelihoodS observationsS activeS)
                (key, (assignment, outer)))) := by
    have startS := priorState_safe (n := n) priorS
    have finalRead := finalState_apply priorS likelihoodS observationsS activeS key assignment outer
    have bodyLaw : lawMeasure .prob (.real .all)
          (meaning (block priorVariance likelihoodVariance observations active).body'
            (MemoBlock.body'_safe ready) (key, (assignment, outer))) =
        (Normal.kernel (Normal.decode
            (meaning (priorState priorVariance) startS (key, (assignment, outer))).1)).map
          Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable := by
      have meansS := PitmanYorFilter.Model.means_safe priorS
      have read : meaning (block priorVariance likelihoodVariance observations active).body'
            (MemoBlock.body'_safe ready) (key, (assignment, outer)) =
          meaning (PitmanYorFilter.Model.means priorVariance) meansS (key, outer) :=
        rename_at (PitmanYorFilter.Model.means priorVariance) meansS
          (Renaming.lift (Renaming.weaken _)) (MemoBlock.body'_safe ready)
          (key, (assignment, outer)) (key, outer) fun boundVar => by cases boundVar <;> rfl
      rw [read]
      refine (gaussian_call_law (.pair ((.rat .all ⟨0, rfl⟩)) (priorVariance.weaken .nat))
          (Safe.pair (by safe) (Safe.rename _ _ priorS)) meansS (key, outer)).trans
        ?_
      have weakened :=
        rename_at priorVariance priorS (Renaming.weaken Ty.nat) (Safe.rename _ _ priorS)
          ((key, outer) : (environment (.nat :: context)).Carrier) outer fun _ => rfl
      have lowered :=
        rename_at priorVariance priorS (beneathValue (n := n) (head := .nat))
          (Safe.rename _ _ priorS)
          ((key, (assignment, outer)) : (environment (.nat :: Assignment n :: context)).Carrier)
          outer fun _ => rfl
      simp (disch := safe) only [priorState, meaning_simps]
      simp only [Hom.apply] at lowered weakened
      rw [lowered]
      exact congrArg
        (fun value =>
          (Normal.kernel (Normal.decode (_, value))).map Carrier.Stock.Real.realLift
            Carrier.Stock.Real.realLift_measurable)
        weakened
    have finalLaw := foldAt_law (meaning likelihoodVariance likelihoodS outer)
      (fun item => (meaning observations observationsS outer (item, ())).val)
      (fun item => assignment (item, ())) key
      ((List.finRange n).take (meaning active activeS outer).1.val)
      (meaning (priorState priorVariance) startS (key, (assignment, outer)))
    rw [show ENNReal.finite
          (meaning (priorState priorVariance) startS (key, (assignment, outer))).2 = ENNReal.one
        from (congrArg (fun state => ENNReal.finite state.2)
            (pair_apply _ _ startS startS.pair_first startS.pair_second _)).trans
          (MemoBlock.finite_one (current := .nat :: Assignment n :: context)
            (key, (assignment, outer))),
      one_smul] at finalLaw
    have posteriorLaw : lawMeasure .prob (.real .all)
          (meaning (keyPosterior priorVariance likelihoodVariance observations active)
            (keyPosterior_safe priorS likelihoodS observationsS activeS)
            (key, (assignment, outer))) =
        (Normal.kernel (Normal.decode (meaning
            (finalState priorVariance likelihoodVariance observations active)
            (finalState_safe priorS likelihoodS observationsS activeS)
            (key, (assignment, outer))).1)).map
          Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable :=
      (gaussian_call_law _
          (Safe.projectFirst (finalState_safe priorS likelihoodS observationsS activeS)) _ _).trans
        (congrArg
          (fun state =>
            (Normal.kernel (Normal.decode state)).map Carrier.Stock.Real.realLift
              Carrier.Stock.Real.realLift_measurable)
          (projectFirst_apply _ _ (finalState_safe priorS likelihoodS observationsS activeS) _))
    have densityMeasurable := ENNRealMeasurable.comp (before := Subtype.val)
      (likelihoodAt_measurable (meaning likelihoodVariance likelihoodS outer)
        (fun item => (meaning observations observationsS outer (item, ())).val)
        (fun item => assignment (item, ())) key
        ((List.finRange n).take (meaning active activeS outer).1.val))
      (Carrier.Stock.Real.refinedInclusion .all).measurable
    rw [bodyLaw]
    refine Eq.trans
      (congrArg (Measure.withDensity _)
        (show _ = fun value : (space (.real .all)).Carrier =>
          likelihoodAt (meaning likelihoodVariance likelihoodS outer)
            (fun item => (meaning observations observationsS outer (item, ())).val)
            (fun item => assignment (item, ())) key
            ((List.finRange n).take (meaning active activeS outer).1.val) value.val
          from funext fun value => ?_))
      ?_
    · unfold likelihoodAt
      refine Eq.trans (Pi.massProduct_congr fun item _ => ?_) (massProduct_active _ _)
      change @ite ENNReal (assignment (item, ()) = key) (instDecidableEqNat _ _)
        (ENNReal.finite (meaning ((block priorVariance likelihoodVariance observations active).score item)
          (ready.score item) (value, assignment, outer))) ENNReal.one = _
      rw [blockScore_apply (priorVariance := priorVariance) likelihoodS observationsS activeS ready
          item value assignment outer]
      by_cases selected : item.val < (meaning active activeS outer).1.val
      · simp only [ite_eq_left selected]
      · simp only [ite_eq_right selected, ENNReal.one, ite_self]
    refine (Measure.map_withDensity _ Carrier.Stock.Real.realLift
        Carrier.Stock.Real.realLift_measurable densityMeasurable).symm.trans
      ?_
    refine (congrArg
        (fun measure =>
          Measure.map measure Carrier.Stock.Real.realLift Carrier.Stock.Real.realLift_measurable)
        finalLaw).trans
      ?_
    rw [Measure.map_smul]
    · have massRead : meaning (keyMass priorVariance likelihoodVariance observations active) massS
            (key, (assignment, outer)) =
          (meaning (finalState priorVariance likelihoodVariance observations active)
            (finalState_safe priorS likelihoodS observationsS activeS)
            (key, (assignment, outer))).2 :=
        projectSecond_apply _ massS (finalState_safe priorS likelihoodS observationsS activeS) _
      rw [massRead, posteriorLaw]
      exact congrArg
        (fun state : (space State).Carrier =>
          smul (ENNReal.finite state.2)
            ((Normal.kernel (Normal.decode state.1)).map Carrier.Stock.Real.realLift
              Carrier.Stock.Real.realLift_measurable))
        finalRead.symm
  have lifted := @MemoBlock.localScored_of_lawMeasure context n (.real .all)
    (block priorVariance likelihoodVariance observations active)
    (block_ready priorS likelihoodS observationsS activeS)
    (keyMass priorVariance likelihoodVariance observations active)
    (keyMass_safe priorS likelihoodS observationsS activeS)
    (keyPosterior priorVariance likelihoodVariance observations active)
    (keyPosterior_safe priorS likelihoodS observationsS activeS) assignment outer key carrierLaw
  exact lifted

omit priorS likelihoodS observationsS activeS in
theorem priorState_pure (priorP : Pure priorVariance) :
    Pure (priorState (n := n) priorVariance) := by
  simp [Syntax.Core.Pure, priorState, Phrase.admitted, Phrase.admitted_rename, priorP]

omit priorS likelihoodS observationsS activeS in
theorem keyMass_pure (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
    (observationsP : Pure observations) (activeP : Pure active) :
    Pure (keyMass priorVariance likelihoodVariance observations active) := by
  have hFinal := stateAfter_pure likelihoodP observationsP
    (show Pure ((((earlierItems (n := n) (m := n + 1)).call (.base Substitution.empty)).app
        (itemCoordinates n)).app active |>.rename beneathValue) from
      (Phrase.admitted_rename _ beneathValue).trans (activeCoordinates_pure activeP))
    (priorState_pure priorP)
  simpa [Syntax.Core.Pure, keyMass, finalState, Phrase.admitted, Ty.total] using hFinal

/-- The block's mass and posterior at every key: the final evidence, and the
Normal law at the final parameters. -/
noncomputable def keyAnswers (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
    (observationsP : Pure observations) (activeP : Pure active) :
    Continuous.Law.IntegralAnswer (Hom.identity _)
        (block priorVariance likelihoodVariance observations active).localScored
        (fun _ => ENNReal.one) ×
      Answer (churchLawSubject (.nat :: Assignment n :: context) .sfin (.real .all))
        (Examples.Studies.CollapsedFilter.Support.posteriorRequest (.nat :: Assignment n :: context) (.real .all))
        (block priorVariance likelihoodVariance observations active).localScored :=
  Examples.Studies.CollapsedFilter.Support.scoredAnswers (block_ready priorS likelihoodS observationsS activeS)
    ⟨keyMass priorVariance likelihoodVariance observations active,
      keyMass_pure priorP likelihoodP observationsP activeP⟩
    (keyPosterior_safe priorS likelihoodS observationsS activeS) fun ⟨key, assignment, outer⟩ =>
      block_scored priorS likelihoodS observationsS activeS assignment outer key

end Block

section Telescoping

open Probability.Real Probability.Real.Construction.Dedekind Probability.Measure
open Probability.Measure.Real
open RePPL.Distributions

variable {n : Nat} (variance : (space (.real .positive)).Carrier) (observations : Fin n → Carrier)
  (keys : Fin n → Nat) (prior : (space State).Carrier)

/-- An item's predictive weight: the evidence its observation adds to its
key's state after the items before it. This is Fearnhead's per-step weight. -/
noncomputable def stepWeight (item : Fin n) : ENNReal :=
  ENNReal.finite (Normal.Conjugate.evidence (problem
    (foldAt variance observations keys (keys item) ((List.finRange n).take item.val) prior).1
    variance (observations item)))

/-- A key's evidence after the first `count` items is the prior's evidence
times the predictive weights of those of them at the key. -/
theorem evidence_take (key : Nat) :
    ∀ count,
      count ≤ n →
        ENNReal.finite
            (foldAt variance observations keys key ((List.finRange n).take count) prior).2 =
          ENNReal.mul (ENNReal.finite prior.2)
            (Pi.massProduct ((List.finRange n).take count) fun item =>
              if keys item = key then stepWeight variance observations keys prior item
              else ENNReal.one)
  | 0, _ => (ENNReal.mul_one _).symm
  | count + 1, fits => by
      have below : count < n := fits
      have earlier := evidence_take key count (Nat.le_of_lt below)
      rw [take_finRange_succ below, Pi.massProduct_append, Pi.massProduct_cons, Pi.massProduct_nil,
        ENNReal.mul_one, ← ENNReal.mul_assoc, ← earlier]
      unfold foldAt
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases same : keys ⟨count, below⟩ = key
      · rw [updateAt, ite_eq_left same, update, ite_eq_left same]
        refine (ENNReal.finite_mul_finite _ _).symm.trans ?_
        subst same
        rfl
      · rw [updateAt, ite_eq_right same, ite_eq_right same, ENNReal.mul_one]

/-- Fearnhead's weights telescope: from a prior of evidence one at every key,
the product of every item's predictive weight is the product, over the used
keys, of each key's evidence after every item. -/
theorem stepWeights_product (unit : ENNReal.finite prior.2 = ENNReal.one) :
    Pi.massProduct (List.finRange n) (stepWeight variance observations keys prior) =
      Pi.massProduct (Pi.distinct ((List.finRange n).map keys)) fun key =>
        ENNReal.finite (foldAt variance observations keys key (List.finRange n) prior).2 := by
  rw [Pi.massProduct_group (List.finRange n) keys fun item _ =>
    stepWeight variance observations keys prior item]
  refine Pi.massProduct_congr fun key _ => ?_
  have whole := evidence_take variance observations keys prior key n (Nat.le_refl n)
  rw [List.take_of_length_le
      (by rw [List.length_finRange]; exact Nat.le_refl n), unit, ENNReal.one_mul] at whole
  exact whole.symm

end Telescoping

section TelescopingBlock

-- Read the existing fold and selector laws without unfolding their code.
attribute [local irreducible] stateAfter earlierItems

variable {context : Ctx} {n : Nat}
  {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} (priorS : Safe priorVariance Set.univ)
  (likelihoodS : Safe likelihoodVariance Set.univ) (observationsS : Safe observations Set.univ)

include priorS likelihoodS observationsS in
/-- Fearnhead's per-step weights telescope to the collapsed allocation's
weight: at every assignment, the product of the items' predictive weights is
the product of the used keys' masses. -/
theorem telescoping (assignment : (space (Assignment n)).Carrier)
    (outer : (environment context).Carrier) :
    Measure.Pi.massProduct (List.finRange n)
        (stepWeight (meaning likelihoodVariance likelihoodS outer)
          (fun item => (meaning observations observationsS outer (item, ())).val)
          (fun item => assignment (item, ()))
          (meaning (priorState priorVariance) (priorState_safe priorS)
            ((0 : Nat), (assignment, outer)))) =
      Real.ENNReal.finite (meaning
        (MemoBlock.collapsedWeight
          (keyMass priorVariance likelihoodVariance observations (fullCount (n := n))))
        (MemoBlock.collapsedWeight_safe
          (keyMass_safe priorS likelihoodS observationsS (Safe.of_pure rfl _)))
        (assignment, outer)) := by
  have fullS : Safe (fullCount (current := context) (n := n)) Set.univ := Safe.of_pure rfl _
  have priorMass : Real.ENNReal.finite (meaning (priorState priorVariance) (priorState_safe priorS)
        ((0 : Nat), (assignment, outer))).2 = Real.ENNReal.one :=
    (congrArg (fun state => Real.ENNReal.finite state.2)
        (pair_apply _ _ (priorState_safe priorS) (priorState_safe priorS).pair_first
          (priorState_safe priorS).pair_second _)).trans
      (MemoBlock.finite_one (current := .nat :: Assignment n :: context)
        ((0 : Nat), (assignment, outer)))
  rw [MemoBlock.finite_collapsedWeight (keyMass_safe priorS likelihoodS observationsS fullS)
      assignment outer (fun item => assignment (item, ())) fun _ => rfl,
    stepWeights_product _ _ _ _ priorMass]
  refine Measure.Pi.massProduct_congr fun key _ =>
    (congrArg (fun (state : (space State).Carrier) => Real.ENNReal.finite state.2) ?_).trans
      (congrArg Real.ENNReal.finite
        (projectSecond_apply _ _ (finalState_safe priorS likelihoodS observationsS fullS) _)).symm
  have read :=
    rename_at priorVariance priorS (beneathValue (n := n) (head := .nat)) (Safe.rename _ _ priorS)
  have finalRead := finalState_apply priorS likelihoodS observationsS fullS key assignment outer
  have countRead : (meaning (fullCount (current := context) (n := n)) fullS outer).1.val = n := by
    simp (disch := safe) only [fullCount, meaning_simps]
    rfl
  rw [countRead, List.take_of_length_le (by simp)] at finalRead
  refine Eq.trans ?_ finalRead.symm
  refine congrArg _ ?_
  simp (disch := safe) only [priorState, meaning_simps]
  simp only [Hom.apply] at read
  rw [read _ outer fun _ => rfl, read _ outer fun _ => rfl]

end TelescopingBlock

end Examples.Studies.CollapsedFilter.Conjugate
