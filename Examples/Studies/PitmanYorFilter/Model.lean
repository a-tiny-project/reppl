module

public import Examples.Studies.ConjugateGaussian
public import Examples.Studies.PitmanYor
public import RePPL.Distributions.PitmanYor.Runtime
public import RePPL.Distributions.PitmanYor.Labels
public import RePPL.Distributions.Categorical.Law
public import RePPL.Distributions.Normal.VarianceLikelihood
public import RePPL.Ch.Meaning.Memo.Chain.Observe
public import RePPL.Ch.Meaning.Memo.Chain.ObserveLaws

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # A Pitman–Yor mixture over memoized table means

`model` is the mixture, one program in surface syntax. A memo table draws each
table's mean the first time the table is read. Each observation draws its table
from the Pitman–Yor predictive given the seating so far, scores its likelihood
at the table's mean, and joins the seating.

The rest of this file is the step form that the hand-built filter in
`Examples/Studies/PitmanYorFilter.lean` proves its laws about. Its program,
`mixture`, cuts the predictive at `n + 1` tables, fixes `θ = 1` and `d = 1/2`,
and observes the occupied tables' means in first-use order. A step draws a lane
from the seat weights of the seating so far, reads the mean of the lane's table,
scores the item's likelihood at that mean, and appends the lane's label to the
seating. `means`, `start`, `choose`, `next` and `observe` are its parts. None of
them tests the seating: each is total at every state, and a seating's validity
is a property of the chain from the empty start.

`observeCached` is the observation read from a keyed cache with no memo table.
-/

set_option autoImplicit false

namespace Examples.Studies.PitmanYorFilter.Model

open RePPL

open RePPL.Distributions.PitmanYor

open Probability.Measure.Exchangeable.PitmanYor
open RePPL.Distributions.PitmanYor.Labels

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)
open Probability.Measure (Set)

variable (n : Nat) {context : Ctx}

export RePPL.Distributions.Normal.VarianceLikelihood (itemWeight)

/-- The mixture at strength `θ` and discount `d`. It returns the seating and,
for each observation, the mean of its table. -/
ch def model (θ : ℝ) (d : ℝ) (priorVariance : ℝ>0) (likelihoodVariance : ℝ>0)
    (observations : List ℝ) ⊢ Measure (List ℕ × List ℝ) := do
  let means ← mem (table : ℕ) ↦ gaussian (0, priorVariance)
  let mut seating : List ℕ := []
  for observation in observations do
    let table ← categorical (Runtime.seatWeights d θ seating)
    score (itemWeight observation (means table) likelihoodVariance)
    seating := seating ++ [table]
  return (seating, seating.map means)

/-! ### The hand-built filter's step form -/

/-- `itemWeight`'s arguments in a context. -/
def itemSite (observation latent : Val context (.real .all))
    (variance : Val context (.real .positive)) :
    Substitution [.real .positive, .real .all, .real .all] context
  | _, .head => variance
  | _, .tail .head => latent
  | _, .tail (.tail .head) => observation

/-- Read the seating at the head of a longer context. -/
def seatingScope : Renaming [.list .nat] (.list .nat :: context)
  | _, .head => .head

/-- A table's mean: a draw from the prior at mean zero, whatever the key.
Returns probability code for a Gaussian draw with variance `priorVariance`,
whose type requires strict positivity. The natural-number key names a cluster
but does not change this common prior. `mixture` uses this body in a memoized
table so repeated reads at one key reuse the same sampled mean. -/
def means (priorVariance : Val context (.real .positive)) :
    Code (.nat :: context) .prob (.real .all) :=
  ch% key ⊢ gaussian (0, priorVariance)

/-- The empty seating. -/
ch def start over context ⊢ Prob (List ℕ) := pure []

/-- Draw a lane from the seating's weights and read the table at its label.
The input `seating` lists the earlier observations' natural-number cluster
labels. `PitmanYor.seatWeights` computes weights at strength one and discount
one half on the `n + 1` available labels, and `categorical` draws from that
finite table. `laneLabels` converts the chosen tensor index to its label.
The output pairs that label with unit, the step's empty auxiliary state.
`lift` embeds the probability draw into s-finite measure code. This definition
accepts arbitrary seating lists. The usual Pitman–Yor predictive interpretation
requires a valid seating within the finite table's horizon. -/
def choose : Code (.list .nat :: context) .sfin (.product .nat .unit) :=
  ch% seating ⊢ lift do
    let lane ← categorical ((PitmanYor.seatWeights (n := n)).rename seatingScope)
    return ((PitmanYor.laneLabels (n := n))[lane], ())

/-- The item's weight at the mean read. The context holds the mean, the choice
and the seating. -/
def itemScore (likelihoodVariance : Val context (.real .positive))
    (observation : Val context (.real .all)) :
    Val (.real .all :: .product .nat .unit :: .list .nat :: context) (.real .nonneg) :=
  itemWeight.subst (itemSite (((observation.weaken _).weaken _).weaken _)
    (ch% seating, choice, latent ⊢ latent) (((likelihoodVariance.weaken _).weaken _).weaken _))

/-- The seating with the chosen label appended, beneath the score's unit. -/
def seatedNext :
    Val (.unit :: .real .all :: .product .nat .unit :: .list .nat :: context) (.list .nat) :=
  ch% seating, choice, _, _ ⊢ seating ++ [choice.1]

/-- Score the item at the mean read and append the chosen label. -/
def next (likelihoodVariance : Val context (.real .positive))
    (observation : Val context (.real .all)) :
    Code (.real .all :: .product .nat .unit :: .list .nat :: context) .sfin (.list .nat) :=
  ch% do
    score (itemScore likelihoodVariance observation)
    lift (pure seatedNext)

/-- The seating and the table's means at its labels, in first-use order. -/
def observe :
    Val (.list .nat :: .arrow .nat (.real .all) :: context)
      (.product (.list .nat) (.list (.real .all))) :=
  ch% table, seating ⊢
    (seating, labels.map table)

/-- The seating and the cache's values in order, with no memo table. -/
ch def observeCached over context (state : List ℕ × List (ℕ × ℝ)) ⊢ List ℕ × List ℝ :=
  (state.1, state.2.map fun entry => entry.2)

theorem start_safe : Meaning.Safe (.lift (start (context := context))) Set.univ := by
  unfold start; safe

/-- The lifted empty start is the Dirac law at the empty seating. -/
theorem start_apply (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (.lift (start (context := context))) start_safe input =
      Probability.QuasiBorel.SFinite.pure _ (Meaning.FirstOrder.List.encode []) :=
  (Meaning.Safe.Meaning.lift_ret_at .listNil _ input).trans
    (by rw [Meaning.Safe.Rules.listNil_apply]; rfl)

theorem choose_safe : Meaning.Safe (choose n (context := context)) Set.univ :=
  Meaning.Safe.lift (Meaning.Safe.bind
    (Distributions.Categorical.Law.code_safe
      (Meaning.Safe.rename _ seatingScope (Meaning.Safe.of_pure (PitmanYor.seatWeights_pure n) _)))
    (Meaning.Safe.ret (Meaning.Safe.of_pure rfl _)))

theorem observeCached_safe : Meaning.Safe (observeCached (context := context)) Set.univ := by
  unfold observeCached; safe

/-- The prior draw is safe everywhere because the sampler is. -/
theorem means_safe {priorVariance : Val context (.real .positive)}
    (varianceS : Meaning.Safe priorVariance Set.univ) :
    Meaning.Safe (means priorVariance) Set.univ :=
  Meaning.Safe.subst gaussian _ (fun boundVar => by
      cases boundVar with
      | head =>
          exact Meaning.Safe.pair (Meaning.Safe.of_pure rfl _) (Meaning.Safe.rename _ _ varianceS)
      | tail rest => exact nomatch rest) RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian_safe

theorem next_safe {likelihoodVariance : Val context (.real .positive)}
    {observation : Val context (.real .all)} (varianceS : Meaning.Safe likelihoodVariance Set.univ)
    (observationS : Meaning.Safe observation Set.univ) :
    Meaning.Safe (next likelihoodVariance observation) Set.univ := by
  refine Meaning.Safe.bind (Meaning.Safe.score ?_)
    (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Memo.Cache.appendAt_safe (Meaning.Safe.var _)
      (Meaning.Safe.projectFirst (Meaning.Safe.var _)))))
  unfold itemScore
  exact Meaning.Safe.subst itemWeight _ (fun boundVar => by
      cases boundVar with
      | head =>
          exact Meaning.Safe.rename _ _
            (Meaning.Safe.rename _ _ (Meaning.Safe.rename _ _ varianceS))
      | tail rest =>
          cases rest with
          | head => exact Meaning.Safe.var _
          | tail rest =>
              cases rest with
              | head =>
                  exact Meaning.Safe.rename _ _
                    (Meaning.Safe.rename _ _ (Meaning.Safe.rename _ _ observationS))
              | tail rest => exact nomatch rest) (Meaning.Safe.of_pure (phrase := itemWeight) rfl _)

theorem observe_safe : Meaning.Safe (observe (context := context)) Set.univ :=
  Meaning.Safe.of_pure rfl _

/-! ### The seating's labels in first-use order -/

theorem observe_apply (safe : Meaning.Safe (observe (context := context)) Set.univ)
    (seating : List Nat) (table : (Meaning.Space.Types.space (.arrow .nat (.real .all))).Carrier)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning observe safe
        (Meaning.FirstOrder.List.encode (element := .nat) seating, (table, input)) =
      (Meaning.FirstOrder.List.encode (element := .nat) seating,
        Meaning.FirstOrder.List.encode ((firstUse seating).map fun key => table key)) := by
  refine (Meaning.Safe.Rules.pair_apply (.var .head) _ safe (Meaning.Safe.var _) safe.pair_second
      (Meaning.FirstOrder.List.encode seating, (table, input))).trans
    (Prod.ext (Meaning.Safe.Values.var_apply _ _ _) ?_)
  refine (Meaning.Safe.Values.listFold_apply
      (context := .list .nat :: .arrow .nat (.real .all) :: context) _ _ _ safe.pair_second
      safe.pair_second.listFold_step Meaning.Safe.listNil (Meaning.Safe.of_pure rfl _)
      (Meaning.FirstOrder.List.encode seating, (table, input))).trans
    ?_
  rw [labels_apply, Meaning.Safe.Rules.listNil_apply, Meaning.FirstOrder.List.decode_encode]
  simp (disch := safe) only [meaning_simps]
  generalize firstUse seating = keys
  induction keys with
  | nil => rfl
  | cons key keys induction =>
      rw [List.foldr_cons, induction, Meaning.FirstOrder.List.decode_encode]
      rfl

theorem observeCached_apply (safe : Meaning.Safe (observeCached (context := context)) Set.univ)
    (seating : List Nat) (cache : Meaning.FirstOrder.MemoCache.Cache (.real .all))
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning observeCached safe
        ((Meaning.FirstOrder.List.encode (element := .nat) seating,
            Meaning.FirstOrder.List.encode (element := .product .nat (.real .all)) cache),
          input) =
      (Meaning.FirstOrder.List.encode (element := .nat) seating,
        Meaning.FirstOrder.List.encode (element := .real .all) (cache.map Prod.snd)) := by
  refine (Meaning.Safe.Rules.pair_apply _ _ safe safe.pair_first safe.pair_second _).trans
    (Prod.ext ?_ ?_)
  · simp (disch := safe) only [meaning_simps]
  refine (Meaning.Safe.Values.listFold_apply
      (context := .product (.list .nat) (Meaning.FirstOrder.MemoCache.cacheTy (.real .all)) ::
        context)
      _ _ _ safe.pair_second safe.pair_second.listFold_step Meaning.Safe.listNil
      (Meaning.Safe.projectSecond (Meaning.Safe.var _))
      ((Meaning.FirstOrder.List.encode seating, Meaning.FirstOrder.List.encode cache), input)).trans
    ?_
  simp (disch := safe) only [meaning_simps]
  rw [Meaning.FirstOrder.List.decode_encode]
  induction cache with
  | nil => rfl
  | cons entry cache induction =>
      rw [List.foldr_cons, induction, Meaning.FirstOrder.List.decode_encode]
      rfl

/-- The state carried by the exact cache implementation. -/
abbrev Seated : Ty := Meaning.Memo.Chain.Carried (.list .nat) (.real .all)

/-- The model's observation: labels and occupied tables' means. -/
abbrev Observed : Ty := .product (.list .nat) (.list (.real .all))

theorem stateType : Syntax.FirstOrder Seated := Syntax.FirstOrder.of_isSome rfl

theorem observedType : Syntax.FirstOrder Observed := Syntax.FirstOrder.of_isSome rfl

/-- The one row-open memo step. Unit indexes the checked view, while the
observation is the real value in its context. The table's body never reads it. -/
def chain (priorVariance likelihoodVariance : Val context (.real .positive)) :
    Meaning.Memo.Chain.MemoChain (.real .all :: context) Unit .unit (.real .all) (.list .nat)
      Observed where
  body := (means priorVariance).rename (Renaming.lift (Renaming.weaken (.real .all)))
  start := ch% observation ⊢ lift (start (context := context))
  choose _ := (choose n (context := context)).rename (Renaming.lift (Renaming.weaken (.real .all)))
  next _ := next (likelihoodVariance.weaken (.real .all)) (ch% observation ⊢ observation)
  observe := observe

private theorem admission_equal {current : Ctx} {judgment : Judgment}
    {first second : Phrase current judgment} (same : first = second)
    (evidence : Meaning.Safe second Set.univ) : Meaning.Safe first Set.univ := by
  cases same
  exact evidence

theorem chain_body_code (priorVariance likelihoodVariance : Val context (.real .positive)) :
    (chain n priorVariance likelihoodVariance).body =
      (means priorVariance).rename (Renaming.lift (Renaming.weaken (.real .all))) :=
  rfl

theorem chain_choose_code (priorVariance likelihoodVariance : Val context (.real .positive)) :
    (chain n priorVariance likelihoodVariance).choose () =
      (choose n (context := context)).rename (Renaming.lift (Renaming.weaken (.real .all))) :=
  rfl

theorem chain_next_code (priorVariance likelihoodVariance : Val context (.real .positive)) :
    (chain n priorVariance likelihoodVariance).next () =
      next (likelihoodVariance.weaken (.real .all)) (.var .head) :=
  rfl

theorem chain_body_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ) :
    Meaning.Safe (chain n priorVariance likelihoodVariance).body Set.univ :=
  admission_equal (chain_body_code n priorVariance likelihoodVariance)
    (Meaning.Safe.rename _ (Renaming.lift (Renaming.weaken (.real .all)))
      (means_safe (priorVariance := priorVariance) priorS))

theorem chain_targetRead_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ) :
    Meaning.Safe (chain n priorVariance likelihoodVariance).targetRead Set.univ :=
  Meaning.Memo.Chain.MemoChain.targetRead_safe _ (chain_body_safe n priorS)

theorem chain_choose_safe (priorVariance likelihoodVariance : Val context (.real .positive)) :
    Meaning.Safe ((chain n priorVariance likelihoodVariance).choose ()) Set.univ :=
  admission_equal (chain_choose_code n priorVariance likelihoodVariance)
    (Meaning.Safe.rename _ (Renaming.lift (Renaming.weaken (.real .all)))
      (choose_safe n (context := context)))

theorem chain_next_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ) :
    Meaning.Safe ((chain n priorVariance likelihoodVariance).next ()) Set.univ :=
  admission_equal (chain_next_code n priorVariance likelihoodVariance)
    (next_safe (likelihoodVariance := likelihoodVariance.weaken (.real .all))
      (observation := (.var .head : Val (.real .all :: context) (.real .all)))
      (Meaning.Safe.rename _ (Renaming.weaken (.real .all)) likelihoodS) (Meaning.Safe.var _))

/-- Exchange the runtime observation with the seating and its table. -/
def sourceScope :
    Renaming (.list .nat :: .arrow .nat (.real .all) :: .real .all :: context)
      (.real .all :: .list .nat :: .arrow .nat (.real .all) :: context) :=
  Renaming.comp (Renaming.lift Meaning.Space.Laws.swap) Meaning.Space.Laws.swap

/-- The mixture draws one table, then folds one fixed step over its runtime
observation list and reads the final seating and occupied means.

Constructs an unnormalized measure on a pair of lists: the cluster label for
each observation, and the occupied clusters' means in first-use order.
`mem` gives each label a shared Gaussian mean sampled from `means`, with mean
zero and variance `priorVariance`. For each observation, `chain` uses the
finite seating proposal `choose n`, reads its cluster's mean, scores the
Gaussian likelihood with variance `likelihoodVariance`, and appends the label
to the seating. Scores multiply into the observation likelihood.

Both variances have strictly positive types. The list of observations is
supplied to the program at runtime. The seating proposal fixes strength one
and discount one half and provides `n + 1` labels: `n` is a table horizon,
not a requirement that the observation list have exactly that length. -/
def mixture (priorVariance likelihoodVariance : Val context (.real .positive))
    (observations : Val context (.list (.real .all))) : Code context .sfin Observed :=
  let step := ((chain n priorVariance likelihoodVariance).sourceStep ()).rename sourceScope
  ch% do
    let table ← mem (key : ℕ) ↦ means priorVariance
    let seating ← Code.foldM (lift start) step observations
    return observe

/-- The cache starts beside the empty seating. -/
ch def cachedStart over context ⊢ Prob (List ℕ × List (ℕ × ℝ)) := pure ([], [])

/-- The same fixed memo step carries the cache beneath its runtime row. -/
def cachedStep (priorVariance likelihoodVariance : Val context (.real .positive)) :
    Code (.real .all :: Seated :: context) .sfin Seated :=
  ((chain n priorVariance likelihoodVariance).targetStep ()).rename Meaning.Space.Laws.swap

/-- The cache implementation observes only cached entries after one fold. -/
def cachedMixture (priorVariance likelihoodVariance : Val context (.real .positive))
    (observations : Val context (.list (.real .all))) : Code context .sfin Observed :=
  ch% do
    let state ← Code.foldM (lift cachedStart) (cachedStep n priorVariance likelihoodVariance)
      observations
    return observeCached

theorem cachedStart_safe : Meaning.Safe (.lift (cachedStart (context := context))) Set.univ := by
  unfold cachedStart; safe

/-- The cache starts at the empty seating and empty cache at every environment. -/
theorem cachedStart_apply (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (.lift (cachedStart (context := context))) cachedStart_safe input =
      Probability.QuasiBorel.SFinite.pure _
        (Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []) :=
  (Meaning.Safe.Meaning.lift_ret_at (.pair .listNil .listNil) _ input).trans
    (by
      rw [Meaning.Safe.Rules.pair_apply _ _ _ Meaning.Safe.listNil Meaning.Safe.listNil,
        Meaning.Safe.Rules.listNil_apply, Meaning.Safe.Rules.listNil_apply]; rfl)

theorem cachedStep_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ) :
    Meaning.Safe (cachedStep n priorVariance likelihoodVariance) Set.univ :=
  Meaning.Safe.rename _ Meaning.Space.Laws.swap
    (Meaning.Memo.Chain.MemoChain.targetStep_safe (chain n priorVariance likelihoodVariance)
      (y := ()) (chain_body_safe n priorS) (chain_choose_safe n priorVariance likelihoodVariance)
      (chain_next_safe n (priorVariance := priorVariance) likelihoodS))

/-- Safety of the one source step under its runtime row. -/
theorem sourceStep_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ) :
    Meaning.Safe (((chain n priorVariance likelihoodVariance).sourceStep ()).rename sourceScope)
      Set.univ :=
  Meaning.Safe.rename _ sourceScope
    (Meaning.Memo.Chain.MemoChain.sourceStep_safe (chain n priorVariance likelihoodVariance)
      (y := ()) (chain_choose_safe n priorVariance likelihoodVariance)
      (chain_next_safe n (priorVariance := priorVariance) likelihoodS))

theorem mixture_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    {observations : Val context (.list (.real .all))}
    (observationsS : Meaning.Safe observations Set.univ) :
    Meaning.Safe (mixture n priorVariance likelihoodVariance observations) Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.mem_firstOrder .nat (means_safe priorS) (.real .all))
    (Meaning.Safe.bind
      (Meaning.Fold.Rule.Fold.foldM_safe start_safe
        (sourceStep_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) likelihoodS)
        (Meaning.Safe.rename _ _ observationsS))
      (Meaning.Safe.ret observe_safe))

theorem cachedMixture_safe {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    {observations : Val context (.list (.real .all))}
    (observationsS : Meaning.Safe observations Set.univ) :
    Meaning.Safe (cachedMixture n priorVariance likelihoodVariance observations) Set.univ :=
  Meaning.Safe.bind
    (Meaning.Fold.Rule.Fold.foldM_safe cachedStart_safe (cachedStep_safe n priorS likelihoodS)
      observationsS)
    (Meaning.Safe.ret observeCached_safe)

end Examples.Studies.PitmanYorFilter.Model
