module

public import RePPL.Inference.MCMC.Auxiliary.Neighbourhood
public import RePPL.Distributions.Categorical.Runtime.Call
public import RePPL.Inference.MCMC.Invariant.Bind
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Pick

open Probability.Real Probability.Measure
open Probability.QuasiBorel (Hom)
open RePPL RePPL.Inference
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Syntax
open RePPL.Ch.Meaning.Space.Types (space environment)
open RePPL.Ch.Meaning.Safe.Meaning (meaning bind_embed_everywhere)
open RePPL.Inference.MCMC.Invariant.Law (invariantAt)
open RePPL.Inference.MCMC.Auxiliary.Pairs RePPL.Inference.MCMC.Auxiliary.Neighbourhood
open RePPL.Distributions.Categorical.Runtime.Code (law readAt total Weights)

variable {context : Ctx} {current result : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)}

theorem position_measurable {κ : Type} (Y : Space κ) (function : Nat → κ) :
    MeasurableMap (Space.discrete Nat) Y function :=
  fun _ => Space.discrete_measurable _

theorem enumerated {κ : Type} (list : List κ) (function : Nat → κ)
    (reads : ∀ position (within : position < list.length), function position = list[position]) :
    (List.range list.length).map function = list := by
  apply List.ext_getElem
  · simp
  · intro position first second
    simp only [List.getElem_map, List.getElem_range]
    exact reads position second

theorem law_map {κ : Type} {Y : Space κ} (weights : List NNReal)
    (positive : total weights ≠ NNReal.zero) (function : Nat → κ) (image : κ → NNReal)
    (agree : ∀ position, position < weights.length →
      weights.getD position NNReal.zero = image (function position)) :
    (law weights).map function (position_measurable Y function) =
      shares Y ((List.range weights.length).map function) image := by
  classical
  have nonempty : weights ≠ [] := fun empty => positive (by rw [empty]; rfl)
  unfold law
  rw [ite_eq_right nonempty]
  exact shares_map (X := Space.discrete Nat) _ _ function _ image fun position member => by
    unfold readAt
    rw [ite_eq_right positive]
    exact agree position (List.mem_range.mp member)

theorem read_shares {κ : Type} {Y : Space κ} (list : List κ) (function : Nat → κ)
    (image : κ → NNReal) (positive : total (list.map image) ≠ NNReal.zero)
    (reads : ∀ position (within : position < list.length), function position = list[position]) :
    (law (list.map image)).map function (position_measurable Y function) =
      shares Y list image := by
  rw [law_map (list.map image) positive function image (fun position within => by
      have inside : position < list.length := by simpa using within
      rw [reads position inside]
      simp [inside]),
    List.length_map, enumerated list function reads]

def pickThen (weights : context ⊢ Weights) (read : (context, Ty.nat) ⊢ result) :
    Code context .prob result :=
  ch% do
    let index ← Distributions.Categorical.Runtime.Call.call weights
    return read index

theorem pickThen_safe {weights : context ⊢ Weights} {read : (context, Ty.nat) ⊢ result}
    (weightsSafe : Meaning.Safe weights Set.univ) (readSafe : Meaning.Safe read Set.univ) :
    Meaning.Safe (pickThen weights read) Set.univ :=
  Meaning.Safe.Meaning.bind_safe _ _ (Distributions.Categorical.Runtime.Call.call_safe weightsSafe)
    (Meaning.Safe.ret readSafe)

theorem pickThen_law {weights : context ⊢ Weights} {read : (context, Ty.nat) ⊢ result}
    (weightsSafe : Meaning.Safe weights Set.univ) (readSafe : Meaning.Safe read Set.univ)
    (safe : Meaning.Safe (pickThen weights read) Set.univ)
    (input : (environment context).Carrier) :
    (Meaning.Space.Monad.Laws.embed .prob (space result)
        (meaning (pickThen weights read) safe input)).val =
      (law (Meaning.FirstOrder.List.decode (element := .real .nonneg)
          (meaning weights weightsSafe input))).map
        (fun position => meaning read readSafe (position, input))
        (position_measurable (space result).toMeasurable _) := by
  have callSafe := Distributions.Categorical.Runtime.Call.call_safe weightsSafe
  refine (congrArg Subtype.val
    (bind_embed_everywhere _ _ safe callSafe (Meaning.Safe.ret readSafe) input)).trans ?_
  rw [Probability.QuasiBorel.SFinite.bind_val,
    ← Distributions.Categorical.Runtime.Call.call_law weightsSafe callSafe input]
  refine Eq.trans ?_ (Probability.Measure.Measure.map_comp _ _ _ _ _).symm
  refine (congrArg (Measure.bind _) (Kernel.ext fun point => ?_)).trans
    (Measure.bind_deterministic _ _ _)
  rw [Probability.QuasiBorel.SFinite.toKernel_apply, Kernel.deterministic_apply]
  show (Meaning.Space.Monad.Laws.embed .prob (space result)
      (meaning (Phrase.ret read) (Meaning.Safe.ret readSafe) (point, input))).val = _
  rw [MCMC.Invariant.Bind.ret_law readSafe, Probability.QuasiBorel.SFinite.pure_val]
  rfl

theorem ones_total {κ : Type} (list : List κ) (nonempty : list ≠ []) :
    total (list.map fun _ => NNReal.one) ≠ NNReal.zero := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  intro zero
  exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp zero).1

@[macro_inline] def neighbourhoodPick {grade : Grade} {target : Code context grade current}
    {prior : Core.Law.LawFamily (environment context) (space current)}
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    {ones weighs : Val (current :: context) Weights}
    {read : Val (Ty.nat :: current :: context) current}
    (onesSafe : Meaning.Safe ones Set.univ) (weighsSafe : Meaning.Safe weighs Set.univ)
    (readSafe : Meaning.Safe read Set.univ)
    (states : X.Carrier → List (space current).Carrier)
    (near : X.Carrier → (space current).Carrier → List (space current).Carrier)
    (share : X.Carrier → (space current).Carrier → NNReal) (scale : X.Carrier → ENNReal)
    (symmetric : ∀ x, (pairsOut (states x) (near x)).Perm (pairsBack (states x) (near x)))
    (targets : ∀ x,
      (prior (encode x)).val =
        Measure.smul (scale x)
          (weighted (space current).toMeasurable (states x) fun value =>
            NNReal.additiveLaws.listSum ((near x value).map fun _ => share x value)))
    (onesValue : ∀ x value, value ∈ states x →
      Meaning.FirstOrder.List.decode (element := .real .nonneg)
          (meaning ones onesSafe (value, encode x)) =
        (near x value).map fun _ => NNReal.one)
    (weighsValue : ∀ x value, value ∈ states x →
      Meaning.FirstOrder.List.decode (element := .real .nonneg)
          (meaning weighs weighsSafe (value, encode x)) =
        (near x value).map (share x))
    (readValue : ∀ x value, value ∈ states x →
      ∀ position (within : position < (near x value).length),
        meaning read readSafe (position, value, encode x) = (near x value)[position]) :
    Core.Law.LawAnswer (invariantAt encode current) target :=
  neighbourhood targetReads
    ⟨pickThen_safe onesSafe readSafe, rfl⟩ ⟨pickThen_safe weighsSafe readSafe, rfl⟩
    states near share scale symmetric targets
    (fun x value member nonempty =>
      (pickThen_law onesSafe readSafe _ (value, encode x)).trans (by
        rw [onesValue x value member]
        exact read_shares (near x value) _ (fun _ => NNReal.one)
          (ones_total _ nonempty) (readValue x value member)))
    (fun x value member positive =>
      (pickThen_law weighsSafe readSafe _ (value, encode x)).trans (by
        rw [weighsValue x value member]
        exact read_shares (near x value) _ (share x) positive (readValue x value member)))

end RePPL.Inference.MCMC.Auxiliary.Pick

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
