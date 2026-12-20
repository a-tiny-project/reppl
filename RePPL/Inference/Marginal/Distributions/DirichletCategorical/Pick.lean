module
import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Reading

public import Probability.Analysis.Categorical
public import RePPL.Ch.Meaning.FirstOrder.Measure
public import RePPL.Ch.Meaning.FirstOrder.Weight
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Inference.Marginal.Frame.Emission
public import RePPL.Distributions.Categorical.Law
public import RePPL.Distributions.Prelude.Categorical
public import RePPL.Inference.Marginal.Distributions.DirichletCategorical

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.DirichletCategorical.Pick

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame RePPL.Inference.Marginal.Frame.Emission
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Distributions.Dirichlet.Code (Weights)
open RePPL.Inference.Marginal.Distributions.DirichletCategorical
open RePPL.Distributions.Prelude.Categorical (categorical)
open RePPL.Ch.Carrier.Lanes
open Probability.Real (NNReal ENNReal)
open Probability.Analysis
open Ch.Meaning.FirstOrder.Values

variable {dimension : Nat}

/-- A tensor's lanes as the weights of a categorical draw. -/
@[reducible] ch def pickWeights {dimension : Nat} (weights : Weights dimension) ⊢ ℝ≥0^[dimension + 1] :=
  ⟨(lane : Fin [dimension + 1]) ↦ toNNReal weights[lane]⟩

theorem pickWeights_pure : Pure (pickWeights (dimension := dimension)) := rfl

theorem pickWeights_safe : Safe (pickWeights (dimension := dimension)) Measure.Set.univ :=
  Safe.of_pure pickWeights_pure _

/-- A category drawn with the tensor's lanes as weights: lane `k` has probability
`w[k] / Σw`. -/
@[reducible] ch def pickDraw {dimension : Nat} (weights : Weights dimension) ⊢ Prob (Category dimension) :=
  categorical ⟨(lane : Fin [dimension + 1]) ↦ toNNReal weights[lane]⟩

theorem pickDraw_safe : Safe (pickDraw (dimension := dimension)) Measure.Set.univ := by
  safe

/-- The category's draw as a family at the tensor. -/
noncomputable def pickFamily (dimension : Nat) : DrawFamily (Weights dimension) (Category dimension) :=
  ⟨pickDraw, pickDraw_safe⟩

/-- The weights a draw reads at a tensor. -/
noncomputable def sharesAt (weights : (space (Weights dimension)).Carrier) :
    Shape.Index [dimension + 1] → NNReal :=
  fun lane => Safe.Meaning.meaning pickWeights pickWeights_safe (weights, ()) lane

/-- The draw's measure is the categorical law of the lanes. -/
theorem pick_measure (weights : (space (Weights dimension)).Carrier) :
    lawMeasure .sfin (Syntax.FirstOrder.index [dimension + 1]) ((pickFamily dimension).drawLaw weights) =
      Probability.Analysis.categorical (indexLanes (dimension + 1)).list
        (RePPL.Distributions.Categorical.Law.laneWeights (dimension + 1) (sharesAt weights)) := by
  show lawMeasure .sfin _ (Space.Monad.Laws.embed .prob _
    (Safe.Meaning.meaning (RePPL.Distributions.Categorical.Code.code (dimension + 1) pickWeights)
      pickDraw_safe (weights, ()))) = _
  rw [lawMeasure_embed, lawMeasure_eq,
    RePPL.Distributions.Categorical.Law.code_law pickWeights pickWeights_safe pickDraw_safe]
  refine (RePPL.Ch.Meaning.Space.Primitive.categoricalValue_toGiry (dimension + 1) _).trans ?_
  exact RePPL.Distributions.Categorical.Law.laneDraw_categorical (dimension + 1) _


abbrev drawEnvironment (dimension : Nat) : Carrier.Space.FirstOrderContext [Weights dimension] :=
  Carrier.Space.FirstOrderContext.cons (context := []) (tensors dimension) True.intro

/-- The weight of a lane is the lane, widened. -/
theorem sharesAt_eq (weights : (space (Weights dimension)).Carrier) (lane : Shape.Index [dimension + 1]) :
    sharesAt weights lane =
      UnaryOp.eval Carrier.Base.base (UnaryOp.widen (d := .positive) (e := .nonneg) rfl)
        (Space.Comparison.toAtomic (tensors dimension) weights lane) := by
  have evaluated := Safe.FirstOrder.toAtomic_meaning (drawEnvironment dimension)
    (.tensor [dimension + 1] (.real .nonneg)) (pickWeights (dimension := dimension)) pickWeights_pure
    pickWeights_safe (weights, ())
  simp only [pickWeights, phrase_eval, Var.get] at evaluated
  exact congrFun evaluated lane

open Probability.Real.Construction.Dedekind in
theorem sharesAt_toReal (weights : (space (Weights dimension)).Carrier) (lane : Shape.Index [dimension + 1]) :
    NNReal.toReal (sharesAt weights lane) =
      RePPL.Distributions.Dirichlet.Code.lanes (Space.Comparison.toAtomic (tensors dimension) weights) lane.1 := by
  rw [sharesAt_eq]
  rfl

theorem enumerate_map {α : Type} (count : Nat) (values : Shape.Index [count] → α) :
    (Shape.enumerate [count]).map values = (List.finRange count).map fun index => values (index, ()) := by
  show (List.flatMap (fun coordinate => [(coordinate, ())]) (List.finRange count)).map values = _
  induction List.finRange count with
  | nil => rfl
  | cons head tail induction => exact congrArg (List.cons _) induction

open Probability.Real.Construction.Dedekind in
theorem sharesAt_total (weights : (space (Weights dimension)).Carrier) :
    NNReal.toReal (laneTotal (dimension + 1) (sharesAt weights)) =
      additiveLaws.finSum (dimension + 1)
        (RePPL.Distributions.Dirichlet.Code.lanes (Space.Comparison.toAtomic (tensors dimension) weights)) := by
  show NNReal.toReal (NNReal.additiveLaws.listSum ((Shape.enumerate [dimension + 1]).map _)) = _
  rw [NNReal.additiveLaws.listSum_map_hom additiveLaws NNReal.toReal NNReal.toReal_zero
    NNReal.toReal_add, enumerate_map, additiveLaws.finSum_eq_listSum]
  exact congrArg additiveLaws.listSum (List.map_congr_left fun index _ => sharesAt_toReal weights (index, ()))

open Probability.Real.Construction.Dedekind in
theorem sharesAt_positive (weights : (space (Weights dimension)).Carrier) :
    laneTotal (dimension + 1) (sharesAt weights) ≠ NNReal.zero := by
  show NNReal.additiveLaws.listSum ((indexLanes (dimension + 1)).list.map _) ≠ _
  cases listed : (indexLanes (dimension + 1)).list with
  | nil => exact absurd listed (indexLanes (dimension + 1)).nonempty
  | cons head _ =>
      intro total
      have vanishes := congrArg NNReal.toReal (NNReal.add_eq_zero_iff.mp total).1
      rw [sharesAt_toReal, NNReal.toReal_zero] at vanishes
      have positive : lt zero (RePPL.Distributions.Dirichlet.Code.lanes (Space.Comparison.toAtomic (tensors dimension) weights) head.1) :=
        (Space.Comparison.toAtomic (tensors dimension) weights head).property
      rw [vanishes] at positive
      exact lt_irrefl _ positive

theorem laneWeights_sharesAt (weights : (space (Weights dimension)).Carrier) :
    RePPL.Distributions.Categorical.Law.laneWeights (dimension + 1) (sharesAt weights) = sharesAt weights := by
  unfold RePPL.Distributions.Categorical.Law.laneWeights
  exact ite_eq_right (sharesAt_positive weights)

open Probability.Real.Construction.Dedekind in
/-- A category's share of the lanes is `pickCell`'s likelihood of it. -/
theorem share_reads (weights : (space (Weights dimension)).Carrier)
    (category : (space (Category dimension)).Carrier) :
    categoricalShare (indexLanes (dimension + 1)).list (sharesAt weights) category =
      (pickCell dimension).likelihoodAt category weights := by
  refine Eq.trans ?_ (weight_reads category weights).symm
  refine (ENNReal.ofReal_toReal_finite _).symm.trans (congrArg ENNReal.ofReal ?_)
  show div (NNReal.toReal (sharesAt weights category)) (NNReal.toReal (laneTotal (dimension + 1) (sharesAt weights))) = _
  rw [sharesAt_toReal, sharesAt_total]

/-- Each category once, as a law. -/
noncomputable def countLaw (dimension : Nat) : SFinite.Law (space (Category dimension)) :=
  ofMeasure (.index [dimension + 1]) (counting (indexLanes (dimension + 1)).list)
    (Probability.Measure.Measure.SFinite.ofFinite (counting_finite _))

/-- **The draw's density.** A category's draw at a tensor is the counting law
reweighted by `pickCell`'s likelihood there. -/
theorem pick_density (weights : (space (Weights dimension)).Carrier)
    (density : Hom (space (Category dimension)) SFinite.weightSpace)
    (reads : ∀ category, density category = (pickCell dimension).likelihoodAt category weights) :
    (pickFamily dimension).drawLaw weights = SFinite.weight density (countLaw dimension) := by
  apply lawMeasure_injective .sfin (.index [dimension + 1])
  rw [lawMeasure_weight, pick_measure, laneWeights_sharesAt, countLaw, lawMeasure_ofMeasure,
    ← withDensity_counting]
  exact congrArg (Probability.Measure.Measure.withDensity _)
    (funext fun category => (share_reads weights category).trans (reads category).symm)

/-- The kernel's tensor as the draw's argument. -/
def pickCall : Substitution [Weights dimension] [Weights dimension, .unit] := fun | .head => .var .head

theorem pickCall_images : ∀ {ty : Ty} (boundVar : Var [Weights dimension] ty),
    Safe (pickCall boundVar) Measure.Set.univ := fun | .head => Safe.var _

/-- The draw as a kernel at the tensor, with no parameter. -/
@[reducible] ch def pickKernel {dimension : Nat} (parameter : Unit) (weights : Weights dimension) ⊢
    Prob (Category dimension) :=
  categorical ⟨(lane : Fin [dimension + 1]) ↦ toNNReal weights[lane]⟩

theorem pickKernel_call : pickKernel (dimension := dimension) = pickDraw.subst pickCall := by
  show RePPL.Distributions.Categorical.Code.code (dimension + 1) _ =
    (RePPL.Distributions.Categorical.Code.code (dimension + 1) pickWeights).subst pickCall
  rw [RePPL.Distributions.Categorical.Code.code_subst]
  rfl

theorem pickKernel_safe : Safe (pickKernel (dimension := dimension)) Measure.Set.univ := by
  safe

theorem pickKernel_law (safe : Safe (pickKernel (dimension := dimension)) Measure.Set.univ)
    (weights : (space (Weights dimension)).Carrier) (parameter : (space Ty.unit).Carrier) :
    law pickKernel safe (weights, parameter, ()) = (pickFamily dimension).drawLaw weights := by
  revert safe
  rw [pickKernel_call]
  intro safe
  exact ((pickFamily dimension).law_call pickCall pickCall_images safe _).trans
    (congrArg (pickFamily dimension).drawLaw (Safe.Values.var_apply _ _ _))

/-- **The category as an emission of a Dirichlet tensor.** The child is the
category, its row is itself, and its root is the draw at the concentration,
whose lane `k` has the predictive probability `αₖ / Σα`. -/
noncomputable def pickEmission (dimension : Nat) :
    Emission (pickCell dimension) .unit (Category dimension) where
  rootStat := Weights dimension
  root := pickFamily dimension
  kernel := pickKernel
  summary := ch% parameter, statistic ⊢ statistic
  row := ch% parameter, observed ⊢ observed
  kernelSafe := pickKernel_safe
  summarySafe := Safe.var _
  rowSafe := Safe.var _

theorem pick_rowAt (parameter : (space Ty.unit).Carrier) (category : (space (Category dimension)).Carrier) :
    (pickEmission dimension).rowAt parameter category = category :=
  Safe.Values.var_apply _ _ _

theorem pick_summaryAt (statistic : (space (Weights dimension)).Carrier) (parameter : (space Ty.unit).Carrier) :
    (pickEmission dimension).summaryAt statistic parameter = statistic :=
  Safe.Values.var_apply _ _ _

/-- The emission is lawful against the counting law, with factor one: the
predictive weight of a category is the root's probability of it. -/
theorem pickEmission_lawful :
    (pickEmission dimension).Lawful (fun _ => countLaw dimension) (fun _ _ => Real.ENNReal.one) where
  kernelReads parameter := Hom.ext fun weights => by
    rw [Chain.kernelAt_apply, observeBy_apply]
    refine (pickKernel_law _ weights parameter).trans ?_
    refine pick_density weights _ fun category => ?_
    show (pickCell dimension).likelihoodAt ((pickEmission dimension).rowAt parameter category) weights = _
    rw [pick_rowAt]
  rootReads statistic parameter := by
    rw [SFinite.scale_one, pick_summaryAt]
    refine (pick_density _ _ fun category => ?_).symm
    show (pickCell dimension).likelihoodAt ((pickEmission dimension).rowAt parameter category) statistic = _
    rw [pick_rowAt]

/-- The weights an inline draw from a tensor reads. -/
def shares {Γ : Ctx} (weights : Val Γ (Weights dimension)) :
    Val Γ (.tensor [dimension + 1] (.real .nonneg)) := ch% ⟨lane ↦ toNNReal weights[lane]⟩

/-- An inline draw from a tensor is the kernel called at it. -/
theorem pickKernel_at {Γ : Ctx} (weights : Val Γ (Weights dimension)) :
    pickKernel.subst (two weights .unit) =
      RePPL.Distributions.Categorical.Code.code (dimension + 1) (shares weights) := by
  show (RePPL.Distributions.Categorical.Code.code (dimension + 1) _).subst _ = _
  rw [RePPL.Distributions.Categorical.Code.code_subst]
  rfl

/-- The flip through a table entry. -/
theorem pickTable_flips {key : Ty} (keyType : Key key) :
    ((pickEmission dimension).table keyType (tensors dimension)).chain.Flips := by
  classical
  exact Emission.flips _ (pickEmission_lawful.table keyType (tensors dimension))
    ((pickCell dimension).table_absorbs keyType (tensors dimension) pickCell_absorbs)

section Entry

open RePPL.Ch.Syntax.Binding.Append

variable {Γ Δ : Ctx} {key : Ty}

/-- **A draw from a table entry chains.** A category drawn inline from the
entry of a table of tensors, at a key the residual reads, chains as the
emission through that entry. -/
theorem picks_entry (keyType : Key key) {b : Frame Δ Γ}
    (table : Val Γ (.arrow key (Weights dimension))) (at_ : Val Γ key) {at' : Val Δ key}
    {index : Var b.latents (.arrow key (Weights dimension))}
    (readsKey : b.translate at_ = some at')
    (readsLatent : PartialRenaming.renameOption (table.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (tableSafe : Safe table Measure.Set.univ := by safe)
    (keySafe : Safe at_ Measure.Set.univ := by safe)
    (keySafe' : Safe at' Measure.Set.univ := by safe) :
    ChainsAs b (RePPL.Distributions.Categorical.Code.code (dimension + 1) (shares (.app table at_))) index
      ((pickEmission dimension).table keyType (tensors dimension)).chain.kernel
      (.pair at' .unit) :=
  pickKernel_at (.app table at_) ▸
    chains_entry pickKernel_safe readsKey rfl readsLatent tableSafe keySafe Safe.unit keySafe' Safe.unit

end Entry

section Plain

open RePPL.Ch.Syntax.Binding.Append
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂)
open RePPL.Inference.Marginal.Frame.CallFacts (chains_call₂)

variable {Γ Δ : Ctx}

theorem pickKernel_called (weights : Val Γ (Weights dimension)) :
    pickKernel.subst (call₂ .unit weights) = pickKernel.subst (two weights .unit) := rfl

theorem pickDraw_called (weights : Val Γ (Weights dimension)) :
    pickKernel.subst (call₂ .unit weights) = pickDraw.subst (call₁ weights) := by
  rw [pickKernel_call, Phrase.subst_comp]
  congr 1
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail rest => exact nomatch rest

/-- **A draw at a delayed tensor chains.** A category drawn inline from a
tensor the residual holds as a latent chains as the emission, at no parameter. -/
theorem picks_at {b : Frame Δ Γ} {weights : Val Γ (Weights dimension)}
    {index : Var b.latents (Weights dimension)}
    (readsLatent : PartialRenaming.renameOption (weights.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (weightsSafe : Safe weights Measure.Set.univ := by safe) :
    ChainsAs b (RePPL.Distributions.Categorical.Code.code (dimension + 1) (shares weights)) index
      (pickEmission dimension).chain.kernel .unit :=
  (pickKernel_called weights).trans (pickKernel_at weights) ▸
    chains_call₂ pickKernel_safe rfl readsLatent Safe.unit weightsSafe Safe.unit

/-- **A called draw at a delayed tensor chains.** `pickDraw weights` at a tensor
the residual holds as a latent chains as the emission, at no parameter. -/
theorem pickDraw_chains {b : Frame Δ Γ} {weights : Val Γ (Weights dimension)}
    {index : Var b.latents (Weights dimension)}
    (readsLatent : PartialRenaming.renameOption (weights.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (weightsSafe : Safe weights Measure.Set.univ := by safe) :
    ChainsAs b (pickDraw.subst (call₁ weights)) index (pickEmission dimension).chain.kernel .unit :=
  pickDraw_called weights ▸
    chains_call₂ pickKernel_safe rfl readsLatent Safe.unit weightsSafe Safe.unit

/-- Recognize a categorical draw from one entry of a deferred table.
The translated key selects the entry whose weights determine the draw.
The draw divides each weight by the sum of the entry's weights. -/
theorem pickDraw_entry {key : Ty} (keyType : Key key)
    {b : Frame Δ Γ} {table : Val Γ (.arrow key (Weights dimension))} {at_ : Val Γ key}
    {at' : Val Δ key} {index : Var b.latents (.arrow key (Weights dimension))}
    (readsKey : b.translate at_ = some at')
    (readsLatent : PartialRenaming.renameOption (table.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (tableSafe : Safe table Measure.Set.univ := by safe)
    (keySafe : Safe at_ Measure.Set.univ := by safe)
    (keySafe' : Safe at' Measure.Set.univ := by safe) :
    ChainsAs b (pickDraw.subst (call₁ (.app table at_))) index
      ((pickEmission dimension).table keyType (tensors dimension)).chain.kernel (.pair at' .unit) := by
  rw [← pickDraw_called, pickKernel_called, pickKernel_at]
  exact picks_entry keyType table at_ readsKey readsLatent tableSafe keySafe keySafe'

/-- The emission's flip at the tensor itself. -/
theorem pickEmission_flips : (pickEmission dimension).chain.Flips :=
  Emission.flips _ pickEmission_lawful pickCell_absorbs

end Plain

end RePPL.Inference.Marginal.Distributions.DirichletCategorical.Pick
