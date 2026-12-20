module
import RePPL.Ch.Syntax.EvalSimp
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Reading
import Probability.Real.Grind

public import RePPL.Ch.Surface.Notation
public import RePPL.Inference.Marginal.Frame.Emission
public import RePPL.Inference.Marginal.Distributions.BetaBernoulli
public import RePPL.Distributions.Prelude.BernoulliLaw

@[expose] public section

set_option autoImplicit false

/-! # A coin as an emission of its Beta bias

A coin `bernoulli θ` drawn at a Beta bias `θ` is an emission of the coin cell:
its row is the coin itself, and its root is the predictive coin at the Beta's
shapes, heads with chance `a / (a + b)`. The emission is lawful against the two
counted outcomes with factor one, so `Emission.flips` turns `coinCell_absorbs`
into the chain's flip: drawing the bias and then the coin is drawing the coin
from its predictive and then the bias from the Beta moved by it.
-/

namespace RePPL.Inference.Marginal.Distributions.BetaBernoulli.Emission

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame RePPL.Inference.Marginal.Frame.Emission
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Distributions.BetaBernoulli
open RePPL.Distributions.Prelude.Bernoulli (bernoulli bernoulli_safe bernoulli_heads bernoulli_tails
  outcomes bool_law_ext weight_outcomes_at)
open Probability.Real.Construction.Dedekind (div add sub one lt le zero)
open RePPL.Inference.Marginal.Frame.Call (call₁ call₂)
open RePPL.Inference.Marginal.Frame.CallFacts (chains_call₂)
open Ch.Meaning.FirstOrder.Values
open RePPL.Ch.Syntax.Binding.Append (dropBack)

/-- A coin's draw as a family at its bias. -/
noncomputable def coinFamily : DrawFamily (.real .unitInterval) .bool := ⟨bernoulli, bernoulli_safe⟩

/-- The chance of heads at a Beta's shapes, `a / (a + b)`. -/
@[reducible] ch def coinShare (shapes : ℝ>0 × ℝ>0) ⊢ 𝕀 :=
  match toUnitInterval? (shapes.1 / (shapes.1 + shapes.2)) with
  | inl _ => 0
  | inr share => share

/-- The predictive coin at a Beta's shapes. -/
@[reducible] ch def coinPredictive (shapes : ℝ>0 × ℝ>0) ⊢ Prob 𝔹 :=
  bernoulli (coinShare shapes)

/-- A coin at its bias, with no parameter. -/
@[reducible] ch def coinKernel (parameter : Unit) (bias : 𝕀) ⊢ Prob 𝔹 :=
  bernoulli bias

theorem coinShare_safe : Safe coinShare Measure.Set.univ := by safe
theorem coinPredictive_safe : Safe coinPredictive Measure.Set.univ := by safe
theorem coinKernel_safe : Safe coinKernel Measure.Set.univ := by safe

/-- The predictive coin's family at the shapes. -/
noncomputable def predictiveFamily : DrawFamily Shapes .bool := ⟨coinPredictive, coinPredictive_safe⟩

/-- **The coin as an emission of its bias.** The row is the coin and the root
is the predictive coin at the shapes. -/
noncomputable def coinEmission : Emission coinCell .unit .bool where
  rootStat := Shapes
  root := predictiveFamily
  kernel := coinKernel
  summary := ch% parameter, statistic ⊢ statistic
  row := ch% parameter, observed ⊢ observed
  kernelSafe := coinKernel_safe
  summarySafe := Safe.var _
  rowSafe := Safe.var _

theorem share_complement (shapes : (space Shapes).Carrier) :
    sub one (div shapes.1.val (add shapes.1.val shapes.2.val)) =
      div shapes.2.val (add shapes.1.val shapes.2.val) := by
  have first : lt zero shapes.1.val := shapes.1.property
  have second : lt zero shapes.2.val := shapes.2.property
  real_grind

theorem share_inside (shapes : (space Shapes).Carrier) :
    Domain.unitInterval.Holds (div shapes.1.val (add shapes.1.val shapes.2.val)) := by
  have first : lt zero shapes.1.val := shapes.1.property
  have second : lt zero shapes.2.val := shapes.2.property
  have total : le zero (add shapes.1.val shapes.2.val) := by real_grind
  have heads := Probability.Real.Construction.Dedekind.div_nonnegative (by real_grind : le zero shapes.1.val) total
  have tails := Probability.Real.Construction.Dedekind.div_nonnegative (by real_grind : le zero shapes.2.val) total
  have complement := share_complement shapes
  exact ⟨heads, by real_grind⟩

theorem coinShare_val (shapes : (space Shapes).Carrier) :
    (Safe.Meaning.meaning coinShare coinShare_safe (shapes, ())).val =
      div shapes.1.val (add shapes.1.val shapes.2.val) := by
  read_meaning
  split
  next value classified =>
    exfalso
    change Carrier.Base.classify _ _ = _ at classified
    rw [Carrier.Base.classify_of_holds ?inside] at classified
    · cases classified
    case inside => exact share_inside shapes
  next value classified =>
    exact Space.Operations.classifyValue_inr classified

/-- **The coin's density.** A coin at its bias is the counted outcomes
reweighted by the coin cell's likelihood there. -/
theorem coin_density (bias : (space (.real .unitInterval)).Carrier)
    (density : Hom (space .bool) SFinite.weightSpace)
    (reads : ∀ outcome, density outcome = coinCell.likelihoodAt outcome bias) :
    coinFamily.drawLaw bias = SFinite.weight density outcomes :=
  bool_law_ext fun outcome => by
    rw [weight_outcomes_at, reads]
    cases outcome with
    | true =>
      refine (bernoulli_heads bias).trans ?_
      show _ = Real.ENNReal.finite (Safe.Meaning.meaning coinLikelihood coinLikelihood_safe (bias, true, ()))
      read_meaning
    | false =>
      refine (bernoulli_tails bias).trans ?_
      show _ = Real.ENNReal.finite (Safe.Meaning.meaning coinLikelihood coinLikelihood_safe (bias, false, ()))
      read_meaning

/-- **The predictive coin's density.** The predictive coin at the shapes is the
counted outcomes reweighted by the coin cell's predictive weight there. -/
theorem predictive_density (shapes : (space Shapes).Carrier)
    (density : Hom (space .bool) SFinite.weightSpace)
    (reads : ∀ outcome, density outcome = coinCell.weightAt outcome shapes) :
    predictiveFamily.drawLaw shapes = SFinite.weight density outcomes := by
  have calls : predictiveFamily.drawLaw shapes =
      coinFamily.drawLaw (Safe.Meaning.meaning coinShare coinShare_safe (shapes, ())) := by
    refine (coinFamily.law_call _ (fun | .head => by safe) coinPredictive_safe (shapes, ())).trans
      (congrArg coinFamily.drawLaw ?_)
    read_meaning
  rw [calls]
  refine bool_law_ext fun outcome => ?_
  rw [weight_outcomes_at, reads]
  cases outcome with
  | true =>
    refine (bernoulli_heads (Safe.Meaning.meaning coinShare coinShare_safe (shapes, ()))).trans ?_
    rw [coinShare_val]
    show _ = Real.ENNReal.finite (Safe.Meaning.meaning coinEvidence coinEvidence_safe (shapes, true, ()))
    read_meaning
  | false =>
    refine (bernoulli_tails (Safe.Meaning.meaning coinShare coinShare_safe (shapes, ()))).trans ?_
    rw [coinShare_val, share_complement]
    show _ = Real.ENNReal.finite (Safe.Meaning.meaning coinEvidence coinEvidence_safe (shapes, false, ()))
    read_meaning

def coinCall : Substitution [.real .unitInterval] [.real .unitInterval, .unit] := fun | .head => .var .head

theorem coinCall_images : ∀ {ty : Ty} (boundVar : Var [.real .unitInterval] ty),
    Safe (coinCall boundVar) Measure.Set.univ := fun | .head => Safe.var _

theorem coinKernel_call : coinKernel = coinFamily.draw.subst coinCall := by
  rfl

theorem coinKernel_law (bias : (space (.real .unitInterval)).Carrier) (parameter : (space Ty.unit).Carrier) :
    law coinKernel coinKernel_safe (bias, parameter, ()) = coinFamily.drawLaw bias := by
  exact (coinFamily.law_call coinCall coinCall_images coinKernel_safe _).trans
    (congrArg coinFamily.drawLaw (Safe.Values.var_apply _ _ _))

theorem coin_rowAt (parameter : (space Ty.unit).Carrier) (outcome : (space Ty.bool).Carrier) :
    coinEmission.rowAt parameter outcome = outcome :=
  Safe.Values.var_apply _ _ _

theorem coin_summaryAt (statistic : (space Shapes).Carrier) (parameter : (space Ty.unit).Carrier) :
    coinEmission.summaryAt statistic parameter = statistic :=
  Safe.Values.var_apply _ _ _

/-- The emission is lawful against the counted outcomes, with factor one. -/
theorem coinEmission_lawful :
    coinEmission.Lawful (fun _ => outcomes) (fun _ _ => Real.ENNReal.one) where
  kernelReads parameter := Hom.ext fun bias => by
    rw [Chain.kernelAt_apply, observeBy_apply]
    refine (coinKernel_law bias parameter).trans ?_
    refine coin_density bias _ fun outcome => ?_
    show coinCell.likelihoodAt (coinEmission.rowAt parameter outcome) bias = _
    rw [coin_rowAt]
  rootReads statistic parameter := by
    rw [SFinite.scale_one, coin_summaryAt]
    refine (predictive_density _ _ fun outcome => ?_).symm
    show coinCell.weightAt (coinEmission.rowAt parameter outcome) statistic = _
    rw [coin_rowAt]

/-- **The coin's flip.** Drawing the bias and then the coin is drawing the coin
from its predictive and then the bias from the Beta moved by it. -/
theorem coinEmission_flips : coinEmission.chain.Flips :=
  Emission.flips _ coinEmission_lawful coinCell_absorbs

section Call

variable {Γ Δ : Ctx}

/-- A coin called at a bias is the kernel called at the bias and no parameter. -/
theorem coinKernel_at (bias : Val Γ (.real .unitInterval)) :
    coinKernel.subst (call₂ .unit bias) = bernoulli.subst (call₁ bias) := by
  rw [coinKernel_call]
  show (bernoulli.subst coinCall).subst _ = _
  rw [Phrase.subst_comp]
  congr 1
  funext ty boundVar
  cases boundVar with
  | head => rfl
  | tail rest => exact nomatch rest

/-- **A coin at a delayed bias chains.** A coin drawn at a bias the residual
holds as a latent chains as the coin's emission, at no parameter. -/
theorem coin_chains {b : Frame Δ Γ} {bias : Val Γ (.real .unitInterval)}
    {index : Var b.latents (.real .unitInterval)}
    (readsLatent : PartialRenaming.renameOption (bias.subst b.reads.subst)
      (dropBack b.latents) = some (.var index))
    (biasSafe : Safe bias Measure.Set.univ := by safe) :
    ChainsAs b (bernoulli.subst (call₁ bias)) index coinEmission.chain.kernel .unit :=
  coinKernel_at bias ▸ chains_call₂ coinKernel_safe rfl readsLatent Safe.unit biasSafe Safe.unit

end Call

end RePPL.Inference.Marginal.Distributions.BetaBernoulli.Emission
