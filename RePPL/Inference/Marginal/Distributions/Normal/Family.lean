module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Family
import RePPL.Ch.Meaning.Safe.Reading
public import RePPL.Distributions.Normal.VarianceLikelihood
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Distributions.Normal.Polar.Family.Kernel

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal.Family

open RePPL RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open Probability
open RePPL.Inference.Marginal
open Probability.Measure (Set)
open RePPL.Distributions.Normal.VarianceLikelihood (likelihood likelihood_safe likelihood_eval)
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian gaussian_safe parameterEnvironment)
open RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.FirstOrder.Values

abbrev Stat : Ty := .product (.real .all) (.real .positive)

abbrev normalDraw : DrawFamily Distributions.Normal.Polar.Proposal.parameterType (.real .all) :=
  ⟨gaussian, gaussian_safe⟩

abbrev LikelihoodCtx : Ctx := [.real .positive, .real .all, .real .all]

theorem likelihood_weight (variance : (space (.real .positive)).Carrier)
    (latent observation : (space (.real .all)).Carrier) :
    Space.Operations.unaryValue (UnaryOp.widen (d := .positive) (e := .nonneg) rfl)
        (Safe.Meaning.meaning likelihood likelihood_safe (variance, latent, observation, ())) =
      Analysis.Gaussian.density latent.val variance.val observation.val := by
  have weightSafe : Meaning.Safe
      (Phrase.unary (UnaryOp.widen (d := .positive) (e := .nonneg) rfl) likelihood) Set.univ :=
    Meaning.Safe.of_pure rfl _
  have evaluated := Safe.FirstOrder.toAtomic_meaning_ofAtomic
    (Carrier.Space.FirstOrderContext.cons (.real .positive)
      (Carrier.Space.FirstOrderContext.cons (.real .all)
        (Carrier.Space.FirstOrderContext.cons (context := []) (.real .all) True.intro)))
    (.real .nonneg) (Phrase.unary (UnaryOp.widen (d := .positive) (e := .nonneg) rfl) likelihood) rfl
    weightSafe (variance, latent, observation, ())
  refine (Safe.Values.unary_apply _ _ weightSafe likelihood_safe _).symm.trans ?_
  refine evaluated.trans ?_
  simp only [phrase_eval]
  exact likelihood_eval _ variance latent observation

theorem likelihood_weight_subst_at {context : Ctx}
    (substitution : Substitution LikelihoodCtx context)
    (images : ∀ {ty : Ty} (boundVar : Var LikelihoodCtx ty),
      Meaning.Safe (substitution boundVar) Set.univ)
    (callSafe : Meaning.Safe
      (Phrase.unary (UnaryOp.widen (d := .positive) (e := .nonneg) rfl) (likelihood.subst substitution))
      Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning
        (Phrase.unary (UnaryOp.widen (d := .positive) (e := .nonneg) rfl) (likelihood.subst substitution))
        callSafe input =
      Analysis.Gaussian.density
        (Safe.Meaning.meaning (substitution (.tail .head)) (images _) input).val
        (Safe.Meaning.meaning (substitution .head) (images _) input).val
        (Safe.Meaning.meaning (substitution (.tail (.tail .head))) (images _) input).val := by
  rw [Safe.Values.unary_apply _ _ callSafe (Meaning.Safe.subst likelihood substitution images likelihood_safe),
    Safe.Meaning.subst_at likelihood likelihood_safe substitution images _ input
      (Safe.Meaning.meaning (substitution .head) (images _) input,
        Safe.Meaning.meaning (substitution (.tail .head)) (images _) input,
        Safe.Meaning.meaning (substitution (.tail (.tail .head))) (images _) input, ())
      fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest =>
          cases rest with
          | head => rfl
          | tail rest =>
            cases rest with
            | head => rfl
            | tail rest => exact nomatch rest]
  exact likelihood_weight _ _ _

end RePPL.Inference.Marginal.Distributions.Normal.Family
