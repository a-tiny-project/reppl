module
public import RePPL.Ch.Surface
import RePPL.Ch.Meaning.Safe.Reading

public import RePPL.Inference.Marginal.Distributions.Normal.Family

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Normal.Weight

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal.Distributions.Normal.Family (likelihood_weight_subst_at)
open RePPL.Ch.Meaning.Safe.Reading (weaken_subst_single)

export RePPL.Distributions.Normal.VarianceLikelihood (itemWeight)

theorem itemWeight_subst_at {context : Ctx}
    (substitution : Substitution [.real .positive, .real .all, .real .all] context)
    (images : ∀ {ty : Ty} (boundVar : Var [.real .positive, .real .all, .real .all] ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (callSafe : Safe (itemWeight.subst substitution) Measure.Set.univ)
    (input : (environment context).Carrier) :
    Safe.Meaning.meaning (itemWeight.subst substitution) callSafe input =
      Analysis.Gaussian.density
        (Safe.Meaning.meaning (substitution (.tail .head)) (images _) input).val
        (Safe.Meaning.meaning (substitution .head) (images _) input).val
        (Safe.Meaning.meaning (substitution (.tail (.tail .head))) (images _) input).val := by
  have itemSafe : Safe itemWeight Measure.Set.univ := Safe.of_pure (phrase := itemWeight) rfl _
  rw [Safe.Meaning.subst_at itemWeight itemSafe substitution images callSafe input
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
  refine (likelihood_weight_subst_at _ (fun boundVar => by
    cases boundVar with
    | head => safe
    | tail rest =>
      cases rest with
      | head => safe
      | tail rest =>
        cases rest with
        | head => safe
        | tail rest => exact nomatch rest) itemSafe _).trans ?_
  try simp only [Assignment.substitution, Assignment.get,
    phrase_walk, Ch.Meaning.Safe.Values.var_apply]
  try simp (disch := safe) only [meaning_simps]
  try rfl

end RePPL.Inference.Marginal.Distributions.Normal.Weight
