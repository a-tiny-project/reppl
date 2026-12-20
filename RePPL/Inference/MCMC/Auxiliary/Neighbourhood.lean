module

public import RePPL.Inference.MCMC.Auxiliary.Law
public import RePPL.Inference.MCMC.Auxiliary.Pairs

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Neighbourhood

open Probability.Real Probability.Measure
open Probability.QuasiBorel (Hom)
open Probability.QuasiBorel.SFinite (bind toKernel)
open Ch Ch.Syntax.Core Ch.Syntax.Type
open Ch.Meaning.Space.Types (space environment)
open MCMC.Invariant.Law (sectionLaw invariantAt)
open RePPL.Inference.MCMC.Auxiliary.Pairs

variable {context : Ctx} {current aux : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Hom X (environment context)} {grade : Grade}
  {target : Code context grade current}
  {observe : Code (current :: context) .prob aux}
  {restore : Code (aux :: context) .prob current}
  {prior : Core.Law.LawFamily (environment context) (space current)}
  {forward : Core.Law.LawFamily (environment (current :: context)) (space aux)}
  {backward : Core.Law.LawFamily (environment (aux :: context)) (space current)}

@[macro_inline] def invariantPairs
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    (observeReads : Core.Answer.Sem (Core.Law.churchLawSubject (current :: context) .prob aux)
      observe forward)
    (restoreReads : Core.Answer.Sem (Core.Law.churchLawSubject (aux :: context) .prob current)
      restore backward)
    (left : X.Carrier → List (space current).Carrier)
    (out : X.Carrier → (space current).Carrier → List (space aux).Carrier)
    (right : X.Carrier → List (space aux).Carrier)
    (back : X.Carrier → (space aux).Carrier → List (space current).Carrier)
    (joint : X.Carrier → (space current).Carrier → (space aux).Carrier → NNReal)
    (scale : X.Carrier → ENNReal)
    (same : ∀ x, (pairsOut (left x) (out x)).Perm (pairsBack (right x) (back x)))
    (targets : ∀ x,
      (prior (encode x)).val =
        Measure.smul (scale x) (weighted (space current).toMeasurable (left x)
          (rowTotal (out x) (joint x))))
    (rows : ∀ x point, point ∈ left x →
      Measure.smul (ENNReal.finite (rowTotal (out x) (joint x) point))
          (sectionLaw forward (encode x) point).val =
        weighted (space aux).toMeasurable (out x point) (joint x point))
    (columns : ∀ x value, value ∈ right x →
      Measure.smul (ENNReal.finite (columnTotal (back x) (joint x) value))
          (sectionLaw backward (encode x) value).val =
        weighted (space current).toMeasurable (back x value) fun point => joint x point value) :
    Core.Law.LawAnswer (invariantAt encode current) target :=
  Law.throughAt targetReads observeReads restoreReads
    (fun x => bind (prior (encode x)) (sectionLaw forward (encode x)))
    (fun _ => rfl)
    (fun x => by
      refine Subtype.ext ?_
      show ((prior (encode x)).val.bind (toKernel (sectionLaw forward (encode x)))).bind
          (toKernel (sectionLaw backward (encode x))) = (prior (encode x)).val
      rw [targets x, Measure.smul_bind, Measure.smul_bind,
        carries _ _ _ _ _ (same x) _ (rows x), carries_back _ _ _ _ _ (same x) _ (columns x)])

@[macro_inline] def neighbourhood
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    {observe restore : Code (current :: context) .prob current}
    {forward backward : Core.Law.LawFamily (environment (current :: context)) (space current)}
    (observeReads : Core.Answer.Sem (Core.Law.churchLawSubject (current :: context) .prob current)
      observe forward)
    (restoreReads : Core.Answer.Sem (Core.Law.churchLawSubject (current :: context) .prob current)
      restore backward)
    (states : X.Carrier → List (space current).Carrier)
    (near : X.Carrier → (space current).Carrier → List (space current).Carrier)
    (share : X.Carrier → (space current).Carrier → NNReal) (scale : X.Carrier → ENNReal)
    (symmetric : ∀ x, (pairsOut (states x) (near x)).Perm (pairsBack (states x) (near x)))
    (targets : ∀ x,
      (prior (encode x)).val =
        Measure.smul (scale x)
          (weighted (space current).toMeasurable (states x) fun value =>
            NNReal.additiveLaws.listSum ((near x value).map fun _ => share x value)))
    (uniform : ∀ x value, value ∈ states x → near x value ≠ [] →
      (sectionLaw forward (encode x) value).val =
        shares (space current).toMeasurable (near x value) fun _ => NNReal.one)
    (weighs : ∀ x value, value ∈ states x →
      NNReal.additiveLaws.listSum ((near x value).map (share x)) ≠ NNReal.zero →
      (sectionLaw backward (encode x) value).val =
        shares (space current).toMeasurable (near x value) (share x)) :
    Core.Law.LawAnswer (invariantAt encode current) target :=
  invariantPairs targetReads observeReads restoreReads states near states near
    (fun x value _ => share x value) scale symmetric targets
    (fun x value member => by
      by_cases empty : near x value = []
      · show Measure.smul (ENNReal.finite (NNReal.additiveLaws.listSum
            ((near x value).map fun _ => share x value))) _ =
          weighted (space current).toMeasurable (near x value) _
        rw [empty]
        exact Measure.zero_smul _
      · rw [uniform x value member empty]
        exact spread_uniform _ _)
    (fun x value member => spread_of_agrees _ _ _ (weighs x value member))

end RePPL.Inference.MCMC.Auxiliary.Neighbourhood
