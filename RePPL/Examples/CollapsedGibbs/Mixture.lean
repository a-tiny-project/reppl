import RePPL.Examples.CollapsedGibbs.Joint
import RePPL.Examples.CollapsedGibbs.Gaussian
import RePPL.Examples.CollapsedFilter.Mixture

set_option autoImplicit false

/-! # The scan under Appendix D's mixture

Appendix D's mixture is the urn, then the table of means as a memo block, then
the view of the seating and the occupied tables' means
(`CollapsedFilter.mixture_joint`). The law before the view is the joint law of
the urn and the table, which the joint scan keeps (`joint_scan_invariant`). So
at `θ = 1`, `d = 1/2`, while the horizon has a lane for every item, the
mixture's law is the view of a law the leave-one-out scan keeps, once the scan
redraws the table from the posteriors at its new keys (`mixture_scan`).
-/

namespace RePPL.Examples.CollapsedGibbs

open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Examples.PitmanYor
open RePPL.Examples.CollapsedFilter (urnUpTo interpret_eq_of view view_interpretable viewed_interpretable mixture_joint
  mixture_interpretable)
open Problib

variable {context : Ctx} {n : Nat} {priorVariance likelihoodVariance : Val context .positive}
  {observations : Fin (n + 1) → Val context .real}
  (priorI : Interpretable priorVariance) (likelihoodI : Interpretable likelihoodVariance)
  (observationsI : ∀ item, Interpretable (observations item))

theorem liftView_interpretable : Interpretable (Phrase.lift (Phrase.ret
    (view (n := n + 1) (context := context))) : Code _ .sfin (.product (.list .nat) (.list .real))) :=
  view_interpretable

/-- A bind's law, with the parts' interpretations named by any evidence. -/
theorem bind_split {first result : Ty} {source : Code context .sfin first}
    {body : Phrase (first :: context) (.code .sfin result)} (sourceI : Interpretable source)
    (bodyI : Interpretable body) (interpretable : Interpretable (Phrase.bind (left := .sfin) (right := .sfin) source body))
    (outer : (environment context).Carrier) :
    Laws.embed .sfin _ (interpret _ interpretable outer) =
      QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret source sourceI outer))
        (QuasiBorel.Hom.comp (Laws.embed .sfin _) (QuasiBorel.Hom.comp (interpret body bodyI)
          (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))) :=
  interpret_bind_embed (left := .sfin) (right := .sfin) source body interpretable outer

/-- The view of the seating and the occupied tables' means, as a kernel. -/
noncomputable def viewKernel (outer : (environment context).Carrier) :
    QuasiBorel.Hom (space (.product (Assignment (n + 1)) (.tensor [n + 1] .real)))
      (QuasiBorel.SFinite.object (space (.product (.list .nat) (.list .real)))) :=
  QuasiBorel.Hom.comp (Laws.embed .sfin _) (QuasiBorel.Hom.comp (interpret _ liftView_interpretable)
    (QuasiBorel.Space.pair (QuasiBorel.Hom.identity _) (QuasiBorel.Hom.constant _ _ outer)))

/-- The mixture's program after the urn, with the table of means as the
certificate's block. -/
theorem viewedI (horizon : Nat) : Interpretable (Phrase.bind (left := .sfin) (right := .sfin)
    ((gaussianCertificate priorI likelihoodI observationsI).block.joint (urnUpTo (PitmanYor.choose horizon) (n + 1)))
    (Phrase.lift (Phrase.ret (view (n := n + 1) (context := context))))) :=
  ⟨jointI _ horizon, liftView_interpretable⟩

include priorI likelihoodI observationsI in
/-- Appendix D's mixture is the view of the joint law of the urn and the table
of means, and the joint scan keeps that joint law, at `θ = 1`, `d = 1/2`, while
the horizon has a lane for every item. -/
@[trust_claim] theorem mixture_scan (horizon : Nat) (environment : Semantics.FirstOrderContext context)
    (raw : Env Semantics.base context) (capacity : n + 1 ≤ horizon)
    (massPure : Pure (gaussianCertificate priorI likelihoodI observationsI).mass) :
    Laws.embed .sfin _ (interpret (PitmanYor.mixture horizon priorVariance likelihoodVariance (List.ofFn observations))
        (mixture_interpretable horizon priorI likelihoodI observationsI) (ofAtomicEnvironmentHom environment raw)) =
        QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret
          ((gaussianCertificate priorI likelihoodI observationsI).block.joint
            (urnUpTo (PitmanYor.choose horizon) (n + 1))) (jointI _ horizon) (ofAtomicEnvironmentHom environment raw)))
          (viewKernel (ofAtomicEnvironmentHom environment raw)) ∧
      QuasiBorel.SFinite.bind (Laws.embed .sfin _ (interpret
          ((gaussianCertificate priorI likelihoodI observationsI).block.joint
            (urnUpTo (PitmanYor.choose horizon) (n + 1))) (jointI _ horizon) (ofAtomicEnvironmentHom environment raw)))
          (jointMove (gaussianCertificate priorI likelihoodI observationsI) (ofAtomicEnvironmentHom environment raw)
            (scan_interpretable _ environment massPure)) =
        Laws.embed .sfin _ (interpret ((gaussianCertificate priorI likelihoodI observationsI).block.joint
          (urnUpTo (PitmanYor.choose horizon) (n + 1))) (jointI _ horizon) (ofAtomicEnvironmentHom environment raw)) := by
  refine ⟨?_, joint_scan_invariant horizon _ environment massPure capacity raw _⟩
  have same := interpret_eq_of (first := CollapsedFilter.viewed horizon priorVariance likelihoodVariance observations)
    (second := Phrase.bind (left := .sfin) (right := .sfin)
      ((gaussianCertificate priorI likelihoodI observationsI).block.joint (urnUpTo (PitmanYor.choose horizon) (n + 1)))
      (Phrase.lift (Phrase.ret (view (n := n + 1) (context := context))))) rfl (viewed_interpretable horizon priorI likelihoodI observationsI) (viewedI priorI likelihoodI observationsI horizon)
  have split_at := bind_split (jointI (gaussianCertificate priorI likelihoodI observationsI) horizon)
    liftView_interpretable (viewedI priorI likelihoodI observationsI horizon) (ofAtomicEnvironmentHom environment raw)
  rw [mixture_joint horizon priorI likelihoodI observationsI, same, split_at]
  rfl

end RePPL.Examples.CollapsedGibbs
