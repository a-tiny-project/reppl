module
meta import Trust.Claim

public import Examples.Studies.CollapsedFilter.Support.Block
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.MCMC.Invariant.Kernel
public import RePPL.Inference.MCMC.Sequence
public import Examples.Studies.CollapsedGibbs.Joint
public import RePPL.Inference.MCMC.Request

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.CollapsedGibbs.Template

open RePPL

open Probability Probability.QuasiBorel Probability.Measure Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.FirstOrder.Values RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning Examples.Studies.CollapsedFilter.Support RePPL.Ch.Meaning.Space.Types RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting
open Examples.Studies.CollapsedGibbs.Likelihood (KeyCertificate)
open Examples.Studies.CollapsedGibbs.Target (partitions)
open Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context (n + 1) result}
  (ready : MemoBlock.Ready b)
  (mass : Inference.Exact.Law.Continuous.Law.IntegralAnswer (Hom.identity _) b.localScored fun _ =>
    Real.ENNReal.one)
  (posterior : Inference.Core.Answer
    (Inference.Core.Law.churchLawSubject (.nat :: Assignment (n + 1) :: context) .sfin result)
    (Examples.Studies.CollapsedFilter.Support.posteriorRequest (.nat :: Assignment (n + 1) :: context) result)
    b.localScored)

noncomputable def certificate (ignores : MemoBlock.ScoresIgnore b ready)
    (bodyIgnores : MemoBlock.BodyIgnoresKey b ready) : KeyCertificate context (n + 1) result where
  block := b
  ready := ready
  ignores := ignores
  bodyIgnores := bodyIgnores
  mass := mass.exhibit.value
  massS := mass.exhibit.safe
  posterior := posterior.exhibit
  posteriorS := by obtain ⟨safe, _⟩ := posterior.realization; exact safe
  scored := fun input => by
    obtain ⟨_, realized⟩ := posterior.realization
    have satisfied := posterior.satisfaction input
    rw [posterior.target_of (Inference.Core.Law.lawDenotation _ (MemoBlock.localScored_safe ready)),
      realized] at satisfied
    exact satisfied.trans (congrArg (fun weight => SFinite.scale _ (weight, _))
      (mass.mass (MemoBlock.localScored_safe ready) input).symm)

variable {α : Type} {source : Space α} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}

/-- One site of the scan as an invariant sampler for the collapsed target. -/
@[macro_inline, trust_claim] def collapsedSite {grade : Grade}
    {target : Code context grade (.list .nat)} (ignores : MemoBlock.ScoresIgnore b ready)
    (bodyIgnores : MemoBlock.BodyIgnoresKey b ready) (θ d : Rat)
    (regime : 0 ≤ selection.ofRat d ∧
      selection.ofRat d < 1 ∧
      -selection.ofRat d < selection.ofRat θ)
    (targetI : Safe target Set.univ)
    (commutes : ∀ parameter,
      familyView source environment (.list .nat) encode measurable
          (Hom.comp (Laws.embed grade (space (.list .nat))) (meaning target targetI)) parameter =
        (Target.target (certificate ready mass posterior ignores bodyIgnores)
            (ofAtomicEnvironmentHom environment (encode parameter)) (selection.ofRat θ)
            (selection.ofRat d)).map
          Church.listOf Church.listOf_measurable)
    (item : Fin (n + 1)) :
    Inference.MCMC.Request.Encoded.InvariantAnswer source environment target
      (Inference.Exact.Encoded.Encoding.ofPair encode measurable) where
  exhibit := Church.site n item θ d mass.exhibit.value
  holds := by
    refine (Inference.MCMC.Invariant.Kernel.toLaw (e := environment) (o := .list .nat)
      (encode := encode) (measurable := measurable) ⟨_, ?_⟩).holds
    have reading := Church.siteReading environment n item θ d mass.exhibit.value
      mass.exhibit.executable
    refine ⟨_, fun parameter => sectionAt reading.kernel (encode parameter),
      Inference.Core.Law.lawDenotation target targetI, ⟨?_, ?_⟩, reading, fun _ => rfl⟩
    · intro parameter point
      rw [sectionAt_apply]
      exact reading.kernel_isProbability _
    · intro parameter
      change KernelInvariant (familyView source environment (.list .nat) encode measurable
        (Hom.comp (Laws.embed grade (space (.list .nat))) (meaning target targetI)) parameter)
        (sectionAt reading.kernel (encode parameter))
      rw [commutes parameter]
      exact Joint.site_invariant_listed (certificate ready mass posterior ignores bodyIgnores)
        environment mass.exhibit.executable regime (encode parameter) item _

/-- The scan: the cycle of the sites' answers, in item order. -/
@[macro_inline, trust_claim] def collapsedGibbs {grade : Grade}
    {target : Code context grade (.list .nat)} (ignores : MemoBlock.ScoresIgnore b ready)
    (bodyIgnores : MemoBlock.BodyIgnoresKey b ready) (θ d : Rat)
    (regime : 0 ≤ selection.ofRat d ∧
      selection.ofRat d < 1 ∧
      -selection.ofRat d < selection.ofRat θ)
    (targetI : Safe target Set.univ)
    (commutes : ∀ parameter,
      familyView source environment (.list .nat) encode measurable
          (Hom.comp (Laws.embed grade (space (.list .nat))) (meaning target targetI)) parameter =
        (Target.target (certificate ready mass posterior ignores bodyIgnores)
            (ofAtomicEnvironmentHom environment (encode parameter)) (selection.ofRat θ)
            (selection.ofRat d)).map
          Church.listOf Church.listOf_measurable) :
    Inference.MCMC.Request.Encoded.InvariantAnswer source environment target
      (Inference.Exact.Encoded.Encoding.ofPair encode measurable) :=
  Inference.MCMC.Sequence.invariantCycle
    (collapsedSite ready mass posterior ignores bodyIgnores θ d regime targetI commutes 0)
    ((List.finRange n).map fun item =>
      collapsedSite ready mass posterior ignores bodyIgnores θ d regime targetI commutes item.succ)

end Examples.Studies.CollapsedGibbs.Template
