import RePPL.Ag.Memo.Collapse
import RePPL.Ag.Templates.Requests
import RePPL.Examples.CollapsedGibbs.Joint

/-! A finite scored memo block whose labels are a Pitman–Yor partition answers
an invariance request on label lists with Neal's Algorithm 3: the leave-one-out
collapsed Gibbs scan, as Church code (`collapsedGibbs`).

The block's holes are the answers `memCollapse` takes: a mass and a posterior
whose product is each key's scored law. With the block's readiness and its two
ignore facts they make the key certificate the collapsed posterior is built from
(`certificate`). The premise is that the target program's law, read at each
parameter, is that posterior over the canonical partitions at rational `θ` and
`d` in the infinite-block regime. The exhibit is the scan over every item in
order (`Church.scanCode`), and its section at each parameter keeps the target
(`Church.scan_invariant`).

At Appendix D's `θ = 1`, `d = 1/2` the premise is a theorem, not a hypothesis.
The collapsed seating, the urn reweighted by the masses at its distinct keys,
is a program whose law is the posterior while the horizon has a lane for every
item (`collapsedSeating_law`). The program states the certificate and the
horizon, so `appendixGibbs` closes its goal from the goal alone and `derive`
applies it.

The claim is semantic: the exhibit's interpretation is the kernel that keeps the
posterior. No native run of the exhibit is claimed here.
-/

set_option autoImplicit false

namespace RePPL.Ag.Templates

open Problib Problib.QuasiBorel Problib.Measure Problib.Inference
open RePPL.Ch RePPL.Ch.HigherOrder RePPL.Ch.Semantics RePPL.Ag.Continuous
open RePPL.Examples.CollapsedGibbs (KeyCertificate partitions collapsedSeating collapsedSeating_interpretable)
open Problib.Real.Construction.Dedekind
open scoped Problib.Real.Grind

variable {context : Ctx} {n : Nat} {result : Ty} {b : MemoBlock context (n + 1) result}
  (ready : b.Ready)
  (mass : Continuous.Law.IntegralAnswer (Hom.identity _) b.localScored fun _ => Real.ENNReal.one)
  (posterior : Answer (churchLawSubject (.nat :: Assignment (n + 1) :: context) .sfin result)
    (posteriorRequest (.nat :: Assignment (n + 1) :: context) result) b.localScored)

/-- The key certificate the delivered mass and posterior make with the block's
readiness and ignore facts. -/
noncomputable def certificate (ignores : b.ScoresIgnore ready) (bodyIgnores : b.BodyIgnoresKey ready) :
    KeyCertificate context (n + 1) result where
  block := b
  ready := ready
  ignores := ignores
  bodyIgnores := bodyIgnores
  mass := mass.exhibit.value
  massI := Interpretable.of_pure mass.exhibit.executable
  posterior := posterior.exhibit
  posteriorI := by obtain ⟨interpretable, _⟩ := posterior.realization; exact interpretable
  scored := fun input => by
    obtain ⟨_, realized⟩ := posterior.realization
    have satisfied := posterior.satisfaction input
    rw [posterior.target_of (lawDenotation _ (MemoBlock.localScored_interpretable ready)), realized] at satisfied
    exact satisfied.trans (congrArg (fun weight => SFinite.scale _ (weight, _))
      (mass.mass (MemoBlock.localScored_interpretable ready) input).symm)

variable {α : Type} {source : Space α} {environment : FirstOrderContext context}
  {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}

/-- Neal's Algorithm 3 for a Pitman–Yor partition's collapsed posterior: the
leave-one-out scan over every item keeps the target, whose law at each
parameter is the posterior the block's mass and posterior collapse to. -/
@[macro_inline, trust_claim] def collapsedGibbs {grade : Grade} {target : Code context grade (.list .nat)}
    (ignores : b.ScoresIgnore ready) (bodyIgnores : b.BodyIgnoresKey ready) (θ d : Rat)
    (regime : 0 ≤ selection.ofRat d ∧ selection.ofRat d < 1 ∧ -selection.ofRat d < selection.ofRat θ)
    (targetI : Interpretable target)
    (commutes : ∀ parameter, familyView source environment (.list .nat) encode measurable
        (Hom.comp (Laws.embed grade (space (.list .nat))) (interpret target targetI)) parameter =
      Examples.CollapsedGibbs.target (certificate ready mass posterior ignores bodyIgnores)
        (ofAtomicEnvironmentHom environment (encode parameter)) (selection.ofRat θ) (selection.ofRat d)) :
    ChurchInvariantAnswer source environment (.list .nat) encode measurable target where
  exhibit := Examples.CollapsedGibbs.Church.scanCode n θ d mass.exhibit.value (List.finRange (n + 1))
  ledger := mass.ledger.append posterior.ledger
  holds := by
    let reading := Examples.CollapsedGibbs.Church.scanReading environment n θ d mass.exhibit.value
      mass.exhibit.executable (List.finRange (n + 1))
    refine ⟨_, fun parameter => sectionAt ⟦reading⟧ (encode parameter), lawDenotation target targetI,
      ⟨?_, ?_⟩, reading, fun _ => rfl⟩
    · intro parameter point
      rw [sectionAt_apply]
      exact reading.probability _
    · intro parameter
      change KernelInvariant (familyView source environment (.list .nat) encode measurable
        (Hom.comp (Laws.embed grade (space (.list .nat))) (interpret target targetI)) parameter)
        (sectionAt ⟦reading⟧ (encode parameter))
      rw [commutes parameter]
      exact Examples.CollapsedGibbs.Church.scan_invariant environment n θ d
        (certificate ready mass posterior ignores bodyIgnores) mass.exhibit.executable regime
        (encode parameter) (List.finRange (n + 1))

/-- The collapsed seating read at each parameter is the posterior at `θ = 1`,
`d = 1/2`, while the horizon has a lane for every item. -/
theorem appendix_view {horizon : Nat} (c : KeyCertificate context (n + 1) result) (capacity : n + 1 ≤ horizon)
    (parameter : α) :
    familyView source environment (.list .nat) encode measurable
        (Hom.comp (Laws.embed .sfin (space (.list .nat)))
          (interpret (collapsedSeating horizon c) (collapsedSeating_interpretable horizon c))) parameter =
      Examples.CollapsedGibbs.target c (ofAtomicEnvironmentHom environment (encode parameter))
        (selection.ofRat 1) (selection.ofRat (1 / 2)) := by
  change firstOrderKernel environment (.list .nat) _ (encode parameter) = _
  rw [firstOrderKernel_apply, Hom.comp_apply, lawMeasure_embed, Examples.CollapsedGibbs.appendix_one,
    Examples.CollapsedGibbs.appendix_half]
  exact Examples.CollapsedGibbs.collapsedSeating_law horizon c capacity _

/-- Neal's Algorithm 3 for Appendix D's collapsed posterior at `θ = 1`,
`d = 1/2`: the leave-one-out scan over every item keeps the collapsed seating,
while the horizon has a lane for every item. The goal states the certificate
and the horizon, so `@[template]` registers it. -/
@[template, macro_inline, trust_claim] def appendixGibbs {horizon : Nat} {c : KeyCertificate context (n + 1) result}
    (massPure : Pure c.mass := by rfl) (capacity : n + 1 ≤ horizon := by decide) :
    ChurchInvariantAnswer source environment (.list .nat) encode measurable (collapsedSeating horizon c) where
  exhibit := Examples.CollapsedGibbs.Church.scanCode n 1 (1 / 2) c.mass (List.finRange (n + 1))
  ledger := .nil
  holds := by
    let reading := Examples.CollapsedGibbs.Church.scanReading environment n 1 (1 / 2) c.mass massPure
      (List.finRange (n + 1))
    refine ⟨_, fun parameter => sectionAt ⟦reading⟧ (encode parameter),
      lawDenotation _ (collapsedSeating_interpretable horizon c), ⟨?_, ?_⟩, reading, fun _ => rfl⟩
    · intro parameter point
      rw [sectionAt_apply]
      exact reading.probability _
    · intro parameter
      change KernelInvariant (familyView source environment (.list .nat) encode measurable
        (Hom.comp (Laws.embed .sfin (space (.list .nat)))
          (interpret _ (collapsedSeating_interpretable horizon c))) parameter)
        (sectionAt ⟦reading⟧ (encode parameter))
      rw [appendix_view c capacity parameter]
      exact Examples.CollapsedGibbs.Church.scan_invariant environment n 1 (1 / 2) c massPure
        Examples.CollapsedGibbs.appendix_regime (encode parameter) (List.finRange (n + 1))

end RePPL.Ag.Templates
