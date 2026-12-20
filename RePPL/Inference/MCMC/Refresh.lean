module

public import RePPL.Api
public import RePPL.Inference.MCMC.Gibbs
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.MCMC.Invariant.Bind

@[expose] public section

set_option autoImplicit false

/-! # Refresh from an exact mass and a normalized sampler

The refresh step reads the block's mass beside the state: where it is zero the
step stays, and otherwise it draws from the normalized sampler, which is the
block rescaled to mass one. Its law section is the block's law refreshed
(`refresh_sectionLaw`), so the step is determined by the block's law
(`refresh_determined`) and leaves it invariant (`invariantRefresh`). All three
hold at any encoding and read the block, the mass and the sampler only by
their laws. -/

namespace RePPL.Inference.MCMC.Refresh

open Probability.Measure.Real (nonnegativeBorel)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.FirstOrder.Buildable Ch.Carrier.Space Exact.Plan Exact.Requests Exact.Encoded Probability.Measure Probability.Real Probability.Inference
open RePPL.Inference.Exact.Blocks.ExactBlock (Encoded.NormalizedAnswer Law.toKernel)

variable {context : Ctx}

def refreshCases {ty : Ty} (sampler : (context, ℝ≥0) ⊢ Prob ty) :
    Code (.real .nonneg :: ty :: context) .prob ty :=
  ch% current, total ⊢ do
    match toNonzero? (toReal total) with
    | none => return current
    | some _ => sampler total

def refreshCode {ty : Ty} (mass : context ⊢ ℝ≥0) (sampler : (context, ℝ≥0) ⊢ Prob ty) :
    Code (ty :: context) .prob ty :=
  ch% current ⊢ do
    let total ← pure mass
    refreshCases sampler current total

theorem massCase_pure {scope : Ctx} (le : Domain.nonneg ≤ Domain.all) :
    Pure (Phrase.classify .nonzero (Phrase.widen le (.var .head)) :
      Val (Ty.real .nonneg :: scope) (Ty.sum Ty.unit (Ty.real .nonzero))) := by
  first
    | rfl
    | (change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total])

section Law

open Ch.Meaning.Safe.Meaning (meaning bind_embed_everywhere sumCases_everywhere rename_at)
open Ch.Meaning.Space.Types (space)
open MCMC.Invariant.Law (invariantAt sectionLaw)

variable {X : Core.Law.QSpace.{0}}
  {encode : Probability.QuasiBorel.Hom X (Ch.Meaning.Space.Types.environment context)} {ty : Ty}

theorem refreshCases_safe {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerSafe : Meaning.Safe sampler Set.univ) :
    Meaning.Safe (refreshCases sampler) Set.univ :=
  Meaning.Safe.sumCases (Meaning.Safe.of_pure (massCase_pure _) _)
    (Meaning.Safe.safe_restrict _ (fun _ _ => trivial) (Meaning.Safe.ret (Meaning.Safe.var _)))
    (Meaning.Safe.safe_restrict _ (fun _ _ => trivial)
      (Meaning.Safe.rename _ _ samplerSafe))

theorem refreshCode_safe {mass : context ⊢ ℝ≥0} {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (massSafe : Meaning.Safe mass Set.univ) (samplerSafe : Meaning.Safe sampler Set.univ) :
    Meaning.Safe (refreshCode mass sampler) Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.ret (Meaning.Safe.rename _ _ massSafe))
    (refreshCases_safe samplerSafe)

/-- The refresh step at a state reads the mass beside it and runs its cases
there. -/
theorem refreshCode_apply {mass : context ⊢ ℝ≥0} {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (massSafe : Meaning.Safe mass Set.univ) (samplerSafe : Meaning.Safe sampler Set.univ)
    (safe : Meaning.Safe (refreshCode mass sampler) Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier)
    (point : (space ty).Carrier) :
    Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
        (meaning (refreshCode mass sampler) safe (point, input)) =
      Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
        (meaning (refreshCases sampler) (refreshCases_safe samplerSafe)
          (meaning mass massSafe input, point, input)) := by
  have weakSafe : Meaning.Safe (mass.weaken ty) Set.univ := Meaning.Safe.rename _ _ massSafe
  refine (bind_embed_everywhere _ _ safe (Meaning.Safe.ret weakSafe)
    (refreshCases_safe samplerSafe) (point, input)).trans ?_
  refine (congrArg (fun law => Probability.QuasiBorel.SFinite.bind law _)
    (MCMC.Invariant.Bind.ret_law weakSafe (Meaning.Safe.ret weakSafe) (point, input))).trans ?_
  refine (Probability.QuasiBorel.SFinite.pure_bind _ _).trans ?_
  have read : meaning (mass.weaken ty) weakSafe (point, input) = meaning mass massSafe input :=
    rename_at mass massSafe (Renaming.weaken ty) weakSafe (point, input) input fun _ => rfl
  show Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
      (meaning (refreshCases sampler) (refreshCases_safe samplerSafe)
        (meaning (mass.weaken ty) weakSafe (point, input), point, input)) = _
  rw [read]

theorem massCase_meaning {scope : Ctx} (le : Domain.nonneg ≤ Domain.all)
    (total : (space (.real .nonneg)).Carrier)
    (rest : (Ch.Meaning.Space.Types.environment scope).Carrier) :
    meaning (Phrase.classify .nonzero (Phrase.widen le (.var .head)) :
        Val (Ty.real .nonneg :: scope) (Ty.sum Ty.unit (Ty.real .nonzero)))
      (Meaning.Safe.of_pure (massCase_pure le) _) (total, rest) =
      base.classify .nonzero total.val := by
  have widenSafe : Meaning.Safe
      (Phrase.widen le (.var .head) : Val (Ty.real .nonneg :: scope) (Ty.real .all)) Set.univ :=
    Meaning.Safe.of_pure
      (by first
        | rfl
        | (change Phrase.admitted _ = true; simp [Phrase.admitted, Ty.total])) _
  rw [Ch.Meaning.Safe.Values.unary_apply _ _ _ widenSafe,
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Meaning.Safe.var _),
    Ch.Meaning.Safe.Values.var_apply]
  rfl

theorem refreshCases_zero {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerSafe : Meaning.Safe sampler Set.univ)
    (total : (space (.real .nonneg)).Carrier) (point : (space ty).Carrier)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) (zero : total = NNReal.zero) :
    Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
        (meaning (refreshCases sampler) (refreshCases_safe samplerSafe) (total, point, input)) =
      Probability.QuasiBorel.SFinite.pure (space ty) point := by
  have le : Domain.nonneg ≤ Domain.all := by decide
  have keptSafe : Meaning.Safe
      (Phrase.ret (.var (.tail (.tail .head))) :
        Code (.unit :: .real .nonneg :: ty :: context) .prob ty) Set.univ :=
    Meaning.Safe.ret (Meaning.Safe.var _)
  refine (congrArg (Ch.Meaning.Space.Monad.Laws.embed .prob (space ty))
    (sumCases_everywhere _ _ _ (refreshCases_safe samplerSafe)
      (Meaning.Safe.of_pure (massCase_pure le) _) keptSafe
      (Meaning.Safe.rename _ _ samplerSafe) (total, point, input))).trans ?_
  rw [Ch.Meaning.Space.Operations.sumCases_apply]
  have classified : base.classify .nonzero total.val = .inl () :=
    classify_of_not_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero))
      fun nonzero => nonzero (by rw [zero]; exact NNReal.toReal_zero)
  rw [massCase_meaning (scope := ty :: context) le total (point, input), classified]
  exact (MCMC.Invariant.Bind.ret_law (Meaning.Safe.var _) keptSafe _).trans
    (congrArg (Probability.QuasiBorel.SFinite.pure (space ty))
      (Ch.Meaning.Safe.Values.var_apply _ (Meaning.Safe.var _) _))

theorem refreshCases_nonzero {sampler : (context, ℝ≥0) ⊢ Prob ty}
    (samplerSafe : Meaning.Safe sampler Set.univ)
    (total : (space (.real .nonneg)).Carrier) (point : (space ty).Carrier)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) (nonzero : total ≠ NNReal.zero) :
    Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
        (meaning (refreshCases sampler) (refreshCases_safe samplerSafe) (total, point, input)) =
      Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
        (meaning sampler samplerSafe (total, input)) := by
  have le : Domain.nonneg ≤ Domain.all := by decide
  let drawScope : Renaming (.real .nonneg :: context)
      (.real .nonzero :: .real .nonneg :: ty :: context) :=
    Renaming.skip _ (Renaming.lift (Renaming.weaken ty))
  have drawnSafe := Meaning.Safe.rename sampler drawScope samplerSafe
  refine (congrArg (Ch.Meaning.Space.Monad.Laws.embed .prob (space ty))
    (sumCases_everywhere _ _ _ (refreshCases_safe samplerSafe)
      (Meaning.Safe.of_pure (massCase_pure le) _) (Meaning.Safe.ret (Meaning.Safe.var _)) drawnSafe
      (total, point, input))).trans ?_
  rw [Ch.Meaning.Space.Operations.sumCases_apply]
  obtain ⟨value, classified⟩ : ∃ value, base.classify .nonzero total.val = Sum.inr value :=
    ⟨_, classify_of_holds (holds := (· ≠ Probability.Real.Construction.Dedekind.zero))
      (NNReal.toReal_ne_zero nonzero)⟩
  rw [massCase_meaning (scope := ty :: context) le total (point, input), classified]
  show Ch.Meaning.Space.Monad.Laws.embed .prob (space ty)
      (meaning _ drawnSafe (value, total, point, input)) = _
  rw [rename_at _ samplerSafe drawScope drawnSafe (value, total, point, input) (total, input)
    fun boundVar => by cases boundVar <;> rfl]

open Classical in
/-- The refresh of a law at a point: the law rescaled to mass one where it is
normalizable, and otherwise the point's Dirac law. -/
noncomputable def refreshedLaw {S : Probability.QuasiBorel.Space.{0, 0}
      Probability.QuasiBorel.SFinite.realSource}
    (law : Probability.QuasiBorel.SFinite.Law S) (point : S.Carrier) :
    Probability.QuasiBorel.SFinite.Law S :=
  if Measure.IsNormalizable law.val then Probability.QuasiBorel.SFinite.rescale S law
  else Probability.QuasiBorel.SFinite.pure S point

/-- A step that stays where the target's mass is zero and otherwise draws
from the target rescaled to mass one leaves the target fixed. -/
theorem refresh_fixed {S : Probability.QuasiBorel.Space.{0, 0}
      Probability.QuasiBorel.SFinite.realSource}
    (law : Probability.QuasiBorel.SFinite.Law S) (total : NNReal)
    (mass : law.val Set.univ = ENNReal.finite total)
    (step : Probability.QuasiBorel.Hom S (Probability.QuasiBorel.SFinite.object S))
    (stays : total = NNReal.zero → ∀ point, step point = Probability.QuasiBorel.SFinite.pure S point)
    (draws : total ≠ NNReal.zero →
      ∀ point, step point = Probability.QuasiBorel.SFinite.rescale S law) :
    Probability.QuasiBorel.SFinite.bind law step = law := by
  by_cases zero : total = NNReal.zero
  · have unit : step = Probability.QuasiBorel.SFinite.unit S :=
      Probability.QuasiBorel.Hom.ext fun point => (stays zero point).trans rfl
    rw [unit]
    exact Probability.QuasiBorel.SFinite.bind_unit _
  · have ready : Measure.IsNormalizable law.val := Measure.IsNormalizable.of_finite_mass mass zero
    have constant : step = Probability.QuasiBorel.Hom.constant S
        (Probability.QuasiBorel.SFinite.object S) (Probability.QuasiBorel.SFinite.rescale S law) :=
      Probability.QuasiBorel.Hom.ext fun point => (draws zero point).trans rfl
    rw [constant, Probability.QuasiBorel.SFinite.bind_const]
    apply Probability.QuasiBorel.SFinite.Law.ext
    rw [Probability.QuasiBorel.SFinite.scale_val,
      Probability.QuasiBorel.SFinite.rescale_eq_normalize law ready]
    exact Measure.smul_normalize law.val ready

/-- The refresh step's law section at a point is the block's law there,
refreshed: rescaled to mass one where it is normalizable, and otherwise the
point's Dirac law. It holds at any encoding, from the mass and the normalized
sampler answers alone. -/
theorem refresh_sectionLaw {grade : Grade} {block : Code context grade ty}
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode block (fun _ => ENNReal.one))
    (sampler : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg)))
    (blockSafe : Meaning.Safe block Set.univ)
    (stepSafe : Meaning.Safe (refreshCode mass.exhibit.value sampler.exhibit) Set.univ)
    (x : X.Carrier) (point : (space ty).Carrier) :
    sectionLaw (Probability.QuasiBorel.Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .prob (space ty))
        (meaning (refreshCode mass.exhibit.value sampler.exhibit) stepSafe)) (encode x) point =
      refreshedLaw (Ch.Meaning.Space.Monad.Laws.embed grade (space ty)
        (meaning block blockSafe (encode x))) point := by
  obtain ⟨_, _, ⟨_, rfl⟩, massSatisfied, massRealizes⟩ := mass.holds
  obtain ⟨_, _, ⟨weakSafe, rfl⟩, samplerSatisfied, ⟨samplerSafe, rfl⟩⟩ := sampler.holds
  have massSafe := mass.exhibit.safe
  have normalized := (Exact.Normalized.Law.sat_normalizedAt_iff_normalize encode ty _ _).mp
    samplerSatisfied
  let input := encode x
  let total := meaning mass.exhibit.value massSafe input
  have totalMass : (Ch.Meaning.Space.Monad.Laws.embed grade (space ty)
      (meaning block blockSafe input)).val Set.univ = ENNReal.finite total := by
    have integral := (massSatisfied x).trans (massRealizes x).symm
    rw [lintegral_const, ENNReal.one_mul] at integral
    exact integral
  refine (refreshCode_apply massSafe samplerSafe stepSafe input point).trans ?_
  unfold refreshedLaw
  by_cases zero : total = NNReal.zero
  · rw [ite_eq_right fun defined => defined.nonzero (totalMass.trans (congrArg ENNReal.finite zero))]
    exact refreshCases_zero samplerSafe total point input zero
  · have ready : Measure.IsNormalizable
        (Ch.Meaning.Space.Monad.Laws.embed grade (space ty) (meaning block blockSafe input)).val :=
      Measure.IsNormalizable.of_finite_mass totalMass zero
    rw [ite_eq_left ready]
    refine (refreshCases_nonzero samplerSafe total point input zero).trans ?_
    have weakened : Ch.Meaning.Space.Monad.Laws.embed grade (space ty)
        (meaning (block.weaken (.real .nonneg)) weakSafe (total, input)) =
        Ch.Meaning.Space.Monad.Laws.embed grade (space ty) (meaning block blockSafe input) :=
      congrArg _ (rename_at block blockSafe (Renaming.weaken (.real .nonneg)) weakSafe
        (total, input) input fun _ => rfl)
    apply Probability.QuasiBorel.SFinite.Law.ext
    refine (normalized x total ?_ ?_).trans ?_
    · exact (congrArg (fun law => law.val Set.univ) weakened).trans totalMass
    · exact (congrArg (fun law => Measure.IsNormalizable law.val) weakened).mpr ready
    · rw [Probability.QuasiBorel.SFinite.rescale_eq_normalize _ ready]
      exact Measure.normalize_congr (congrArg _ weakened) _ _

/-- Exact conditional-refresh invariance rule (`InvariantSampler block`):
evaluates `block`'s exact total mass `z`, stays at the current state when
`z = 0`, and otherwise draws independently from `NormalizedSampler block` at
`z`, leaving `block`'s unnormalized law invariant at every encoded environment.

Produces two subrequest obligations: `Mass block` (`IntegralAnswer` of `1`)
and `NormalizedSampler block` (`normalizedAt`), operating directly at the law
level with no first-order carrier requirements.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule invariantRefresh` (for example on discrete blocks answered by
`enumeratedMassAt` and `enumeratedSamplerAt`). -/
@[api rules]
def invariantRefresh {grade : Grade} (block : Code context grade ty)
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode block (fun _ => ENNReal.one))
    (sampler : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg))) :
    Core.Law.LawAnswer (invariantAt encode ty) block where
  exhibit := refreshCode mass.exhibit.value sampler.exhibit
  holds := by
    obtain ⟨_, _, ⟨blockSafe, rfl⟩, massSatisfied, massRealizes⟩ := mass.holds
    obtain ⟨_, _, _, _, ⟨samplerSafe, _⟩⟩ := sampler.holds
    have massSafe := mass.exhibit.safe
    have stepSafe := refreshCode_safe massSafe samplerSafe
    refine ⟨_, _, Core.Law.lawDenotation _ blockSafe, fun x => ?_, ⟨stepSafe, rfl⟩⟩
    let law := Ch.Meaning.Space.Monad.Laws.embed grade (space ty) (meaning block blockSafe (encode x))
    let total := meaning mass.exhibit.value massSafe (encode x)
    have totalMass : law.val Set.univ = ENNReal.finite total := by
      have integral := (massSatisfied x).trans (massRealizes x).symm
      rw [lintegral_const, ENNReal.one_mul] at integral
      exact integral
    refine refresh_fixed _ total totalMass _ (fun zero point => ?_) (fun nonzero point => ?_)
    · refine (refresh_sectionLaw mass sampler blockSafe stepSafe x point).trans ?_
      unfold refreshedLaw
      exact ite_eq_right fun defined => defined.nonzero (totalMass.trans (congrArg ENNReal.finite zero))
    · refine (refresh_sectionLaw mass sampler blockSafe stepSafe x point).trans ?_
      unfold refreshedLaw
      exact ite_eq_left (Measure.IsNormalizable.of_finite_mass totalMass nonzero)

/-- The refresh step is determined by the block's law: two refresh steps,
for blocks with one law at two environments, have one law section there, at
any contexts, grades and encodings. -/
theorem refresh_determined {context' : Ctx} {X' : Core.Law.QSpace.{0}}
    {encode' : Probability.QuasiBorel.Hom X' (Ch.Meaning.Space.Types.environment context')}
    {grade grade' : Grade} {block : Code context grade ty} {block' : Code context' grade' ty}
    (mass : Exact.Law.Continuous.Law.IntegralAnswer encode block (fun _ => ENNReal.one))
    (sampler : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode ty)
      (block.weaken (.real .nonneg)))
    (mass' : Exact.Law.Continuous.Law.IntegralAnswer encode' block' (fun _ => ENNReal.one))
    (sampler' : Core.Law.LawAnswer (Exact.Normalized.Law.normalizedAt encode' ty)
      (block'.weaken (.real .nonneg)))
    (blockSafe : Meaning.Safe block Set.univ) (blockSafe' : Meaning.Safe block' Set.univ)
    (stepSafe : Meaning.Safe (refreshCode mass.exhibit.value sampler.exhibit) Set.univ)
    (stepSafe' : Meaning.Safe (refreshCode mass'.exhibit.value sampler'.exhibit) Set.univ)
    (x : X.Carrier) (x' : X'.Carrier)
    (same : Ch.Meaning.Space.Monad.Laws.embed grade (space ty) (meaning block blockSafe (encode x)) =
      Ch.Meaning.Space.Monad.Laws.embed grade' (space ty) (meaning block' blockSafe' (encode' x')))
    (point : (space ty).Carrier) :
    sectionLaw (Probability.QuasiBorel.Hom.comp (Ch.Meaning.Space.Monad.Laws.embed .prob (space ty))
        (meaning (refreshCode mass.exhibit.value sampler.exhibit) stepSafe)) (encode x) point =
      sectionLaw (Probability.QuasiBorel.Hom.comp
          (Ch.Meaning.Space.Monad.Laws.embed .prob (space ty))
          (meaning (refreshCode mass'.exhibit.value sampler'.exhibit) stepSafe')) (encode' x')
        point := by
  rw [refresh_sectionLaw mass sampler blockSafe stepSafe x point,
    refresh_sectionLaw mass' sampler' blockSafe' stepSafe' x' point, same]

end Law

end RePPL.Inference.MCMC.Refresh
