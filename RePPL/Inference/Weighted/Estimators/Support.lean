module
meta import Trust.Claim

public import RePPL.Inference.Exact.Enumerate.Threshold
public import RePPL.Ch.Meaning.Measurable.Condition
public import Probability.Measure.Integral.Density.AlmostEverywhere
public import Probability.Measure.Integral.Lebesgue.Zero
public import Probability.Measure.Additive.AbsoluteContinuity
public import Probability.QuasiBorel.SFinite.Weight
public import RePPL.Ch.Meaning.FirstOrder.Weight

@[expose] public section

set_option autoImplicit false

namespace Probability.Measure.Measure

open Probability.Real

universe u v

@[trust_claim] theorem AbsolutelyContinuous.bind {α : Type u} {β : Type v} {source : Space α}
    {target : Space β} {left right : Measure source} {first second : Kernel source target}
    (outer : AbsolutelyContinuous left right)
    (inner : ∀ point, AbsolutelyContinuous (first point) (second point)) :
    AbsolutelyContinuous (left.bind first) (right.bind second) := by
  intro region measurable null
  rw [bind_apply _ _ measurable] at null ⊢
  have vanished := ae_zero_of_lintegral_eq_zero (second.measurable measurable) null
  apply lintegral_eq_zero_of_ae_zero
  exact (outer.ae vanished).mono fun point zero => inner point measurable zero

@[trust_claim] theorem absolutelyContinuous_of_bool_atoms
    (target proposal : Measure (Space.discrete Bool))
    (charged : ∀ point, proposal (Set.singleton point) ≠ ENNReal.zero) :
    AbsolutelyContinuous target proposal := by
  intro region measurable null
  have empty : region = Set.empty := by
    apply Set.ext
    intro point
    refine ⟨fun member => ?_, fun absent => False.elim absent⟩
    have included : Set.Subset (Set.singleton point) region := fun other equal =>
      equal.symm ▸ member
    exact charged point (ENNReal.eq_zero_of_le_zero (null ▸ proposal.mono included))
  rw [empty, target.empty_apply]

end Probability.Measure.Measure

namespace RePPL.Inference.Weighted.Estimators.Support

open Ch Ch.Syntax.Core Ch.Syntax.Type.Domain Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space Ch.Meaning.Safe.FirstOrder Probability.Measure Probability.Real Probability.Discrete
open Exact.Enumerate.Threshold

@[trust_claim] theorem flip_atoms {context : Ctx} (environment : FirstOrderContext context)
    (threshold : RatIn .unitInterval) (input : Env base context) (point : Bool) :
    (thresholdMeaning environment threshold).kernel input (Set.singleton point) =
      (if point then Carrier.Threshold.thresholdValue threshold
      else Carrier.Threshold.thresholdComplement threshold).toENNReal := by
  rw [threshold_kernel]
  unfold Exact.RuntimeTable.measure
  rw [Measure.listSum_apply _ (show FirstOrder.bool.space.Measurable _ from trivial)]
  change ENNReal.add
    ((Measure.smul (ENNReal.finite (thresholdMass (Carrier.Threshold.thresholdComplement threshold)))
      (Measure.dirac FirstOrder.bool.space false)) (Set.singleton point))
    (ENNReal.add
      ((Measure.smul (ENNReal.finite (thresholdMass (Carrier.Threshold.thresholdValue threshold)))
        (Measure.dirac FirstOrder.bool.space true)) (Set.singleton point)) ENNReal.zero) = _
  rw [Measure.smul_apply_measurable _ _ (show FirstOrder.bool.space.Measurable _ from trivial),
    Measure.smul_apply_measurable _ _ (show FirstOrder.bool.space.Measurable _ from trivial)]
  change ENNReal.add
    (ENNReal.mul _ ((Measure.dirac FirstOrder.bool.space false) (Set.singleton point)))
    (ENNReal.add (ENNReal.mul _ ((Measure.dirac FirstOrder.bool.space true)
      (Set.singleton point))) ENNReal.zero) = _
  rw [Measure.dirac_apply _ _ (show FirstOrder.bool.space.Measurable _ from trivial),
    Measure.dirac_apply _ _ (show FirstOrder.bool.space.Measurable _ from trivial)]
  cases point with
  | false =>
      rw [ite_eq_left (show Set.singleton false false from rfl),
        ite_eq_right (show ¬Set.singleton false true from fun same => Bool.noConfusion same),
        ite_eq_right (by decide +kernel : ¬((false : Bool) = true)), ENNReal.mul_one,
        ENNReal.mul_zero, ENNReal.add_zero, ENNReal.add_zero]
      rfl
  | true =>
      rw [ite_eq_right (show ¬Set.singleton true false from fun same => Bool.noConfusion same),
        ite_eq_left (show Set.singleton true true from rfl),
        ite_eq_left (rfl : (true : Bool) = true), ENNReal.mul_zero, ENNReal.mul_one,
        ENNReal.add_zero, ENNReal.zero_add]
      rfl

@[trust_claim] theorem flip_support {context : Ctx} (environment : FirstOrderContext context)
    (target proposal : RatIn .unitInterval)
    (positive : Carrier.Threshold.thresholdValue proposal ≠ 0)
    (complement : Carrier.Threshold.thresholdComplement proposal ≠ 0) (input : Env base context) :
    Measure.AbsolutelyContinuous ((thresholdMeaning environment target).kernel input)
      ((thresholdMeaning environment proposal).kernel input) := by
  apply Measure.absolutelyContinuous_of_bool_atoms
  intro point
  rw [flip_atoms]
  cases point with
  | false => exact fun zero => complement ((NNRat.toENNReal_eq_zero_iff _).mp zero)
  | true => exact fun zero => positive ((NNRat.toENNReal_eq_zero_iff _).mp zero)

def Programs {context : Ctx} {targetGrade proposalGrade : Grade} {ty : Ty}
    (target : Code context targetGrade ty) (proposal : Code context proposalGrade ty) : Prop :=
  ∀ environment : FirstOrderContext context,
    ∀ result : FirstOrder ty,
      ∃ targetMeaning : FirstOrderInterpretation environment result target,
        ∃ proposalMeaning : FirstOrderInterpretation environment result proposal,
          ∀ input,
            Measure.AbsolutelyContinuous (targetMeaning.kernel input) (proposalMeaning.kernel input)

@[trust_claim] theorem Programs.same {context : Ctx} {grade : Grade} {ty : Ty}
    {program : Code context grade ty} (safe : Meaning.Safe program Set.univ) :
    Programs program program := by
  intro environment result
  exact ⟨⟨safe⟩, ⟨safe⟩, fun _ => Measure.AbsolutelyContinuous.refl _⟩

@[trust_claim] theorem Programs.flip {context : Ctx} (target proposal : RatIn .unitInterval)
    (positive : Carrier.Threshold.thresholdValue proposal ≠ 0)
    (complement : Carrier.Threshold.thresholdComplement proposal ≠ 0) :
    Programs (Code.flip (context := context) target) (Code.flip proposal) := by
  intro environment result
  cases result
  exact ⟨thresholdMeaning environment target, thresholdMeaning environment proposal,
    flip_support environment target proposal positive complement⟩

@[trust_claim] theorem Programs.bind {context : Ctx} {first ty : Ty}
    {targetLeft targetRight proposalLeft proposalRight : Grade}
    {targetSource : Code context targetLeft first}
    {proposalSource : Code context proposalLeft first}
    {targetBody : Code (first :: context) targetRight ty}
    {proposalBody : Code (first :: context) proposalRight ty} (bound : FirstOrder first)
    (source : Programs targetSource proposalSource) (body : Programs targetBody proposalBody) :
    Programs (.bind targetSource targetBody) (.bind proposalSource proposalBody) := by
  intro environment result
  obtain ⟨target, proposal, outer⟩ := source environment bound
  obtain ⟨targetNext, proposalNext, inner⟩ := body (.cons bound environment) result
  refine ⟨target.bind targetNext, proposal.bind proposalNext, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind (a := bound) target targetNext,
    FirstOrderInterpretation.kernel_bind (a := bound) proposal proposalNext]
  apply Measure.AbsolutelyContinuous.bind (outer input)
  intro point
  exact inner (point, input)

@[trust_claim] theorem Programs.sumCases {context : Ctx} {left right ty : Ty}
    {targetGrade proposalGrade : Grade} {scrutinee : Val context (.sum left right)}
    {targetFirst : Code (left :: context) targetGrade ty}
    {targetSecond : Code (right :: context) targetGrade ty}
    {proposalFirst : Code (left :: context) proposalGrade ty}
    {proposalSecond : Code (right :: context) proposalGrade ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) (pure : Core.Pure scrutinee)
    (first : Programs targetFirst proposalFirst) (second : Programs targetSecond proposalSecond) :
    Programs (.sumCases scrutinee targetFirst targetSecond)
      (.sumCases scrutinee proposalFirst proposalSecond) := by
  intro environment result
  obtain ⟨targetFirstMeaning, proposalFirstMeaning, firstSupport⟩ :=
    first (.cons leftType environment) result
  obtain ⟨targetSecondMeaning, proposalSecondMeaning, secondSupport⟩ :=
    second (.cons rightType environment) result
  let target := FirstOrderInterpretation.sumCases (e := environment) leftType rightType pure
    targetFirstMeaning targetSecondMeaning
  let proposal := FirstOrderInterpretation.sumCases (e := environment) leftType rightType pure
    proposalFirstMeaning proposalSecondMeaning
  refine ⟨target, proposal, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_sumCases_apply leftType rightType target targetFirstMeaning
      targetSecondMeaning pure,
    FirstOrderInterpretation.kernel_sumCases_apply leftType rightType proposal proposalFirstMeaning
      proposalSecondMeaning pure]
  cases scrutinee.eval base pure input with
  | inl value => exact firstSupport (value, input)
  | inr value => exact secondSupport (value, input)

@[trust_claim] theorem Programs.lift {context : Ctx} {ty : Ty}
    {target proposal : Code context .prob ty} (support : Programs target proposal) :
    Programs (.lift target) proposal := by
  intro environment result
  obtain ⟨targetMeaning, proposalMeaning, continuous⟩ := support environment result
  refine ⟨targetMeaning.lift, proposalMeaning, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_lift_apply]
  exact continuous input

@[trust_claim] theorem Programs.condition {context : Ctx} {ty : Ty}
    {source proposal : Code context .prob ty} {likelihood : Val (ty :: context) (.real .nonneg)}
    (support : Programs source proposal) (pure : Core.Pure likelihood) :
    Programs (Code.condition source likelihood) proposal := by
  intro environment result
  obtain ⟨sourceMeaning, proposalMeaning, continuous⟩ := support environment result
  let scored : FirstOrderInterpretation (.cons result environment) .unit (.score likelihood) :=
    ⟨Meaning.Safe.score (Meaning.Safe.of_pure pure _)⟩
  let body : FirstOrderInterpretation (.cons result environment) result
      (.bind (.score likelihood) (.ret (.var (.tail .head)))) :=
    scored.bind (FirstOrderInterpretation.ret result.total)
  let conditioned :
      FirstOrderInterpretation environment result (Code.condition source likelihood) :=
    sourceMeaning.bind body
  refine ⟨conditioned, proposalMeaning, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_condition_apply conditioned sourceMeaning body pure]
  refine Measure.AbsolutelyContinuous.trans (middle := sourceMeaning.kernel input) ?_
    (continuous input)
  exact Measure.absolutelyContinuous_withDensity _ _

@[trust_claim] theorem Programs.read {context : Ctx} {targetGrade proposalGrade : Grade} {ty : Ty}
    {target : Code context targetGrade ty} {proposal : Code context proposalGrade ty}
    (support : Programs target proposal) (environment : FirstOrderContext context)
    (result : FirstOrder ty) (targetMeaning : FirstOrderInterpretation environment result target)
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (input : Env base context) :
    Measure.AbsolutelyContinuous (targetMeaning.kernel input) (proposalMeaning.kernel input) := by
  obtain ⟨_, _, continuous⟩ := support environment result
  exact continuous input

section LawQBS

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Safe Ch.Meaning.Safe.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad

/-- Absolute continuity of `target` with respect to `proposal` at every QBS
environment, with no `FirstOrder` premise on `context` or `ty`. -/
def ProgramsAt {context : Ctx} {targetGrade proposalGrade : Grade} {ty : Ty}
    (target : Code context targetGrade ty) (proposal : Code context proposalGrade ty) : Prop :=
  ∃ (targetSafe : Safe target Measure.Set.univ) (proposalSafe : Safe proposal Measure.Set.univ),
    ∀ input : (environment context).Carrier,
      Measure.AbsolutelyContinuous
        (Laws.embed targetGrade (space ty) (meaning target targetSafe input)).val
        (Laws.embed proposalGrade (space ty) (meaning proposal proposalSafe input)).val

@[trust_claim] theorem ProgramsAt.read {context : Ctx} {targetGrade proposalGrade : Grade} {ty : Ty}
    {target : Code context targetGrade ty} {proposal : Code context proposalGrade ty}
    (support : ProgramsAt target proposal)
    (targetSafe : Safe target Measure.Set.univ)
    (proposalSafe : Safe proposal Measure.Set.univ)
    (input : (environment context).Carrier) :
    Measure.AbsolutelyContinuous
      (Laws.embed targetGrade (space ty) (meaning target targetSafe input)).val
      (Laws.embed proposalGrade (space ty) (meaning proposal proposalSafe input)).val := by
  obtain ⟨_, _, continuous⟩ := support
  exact continuous input

@[trust_claim] theorem ProgramsAt.same {context : Ctx} {grade : Grade} {ty : Ty}
    {program : Code context grade ty} (safe : Safe program Measure.Set.univ) :
    ProgramsAt program program :=
  ⟨safe, safe, fun _ => Measure.AbsolutelyContinuous.refl _⟩

@[trust_claim] theorem ProgramsAt.lift {context : Ctx} {ty : Ty}
    {target proposal : Code context .prob ty} (support : ProgramsAt target proposal) :
    ProgramsAt (.lift target) proposal := by
  obtain ⟨targetSafe, proposalSafe, continuous⟩ := support
  refine ⟨Safe.lift targetSafe, proposalSafe, fun input => ?_⟩
  have hLift : meaning (.lift target) (Safe.lift targetSafe) input =
      SFinite.ofProbability (meaning target targetSafe input) :=
    (meaningOn_eq_meaning (.lift target) (Safe.lift targetSafe) (Safe.lift targetSafe)
        ⟨input, trivial⟩).symm.trans
      ((Safe.lift_apply target (Safe.lift targetSafe) ⟨input, trivial⟩).trans
        (congrArg SFinite.ofProbability
          (meaningOn_eq_meaning target targetSafe targetSafe ⟨input, trivial⟩)))
  change (meaning (.lift target) (Safe.lift targetSafe) input).val.AbsolutelyContinuous _
  rw [hLift]
  exact continuous input

@[trust_claim] theorem ProgramsAt.bind {context : Ctx} {first ty : Ty}
    {targetLeft targetRight proposalLeft proposalRight : Grade}
    {targetSource : Code context targetLeft first}
    {proposalSource : Code context proposalLeft first}
    {targetBody : Code (first :: context) targetRight ty}
    {proposalBody : Code (first :: context) proposalRight ty}
    (source : ProgramsAt targetSource proposalSource)
    (body : ProgramsAt targetBody proposalBody) :
    ProgramsAt (.bind targetSource targetBody) (.bind proposalSource proposalBody) := by
  obtain ⟨targetSourceSafe, proposalSourceSafe, outer⟩ := source
  obtain ⟨targetBodySafe, proposalBodySafe, inner⟩ := body
  refine ⟨Safe.bind targetSourceSafe targetBodySafe,
    Safe.bind proposalSourceSafe proposalBodySafe, fun input => ?_⟩
  rw [bind_embed_everywhere targetSource targetBody _ targetSourceSafe targetBodySafe input,
    bind_embed_everywhere proposalSource proposalBody _ proposalSourceSafe proposalBodySafe input,
    SFinite.bind_val, SFinite.bind_val]
  exact Measure.AbsolutelyContinuous.bind (outer input) fun point => inner (point, input)

@[trust_claim] theorem ProgramsAt.sumCases {context : Ctx} {left right ty : Ty}
    {targetGrade proposalGrade : Grade} {scrutinee : Val context (.sum left right)}
    {targetFirst : Code (left :: context) targetGrade ty}
    {targetSecond : Code (right :: context) targetGrade ty}
    {proposalFirst : Code (left :: context) proposalGrade ty}
    {proposalSecond : Code (right :: context) proposalGrade ty}
    (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (first : ProgramsAt targetFirst proposalFirst)
    (second : ProgramsAt targetSecond proposalSecond) :
    ProgramsAt (.sumCases scrutinee targetFirst targetSecond)
      (.sumCases scrutinee proposalFirst proposalSecond) := by
  obtain ⟨targetFirstSafe, proposalFirstSafe, firstSupport⟩ := first
  obtain ⟨targetSecondSafe, proposalSecondSafe, secondSupport⟩ := second
  let targetSafe : Safe (.sumCases scrutinee targetFirst targetSecond) Measure.Set.univ :=
    Safe.sumCases scrutineeSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) targetFirstSafe)
      (Safe.safe_restrict _ (fun _ _ => trivial) targetSecondSafe)
  let proposalSafe : Safe (.sumCases scrutinee proposalFirst proposalSecond) Measure.Set.univ :=
    Safe.sumCases scrutineeSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) proposalFirstSafe)
      (Safe.safe_restrict _ (fun _ _ => trivial) proposalSecondSafe)
  refine ⟨targetSafe, proposalSafe, fun input => ?_⟩
  rw [sumCases_everywhere scrutinee targetFirst targetSecond targetSafe scrutineeSafe
      targetFirstSafe targetSecondSafe input,
    sumCases_everywhere scrutinee proposalFirst proposalSecond proposalSafe scrutineeSafe
      proposalFirstSafe proposalSecondSafe input,
    Ch.Meaning.Space.Operations.sumCases_apply,
    Ch.Meaning.Space.Operations.sumCases_apply]
  cases meaning scrutinee scrutineeSafe input with
  | inl value => exact firstSupport (value, input)
  | inr value => exact secondSupport (value, input)

@[trust_claim] theorem ProgramsAt.condition {context : Ctx} {ty : Ty}
    {source proposal : Code context .prob ty} {likelihood : Val (ty :: context) (.real .nonneg)}
    (support : ProgramsAt source proposal)
    (likelihoodSafe : Safe likelihood Measure.Set.univ) :
    ProgramsAt (Code.condition source likelihood) proposal := by
  obtain ⟨sourceSafe, proposalSafe, continuous⟩ := support
  let scoredSafe : Safe (.score likelihood) Measure.Set.univ := Safe.score likelihoodSafe
  let retVal : Val (.unit :: ty :: context) ty := .var (.tail .head)
  let bodySafe : Safe (.bind (.score likelihood) (.ret retVal)) Measure.Set.univ :=
    Safe.bind scoredSafe (Safe.ret (Safe.var (.tail .head)))
  let condSafe : Safe (Code.condition source likelihood) Measure.Set.univ :=
    Safe.bind sourceSafe bodySafe
  refine ⟨condSafe, proposalSafe, fun input => ?_⟩
  let weightHom : Hom (space ty) SFinite.weightSpace :=
    Hom.comp finiteWeight
      (Hom.comp (meaning likelihood likelihoodSafe)
        (QuasiBorel.Space.pair (Hom.identity (space ty))
          (Hom.constant (space ty) (environment context) input)))
  have hCond : Laws.embed .sfin (space ty) (meaning (Code.condition source likelihood) condSafe input) =
      SFinite.weight weightHom
        (Laws.embed .prob (space ty) (meaning source sourceSafe input)) := by
    change Laws.embed (Grade.prob.join (Grade.sfin.join Grade.prob)) (space ty)
        (meaning (.bind source (.bind (.score likelihood) (.ret retVal))) condSafe input) = _
    erw [bind_embed_everywhere source _ condSafe sourceSafe bodySafe input, SFinite.weight_apply]
    refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
    change Laws.embed (Grade.sfin.join Grade.prob) (space ty)
        (meaning (.bind (.score likelihood) (.ret retVal)) bodySafe (value, input)) =
      SFinite.weightedPoint (space ty) (ENNReal.finite (meaning likelihood likelihoodSafe (value, input)), value)
    erw [bind_embed_everywhere (.score likelihood) (.ret retVal) bodySafe scoredSafe
        (Safe.ret (Safe.var (.tail .head))) (value, input)]
    rw [Safe.Rules.score_apply _ scoredSafe likelihoodSafe (value, input),
      Ch.Meaning.Space.Primitive.scoreValue_apply]
    erw [SFinite.bind_map, SFinite.score_bind]
    change SFinite.scale (space ty) (ENNReal.finite (meaning likelihood likelihoodSafe (value, input)),
        Laws.embed .prob (space ty) (meaning (.ret retVal) (Safe.ret (Safe.var (.tail .head))) ((), value, input))) = _
    rw [Safe.Rules.ret_everywhere_of retVal (Safe.ret (Safe.var (.tail .head))) (Safe.var (.tail .head)) ((), value, input),
      Safe.Values.var_apply (context := .unit :: ty :: context) (.tail .head)
        (Safe.var (.tail .head)) ((), value, input),
      Ch.Meaning.Space.Laws.embed_unit]
    rfl
  rw [hCond, SFinite.weight_val]
  intro region hMeas hNull
  exact Measure.absolutelyContinuous_withDensity _ _ hMeas (continuous input hMeas hNull)

@[trust_claim] theorem ProgramsAt.toFirstOrder {context : Ctx}
    {targetGrade proposalGrade : Grade} {ty : Ty}
    {target : Code context targetGrade ty} {proposal : Code context proposalGrade ty}
    (support : ProgramsAt target proposal) : Programs target proposal := by
  obtain ⟨targetSafe, proposalSafe, continuous⟩ := support
  intro env result
  refine ⟨⟨targetSafe⟩, ⟨proposalSafe⟩, fun input => ?_⟩
  rw [FirstOrderInterpretation.kernel_apply, FirstOrderInterpretation.kernel_apply,
    Ch.Meaning.FirstOrder.Values.lawMeasure_eq, Ch.Meaning.FirstOrder.Values.lawMeasure_eq]
  intro region hMeas hNull
  erw [Measure.map_apply _ _ _ hMeas] at hNull ⊢
  exact continuous (Ch.Meaning.FirstOrder.Values.ofAtomicEnvironmentHom env input)
    (Ch.Meaning.FirstOrder.Values.toAtomic_measurable result hMeas) hNull

end LawQBS

end RePPL.Inference.Weighted.Estimators.Support
