module
public import RePPL.Api
public meta import RePPL.Inference.Core.Tactic.SiteFold
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Syntax.Core

public import RePPL.Inference.SMC
public import RePPL.Inference.SMC.Particle.Lanes
import RePPL.Inference.Core.RequestMetadata
public import RePPL.Inference.MCMC.Gibbs
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.MCMC.Invariant.Kernel
public import RePPL.Inference.SMC.Invariant.ParticleGibbs
public import RePPL.Inference.SMC.Population.Conditional.Resample.Move
public import RePPL.Inference.SMC.Population.Conditional.Seed
public import RePPL.Inference.SMC.Population.Conditional.Steps
public import Probability.Inference.ParticleMCMC.Gibbs
public import Probability.Measure.Kernel.Product.Transport
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! # Conditional SMC and particle Gibbs over target programs

Particle Gibbs keeps one lane of a population fixed: conditional SMC draws a
population around a retained value, and the step reads a lane back. A
conditional population for a target is a program from a value to a marked
population whose law there disintegrates the marked law of a forward
population program along the marked value
(`Requests.Population.Conditional.conditionalAt`), and a conditional move
carries one to the next (`Requests.Population.Conditional.conditionalMoveAt`).
Those requests and their rules are stated at the law, at any encoding.

Here they are read at a first-order encoding (`Encoded.ChurchConditionalAnswer`,
`Encoded.ConditionalMoveAnswer`), and the templates re-encode the rules:
`csmc` applies composed moves to a seed, the seed replicates importance draws
(`conditionalImportance`, `Seed.seedAt`), and the moves resample
(`conditionalResample`) and extend the retained path by a proposal weighed by
the step's density (`conditionalExtendPath`, `proposeMove`). A first-order
density answer discharges the moves' law premises (`density_reweights`).

`particleGibbs` turns a conditional population for a model into a kernel that
keeps the model (`Requests.Invariant.ParticleGibbs.gibbsAt`). `extendPath` is
the unconditional path extension `smc` pairs with `conditionalExtendPath`.
`Lanes.conditionalLaw_read` reads a conditional population on `Fin` lanes, as
Probability's particle Gibbs theorems state it. -/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Particle.Gibbs

open RePPL.Inference.SMC.Particle.Lanes

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference Probability.Analysis
open Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded RePPL.Inference.Exact.Forms.MonteCarlo
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Lanes Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space.ValueMeasurable Ch.Carrier.Kernel Ch.Meaning.Space Ch.Carrier.Space Ch.Meaning.Measurable.Substitution
open RePPL.Ch.Syntax.Type.Domain hiding positive

/-! ### Conditional answers -/

section Requests

variable {α : Type} {context : Ctx} (extent : Nat) (source : Space α)
  (environment : FirstOrderContext context) {current next : Ty}

/-- A conditional program: at a value of the current type, a marked population
of that type. -/
abbrev ConditionalProgram (context : Ctx) (current : Ty) : Type :=
  Code (current :: context) .prob (markedTy extent current)

/-- A conditional population for a target program at the environments the
encoding reaches, paired with the forward population program `forward`: the law
request `Requests.Population.Conditional.conditionalAt` at the encoding's
parameters. -/
abbrev Encoded.ChurchConditionalAnswer {grade : Grade}
    (forward : context ⊢ Prob (populationTy (extent + 1) current))
    (target : Code context grade current)
    (encoding : Encoding source environment := by infer_encoding) :=
  SMC.Population.Conditional.ConditionalAnswer (lawEncoding encoding.measurable) (extent + 1)
    forward target

/-- A conditional move between two target programs at the environments the
encoding reaches, paired with the forward population step `forward`: the law
request `Requests.Population.Conditional.conditionalMoveAt` at the encoding's
parameters. -/
abbrev Encoded.ConditionalMoveAnswer {left right : Grade}
    (forward : (context, populationTy (extent + 1) current) ⊢ Prob (populationTy (extent + 1) next))
    (first : Code context left current) (second : Code context right next)
    (encoding : Encoding source environment := by infer_encoding) :=
  SMC.Population.Conditional.ConditionalMoveAnswer (lawEncoding encoding.measurable)
    (extent + 1) forward first second

end Requests

section Compose

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {extent : Nat} {current middle next : Ty} {encoding : Encoding source environment}
  {firstGrade middleGrade lastGrade : Grade}

/-- Conditional moves compose: transform by the first move, then by the second.
The forward steps compose as `thenProgram`, as `MoveAnswer.andThen` composes
them. -/
@[macro_inline] def Encoded.ConditionalMoveAnswer.andThen
    {first : Code context firstGrade current} {between : Code context middleGrade middle}
    {last : Code context lastGrade next}
    {step : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) middle)}
    {restStep : (context, populationTy (extent + 1) middle) ⊢
      Prob (populationTy (extent + 1) next)}
    (move : Encoded.ConditionalMoveAnswer extent source environment step first between encoding)
    (rest : Encoded.ConditionalMoveAnswer extent source environment restStep between last
      encoding) :
    Encoded.ConditionalMoveAnswer extent source environment (thenProgram step restStep) first last
      encoding :=
  SMC.Population.Conditional.ConditionalMoveAnswer.andThen move rest

/-- `csmc`: the seed, transformed by the composed conditional move. Its forward
program is the seed's forward population, then the composed forward step:
`.bind (replicateProgram (extent + 1) sampler) moves` when the seed is
`conditionalImportance` and the moves pair `smc`'s, which is `smc`'s exhibit. -/
@[macro_inline] def csmc {first : Code context firstGrade current}
    {model : Code context lastGrade next}
    {initialForward : context ⊢ Prob (populationTy (extent + 1) current)}
    {movesForward : (context, populationTy (extent + 1) current) ⊢
      Prob (populationTy (extent + 1) next)}
    (initial : Encoded.ChurchConditionalAnswer extent source environment initialForward first
      encoding)
    (moves : Encoded.ConditionalMoveAnswer extent source environment movesForward first model
      encoding) :
    Encoded.ChurchConditionalAnswer extent source environment (.bind initialForward movesForward)
      model encoding :=
  SMC.Population.Conditional.applyAt initial moves

end Compose

/-! ### Densities at the law -/

section Reweights

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)
open Density.Law (densityAt)
open Weighted.ComposeQBS (densityPair)

/-- A law-level density of a program against a proposal reweights the proposal to
the program at the law: the proposal, each draw weighed by the density there,
has the program's law at every reached environment. -/
theorem density_reweights {X : Core.Law.QSpace} {context : Ctx}
    {encode : Hom X (Types.environment context)} {ty : Ty} {grade : Grade}
    {program : Code context grade ty} {proposal : Code context .prob ty}
    (programSafe : Meaning.Safe program Set.univ)
    (proposalSafe : Meaning.Safe proposal Set.univ)
    (density : Core.Law.LawAnswer
      (densityAt encode ty
        (fun x => Monad.Laws.embed .prob (Types.space ty)
          (meaning proposal proposalSafe (encode x))))
      program)
    (x : X.Carrier) :
    Probability.QuasiBorel.SFinite.bind
        (Monad.Laws.embed .prob (Types.space ty)
          (meaning proposal proposalSafe (encode x)))
        (Hom.comp (Probability.QuasiBorel.SFinite.weightedLane (Types.space ty))
          (densityPair density.exhibit.safe (encode x))) =
      Monad.Laws.embed grade (Types.space ty)
        (meaning program programSafe (encode x)) := by
  have targetEq := Density.Law.target_eq density x
  rw [density.target_of (Core.Law.lawDenotation program programSafe)] at targetEq
  refine Eq.trans ?_ targetEq.symm
  rw [Probability.QuasiBorel.SFinite.weight_apply]
  refine Probability.QuasiBorel.SFinite.bind_congr rfl fun point => ?_
  have realized :
      ENNReal.finite (Exact.Law.Continuous.Law.Scalar.eval
        (density.exhibit : Exact.Law.Continuous.Law.Scalar (ty :: context)) (point, encode x)) =
        Density.Law.sectionWeight density.witness x point :=
    density.realization x point
  exact congrArg (fun weight => Probability.QuasiBorel.SFinite.weightedPoint (Types.space ty)
    (weight, point)) realized

end Reweights

section Propagation

variable {context : Ctx} {current next : Ty}

/-- The lane program of propagation: draw from the proposal at the lane's value,
and multiply the lane's weight by the density at the draw. This is the lane
body of `extend` at `importanceStepAt`'s sampler. -/
def propagateLane (proposal : Code (current :: context) .prob next)
    (density : Val (next :: context) (.real .nonneg)) :
    Code (.product current (.real .nonneg) :: context) .prob (.product next (.real .nonneg)) :=
  ch% Weighted.Compose.reweightCode
    (weightedProgram proposal (density.rename (Renaming.lift (Renaming.weaken current))))

end Propagation

/-! ### Paths -/

section Paths

variable {context : Ctx} {current next : Ty}

/-- Read a step's density, whose context is the new value then the current one,
at a path: the new value is the path's second component and the current value
its first. -/
def pathSubstitution : Substitution (next :: current :: context) (.product current next :: context)
  | _, .head => ch% path ⊢ path.2
  | _, .tail .head => ch% path ⊢ path.1
  | _, .tail (.tail boundVar) => .var (.tail boundVar)

theorem pathSubstitution_safe :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      Meaning.Safe (pathSubstitution (context := context) (current := current) (next := next)
        boundVar) Set.univ
  | _, .head => Meaning.Safe.projectSecond (Meaning.Safe.var _)
  | _, .tail .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail (.tail _) => Meaning.Safe.var _

/-- A step's density value read at a path. -/
def pathDensityValue (density : Val (next :: current :: context) (.real .nonneg)) :
    Val (.product current next :: context) (.real .nonneg) :=
  density.subst pathSubstitution

theorem pathDensityValue_safe {density : Val (next :: current :: context) (.real .nonneg)}
    (densitySafe : Meaning.Safe density Set.univ) :
    Meaning.Safe (pathDensityValue density) Set.univ :=
  Meaning.Safe.subst density pathSubstitution pathSubstitution_safe densitySafe

/-- A step's density read at a path, beneath the current value, reads the
step's density at the path's draw. -/
theorem pathDensityValue_reads (density : Val (next :: current :: context) (.real .nonneg))
    (densitySafe : Meaning.Safe density Set.univ)
    (recordedSafe : Meaning.Safe ((pathDensityValue density).rename
      (Renaming.lift (Renaming.weaken current))) Set.univ)
    (input : (Types.environment (current :: context)).Carrier)
    (value : (Types.space next).Carrier) :
    Ch.Meaning.Safe.Meaning.meaning
        ((pathDensityValue density).rename
          (Renaming.lift (Renaming.weaken current))) recordedSafe
        (((input.1, value) : (Types.space (.product current next)).Carrier), input) =
      Ch.Meaning.Safe.Meaning.meaning density densitySafe (value, input) := by
  have substituted : Meaning.Safe (pathDensityValue density) Set.univ :=
    pathDensityValue_safe densitySafe
  refine (Ch.Meaning.Safe.Meaning.rename_at _ substituted _ recordedSafe _
    (((input.1, value) : (Types.space (.product current next)).Carrier), input.2)
    (fun boundVar => by cases boundVar <;> rfl)).trans ?_
  refine Ch.Meaning.Safe.Meaning.subst_at density densitySafe pathSubstitution
    pathSubstitution_safe substituted _ _ fun boundVar => ?_
  rcases boundVar with _ | _ | boundVar
  · erw [Ch.Meaning.Safe.Rules.projectSecond_apply _ _ (Meaning.Safe.var _),
      Ch.Meaning.Safe.Values.var_apply]
    rfl
  · erw [Ch.Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _),
      Ch.Meaning.Safe.Values.var_apply]
    rfl
  · erw [Ch.Meaning.Safe.Values.var_apply]
    rfl

variable (environment : FirstOrderContext context) (currentType : FirstOrder current)
  (nextType : FirstOrder next)

theorem pathSubstitution_pure (environment : FirstOrderContext context)
    (currentType : FirstOrder current) (nextType : FirstOrder next) :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      Pure (pathSubstitution (context := context) boundVar)
  | _, .head =>
      (⟨_,
        ValueMeasurable.snd (leftType := currentType) (rightType := nextType)
          (ValueMeasurable.var (FirstOrderContext.cons (.product currentType nextType) environment)
            .head)⟩ :
        ValueEvidence (FirstOrderContext.cons (.product currentType nextType) environment) nextType
          (.snd (.var .head))).pure
  | _, .tail .head =>
      (⟨_,
        ValueMeasurable.fst (leftType := currentType) (rightType := nextType)
          (ValueMeasurable.var (FirstOrderContext.cons (.product currentType nextType) environment)
            .head)⟩ :
        ValueEvidence (FirstOrderContext.cons (.product currentType nextType) environment)
          currentType (.fst (.var .head))).pure
  | _, .tail (.tail boundVar) => (environment.lookup boundVar).total

theorem pathSubstitution_measurable :
    ∀ {ty : Ty} (boundVar : Var (next :: current :: context) ty),
      ValueMeasurable (FirstOrderContext.cons (.product currentType nextType) environment)
        ((FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment)).lookup
          boundVar)
        (pathSubstitution boundVar)
        (pathSubstitution_pure environment currentType nextType boundVar)
  | _, .head =>
      ValueMeasurable.snd (leftType := currentType) (rightType := nextType)
        (ValueMeasurable.var _ .head)
  | _, .tail .head =>
      ValueMeasurable.fst (leftType := currentType) (rightType := nextType)
        (ValueMeasurable.var _ .head)
  | _, .tail (.tail boundVar) => ValueMeasurable.var _ (.tail boundVar)

/-- A step's density read at a path. -/
def pathDensity
    (density : ChurchValue
      (FirstOrderContext.cons nextType (FirstOrderContext.cons currentType environment))
      (.real .nonneg)) :
    ChurchValue (FirstOrderContext.cons (.product currentType nextType) environment)
      (.real .nonneg) where
  value := pathDensityValue density.value
  evidence :=
    ⟨_,
      ValueMeasurable.subst density.evidence.measurable pathSubstitution
        (pathSubstitution_pure environment currentType nextType)
        (pathSubstitution_measurable environment currentType nextType)⟩

/-- Extend the path: draw the new value from the step and keep the current one.
At grade `prob` this is the path proposal; at grade `sfin` the path target's
step. It is `recordProgram`. -/
abbrev pathStep {grade : Grade} (step : Code (current :: context) grade next) :
    Code (current :: context) (grade.join .prob) (.product current next) :=
  SMC.Population.Conditional.recordProgram step

/-- A path program: draw from the target, then from the step, and keep both. -/
def pathProgram {left right : Grade} (target : Code context left current)
    (step : Code (current :: context) right next) :
    Code context (left.join (right.join .prob)) (.product current next) :=
  ch% do
    let previous ← target
    pathStep step

/-- The forward step of path extension: every lane draws the next value from
the proposal, keeps its path, and multiplies its weight by the density at the
path. `extendPath` delivers it as a move, and `conditionalExtendPath` pairs
with it. -/
def extendPathProgram (count : Nat) (proposal : (context, current) ⊢ Prob next)
    (density : Val (.product current next :: context) (.real .nonneg)) :
    (context, populationTy count current) ⊢ Prob (populationTy count (.product current next)) :=
  laneProgram count (propagateLane (pathStep proposal) density)

end Paths

/-! ### Conditional move templates -/

section LawTemplates

open Ch.Meaning.Safe.Meaning (meaning)
open Density.Law (densityAt)

variable {X : Core.Law.QSpace} {context : Ctx} {encode : Probability.QuasiBorel.Hom X (Types.environment context)}
  {extent : Nat} {current next : Ty}

/-- Law-level `conditionalResample`: multinomial resampling keeping the marked lane. -/
@[macro_inline] def conditionalResampleAt {grade : Grade} {target : Code context grade current}
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    SMC.Population.Conditional.ConditionalMoveAnswer encode (extent + 1)
      (resampleProgram (extent + 1)) target target :=
  SMC.Population.Conditional.resampleMove targetSafe

/-- Law-level `conditionalImportance`: conditional form of replicated importance
draws without first-order carrier restrictions. -/
@[macro_inline] def conditionalImportanceAt {ty : Ty} {grade : Grade}
    {program : Code context grade ty} {proposal : Code context .prob ty}
    (programSafe : Meaning.Safe program Set.univ)
    (proposalSafe : Meaning.Safe proposal Set.univ)
    (density : Core.Law.LawAnswer
      (densityAt encode ty
        (fun x => Monad.Laws.embed .prob (Types.space ty)
          (meaning proposal proposalSafe (encode x))))
      program) :
    SMC.Population.Conditional.ConditionalAnswer encode (extent + 1)
      (replicateProgram (extent + 1)
        (SMC.Population.Conditional.Seed.importanceProgram proposal density.exhibit.value))
      program :=
  SMC.Population.Conditional.Seed.seedAt programSafe proposal density.exhibit.value
    proposalSafe density.exhibit.safe (density_reweights programSafe proposalSafe density)

/-- Law-level `conditionalExtendPath`: conditional path extension at any type
and context without first-order carrier restrictions. -/
@[macro_inline] def conditionalExtendPathAt {left right : Grade}
    {target : Code context left current} {step : Code (current :: context) right next}
    {proposal : (context, current) ⊢ Prob next}
    (targetSafe : Meaning.Safe target Set.univ)
    (proposalSafe : Meaning.Safe proposal Set.univ)
    (stepSafe : Meaning.Safe step Set.univ)
    (density : Core.Law.LawAnswer
      (densityAt (Weighted.Law.extendEncoding current encode) next
        (fun x => Monad.Laws.embed .prob (Types.space next)
          (meaning proposal proposalSafe
            (Weighted.Law.extendEncoding current encode x))))
      step) :
    SMC.Population.Conditional.ConditionalMoveAnswer encode (extent + 1)
      (extendPathProgram (extent + 1) proposal (pathDensityValue density.exhibit.value))
      target (pathProgram target step) :=
  have recordedSafe : Meaning.Safe
      ((pathDensityValue density.exhibit.value).rename (Renaming.lift (Renaming.weaken current)))
      Set.univ :=
    Meaning.Safe.rename _ _ (pathDensityValue_safe density.exhibit.safe)
  SMC.Population.Conditional.proposeMove targetSafe
    (SMC.Population.Conditional.record_safe stepSafe) (pathStep proposal)
    ((pathDensityValue density.exhibit.value).rename (Renaming.lift (Renaming.weaken current)))
    (SMC.Population.Conditional.record_safe proposalSafe) recordedSafe
    (fun x => SMC.Population.Conditional.record_reweights proposalSafe stepSafe
      density.exhibit.safe recordedSafe
      (Weighted.Law.extendEncoding current encode x)
      (pathDensityValue_reads density.exhibit.value density.exhibit.safe recordedSafe _)
      (density_reweights stepSafe proposalSafe density x))
    (parent := .projectFirst (.var .head)) (Meaning.Safe.projectFirst (Meaning.Safe.var _))
    (fun x point => SMC.Population.Conditional.record_remembers proposalSafe (encode x) point)

/-- Law-level `extendPath`: unconditional path extension factored directly
through QBS population steps and commuting squares (`Bind.stepAt`,
`Target.ofStepAt`). -/
@[macro_inline] def extendPathAt {left right : Grade}
    {target : Code context left current} {step : Code (current :: context) right next}
    {proposal : (context, current) ⊢ Prob next}
    (targetSafe : Meaning.Safe target Set.univ)
    (proposalSafe : Meaning.Safe proposal Set.univ)
    (stepSafe : Meaning.Safe step Set.univ)
    (density : Core.Law.LawAnswer
      (densityAt (Weighted.Law.extendEncoding current encode) next
        (fun x => Monad.Laws.embed .prob (Types.space next)
          (meaning proposal proposalSafe
            (Weighted.Law.extendEncoding current encode x))))
      step) :
    SMC.Population.Target.MoveAnswer encode (extent + 1) (extent + 1) target
      (pathProgram target step) :=
  let recordedSafe : Meaning.Safe
      ((pathDensityValue density.exhibit.value).rename (Renaming.lift (Renaming.weaken current)))
      Set.univ :=
    Meaning.Safe.rename _ _ (pathDensityValue_safe density.exhibit.safe)
  let stepAnswer := SMC.Population.Bind.stepAt (extent + 1)
    (Weighted.Law.importanceAt
      (SMC.Population.Conditional.record_safe stepSafe)
      (pathStep proposal)
      ((pathDensityValue density.exhibit.value).rename (Renaming.lift (Renaming.weaken current)))
      (SMC.Population.Conditional.record_safe proposalSafe)
      recordedSafe
      (fun x => SMC.Population.Conditional.record_reweights proposalSafe stepSafe
        density.exhibit.safe recordedSafe
        (Weighted.Law.extendEncoding current encode x)
        (pathDensityValue_reads density.exhibit.value density.exhibit.safe recordedSafe _)
        (density_reweights stepSafe proposalSafe density x)))
  let bodySafe := SMC.Population.Conditional.record_safe stepSafe
  SMC.Population.Target.ofStepAt stepAnswer ⟨targetSafe, rfl⟩
    ⟨Meaning.Safe.bind targetSafe bodySafe, rfl⟩ fun x => by
      obtain ⟨bodySafe', bodyReads⟩ :=
        (Core.Law.sem_churchLaw_iff (pathStep step) stepAnswer.target).mp stepAnswer.denotation
      show Probability.QuasiBorel.SFinite.bind
          (Monad.Laws.embed left (Types.space current) (meaning target targetSafe (encode x)))
          (MCMC.Invariant.Law.sectionLaw stepAnswer.target (encode x)) =
        Monad.Laws.embed (Grade.join left (Grade.join right .prob))
          (Types.space (.product current next))
          (meaning (pathProgram target step) (Meaning.Safe.bind targetSafe bodySafe) (encode x))
      rw [bodyReads]
      exact Eq.symm ((Ch.Meaning.Safe.Meaning.bind_embed_everywhere target (pathStep step)
        (Meaning.Safe.bind targetSafe bodySafe) targetSafe bodySafe' (encode x)).trans rfl)

end LawTemplates

section Templates

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {extent : Nat} {current next : Ty} {currentType : FirstOrder current} {nextType : FirstOrder next}
  {encoding : Encoding source environment}

/-- `conditionalResample`: multinomial resampling, kept conditional by a
uniform child that keeps the marked lane as its parent
(`Requests.Population.Conditional.resampleMove`). Its forward step is
`resampleProgram`, the unconditional resampling. -/
@[macro_inline] def conditionalResample {grade : Grade} {target : Code context grade current}
    (targetSafe : Meaning.Safe target Set.univ := by derive) :
    Encoded.ConditionalMoveAnswer extent source environment (resampleProgram (extent + 1)) target
      target encoding :=
  SMC.Population.Conditional.resampleMove targetSafe

/-- `conditionalImportance`: the derived first-order reading of
`conditionalImportanceAt`. -/
@[macro_inline] def conditionalImportance {ty : Ty} {result : FirstOrder ty}
    {program : context ⊢ Measure ty} {proposal : context ⊢ Prob ty}
    (proposalMeaning : FirstOrderInterpretation environment result proposal)
    (density : Exact.Encoded.ChurchDensityAnswer source environment result .sfin program
      (proposalMeaning.kernel.precomp encoding.encode encoding.measurable) encoding)
    (programSafe : Meaning.Safe program Set.univ := by derive) :
    Encoded.ChurchConditionalAnswer extent source environment
      (replicateProgram (extent + 1) (Templates.importanceStep proposalMeaning density).exhibit)
      program encoding :=
  conditionalImportanceAt programSafe proposalMeaning.safe
    (Density.Kernel.toLawFirstOrder proposalMeaning density)

/-- `conditionalExtendPath`: the derived first-order reading of
`conditionalExtendPathAt`. -/
@[macro_inline] def conditionalExtendPath {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next} {proposal : (context, current) ⊢ Prob next}
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (density : Exact.Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin step
      (proposalMeaning.kernel.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable)
      (Encoding.extend currentType (inner := encoding)))
    (targetSafe : Meaning.Safe target Set.univ := by derive)
    (stepSafe : Meaning.Safe step Set.univ := by derive) :
    Encoded.ConditionalMoveAnswer extent source environment
      (extendPathProgram (extent + 1) proposal
        (pathDensity environment currentType nextType density.exhibit).value)
      target (pathProgram target step) encoding :=
  conditionalExtendPathAt targetSafe proposalMeaning.safe stepSafe
    (Density.Kernel.toLawExtendedFirstOrder currentType proposalMeaning density)

/-- `extendPath`: the derived first-order reading of `extendPathAt`. -/
@[macro_inline] def extendPath {target : context ⊢ Measure current}
    {step : (context, current) ⊢ Measure next} {proposal : (context, current) ⊢ Prob next}
    (targetSafe : Meaning.Safe target Set.univ := by derive)
    (proposalMeaning : FirstOrderInterpretation (FirstOrderContext.cons currentType environment)
      nextType proposal)
    (stepSafe : Meaning.Safe step Set.univ := by derive)
    (density : Exact.Encoded.ChurchDensityAnswer (Space.product source currentType.space)
      (FirstOrderContext.cons currentType environment) nextType .sfin step
      (proposalMeaning.kernel.precomp (Encoding.extend currentType (inner := encoding)).encode
        (Encoding.extend currentType (inner := encoding)).measurable)
      (Encoding.extend currentType (inner := encoding))) :
    Templates.Encoded.MoveAnswer source environment
      (extent + 1) target (pathProgram target step) encoding :=
  extendPathAt targetSafe proposalMeaning.safe stepSafe
    (Density.Kernel.toLawExtendedFirstOrder currentType proposalMeaning density)

end Templates

/-! ### Particle Gibbs -/


/-! ### Reading on `Fin` lanes -/

section Reading

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Safe.Meaning (meaning)

variable {α : Type} {source : Probability.Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {extent : Nat} {current : Ty}
  {currentType : FirstOrder current} {encoding : Encoding source environment}

/-- A conditional population read on `Fin` lanes: at every parameter, the
forward population's, the target's and the conditional program's first-order
readings are Probability's conditional law (`Lanes.conditionalLaw_read`). -/
theorem conditional_fin {target : context ⊢ Measure current}
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    (held : Encoded.ChurchConditionalAnswer extent source environment forward target encoding)
    (forwardMeaning : FirstOrderInterpretation environment (populationType (extent + 1) currentType)
      forward) :
    ∃ targetLaw, Core.Answer.Sem (Core.Law.churchLawSubject context .sfin current) target targetLaw ∧
      ∃ conditionalMeaning : FirstOrderInterpretation
          (FirstOrderContext.cons currentType environment) (markedType extent currentType)
          held.exhibit,
        ∀ parameter,
          ConditionalLaw (Lanes.fin (extent + 1))
            (finPopulation (forwardMeaning.kernel (encoding.encode parameter)))
            (familyView source environment currentType encoding.encode encoding.measurable
              targetLaw parameter)
            (finConditional extent environment conditionalMeaning.kernel
              (encoding.encode parameter)) := by
  obtain ⟨_, _, ⟨targetSafe, rfl⟩, ⟨forwardSafe, law⟩, ⟨conditionalSafe, rfl⟩⟩ := held.holds
  refine ⟨_, ⟨targetSafe, rfl⟩, ⟨conditionalSafe⟩, fun parameter => ?_⟩
  have read := conditionalLaw_read extent currentType (law parameter)
  have population :
      (Monad.Laws.embed .prob _
          (meaning forward forwardSafe (lawEncoding encoding.measurable parameter))).val.map
          (readPopulation extent currentType) (readPopulation_measurable extent currentType) =
        finPopulation (forwardMeaning.kernel (encoding.encode parameter)) := by
    rw [FirstOrderInterpretation.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq]
    unfold finPopulation
    exact (Measure.map_comp _ (Meaning.Space.Comparison.toAtomic
      (populationType (extent + 1) currentType)) tableFin
      (Meaning.FirstOrder.Values.toAtomic_measurable _) (tableFin_measurable _)).symm
  have targetRead :
      (Hom.comp (Monad.Laws.embed .sfin _) (meaning target targetSafe)
          (lawEncoding encoding.measurable parameter)).val.map
          (Meaning.Space.Comparison.toAtomic currentType)
          (Meaning.FirstOrder.Values.toAtomic_measurable currentType) =
        familyView source environment currentType encoding.encode encoding.measurable
          (Hom.comp (Monad.Laws.embed .sfin _) (meaning target targetSafe)) parameter := by
    unfold familyView
    rw [Kernel.precomp_apply, Meaning.FirstOrder.Values.firstOrderKernel_apply,
      Meaning.FirstOrder.Values.lawMeasure_eq]
    rfl
  have conditionalRead :
      markedKernel extent currentType
          (MCMC.Invariant.Law.sectionLaw
            (Hom.comp (Monad.Laws.embed .prob _) (meaning held.exhibit conditionalSafe))
            (lawEncoding encoding.measurable parameter)) =
        finConditional extent environment
          (⟨conditionalSafe⟩ : FirstOrderInterpretation
            (FirstOrderContext.cons currentType environment) (markedType extent currentType)
            held.exhibit).kernel
          (encoding.encode parameter) := by
    apply Kernel.ext
    intro point
    rw [markedKernel_apply, finConditional, Kernel.map_apply, sectionAt_apply]
    erw [FirstOrderInterpretation.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq]
    exact (Measure.map_comp _ (Meaning.Space.Comparison.toAtomic (markedType extent currentType))
      (markedFin extent) (Meaning.FirstOrder.Values.toAtomic_measurable _)
      (markedFin_measurable extent _)).symm
  rw [population, targetRead, conditionalRead] at read
  exact read

end Reading

section Gibbs

variable {α : Type} {source : Space α} {context : Ctx} {environment : FirstOrderContext context}
  {extent : Nat} {current : Ty} {encoding : Encoding source environment}

/-- Particle Gibbs rule (`InvariantSampler model`): given a conditional SMC
program (`ChurchConditionalAnswer`) that draws a marked population of
`extent + 1` weighted particles conditioned on the current state as the
retained reference lane, resamples the marked lane proportionally to final
particle weights and returns its value, leaving `model`'s unnormalized law
invariant.

Takes one `ChurchConditionalAnswer` premise for `model` (built from an initial
conditional population and conditional moves such as `conditionalExactBlock`
composed via `≫`). Invariance alone makes no mixing-rate claim.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule particleGibbs (conditional := ...)`. -/
@[api rules, macro_inline] def particleGibbs {grade : Grade} {model : Code context grade current}
    {forward : context ⊢ Prob (populationTy (extent + 1) current)}
    (conditional : Encoded.ChurchConditionalAnswer extent source environment forward model
      encoding) :
    MCMC.Request.Encoded.InvariantAnswer source environment model encoding :=
  SMC.Invariant.ParticleGibbs.gibbsAt (extent + 1) conditional

end Gibbs

end RePPL.Inference.SMC.Particle.Gibbs
