import RePPL.Ag.Continuous.Deterministic
import RePPL.Ag.Continuous.Weighting
import RePPL.Ch.Semantics.Renaming
import RePPL.Ch.Semantics.Conditioning
import Problib.Inference.Leapfrog
import RePPL.Ch.TypeNotation
import RePPL.Ag.Templates.Involutive
import RePPL.Ag.Templates.InvolutiveSimplify
import RePPL.Ag.Templates.Requests
import RePPL.Ch.Surface

/-! # Hamiltonian Monte Carlo as a template

One HMC step on a real position draws a momentum, runs `count` leapfrog steps
of size `ε` under a force `g`, negates the momentum, and accepts the new
position with the Metropolis test on the joint density of position and
momentum. This file writes that step once as Church code over its holes. Its
contract is the involutive template's, at the drawn momentum and the
trajectory.

| role       | name              | what fills it                                            |
|------------|-------------------|----------------------------------------------------------|
| parameter  | `stepSize`        | Church value `ε` over the context                        |
| parameter  | `count`           | the number of leapfrog steps                             |
| parameter  | `force`           | Church value `g(x)` with the position at its head        |
| parameter  | `momentum`        | Church program for the momentum law                      |
| premise    | `targetDensity`   | the target's density against Lebesgue measure, as code   |
| premise    | `momentumDensity` | the momentum's density against Lebesgue measure, as code |
| obligation | `stepSizeMeasurable`, `forceMeasurable` | value evidence for the two values  |
| contract   | `hmc`             | `involutive` at the momentum and `leapfrogIntegrator`    |

The force is advisory. The contract holds for any measurable Church value in
the force hole, because the accept test reads the joint density at both ends of
the trajectory and `leapfrogIntegrator` is reversible and volume preserving for
any measurable impulse. A force that is the gradient of the log density only
raises the acceptance rate. So the force needs value evidence and nothing else.

The two density premises are ordinary density requests about Church programs,
so `derive` answers them from the programs' code. Their exhibits are
deterministic Church code with the point at the head (`churchDensityCode`), and
the body reads each at the points it needs by binding the point and renaming
the code beneath it (`readAt`). The body splices those exhibits; it contains no
weight of its own.

The template itself, `hmcWith`, is stated once over any first-order position:
it takes the trajectory as a Church value and asks that it be some reversible
integrator's involution. That makes it the involutive template's instance at
the momentum, whose body rewrites to the same program as `hmcCode`
(`Code.hmcStep_joins`), so `hmcWith` delivers `hmcCode` with that contract.
Leapfrog is written once over any position too, from three substep codes that
`LeapfrogReading` reads as Problib's substeps for an `InvariantVolume`. `hmc`
is the real instance; `hmcVector` in
`Templates/HMCVector.lean` is the `ℝ^[n]` instance.

The leapfrog trajectory is a pure Church value whose size is linear in `count`:
each step is a value-level `let` (`letValue`, an applied abstraction) of the
previous phase point, so no substep's code is copied into the next. -/

set_option autoImplicit false

namespace RePPL.Ag.Templates.HMC

open Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Inference
open Problib.Measure (InvariantVolume)
open RePPL.Ag.Continuous
open Ch Ch.Semantics
open Problib.Real.Construction

attribute [local implicit_reducible] Ch.Uniform

variable {context : Ctx} {environment : FirstOrderContext context}

/-! ### Value-level let -/

/-- Read `body` with its head at `value` and its other variables through
`embed`. It is an applied abstraction, so `value` is computed once. -/
def letValue {target : Ctx} {bound ty : Ty} (value : target ⊢ bound)
    (body : (context, bound) ⊢ ty) (embed : Renaming context target) : target ⊢ ty :=
  .app (.lam (body.rename embed.lift)) value

/-- A delivered value read at a delivered point. -/
def letIn {target : Ctx} {targetEnvironment : FirstOrderContext target}
    {bound ty : Ty} {boundType : FirstOrder bound} {result : FirstOrder ty}
    (value : ChurchValue targetEnvironment boundType)
    (body : ChurchValue (FirstOrderContext.cons boundType environment) result)
    (embed : Renaming context target) : ChurchValue targetEnvironment result where
  value := letValue value.value body.value embed
  evidence := ⟨_, ValueMeasurable.beta
    (ValueMeasurable.rename body.evidence.measurable
      (FirstOrderContext.cons boundType targetEnvironment) embed.lift)
    value.evidence.measurable⟩

theorem letIn_eval {target : Ctx} {targetEnvironment : FirstOrderContext target}
    {bound ty : Ty} {boundType : FirstOrder bound} {result : FirstOrder ty}
    (value : ChurchValue targetEnvironment boundType)
    (body : ChurchValue (FirstOrderContext.cons boundType environment) result)
    (embed : Renaming context target) (input : Env base target) :
    (letIn (environment := environment) value body embed).eval input =
      body.eval (value.eval input, embed.eval base input) := by
  have renamed := congrFun (Phrase.eval_rename base body.value embed.lift
    ((body.value.admitted_rename _).trans body.evidence.pure)) (value.eval input, input)
  simp only [JDen.comap, Renaming.eval_lift] at renamed
  exact renamed

/-! ### The leapfrog trajectory as a Church value

Leapfrog is written once over any first-order position. Each substep rewrites
one half of the phase point by Church code read at the phase point: `kicked`
is the new momentum and `drifted` the new position. An instance supplies the
codes and shows, at each environment, that they are Problib's substeps for an
`InvariantVolume` (`LeapfrogReading`). -/

section Phase

variable {ty : Ty} (carrier : FirstOrder ty)

/-- The phase point `(x, p)` at the head of the context. -/
abbrev phaseEnvironment (environment : FirstOrderContext context) :
    FirstOrderContext (Ty.product ty ty :: context) :=
  FirstOrderContext.cons (.product carrier carrier) environment

/-- The whole phase point at the head. -/
def phasePoint (environment : FirstOrderContext context) :
    ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier) :=
  ⟨.var .head, ⟨_, ValueMeasurable.var _ _⟩⟩

/-- The position of the phase point at the head. -/
def phasePosition (environment : FirstOrderContext context) :
    ChurchValue (phaseEnvironment carrier environment) carrier :=
  ⟨.fst (.var .head), ⟨_, ValueMeasurable.fst (leftType := carrier) (rightType := carrier)
    (ValueMeasurable.var _ _)⟩⟩

/-- The momentum of the phase point at the head. -/
def phaseMomentum (environment : FirstOrderContext context) :
    ChurchValue (phaseEnvironment carrier environment) carrier :=
  ⟨.snd (.var .head), ⟨_, ValueMeasurable.snd (leftType := carrier) (rightType := carrier)
    (ValueMeasurable.var _ _)⟩⟩

/-- A pair of two values. -/
def valuePair {target : Ctx} {targetEnvironment : FirstOrderContext target}
    (left right : ChurchValue targetEnvironment carrier) :
    ChurchValue targetEnvironment (.product carrier carrier) :=
  ⟨.pair left.value right.value,
    ⟨_, ValueMeasurable.pair left.evidence.measurable right.evidence.measurable⟩⟩

theorem phasePosition_eval (environment : FirstOrderContext context)
    (point : ty.denote base × ty.denote base) (input : Env base context) :
    (phasePosition carrier environment).eval (point, input) = point.1 :=
  rfl

theorem phaseMomentum_eval (environment : FirstOrderContext context)
    (point : ty.denote base × ty.denote base) (input : Env base context) :
    (phaseMomentum carrier environment).eval (point, input) = point.2 :=
  rfl

theorem valuePair_eval {target : Ctx} {targetEnvironment : FirstOrderContext target}
    (left right : ChurchValue targetEnvironment carrier) (input : Env base target) :
    (valuePair carrier left right).eval input = (left.eval input, right.eval input) :=
  rfl

/-- Compose two maps of the phase point: `first`, then `second` at its
result. -/
def andThen
    (first second : ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier)) :
    ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier) :=
  letIn (environment := environment) first second (Renaming.weaken _)

theorem andThen_eval
    (first second : ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier))
    (input : Env base context) (point : ty.denote base × ty.denote base) :
    (andThen carrier (environment := environment) first second).eval (point, input) =
      second.eval (first.eval (point, input), input) := by
  unfold andThen
  rw [letIn_eval, Renaming.eval_weaken]

end Phase

section Leapfrog

variable {ty : Ty} (carrier : FirstOrder ty)
  (kicked drifted : ChurchValue (phaseEnvironment carrier environment) carrier)

/-- A half kick: the momentum becomes `kicked`. -/
def kickValue : ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier) :=
  valuePair carrier (phasePosition carrier environment) kicked

/-- A drift: the position becomes `drifted`. -/
def driftValue : ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier) :=
  valuePair carrier drifted (phaseMomentum carrier environment)

/-- One leapfrog step: half kick, drift, half kick. -/
def stepValue : ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier) :=
  andThen carrier (environment := environment)
    (andThen carrier (environment := environment)
      (kickValue (environment := environment) carrier kicked)
      (driftValue (environment := environment) carrier drifted))
    (kickValue (environment := environment) carrier kicked)

/-- `count` leapfrog steps from the phase point at the head. -/
def leapfrogValue :
    Nat → ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier)
  | 0 => phasePoint carrier environment
  | count + 1 => andThen carrier (environment := environment) (leapfrogValue count)
      (stepValue (environment := environment) carrier kicked drifted)

variable (volume : InvariantVolume carrier.space)
  {impulse velocity : ty.denote base → ty.denote base}
  {input : Env base context}
  (kicks : ∀ point, kicked.eval (point, input) = volume.add point.2 (impulse point.1))
  (drifts : ∀ point, drifted.eval (point, input) = volume.add point.1 (velocity point.2))

include kicks drifts in
theorem stepValue_eval (point : ty.denote base × ty.denote base) :
    (stepValue (environment := environment) carrier kicked drifted).eval (point, input) =
      leapfrogStep volume impulse velocity point := by
  unfold stepValue kickValue driftValue
  rw [andThen_eval, andThen_eval, valuePair_eval, valuePair_eval, valuePair_eval, kicks, drifts,
    kicks]
  rfl

include kicks drifts in
/-- The delivered trajectory is Problib's leapfrog at every environment where
the substeps read as Problib's. -/
theorem leapfrogValue_eval (count : Nat) (point : ty.denote base × ty.denote base) :
    (leapfrogValue (environment := environment) carrier kicked drifted count).eval (point, input) =
      leapfrog volume impulse velocity count point := by
  induction count generalizing point with
  | zero => rfl
  | succ count previous =>
      change (andThen carrier (environment := environment)
        (leapfrogValue (environment := environment) carrier kicked drifted count)
        (stepValue (environment := environment) carrier kicked drifted)).eval (point, input) = _
      rw [andThen_eval, previous,
        stepValue_eval (environment := environment) carrier kicked drifted volume kicks drifts]
      rfl

end Leapfrog

/-! ### Real values -/

section RealValues

/-- The sum of two real values. -/
def valueAdd (left right : ChurchValue environment .real) :
    ChurchValue environment .real :=
  ⟨.realAdd left.value right.value,
    ⟨_, ValueMeasurable.realAdd left.evidence.measurable right.evidence.measurable⟩⟩

/-- The product of two real values. -/
def valueMul (left right : ChurchValue environment .real) :
    ChurchValue environment .real :=
  ⟨.realMul left.value right.value,
    ⟨_, ValueMeasurable.realMul left.evidence.measurable right.evidence.measurable⟩⟩

/-- The negation of a real value. -/
def valueNeg (value : ChurchValue environment .real) : ChurchValue environment .real :=
  ⟨.realNeg value.value, ⟨_, ValueMeasurable.realNeg value.evidence.measurable⟩⟩

/-- Half of a real value: the kick's share of a step. -/
def halfOf (value : ChurchValue environment .real) : ChurchValue environment .real :=
  valueMul ⟨.real (1 / 2), ⟨_, ValueMeasurable.real _ _⟩⟩ value

theorem valueAdd_eval (left right : ChurchValue environment .real) (input : Env base context) :
    (valueAdd left right).eval input = Dedekind.add (left.eval input) (right.eval input) :=
  rfl

theorem valueMul_eval (left right : ChurchValue environment .real) (input : Env base context) :
    (valueMul left right).eval input = Dedekind.mul (left.eval input) (right.eval input) :=
  rfl

theorem valueNeg_eval (value : ChurchValue environment .real) (input : Env base context) :
    (valueNeg value).eval input = Dedekind.neg (value.eval input) :=
  rfl

end RealValues

/-! ### Reading code at a point -/

/-- Variables two binders down. -/
def dropTwo {first second : Ty} : Renaming context (first :: second :: context) :=
  fun boundVar => .tail (.tail boundVar)

/-- Variables three binders down. -/
def dropThree {first second third : Ty} : Renaming context (first :: second :: third :: context) :=
  fun boundVar => .tail (.tail (.tail boundVar))

/-- Variables four binders down. -/
def dropFour {first second third fourth : Ty} :
    Renaming context (first :: second :: third :: fourth :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail boundVar)))

@[simp] theorem dropTwo_eval {first second : Ty} (a : first.denote base) (b : second.denote base)
    (input : Env base context) :
    Renaming.eval base (dropTwo (context := context) (first := first) (second := second))
      ((a, (b, input)) : Env base (first :: second :: context)) = input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [dropTwo, Var.get]

@[simp] theorem dropThree_eval {first second third : Ty} (a : first.denote base)
    (b : second.denote base) (c : third.denote base) (input : Env base context) :
    Renaming.eval base (dropThree (context := context) (first := first) (second := second)
      (third := third)) ((a, (b, (c, input))) : Env base (first :: second :: third :: context)) =
      input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [dropThree, Var.get]

@[simp] theorem dropFour_eval {first second third fourth : Ty} (a : first.denote base)
    (b : second.denote base) (c : third.denote base) (d : fourth.denote base)
    (input : Env base context) :
    Renaming.eval base (dropFour (context := context) (first := first) (second := second)
      (third := third) (fourth := fourth))
      ((a, (b, (c, (d, input)))) : Env base (first :: second :: third :: fourth :: context)) =
      input := by
  apply Env.ext
  intro selected boundVar
  simp only [Renaming.eval, Var.get_tabulate]
  simp [dropFour, Var.get]

/-- Run `code`, whose head variable is a point, at `point`, reading its other
variables through `embed`. The point is bound once. -/
def readAt {target : Ctx} {bound ty : Ty} (code : (context, bound) ⊢ Prob ty)
    (point : target ⊢ bound) (embed : Renaming context target) : target ⊢ Prob ty :=
  .bind (.ret point) (code.rename embed.lift)

noncomputable def readAtInterpretation {target : Ctx}
    {targetEnvironment : FirstOrderContext target} {bound ty : Ty} {boundType : FirstOrder bound}
    {result : FirstOrder ty} {code : (context, bound) ⊢ Prob ty}
    (codeMeaning : Interpretation (FirstOrderContext.cons boundType environment) result code)
    (point : ChurchValue targetEnvironment boundType) (embed : Renaming context target) :
    Interpretation targetEnvironment result (readAt code point.value embed) :=
  (Interpretation.ret point.value point.evidence.measurable).bind
    (codeMeaning.rename (FirstOrderContext.cons boundType targetEnvironment) embed.lift)

/-! ### The joint density of position and momentum

From here on the position is any first-order value `carrier`. Nothing below
does arithmetic on it: the trajectory arrives as a Church value that already
applies the involution, and the joint density reads two premise exhibits. -/

section Joint

variable {ty : Ty} {carrier : FirstOrder ty}

/-- The phase point `(x, p)` at the head of the context. -/
abbrev pairEnvironment (carrier : FirstOrder ty) (environment : FirstOrderContext context) :
    FirstOrderContext ((ty% ty × ty) :: context) :=
  FirstOrderContext.cons (.product carrier carrier) environment

/-- The position of the phase point at the head. -/
def pairPosition (carrier : FirstOrder ty) (environment : FirstOrderContext context) :
    ChurchValue (pairEnvironment carrier environment) carrier :=
  ⟨.fst (.var .head), ⟨_, ValueMeasurable.fst (leftType := carrier) (rightType := carrier)
    (ValueMeasurable.var _ _)⟩⟩

/-- The joint density at the phase point at the head: the target's density
code at the position times the momentum's density code at the momentum. Both
factors are premise exhibits. -/
def jointCode (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty × ty) ⊢ Prob ℝ≥0 :=
  .bind (readAt targetCode (.fst (.var .head)) (Renaming.weaken _))
    (.bind (readAt momentumCode (.snd (.var (.tail .head))) dropTwo)
      (.ret (.nnrealMul (.var (.tail .head)) (.var .head))))

/-- The momentum of the phase point beneath the target's reading. -/
@[implicit_reducible] def jointMomentum (carrier : FirstOrder ty) (environment : FirstOrderContext context) :
    ChurchValue (FirstOrderContext.cons .nnreal (pairEnvironment carrier environment)) carrier :=
  ⟨.snd (.var (.tail .head)), ⟨_, ValueMeasurable.snd (leftType := carrier) (rightType := carrier)
    (ValueMeasurable.var _ (.tail .head))⟩⟩

noncomputable def jointInterpretation {targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0}
    (targetMeaning : Interpretation (FirstOrderContext.cons carrier environment) .nnreal targetCode)
    (momentumMeaning :
      Interpretation (FirstOrderContext.cons carrier environment) .nnreal momentumCode) :
    Interpretation (pairEnvironment carrier environment) .nnreal
      (jointCode targetCode momentumCode) :=
  (readAtInterpretation (environment := environment) targetMeaning
      (pairPosition carrier environment) (Renaming.weaken _)).bind
    ((readAtInterpretation (environment := environment) momentumMeaning
        (jointMomentum carrier environment) dropTwo).bind
      (Interpretation.ret _ (ValueMeasurable.nnrealMul (ValueMeasurable.var _ (.tail .head))
        (ValueMeasurable.var _ .head))))

end Joint

/-! ### The step as Church code -/

section Step

variable {ty : Ty} {carrier : FirstOrder ty}

/-- The decision beneath the Uniform draw `u`, with the end density `c`, the
start density `a`, the trajectory's end `z`, the momentum `p` and the position
`x` above it: move to `z`'s position when `u · a < c`, and stay at `x`
otherwise. -/
def decisionValue : (context, ty, ty, ty × ty, ℝ≥0, ℝ≥0, 𝕀) ⊢ ty :=
  ch% x, p, z, a, c, u ⊢ if u * a < c then z.1 else x

/-- The position and momentum beneath the momentum draw. -/
abbrev moveEnvironment (carrier : FirstOrder ty) (environment : FirstOrderContext context) :=
  FirstOrderContext.cons carrier (FirstOrderContext.cons carrier environment)

/-- The environment beneath the Uniform draw. -/
abbrev decisionEnvironment (carrier : FirstOrder ty) (environment : FirstOrderContext context) :=
  FirstOrderContext.cons .unitInterval (FirstOrderContext.cons .nnreal
    (FirstOrderContext.cons .nnreal (FirstOrderContext.cons (.product carrier carrier)
      (moveEnvironment carrier environment))))

@[implicit_reducible] def decisionDelivered (carrier : FirstOrder ty) (environment : FirstOrderContext context) :
    ChurchValue (decisionEnvironment carrier environment) carrier :=
  ⟨decisionValue, ⟨_, ValueMeasurable.ite
    (ValueMeasurable.realLt
      (ValueMeasurable.realMul (ValueMeasurable.intervalToReal (ValueMeasurable.var _ _))
        (ValueMeasurable.nnrealToReal (ValueMeasurable.var _ _)))
      (ValueMeasurable.nnrealToReal (ValueMeasurable.var _ _)))
    (ValueMeasurable.fst (leftType := carrier) (rightType := carrier) (ValueMeasurable.var _ _))
    (ValueMeasurable.var _ _)⟩⟩

/-- The start of the trajectory, `(x, p)`, beneath its end. -/
@[implicit_reducible] def startPoint (carrier : FirstOrder ty) (environment : FirstOrderContext context) :
    ChurchValue (FirstOrderContext.cons (.product carrier carrier)
      (moveEnvironment carrier environment)) (.product carrier carrier) :=
  ⟨.pair (.var (.tail (.tail .head))) (.var (.tail .head)),
    ⟨_, ValueMeasurable.pair (ValueMeasurable.var _ _) (ValueMeasurable.var _ _)⟩⟩

/-- The end of the trajectory, which already carries the flip, beneath the
start density. -/
@[implicit_reducible] def endPoint (carrier : FirstOrder ty) (environment : FirstOrderContext context) :
    ChurchValue (FirstOrderContext.cons .nnreal (FirstOrderContext.cons (.product carrier carrier)
      (moveEnvironment carrier environment))) (.product carrier carrier) :=
  ⟨.var (.tail .head), ⟨_, ValueMeasurable.var _ _⟩⟩

/-- After the momentum draw: apply the involution, read the joint density at
both ends, draw a Uniform, and decide. -/
def moveCode (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) : (context, ty, ty) ⊢ Prob ty :=
  .bind (.ret trajectory)
    (.bind (readAt (jointCode targetCode momentumCode)
        (.pair (.var (.tail (.tail .head))) (.var (.tail .head))) dropThree)
      (.bind (readAt (jointCode targetCode momentumCode) (.var (.tail .head)) dropFour)
        (.bind Uniform (.ret decisionValue))))

/-- One HMC step from the position at the head: draw a momentum, then move. -/
def hmcCode (momentum : context ⊢ Prob ty) (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) : (context, ty) ⊢ Prob ty :=
  .bind (momentum.weaken ty) (moveCode targetCode momentumCode trajectory)

end Step

section Interpretations

variable {ty : Ty} {carrier : FirstOrder ty} {targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0}
  (targetMeaning : Interpretation (FirstOrderContext.cons carrier environment) .nnreal targetCode)
  (momentumMeaning :
    Interpretation (FirstOrderContext.cons carrier environment) .nnreal momentumCode)

noncomputable def moveInterpretation
    (trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier)) :
    Interpretation (moveEnvironment carrier environment) carrier
      (moveCode targetCode momentumCode trajectory.value) :=
  (Interpretation.ret trajectory.value trajectory.evidence.measurable).bind
    ((readAtInterpretation (environment := environment)
        (jointInterpretation (environment := environment) (carrier := carrier) targetMeaning momentumMeaning)
        (startPoint carrier environment) dropThree).bind
      ((readAtInterpretation (environment := environment)
          (jointInterpretation (environment := environment) (carrier := carrier) targetMeaning momentumMeaning)
          (endPoint carrier environment) dropFour).bind
        ((Interpretation.uniform _).bind
          (Interpretation.ret _ (decisionDelivered carrier environment).evidence.measurable))))

/-- The step is interpreted wherever its holes are. Its law is the involutive
core's (`hmcWith`), so this only shows that the delivered program has one. -/
noncomputable def hmcInterpretation {momentum : context ⊢ Prob ty}
    (momentumProgram : Interpretation environment carrier momentum)
    (trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier)) :
    Interpretation (FirstOrderContext.cons carrier environment) carrier
      (hmcCode momentum targetCode momentumCode trajectory.value) :=
  (momentumProgram.rename (FirstOrderContext.cons carrier environment) (Renaming.weaken ty)).bind
    (moveInterpretation (environment := environment) (carrier := carrier) targetMeaning momentumMeaning trajectory)

end Interpretations

/-! ### The step on the involutive core

HMC is the involutive template at the drawn momentum and the trajectory. The
momentum's density does not read the position, so the core's auxiliary density
is the momentum's code read beneath the position (`momentumBeneath`).
`hmcCode` is not the core's body as written, but both rewrite to one program
(`Code.hmcStep_joins`):

* the core binds the trajectory after the forward flux, and HMC before it:
  the return is bound first (`ret_interchange_refines`);
* the core reads the image's position and momentum through lets, and HMC reads
  each density at a point through `readAt`: the lets are inlined
  (`ret_bind_refines`), and each density reads its code through one
  substitution;
* the core multiplies the auxiliary density by the target's, and HMC the
  target's by the momentum's (`nnrealMul_comm_refines`).

Everything else, down to the decision, is one term. `joinedInvariant` then
delivers `hmcCode` with the core's contract. -/

section Core

variable {ty : Ty} {carrier : FirstOrder ty}

/-- Variables five binders down. -/
def dropFive {first second third fourth fifth : Ty} :
    Renaming context (first :: second :: third :: fourth :: fifth :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail (.tail boundVar))))

/-- The momentum's density code beneath the position, which it does not read. -/
def momentumBeneath (momentumCode : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty, ty) ⊢ Prob ℝ≥0 :=
  momentumCode.rename (Renaming.lift (Renaming.weaken ty))

/-- Code whose head variable is a point, read at `point` with its other
variables through `embed`, by one substitution. Both programs of
`Code.hmcStep_joins` read each density this way. -/
def readThrough {target : Ctx} {bound ty : Ty} (code : (context, bound) ⊢ Prob ty)
    (point : target ⊢ bound) (embed : Renaming context target) : target ⊢ Prob ty :=
  code.subst (Substitution.cons (Substitution.ofRenaming embed) point)

/-- Code read through renamings and substitutions, one after another, is the
code read through the substitution they compose to. Each side names every
variable the same way, which `rfl` sees variable by variable. -/
local macro "read_through" : tactic =>
  `(tactic| (simp only [readThrough, momentumBeneath, Phrase.weaken, ← Phrase.subst_ofRenaming,
               Phrase.subst_comp]
             exact Phrase.subst_congr _ _ _ fun boundVar => by
               rcases boundVar with _ | boundVar <;> rfl))

/-- The step with each joint density read inlined: the densities read their
code through one substitution each, at the start `(x, p)` and at the
trajectory's end. Both the involutive body and `hmcCode` rewrite to it. -/
def Code.hmcInlined (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) : (context, ty) ⊢ Prob ty :=
  .bind (momentum.weaken ty) (.bind (.ret trajectory)
    (.bind (.bind (readThrough targetCode (.var (.tail (.tail .head))) dropThree)
        (.bind (readThrough momentumCode (.var (.tail (.tail .head))) dropFour)
          (.ret (.nnrealMul (.var (.tail .head)) (.var .head)))))
      (.bind (.bind (readThrough targetCode (.fst (.var (.tail .head))) dropFour)
          (.bind (readThrough momentumCode (.snd (.var (.tail (.tail .head)))) dropFive)
            (.ret (.nnrealMul (.var (.tail .head)) (.var .head)))))
        (.bind Uniform (.ret decisionValue)))))

/-- The involutive body at the drawn momentum and the trajectory rewrites to
the inlined step: the trajectory is bound before the forward flux, the
image's lets are inlined, and each product is exchanged. -/
theorem Code.involutiveHMC_refines (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier)) :
    Phrase.Refines
      (involutive.body (momentum.weaken ty) trajectory.value targetCode
        (momentumBeneath momentumCode))
      (Code.hmcInlined momentum targetCode momentumCode trajectory.value) := by
  rw [Code.involutiveStep_eq]
  refine bind_congr_sound _ (Phrase.Refines.trans
    (ret_interchange_refines _ _ _ fun _ => ⟨_, _, trajectory.evidence.measurable⟩)
    (bind_congr_sound _ ?_))
  -- The forward flux, read at `(x, p)` beneath the trajectory's end.
  refine Phrase.Refines.trans (bind_source_refines _ (Phrase.Refines.trans
    (bind_source_refines _ (Phrase.Refines.of_eq
      (rewritten := readThrough targetCode (.var (.tail (.tail .head))) dropThree)
      (by read_through)))
    (bind_congr_sound _ (Phrase.Refines.trans
      (bind_source_refines _ (Phrase.Refines.of_eq
        (rewritten := readThrough momentumCode (.var (.tail (.tail .head))) dropFour)
        (by read_through)))
      (bind_congr_sound _ (nnrealMul_comm_refines _ _)))))) (bind_congr_sound _ ?_)
  -- The image's position and momentum, inlined, then the reverse flux read at
  -- the image.
  -- The decision tail is checked against `decisionValue` once, by `rfl`.
  refine Phrase.Refines.trans (ret_bind_refines _ _) (Phrase.Refines.trans (ret_bind_refines _ _)
    (Phrase.Refines.trans (bind_source_refines _ ?_) (bind_congr_sound _ (Phrase.Refines.of_eq rfl))))
  exact Phrase.Refines.trans
    (bind_source_refines _ (Phrase.Refines.of_eq
      (rewritten := readThrough targetCode (.fst (.var (.tail .head))) dropFour)
      (by read_through)))
    (bind_congr_sound _ (Phrase.Refines.trans
      (bind_source_refines _ (Phrase.Refines.of_eq
        (rewritten := readThrough momentumCode (.snd (.var (.tail (.tail .head)))) dropFive)
        (by read_through)))
      (bind_congr_sound _ (nnrealMul_comm_refines _ _))))

/-- The HMC step rewrites to the inlined step: each joint density's point, and
the position and momentum read from it, are inlined. -/
theorem Code.hmcStep_refines (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) :
    Phrase.Refines (hmcCode momentum targetCode momentumCode trajectory)
      (Code.hmcInlined momentum targetCode momentumCode trajectory) := by
  refine bind_congr_sound _ (bind_congr_sound _ (Phrase.Refines.trans
    (bind_source_refines _ (Phrase.Refines.trans (ret_bind_refines _ _) (Phrase.Refines.trans
      (bind_source_refines _ (Phrase.Refines.trans (ret_bind_refines _ _)
        (Phrase.Refines.of_eq
          (rewritten := readThrough targetCode (.var (.tail (.tail .head))) dropThree)
          (by read_through))))
      (bind_congr_sound _ (bind_source_refines _ (Phrase.Refines.trans
        (ret_bind_refines _ _) (Phrase.Refines.of_eq
          (rewritten := readThrough momentumCode (.var (.tail (.tail .head))) dropFour)
          (by read_through))))))))
    (bind_congr_sound _ ?_)))
  exact bind_source_refines _ (Phrase.Refines.trans (ret_bind_refines _ _)
    (Phrase.Refines.trans
      (bind_source_refines _ (Phrase.Refines.trans (ret_bind_refines _ _)
        (Phrase.Refines.of_eq
          (rewritten := readThrough targetCode (.fst (.var (.tail .head))) dropFour)
          (by read_through))))
      (bind_congr_sound _ (bind_source_refines _ (Phrase.Refines.trans
        (ret_bind_refines _ _) (Phrase.Refines.of_eq
          (rewritten := readThrough momentumCode (.snd (.var (.tail (.tail .head))))
            dropFive)
          (by read_through)))))))

/-- The involutive body at the drawn momentum and the trajectory, and the HMC
step, join, for every momentum, density and trajectory code. -/
theorem Code.hmcStep_joins (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier)) :
    Phrase.Joins
      (involutive.body (momentum.weaken ty) trajectory.value targetCode
        (momentumBeneath momentumCode))
      (hmcCode momentum targetCode momentumCode trajectory.value) :=
  ⟨_, Code.involutiveHMC_refines (environment := environment) (carrier := carrier) momentum
      targetCode momentumCode trajectory,
    Code.hmcStep_refines momentum targetCode momentumCode trajectory.value⟩

/-- The momentum's density premise read beneath the position, which the
momentum does not read: its exhibit is `momentumBeneath`, and its reference is
read through the first projection, as the involutive template asks of its
auxiliary density. -/
@[macro_inline] def momentumDensityBeneath {α : Type} {source : Space α}
    {encoding : Encoding source environment}
    {momentum : context ⊢ Prob ty} {reference : Kernel source carrier.space}
    (momentumMeaning : Nonempty (Interpretation environment carrier momentum))
    (momentumDensity : Encoded.ChurchDensityCodeAnswer source environment carrier .prob
      momentum reference encoding) :
    Encoded.ChurchDensityCodeAnswer (Space.product source carrier.space)
      (FirstOrderContext.cons carrier environment) carrier .prob (momentum.weaken ty)
      (reference.precomp (fun pair => pair.1) (Space.first_measurable source carrier.space))
        (Encoding.extend carrier (inner := encoding)) where
  exhibit := momentumBeneath momentumDensity.exhibit
  ledger := momentumDensity.ledger
  holds := by
    obtain ⟨program⟩ := momentumMeaning
    obtain ⟨densityAt, ⟨densityMeasurable, isDensity⟩, weight, ⟨codeMeaning, codeLaw⟩, agree⟩ :=
      law_holds momentumDensity program
    refine law_holds_of
      (program.rename (FirstOrderContext.cons carrier environment) (Renaming.weaken ty))
      ⟨fun pair => densityAt pair.1,
        ⟨?_, fun pair => ?_⟩, fun pair => weight (pair.1.1, pair.2),
        ⟨codeMeaning.rename
            (FirstOrderContext.cons carrier (FirstOrderContext.cons carrier environment))
            (Renaming.lift (Renaming.weaken ty)), fun pair => ?_⟩,
        fun pair value => agree pair.1 value⟩
    · exact ENNRealMeasurable.comp
        (map := fun pair : α × ty.denote base => densityAt pair.1 pair.2)
        (before := fun pair : (α × ty.denote base) × ty.denote base => (pair.1.1, pair.2))
        densityMeasurable
        (Space.pair_measurable
          (MeasurableMap.comp (Space.first_measurable _ _) (Space.first_measurable _ _))
          (Space.second_measurable _ _))
    · change Measure.IsDensity (⟦program⟧ (Renaming.eval base (Renaming.weaken ty)
        (pair.2, encoding.encode pair.1))) (reference pair.1) (densityAt pair.1)
      rw [Renaming.eval_weaken]
      exact isDensity pair.1
    · change ⟦codeMeaning⟧ (Renaming.eval base (Renaming.lift (Renaming.weaken ty))
        (pair.2, (pair.1.2, encoding.encode pair.1.1))) = _
      rw [Renaming.eval_lift, Renaming.eval_weaken]
      exact codeLaw (pair.1.1, pair.2)

/-- The trajectory is some reversible integrator's involution at every
environment. A proposition, so a template that asks it stays computable. -/
def Reversible (reference : Measure carrier.space) (referenceFinite : Measure.SFinite reference)
    (trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier)) :
    Prop :=
  ∀ input : Env base context, ∃ integrator : ReversibleIntegrator carrier.space carrier.space
      (Measure.prod reference reference referenceFinite),
    ∀ momentum position, trajectory.eval (momentum, (position, input)) =
      integrator.trajectory (position, momentum)

variable {reference : Measure carrier.space} {referenceFinite : Measure.SFinite reference}
  {trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier)}

/-- A reversible trajectory is an involution: the core's `involutive`
obligation. -/
theorem Reversible.involutive
    (reversible : Reversible (environment := environment) reference referenceFinite trajectory)
    (input : Env base context) (point : ty.denote base × ty.denote base) :
    involutionMap trajectory.value trajectory.evidence.pure input
      (involutionMap trajectory.value trajectory.evidence.pure input point) = point := by
  obtain ⟨integrator, agrees⟩ := reversible input
  have maps : ∀ point, involutionMap trajectory.value trajectory.evidence.pure input point =
      integrator.trajectory point := fun point => agrees point.2 point.1
  rw [maps, maps]
  exact integrator.trajectory_involutive point

/-- A reversible trajectory preserves `ν ⊗ ν`: the core's `preserves`
obligation. -/
theorem Reversible.preserves
    (reversible : Reversible (environment := environment) reference referenceFinite trajectory)
    (input : Env base context) :
    (Measure.prod reference reference referenceFinite).map
        (involutionMap trajectory.value trajectory.evidence.pure input)
        (involutionMap_measurable (environment := environment) trajectory.evidence.measurable
          input) =
      Measure.prod reference reference referenceFinite := by
  obtain ⟨integrator, agrees⟩ := reversible input
  exact (map_congr_fun _ _ _ integrator.trajectory_measurable rfl
    fun point => agrees point.2 point.1).trans integrator.referenceInvariant

end Core

/-! ### The template -/

/-- The HMC template over any first-order position.

Parameters: the momentum program and the trajectory, a Church value over the
position and the drawn momentum. Premises: the densities of the target and of
the momentum against one reference `ν`, as Church code. Obligation: the
trajectory is, at every environment, the involution of a
`ReversibleIntegrator` against `ν ⊗ ν` (`Reversible`).

The delivered program draws a momentum, applies the trajectory, and accepts
with the Metropolis test on the joint density read from the two premise
exhibits. The contract is the involutive template's at the momentum and the
trajectory, whose obligations `Reversible` discharges, delivered as `hmcCode`
(`Code.hmcStep_joins`). `hmc` and `hmcVector` are instances that supply the
trajectory and discharge the obligation from Problib's leapfrog. -/
def hmcWith {α : Type} {source : Space α} {encoding : Encoding source environment} {grade : Grade}
    {ty : Ty} {carrier : FirstOrder ty} {target : Code context grade ty}
    (reference : Measure carrier.space) (referenceFinite : Measure.SFinite reference)
    (momentum : context ⊢ Prob ty)
    (trajectory : ChurchValue (moveEnvironment carrier environment) (.product carrier carrier))
    (reversible : Reversible (environment := environment) (carrier := carrier) reference
      referenceFinite trajectory)
    (targetDensity : Encoded.ChurchDensityCodeAnswer source environment carrier grade
      target (Kernel.const source reference) encoding)
    (momentumDensity : Encoded.ChurchDensityCodeAnswer source environment carrier .prob
      momentum (Kernel.const source reference) encoding)
    (targetMeaning : Nonempty (Interpretation environment carrier target))
    (momentumMeaning : Nonempty (Interpretation environment carrier momentum)) :
    Encoded.ChurchInvariantAnswer source environment carrier target encoding :=
  joinedInvariant
    (involutive (momentum.weaken ty) trajectory.value targetDensity
      (momentumDensityBeneath momentumMeaning momentumDensity) targetMeaning
      ⟨(chosen momentumMeaning).rename (FirstOrderContext.cons carrier environment)
        (Renaming.weaken ty)⟩
      (referenceFinite := ⟨fun _ => referenceFinite⟩)
      (auxiliaryFinite := ⟨fun _ => referenceFinite⟩)
      trajectory.evidence.pure trajectory.evidence.measurable
      (Reversible.involutive reversible)
      fun parameter => Reversible.preserves reversible (encoding.encode parameter))
    (hmcCode momentum targetDensity.exhibit momentumDensity.exhibit trajectory.value)
    (by
      obtain ⟨_, _, _, _, _, ⟨targetCodeMeaning, _⟩, _⟩ := targetDensity.holds
      obtain ⟨momentumProgram⟩ := momentumMeaning
      obtain ⟨_, _, _, _, _, ⟨momentumCodeMeaning, _⟩, _⟩ := momentumDensity.holds
      exact ⟨hmcInterpretation (environment := environment) (carrier := carrier)
        targetCodeMeaning momentumCodeMeaning momentumProgram trajectory⟩)
    (Code.hmcStep_joins (environment := environment) (carrier := carrier) momentum
      targetDensity.exhibit momentumDensity.exhibit trajectory)

/-! ### Leapfrog as the trajectory -/

section Trajectory

variable {ty : Ty} (carrier : FirstOrder ty)

/-- The position and momentum as a phase point, beneath the momentum draw. -/
def startPhase (environment : FirstOrderContext context) :
    ChurchValue (moveEnvironment carrier environment) (.product carrier carrier) :=
  valuePair carrier ⟨.var (.tail .head), ⟨_, ValueMeasurable.var _ _⟩⟩
    ⟨.var .head, ⟨_, ValueMeasurable.var _ _⟩⟩

/-- The flip: the momentum becomes `flipped`. -/
def flipValue (flipped : ChurchValue (phaseEnvironment carrier environment) carrier) :
    ChurchValue (phaseEnvironment carrier environment) (.product carrier carrier) :=
  valuePair carrier (phasePosition carrier environment) flipped

/-- The trajectory from the drawn momentum: `count` leapfrog steps from
`(x, p)`, then the flip. -/
def trajectoryValue
    (kicked drifted flipped : ChurchValue (phaseEnvironment carrier environment) carrier)
    (count : Nat) :
    ChurchValue (moveEnvironment carrier environment) (.product carrier carrier) :=
  letIn (environment := environment) (startPhase carrier environment)
    (andThen carrier (environment := environment)
      (leapfrogValue (environment := environment) carrier kicked drifted count)
      (flipValue (environment := environment) carrier flipped)) dropTwo

/-- The three substep codes are Problib's leapfrog substeps for `volume` at
every environment: `kicked` adds a measurable impulse at the position to the
momentum, `drifted` adds an odd measurable velocity at the momentum to the
position, and `flipped` negates the momentum. The impulse and the velocity may
depend on the environment. -/
def LeapfrogReading (volume : InvariantVolume carrier.space)
    (kicked drifted flipped : ChurchValue (phaseEnvironment carrier environment) carrier) :
    Prop :=
  ∀ input : Env base context, ∃ impulse velocity : ty.denote base → ty.denote base,
    MeasurableMap carrier.space carrier.space impulse ∧
    MeasurableMap carrier.space carrier.space velocity ∧
    (∀ momentum, velocity (volume.neg momentum) = volume.neg (velocity momentum)) ∧
    (∀ point, kicked.eval (point, input) = volume.add point.2 (impulse point.1)) ∧
    (∀ point, drifted.eval (point, input) = volume.add point.1 (velocity point.2)) ∧
    (∀ point, flipped.eval (point, input) = volume.neg point.2)

/-- A trajectory whose substeps read as leapfrog's is reversible against the
volume: at every environment it is `leapfrogIntegrator`'s involution. -/
theorem trajectoryValue_reversible (volume : InvariantVolume carrier.space)
    {kicked drifted flipped : ChurchValue (phaseEnvironment carrier environment) carrier}
    (reading : LeapfrogReading (environment := environment) carrier volume kicked drifted flipped)
    (count : Nat) :
    Reversible (environment := environment) (carrier := carrier) volume.measure volume.finite
      (trajectoryValue (environment := environment) carrier kicked drifted flipped count) := by
  intro input
  obtain ⟨impulse, velocity, impulseMeasurable, velocityMeasurable, velocityOdd, kicks, drifts,
    flips⟩ := reading input
  refine ⟨leapfrogIntegrator volume impulseMeasurable velocityMeasurable velocityOdd count,
    fun momentum position => ?_⟩
  unfold trajectoryValue flipValue
  rw [letIn_eval, dropTwo_eval, andThen_eval, valuePair_eval, flips,
    leapfrogValue_eval (environment := environment) carrier kicked drifted volume kicks drifts]
  rfl

end Trajectory

/-! ### A real position -/

section RealPosition

variable (stepSize : ChurchValue environment .real)
  (force : ChurchValue (FirstOrderContext.cons .real environment) .real)

/-- The kicked momentum `p + (ε/2)·g(x)`. -/
def realKicked : ChurchValue (phaseEnvironment .real environment) .real :=
  valueAdd (phaseMomentum .real environment)
    (valueMul ((halfOf stepSize).weaken (.product .real .real))
      (letIn (environment := environment) (phasePosition .real environment) force
        (Renaming.weaken _)))

/-- The drifted position `x + ε·p`. -/
def realDrifted : ChurchValue (phaseEnvironment .real environment) .real :=
  valueAdd (phasePosition .real environment)
    (valueMul (stepSize.weaken (.product .real .real)) (phaseMomentum .real environment))

/-- The flipped momentum `-p`. -/
def realFlipped (environment : FirstOrderContext context) :
    ChurchValue (phaseEnvironment .real environment) .real :=
  valueNeg (phaseMomentum .real environment)

/-- The impulse of a half kick at one environment: `x ↦ (ε/2)·g(x)`. -/
noncomputable def impulseAt (input : Env base context) (position : Carrier) : Carrier :=
  Dedekind.mul ((halfOf stepSize).eval input) (force.eval (position, input))

theorem impulseAt_measurable (input : Env base context) :
    MeasurableMap borel borel (impulseAt stepSize force input) :=
  measurable_mul (MeasurableMap.constant _ _ _)
    (MeasurableMap.comp force.evidence.measurable
      (section_pair_measurable (environment := environment) borel input))

/-- The real substeps are leapfrog's on the real line, with the impulse
`(ε/2)·g` and the velocity `p ↦ ε·p`. -/
theorem realReading :
    LeapfrogReading (environment := environment) .real InvariantVolume.real
      (realKicked (environment := environment) stepSize force)
      (realDrifted (environment := environment) stepSize) (realFlipped environment) :=
  fun input =>
  ⟨impulseAt stepSize force input, Dedekind.mul (stepSize.eval input),
    impulseAt_measurable stepSize force input, scale_measurable _, scale_odd _,
    fun point => by
      unfold realKicked
      rw [valueAdd_eval, valueMul_eval, ChurchValue.weaken_eval, letIn_eval,
        Renaming.eval_weaken]
      rfl,
    fun point => by
      unfold realDrifted
      rw [valueAdd_eval, valueMul_eval, ChurchValue.weaken_eval]
      rfl,
    fun _ => rfl⟩

/-- The scalar trajectory: `count` real leapfrog steps, then the flip. -/
def realTrajectory (count : Nat) :
    ChurchValue (moveEnvironment .real environment) (.product .real .real) :=
  trajectoryValue (environment := environment) .real
    (realKicked (environment := environment) stepSize force)
    (realDrifted (environment := environment) stepSize) (realFlipped environment) count

end RealPosition

/-- The HMC template on a real position.

Parameters: the momentum program, the step size `ε` and the force `g` as
Church values, and the step count. Premises: the densities of the target and of
the momentum against Lebesgue measure, as Church code, which `derive` answers
from the two programs. Obligations: value evidence for `ε` and `g`.

It is `hmcWith` with `count` real leapfrog steps and the flip as the
trajectory, whose reversibility is `realReading`. It asks nothing of the force
beyond measurability: the force is an advisory hole. It is `noncomputable`
only because Lebesgue measure is an argument of `hmcWith`; its exhibit is
Church code. -/
noncomputable def hmc {α : Type} {source : Space α} {encoding : Encoding source environment}
    {grade : Grade}
    {target : Code context grade .real} (momentum : context ⊢ Prob ℝ)
    (stepSize : context ⊢ ℝ) (count : Nat) (force : (context, ℝ) ⊢ ℝ)
    (stepSizeMeasurable : ValueEvidence environment .real stepSize)
    (forceMeasurable : ValueEvidence (FirstOrderContext.cons .real environment) .real force)
    (targetDensity : Encoded.ChurchDensityCodeAnswer source environment .real grade
      target (Kernel.const source volume) encoding)
    (momentumDensity : Encoded.ChurchDensityCodeAnswer source environment .real .prob
      momentum (Kernel.const source volume) encoding)
    (targetMeaning : Nonempty (Interpretation environment .real target))
    (momentumMeaning : Nonempty (Interpretation environment .real momentum)) :
    Encoded.ChurchInvariantAnswer source environment .real target encoding :=
  hmcWith InvariantVolume.real.measure InvariantVolume.real.finite momentum
    (realTrajectory (environment := environment) ⟨stepSize, stepSizeMeasurable⟩
      ⟨force, forceMeasurable⟩ count)
    (trajectoryValue_reversible (environment := environment) .real InvariantVolume.real
      (realReading ⟨stepSize, stepSizeMeasurable⟩ ⟨force, forceMeasurable⟩) count)
    targetDensity momentumDensity targetMeaning momentumMeaning

end RePPL.Ag.Templates.HMC
