module
public import RePPL.Api
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import RePPL.Ch.Surface

public import RePPL.Inference.Exact.Deterministic
public import RePPL.Inference.Exact.Weighting
public import RePPL.Ch.Meaning.Measurable.Substitution
public import Probability.Inference.Leapfrog
public import RePPL.Ch.Syntax.Notation
public import RePPL.Inference.MCMC.Involutive
public import RePPL.Inference.MCMC.Involutive.Simplify
public import RePPL.Inference.Weighted.Answer
public import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Surface
public import RePPL.Inference.MCMC.Request
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option compiler.relaxedMetaCheck true

/-! # Hamiltonian Monte Carlo as a template

One HMC step on a real position draws a momentum, runs `count` leapfrog steps
of size `ε` under a force `g`, negates the momentum, and accepts the new
position with the Metropolis test on the joint density of position and
momentum. This file writes that step once as Church code over its holes. Its
contract is the involutive template's, at the drawn momentum and the
trajectory.

| role       | name              | what fills it                                            |
|------------|-------------------|----------------------------------------------------------|
| parameter  | `stepSize`        | pure Church value `ε` over the context                   |
| parameter  | `count`           | the number of leapfrog steps                             |
| parameter  | `force`           | pure Church value `g(x)` with the position at its head   |
| parameter  | `momentum`        | Church program for the momentum law                      |
| premise    | `targetDensity`   | the target's density against Lebesgue measure, as code   |
| premise    | `momentumDensity` | the momentum's density against Lebesgue measure, as code |
| obligation | `stepPure`, `forcePure` | the two values are pure                            |
| contract   | `hmcRealAt`       | `involutiveAt` at the momentum and `leapfrogIntegrator`  |

The force is advisory. The contract holds for any pure Church value in the
force hole, because the accept test reads the joint density at both ends of
the trajectory and `leapfrogIntegrator` is reversible and volume preserving for
any measurable impulse. A force that is the gradient of the log density only
raises the acceptance rate. Purity is all the force needs: a pure value's
meaning is a morphism, and a morphism out of the standard Borel phase space is
measurable. The context is unrestricted; it may hold functions, and the force
may read them.

The two density premises are ordinary density requests about Church programs,
so `derive` answers them from the programs' code. Their exhibits are
deterministic Church code with the point at the head (`churchDensityCode`), and
the body reads each at the points it needs by binding the point and renaming
the code beneath it (`readAt`). The body splices those exhibits; it contains no
weight of its own.

The rule itself, `hmcAt`, is stated at the law, at any context, encoding and
position type: it takes the trajectory as Church code and asks that its meaning
be, at every encoded environment, an involution preserving the product of the
two references (`ReversibleAt`). That makes it the involutive rule's instance
at the momentum, whose body rewrites to the same program as `hmcCode`
(`Code.hmcStep_lawJoins`), so `hmcAt` delivers `hmcCode` with that contract.
Leapfrog is written once over any first-order position, from three substep
codes that `LeapfrogAt` reads as Probability's substeps for an
`InvariantVolume`; `leapfrog_reversibleAt` is then `ReversibleAt`. The position
is the one premise kept: Lebesgue volume needs a standard Borel carrier.
`hmcRealAt` is the real instance and `hmc` reads it at an encoding; `hmcVector`
in `MCMC/HMC/Vector.lean` is the `ℝ^[n]` instance.

The leapfrog trajectory is pure Church code whose size is linear in `count`:
each step is a `let` (`letCode`, an applied abstraction) of the previous phase
point, so no substep's code is copied into the next. -/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.HMC

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Inference
open Probability.Measure (InvariantVolume)
open RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Requests RePPL.Inference.Exact.Weighting RePPL.Inference.Exact.Encoded
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning.Measurable Ch.Meaning.Space.ValueMeasurable Ch.Meaning.Space Ch.Carrier.Space
open Probability.Real.Construction

attribute [local implicit_reducible] Uniform

open Probability.QuasiBorel (Hom)
open Ch.Meaning.Space.Comparison (toAtomic ofAtomic)

variable {context : Ctx}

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

/-- Run `code`, whose head variable is a point, at `point`, reading its other
variables through `embed`. The point is bound once. -/
def readAt {target : Ctx} {bound ty : Ty} (code : (context, bound) ⊢ Prob ty)
    (point : target ⊢ bound) (embed : Renaming context target) : target ⊢ Prob ty :=
  ch% do
    let boundPoint := point
    code.rename embed.lift

/-! ### The joint density of position and momentum

From here on the position is any first-order value `carrier`. Nothing below
does arithmetic on it: the trajectory arrives as a Church value that already
applies the involution, and the joint density reads two premise exhibits. -/

section Joint

variable {ty : Ty}

/-- The joint density at the phase point at the head: the target's density
code at the position times the momentum's density code at the momentum. Both
factors are premise exhibits. -/
def jointCode (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0) :
    (context, ty × ty) ⊢ Prob ℝ≥0 :=
  let position : (context, ty × ty) ⊢ ty := ch% phase ⊢ phase.1
  let momentum : (context, ty × ty, ℝ≥0) ⊢ ty := ch% phase, density ⊢ phase.2
  let positionRead := readAt targetCode position (Renaming.weaken _)
  let momentumRead := readAt momentumCode momentum dropTwo
  ch% do
    let positionDensity ← positionRead
    let momentumDensity ← momentumRead
    return positionDensity * momentumDensity

end Joint

/-! ### The step as Church code -/

section Step

variable {ty : Ty}

/-- The decision beneath the Uniform draw `u`, with the end density `c`, the
start density `a`, the trajectory's end `z`, the momentum `p` and the position
`x` above it: move to `z`'s position when `u · a < c`, and stay at `x`
otherwise. -/
def decisionValue : (context, ty, ty, ty × ty, ℝ≥0, ℝ≥0, 𝕀) ⊢ ty :=
  ch% x, p, z, a, c, u ⊢ if u * a < c then z.1 else x

/-- After the momentum draw: apply the involution, read the joint density at
both ends, draw a Uniform, and decide. -/
def moveCode (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) : (context, ty, ty) ⊢ Prob ty :=
  let start : (context, ty, ty, ty × ty) ⊢ ty × ty :=
    ch% position, momentum, endpoint ⊢ (position, momentum)
  let endpoint : (context, ty, ty, ty × ty, ℝ≥0) ⊢ ty × ty :=
    ch% position, momentum, endpoint, startDensity ⊢ endpoint
  let startRead := readAt (jointCode targetCode momentumCode) start dropThree
  let endRead := readAt (jointCode targetCode momentumCode) endpoint dropFour
  ch% do
    let endpoint := trajectory
    let startDensity ← startRead
    let endDensity ← endRead
    let draw ← uniform
    return decisionValue

/-- One HMC step from the position at the head: draw a momentum, then move. -/
def hmcCode (momentum : context ⊢ Prob ty) (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) : (context, ty) ⊢ Prob ty :=
  ch% do
    let drawnMomentum ← momentum.weaken ty
    moveCode targetCode momentumCode trajectory

end Step

/-! ### The step on the involutive core

HMC is the involutive template at the drawn momentum and the trajectory. The
momentum's density does not read the position, so the core's auxiliary density
is the momentum's code read beneath the position (`momentumBeneath`).
`hmcCode` is not the core's body as written, but both rewrite to one program
(`Code.hmcStep_lawJoins`):

* the core binds the trajectory after the forward flux, and HMC before it:
  the return is bound first (`ret_interchange_lawRefines`);
* the core reads the image's position and momentum through lets, and HMC reads
  each density at a point through `readAt`: the lets are inlined
  (`ret_bind_lawRefines`), and each density reads its code through one
  substitution;
* the core multiplies the auxiliary density by the target's, and HMC the
  target's by the momentum's (`nnrealMul_comm_lawRefines`).

Everything else, down to the decision, is one term. `joinedInvariant` then
delivers `hmcCode` with the core's contract. -/

section Core

variable {ty : Ty}

/-- Variables five binders down. -/
def dropFive {first second third fourth fifth : Ty} :
    Renaming context (first :: second :: third :: fourth :: fifth :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail (.tail boundVar))))

/-- The momentum's density code beneath the position, which it does not read. -/
def momentumBeneath (momentumCode : (context, ty) ⊢ Prob ℝ≥0) : (context, ty, ty) ⊢ Prob ℝ≥0 :=
  momentumCode.rename (Renaming.lift (Renaming.weaken ty))

/-- Code whose head variable is a point, read at `point` with its other
variables through `embed`, by one substitution. Both programs of
`Code.hmcStep_lawJoins` read each density this way. -/
def readThrough {target : Ctx} {bound ty : Ty} (code : (context, bound) ⊢ Prob ty)
    (point : target ⊢ bound) (embed : Renaming context target) : target ⊢ Prob ty :=
  code.subst (Substitution.push (Substitution.ofRenaming embed) point)

/-- Code read through renamings and substitutions, one after another, is the
code read through the substitution they compose to. Each side names every
variable the same way, which `rfl` sees variable by variable. -/
local macro "read_through" : tactic =>
  `(tactic| (simp only [readThrough, momentumBeneath, Phrase.instantiate, Phrase.weaken, ← Phrase.subst_ofRenaming,
               Phrase.subst_comp]
             apply Phrase.subst_congr
             intro ty boundVar
             cases boundVar <;> rfl))

/-- The step with each joint density read inlined: the densities read their
code through one substitution each, at the start `(x, p)` and at the
trajectory's end. Both the involutive body and `hmcCode` rewrite to it. -/
def Code.hmcInlined (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) : (context, ty) ⊢ Prob ty :=
  let originalPosition : (context, ty, ty, ty × ty) ⊢ ty :=
    ch% position, momentum, endpoint ⊢ position
  let originalMomentum : (context, ty, ty, ty × ty, ℝ≥0) ⊢ ty :=
    ch% position, momentum, endpoint, target ⊢ momentum
  let endPosition : (context, ty, ty, ty × ty, ℝ≥0) ⊢ ty :=
    ch% position, momentum, endpoint, startDensity ⊢ endpoint.1
  let endMomentum : (context, ty, ty, ty × ty, ℝ≥0, ℝ≥0) ⊢ ty :=
    ch% position, momentum, endpoint, startDensity, target ⊢ endpoint.2
  let startTarget := readThrough targetCode originalPosition dropThree
  let startMomentum := readThrough momentumCode originalMomentum dropFour
  let endTarget := readThrough targetCode endPosition dropFour
  let endMomentum := readThrough momentumCode endMomentum dropFive
  let startDensity : (context, ty, ty, ty × ty) ⊢ Prob ℝ≥0 :=
    ch% do
      let target ← startTarget
      let momentum ← startMomentum
      return target * momentum
  let endDensity : (context, ty, ty, ty × ty, ℝ≥0) ⊢ Prob ℝ≥0 :=
    ch% do
      let target ← endTarget
      let momentum ← endMomentum
      return target * momentum
  ch% do
    let momentum ← momentum.weaken ty
    let endpoint := trajectory
    let startWeight ← startDensity
    let endWeight ← endDensity
    let draw ← uniform
    return decisionValue

open Meaning.Rewrite Meaning.Rewrite.Spine in
/-- The involutive body at the drawn momentum and the trajectory rewrites to
the inlined step on regions. Only the trajectory's safety is asked, so no
carriers are asked of the context. -/
@[trust_claim] theorem Code.involutiveHMC_lawRefines (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0) (trajectory : (context, ty, ty) ⊢ ty × ty)
    (trajectorySafe : ∀ region, Meaning.Safe trajectory region) :
    LawRefines
      (Involutive.involutive.body (momentum.weaken ty) trajectory targetCode
        (momentumBeneath momentumCode))
      (Code.hmcInlined momentum targetCode momentumCode trajectory) := by
  rw [Code.involutiveStep_eq]
  refine bind_congr_lawRefines _
    (LawRefines.trans (ret_interchange_lawRefines _ _ _ trajectorySafe)
      (bind_congr_lawRefines _ ?_))
  -- The forward flux, read at `(x, p)` beneath the trajectory's end.
  refine LawRefines.trans
    (bind_source_lawRefines _
      (LawRefines.trans
        (bind_source_lawRefines _
          (LawRefines.of_eq
            (rewritten := readThrough targetCode (.var (.tail (.tail .head))) dropThree)
            (by read_through)))
        (bind_congr_lawRefines _
          (LawRefines.trans
            (bind_source_lawRefines _
              (LawRefines.of_eq
                (rewritten := readThrough momentumCode (.var (.tail (.tail .head))) dropFour)
                (by read_through)))
            (bind_congr_lawRefines _ (nnrealMul_comm_lawRefines _ _))))))
    (bind_congr_lawRefines _ ?_)
  -- The image's position and momentum, inlined, then the reverse flux read at
  -- the image.
  -- The decision tail is checked against `decisionValue` once, by `rfl`.
  refine LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
    (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
      (LawRefines.trans (bind_source_lawRefines _ ?_)
        (bind_congr_lawRefines _ (LawRefines.of_eq rfl))))
  exact LawRefines.trans
    (bind_source_lawRefines _
      (LawRefines.of_eq (rewritten := readThrough targetCode (.fst (.var (.tail .head))) dropFour)
        (by read_through)))
    (bind_congr_lawRefines _
      (LawRefines.trans
        (bind_source_lawRefines _
          (LawRefines.of_eq
            (rewritten := readThrough momentumCode (.snd (.var (.tail (.tail .head)))) dropFive)
            (by read_through)))
        (bind_congr_lawRefines _ (nnrealMul_comm_lawRefines _ _))))

open Meaning.Rewrite Meaning.Rewrite.Spine in
/-- The HMC step rewrites to the inlined step on regions. -/
@[trust_claim] theorem Code.hmcStep_lawRefines (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0)
    (trajectory : (context, ty, ty) ⊢ ty × ty) :
    LawRefines (hmcCode momentum targetCode momentumCode trajectory)
      (Code.hmcInlined momentum targetCode momentumCode trajectory) := by
  refine bind_congr_lawRefines _
    (bind_congr_lawRefines _
      (LawRefines.trans
        (bind_source_lawRefines _
          (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
            (LawRefines.trans
              (bind_source_lawRefines _
                (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
                  (LawRefines.of_eq
                    (rewritten := readThrough targetCode (.var (.tail (.tail .head))) dropThree)
                    (by read_through))))
              (bind_congr_lawRefines _
                (bind_source_lawRefines _
                  (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
                    (LawRefines.of_eq
                      (rewritten := readThrough momentumCode (.var (.tail (.tail .head))) dropFour)
                      (by read_through))))))))
        (bind_congr_lawRefines _ ?_)))
  exact bind_source_lawRefines _
    (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
      (LawRefines.trans
        (bind_source_lawRefines _
          (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
            (LawRefines.of_eq
              (rewritten := readThrough targetCode (.fst (.var (.tail .head))) dropFour)
              (by read_through))))
        (bind_congr_lawRefines _
          (bind_source_lawRefines _
            (LawRefines.trans (ret_bind_lawRefines (project_lawRefines _) _)
              (LawRefines.of_eq
                (rewritten := readThrough momentumCode (.snd (.var (.tail (.tail .head)))) dropFive)
                (by read_through)))))))

/-- The involutive body at the drawn momentum and the trajectory, and the HMC
step, join on regions, for every momentum, density code and trajectory safe
on every region. -/
@[trust_claim] theorem Code.hmcStep_lawJoins (momentum : context ⊢ Prob ty)
    (targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0) (trajectory : (context, ty, ty) ⊢ ty × ty)
    (trajectorySafe : ∀ region, Meaning.Safe trajectory region) :
    Meaning.Rewrite.LawJoins
      (Involutive.involutive.body (momentum.weaken ty) trajectory targetCode
        (momentumBeneath momentumCode))
      (hmcCode momentum targetCode momentumCode trajectory) :=
  ⟨_, Code.involutiveHMC_lawRefines momentum targetCode momentumCode trajectory trajectorySafe,
    Code.hmcStep_lawRefines momentum targetCode momentumCode trajectory⟩

end Core

/-! ### A real position -/

/-- Lebesgue measure on the refined real line, the stock reference for `ℝ`, as
an invariant volume: Probability's real volume carried by `realLift`. -/
noncomputable def realVolume : InvariantVolume (FirstOrder.real .all).space :=
  let moved := InvariantVolume.real.transport Carrier.Stock.Real.realLift Subtype.val
    Carrier.Stock.Real.realLift_measurable (Carrier.Stock.Real.refinedInclusion .all).measurable
    (fun _ => rfl) (fun _ => rfl)
  { moved with
    measure := Carrier.Stock.Real.real.measure
    finite := Carrier.Stock.Real.real_eq_map ▸ moved.finite
    translate := fun shift set measurable => by
      rw [Carrier.Stock.Real.real_eq_map]
      exact moved.translate shift set measurable
    reflect := fun set measurable => by
      rw [Carrier.Stock.Real.real_eq_map]
      exact moved.reflect set measurable }

/-! ### The leapfrog trajectory as code -/

section LeapfrogCode

variable {context : Ctx} {ty : Ty}

/-- `value` read by `body` at its head, other variables through `embed`: an
applied abstraction, so `value` is computed once. -/
def letCode {target : Ctx} {bound result : Ty} (value : target ⊢ bound)
    (body : (context, bound) ⊢ result) (embed : Renaming context target) : target ⊢ result :=
  .app (.lam (body.rename embed.lift)) value

/-- The position of the phase point at the head. -/
def phasePositionCode : (context, ty × ty) ⊢ ty := ch% phase ⊢ phase.1

/-- The momentum of the phase point at the head. -/
def phaseMomentumCode : (context, ty × ty) ⊢ ty := ch% phase ⊢ phase.2

/-- The phase point with its momentum replaced by `kicked`. -/
def kickCode (kicked : (context, ty × ty) ⊢ ty) : (context, ty × ty) ⊢ ty × ty :=
  ch% phase ⊢ (phase.1, kicked)

/-- The phase point with its position replaced by `drifted`. -/
def driftCode (drifted : (context, ty × ty) ⊢ ty) : (context, ty × ty) ⊢ ty × ty :=
  ch% phase ⊢ (drifted, phase.2)

/-- `first`, then `second` at its result. -/
def thenCode (first second : (context, ty × ty) ⊢ ty × ty) : (context, ty × ty) ⊢ ty × ty :=
  letCode first second (Renaming.weaken _)

/-- One leapfrog step: a kick, a drift and a kick. -/
def stepCode (kicked drifted : (context, ty × ty) ⊢ ty) : (context, ty × ty) ⊢ ty × ty :=
  thenCode (thenCode (kickCode kicked) (driftCode drifted)) (kickCode kicked)

/-- `count` leapfrog steps. Each step is a value-level let of the previous
phase point, so the code is linear in `count`. -/
def leapfrogCode (kicked drifted : (context, ty × ty) ⊢ ty) :
    Nat → Val (Ty.product ty ty :: context) (Ty.product ty ty)
  | 0 => .var .head
  | count + 1 => thenCode (leapfrogCode kicked drifted count) (stepCode kicked drifted)

/-- The trajectory beneath the momentum draw: `count` leapfrog steps from the
position and the momentum, then the momentum becomes `flipped`. -/
def trajectoryCode (kicked drifted flipped : (context, ty × ty) ⊢ ty) (count : Nat) :
    (context, ty, ty) ⊢ ty × ty :=
  let trajectory := thenCode (leapfrogCode kicked drifted count) (kickCode flipped)
  letCode (ch% position, momentum ⊢ (position, momentum)) trajectory dropTwo

end LeapfrogCode

/-! ### The leapfrog trajectory at the law

The trajectory is read at its global meaning, at every environment of any
context. Only the position is first-order: Lebesgue volume on a standard Borel
carrier is what leapfrog's volume preservation is stated against. -/

section LeapfrogLaw

open Ch.Meaning (Safe)
open Ch.Meaning.Safe.Meaning (meaning)
open Ch.Meaning.Space.Types (space lookup)

variable {context : Ctx} {ty : Ty}

@[safe_rule] theorem phasePositionCode_safe {region} :
    Safe (phasePositionCode (context := context) (ty := ty)) region := by
  unfold phasePositionCode; safe

@[safe_rule] theorem phaseMomentumCode_safe {region} :
    Safe (phaseMomentumCode (context := context) (ty := ty)) region := by
  unfold phaseMomentumCode; safe

@[safe_rule] theorem letCode_safe {target : Ctx} {bound result : Ty} {value : target ⊢ bound}
    {body : (context, bound) ⊢ result} {embed : Renaming context target}
    (valueSafe : Safe value Set.univ) (bodySafe : Safe body Set.univ) :
    Safe (letCode value body embed) Set.univ := by
  unfold letCode; safe

theorem letCode_apply {target : Ctx} {bound result : Ty} (value : target ⊢ bound)
    (body : (context, bound) ⊢ result) (embed : Renaming context target)
    (safe : Safe (letCode value body embed) Set.univ) (valueSafe : Safe value Set.univ)
    (bodySafe : Safe body Set.univ) (input : (Ch.Meaning.Space.Types.environment target).Carrier)
    (image : (Ch.Meaning.Space.Types.environment context).Carrier)
    (agree : ∀ {ty : Ty} (boundVar : Var context ty), lookup (embed boundVar) input =
      lookup boundVar image) :
    meaning (letCode value body embed) safe input =
      meaning body bodySafe (meaning value valueSafe input, image) := by
  have renamedSafe : Safe (body.rename embed.lift) Set.univ := Safe.rename _ _ bodySafe
  unfold letCode
  rw [Ch.Meaning.Safe.Values.app_apply _ _ safe (Safe.lam renamedSafe) valueSafe input,
    Ch.Meaning.Safe.Values.lam_apply _ (Safe.lam renamedSafe) renamedSafe]
  exact Ch.Meaning.Safe.Meaning.rename_at body bodySafe embed.lift renamedSafe _ _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail rest => exact agree rest

theorem thenCode_apply (first second : (context, ty × ty) ⊢ ty × ty)
    (safe : Safe (thenCode first second) Set.univ) (firstSafe : Safe first Set.univ)
    (secondSafe : Safe second Set.univ) (point : (space (.product ty ty)).Carrier)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    meaning (thenCode first second) safe (point, input) =
      meaning second secondSafe (meaning first firstSafe (point, input), input) :=
  letCode_apply first second _ safe firstSafe secondSafe (point, input) input fun _ => rfl

theorem pairPure (total : ty.total = true) : (Ty.product ty ty).total = true :=
  Ch.Meaning.Space.ValueMeasurable.both total total

theorem phasePositionCode_pure (total : ty.total = true) : Pure (phasePositionCode (context := context) (ty := ty)) :=
  Ch.Meaning.Space.ValueMeasurable.both total
    (Ch.Meaning.Space.ValueMeasurable.both total (pairPure total))

theorem phaseMomentumCode_pure (total : ty.total = true) : Pure (phaseMomentumCode (context := context) (ty := ty)) :=
  Ch.Meaning.Space.ValueMeasurable.both total
    (Ch.Meaning.Space.ValueMeasurable.both total (pairPure total))

theorem letCode_pure {target : Ctx} {bound result : Ty} {value : target ⊢ bound}
    {body : (context, bound) ⊢ result} (embed : Renaming context target)
    (boundTotal : bound.total = true) (resultTotal : result.total = true)
    (valuePure : Pure value) (bodyPure : Pure body) : Pure (letCode value body embed) :=
  Ch.Meaning.Space.ValueMeasurable.both
    (Ch.Meaning.Space.ValueMeasurable.both boundTotal
      (Ch.Meaning.Space.ValueMeasurable.both resultTotal
        ((body.admitted_rename _).trans bodyPure))) valuePure

theorem thenCode_pure (total : ty.total = true) {first second : (context, ty × ty) ⊢ ty × ty} (firstPure : Pure first)
    (secondPure : Pure second) : Pure (thenCode first second) :=
  letCode_pure _ (pairPure total) (pairPure total) firstPure secondPure

theorem kickCode_pure (total : ty.total = true) {kicked : (context, ty × ty) ⊢ ty} (kickedPure : Pure kicked) :
    Pure (kickCode kicked) :=
  Ch.Meaning.Space.ValueMeasurable.both (phasePositionCode_pure total) kickedPure

theorem driftCode_pure (total : ty.total = true) {drifted : (context, ty × ty) ⊢ ty} (driftedPure : Pure drifted) :
    Pure (driftCode drifted) :=
  Ch.Meaning.Space.ValueMeasurable.both driftedPure (phaseMomentumCode_pure total)

theorem stepCode_pure (total : ty.total = true) {kicked drifted : (context, ty × ty) ⊢ ty} (kickedPure : Pure kicked)
    (driftedPure : Pure drifted) : Pure (stepCode kicked drifted) :=
  thenCode_pure total (thenCode_pure total (kickCode_pure total kickedPure)
    (driftCode_pure total driftedPure)) (kickCode_pure total kickedPure)

theorem leapfrogCode_pure (total : ty.total = true) {kicked drifted : (context, ty × ty) ⊢ ty} (kickedPure : Pure kicked)
    (driftedPure : Pure drifted) : ∀ count, Pure (leapfrogCode kicked drifted count)
  | 0 => pairPure total
  | count + 1 => thenCode_pure total (leapfrogCode_pure total kickedPure driftedPure count)
      (stepCode_pure total kickedPure driftedPure)

theorem trajectoryCode_pure (total : ty.total = true) {kicked drifted flipped : (context, ty × ty) ⊢ ty}
    (kickedPure : Pure kicked) (driftedPure : Pure drifted) (flippedPure : Pure flipped)
    (count : Nat) : Pure (trajectoryCode kicked drifted flipped count) :=
  letCode_pure _ (pairPure total) (pairPure total)
    (Ch.Meaning.Space.ValueMeasurable.both total total)
    (thenCode_pure total (leapfrogCode_pure total kickedPure driftedPure count)
      (kickCode_pure total flippedPure))

/-- The substeps are Probability's leapfrog substeps for `volume` at the
environment `input`, read at the global meaning through the first-order
carrier of the position: `kicked` adds a measurable impulse at the position to
the momentum, `drifted` adds an odd measurable velocity at the momentum to the
position, and `flipped` negates the momentum. -/
def LeapfrogAt (carrier : FirstOrder ty) (volume : InvariantVolume carrier.space)
    {kicked drifted flipped : (context, ty × ty) ⊢ ty} (kickedSafe : Safe kicked Set.univ)
    (driftedSafe : Safe drifted Set.univ) (flippedSafe : Safe flipped Set.univ)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) : Prop :=
  ∃ impulse velocity : ty.denote base → ty.denote base,
    MeasurableMap carrier.space carrier.space impulse ∧
      MeasurableMap carrier.space carrier.space velocity ∧
      (∀ momentum, velocity (volume.neg momentum) = volume.neg (velocity momentum)) ∧
      (∀ point, toAtomic carrier (meaning kicked kickedSafe (point, input)) =
        volume.add (toAtomic carrier point.2) (impulse (toAtomic carrier point.1))) ∧
      (∀ point, toAtomic carrier (meaning drifted driftedSafe (point, input)) =
        volume.add (toAtomic carrier point.1) (velocity (toAtomic carrier point.2))) ∧
      (∀ point, toAtomic carrier (meaning flipped flippedSafe (point, input)) =
        volume.neg (toAtomic carrier point.2))

end LeapfrogLaw


/-! ### Leapfrog read through the position's carrier -/

section LeapfrogReading

open Ch.Meaning (Safe)
open Ch.Meaning.Safe.Meaning (meaning)
open Ch.Meaning.Space.Types (space)

variable {context : Ctx} {ty : Ty} (carrier : FirstOrder ty) (volume : InvariantVolume carrier.space)
  (input : (Ch.Meaning.Space.Types.environment context).Carrier)

theorem kickCode_apply {kicked : (context, ty × ty) ⊢ ty} (kickedSafe : Safe kicked Set.univ)
    (safe : Safe (kickCode kicked) Set.univ) (point : (space (.product ty ty)).Carrier) :
    meaning (kickCode kicked) safe (point, input) = (point.1, meaning kicked kickedSafe (point, input)) := by
  have varSafe : Safe (.var .head : (context, ty × ty) ⊢ ty × ty) Set.univ := by safe
  have positionSafe : Safe (phasePositionCode (context := context) (ty := ty)) Set.univ := by
    unfold phasePositionCode; safe
  refine (Ch.Meaning.Safe.Rules.pair_apply _ _ safe positionSafe kickedSafe _).trans (Prod.ext ?_ rfl)
  change meaning (Phrase.projectFirst (.var .head)) positionSafe (point, input) = point.1
  erw [Ch.Meaning.Safe.Rules.projectFirst_apply _ positionSafe varSafe,
    Ch.Meaning.Safe.Values.var_apply]
  rfl

theorem driftCode_apply {drifted : (context, ty × ty) ⊢ ty} (driftedSafe : Safe drifted Set.univ)
    (safe : Safe (driftCode drifted) Set.univ) (point : (space (.product ty ty)).Carrier) :
    meaning (driftCode drifted) safe (point, input) = (meaning drifted driftedSafe (point, input), point.2) := by
  have varSafe : Safe (.var .head : (context, ty × ty) ⊢ ty × ty) Set.univ := by safe
  have momentumSafe : Safe (phaseMomentumCode (context := context) (ty := ty)) Set.univ := by
    unfold phaseMomentumCode; safe
  refine (Ch.Meaning.Safe.Rules.pair_apply _ _ safe driftedSafe momentumSafe _).trans (Prod.ext rfl ?_)
  change meaning (Phrase.projectSecond (.var .head)) momentumSafe (point, input) = point.2
  erw [Ch.Meaning.Safe.Rules.projectSecond_apply _ momentumSafe varSafe,
    Ch.Meaning.Safe.Values.var_apply]
  rfl

theorem kickCode_atomic {kicked : (context, ty × ty) ⊢ ty} (kickedSafe : Safe kicked Set.univ)
    (safe : Safe (kickCode kicked) Set.univ) (impulse : ty.denote base → ty.denote base)
    (kicks : ∀ point, toAtomic carrier (meaning kicked kickedSafe (point, input)) =
      volume.add (toAtomic carrier point.2) (impulse (toAtomic carrier point.1)))
    (point : (space (.product ty ty)).Carrier) :
    toAtomic (FirstOrder.product carrier carrier) (meaning (kickCode kicked) safe (point, input)) =
      kick volume impulse (toAtomic (FirstOrder.product carrier carrier) point) := by
  rw [kickCode_apply input kickedSafe safe point]
  change (toAtomic carrier point.1, toAtomic carrier (meaning kicked kickedSafe (point, input))) = _
  rw [kicks]
  rfl

theorem flipCode_atomic {flipped : (context, ty × ty) ⊢ ty} (flippedSafe : Safe flipped Set.univ)
    (safe : Safe (kickCode flipped) Set.univ)
    (flips : ∀ point, toAtomic carrier (meaning flipped flippedSafe (point, input)) =
      volume.neg (toAtomic carrier point.2))
    (point : (space (.product ty ty)).Carrier) :
    toAtomic (FirstOrder.product carrier carrier) (meaning (kickCode flipped) safe (point, input)) =
      flipMomentum volume (toAtomic (FirstOrder.product carrier carrier) point) := by
  rw [kickCode_apply input flippedSafe safe point]
  change (toAtomic carrier point.1, toAtomic carrier (meaning flipped flippedSafe (point, input))) = _
  rw [flips]
  rfl

theorem driftCode_atomic {drifted : (context, ty × ty) ⊢ ty} (driftedSafe : Safe drifted Set.univ)
    (safe : Safe (driftCode drifted) Set.univ) (velocity : ty.denote base → ty.denote base)
    (drifts : ∀ point, toAtomic carrier (meaning drifted driftedSafe (point, input)) =
      volume.add (toAtomic carrier point.1) (velocity (toAtomic carrier point.2)))
    (point : (space (.product ty ty)).Carrier) :
    toAtomic (FirstOrder.product carrier carrier) (meaning (driftCode drifted) safe (point, input)) =
      drift volume velocity (toAtomic (FirstOrder.product carrier carrier) point) := by
  rw [driftCode_apply input driftedSafe safe point]
  change (toAtomic carrier (meaning drifted driftedSafe (point, input)), toAtomic carrier point.2) = _
  rw [drifts]
  rfl

theorem stepCode_atomic {kicked drifted : (context, ty × ty) ⊢ ty} (kickedPure : Pure kicked)
    (driftedPure : Pure drifted) (impulse velocity : ty.denote base → ty.denote base)
    (kicks : ∀ point, toAtomic carrier (meaning kicked (Safe.of_pure kickedPure _) (point, input)) =
      volume.add (toAtomic carrier point.2) (impulse (toAtomic carrier point.1)))
    (drifts : ∀ point, toAtomic carrier (meaning drifted (Safe.of_pure driftedPure _) (point, input)) =
      volume.add (toAtomic carrier point.1) (velocity (toAtomic carrier point.2)))
    (safe : Safe (stepCode kicked drifted) Set.univ) (point : (space (.product ty ty)).Carrier) :
    toAtomic (FirstOrder.product carrier carrier) (meaning (stepCode kicked drifted) safe (point, input)) =
      leapfrogStep volume impulse velocity (toAtomic (FirstOrder.product carrier carrier) point) := by
  have kickSafe := Safe.of_pure (kickCode_pure carrier.total kickedPure) (region := Set.univ)
  have driftSafe := Safe.of_pure (driftCode_pure carrier.total driftedPure) (region := Set.univ)
  have firstSafe := Safe.of_pure (thenCode_pure carrier.total (kickCode_pure carrier.total kickedPure)
    (driftCode_pure carrier.total driftedPure)) (region := Set.univ)
  unfold stepCode
  rw [thenCode_apply _ _ safe firstSafe kickSafe,
    kickCode_atomic carrier volume input _ kickSafe impulse kicks,
    thenCode_apply _ _ firstSafe kickSafe driftSafe,
    driftCode_atomic carrier volume input _ driftSafe velocity drifts,
    kickCode_atomic carrier volume input _ kickSafe impulse kicks]
  rfl

theorem leapfrogCode_atomic {kicked drifted : (context, ty × ty) ⊢ ty} (kickedPure : Pure kicked)
    (driftedPure : Pure drifted) (impulse velocity : ty.denote base → ty.denote base)
    (kicks : ∀ point, toAtomic carrier (meaning kicked (Safe.of_pure kickedPure _) (point, input)) =
      volume.add (toAtomic carrier point.2) (impulse (toAtomic carrier point.1)))
    (drifts : ∀ point, toAtomic carrier (meaning drifted (Safe.of_pure driftedPure _) (point, input)) =
      volume.add (toAtomic carrier point.1) (velocity (toAtomic carrier point.2))) :
    ∀ (count : Nat) (safe : Safe (leapfrogCode kicked drifted count) Set.univ)
      (point : (space (.product ty ty)).Carrier),
      toAtomic (FirstOrder.product carrier carrier)
          (meaning (leapfrogCode kicked drifted count) safe (point, input)) =
        leapfrog volume impulse velocity count (toAtomic (FirstOrder.product carrier carrier) point)
  | 0, safe, point => by
      change toAtomic (FirstOrder.product carrier carrier)
          (meaning (.var .head : (context, ty × ty) ⊢ ty × ty) safe (point, input)) = _
      erw [Ch.Meaning.Safe.Values.var_apply]
      rfl
  | count + 1, safe, point => by
      have previousSafe := Safe.of_pure (leapfrogCode_pure carrier.total kickedPure driftedPure count)
        (region := Set.univ)
      have stepSafe := Safe.of_pure (stepCode_pure carrier.total kickedPure driftedPure)
        (region := Set.univ)
      change toAtomic (FirstOrder.product carrier carrier)
          (meaning (thenCode (leapfrogCode kicked drifted count) (stepCode kicked drifted)) safe
            (point, input)) = _
      rw [thenCode_apply _ _ safe previousSafe stepSafe,
        stepCode_atomic carrier volume input kickedPure driftedPure impulse velocity kicks drifts,
        leapfrogCode_atomic kickedPure driftedPure impulse velocity kicks drifts count]
      rfl

/-- Leapfrog's trajectory at the law: at an environment where the substeps
read as leapfrog's, the trajectory code, carried to the position's carrier, is
`leapfrogIntegrator`'s involution. -/
theorem trajectoryCode_atomic {kicked drifted flipped : (context, ty × ty) ⊢ ty}
    (kickedPure : Pure kicked) (driftedPure : Pure drifted) (flippedPure : Pure flipped)
    {impulse velocity : ty.denote base → ty.denote base}
    (impulseMeasurable : MeasurableMap carrier.space carrier.space impulse)
    (velocityMeasurable : MeasurableMap carrier.space carrier.space velocity)
    (velocityOdd : ∀ momentum, velocity (volume.neg momentum) = volume.neg (velocity momentum))
    (kicks : ∀ point, toAtomic carrier (meaning kicked (Safe.of_pure kickedPure _) (point, input)) =
      volume.add (toAtomic carrier point.2) (impulse (toAtomic carrier point.1)))
    (drifts : ∀ point, toAtomic carrier (meaning drifted (Safe.of_pure driftedPure _) (point, input)) =
      volume.add (toAtomic carrier point.1) (velocity (toAtomic carrier point.2)))
    (flips : ∀ point, toAtomic carrier (meaning flipped (Safe.of_pure flippedPure _) (point, input)) =
      volume.neg (toAtomic carrier point.2))
    (count : Nat) (safe : Safe (trajectoryCode kicked drifted flipped count) Set.univ)
    (momentum position : (space ty).Carrier) :
    toAtomic (FirstOrder.product carrier carrier)
        (meaning (trajectoryCode kicked drifted flipped count) safe (momentum, (position, input))) =
      (leapfrogIntegrator volume impulseMeasurable velocityMeasurable velocityOdd count).trajectory
        (toAtomic carrier position, toAtomic carrier momentum) := by
  have startSafe : Safe (.pair (.var (.tail .head)) (.var .head) :
      (context, ty, ty) ⊢ ty × ty) Set.univ := by safe
  have flipSafe := Safe.of_pure (kickCode_pure carrier.total flippedPure) (region := Set.univ)
  have leapSafe := Safe.of_pure (leapfrogCode_pure carrier.total kickedPure driftedPure count)
    (region := Set.univ)
  have bodySafe := Safe.of_pure (thenCode_pure carrier.total
    (leapfrogCode_pure carrier.total kickedPure driftedPure count) (kickCode_pure carrier.total flippedPure))
    (region := Set.univ)
  unfold trajectoryCode
  rw [letCode_apply _ _ dropTwo safe startSafe bodySafe _ input fun _ => rfl,
    thenCode_apply _ _ bodySafe leapSafe flipSafe,
    flipCode_atomic carrier volume input _ flipSafe flips,
    leapfrogCode_atomic carrier volume input kickedPure driftedPure impulse velocity kicks drifts]
  have positionSafe : Safe (.var (.tail .head) : (context, ty, ty) ⊢ ty) Set.univ := by safe
  have momentumSafe : Safe (.var .head : (context, ty, ty) ⊢ ty) Set.univ := by safe
  erw [Ch.Meaning.Safe.Rules.pair_apply _ _ startSafe positionSafe momentumSafe,
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
  rfl

end LeapfrogReading

/-! ### HMC at the law -/

section Law

open Ch.Meaning (Safe)
open Ch.Meaning.Safe.Meaning (meaning)
open Ch.Meaning.Space.Types (space)
open MCMC.Invariant.Law (invariantAt)
open Density.Law (densityCodeAt codeWeaken)
open Involutive (involutionAt)

variable {context : Ctx} {ty : Ty} {X : Core.Law.QSpace}

/-- The trajectory is, at every encoded environment, an involution of the
phase point that preserves the product of the reference with itself: the
involutive rule's obligations at the momentum. A proposition at the global
meaning, at any context and any position type. -/
def ReversibleAt (encode : Hom X (Ch.Meaning.Space.Types.environment context))
    (reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (space ty)) {trajectory : (context, ty, ty) ⊢ ty × ty}
    (safe : Safe trajectory Set.univ) : Prop :=
  ∀ x, (∀ point, involutionAt safe (encode x) (involutionAt safe (encode x) point) = point) ∧
    Probability.QuasiBorel.SFinite.map (involutionAt safe (encode x))
        (Probability.QuasiBorel.SFinite.product (space ty) (space ty) (reference x, reference x)) =
      Probability.QuasiBorel.SFinite.product (space ty) (space ty) (reference x, reference x)

/-- Leapfrog's trajectory is reversible against Lebesgue volume at every
environment where its substeps read as leapfrog's. The position is the one
first-order type: the volume lives on its standard Borel carrier. -/
theorem leapfrog_reversibleAt (carrier : FirstOrder ty) (volume : InvariantVolume carrier.space)
    {kicked drifted flipped : (context, ty × ty) ⊢ ty} (kickedPure : Pure kicked)
    (driftedPure : Pure drifted) (flippedPure : Pure flipped)
    (reading : ∀ input, LeapfrogAt carrier volume (Safe.of_pure kickedPure _)
      (Safe.of_pure driftedPure _) (Safe.of_pure flippedPure _) input)
    (count : Nat) (encode : Hom X (Ch.Meaning.Space.Types.environment context))
    (safe : Safe (trajectoryCode kicked drifted flipped count) Set.univ) :
    ReversibleAt encode
      (fun _ => Ch.Meaning.FirstOrder.Values.ofMeasure carrier volume.measure volume.finite) safe := by
  intro x
  obtain ⟨impulse, velocity, impulseMeasurable, velocityMeasurable, velocityOdd, kicks, drifts,
    flips⟩ := reading (encode x)
  let integrator := leapfrogIntegrator volume impulseMeasurable velocityMeasurable velocityOdd count
  have conjugate : ∀ point, toAtomic (FirstOrder.product carrier carrier)
      (involutionAt safe (encode x) point) =
        integrator.trajectory (toAtomic carrier point.1, toAtomic carrier point.2) := fun point =>
    trajectoryCode_atomic carrier volume (encode x) kickedPure driftedPure flippedPure
      impulseMeasurable velocityMeasurable velocityOdd kicks drifts flips count safe point.2 point.1
  exact ⟨fun point => Involutive.involutes_of_conjugate carrier carrier safe (encode x)
      integrator.trajectory conjugate integrator.trajectory_involutive point,
    Involutive.preserves_of_conjugate carrier carrier safe (encode x) integrator.trajectory
      integrator.trajectory_measurable conjugate volume.measure volume.measure volume.finite
      volume.finite integrator.referenceInvariant⟩

theorem hmcCode_safeAt {momentum : context ⊢ Prob ty} {targetCode momentumCode : (context, ty) ⊢ Prob ℝ≥0}
    {trajectory : (context, ty, ty) ⊢ ty × ty} (momentumSafe : Safe momentum Set.univ)
    (targetSafe : Safe targetCode Set.univ) (momentumCodeSafe : Safe momentumCode Set.univ)
    (trajectorySafe : Safe trajectory Set.univ) :
    Safe (hmcCode momentum targetCode momentumCode trajectory) Set.univ := by
  unfold hmcCode moveCode jointCode readAt decisionValue
  safe

/-- THE HMC RULE AT THE LAW. Density codes for the target and the momentum
against one reference, and a trajectory that is reversible against the
reference's square (`ReversibleAt`), answer invariance with `hmcCode`: draw a
momentum, run the trajectory, and accept with the Metropolis test on the
joint density. It holds at any context, grade, position type and encoding. -/
@[macro_inline, trust_claim] def hmcAt {encode : Hom X (Ch.Meaning.Space.Types.environment context)}
    {grade : Grade} {target : Code context grade ty}
    {reference : X.Carrier → Probability.QuasiBorel.SFinite.Law (space ty)} (momentum : context ⊢ Prob ty)
    (trajectory : (context, ty, ty) ⊢ ty × ty)
    (trajectorySafe : ∀ region, Safe trajectory region)
    (reversible : ReversibleAt encode reference (trajectorySafe Set.univ))
    (targetDensity : Core.Law.LawAnswer (densityCodeAt encode ty reference) target)
    (momentumDensity : Core.Law.LawAnswer (densityCodeAt encode ty reference) momentum)
    (momentumSafe : Safe momentum Set.univ) :
    Core.Law.LawAnswer (invariantAt encode ty) target :=
  Involutive.Simplify.joinedInvariant
    (Involutive.involutiveAt trajectory targetDensity (fun _ => rfl) (codeWeaken ty momentumDensity)
      (Safe.rename _ _ momentumSafe) (trajectorySafe Set.univ) (fun x => (reversible x).1)
      fun x => (reversible x).2)
    (hmcCode momentum targetDensity.exhibit momentumDensity.exhibit trajectory)
    (hmcCode_safeAt momentumSafe (Reading.codeExhibit_safe targetDensity)
      (Reading.codeExhibit_safe momentumDensity) (trajectorySafe Set.univ))
    (Code.hmcStep_lawJoins momentum targetDensity.exhibit momentumDensity.exhibit trajectory
      trajectorySafe)

end Law


/-- The force at the position of the phase point at the head. -/
def forceAtCode {context : Ctx} {position push : Ty} (force : (context, position) ⊢ push) :
    (context, position × position) ⊢ push :=
  letCode phasePositionCode force (Renaming.weaken _)

/-! ### A real position at the law -/

section RealLaw

variable {context : Ctx} (stepSize : context ⊢ ℝ) (force : (context, ℝ) ⊢ ℝ)

/-- Half the step, the kick's share. -/
def halfStepCode : context ⊢ ℝ := ch% (1 / 2 : ℝ) * stepSize


/-- The kicked momentum `p + (ε/2)·g(x)`. -/
def realKickCode : (context, ℝ × ℝ) ⊢ ℝ :=
  let momentum : (context, ℝ × ℝ) ⊢ ℝ := phaseMomentumCode
  let half : (context, ℝ × ℝ) ⊢ ℝ := (halfStepCode stepSize).weaken _
  let pushed : (context, ℝ × ℝ) ⊢ ℝ := forceAtCode force
  ch% momentum + half * pushed

/-- The drifted position `x + ε·p`. -/
def realDriftCode : (context, ℝ × ℝ) ⊢ ℝ :=
  let position : (context, ℝ × ℝ) ⊢ ℝ := phasePositionCode
  let momentum : (context, ℝ × ℝ) ⊢ ℝ := phaseMomentumCode
  let step : (context, ℝ × ℝ) ⊢ ℝ := stepSize.weaken _
  ch% position + step * momentum

/-- The flipped momentum `-p`. -/
def realFlipCode : (context, ℝ × ℝ) ⊢ ℝ :=
  let momentum : (context, ℝ × ℝ) ⊢ ℝ := phaseMomentumCode
  ch% -momentum

/-- The real trajectory: `count` leapfrog steps at `stepSize` and `force`, then
the flip. -/
def realTrajectoryCode (count : Nat) : (context, ℝ, ℝ) ⊢ ℝ × ℝ :=
  trajectoryCode (realKickCode stepSize force) (realDriftCode stepSize) realFlipCode count

variable {stepSize force}

theorem halfStepCode_pure (stepPure : Pure stepSize) : Pure (halfStepCode stepSize) :=
  Ch.Meaning.Space.ValueMeasurable.both rfl stepPure

theorem forceAtCode_pure (forcePure : Pure force) : Pure (forceAtCode force) :=
  letCode_pure _ rfl rfl
    (phasePositionCode_pure rfl) forcePure

@[safe_rule] theorem halfStepCode_safe {region} (stepSafe : Ch.Meaning.Safe stepSize region) :
    Ch.Meaning.Safe (halfStepCode stepSize) region := by
  unfold halfStepCode; safe

@[safe_rule] theorem forceAtCode_safe {position push : Ty} {pushing : (context, position) ⊢ push}
    (pushingSafe : Ch.Meaning.Safe pushing Set.univ) :
    Ch.Meaning.Safe (forceAtCode pushing) Set.univ :=
  letCode_safe phasePositionCode_safe pushingSafe

theorem realKickCode_pure (stepPure : Pure stepSize) (forcePure : Pure force) :
    Pure (realKickCode stepSize force) :=
  Ch.Meaning.Space.ValueMeasurable.both (phaseMomentumCode_pure rfl)
    (Ch.Meaning.Space.ValueMeasurable.both
      (((halfStepCode stepSize).admitted_rename _).trans (halfStepCode_pure stepPure))
      (forceAtCode_pure forcePure))

theorem realDriftCode_pure (stepPure : Pure stepSize) : Pure (realDriftCode stepSize) :=
  Ch.Meaning.Space.ValueMeasurable.both (phasePositionCode_pure rfl)
    (Ch.Meaning.Space.ValueMeasurable.both ((stepSize.admitted_rename _).trans stepPure)
      (phaseMomentumCode_pure rfl))

theorem realFlipCode_pure : Pure (realFlipCode (context := context)) :=
  phaseMomentumCode_pure rfl

open Ch.Meaning (Safe)
open Ch.Meaning.Safe.Meaning (meaning)
open Ch.Meaning.Space.Types (space)

theorem phaseMomentumCode_apply {ty : Ty} (safe : Safe (phaseMomentumCode (context := context) (ty := ty)) Set.univ)
    (point : (space (.product ty ty)).Carrier)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    meaning phaseMomentumCode safe (point, input) = point.2 := by
  have varSafe : Safe (.var .head : (context, ty × ty) ⊢ ty × ty) Set.univ := by safe
  change meaning (Phrase.projectSecond (.var .head)) safe (point, input) = point.2
  erw [Ch.Meaning.Safe.Rules.projectSecond_apply _ safe varSafe, Ch.Meaning.Safe.Values.var_apply]
  rfl

theorem phasePositionCode_apply {ty : Ty} (safe : Safe (phasePositionCode (context := context) (ty := ty)) Set.univ)
    (point : (space (.product ty ty)).Carrier)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    meaning phasePositionCode safe (point, input) = point.1 := by
  have varSafe : Safe (.var .head : (context, ty × ty) ⊢ ty × ty) Set.univ := by safe
  change meaning (Phrase.projectFirst (.var .head)) safe (point, input) = point.1
  erw [Ch.Meaning.Safe.Rules.projectFirst_apply _ safe varSafe, Ch.Meaning.Safe.Values.var_apply]
  rfl

theorem forceAtCode_apply {position push : Ty} {pushing : (context, position) ⊢ push}
    (pushingSafe : Safe pushing Set.univ) (safe : Safe (forceAtCode pushing) Set.univ)
    (point : (space (.product position position)).Carrier)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    meaning (forceAtCode pushing) safe (point, input) = meaning pushing pushingSafe (point.1, input) := by
  have positionSafe : Safe (phasePositionCode (context := context) (ty := position)) Set.univ := by
    unfold phasePositionCode; safe
  unfold forceAtCode
  rw [letCode_apply _ _ _ safe positionSafe pushingSafe (point, input) input fun _ => rfl,
    phasePositionCode_apply positionSafe point input]

/-- The real substeps read as leapfrog's on the real line at every environment
of any context, with the impulse `x ↦ (ε/2)·g(x)` and the velocity `p ↦ ε·p`.
Their measurability is the force's and the step's global meaning: morphisms out
of the standard Borel real line are measurable. -/
theorem realLeapfrogAt (stepPure : Pure stepSize) (forcePure : Pure force)
    (input : (Ch.Meaning.Space.Types.environment context).Carrier) :
    LeapfrogAt (.real .all) realVolume (Safe.of_pure (realKickCode_pure stepPure forcePure) _)
      (Safe.of_pure (realDriftCode_pure stepPure) _) (Safe.of_pure realFlipCode_pure _) input := by
  have stepSafe : Safe stepSize Set.univ := Safe.of_pure stepPure _
  have forceSafe : Safe force Set.univ := Safe.of_pure forcePure _
  have halfSafe : Safe (halfStepCode stepSize) Set.univ := Safe.of_pure (halfStepCode_pure stepPure) _
  let half := (meaning (halfStepCode stepSize) halfSafe input).val
  let step := (meaning stepSize stepSafe input).val
  let forceHom : Hom (Ch.Meaning.Space.Types.atomic (FirstOrder.real .all))
      (Ch.Meaning.Space.Types.atomic (FirstOrder.real .all)) :=
    Hom.comp (toAtomic (FirstOrder.real .all))
      (Hom.comp (meaning force forceSafe)
        (Probability.QuasiBorel.Space.pair (ofAtomic (FirstOrder.real .all))
          (Hom.constant _ _ input)))
  have forceMeasurable : MeasurableMap (FirstOrder.real .all).space (FirstOrder.real .all).space
      forceHom :=
    Probability.QuasiBorel.Hom.measurable_of_standardBorel_real
      (FirstOrder.real .all).standardBorel forceHom
  refine ⟨fun position => Carrier.Stock.Real.realLift (Dedekind.mul half (forceHom position).val),
    fun momentum => Carrier.Stock.Real.realLift (Dedekind.mul step momentum.val),
    MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
      (measurable_mul (MeasurableMap.constant _ _ _)
        (MeasurableMap.comp (Carrier.Stock.Real.refinedInclusion .all).measurable forceMeasurable)),
    MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
      (MeasurableMap.comp (scale_measurable _) (Carrier.Stock.Real.refinedInclusion .all).measurable),
    fun momentum => congrArg Carrier.Stock.Real.realLift (scale_odd _ momentum.val),
    fun point => ?_, fun point => ?_, fun point => ?_⟩
  · have momentumSafe := Safe.of_pure (phaseMomentumCode_pure (context := context) (ty := .real .all) rfl) Set.univ
    have weakSafe : Safe ((halfStepCode stepSize).weaken (.product (.real .all) (.real .all))) Set.univ :=
      Safe.rename _ _ halfSafe
    have pushedSafe := Safe.of_pure (forceAtCode_pure forcePure) Set.univ
    have productSafe : Safe (ch% ((halfStepCode stepSize).weaken (.product (.real .all) (.real .all))) *
        (forceAtCode force) : (context, ℝ × ℝ) ⊢ ℝ) Set.univ := by safe
    unfold realKickCode
    erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ momentumSafe productSafe,
      Ch.Meaning.Safe.Values.binary_apply _ _ _ _ weakSafe pushedSafe,
      phaseMomentumCode_apply momentumSafe, forceAtCode_apply forceSafe pushedSafe,
      Ch.Meaning.Safe.Meaning.weaken _ halfSafe weakSafe]
    rfl
  · have positionSafe := Safe.of_pure (phasePositionCode_pure (context := context) (ty := .real .all) rfl) Set.univ
    have momentumSafe := Safe.of_pure (phaseMomentumCode_pure (context := context) (ty := .real .all) rfl) Set.univ
    have weakSafe : Safe (stepSize.weaken (.product (.real .all) (.real .all))) Set.univ :=
      Safe.rename _ _ stepSafe
    have productSafe : Safe (ch% (stepSize.weaken (.product (.real .all) (.real .all))) *
        phaseMomentumCode : (context, ℝ × ℝ) ⊢ ℝ) Set.univ := by safe
    unfold realDriftCode
    erw [Ch.Meaning.Safe.Values.binary_apply _ _ _ _ positionSafe productSafe,
      Ch.Meaning.Safe.Values.binary_apply _ _ _ _ weakSafe momentumSafe,
      phasePositionCode_apply positionSafe, phaseMomentumCode_apply momentumSafe,
      Ch.Meaning.Safe.Meaning.weaken _ stepSafe weakSafe]
    rfl
  · have momentumSafe := Safe.of_pure (phaseMomentumCode_pure (context := context) (ty := .real .all) rfl) Set.univ
    unfold realFlipCode
    erw [Ch.Meaning.Safe.Values.unary_apply _ _ _ momentumSafe, phaseMomentumCode_apply momentumSafe]
    rfl

end RealLaw

section RealRule

open Ch.Meaning (Safe)
open MCMC.Invariant.Law (invariantAt)
open Density.Law (densityCodeAt)

variable {context : Ctx} {X : Core.Law.QSpace}

/-- Lebesgue measure on the real line as a law, the reference of both densities. -/
noncomputable abbrev realReference : Probability.QuasiBorel.SFinite.Law (Ch.Meaning.Space.Types.space (.real .all)) :=
  Ch.Meaning.FirstOrder.Values.ofMeasure (.real .all) realVolume.measure realVolume.finite

/-- HMC on a real position at the law: `hmcAt` with `count` real leapfrog
steps at `stepSize` and `force`, then the flip, whose reversibility is
`realLeapfrogAt`. It holds at any context and any encoding. The force is
advisory: it asks nothing of the force beyond purity. The position is the one
first-order type, carrying Lebesgue volume. -/
@[macro_inline, trust_claim] noncomputable def hmcRealAt
    {encode : Hom X (Ch.Meaning.Space.Types.environment context)} {grade : Grade}
    {target : Code context grade (.real .all)} (momentum : context ⊢ Prob ℝ) (stepSize : context ⊢ ℝ)
    (count : Nat) (force : (context, ℝ) ⊢ ℝ) (stepPure : Pure stepSize) (forcePure : Pure force)
    (targetDensity : Core.Law.LawAnswer
      (densityCodeAt encode (.real .all) fun _ => realReference) target)
    (momentumDensity : Core.Law.LawAnswer
      (densityCodeAt encode (.real .all) fun _ => realReference) momentum)
    (momentumSafe : Safe momentum Set.univ) :
    Core.Law.LawAnswer (invariantAt encode (.real .all)) target :=
  hmcAt momentum (realTrajectoryCode stepSize force count)
    (fun _ => Safe.of_pure (trajectoryCode_pure rfl (realKickCode_pure stepPure forcePure)
      (realDriftCode_pure stepPure) realFlipCode_pure count) _)
    (leapfrog_reversibleAt (.real .all) realVolume (realKickCode_pure stepPure forcePure)
      (realDriftCode_pure stepPure) realFlipCode_pure (realLeapfrogAt stepPure forcePure) count
      encode _)
    targetDensity momentumDensity momentumSafe

end RealRule

/-- Scalar Hamiltonian Monte Carlo rule (`InvariantSampler target` on `ℝ`):
augments the position with a draw from `momentum`, runs `count` leapfrog steps
of size `stepSize` using pure force `force`, flips momentum, and applies a
Metropolis accept/reject step leaving `target`'s unnormalized `Measure` law
invariant.

Takes caller-supplied parameters `momentum`, `stepSize`, `count`, and `force`
(purity of `stepSize` and `force` suffices, because `force` need not equal the
true gradient for invariance even though accuracy governs acceptance), plus
subrequest premises `Density target` and `Density momentum` against Lebesgue
measure and `Safe momentum Set.univ`.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule hmc (momentum := ...) (stepSize := ...) (count := n) (force := ...)`,
letting `derive` discharge both densities against stock Lebesgue measure. -/
@[api rules, macro_inline] noncomputable def hmc {α : Type} {source : Space α}
    {environment : FirstOrderContext context} {encoding : Encoding source environment}
    {grade : Grade} {target : Code context grade (.real .all)} (momentum : context ⊢ Prob ℝ)
    (stepSize : context ⊢ ℝ) (count : Nat) (force : (context, ℝ) ⊢ ℝ)
    (stepPure : Pure stepSize) (forcePure : Pure force)
    (targetDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment (.real .all) grade target
      (Kernel.const source realVolume.measure) encoding)
    (momentumDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment (.real .all) .prob
      momentum (Kernel.const source realVolume.measure) encoding)
    (momentumMeaning : Meaning.Safe momentum Set.univ) :
    MCMC.Request.Encoded.InvariantAnswer source environment target encoding :=
  hmcRealAt momentum stepSize count force stepPure forcePure
    (Density.Kernel.codeToLaw targetDensity fun _ => realVolume.finite)
    (Density.Kernel.codeToLaw momentumDensity fun _ => realVolume.finite) momentumMeaning

end RePPL.Inference.MCMC.HMC

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
