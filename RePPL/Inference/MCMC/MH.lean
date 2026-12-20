module
public import RePPL.Api
public import RePPL.Inference.Core.Interpreted
import RePPL.Inference.Density.Template
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.MCMC.Involutive
public import RePPL.Ch.Meaning.Rewrite.Spine
public import RePPL.Inference.MCMC.Hastings
public import RePPL.Inference.MCMC.Invariant.Flux
public import RePPL.Inference.MCMC.Invariant.Bind
public import RePPL.Inference.Density.Kernel
public import RePPL.Inference.MCMC.Reading
public import RePPL.Inference.MCMC.Request

@[expose] public section

/-! The Metropolis–Hastings template: the Hastings template at one step.

One step from a state `x` draws `y` from the proposal `q x`, reads the forward
flux `F(x, y) = q(y ∣ x) · w(x)` and the reverse flux `F(y, x)`, draws a
Uniform `u`, and moves to `y` when `u · F(x, y) < F(y, x)`. Here `w` is the
target's density and `q(y ∣ x)` the proposal's, both against one reference
`ν`. No division appears, so a state of zero flux accepts every move whose
reverse flux is positive, and no reversibility of `q` is assumed.

`hastingsAt` is `Hastings.hastingsInvariant` (`MCMC/Hastings.lean`) at
`Code.hastingsStep`, at any encoding of any context and any state type. Its
premises are density codes at the law (`densityCodeAt`) for the model and for
the proposal at the state beside the parameter, and the acceptance is the
Metropolis acceptance of their flux, which balances it
(`SFinite.hastingsAccept_balanced`). The step's law section is
Metropolis–Hastings of the proposal's (`hastingsStep_sectionLaw`): at an
environment where both density codes are Dirac laws, the fluxes are those
weights, and the Uniform move puts the Metropolis acceptance on the proposal
(`Flux.uniformMove_apply`, `bind_acceptOrStay`). No first-order reading of any
code is used.

`mh` is `hastingsAt` with both encoded density codes read at the law
(`Density.Kernel.codeToLaw`, the proposal's reindexed to the state beside the
parameter). The delivered program is
`Code.hastingsStep` with the density exhibits in its holes:

* the parameter is the proposal `q`, Church code over the state;
* the target's density premise is a `ChurchDensityCodeAnswer` for the target
  model against `ν`, whose exhibit fills `w`;
* the proposal's density premise is a `ChurchDensityCodeAnswer` for `q` over
  the state and the parameters, against `ν` read at the parameters through
  the first projection, whose exhibit fills `q(y ∣ x)`.

The one reference binder is `reference`, `ν`. Its s-finiteness is an
instance binder (`SFiniteReference`), so the call against Lebesgue measure
opens no goal. The answer is indexed by the target model: its exhibit is a
Markov step whose section at every parameter leaves the model's measure
invariant (`invariantRequest`, shared with rejuvenation in
`Templates/Requests.lean`).
-/

set_option autoImplicit false

namespace RePPL.Ch

/-- The reverse flux reads the target's density at the proposal, beneath the
forward flux. -/
def Syntax.Binding.Renaming.hastingsReverseTarget {context : Core.Ctx} {ty : Type.Ty} :
    Renaming (ty :: context) ((.real .nonneg) :: ty :: ty :: context) :=
  Renaming.skip (.real .nonneg) (Renaming.lift (Renaming.weaken ty))

/-- The reverse flux reads the proposal's density at the current state from
the proposal, beneath both of the target's readings. -/
def Syntax.Binding.Renaming.hastingsReverseProposal {context : Core.Ctx} {ty : Type.Ty} :
    Renaming (ty :: ty :: context) ((.real .nonneg) :: (.real .nonneg) :: ty :: ty :: context) :=
  Renaming.extend
    (Renaming.extend
      (Renaming.skip (.real .nonneg)
        (Renaming.skip (.real .nonneg) (Renaming.skip ty (Renaming.weaken ty))))
      (.tail (.tail .head)))
    (.tail (.tail (.tail .head)))

/-- The forward flux `q(y ∣ x) · w(x)` over the proposal `y` above the current
state `x`: the target's density code read at `x`, then the proposal's density
code read at `y` from `x`, then their product. -/
def Syntax.Core.Code.hastingsFlux {context : Ctx} {ty : Type.Ty}
    (targetDensity : (context, ty) ⊢ Prob ℝ≥0) (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (context, ty, ty) ⊢ Prob ℝ≥0 :=
  ch% do
    let target ← targetDensity.weaken ty
    let proposal ← proposalDensity.weaken (.real .nonneg)
    return proposal * target

/-- The reverse flux `q(x ∣ y) · w(y)` beneath the forward flux: the same
product, read with the proposal and the current state exchanged. -/
def Syntax.Core.Code.hastingsReverse {context : Ctx} {ty : Type.Ty}
    (targetDensity : (context, ty) ⊢ Prob ℝ≥0) (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (context, ty, ty, ℝ≥0) ⊢ Prob ℝ≥0 :=
  ch% do
    let target ← targetDensity.rename Binding.Renaming.hastingsReverseTarget
    let proposal ← proposalDensity.rename Binding.Renaming.hastingsReverseProposal
    return proposal * target

/-- Move to the proposal when `u · F(x, y) < F(y, x)`, and otherwise stay. The
context holds `u`, the reverse flux, the forward flux, the proposal and the
current state, in that order. -/
def Syntax.Core.Code.hastingsMove {context : Ctx} {ty : Type.Ty} :
    (context, ty, ty, ℝ≥0, ℝ≥0, 𝕀) ⊢ ty :=
  ch% original, proposed, forward, reverse, draw ⊢
    if toReal draw * toReal forward < toReal reverse then proposed else original

/-- One Metropolis–Hastings step from the state at `.head`, with the proposal
and both densities as holes: draw the proposal, read both fluxes, and move on
a Uniform draw. It is the program `mh` delivers. -/
def Syntax.Core.Code.hastingsStep {context : Ctx} {ty : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (targetDensity : (context, ty) ⊢ Prob ℝ≥0)
    (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) : (context, ty) ⊢ Prob ty :=
  ch% do
    let proposed ← proposal
    let forward ← Code.hastingsFlux targetDensity proposalDensity
    let reverse ← Code.hastingsReverse targetDensity proposalDensity
    let draw ← uniform
    return Code.hastingsMove

/-- The swap of the proposal above the current state. -/
def Syntax.Core.Val.swap {context : Ctx} {ty : Type.Ty} :
    Val (ty :: ty :: context) (.product ty ty) :=
  ch% original, proposed ⊢ (proposed, original)

theorem Syntax.Core.Val.swap_pure {context : Ctx} {ty : Type.Ty} (total : ty.total = true) :
    Pure (Val.swap (context := context) (ty := ty)) := by
  change Phrase.admitted _ = true
  simp_all [Val.swap, Phrase.admitted]

/-- Code read through one renaming, then substituted, is the code read through
another renaming when the substitution sends each variable the first reads to
the variable the second names. -/
theorem Syntax.Core.Phrase.subst_rename_var {source middle target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (first : Binding.Renaming source middle)
    (substitution : Binding.Substitution middle target) (second : Binding.Renaming source target)
    (reads : ∀ {ty : Type.Ty} (boundVar : Var source ty),
      substitution (first boundVar) = .var (second boundVar)) :
    (phrase.rename first).subst substitution = phrase.rename second := by
  have same : @Binding.Substitution.preRename source middle target first substitution =
      @Binding.Substitution.ofRenaming source target second := by
    funext ty boundVar
    exact reads boundVar
  rw [Phrase.subst_rename, same, Phrase.subst_ofRenaming]

/-- The involutive body at the swap, with its spine simplified after the
proposal and the forward flux, is the Hastings step for every proposal and
both density codes. The swapped pair and its projections are inlined, so the
reverse flux reads the densities through the Hastings renamings. -/
theorem Syntax.Core.Code.hastingsStep_eq {context : Ctx} {ty : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (targetDensity : (context, ty) ⊢ Prob ℝ≥0)
    (proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0) :
    (RePPL.Inference.MCMC.Involutive.involutive.body proposal Val.swap targetDensity
          proposalDensity).spineAfter
        2 = Code.hastingsStep proposal targetDensity proposalDensity := by
  rw [Code.involutiveStep_eq]
  refine congr
    (congrArg
      (fun (target : (context, ty, ty, ℝ≥0) ⊢ Prob ℝ≥0) (auxiliary : (context, ty, ty, ℝ≥0, ℝ≥0) ⊢ Prob ℝ≥0) =>
        Phrase.bind proposal
          (.bind (Code.hastingsFlux targetDensity proposalDensity)
            (.bind
              (.bind target (.bind auxiliary (.ret (.mul rfl (.var .head) (.var (.tail .head))))))
              (.bind Uniform (.ret Code.hastingsMove)))))
      ?_)
    ?_
  all_goals
    refine Phrase.subst_rename_var _ _ _ _ fun boundVar => ?_
    rcases boundVar with _ | _ | _ <;> rfl

end RePPL.Ch

namespace RePPL.Inference.MCMC.MH

theorem swap_measurable {context : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (environment : Ch.Carrier.Space.FirstOrderContext context) (result : Ch.Syntax.FirstOrder ty) :
    Ch.Meaning.Space.ValueMeasurable
      (Ch.Carrier.Space.FirstOrderContext.cons result
        (Ch.Carrier.Space.FirstOrderContext.cons result environment))
      (Ch.Syntax.FirstOrder.product result result) Ch.Syntax.Core.Val.swap
      (Ch.Syntax.Core.Val.swap_pure result.total) := by
  intro set
  exact Ch.Meaning.Space.ValueMeasurable.pair (Ch.Meaning.Space.ValueMeasurable.var _ .head)
    (Ch.Meaning.Space.ValueMeasurable.var _ (.tail .head))

end RePPL.Inference.MCMC.MH

namespace RePPL.Ch

end RePPL.Ch

namespace RePPL.Inference.MCMC.MH

open Probability.Measure
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base

/-- The swap's involution exchanges the proposal and the current state. -/
theorem involutionMap_swap {context : Ctx} {ty : Ty}
    (pure : Pure (Val.swap (context := context) (ty := ty))) (input : Env base context)
    (point : ty.denote base × ty.denote base) :
    Involutive.involutionMap Val.swap pure input point = (point.2, point.1) := by
  simp only [Involutive.involutionMap, Val.swap, phrase_eval, Var.get]

section Reading

open Probability Probability.QuasiBorel
open Probability.Real.Construction
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Ch.Meaning.Safe.Meaning (meaning bind_embed_everywhere)
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.MetropolisHastings (bind_acceptOrStay)
open Probability.Real (NNReal ENNReal)
open RePPL.Inference.MCMC.Reading (product_law)

variable {context : Ctx} {ty : Ty}

theorem hastingsFlux_safe {targetDensity : (context, ty) ⊢ Prob ℝ≥0}
    {proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0}
    (targetSafe : Ch.Meaning.Safe targetDensity Measure.Set.univ)
    (densitySafe : Ch.Meaning.Safe proposalDensity Measure.Set.univ) :
    Ch.Meaning.Safe (Code.hastingsFlux targetDensity proposalDensity) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ targetSafe)
    (Safe.bind (Safe.rename _ _ densitySafe) (Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _))))

theorem hastingsReverse_safe {targetDensity : (context, ty) ⊢ Prob ℝ≥0}
    {proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0}
    (targetSafe : Ch.Meaning.Safe targetDensity Measure.Set.univ)
    (densitySafe : Ch.Meaning.Safe proposalDensity Measure.Set.univ) :
    Ch.Meaning.Safe (Code.hastingsReverse targetDensity proposalDensity) Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ targetSafe)
    (Safe.bind (Safe.rename _ _ densitySafe) (Safe.ret (Safe.binary _ (Safe.var _) (Safe.var _))))

theorem hastingsMove_safe : Ch.Meaning.Safe (Code.hastingsMove (context := context) (ty := ty)) Measure.Set.univ :=
  Safe.ite (Safe.binary _ (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.unary _ (Safe.var _)))
    (Safe.unary _ (Safe.var _))) (Safe.var _) (Safe.var _)

theorem hastingsStep_safe {proposal : (context, ty) ⊢ Prob ty}
    {targetDensity : (context, ty) ⊢ Prob ℝ≥0} {proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0}
    (proposalSafe : Ch.Meaning.Safe proposal Measure.Set.univ)
    (targetSafe : Ch.Meaning.Safe targetDensity Measure.Set.univ)
    (densitySafe : Ch.Meaning.Safe proposalDensity Measure.Set.univ) :
    Ch.Meaning.Safe (Code.hastingsStep proposal targetDensity proposalDensity) Measure.Set.univ :=
  Safe.bind proposalSafe (Safe.bind (hastingsFlux_safe targetSafe densitySafe)
    (Safe.bind (hastingsReverse_safe targetSafe densitySafe)
      (Safe.bind (Safe.prim _ Safe.argsNil) (Safe.ret hastingsMove_safe))))

open Classical in
/-- The move at a draw, both fluxes, a proposal and a current state. -/
theorem hastingsMove_apply (moveSafe : Ch.Meaning.Safe (Code.hastingsMove (context := context) (ty := ty))
      Measure.Set.univ)
    (draw : (space (.real .unitInterval)).Carrier) (reverse forward : NNReal)
    (proposed current : (space ty).Carrier) (input : (environment context).Carrier) :
    meaning Code.hastingsMove moveSafe (draw, reverse, forward, proposed, current, input) =
      if Dedekind.lt (Dedekind.mul draw.val (NNReal.toReal forward)) (NNReal.toReal reverse) then
        proposed
      else current := by
  unfold Code.hastingsMove
  rw [Ch.Meaning.Safe.Values.ite_apply _ _ _ moveSafe
      (Safe.binary _ (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.unary _ (Safe.var _)))
        (Safe.unary _ (Safe.var _))) (Safe.var _) (Safe.var _),
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _
      (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.unary _ (Safe.var _)))
      (Safe.unary _ (Safe.var _)),
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _ (Safe.unary _ (Safe.var _))
      (Safe.unary _ (Safe.var _)),
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _),
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _),
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _), Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply]
  rw [Bool.cond_eq_ite]
  congr 1
  change (Measure.boolIndicator (fun value => Dedekind.lt value _) _ = true) = _
  simp only [Measure.boolIndicator, decide_eq_true_eq]
  rfl

/-- LAW READING. At an environment where both density codes are Dirac laws,
the Hastings step's law section is Metropolis–Hastings of the proposal's law
section, with the Metropolis acceptance of the flux of the weights they are
Dirac at. It holds at any context and any state type. -/
theorem hastingsStep_sectionLaw {proposal : (context, ty) ⊢ Prob ty}
    {targetDensity : (context, ty) ⊢ Prob ℝ≥0} {proposalDensity : (context, ty, ty) ⊢ Prob ℝ≥0}
    (proposalSafe : Ch.Meaning.Safe proposal Measure.Set.univ)
    (targetSafe : Ch.Meaning.Safe targetDensity Measure.Set.univ)
    (densitySafe : Ch.Meaning.Safe proposalDensity Measure.Set.univ)
    (stepSafe : Ch.Meaning.Safe (Code.hastingsStep proposal targetDensity proposalDensity) Measure.Set.univ)
    (input : (environment context).Carrier)
    (target : Hom (space ty) SFinite.weightSpace)
    (density : Hom (Space.product (space ty) (space ty)) SFinite.weightSpace)
    (targets : ∀ point, ∃ weight : NNReal,
      meaning targetDensity targetSafe (point, input) =
          Laws.unit .prob (space (.real .nonneg)) weight ∧
        Probability.Real.ENNReal.finite weight = target point)
    (proposes : ∀ point next, ∃ weight : NNReal,
      meaning proposalDensity densitySafe (next, point, input) =
          Laws.unit .prob (space (.real .nonneg)) weight ∧
        Probability.Real.ENNReal.finite weight = density (point, next)) :
    sectionLaw (Hom.comp (Laws.embed .prob (space ty))
        (meaning (Code.hastingsStep proposal targetDensity proposalDensity) stepSafe)) input =
      SFinite.metropolisHastings
        (sectionLaw (Hom.comp (Laws.embed .prob (space ty)) (meaning proposal proposalSafe)) input)
        (SFinite.hastingsAccept (SFinite.fluxDensity target density)) := by
  have fluxSafe := hastingsFlux_safe targetSafe densitySafe
  have reverseSafe := hastingsReverse_safe targetSafe densitySafe
  have drawSafe : Ch.Meaning.Safe (Phrase.bind (Uniform : Code ((.real .nonneg) :: (.real .nonneg) :: ty :: ty :: context) .prob _)
      (Phrase.ret Code.hastingsMove)) Measure.Set.univ :=
    Safe.bind (Safe.prim _ Safe.argsNil) (Safe.ret hastingsMove_safe)
  have afterReverse := Safe.bind reverseSafe drawSafe
  have afterFlux := Safe.bind fluxSafe afterReverse
  apply Hom.ext
  intro point
  change Laws.embed .prob (space ty)
    (meaning (Code.hastingsStep proposal targetDensity proposalDensity) stepSafe (point, input)) = _
  unfold Code.hastingsStep
  erw [bind_embed_everywhere _ _ stepSafe proposalSafe afterFlux]
  refine bind_acceptOrStay
    (sectionLaw (Hom.comp (Laws.embed .prob (space ty)) (meaning proposal proposalSafe)) input)
    (SFinite.hastingsAccept (SFinite.fluxDensity target density)) point _ ?_
  intro next set setMeasurable
  obtain ⟨outer, outerAt, outerIs⟩ := targets point
  obtain ⟨inner, innerAt, innerIs⟩ := proposes point next
  obtain ⟨backOuter, backOuterAt, backOuterIs⟩ := targets next
  obtain ⟨backInner, backInnerAt, backInnerIs⟩ := proposes next point
  have forward : Laws.embed .prob (space (.real .nonneg))
      (meaning (Code.hastingsFlux targetDensity proposalDensity) fluxSafe (next, point, input)) =
        SFinite.pure _ (NNReal.mul inner outer) :=
    product_law (Safe.rename _ _ targetSafe) (Safe.rename _ _ densitySafe) fluxSafe _ outer inner
      ((Ch.Meaning.Safe.Meaning.weaken _ targetSafe _ next (point, input)).trans outerAt)
      ((Ch.Meaning.Safe.Meaning.weaken (bound := .real .nonneg) _ densitySafe _ outer
        (next, point, input)).trans innerAt)
  have backward : Laws.embed .prob (space (.real .nonneg))
      (meaning (Code.hastingsReverse targetDensity proposalDensity) reverseSafe
        (NNReal.mul inner outer, next, point, input)) =
        SFinite.pure _ (NNReal.mul backInner backOuter) :=
    product_law (Safe.rename _ _ targetSafe) (Safe.rename _ _ densitySafe) reverseSafe _
      backOuter backInner
      ((Ch.Meaning.Safe.Meaning.rename_at _ targetSafe
        Syntax.Binding.Renaming.hastingsReverseTarget (Safe.rename _ _ targetSafe) _
        (next, input) fun boundVar => by rcases boundVar with _ | _ <;> rfl).trans backOuterAt)
      ((Ch.Meaning.Safe.Meaning.rename_at _ densitySafe
        Syntax.Binding.Renaming.hastingsReverseProposal (Safe.rename _ _ densitySafe) _
        (point, next, input) fun boundVar => by rcases boundVar with _ | _ | _ <;> rfl).trans
        backInnerAt)
  change (Laws.embed .prob (space ty) (meaning _ afterFlux (next, point, input))).val set = _
  erw [bind_embed_everywhere _ _ afterFlux fluxSafe afterReverse, forward, SFinite.pure_bind]
  change (Laws.embed .prob (space ty)
    (meaning _ afterReverse (NNReal.mul inner outer, next, point, input))).val set = _
  erw [bind_embed_everywhere _ _ afterReverse reverseSafe drawSafe, backward, SFinite.pure_bind]
  change (Laws.embed .prob (space ty) (meaning _ drawSafe
    (NNReal.mul backInner backOuter, NNReal.mul inner outer, next, point, input))).val set = _
  erw [bind_embed_everywhere _ _ drawSafe (Safe.prim _ Safe.argsNil) (Safe.ret hastingsMove_safe)]
  have drawn : SFinite.bind
      (Laws.embed .prob (space (.real .unitInterval))
        (meaning (Uniform : Code ((.real .nonneg) :: (.real .nonneg) :: ty :: ty :: context) .prob
            (.real .unitInterval))
          (Safe.prim _ Safe.argsNil)
          (NNReal.mul backInner backOuter, NNReal.mul inner outer, next, point, input)))
      (Hom.comp (Laws.embed .prob (space ty))
        (Hom.comp (meaning (Phrase.ret Code.hastingsMove) (Safe.ret hastingsMove_safe))
          (Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval))
              (environment ((.real .nonneg) :: (.real .nonneg) :: ty :: ty :: context))
              (NNReal.mul backInner backOuter, NNReal.mul inner outer, next, point, input))))) =
      SFinite.map
        (Hom.comp (meaning Code.hastingsMove hastingsMove_safe)
          (Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval))
              (environment ((.real .nonneg) :: (.real .nonneg) :: ty :: ty :: context))
              (NNReal.mul backInner backOuter, NNReal.mul inner outer, next, point, input))))
        (SFinite.ofProbability Space.Primitive.uniformLaw) :=
    SFinite.bind_congr
      (by
        show Laws.embed .prob (space (.real .unitInterval))
          (meaning (context := (.real .nonneg) :: (.real .nonneg) :: ty :: ty :: context)
            (Phrase.prim Prim.uniform Phrase.argsNil) (Safe.prim _ Safe.argsNil)
            (NNReal.mul backInner backOuter, NNReal.mul inner outer, next, point, input)) = _
        rw [Ch.Meaning.Safe.Rules.prim_apply _ _ _ Safe.argsNil]
        rfl)
      fun draw =>
        (congrArg (Laws.embed .prob (space ty))
          (Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ hastingsMove_safe _)).trans
          (Ch.Meaning.Space.Laws.embed_unit .prob _)
  refine (congrArg (fun law : SFinite.Law (space ty) => law.val set) drawn).trans ?_
  have forwardFlux : SFinite.fluxDensity target density (point, next) =
      ENNReal.finite (NNReal.mul inner outer) := by
    rw [← ENNReal.finite_mul_finite, innerIs, outerIs]
    rfl
  have backwardFlux : SFinite.fluxDensity target density (next, point) =
      ENNReal.finite (NNReal.mul backInner backOuter) := by
    rw [← ENNReal.finite_mul_finite, backInnerIs, backOuterIs]
    rfl
  have accepts : SFinite.hastingsAccept (SFinite.fluxDensity target density) (point, next) =
      Probability.Inference.metropolisAccept
        (fun value : (space (.real .all)).Carrier => value.val)
        (Space.Operations.unaryValue (UnaryOp.widen (d := .nonneg) (e := .all) (by decide)) (NNReal.mul inner outer),
          Space.Operations.unaryValue (UnaryOp.widen (d := .nonneg) (e := .all) (by decide)) (NNReal.mul backInner backOuter)) := by
    unfold SFinite.hastingsAccept Probability.Inference.involutiveAccept
      Probability.Inference.metropolisAccept
    dsimp only [Hom.apply] at forwardFlux backwardFlux ⊢
    rw [forwardFlux, backwardFlux]
    rfl
  rw [accepts]
  exact MCMC.Invariant.Flux.uniformMove_apply _ next point _ _
    (fun draw => by
      show meaning (Code.hastingsMove (context := context) (ty := ty)) hastingsMove_safe
        (draw, NNReal.mul backInner backOuter, NNReal.mul inner outer, next, point, input) = _
      rw [hastingsMove_apply]
      rfl)
    @setMeasurable

end Reading

section Law

open Probability Probability.QuasiBorel
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open Ch.Meaning.Safe.Meaning (meaning)
open Ch.Carrier.Space
open Ch.Meaning.Space.Comparison (toAtomic)
open MCMC.Invariant.Law (sectionLaw invariantAt)
open Density.Kernel (codeToLaw lawReference)
open Density.Law (densityCodeAt codeReindex sectionWeight)
open MCMC.Invariant.MetropolisHastings (pairWeight)
open Weighted.Law (extendEncoding)
open Exact.Encoded (lawEncoding atomicExtension lawEncoding_extend)
open Probability.Real (NNReal ENNReal)

section At

variable {context : Ctx} {current : Ty} {grade : Grade} {X : Core.Law.QSpace}

/-- Metropolis–Hastings at the law: the Hastings template at
`Code.hastingsStep`, at any encoding of any context and any state type. The
target's density code against a reference, and the proposal's density code
against the same reference read at the parameter beneath the state, fill the
step's holes; the acceptance is the Metropolis acceptance of their flux. -/
@[macro_inline, trust_claim] def hastingsAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space current)}
    {proposalReference : (Space.product (space current) X).Carrier → SFinite.Law (space current)}
    {model : Code context grade current} {proposal : (context, current) ⊢ Prob current}
    (targetDensity : Core.Law.LawAnswer (densityCodeAt encode current reference) model)
    (sameReference : ∀ point, proposalReference point = reference point.2)
    (proposalDensity : Core.Law.LawAnswer
      (densityCodeAt (extendEncoding current encode) current proposalReference) proposal)
    (proposalSafe : Ch.Meaning.Safe proposal Measure.Set.univ) :
    Core.Law.LawAnswer (invariantAt encode current) model :=
  Hastings.hastingsInvariant
    (step := Code.hastingsStep proposal targetDensity.exhibit proposalDensity.exhibit)
    targetDensity sameReference proposalDensity
    (hastingsStep_safe proposalSafe (Reading.codeExhibit_safe targetDensity)
      (Reading.codeExhibit_safe proposalDensity))
    (fun x => SFinite.hastingsAccept
      (SFinite.fluxDensity (sectionWeight targetDensity.witness x)
        (pairWeight proposalDensity.witness x)))
    (fun x => by
      obtain ⟨_, proposalTarget⟩ := (Core.Law.sem_churchLaw_iff _ _).mp proposalDensity.denotation
      rw [proposalTarget]
      refine hastingsStep_sectionLaw proposalSafe (Reading.codeExhibit_safe targetDensity)
        (Reading.codeExhibit_safe proposalDensity) _ (encode x) _ _
        (fun point => ?_) (fun point next => ?_)
      · obtain ⟨_, realized⟩ := targetDensity.realization
        exact realized x point
      · obtain ⟨_, realized⟩ := proposalDensity.realization
        exact realized (point, x) next)
    (fun x => SFinite.hastingsAccept_balanced _ fun pair => by
      obtain ⟨first, second⟩ := pair
      obtain ⟨_, targetRealized⟩ := targetDensity.realization
      obtain ⟨_, proposalRealized⟩ := proposalDensity.realization
      obtain ⟨outer, _, outerIs⟩ := targetRealized x first
      obtain ⟨inner, _, innerIs⟩ := proposalRealized (first, x) second
      have flux : SFinite.fluxDensity (sectionWeight targetDensity.witness x)
          (pairWeight proposalDensity.witness x) (first, second) =
            ENNReal.finite (NNReal.mul inner outer) := by
        rw [← ENNReal.finite_mul_finite, innerIs, outerIs]
        rfl
      rw [flux]
      exact ENNReal.ofReal_toReal_finite _)

/-- Metropolis–Hastings at the law from scalar densities: `hastingsAt` with
each scalar returned as its density code. -/
@[macro_inline] def mhAt {encode : Hom X (environment context)}
    {reference : X.Carrier → SFinite.Law (space current)}
    {model : Code context grade current} {proposal : (context, current) ⊢ Prob current}
    (targetDensity : Core.Law.LawAnswer
      (Density.Law.densityAt encode current reference) model)
    (proposalDensity : Core.Law.LawAnswer
      (Density.Law.densityAt (extendEncoding current encode) current
        fun point => reference point.2) proposal)
    (proposalSafe : Ch.Meaning.Safe proposal Measure.Set.univ) :
    Core.Law.LawAnswer (invariantAt encode current) model :=
  hastingsAt (Density.Law.scalarToCode targetDensity) (fun _ => rfl)
    (Density.Law.scalarToCode proposalDensity) proposalSafe

end At

variable {α : Type} {source : Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {ty : Ty} {stateType : Ch.Syntax.FirstOrder ty}
  {encoding : Exact.Encoded.Encoding source environment} {grade : Grade}
  {model : Code context grade ty} {proposal : (context, ty) ⊢ Prob ty}
  {reference : Kernel source stateType.space}
  {proposalReference : Kernel (Measure.Space.product source stateType.space) stateType.space}

/-- The target's density code at the law. -/
@[reducible, trust_claim] noncomputable def lawTarget
    [referenceFinite : Weighted.Answer.SFiniteReference reference]
    (targetDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment stateType grade
      model reference encoding) :=
  codeToLaw targetDensity referenceFinite.finite

/-- The proposal's density code at the law, at a state beside a parameter. -/
@[reducible, trust_claim] noncomputable def lawProposal
    [referenceFinite : Weighted.Answer.SFiniteReference reference]
    (sameReference : ∀ parameter state, proposalReference (parameter, state) = reference parameter)
    (proposalDensity : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source stateType.space) (FirstOrderContext.cons stateType environment)
      stateType .prob proposal proposalReference
      (Exact.Encoded.Encoding.extend stateType (inner := encoding))) :=
  codeReindex (atomicExtension stateType)
    (encode' := extendEncoding ty (lawEncoding encoding.measurable))
    (lawEncoding_extend stateType encoding)
    (codeToLaw proposalDensity fun point =>
      sameReference point.1 point.2 ▸ referenceFinite.finite point.1)

/-- Metropolis–Hastings from the encoded density answers `derive` delivers:
`hastingsAt` with both density codes read at the law. -/
@[macro_inline, trust_claim] noncomputable def hastingsLaw
    [referenceFinite : Weighted.Answer.SFiniteReference reference]
    (sameReference : ∀ parameter state, proposalReference (parameter, state) = reference parameter)
    (targetDensity : Exact.Encoded.ChurchDensityCodeAnswer source environment stateType grade
      model reference encoding)
    (proposalDensity : Exact.Encoded.ChurchDensityCodeAnswer
      (Measure.Space.product source stateType.space) (FirstOrderContext.cons stateType environment)
      stateType .prob proposal proposalReference
      (Exact.Encoded.Encoding.extend stateType (inner := encoding)))
    (proposalMeaning : Ch.Meaning.Safe proposal Measure.Set.univ) :
    Core.Law.LawAnswer
      (MCMC.Invariant.Law.invariantAt (lawEncoding encoding.measurable) ty) model :=
  hastingsAt (lawTarget targetDensity)
    (fun point => by
      change lawReference stateType proposalReference _ (point.2, toAtomic stateType point.1) =
        lawReference stateType reference _ point.2
      have congruent : ∀ {first second : Measure.Measure stateType.space} (same : first = second)
          (firstFinite : Measure.Measure.SFinite first)
          (secondFinite : Measure.Measure.SFinite second),
          Ch.Meaning.FirstOrder.Values.ofMeasure stateType first firstFinite =
            Ch.Meaning.FirstOrder.Values.ofMeasure stateType second secondFinite := by
        intro _ _ same _ _
        subst same
        rfl
      exact congruent (sameReference point.2 (toAtomic stateType point.1)) _ _)
    (lawProposal sameReference proposalDensity) proposalMeaning

end Law


/-- Metropolis-Hastings rule (`InvariantSampler model`): proposes `x' ← proposal x`
and accepts with the Hastings ratio using exact densities of `model` and
`proposal` against a shared s-finite reference measure `reference`, delivering
normalized `Prob` transition code that leaves `model`'s (possibly unnormalized)
`Measure` law invariant.

Takes explicit parameter `proposal : X ⊢ Prob X` (and optional `reference`),
produces subrequests `Density model reference`, `Density proposal reference`,
and `Interpreted proposal`, and discharges `[SFiniteReference reference]` by
typeclass search. Invariance implies no convergence-rate claim.

Surface usage inside `request k : InvariantSampler model := by`:
`apply_rule mh (proposal := myProposal)`, letting `derive` supply the densities
against the stock reference measure automatically. -/
algorithm mh {X} {model : X} : MCMC.Request.InvariantSampler model where
  parameters (proposal : X ⊢ Prob X) {reference : Measure X}
  premises (targetDensity : Exact.Requests.Density model reference)
              (proposalDensity : Exact.Requests.Density proposal reference)
              (proposalMeaning : Core.Interpreted proposal)
  obligations [referenceFinite : Weighted.Answer.SFiniteReference reference]
  contract from hastingsLaw (fun _ _ => rfl) targetDensity proposalDensity proposalMeaning

attribute [api rules] mh

end RePPL.Inference.MCMC.MH
