module

public import RePPL.Ch.Syntax.Core
public import RePPL.Inference.MCMC.Invariant.MetropolisHastings
meta import Trust.Claim

@[expose] public section

/-!
# A Metropolis–Hastings step with a real flux, at the law

`Code.fluxStep proposal flux` proposes a successor, draws a Uniform `u`, and
moves when `u · F(x, y) < F(y, x)`, where the flux `F` is a pure real value
that reads the proposal at `.head` and the current state beneath it.

Its law reading (`fluxStep_sectionLaw`): at every environment, the step's law
section is `SFinite.metropolisHastings` of the proposal's law section, with the
Metropolis acceptance of the flux read there (`fluxAccept`). It holds at any
context and any state type: the step is read only through the mass it puts on
measurable sets, which is the Uniform's mass of the move event
(`uniformMove_apply`), weighed after the proposal (`bind_acceptOrStay`).
-/

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Invariant.Flux

open Ch.Syntax

/-- The reverse flux reads the current state as the proposal and the proposal as
the current state, beneath the Uniform binder. -/
def _root_.RePPL.Ch.Syntax.Binding.Renaming.fluxReverse {context : Core.Ctx} {ty : Type.Ty} :
    Binding.Renaming (ty :: ty :: context) ((.real .unitInterval) :: ty :: ty :: context)
  | _, .head => .tail (.tail .head)
  | _, .tail .head => .tail .head
  | _, .tail (.tail boundVar) => .tail (.tail (.tail boundVar))

/-- Move to the proposal when `u · F(x, y) < F(y, x)`, and otherwise stay. The
flux reads the proposal at `.head` and the current state beneath it. -/
def _root_.RePPL.Ch.Syntax.Core.Code.fluxMove {context : Core.Ctx} {ty : Type.Ty}
    (flux : (context, ty, ty) ⊢ ℝ) : (context, ty, ty, 𝕀) ⊢ ty :=
  ch% current, proposed, draw ⊢
    if toReal draw * (flux.rename (Binding.Renaming.weaken (.real .unitInterval))) <
        (flux.rename Binding.Renaming.fluxReverse)
      then proposed else current

/-- One Metropolis–Hastings step with a pure flux: propose, draw a Uniform, then
move or stay. -/
def _root_.RePPL.Ch.Syntax.Core.Code.fluxStep {context : Core.Ctx} {ty : Type.Ty}
    (proposal : (context, ty) ⊢ Prob ty) (flux : (context, ty, ty) ⊢ ℝ) : (context, ty) ⊢ Prob ty :=
  ch% do
    let proposed ← proposal
    let draw ← uniform
    return Core.Code.fluxMove flux

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Safe.Meaning Ch.Meaning.Space.Types Ch.Meaning.Space.Monad
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.MetropolisHastings (bind_acceptOrStay)
open Probability.Measure (ennrealIndicator ENNRealMeasurable boolIndicator)
open Probability.Real.Construction

/-- The Metropolis acceptance of a real flux on pairs: the Uniform mass of
`u · F(x, y) < F(y, x)`. -/
noncomputable def fluxAccept {S : Core.Law.QSpace}
    (flux : Hom (Space.product S S) (space (.real .all))) :
    Hom (Space.product S S) SFinite.weightSpace where
  toFun := fun pair =>
    Probability.Inference.involutiveAccept (fun pair => (pair.2, pair.1))
      (fun pair => (flux pair).val) pair
  map_random := by
    intro random accepted
    exact ((Probability.Inference.metropolisAccept_measurable
      (weight := fun value : (space (.real .all)).Carrier => value.val)
      (Measure.Space.comap_map Subtype.val Measure.Real.borel)).comp
        (Measure.Space.pair_measurable (flux.map_random accepted)
          (flux.map_random ((Space.swap S S).map_random accepted)))).measurableMap

/-- A flux at one environment, as a real weight on a state and a successor. -/
noncomputable def fluxSection {context : Ctx} {current : Ty}
    (flux : Val (current :: current :: context) (.real .all))
    (fluxSafe : Safe flux Measure.Set.univ) (input : (environment context).Carrier) :
    Hom (Space.product (space current) (space current)) (space (.real .all)) :=
  Hom.comp (meaning flux fluxSafe)
    (Space.pair (Space.second (space current) (space current))
      (Space.pair (Space.first (space current) (space current))
        (Hom.constant (Space.product (space current) (space current)) (environment context)
          input)))

variable {context : Ctx} {current : Ty}

theorem fluxMove_safe {flux : Val (current :: current :: context) (.real .all)}
    (fluxSafe : Safe flux Measure.Set.univ) :
    Safe (Code.fluxMove flux) Measure.Set.univ :=
  Safe.ite (Safe.binary _ (Safe.binary _ (Safe.unary _ (Safe.var _)) (Safe.rename _ _ fluxSafe))
    (Safe.rename _ _ fluxSafe)) (Safe.var _) (Safe.var _)

open Classical in
/-- The move at a draw, a proposal and a current state. -/
theorem fluxMove_apply (flux : Val (current :: current :: context) (.real .all))
    (fluxSafe : Safe flux Measure.Set.univ) (moveSafe : Safe (Code.fluxMove flux) Measure.Set.univ)
    (draw : (space (.real .unitInterval)).Carrier) (proposed current : (space current).Carrier)
    (input : (environment context).Carrier) :
    meaning (Code.fluxMove flux) moveSafe (draw, proposed, current, input) =
      if Dedekind.lt
          (Dedekind.mul draw.val (meaning flux fluxSafe (proposed, current, input)).val)
          (meaning flux fluxSafe (current, proposed, input)).val then
        proposed
      else current := by
  have forward := Safe.rename flux (Binding.Renaming.weaken (.real .unitInterval)) fluxSafe
  have reverse := Safe.rename flux Binding.Renaming.fluxReverse fluxSafe
  have forwardAt := rename_at flux fluxSafe _ forward (draw, proposed, current, input)
    (proposed, current, input) fun _ => rfl
  have reverseAt := rename_at flux fluxSafe _ reverse (draw, proposed, current, input)
    (current, proposed, input) fun boundVar => by
      rcases boundVar with _ | _ | boundVar <;> rfl
  unfold Code.fluxMove
  rw [Ch.Meaning.Safe.Values.ite_apply _ _ _ moveSafe
      (Safe.binary _ (Safe.binary _ (Safe.unary _ (Safe.var _)) forward) reverse) (Safe.var _)
      (Safe.var _),
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _
      (Safe.binary _ (Safe.unary _ (Safe.var _)) forward) reverse,
    Ch.Meaning.Safe.Values.binary_apply _ _ _ _ (Safe.unary _ (Safe.var _)) forward,
    Ch.Meaning.Safe.Values.unary_apply _ _ _ (Safe.var _), Ch.Meaning.Safe.Values.var_apply,
    Ch.Meaning.Safe.Values.var_apply, Ch.Meaning.Safe.Values.var_apply, forwardAt, reverseAt]
  rw [Bool.cond_eq_ite]
  congr 1
  change (boolIndicator (fun value => Dedekind.lt value _) _ = true) = _
  simp only [boolIndicator, decide_eq_true_eq]
  rfl

open Classical in
/-- A move on the Uniform draw to one state when `u · a < b` and to another
otherwise puts the Metropolis acceptance of `(a, b)` on the first and the rest
on the second. -/
theorem uniformMove_apply {S : Core.Law.QSpace} (move : Hom (space (.real .unitInterval)) S)
    (moved kept : S.Carrier) (forward reverse : (space (.real .all)).Carrier)
    (moves : ∀ draw : (space (.real .unitInterval)).Carrier, move draw =
      if Dedekind.lt (Dedekind.mul draw.val forward.val) reverse.val then moved else kept)
    {set : Measure.Set S.Carrier} (setMeasurable : S.toMeasurable.Measurable set) :
    (SFinite.map move (SFinite.ofProbability Space.Primitive.uniformLaw)).val set =
      Real.ENNReal.add
        (Real.ENNReal.mul
          (Probability.Inference.metropolisAccept
            (fun value : (space (.real .all)).Carrier => value.val) (forward, reverse))
          (ennrealIndicator set (fun _ => Real.ENNReal.one) moved))
        (Real.ENNReal.mul
          (Real.ENNReal.sub Real.ENNReal.one
            (Probability.Inference.metropolisAccept
              (fun value : (space (.real .all)).Carrier => value.val) (forward, reverse)))
          (ennrealIndicator set (fun _ => Real.ENNReal.one) kept)) := by
  have preimageMeasurable : (space (.real .unitInterval)).toMeasurable.Measurable
      (Measure.Set.preimage move set) := move.toMeasurable @setMeasurable
  rw [SFinite.map_val, Measure.Measure.map_apply _ _ _ @setMeasurable]
  have equal : Measure.Measure.map (SFinite.ofProbability Space.Primitive.uniformLaw).val
      (fun draw => draw)
      (Probability.StandardBorel.correspondence Measure.StandardBorel.unitInterval).forward_measurable =
        Measure.Real.uniform01 :=
    Ch.Carrier.Law.Function.uniformQBSLaw_measure
  have atSet : (SFinite.ofProbability Space.Primitive.uniformLaw).val
      (Measure.Set.preimage move set) =
        Measure.Real.uniform01 (Measure.Set.preimage move set) := by
    rw [← equal]
    exact (Measure.Measure.map_apply _ _ _
      ((Probability.StandardBorel.correspondence Measure.StandardBorel.unitInterval).inverse_measurable
        @preimageMeasurable)).symm
  rw [atSet]
  have region : Measure.Set.preimage move set =
      fun draw : (space (.real .unitInterval)).Carrier =>
        set (if Dedekind.lt (Dedekind.mul draw.val forward.val) reverse.val then moved else kept) :=
    Measure.Set.ext fun draw => by
      change set (move draw) ↔ _
      rw [moves]
  rw [region]
  exact Probability.Inference.uniform_moveOrStay_apply set moved kept
    (Measure.Real.measurable_lt
      (Measure.Real.measurable_mul Measure.Real.unitInclusion_measurable
        (Measure.MeasurableMap.constant _ _ _))
      (Measure.MeasurableMap.constant _ _ _))

/-- The step after the proposal: a Uniform draw, then the move. -/
theorem drawMove_safe {flux : Val (current :: current :: context) (.real .all)}
    (fluxSafe : Safe flux Measure.Set.univ) :
    Safe (Phrase.bind (Uniform : Code (current :: current :: context) .prob (.real .unitInterval))
      (Phrase.ret (Code.fluxMove flux))) Measure.Set.univ :=
  Safe.bind (Safe.prim _ Safe.argsNil) (Safe.ret (fluxMove_safe fluxSafe))

/-- LAW READING. At every environment, a flux step's law section is
Metropolis–Hastings of the proposal's law section, with the Metropolis
acceptance of the flux read there. -/
theorem fluxStep_sectionLaw (proposal : Code (current :: context) .prob current)
    (flux : Val (current :: current :: context) (.real .all))
    (proposalSafe : Safe proposal Measure.Set.univ) (fluxSafe : Safe flux Measure.Set.univ)
    (stepSafe : Safe (Code.fluxStep proposal flux) Measure.Set.univ)
    (input : (environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed .prob (space current))
        (meaning (Code.fluxStep proposal flux) stepSafe)) input =
      SFinite.metropolisHastings
        (sectionLaw (Hom.comp (Laws.embed .prob (space current)) (meaning proposal proposalSafe))
          input)
        (fluxAccept (fluxSection flux fluxSafe input)) := by
  apply Hom.ext
  intro point
  change Laws.embed .prob (space current)
    (meaning (Code.fluxStep proposal flux) stepSafe (point, input)) = _
  unfold Code.fluxStep
  erw [bind_embed_everywhere _ _ stepSafe proposalSafe (drawMove_safe fluxSafe)]
  refine bind_acceptOrStay
    (sectionLaw (Hom.comp (Laws.embed .prob (space current)) (meaning proposal proposalSafe)) input)
    (fluxAccept (fluxSection flux fluxSafe input)) point _ ?_
  intro next set setMeasurable
  have drawn : SFinite.bind
      (Laws.embed .prob (space (.real .unitInterval))
        (meaning (Uniform : Code (current :: current :: context) .prob (.real .unitInterval))
          (Safe.prim _ Safe.argsNil) (next, point, input)))
      (Hom.comp (Laws.embed .prob (space current))
        (Hom.comp (meaning (Phrase.ret (Code.fluxMove flux)) (Safe.ret (fluxMove_safe fluxSafe)))
          (Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval))
              (environment (current :: current :: context)) (next, point, input))))) =
      SFinite.map
        (Hom.comp (meaning (Code.fluxMove flux) (fluxMove_safe fluxSafe))
          (Space.pair (Hom.identity (space (.real .unitInterval)))
            (Hom.constant (space (.real .unitInterval))
              (environment (current :: current :: context)) (next, point, input))))
        (SFinite.ofProbability Space.Primitive.uniformLaw) :=
    SFinite.bind_congr
      (by
        show Laws.embed .prob (space (.real .unitInterval))
          (meaning (context := current :: current :: context) (Phrase.prim Prim.uniform Phrase.argsNil)
            (Safe.prim _ Safe.argsNil) (next, point, input)) = _
        rw [Ch.Meaning.Safe.Rules.prim_apply _ _ _ Safe.argsNil]
        rfl)
      fun draw =>
        (congrArg (Laws.embed .prob (space current))
          (Ch.Meaning.Safe.Rules.ret_everywhere_of _ _ (fluxMove_safe fluxSafe) _)).trans
          (Ch.Meaning.Space.Laws.embed_unit .prob _)
  change (Laws.embed .prob (space current)
    (meaning (Phrase.bind (Uniform : Code (current :: current :: context) .prob (.real .unitInterval))
      (Phrase.ret (Code.fluxMove flux))) (drawMove_safe fluxSafe) (next, point, input))).val set = _
  erw [bind_embed_everywhere _ _ (drawMove_safe fluxSafe) (Safe.prim _ Safe.argsNil)
    (Safe.ret (fluxMove_safe fluxSafe))]
  refine (congrArg (fun law : SFinite.Law (space current) => law.val set) drawn).trans ?_
  exact uniformMove_apply _ next point _ _
    (fun draw => fluxMove_apply flux fluxSafe _ draw next point input) @setMeasurable

end RePPL.Inference.MCMC.Invariant.Flux
