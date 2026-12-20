module

import RePPL.Ch.Surface
public import RePPL.Inference.Marginal.Drawn
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import Probability.Measure.Integral.Density.Change

@[expose] public section

set_option autoImplicit false

/-! # Families of conjugate cells

A family is a latent drawn from a statistic, written as code. `DrawFamily` is
the draw and its safety: `drawLaw` is its law at a statistic, `draw_subst` and
`law_call` read a call of it, and `drawLaw_reading` reads its law as the kernel
of the first-order program the draw calls.

`CellFamily` extends a draw family with a likelihood of an observation at the
latent and the statistic's predictive weight and move, all values at
first-order types. `Absorbs` is its one premise: at every statistic, the draw
reweighted by the likelihood is the predictive weight times the draw at the
moved statistic. `absorbs_of_reading`
asks it as a measure identity at the draw's reading (through `lawMeasure_weight`,
`lawMeasure_scale` and `weight_eq_scale_of_reading`), so a family states only
its density fact. `cellWeight` and `cellMove` read the family on the one-cell
store `stat ⊕ value` (`cellWeight_apply`, `cellMove_apply`).

`draw_of_scores` is the draw form of the score form: for an observation with a
density against a fixed base (`observeBy`), a prior whose reweighting by the
likelihood at each observation is the evidence times a posterior draws the
latent and then an observation as it draws the evidence-weighted base and then
the posterior. `CellFamily.realizes` is that theorem at a family that absorbs.
-/

namespace RePPL.Inference.Marginal

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Probability Probability.QuasiBorel Probability.Measure

section Measures

/-- Scaling an s-finite first-order law scales its measure. -/
theorem lawMeasure_scale {ty : Ty} (evidence : Syntax.FirstOrder ty) (factor : Real.ENNReal)
    (law : SFinite.Law (space ty)) :
    lawMeasure .sfin evidence (SFinite.scale (space ty) (factor, law)) =
      Measure.smul factor (lawMeasure .sfin evidence law) := by
  rw [lawMeasure_eq, lawMeasure_eq]
  change (SFinite.scale _ _).val.map _ _ = Measure.smul factor (law.val.map _ _)
  rw [SFinite.scale_val, Measure.map_smul]

/-- **A kernel equation from a measure identity.** A law reweighted by a
density is a factor times another law when their measures, so reweighted, are
that factor times the other's measure. -/
theorem weight_eq_scale_of_reading {ty : Ty} (evidence : Syntax.FirstOrder ty)
    {density : Hom (space ty) SFinite.weightSpace} {law law' : SFinite.Law (space ty)}
    {factor : Real.ENNReal} {measure measure' : Measure.Measure evidence.space}
    (reads : lawMeasure .sfin evidence law = measure) (reads' : lawMeasure .sfin evidence law' = measure')
    (identity : measure.withDensity (fun entry => density (Space.Comparison.ofAtomic evidence entry)) =
      Measure.smul factor measure') :
    SFinite.weight density law = SFinite.scale _ (factor, law') := by
  apply lawMeasure_injective .sfin evidence
  rw [lawMeasure_weight, lawMeasure_scale, reads, reads']
  exact identity

end Measures

section Realize

variable {L O : QuasiBorel.Space.{0, 0} SFinite.realSource}

/-- An observation kernel with a density: at a latent, the base law reweighted
by the likelihood at that latent. -/
noncomputable def observeBy (base : SFinite.Law O)
    (likelihood : Hom (Space.product L O) SFinite.weightSpace) : Hom L (SFinite.object O) :=
  SFinite.bindContext (Hom.constant L (SFinite.object O) base)
    (Hom.comp (SFinite.weightedPoint O) (Space.pair likelihood (Space.second L O)))

theorem observeBy_apply (base : SFinite.Law O)
    (likelihood : Hom (Space.product L O) SFinite.weightSpace) (latent : L.Carrier) :
    observeBy base likelihood latent =
      SFinite.weight (Hom.comp likelihood (Space.pair (Hom.constant O L latent) (Hom.identity O))) base := by
  simp only [observeBy, SFinite.bindContext_apply, SFinite.weight_apply]
  rfl

/-- **The draw form from the score form.** For an observation with a density
against a fixed base: a prior whose reweighting by the likelihood at each
observation is the evidence times a posterior draws, with an observation from
the kernel of that likelihood, what the evidence-weighted base draws with a
latent from the posterior at the observation. By `bind_weight`,
`SFinite.bind_comm` and `scale_bind`. Observations whose laws have no common
dominating base, such as the point masses of an exact observation of a
continuous parent, are outside it; `Chain.Flips` states the joint identity
directly for them. -/
theorem draw_of_scores (prior : SFinite.Law L) (base : SFinite.Law O)
    (likelihood : Hom (Space.product L O) SFinite.weightSpace)
    (evidence : Hom O SFinite.weightSpace) (posterior : Hom O (SFinite.object L))
    (scores : ∀ observation, SFinite.weight
        (Hom.comp likelihood (Space.pair (Hom.identity L) (Hom.constant L O observation))) prior =
      SFinite.scale L (evidence observation, posterior observation)) :
    SFinite.bind prior
        (SFinite.bindContext (observeBy base likelihood) (Hom.comp (SFinite.unit _) (Space.swap L O))) =
      SFinite.bind (SFinite.weight evidence base)
        (SFinite.bindContext posterior (SFinite.unit (Space.product O L))) := by
  let family : Hom (Space.product L O) (SFinite.object (Space.product O L)) :=
    Hom.comp (SFinite.weightedPoint _) (Space.pair likelihood (Space.swap L O))
  have observed : ∀ latent, SFinite.bindContext (observeBy base likelihood)
        (Hom.comp (SFinite.unit _) (Space.swap L O)) latent =
      SFinite.bindContext (Hom.constant L (SFinite.object O) base) family latent := by
    intro latent
    simp only [SFinite.bindContext_apply, observeBy]
    rw [SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun observation => ?_
    show SFinite.bind (SFinite.scale O (likelihood (latent, observation), SFinite.pure O observation))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity O) (Hom.constant O L latent))) =
      SFinite.scale _ (likelihood (latent, observation), SFinite.pure _ (observation, latent))
    rw [← SFinite.scale_bind, SFinite.pure_bind]
    rfl
  rw [SFinite.bind_congr rfl observed, SFinite.bind_comm, SFinite.bind_weight]
  refine SFinite.bind_congr rfl fun observation => ?_
  rw [SFinite.bindContext_apply]
  calc SFinite.bind prior (Space.curry (Hom.comp family (Space.swap O L)) observation)
      = SFinite.bind (SFinite.weight
            (Hom.comp likelihood (Space.pair (Hom.identity L) (Hom.constant L O observation))) prior)
          (Hom.comp (SFinite.unit _) (Space.pair (Hom.constant L O observation) (Hom.identity L))) := by
        rw [SFinite.bind_weight]
        rfl
    _ = _ := by
        rw [scores, ← SFinite.scale_bind]
        show _ = SFinite.scale _ (evidence observation,
          SFinite.bindContext posterior (SFinite.unit (Space.product O L)) observation)
        rw [SFinite.bindContext_apply]
        rfl

end Realize

section Draws

variable {stat value : Ty}

/-- A draw family: a latent drawn from a statistic, as code. -/
structure DrawFamily (stat value : Ty) where
  draw : Code [stat] .prob value
  drawSafe : Safe draw Measure.Set.univ

namespace DrawFamily

variable (D : DrawFamily stat value)

/-- The draw's law at a statistic. -/
noncomputable def drawLaw : Hom (space stat) (SFinite.object (space value)) :=
  Hom.comp (Space.Monad.Laws.embed .prob _)
    (Hom.comp (Safe.Meaning.meaning D.draw D.drawSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ (environment []) ())))

/-- A call of the draw at a safe argument is safe. -/
theorem call_safe {context : Ctx} (substitution : Substitution [stat] context)
    (argument : Safe (substitution .head) Measure.Set.univ) :
    Safe (D.draw.subst substitution) Measure.Set.univ :=
  Safe.subst _ _ (fun boundVar => by
    cases boundVar with
    | head => exact argument
    | tail rest => exact nomatch rest) D.drawSafe

/-- **A call of the draw.** The draw substituted at a statistic means the draw
at the statistic the substitution reads. -/
theorem draw_subst {context : Ctx} (substitution : Substitution [stat] context)
    (images : ∀ {ty : Ty} (boundVar : Var [stat] ty), Safe (substitution boundVar) Measure.Set.univ)
    (safe : Safe (D.draw.subst substitution) Measure.Set.univ) (input : (environment context).Carrier) :
    Safe.Meaning.meaning (D.draw.subst substitution) safe input =
      Safe.Meaning.meaning D.draw D.drawSafe
        (Safe.Meaning.meaning (substitution .head) (images .head) input, ()) :=
  Safe.Meaning.subst_at D.draw D.drawSafe substitution images safe input _ fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail rest => exact nomatch rest

/-- A call's law is the family at the statistic the call reads. -/
theorem law_call {context : Ctx} (substitution : Substitution [stat] context)
    (images : ∀ {ty : Ty} (boundVar : Var [stat] ty), Safe (substitution boundVar) Measure.Set.univ)
    (safe : Safe (D.draw.subst substitution) Measure.Set.univ) (input : (environment context).Carrier) :
    law (D.draw.subst substitution) safe input =
      D.drawLaw (Safe.Meaning.meaning (substitution .head) (images .head) input) :=
  congrArg (Space.Monad.Laws.embed .prob _) (D.draw_subst substitution images safe input)

/-- **The draw reading.** A family whose draw means a first-order program at
arguments read off the statistic has, as its measure, that program's kernel
there. -/
theorem drawLaw_reading {source : Ctx} {e : Carrier.Space.FirstOrderContext source}
    {o : Syntax.FirstOrder value} {code : Code source .prob value}
    (interpretation : Safe.FirstOrder.FirstOrderInterpretation e o code)
    (arguments : (space stat).Carrier → (environment source).Carrier)
    (calls : ∀ statistic, Safe.Meaning.meaning D.draw D.drawSafe (statistic, ()) =
      Safe.Meaning.meaning code interpretation.safe (arguments statistic))
    (statistic : (space stat).Carrier) :
    lawMeasure .sfin o (D.drawLaw statistic) =
      interpretation.kernel (toAtomicEnvironment e (arguments statistic)) := by
  show lawMeasure .sfin o
    (Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning D.draw D.drawSafe (statistic, ()))) = _
  rw [lawMeasure_embed, calls, Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    ofAtomicEnvironment_toAtomicEnvironment]

end DrawFamily

end Draws

section Cells

variable {stat value obs : Ty}

/-- A family over one cell, as code at first-order types: a draw family with a
likelihood, and the predictive weight and move of the statistic. -/
structure CellFamily (stat value obs : Ty) extends DrawFamily stat value where
  likelihood : Val [value, obs] (.real .nonneg)
  weight : Val [stat, obs] (.real .nonneg)
  move : Val [stat, obs] stat
  likelihoodSafe : Safe likelihood Measure.Set.univ
  weightSafe : Safe weight Measure.Set.univ
  moveSafe : Safe move Measure.Set.univ

namespace CellFamily

variable (F : CellFamily stat value obs)

/-- The likelihood of an observation at the latent. -/
noncomputable def likelihoodAt (observation : (space obs).Carrier) :
    Hom (space value) SFinite.weightSpace :=
  Hom.comp Ch.Meaning.Space.Types.finiteWeight
    (Hom.comp (Safe.Meaning.meaning F.likelihood F.likelihoodSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ (environment [obs]) (observation, ()))))

/-- The predictive weight of an observation at a statistic. -/
noncomputable def weightAt (observation : (space obs).Carrier) :
    Hom (space stat) SFinite.weightSpace :=
  Hom.comp Ch.Meaning.Space.Types.finiteWeight
    (Hom.comp (Safe.Meaning.meaning F.weight F.weightSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ (environment [obs]) (observation, ()))))

/-- The statistic moved by an observation. -/
noncomputable def moveAt (observation : (space obs).Carrier) : Hom (space stat) (space stat) :=
  Hom.comp (Safe.Meaning.meaning F.move F.moveSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment [obs]) (observation, ())))

/-- **The family's premise.** At every statistic, the draw reweighted by the
likelihood of an observation is the predictive weight times the draw at the
moved statistic. -/
def Absorbs : Prop :=
  ∀ statistic observation,
    SFinite.weight (F.likelihoodAt observation) (F.drawLaw statistic) =
      SFinite.scale _ (F.weightAt observation statistic,
        F.drawLaw (F.moveAt observation statistic))

/-- **Absorption from a measure identity.** A family whose draw reads as a
measure at each statistic absorbs its likelihood when that measure, reweighted
by the likelihood, is the predictive weight times the measure at the moved
statistic. -/
theorem absorbs_of_reading (evidence : Syntax.FirstOrder value)
    {measure : (space stat).Carrier → Probability.Measure.Measure evidence.space}
    (reads : ∀ statistic, FirstOrder.Values.lawMeasure .sfin evidence (F.drawLaw statistic) =
      measure statistic)
    (conjugate : ∀ statistic observation,
      (measure statistic).withDensity
          (fun entry => F.likelihoodAt observation (Space.Comparison.ofAtomic evidence entry)) =
        Probability.Measure.Measure.smul (F.weightAt observation statistic)
          (measure (F.moveAt observation statistic))) :
    F.Absorbs :=
  fun statistic observation =>
    weight_eq_scale_of_reading evidence (reads statistic) (reads _) (conjugate statistic observation)

/-- The likelihood jointly in the latent and the observation. -/
noncomputable def likelihoodJoint : Hom (Space.product (space value) (space obs)) SFinite.weightSpace :=
  Hom.comp Ch.Meaning.Space.Types.finiteWeight
    (Hom.comp (Safe.Meaning.meaning F.likelihood F.likelihoodSafe)
      (Space.pair (Space.first _ _) (Space.pair (Space.second _ _) (Hom.constant _ (environment []) ()))))

/-- The predictive weight at a statistic, as a function of the observation. -/
noncomputable def evidenceAt (statistic : (space stat).Carrier) : Hom (space obs) SFinite.weightSpace :=
  Hom.comp Ch.Meaning.Space.Types.finiteWeight
    (Hom.comp (Safe.Meaning.meaning F.weight F.weightSafe)
      (Space.pair (Hom.constant _ _ statistic) (Space.pair (Hom.identity _) (Hom.constant _ (environment []) ()))))

/-- The draw at the statistic moved by the observation. -/
noncomputable def posteriorAt (statistic : (space stat).Carrier) :
    Hom (space obs) (SFinite.object (space value)) :=
  Hom.comp F.drawLaw
    (Hom.comp (Safe.Meaning.meaning F.move F.moveSafe)
      (Space.pair (Hom.constant _ _ statistic) (Space.pair (Hom.identity _) (Hom.constant _ (environment []) ()))))

/-- **Realization from absorption.** A family that absorbs its likelihood draws
the latent and then an observation from the likelihood over a base law as it
draws the observation from the evidence-weighted base and then the latent at
the moved statistic: `draw_of_scores` at the family. -/
theorem realizes (absorbs : F.Absorbs) (base : SFinite.Law (space obs))
    (statistic : (space stat).Carrier) :
    SFinite.bind (F.drawLaw statistic)
        (SFinite.bindContext (observeBy base F.likelihoodJoint)
          (Hom.comp (SFinite.unit _) (Space.swap _ _))) =
      SFinite.bind (SFinite.weight (F.evidenceAt statistic) base)
        (SFinite.bindContext (F.posteriorAt statistic) (SFinite.unit _)) :=
  draw_of_scores _ base _ _ _ fun observation => absorbs statistic observation

/-- A phrase over a statistic or latent and the observation, read beneath the
cell. -/
def branch {bound : Ty} : Renaming [bound, obs] [bound, .sum stat value, obs] :=
  Renaming.lift (Renaming.weaken (.sum stat value))

/-- The weight the update scores: the predictive weight at a statistic, the
likelihood at a latent. -/
abbrev cellWeight : Val [.sum stat value, obs] (.real .nonneg) :=
  let predict := F.weight.rename (branch (value := value))
  let observe := F.likelihood.rename (branch (stat := stat))
  ch% observation, cell ⊢
    match cell with
    | inl statistic => predict
    | inr stored => observe

/-- The cell after the update: the moved statistic, or the latent unchanged. -/
abbrev cellMove : Val [.sum stat value, obs] (.sum stat value) :=
  let update := F.move.rename (branch (value := value))
  ch% observation, cell ⊢
    match cell with
    | inl statistic => inl update
    | inr stored => inr stored

theorem cellWeight_safe : Safe F.cellWeight Measure.Set.univ :=
  Safe.valueSumCases (Safe.var _) (Safe.rename _ _ F.weightSafe)
    (Safe.rename _ _ F.likelihoodSafe)

theorem cellMove_safe : Safe F.cellMove Measure.Set.univ :=
  Safe.valueSumCases (Safe.var _) (Safe.inl (Safe.rename _ _ F.moveSafe)) (Safe.inr (Safe.var _))

end CellFamily

namespace CellFamily

variable (F : CellFamily stat value obs)

theorem branch_agrees {bound : Ty} (head : (space bound).Carrier)
    (cell : (space (.sum stat value)).Carrier) (observation : (space obs).Carrier) :
    ∀ {ty : Ty} (boundVar : Var [bound, obs] ty),
      Space.Types.lookup (branch (stat := stat) (value := value) boundVar)
          ((head, cell, observation, ()) : (environment [bound, .sum stat value, obs]).Carrier) =
        Space.Types.lookup boundVar ((head, observation, ()) : (environment [bound, obs]).Carrier)
  | _, .head => rfl
  | _, .tail .head => rfl
  | _, .tail (.tail rest) => nomatch rest

theorem cellWeight_apply (cell : (space (.sum stat value)).Carrier)
    (observation : (space obs).Carrier) :
    Ch.Meaning.Space.Types.finiteWeight (Safe.Meaning.meaning F.cellWeight F.cellWeight_safe (cell, observation, ())) =
      Space.copair (F.weightAt observation) (F.likelihoodAt observation) cell := by
  rw [show Safe.Meaning.meaning F.cellWeight F.cellWeight_safe (cell, observation, ()) = _ from
    Safe.Values.valueSumCases_apply _ _ _ _ (Safe.var _) (Safe.rename _ _ F.weightSafe)
      (Safe.rename _ _ F.likelihoodSafe) _, Space.Operations.sumCases_apply, Safe.Values.var_apply]
  cases cell with
  | inl statistic =>
      exact congrArg Ch.Meaning.Space.Types.finiteWeight (Safe.Meaning.rename_at F.weight F.weightSafe _ _ _ _
        (branch_agrees statistic _ observation))
  | inr latent =>
      exact congrArg Ch.Meaning.Space.Types.finiteWeight (Safe.Meaning.rename_at F.likelihood F.likelihoodSafe _ _ _ _
        (branch_agrees latent _ observation))

theorem cellMove_apply (cell : (space (.sum stat value)).Carrier)
    (observation : (space obs).Carrier) :
    Safe.Meaning.meaning F.cellMove F.cellMove_safe (cell, observation, ()) =
      Space.copair (Hom.comp (Space.inl _ _) (F.moveAt observation)) (Space.inr _ _) cell := by
  rw [show Safe.Meaning.meaning F.cellMove F.cellMove_safe (cell, observation, ()) = _ from
    Safe.Values.valueSumCases_apply _ _ _ _ (Safe.var _) (Safe.inl (Safe.rename _ _ F.moveSafe))
      (Safe.inr (Safe.var _)) _, Space.Operations.sumCases_apply, Safe.Values.var_apply]
  cases cell with
  | inl statistic =>
      exact (Safe.Rules.inl_apply _ _ (Safe.rename _ _ F.moveSafe) _).trans
        (congrArg Sum.inl (Safe.Meaning.rename_at F.move F.moveSafe _ _ _ _
          (branch_agrees statistic _ observation)))
  | inr latent =>
      exact (Safe.Rules.inr_apply _ _ (Safe.var _) _).trans
        (congrArg Sum.inr (Safe.Values.var_apply _ _ _))

end CellFamily

end Cells

end RePPL.Inference.Marginal
