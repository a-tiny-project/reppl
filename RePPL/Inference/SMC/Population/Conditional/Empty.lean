module

public import RePPL.Inference.SMC.Population.Conditional
public import RePPL.Inference.SMC.Population.Pick
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

/-!
# The empty conditional population

Conditional sequential Monte Carlo starts from the unit value. Every lane
holds `()` at weight one, and the mark is uniform over the lanes
(`emptyProgram`).

A population of unit weights is marked uniformly (`uniform_marks`): the
lane-share marking gives each lane its share, and each share is one of
`count`. So the empty program's law is the marking of the unit population,
which is the conditional law of the unit value's point mass (`emptyAt`).
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Conditional.Empty

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Values Ch.Meaning.Safe.Rules
open Forms.Population (populationTy uniformLane)
open Population.Marked (markedTy mark markAt reference)
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Bind (ret_law)

variable {context : Ctx} {result : Ty} (count : Nat) [NeZero count]

/-- The uniform lane's law. -/
noncomputable abbrev uniformLaw : Probability.Law (space (.index [count])) :=
  Space.Primitive.categoricalValue count
    (Hom.constant (space (.index [count])) (space (.real .nonneg)) Real.NNReal.one)

/-- A population beside each mark. -/
noncomputable def beside (population : (space (populationTy count result)).Carrier) :
    Hom (space (.index [count])) (space (markedTy count result)) :=
  Space.pair (Hom.constant _ _ population) (Hom.identity _)

/-- A population of unit weights is marked uniformly. -/
theorem uniform_marks (population : (space (populationTy count result)).Carrier)
    (unit : ∀ lane : Fin count, (population (lane, ())).2 = Real.NNReal.one) :
    SFinite.bind (SFinite.ofProbability (uniformLaw count))
        (Hom.comp (SFinite.unit (space (markedTy count result))) (beside count population)) =
      mark count result population := by
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region measurable
  let test := Measure.ennrealIndicator region fun _ => Real.ENNReal.one
  have testMeasurable : Measure.ENNRealMeasurable
      (space (markedTy count result)).toMeasurable test :=
    Measure.ENNRealMeasurable.indicator @measurable (Measure.ENNRealMeasurable.constant _ _)
  rw [Measure.apply_eq_lintegral_indicator _ @measurable,
    Measure.apply_eq_lintegral_indicator _ @measurable]
  change Measure.lintegral _ test = Measure.lintegral _ test
  rw [SFinite.bind_val, Measure.Measure.lintegral_bind _ _ testMeasurable]
  have each : ∀ index, Measure.lintegral
      ((Hom.comp (SFinite.unit (space (markedTy count result))) (beside count population))
        index).val test = test (population, index) :=
    fun index => Measure.lintegral_dirac _ _ testMeasurable
  simp only [SFinite.toKernel_apply, each]
  rw [Pick.uniform_integral]
  change _ = Measure.lintegral (SFinite.laneAverage count (Nat.pos_of_neZero count) _ _).val _
  rw [SFinite.lintegral_laneAverage]
  apply congrArg (Real.ENNReal.mul _)
  apply congrArg Real.ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro lane _
  show _ = Measure.lintegral
    (SFinite.weightedPoint (space (markedTy count result))
      (SFinite.finiteWeight (population (lane, ())).2, (population, (lane, ())))).val test
  rw [SFinite.weightedPoint_val, Measure.lintegral_smul_measure,
    Measure.lintegral_dirac _ _ testMeasurable, unit lane]
  exact (Real.ENNReal.one_mul _).symm

/-- Every lane holds `()` at weight one. -/
def unitLanes : Val context (populationTy count .unit) := ch% ⟨_ ↦ ((), 1)⟩

omit [NeZero count] in
theorem unitLanes_safe : Safe (unitLanes (context := context) count) Measure.Set.univ :=
  Safe.tabulate (Safe.pair Safe.unit (Safe.literal _ _))

omit [NeZero count] in
theorem unitLanes_apply (input : (environment context).Carrier) (index : Shape.Index [count]) :
    (meaning (unitLanes (context := context) count) (unitLanes_safe count) input :
        (space (populationTy count .unit)).Carrier) index = ((), Real.NNReal.one) := by
  unfold unitLanes
  erw [tabulate_apply _ _ (Safe.pair Safe.unit (Safe.literal _ _)),
    pair_apply _ _ _ Safe.unit (Safe.literal _ _), literal_apply]
  exact congrArg (Prod.mk ()) Real.NNReal.ofRat_one

/-- Draw a mark uniformly beside the population in scope. -/
def markProgram : Code (populationTy count result :: context) .prob (markedTy count result) :=
  ch% samples ⊢ do
    let mark ← uniformLane count
    return (samples, mark)

theorem markProgram_safe :
    Safe (markProgram (context := context) (result := result) count) Measure.Set.univ :=
  Safe.bind (Pick.uniform_safe count) (Safe.ret (Safe.pair (Safe.var _) (Safe.var _)))

theorem markProgram_law (input : (environment context).Carrier)
    (population : (space (populationTy count result)).Carrier) :
    Laws.embed .prob (space (markedTy count result))
        (meaning (markProgram count) (markProgram_safe count) (population, input)) =
      SFinite.bind (SFinite.ofProbability (uniformLaw count))
        (Hom.comp (SFinite.unit (space (markedTy count result))) (beside count population)) := by
  unfold markProgram
  erw [bind_embed_everywhere _ _ (markProgram_safe count) (Pick.uniform_safe count)
      (Safe.ret (Safe.pair (Safe.var _) (Safe.var _))),
    Pick.uniform_meaning]
  apply SFinite.bind_congr rfl
  intro index
  erw [ret_law (Safe.pair (Safe.var _) (Safe.var _))]
  rw [pair_apply _ _ _ (Safe.var _) (Safe.var _), var_apply, var_apply]
  rfl

/-- The empty conditional program: every lane holds `()` at weight one, and
the mark is uniform over the lanes. -/
def emptyProgram : Code (.unit :: context) .prob (markedTy count .unit) :=
  ch% do
    let samples ← pure (unitLanes count)
    markProgram count

theorem empty_safe : Safe (emptyProgram (context := context) count) Measure.Set.univ :=
  Safe.bind (Safe.ret (unitLanes_safe count)) (markProgram_safe count)

/-- The empty program's law is the marking of its population. -/
theorem empty_law (input : (environment context).Carrier) (point : (space .unit).Carrier) :
    Laws.embed .prob (space (markedTy count .unit))
        (meaning (emptyProgram count) (empty_safe count)
          ((point, input) : (environment (.unit :: context)).Carrier)) =
      mark count .unit
        (meaning (unitLanes (context := .unit :: context) count) (unitLanes_safe count)
          (point, input)) := by
  rw [← uniform_marks count _ fun lane =>
    congrArg Prod.snd
      (unitLanes_apply (context := .unit :: context) count (point, input) (lane, ()))]
  unfold emptyProgram
  erw [bind_embed_everywhere _ _ (empty_safe count) (Safe.ret (unitLanes_safe count))
      (markProgram_safe count),
    ret_law (unitLanes_safe count), SFinite.pure_bind]
  exact markProgram_law (context := .unit :: context) count (point, input) _

variable {X : Core.Law.QSpace} {encode : Hom X (environment context)}

/-- The empty program is a conditional population for the unit value, beside
the unit population. -/
@[macro_inline] def emptyAt :
    ConditionalAnswer encode count (.ret (unitLanes count))
      (Phrase.ret .unit : Code context .prob .unit) :=
  ofLaw (Safe.ret (unitLanes_safe count)) (Safe.ret Safe.unit) (empty_safe count) fun x =>
    { disintegrates := by
        erw [ret_law Safe.unit, ret_law (unitLanes_safe count), SFinite.pure_bind,
          SFinite.pure_bind]
        refine (empty_law count (encode x) ()).trans (congrArg (mark count .unit) ?_)
        exact Hom.ext fun index =>
          (unitLanes_apply (context := .unit :: context) count ((), encode x) index).trans
            (unitLanes_apply count (encode x) index).symm
      pinned := fun point => SFinite.concentrated_of_forall _ fun _ => rfl }

end RePPL.Inference.SMC.Population.Conditional.Empty

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
