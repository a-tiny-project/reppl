module

public import RePPL.Inference.SMC.Population.Conditional.Empty
public import RePPL.Inference.SMC.Population.Ancestor
public import RePPL.Inference.SMC.Population.Overwrite

@[expose] public section

set_option autoImplicit false

/-!
# Conditional resampling

Resampling draws every child's parent from the weights and gathers the
parents' values at the mean weight. Its conditional counterpart draws a new
mark uniformly, draws the parents, writes the old mark over the new mark's
parent, and gathers.

`square` says that marking the resampled population is moving the marked
population, for any move with that law (`Moves`). `Resample.Move` builds the
move as a program.

The parents are independent draws when the total weight is positive
(`ancestors_sequence`), so redrawing one child's parent keeps their law
(`ancestors_overwrite`). The mean weight times the parent draw is the average
of the weighted lanes (`Ancestor.ancestor_index`), so the parents' law at the
mean weight is the average, over the parent written at a child, of the parents
with that parent written, at the parent's weight (`resamples`). At zero total
weight both sides are zero.
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Conditional.Resample

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population
open Population.Marked (markedTy mark markAt reference)
open Population.Resample (weights ancestors_safe positive_safe positive_meaning ancestor_safe
  ancestor_meaning ancestorDraws_safe gatherAt gatherAt_apply indexed)
open Population.Overwrite (overwriteAt overwriteAt_apply assemble assemble_overwrite)
open MCMC.Invariant.Law (sectionLaw)

variable {context : Ctx} {result : Ty} (count : Nat) [NeZero count]

private theorem cases_inr {context : Ctx} {left right result : Ty} {grade : Grade}
    {test : Val context (.sum left right)}
    {first : Code (left :: context) grade result} {second : Code (right :: context) grade result}
    (safe : Safe (.sumCases test first second) Measure.Set.univ)
    (testSafe : Safe test Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (environment context).Carrier) (value : (space right).Carrier)
    (equal : meaning test testSafe input = Sum.inr value) :
    meaning (.sumCases test first second) safe input =
      meaning second secondSafe (value, input) := by
  rw [sumCases_everywhere _ _ _ safe testSafe firstSafe secondSafe]
  simp only [Space.Operations.sumCases_apply]
  rw [equal]

/-- One parent draw, at any environment. -/
noncomputable abbrev parentLaw (draws : (space (populationTy count result)).Carrier) :
    Hom (environment context) (Probability.object (space (.index [count]))) :=
  Hom.constant (environment context) (Probability.object (space (.index [count])))
    (Space.Primitive.categoricalValue count (weights count draws))

/-- At positive total weight the parents are independent draws from the
weights. -/
theorem ancestors_sequence (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (positive : Inference.totalWeight (churchLanes count) (fun index => draws index) ≠
      Real.NNReal.zero) :
    meaning (ancestorsProgram count) (ancestors_safe count) (draws, input) =
      Probability.map (assemble count (.index [count]))
        (Probability.sequence count (fun _ => parentLaw (context := context) count draws)
          input) := by
  have guard : meaning (positiveTotalValue count) (positive_safe count) (draws, input) =
      Sum.inr () := by
    rw [positive_meaning]
    have test : Measure.boolIndicator (fun value => Real.Construction.Dedekind.lt value
        (Real.NNReal.toReal (Inference.totalWeight (churchLanes count) fun index => draws index)))
        (Ch.Carrier.Base.base.rat 0) = true := by
      change Measure.boolIndicator (fun value => Real.Construction.Dedekind.lt value _)
        (Real.Construction.Dedekind.selection.ofRat 0) = true
      simp only [Measure.boolIndicator, decide_eq_true_eq, Real.Construction.Dedekind.ofRat_zero]
      exact (Real.NNReal.zero_lt_iff_ne_zero _).mpr positive
    rw [test]
    rfl
  let renamedSafe := Safe.rename (ancestorDraw (context := context) (ty := result) count)
    (Renaming.lift (Renaming.weaken .unit)) (ancestor_safe count)
  unfold ancestorsProgram
  rw [cases_inr (ancestors_safe count) (positive_safe count)
    (Safe.ret (Safe.tabulate (Safe.var _))) (ancestorDraws_safe count) (draws, input) () guard]
  erw [Safe.Values.vmap_apply _ _ _ (Safe.tabulate (Safe.var _)) renamedSafe,
    Space.Tensor.Laws.product_flat]
  change Probability.map _ (Probability.map _ _) = _
  rw [← Hom.comp_apply, ← Probability.map_comp]
  refine congrArg (Probability.map (assemble count (.index [count]))) ?_
  refine Probability.sequence_congr_at count _ _ fun index => ?_
  exact (rename_at (ancestorDraw count) (ancestor_safe count) _ renamedSafe _ _
    (fun boundVar => by cases boundVar <;> rfl)).trans (ancestor_meaning count input draws _)

/-- The parents' law. -/
noncomputable def ancestorsLaw (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) :
    SFinite.Law (space (.tensor [count] (.index [count]))) :=
  SFinite.ofProbability (meaning (ancestorsProgram count) (ancestors_safe count) (draws, input))

/-- At positive total weight the parents keep their law when one child's
parent is drawn again. -/
theorem ancestors_overwrite (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier)
    (positive : Inference.totalWeight (churchLanes count) (fun index => draws index) ≠
      Real.NNReal.zero) (child : Fin count) :
    SFinite.map (overwriteAt count ((child, ()) : Shape.Index [count]))
        (SFinite.product (space (.index [count])) (space (.tensor [count] (.index [count])))
          (SFinite.ofProbability (Space.Primitive.categoricalValue count (weights count draws)),
            ancestorsLaw count input draws)) =
      ancestorsLaw count input draws := by
  unfold ancestorsLaw
  rw [ancestors_sequence count input draws positive]
  exact assemble_overwrite count (fun _ => parentLaw (context := context) count draws) input
    child

/-- The parents with one child's parent written. -/
noncomputable def rewritten (child parent : Shape.Index [count]) :
    Hom (space (.tensor [count] (.index [count]))) (space (.tensor [count] (.index [count]))) :=
  Space.curry (overwriteAt (entry := .index [count]) count child) parent

/-- The parents with one child's parent drawn again, from each parent. -/
noncomputable def redraw (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child : Fin count) :
    Hom (space (.index [count])) (SFinite.object (space (.tensor [count] (.index [count])))) :=
  SFinite.bindContext
    (Hom.constant (space (.index [count])) (SFinite.object _) (ancestorsLaw count input draws))
    (Hom.comp (SFinite.unit _) (overwriteAt count ((child, ()) : Shape.Index [count])))

theorem redraw_apply (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child : Fin count)
    (parent : Shape.Index [count]) :
    redraw count input draws child parent =
      SFinite.map (rewritten count (child, ()) parent) (ancestorsLaw count input draws) := by
  unfold redraw
  rw [SFinite.bindContext_apply]
  rfl

/-- At the mean weight, the parents' law is the law with one child's parent
drawn again. At zero total weight both are zero. -/
theorem redrawn (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child : Fin count) :
    SFinite.scale (space (.tensor [count] (.index [count])))
        (Real.ENNReal.finite (Inference.meanWeight (churchLanes count) fun index => draws index),
          ancestorsLaw count input draws) =
      SFinite.scale (space (.tensor [count] (.index [count])))
        (Real.ENNReal.finite (Inference.meanWeight (churchLanes count) fun index => draws index),
          SFinite.bind
            (SFinite.ofProbability (Space.Primitive.categoricalValue count (weights count draws)))
            (redraw count input draws child)) := by
  by_cases zero : Inference.totalWeight (churchLanes count) (fun index => draws index) =
      Real.NNReal.zero
  · rw [Inference.meanWeight_eq, zero, Real.NNReal.mul_zero]
    exact (SFinite.scale_zero _).trans (SFinite.scale_zero _).symm
  · refine congrArg (fun law => SFinite.scale _ (_, law)) ?_
    refine (ancestors_overwrite count input draws zero child).symm.trans ?_
    exact SFinite.product_bind _ _ _

/-- At the mean weight, the parents' law is the average, over the parent
written at a child, of the parents with that parent written, at the parent's
weight. -/
theorem resamples (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child : Fin count) :
    SFinite.scale (space (.tensor [count] (.index [count])))
        (Real.ENNReal.finite (Inference.meanWeight (churchLanes count) fun index => draws index),
          ancestorsLaw count input draws) =
      SFinite.laneAverage count (Nat.pos_of_neZero count)
        (fun parent : Fin count =>
          Hom.constant (space (populationTy count result)) (SFinite.object _)
            (SFinite.scale (space (.tensor [count] (.index [count])))
              (SFinite.finiteWeight (draws (parent, ())).2,
                SFinite.map (rewritten count (child, ()) (parent, ()))
                  (ancestorsLaw count input draws))))
        draws := by
  rw [redrawn count input draws child, SFinite.scale_bind]
  have index := Ancestor.ancestor_index count (weights count draws)
  refine (congrArg (fun law => SFinite.bind law (redraw count input draws child)) index).trans ?_
  have moved := congrArg (fun hom => hom (Law.lanes count (.index [count]) (indexed count draws)))
    (SFinite.extend_laneAverage (Nat.pos_of_neZero count)
      (fun lane => Hom.comp (SFinite.weightedLane (space (.index [count])))
        (SFinite.laneAt (space (.index [count])) lane))
      (redraw count input draws child))
  refine moved.trans ?_
  have anchored := congrArg (fun hom => hom draws)
    (SFinite.laneAverage_comp (Nat.pos_of_neZero count)
      (fun lane => Hom.comp (SFinite.extend (redraw count input draws child))
        (Hom.comp (SFinite.weightedLane (space (.index [count])))
          (SFinite.laneAt (space (.index [count])) lane)))
      (Hom.constant (space (populationTy count result)) _
        (Law.lanes count (.index [count]) (indexed count draws))))
  refine anchored.trans ?_
  refine SFinite.laneAverage_congr _ draws fun parent => ?_
  show SFinite.bind (SFinite.scale (space (.index [count]))
      (SFinite.finiteWeight (draws (parent, ())).2,
        SFinite.pure (space (.index [count])) (parent, ())))
    (redraw count input draws child) = _
  rw [← SFinite.scale_bind, SFinite.pure_bind, redraw_apply]
  rfl

/-- Binding a uniform lane is the average over the lanes. -/
theorem uniform_bind {domain target : Space SFinite.realSource}
    (kernel : Hom (space (.index [count])) (SFinite.object target)) (anchor : domain.Carrier) :
    SFinite.bind (SFinite.ofProbability (Empty.uniformLaw count)) kernel =
      SFinite.laneAverage count (Nat.pos_of_neZero count)
        (fun lane : Fin count => Hom.constant domain (SFinite.object target) (kernel (lane, ())))
        anchor := by
  apply SFinite.Law.ext
  apply Measure.Measure.ext
  intro region measurable
  let test := Measure.ennrealIndicator region fun _ => Real.ENNReal.one
  have testMeasurable : Measure.ENNRealMeasurable target.toMeasurable test :=
    Measure.ENNRealMeasurable.indicator @measurable (Measure.ENNRealMeasurable.constant _ _)
  rw [Measure.apply_eq_lintegral_indicator _ @measurable,
    Measure.apply_eq_lintegral_indicator _ @measurable]
  change Measure.lintegral _ test = Measure.lintegral _ test
  rw [SFinite.bind_val, Measure.Measure.lintegral_bind _ _ testMeasurable]
  simp only [SFinite.toKernel_apply]
  rw [Pick.uniform_integral, SFinite.lintegral_laneAverage]
  rfl

/-- The gathered population of the parents with one child's parent written,
marked at the child. -/
noncomputable def placed (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child parent : Shape.Index [count]) :
    Hom (space (.tensor [count] (.index [count]))) (space (markedTy count result)) :=
  Space.pair (Hom.comp (gatherAt count input draws) (rewritten count child parent))
    (Hom.constant _ (space (.index [count])) child)

/-- The law a conditional move reaches from one mark at one new mark, at the
old mark's weight. -/
noncomputable def reached (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child parent : Fin count) :
    SFinite.Law (space (markedTy count result)) :=
  SFinite.map (placed count input draws (child, ()) (parent, ())) (ancestorsLaw count input draws)

/-- One new mark of the resampled population is the average, over the old
marks, of the laws reached at that new mark. -/
theorem gathered_mark (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (child : Fin count) :
    SFinite.bind (ancestorsLaw count input draws)
        (Hom.comp (markAt count result child) (gatherAt count input draws)) =
      SFinite.laneAverage count (Nat.pos_of_neZero count)
        (fun parent : Fin count =>
          Hom.constant (space (populationTy count result)) (SFinite.object _)
            (SFinite.scale (space (markedTy count result))
              (SFinite.finiteWeight (draws (parent, ())).2,
                reached count input draws child parent)))
        draws := by
  have same : Hom.comp (markAt count result child) (gatherAt count input draws) =
      Hom.comp (SFinite.scale (space (markedTy count result)))
        (Space.pair
          (Hom.constant _ SFinite.weightSpace (Real.ENNReal.finite
            (Inference.meanWeight (churchLanes count) fun index => draws index)))
          (Hom.comp (SFinite.unit (space (markedTy count result)))
            (Space.pair (gatherAt count input draws)
              (Hom.constant _ (space (.index [count])) ((child, ()) : Shape.Index [count]))))) :=
    Hom.ext fun parents => by
      show SFinite.scale (space (markedTy count result))
          (SFinite.finiteWeight (gatherAt count input draws parents (child, ())).2,
            SFinite.pure (space (markedTy count result))
              (gatherAt count input draws parents, (child, ()))) = _
      rw [gatherAt_apply]
      rfl
  rw [same, ← SFinite.bind_weight, SFinite.weight_const, ← SFinite.scale_bind]
  show SFinite.scale (space (markedTy count result))
      (Real.ENNReal.finite (Inference.meanWeight (churchLanes count) fun index => draws index),
        SFinite.map (Space.pair (gatherAt count input draws)
            (Hom.constant _ (space (.index [count])) ((child, ()) : Shape.Index [count])))
          (ancestorsLaw count input draws)) = _
  rw [← SFinite.scale_natural, resamples count input draws child]
  have moved := congrArg (fun hom => hom draws)
    (SFinite.extend_laneAverage (Nat.pos_of_neZero count)
      (fun parent : Fin count =>
        Hom.constant (space (populationTy count result)) (SFinite.object _)
          (SFinite.scale (space (.tensor [count] (.index [count])))
            (SFinite.finiteWeight (draws (parent, ())).2,
              SFinite.map (rewritten count (child, ()) (parent, ()))
                (ancestorsLaw count input draws))))
      (Hom.comp (SFinite.unit (space (markedTy count result)))
        (Space.pair (gatherAt count input draws)
          (Hom.constant _ (space (.index [count])) ((child, ()) : Shape.Index [count])))))
  refine moved.trans (SFinite.laneAverage_congr _ draws fun parent => ?_)
  show SFinite.map (Space.pair (gatherAt count input draws)
      (Hom.constant _ (space (.index [count])) ((child, ()) : Shape.Index [count])))
    (SFinite.scale (space (.tensor [count] (.index [count])))
      (SFinite.finiteWeight (draws (parent, ())).2,
        SFinite.map (rewritten count (child, ()) (parent, ()))
          (ancestorsLaw count input draws))) = _
  rw [SFinite.scale_natural]
  exact congrArg (fun law => SFinite.scale (space (markedTy count result))
      (SFinite.finiteWeight (draws (parent, ())).2, law))
    (SFinite.map_comp_apply (Space.pair (gatherAt count input draws)
        (Hom.constant _ (space (.index [count])) ((child, ()) : Shape.Index [count])))
      (rewritten count (child, ()) (parent, ())) (ancestorsLaw count input draws))

/-- A conditional move of resampling: from each mark, the average over the new
marks of the laws reached there. -/
def Moves (input : (environment context).Carrier)
    (move : Hom (space (markedTy count result)) (SFinite.object (space (markedTy count result)))) :
    Prop :=
  ∀ (draws : (space (populationTy count result)).Carrier) (parent : Fin count),
    move (draws, (parent, ())) =
      SFinite.laneAverage count (Nat.pos_of_neZero count)
        (fun child : Fin count =>
          Hom.constant (space (populationTy count result)) (SFinite.object _)
            (reached count input draws child parent))
        draws

/-- Resampling and a conditional move complete the square of the markings. -/
theorem square (input : (environment context).Carrier)
    {move : Hom (space (markedTy count result)) (SFinite.object (space (markedTy count result)))}
    (moves : Moves count input move)
    (draws : (space (populationTy count result)).Carrier) :
    SFinite.bind
        (Laws.embed .prob _
          (meaning (resampleProgram count) (Population.Resample.resample_safe count)
            (draws, input)))
        (mark count result) =
      SFinite.bind (mark count result draws) move := by
  have left : SFinite.bind
        (Laws.embed .prob _
          (meaning (resampleProgram count) (Population.Resample.resample_safe count)
            (draws, input)))
        (mark count result) =
      SFinite.laneAverage count (Nat.pos_of_neZero count)
        (fun child : Fin count => SFinite.laneAverage count (Nat.pos_of_neZero count)
          fun parent : Fin count =>
            Hom.constant (space (populationTy count result)) (SFinite.object _)
              (SFinite.scale (space (markedTy count result))
                (SFinite.finiteWeight (draws (parent, ())).2,
                  reached count input draws child parent)))
        draws := by
    rw [Population.Resample.resample_meaning]
    show SFinite.bind (SFinite.map (gatherAt count input draws) (ancestorsLaw count input draws))
      (mark count result) = _
    rw [SFinite.bind_map]
    unfold mark
    rw [SFinite.laneAverage_comp]
    have bound := congrArg (fun hom => hom draws)
      (SFinite.bind_laneAverage (Nat.pos_of_neZero count)
        (fun child => Hom.comp (markAt count result child) (gatherAt count input draws))
        (Hom.constant (space (populationTy count result)) (SFinite.object _)
          (ancestorsLaw count input draws)))
    refine bound.trans (SFinite.laneAverage_congr _ draws fun child => ?_)
    exact gathered_mark count input draws child
  have right : SFinite.bind (mark count result draws) move =
      SFinite.laneAverage count (Nat.pos_of_neZero count)
        (fun parent : Fin count => SFinite.laneAverage count (Nat.pos_of_neZero count)
          fun child : Fin count =>
            Hom.constant (space (populationTy count result)) (SFinite.object _)
              (SFinite.scale (space (markedTy count result))
                (SFinite.finiteWeight (draws (parent, ())).2,
                  reached count input draws child parent)))
        draws := by
    have bound := congrArg (fun hom => hom draws)
      (SFinite.extend_laneAverage (Nat.pos_of_neZero count) (markAt count result) move)
    refine bound.trans (SFinite.laneAverage_congr _ draws fun parent => ?_)
    show SFinite.bind (markAt count result parent draws) move = _
    rw [Marked.markAt_bind, moves draws parent]
    exact congrArg (fun hom => hom draws)
      (SFinite.scale_laneAverage (Nat.pos_of_neZero count)
        (Hom.constant (space (populationTy count result)) SFinite.weightSpace
          (SFinite.finiteWeight (draws (parent, ())).2))
        (fun child : Fin count =>
          Hom.constant (space (populationTy count result)) (SFinite.object _)
            (reached count input draws child parent)))
  rw [left, right, SFinite.laneAverage_comm]

end RePPL.Inference.SMC.Population.Conditional.Resample
