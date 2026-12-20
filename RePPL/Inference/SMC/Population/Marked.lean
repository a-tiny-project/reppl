module

public import RePPL.Inference.SMC.Population.Law
public import Probability.QuasiBorel.SFinite.Conditional

@[expose] public section

/-!
# Marked populations

A marked population is a population beside the index of one of its lanes
(`markedTy`). Its marked value is that lane's value (`reference`), a
quasi-Borel map because a population is an exponential from the index space.
The marking of a population puts each lane's index beside it at the lane's
share of the weight (`mark`): `(1 / count) Σ_i w_i δ_(population, i)`.

Reading the marked value of a marking is the population's empirical law
(`mark_reads`), and the marking has that law's mass (`mark_mass`); a kernel
that does not look at the mark binds the marking as a constant does
(`mark_constant`). So the marked law of a population law reads back the law the
population is weighted for (`marked_reads`), and a conditional law along this
marking (`Probability.QuasiBorel.SFinite.ConditionalLaw`) is conditional
sequential Monte Carlo's: a kernel from values to marked populations that
disintegrates the marked law and holds its value at the mark.
-/

set_option autoImplicit false

namespace RePPL.Inference.SMC.Population.Marked

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types
open SMC.Population.Law (lanes laneEmpirical)

variable (count : Nat) (result : Ty)

/-- A population beside the index of one of its lanes. -/
abbrev markedTy : Ty :=
  .product (.tensor [count] (.product result (.real .nonneg))) (.index [count])

/-- The marked lane's value. -/
noncomputable def reference : Hom (space (markedTy count result)) (space result) :=
  Hom.comp (Space.first (space result) (space (.real .nonneg)))
    (Space.evaluate (atomic (.index [count])) (space (.product result (.real .nonneg))))

theorem reference_apply
    (population : (space (.tensor [count] (.product result (.real .nonneg)))).Carrier)
    (lane : Shape.Index [count]) :
    reference count result (population, lane) = (population lane).1 :=
  rfl

/-- A population with one lane marked, at that lane's weight. -/
noncomputable def markAt (lane : Fin count) :
    Hom (space (.tensor [count] (.product result (.real .nonneg))))
      (SFinite.object (space (markedTy count result))) :=
  Hom.comp (SFinite.weightedPoint (space (markedTy count result)))
    (Space.pair
      (Hom.comp SFinite.finiteWeight
        (Hom.comp (Space.second (space result) SFinite.finiteWeightSpace)
          (Hom.comp (SFinite.laneAt (space result) lane) (lanes count result))))
      (Space.pair (Hom.identity _)
        (Hom.constant _ (atomic (.index [count])) (lane, ()))))

/-- Binding one lane's mark to a kernel is the kernel's law at that mark, at
the lane's weight. -/
theorem markAt_bind {next : Ty}
    (kernel : Hom (space (markedTy count result)) (SFinite.object (space next)))
    (lane : Fin count)
    (population : (space (.tensor [count] (.product result (.real .nonneg)))).Carrier) :
    SFinite.bind (markAt count result lane population) kernel =
      SFinite.scale (space next)
        (SFinite.finiteWeight (lanes count result population lane).2,
          kernel (population, (lane, ()))) := by
  show SFinite.bind (SFinite.scale (space (markedTy count result))
    (SFinite.finiteWeight (lanes count result population lane).2,
      SFinite.pure (space (markedTy count result)) (population, (lane, ())))) kernel = _
  rw [← SFinite.scale_bind, SFinite.pure_bind]

variable [NeZero count]

/-- The marking of a population: each lane's index beside the population, at
the lane's share of the weight. -/
noncomputable def mark :
    Hom (space (.tensor [count] (.product result (.real .nonneg))))
      (SFinite.object (space (markedTy count result))) :=
  SFinite.laneAverage count (Nat.pos_of_neZero count) (markAt count result)

/-- Reading the marked value of a population's marking is its empirical
law. -/
theorem mark_reads :
    Hom.comp (SFinite.extend (Hom.comp (SFinite.unit (space result)) (reference count result)))
        (mark count result) =
      laneEmpirical count result := by
  unfold mark laneEmpirical SFinite.empirical
  rw [SFinite.extend_laneAverage, SFinite.laneAverage_comp]
  refine congrArg (SFinite.laneAverage count (Nat.pos_of_neZero count))
    (funext fun lane => Hom.ext fun population => ?_)
  exact (SFinite.scale_bind _ _ _).symm.trans
    (congrArg (fun law => SFinite.scale (space result) (_, law)) (SFinite.pure_bind _ _))

/-- The marked law of a population law reads back the population's empirical
law. -/
theorem marked_reads
    (draws : SFinite.Law (space (.tensor [count] (.product result (.real .nonneg))))) :
    SFinite.bind (SFinite.bind draws (mark count result))
        (Hom.comp (SFinite.unit (space result)) (reference count result)) =
      SFinite.bind draws (laneEmpirical count result) := by
  rw [SFinite.bind_assoc, mark_reads]

/-- A kernel with one law at every mark of a population binds that
population's marking as the constant kernel at the law does. -/
theorem mark_constant {next : Ty}
    (kernel : Hom (space (markedTy count result)) (SFinite.object (space next)))
    (population : (space (.tensor [count] (.product result (.real .nonneg)))).Carrier)
    (law : SFinite.Law (space next))
    (same : ∀ lane : Fin count, kernel (population, (lane, ())) = law) :
    SFinite.bind (mark count result population) kernel =
      SFinite.bind (mark count result population)
        (Hom.constant (space (markedTy count result)) (SFinite.object (space next)) law) := by
  show (Hom.comp (SFinite.extend kernel) (mark count result)) population =
    (Hom.comp (SFinite.extend (Hom.constant _ _ law)) (mark count result)) population
  unfold mark
  rw [SFinite.extend_laneAverage, SFinite.extend_laneAverage]
  refine SFinite.laneAverage_congr _ population fun lane => ?_
  show SFinite.bind (markAt count result lane population) kernel =
    SFinite.bind (markAt count result lane population) (Hom.constant _ _ law)
  rw [markAt_bind, markAt_bind, same lane]
  rfl

/-- A population's marking has its empirical law's mass: the two bind a
constant kernel alike. -/
theorem mark_mass {next : Ty}
    (population : (space (.tensor [count] (.product result (.real .nonneg)))).Carrier)
    (law : SFinite.Law (space next)) :
    SFinite.bind (mark count result population)
        (Hom.constant (space (markedTy count result)) (SFinite.object (space next)) law) =
      SFinite.bind (laneEmpirical count result population)
        (Hom.constant (space result) (SFinite.object (space next)) law) := by
  rw [← mark_reads count result]
  show _ = SFinite.bind (SFinite.bind (mark count result population)
    (Hom.comp (SFinite.unit (space result)) (reference count result))) _
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun held => ?_
  show law = SFinite.bind (SFinite.pure (space result) (reference count result held))
    (Hom.constant (space result) (SFinite.object (space next)) law)
  exact (SFinite.pure_bind (reference count result held)
    (Hom.constant (space result) (SFinite.object (space next)) law)).symm

end RePPL.Inference.SMC.Population.Marked
