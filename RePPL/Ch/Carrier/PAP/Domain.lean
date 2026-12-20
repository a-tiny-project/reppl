module

public import Probability.Analysis.PAP.Boxes
public import Probability.Analysis.PAP.Measurable
public import Probability.Analysis.PAP.Piecewise
public import Probability.Analysis.Real.PowerSeries.Reciprocal
public import RePPL.Ch.Carrier.Domain
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Domain

open Probability.Measure
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real.FiniteVector (carrier is_open_univ)
open Probability.Analysis.Real.PowerSeries
open Probability.Analysis.PAP

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.nonnegative_analytic {dimension : Nat}
    (coordinate : Fin dimension) :
    AnalyticSet (fun point : carrier dimension => le zero (point coordinate)) :=
  analytic_set_congr
    (fun _ =>
      ⟨fun below => neg_nonpositive_iff.mpr below.2,
        fun above => ⟨True.intro, neg_nonpositive_iff.mp above⟩⟩)
    (analytic_set_sublevel
      (analytic_on_neg (analytic_on_coordinate (is_open_univ dimension) coordinate)))

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.negative_analytic {dimension : Nat}
    (coordinate : Fin dimension) :
    CAnalytic (fun point : carrier dimension => ¬le zero (point coordinate)) := by
  refine c_analytic_congr (fun point => ?_)
    (c_analytic_of_analytic (analytic_set_open (analytic_superlevel_open
      (analytic_on_neg (analytic_on_coordinate (is_open_univ dimension) coordinate)) zero)))
  constructor
  · rintro ⟨_, above⟩ nonnegative
    exact Probability.Measure.Real.not_lt_iff_le.mpr (neg_nonpositive_iff.mp nonnegative) above
  · intro notNonnegative
    exact ⟨True.intro,
      Classical.byContradiction fun notAbove =>
        notNonnegative
          (neg_nonpositive_iff.mpr (Probability.Measure.Real.not_lt_iff_le.mp notAbove))⟩

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.above_analytic {dimension : Nat}
    (coordinate : Fin dimension) (bound : selection.Carrier) :
    AnalyticSet (fun point : carrier dimension => lt bound (point coordinate)) :=
  analytic_set_congr (fun _ => ⟨fun above => above.2, fun above => ⟨True.intro, above⟩⟩)
    (analytic_set_open
      (analytic_superlevel_open (analytic_on_coordinate (is_open_univ dimension) coordinate) bound))

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.not_above_analytic {dimension : Nat}
    (coordinate : Fin dimension) (bound : selection.Carrier) :
    CAnalytic (fun point : carrier dimension => ¬lt bound (point coordinate)) := by
  refine c_analytic_congr (fun point => ?_)
    (c_analytic_of_analytic (analytic_set_sublevel (analytic_on_sub
      (analytic_on_coordinate (is_open_univ dimension) coordinate)
      (analytic_on_constant (is_open_univ dimension) bound))))
  have below : le (sub (point coordinate) bound) zero ↔ le (point coordinate) bound := by
    rw [← add_le_add_right_iff (shift := bound), sub_add_cancel, zero_add]
  exact ⟨fun inside => Probability.Measure.Real.not_lt_iff_le.mpr (below.mp inside.2),
    fun notAbove => ⟨True.intro, below.mpr (Probability.Measure.Real.not_lt_iff_le.mp notAbove)⟩⟩

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.not_below_analytic {dimension : Nat}
    (coordinate : Fin dimension) (bound : selection.Carrier) :
    CAnalytic (fun point : carrier dimension => ¬le (point coordinate) bound) := by
  refine c_analytic_congr (fun point => ?_)
    (c_analytic_of_analytic (analytic_set_open (analytic_superlevel_open
      (analytic_on_sub (analytic_on_coordinate (is_open_univ dimension) coordinate)
        (analytic_on_constant (is_open_univ dimension) bound))
      zero)))
  rw [sub_positive_iff]
  constructor
  · rintro ⟨_, above⟩ below
    exact Probability.Measure.Real.not_lt_iff_le.mpr below above
  · intro notBelow
    exact ⟨True.intro,
      Classical.byContradiction fun notAbove =>
        notBelow (Probability.Measure.Real.not_lt_iff_le.mp notAbove)⟩

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.zero_analytic {dimension : Nat}
    (coordinate : Fin dimension) :
    AnalyticSet (fun point : carrier dimension => point coordinate = zero) := by
  refine analytic_set_congr (fun point => ?_)
    (analytic_set_inter
      (analytic_set_sublevel (analytic_on_coordinate (is_open_univ dimension) coordinate))
      (Syntax.Type.Domain.nonnegative_analytic coordinate))
  constructor
  · rintro ⟨⟨_, upper⟩, lower⟩
    exact le_antisymm upper lower
  · intro vanished
    have reflexive := Probability.Real.Construction.Dedekind.le_refl zero
    exact ⟨⟨True.intro, show le (point coordinate) zero from vanished ▸ reflexive⟩,
      show le zero (point coordinate) from vanished ▸ reflexive⟩

private theorem _root_.RePPL.Ch.Syntax.Type.Domain.either_analytic {dimension : Nat}
    {first second : carrier dimension → Prop} (firstAnalytic : CAnalytic first)
    (secondAnalytic : CAnalytic second) : CAnalytic (fun point => first point ∨ second point) := by
  refine c_analytic_congr (first := Set.iUnion (twoValues first second)) (fun point => ?_)
    (c_analytic_iUnion fun index => ?_)
  · constructor
    · rintro ⟨index, inside⟩
      rcases index with _ | _ | index
      · exact Or.inl inside
      · exact Or.inr inside
      · exact Or.inl inside
    · rintro (inside | inside)
      · exact ⟨0, inside⟩
      · exact ⟨1, inside⟩
  · rcases index with _ | _ | index
    · exact firstAnalytic
    · exact secondAnalytic
    · exact firstAnalytic

@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Domain.holds_analytic (d : Syntax.Type.Domain)
    {dimension : Nat} (coordinate : Fin dimension) :
    AnalyticSet (fun point : carrier dimension => d.Holds (point coordinate)) ∧
      CAnalytic (fun point : carrier dimension => ¬d.Holds (point coordinate)) := by
  cases d with
  | all =>
      refine ⟨analytic_set_univ dimension,
        c_analytic_congr (fun _ => ?_) (c_analytic_of_analytic (analytic_set_empty dimension))⟩
      exact ⟨False.elim, fun outside => outside True.intro⟩
  | nonneg =>
      exact ⟨Syntax.Type.Domain.nonnegative_analytic coordinate,
        Syntax.Type.Domain.negative_analytic coordinate⟩
  | positive =>
      exact ⟨Syntax.Type.Domain.above_analytic coordinate zero,
        Syntax.Type.Domain.not_above_analytic coordinate zero⟩
  | nonzero =>
      refine ⟨analytic_set_open (is_open_nonzero coordinate),
        c_analytic_congr (fun _ => ?_)
          (c_analytic_of_analytic (Syntax.Type.Domain.zero_analytic coordinate))⟩
      exact ⟨fun vanished nonzero => nonzero vanished,
        fun notNonzero => Classical.byContradiction notNonzero⟩
  | aboveMinusOne =>
      exact ⟨Syntax.Type.Domain.above_analytic coordinate (selection.ofRat (-1)),
        Syntax.Type.Domain.not_above_analytic coordinate (selection.ofRat (-1))⟩
  | unitInterval =>
      refine ⟨analytic_set_congr (fun _ => Iff.rfl)
          (analytic_set_inter (Syntax.Type.Domain.nonnegative_analytic coordinate) ?_),
        c_analytic_congr (fun _ => ?_)
          (Syntax.Type.Domain.either_analytic (Syntax.Type.Domain.negative_analytic coordinate)
            (Syntax.Type.Domain.not_below_analytic coordinate one))⟩
      · refine analytic_set_congr (fun point => ?_)
          (analytic_set_sublevel (analytic_on_sub
            (analytic_on_coordinate (is_open_univ dimension) coordinate)
            (analytic_on_constant (is_open_univ dimension) one)))
        change (True ∧ le (sub (point coordinate) one) zero) ↔ le (point coordinate) one
        rw [← add_le_add_right_iff (shift := one), sub_add_cancel, zero_add]
        exact ⟨And.right, fun below => ⟨True.intro, below⟩⟩
      · exact ⟨fun outside => (Classical.not_and_iff_not_or_not).mpr outside,
          fun outside => (Classical.not_and_iff_not_or_not).mp outside⟩

end RePPL.Ch.Domain
