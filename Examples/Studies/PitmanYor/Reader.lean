module

public import Examples.Studies.PitmanYor
public import RePPL.Ch.Exact.Representation.View
public import RePPL.Ch.Exact.Representation.CategoricalLaw
public import RePPL.Distributions.Categorical.Law
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.PitmanYor.Reader

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Type RePPL.Ch.Exact.Table.Categorical RePPL.Ch.Exact.Representation.CategoricalLaw RePPL.Ch.Exact.Term RePPL.Ch.Exact
open Probability.Discrete
open RePPL.Ch.Exact.Check.Enumeration (listSum)
open Probability.Linear.Rational (listSum)

variable (n : Nat)

def weight (seating : List Nat) (lane : Lane n) : NNRat :=
  if nonnegative : 0 ≤ share n seating lane then ⟨share n seating lane, nonnegative⟩ else 0

def laneTable (weights : Lane n → NNRat) : FiniteMeasure (Lane n) :=
  ⟨(lanes n).map fun lane => (lane, weights lane)⟩

def laneShares (seating : List Nat) : FiniteMeasure (Lane n) :=
  if nonzero : (laneTable n (weight n seating)).total ≠ 0 then
    (laneTable n (weight n seating)).scale (NNRat.inverse _ nonzero)
  else
    laneTable n fun _ =>
      ⟨Shape.reciprocalCount [n + 1], Domain.holdsRat_nonneg (Shape.reciprocalCount_nonneg [n + 1])⟩

private theorem laneRows_rational (weights : Lane n → NNRat) :
    laneRows (n + 1) (fun lane => NNTerm.ofNNRat (weights lane)) =
      Table.ofFinite (laneTable n weights) :=
  congrArg Table.mk
    (List.map_map (g := fun entry : Lane n × NNRat => (entry.1, NNTerm.ofNNRat entry.2))
      (f := fun lane => (lane, weights lane)) (l := lanes n)).symm

noncomputable section

open RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Space Probability.Real Probability.Real.Construction.Dedekind

private theorem laneShares_table (n : Nat) (seating : List Nat) :
    categoricalTable? (n + 1) (fun lane => NNTerm.ofNNRat (weight n seating lane)) =
      some (Table.ofFinite (laneShares n seating)) := by
  have rows := laneRows_rational n (weight n seating)
  have total : (laneRows (n + 1) fun lane => NNTerm.ofNNRat (weight n seating lane)).total =
      NNTerm.ofNNRat (laneTable n (weight n seating)).total := by rw [rows, Table.total_ofFinite]
  unfold laneShares
  by_cases nonzero : (laneTable n (weight n seating)).total ≠ 0
  · have decided := NNTerm.positive?_ofNNRat nonzero
    have positive := (NNTerm.positive?_sound decided).mp rfl
    rw [categoricalTable?_of_positive (by rw [total]; exact decided), dite_eq_left nonzero]
    refine congrArg some
      (Eq.trans
        (congrArg (Table.divide _)
          (Subtype.ext (congrArg (fun weight : NNTerm => weight.val) total) : (⟨_, _⟩ : PosTerm) =
            ⟨(NNTerm.ofNNRat _).val, positive⟩))
        ?_)
    rw [rows]
    exact Table.divide_ofFinite _ nonzero positive
  · have refused : (NNTerm.ofNNRat 0).positive? = some false := by
      show some (decide ((0 : Rat) < 0)) = some false
      rw [decide_eq_false Rat.lt_irrefl]
    rw [Decidable.not_not.mp nonzero] at total
    rw [categoricalTable?_of_not_positive (by rw [total]; exact refused), dite_eq_right nonzero]
    exact congrArg some
      (laneRows_rational n fun _ =>
        ⟨Shape.reciprocalCount [n + 1],
          Domain.holdsRat_nonneg (Shape.reciprocalCount_nonneg [n + 1])⟩)

private theorem seatWeight_denote (n : Nat) (z : List Nat) (lane : Lane n) :
    (NNTerm.ofNNRat (weight n z lane)).denote = weightsAt n z lane := by
  rw [NNTerm.denote_ofNNRat, seatWeights_eval, NNReal.ofReal_ofRat]
  unfold weight
  split
  · rfl
  · exact NNReal.ofRat_zero

@[trust_claim] theorem categoricalSeatDraw_law (n : Nat) (z : List Nat)
    {environment : FirstOrderContext [.list .nat]}
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := [.list .nat]) environment
      (.index [n + 1]) (RePPL.Distributions.Categorical.Code.code (n + 1) (seatWeights (n := n)))) :
    reading.kernel (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat z, ()) =
      (laneShares n z).toMeasure (Probability.Measure.Space.discrete (Lane n)) := by
  calc
    reading.kernel _ = laneDraw (n + 1) (weightsAt n z) :=
      RePPL.Distributions.Categorical.Law.code_reading (seatWeights_pure n) reading _
    _ = laneDraw (n + 1) (fun lane => (NNTerm.ofNNRat (weight n z lane)).denote) :=
      congrArg (laneDraw (n + 1)) (funext fun lane => (seatWeight_denote n z lane).symm)
    _ = (Table.ofFinite (laneShares n z)).toMeasure _ :=
      (categoricalTable?_sound _ (laneShares_table n z)).symm
    _ = _ := Table.toMeasure_ofFinite _ _

end

end Examples.Studies.PitmanYor.Reader
