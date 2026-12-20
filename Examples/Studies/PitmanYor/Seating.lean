module
import RePPL.Ch.Syntax.EvalSimp
meta import Trust.Claim

public import Examples.Studies.PitmanYor.Exchange
public import Examples.Studies.PitmanYor.Reader
public import RePPL.Distributions.Categorical.Call
public import Probability.Measure.Configuration.Position

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.PitmanYor.Seating

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Exact.Table.Categorical RePPL.Ch.Exact.Representation.CategoricalLaw RePPL.Ch.Exact.Term RePPL.Ch.Exact RePPL.Ch.Exact.Representation RePPL.Ch.Exact.Representation.View RePPL.Ch.Carrier.Lanes RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space Probability.Discrete
open Probability.Real Probability.Real.Construction.Dedekind
open scoped Probability.Real.Grind Classical
noncomputable section

ch def seatAppend {n : Nat} (seating : List ℕ) (lane : Fin [n + 1]) ⊢ List ℕ :=
  foldr (fun (entry : ℕ) => fun (rest : List ℕ) => entry :: rest) [(laneLabels (n := n))[lane]] seating

def categoricalSeatStep (n : Nat) : Code [.list .nat] .prob (.list .nat) :=
  ch% seating ⊢ do
    let lane ← RePPL.Distributions.Categorical.Code.code (n + 1) (seatWeights (n := n))
    return seatAppend (n := n)

def categoricalSeating (n : Nat) : Nat → Code [] .prob (.list .nat)
  | 0 => ch% pure []
  | r + 1 =>
      ch% do
          let seating ← categoricalSeating n r
          categoricalSeatStep n

abbrev seatList (z : List Nat) : (Ty.list .nat).denote Core.base :=
  Surface.Derived.ListLaw.denoteEncode Core.base .nat z

def seatingStepTable (n : Nat) (z : List Nat) : FiniteMeasure (List Nat) :=
  (Table.pruneFinite (Reader.laneShares n z)).bind fun lane =>
    FiniteMeasure.dirac (z ++ [lane.1.val])

def seatingTable (n : Nat) : Nat → FiniteMeasure (List Nat)
  | 0 => FiniteMeasure.dirac []
  | r + 1 => (Table.pruneFinite (seatingTable n r)).bind (seatingStepTable n)

private theorem pruneFinite_map {α β : Type} (function : α → β) (measure : FiniteMeasure α) :
    Table.pruneFinite (measure.map function) = (Table.pruneFinite measure).map function := by
  obtain ⟨rows⟩ := measure
  apply congrArg FiniteMeasure.mk
  show List.filter (fun row => !(row.2.val == 0)) (Probability.Discrete.mapWeights function rows) =
    Probability.Discrete.mapWeights function (List.filter (fun row => !(row.2.val == 0)) rows)
  induction rows with
  | nil => rfl
  | cons row rows induction =>
      obtain ⟨value, weight⟩ := row
      by_cases zero : weight.val = 0 <;> simp [zero, Probability.Discrete.mapWeights, induction]

private theorem bind_map_eq {α β γ : Type} (function : α → β) (measure : FiniteMeasure α)
    (kernel : β → FiniteMeasure γ) :
    (measure.map function).bind kernel = measure.bind fun value => kernel (function value) := by
  obtain ⟨rows⟩ := measure
  induction rows with
  | nil => rfl
  | cons row rows induction =>
      obtain ⟨value, weight⟩ := row
      have rest := congrArg FiniteMeasure.weights induction
      exact congrArg FiniteMeasure.mk (congrArg (_ ++ ·) rest)

theorem categoricalSeating_reading (n : Nat) :
    (r : Nat) →
      Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := []) (True.intro : FirstOrderContext [])
        (.list .nat) (categoricalSeating n r)
  | 0 => Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret rfl
  | r + 1 =>
      (categoricalSeating_reading n r).bind
        ((RePPL.Distributions.Categorical.Call.callInterpretation (n + 1)
            ((ValueEvidence.build? (context := [.list .nat])
                (FirstOrderContext.cons (context := []) (.list .nat)
                  (True.intro : FirstOrderContext []))
                (.tensor [n + 1] (.real .nonneg)) (seatWeights (n := n))).reconstruct
              (by repeat constructor))).bind
          (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (value := seatAppend (n := n)) rfl))

private theorem weight_denote (n : Nat) (z : List Nat) (lane : Lane n) :
    (NNTerm.ofNNRat (Reader.weight n z lane)).denote = weightsAt n z lane := by
  rw [NNTerm.denote_ofNNRat, seatWeights_eval, NNReal.ofReal_ofRat]
  unfold Reader.weight
  split
  · rfl
  · exact NNReal.ofRat_zero

theorem laneTable_total {n : Nat} {z : List Nat} (valid : Valid z) (fits : z.length ≤ n) :
    (Reader.laneTable n (Reader.weight n z)).total = 1 := by
  apply NNRat.ext
  apply NNReal.ofRat_injective
  have rows : laneRows (n + 1) (fun lane => NNTerm.ofNNRat (Reader.weight n z lane)) =
      Table.ofFinite (Reader.laneTable n (Reader.weight n z)) :=
    congrArg Table.mk
      (List.map_map (g := fun entry : Lane n × NNRat => (entry.1, NNTerm.ofNNRat entry.2))
        (f := fun lane => (lane, Reader.weight n z lane)) (l := lanes n)).symm
  have total := laneRows_total (fun lane => NNTerm.ofNNRat (Reader.weight n z lane))
  rw [rows, Table.total_ofFinite, NNTerm.denote_ofNNRat] at total
  simp only [weight_denote] at total
  exact total.trans ((seatWeights_total valid fits).trans NNReal.ofRat_one.symm)

theorem laneShares_valid {n : Nat} {z : List Nat} (valid : Valid z) (fits : z.length ≤ n) :
    Reader.laneShares n z = Reader.laneTable n (Reader.weight n z) := by
  have total := laneTable_total valid fits
  have nonzero : (Reader.laneTable n (Reader.weight n z)).total ≠ 0 := by rw [total]; decide
  rw [Reader.laneShares, dite_eq_left nonzero]
  have inverse : NNRat.inverse (Reader.laneTable n (Reader.weight n z)).total nonzero = 1 := by
    apply NNRat.ext
    rw [NNRat.val_inverse, total]
    decide +kernel
  rw [inverse, FiniteMeasure.scale_one]

private theorem integral_rows {α : Type} (μ : FiniteMeasure α) {f g : α → NNRat}
    (same : ∀ row ∈ μ.weights, row.2 ≠ 0 → f row.1 = g row.1) : μ.integral f = μ.integral g := by
  obtain ⟨rows⟩ := μ
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      change row.2 * f row.1 + (FiniteMeasure.mk rows).integral f =
        row.2 * g row.1 + (FiniteMeasure.mk rows).integral g
      rw [ih (fun entry member => same entry (List.Mem.tail _ member))]
      by_cases zero : row.2 = 0
      · rw [zero, NNRat.zero_mul, NNRat.zero_mul]
      · rw [same row (List.Mem.head _) zero]

private theorem laneTable_mass (n : Nat) (w : Lane n → NNRat) (a : Lane n) :
    (Reader.laneTable n w).mass a = w a := by
  have general : ∀ keys : List (Lane n),
      keys.Nodup →
        (FiniteMeasure.mk (keys.map fun k => (k, w k))).mass a = if a ∈ keys then w a else 0 := by
    intro keys distinct
    induction keys with
    | nil => rfl
    | cons k keys ih =>
        change (if k = a then w k else 0) +
          (FiniteMeasure.mk (keys.map fun k => (k, w k))).mass a = _
        rw [ih distinct.tail]
        by_cases same : k = a
        · subst k; simp [(List.nodup_cons.mp distinct).1]
        · simp [same, Ne.symm same]
  rw [Reader.laneTable, general _ (indexLanes (n + 1)).enumeration.nodup,
    ite_eq_left ((indexLanes (n + 1)).enumeration.complete a)]

private theorem step_snoc (n : Nat) (z w : List Nat) (a : Nat) :
    (seatingStepTable n w).mass (z ++ [a]) =
      if w = z then (Reader.laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0)
      else 0 := by
  rw [seatingStepTable, FiniteMeasure.mass_bind, Table.pruneFinite_equivalent _ _]
  by_cases same : w = z
  · subst w
    rw [ite_eq_left rfl]
    apply FiniteMeasure.integral_congr
    intro lane
    rw [FiniteMeasure.mass_dirac]
    simp
  · rw [ite_eq_right same]
    refine (FiniteMeasure.integral_congr _ (fun lane => ?_)).trans
      (FiniteMeasure.integral_zero_function _)
    rw [FiniteMeasure.mass_dirac, ite_eq_right]
    intro equal
    exact same (List.append_inj' equal (by simp)).1

private theorem table_snoc (n r : Nat) (z : List Nat) (a : Nat) :
    (seatingTable n (r + 1)).mass (z ++ [a]) =
      (seatingTable n r).mass z *
        (Reader.laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0) := by
  rw [seatingTable, FiniteMeasure.mass_bind, Table.pruneFinite_equivalent _ _]
  simp only [step_snoc]
  calc
    _ = (seatingTable n r).integral (fun w =>
      (Reader.laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0) *
        (if w = z then 1 else 0)) := by
      apply FiniteMeasure.integral_congr
      intro w
      split <;> simp
    _ = _ := by
      rw [FiniteMeasure.integral_mul_left, ← FiniteMeasure.mass_eq_integral_indicator,
        NNRat.mul_comm]

private theorem laneShares_label {n : Nat} {z : List Nat} (valid : Valid z) (fits : z.length ≤ n)
    (a : Nat) :
    (Reader.laneShares n z).integral (fun lane => if lane.1.val = a then 1 else 0) =
      if bound : a < n + 1 then Reader.weight n z (⟨a, bound⟩, ()) else 0 := by
  rw [laneShares_valid valid fits]
  by_cases bound : a < n + 1
  · rw [dite_eq_left bound]
    have equal : ∀ lane : Lane n, lane.1.val = a ↔ lane = (⟨a, bound⟩, ()) := by
      intro lane
      constructor
      · intro same; apply Prod.ext; exact Fin.ext same; cases lane.2; rfl
      · intro same; exact congrArg (fun k : Lane n => k.1.val) same
    simp only [equal]
    rw [← FiniteMeasure.mass_eq_integral_indicator, laneTable_mass]
  · rw [dite_eq_right bound]
    refine (FiniteMeasure.integral_congr _ (fun lane => ?_)).trans
      (FiniteMeasure.integral_zero_function _)
    rw [ite_eq_right (by have := lane.1.isLt; omega)]

private theorem table_nil (n r : Nat) : (seatingTable n (r + 1)).mass [] = 0 := by
  rw [seatingTable, FiniteMeasure.mass_bind, Table.pruneFinite_equivalent _ _]
  refine (FiniteMeasure.integral_congr _ (fun z => ?_)).trans
    (FiniteMeasure.integral_zero_function _)
  rw [seatingStepTable, FiniteMeasure.mass_bind, Table.pruneFinite_equivalent _ _]
  refine (FiniteMeasure.integral_congr _ (fun lane => ?_)).trans
    (FiniteMeasure.integral_zero_function _)
  simp

private theorem snoc_induction {P : List Nat → Prop} (nil : P []) (snoc : ∀ z a, P z → P (z ++ [a]))
    (z : List Nat) : P z := by
  have reverse : ∀ w : List Nat, P w.reverse := by
    intro w
    induction w with
    | nil => exact nil
    | cons a w ih => simpa only [List.reverse_cons] using snoc w.reverse a ih
  simpa only [List.reverse_reverse] using reverse z.reverse

@[trust_claim] theorem seatingTable_support {n r : Nat} (fits : r ≤ n) (z : List Nat)
    (nonzero : (seatingTable n r).mass z ≠ 0) : Valid z ∧ z.length = r := by
  induction r generalizing z with
  | zero =>
      have equal : z = [] := by
        apply Classical.byContradiction
        intro differs
        exact nonzero (by simp [seatingTable, Ne.symm differs])
      subst z
      exact ⟨.nil, rfl⟩
  | succ r ih =>
      induction z using snoc_induction with
      | nil => exact False.elim (nonzero (table_nil n r))
      | snoc z a _ =>
          rw [table_snoc] at nonzero
          have priorMass : (seatingTable n r).mass z ≠ 0 := by
            intro zero; exact nonzero (by rw [zero, NNRat.zero_mul])
          obtain ⟨valid, length⟩ := ih (by omega) z priorMass
          have prefixFits : z.length ≤ n := by omega
          rw [laneShares_label valid prefixFits] at nonzero
          split at nonzero
          next bound =>
            have positive : Reader.weight n z (⟨a, bound⟩, ()) ≠ 0 := by
              intro zero; exact nonzero (by rw [zero, NNRat.mul_zero])
            have supported : weightsAt n z (⟨a, bound⟩, ()) ≠ NNReal.zero := by
              rw [← weight_denote]
              intro zero
              apply positive
              apply NNRat.ext
              exact ofRat_injective ((congrArg NNReal.toReal zero).trans
                (NNReal.toReal_zero.trans ofRat_zero.symm))
            exact ⟨seatWeights_valid valid _ supported, by simp [length]⟩
          next _ => exact False.elim (nonzero (NNRat.mul_zero _))

private theorem seatingMass_append (z : List Nat) (a : Nat) :
    seatingMass 1 (1 / 2) (z ++ [a]) = seatingMass 1 (1 / 2) z * seatFactor 1 (1 / 2) z a := by
  have general : ∀ (start : List Nat × selection.Carrier),
      (z.foldl (fun state a => (state.1 ++ [a], state.2 * seatFactor 1 (1 / 2) state.1 a))
          start).1 = start.1 ++ z := by
    induction z with
    | nil => intro start; simp
    | cons a z ih => intro start; simp only [List.foldl_cons, ih]; simp [List.append_assoc]
  simp only [seatingMass, List.foldl_append, List.foldl_cons, List.foldl_nil, general,
    List.nil_append]

private theorem mass_valid {n : Nat} {z : List Nat} (valid : Valid z) (fits : z.length ≤ n) :
    selection.ofRat ((seatingTable n z.length).mass z).val = seatingMass 1 (1 / 2) z := by
  induction valid with
  | nil => simp [seatingTable, seatingMass, ofRat_one]; exact Probability.Real.Grind.one_eq
  | @snoc z a valid bound ih =>
      have prefixFits : z.length ≤ n := by simpa using Nat.le_trans (by simp) fits
      have laneBound : a < n + 1 := by have := valid.tables_le_length; omega
      simp only [List.length_append, List.length_singleton]
      rw [table_snoc, laneShares_label valid prefixFits, dite_eq_left laneBound]
      rw [show ((seatingTable n z.length).mass z * Reader.weight n z (⟨a, laneBound⟩, ())).val =
          ((seatingTable n z.length).mass z).val * (Reader.weight n z (⟨a, laneBound⟩, ())).val
          from rfl,
        ofRat_mul, ih prefixFits, seatingMass_append]
      congr 1
      exact (congrArg NNReal.toReal (weight_denote n z (⟨a, laneBound⟩, ()))).trans
        (Exchange.seatWeights_factor valid prefixFits _)

@[trust_claim] theorem seatingTable_mass {n r : Nat} (fits : r ≤ n) (z : List Nat) :
    selection.ofRat ((seatingTable n r).mass z).val =
      if Valid z ∧ z.length = r then eppf 1 (1 / 2) z else 0 := by
  classical
  by_cases supported : Valid z ∧ z.length = r
  · rw [ite_eq_left supported, ← supported.2, mass_valid supported.1 (supported.2 ▸ fits)]
    exact seating_mass_eq_eppf Exchange.appendix_params supported.1
  · rw [ite_eq_right supported]
    have zero : (seatingTable n r).mass z = 0 := by
      apply Classical.byContradiction
      intro nonzero
      exact supported (seatingTable_support fits z nonzero)
    rw [zero]
    exact ofRat_zero.trans Probability.Real.Grind.zero_eq

private theorem embed_seatList (z : List Nat) :
    embed (.list .nat) (seatList z) =
      Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat z := by
  show Probability.Tree.mapFields _ (Surface.Derived.ListLaw.denoteEncode Core.base .nat z) = _
  simp only [Surface.Derived.ListLaw.denoteEncode_eq_cast]
  refine Eq.trans
    (congrArg (fun function => Probability.Tree.mapFields function _)
      (funext fun sort => funext fun ctor => funext fun field => ?_))
    (Probability.Tree.mapFields_identity _)
  rcases ctor with ⟨ctor, bound⟩
  rcases sort with _ | sort
  · rcases ctor with _ | _ | ctor
    · rfl
    · rfl
    · change ctor + 2 < 2 at bound
      omega
  · change ctor < 0 at bound
    omega

theorem seatingTable_measure (n r : Nat) :
    embedMeasure (.list .nat) ((seatingTable n r).map seatList) =
      ((seatingTable n r).map
          (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat)).toMeasure
        (FirstOrder.list .nat).space := by
  rw [embedMeasure]
  refine FiniteMeasure.toMeasure_eq_of_equivalent _ ((FiniteMeasure.map_comp _ _ _).trans ?_)
  simp only [embed_seatList]
  exact FiniteMeasure.Equivalent.refl _

private theorem seatingClosedContext : FirstOrderContext [] := True.intro

private abbrev sourceSeatList (z : List Nat) : (Ty.list .nat).denote Carrier.Base.base :=
  Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat z

private theorem sourceFoldr_append (label : Nat) :
    ∀ z : List Nat,
      z.foldr
          (fun head rest =>
            Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat
              (head :: Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat rest))
          (sourceSeatList [label]) = sourceSeatList (z ++ [label])
  | [] => rfl
  | head :: tail => by
      rw [List.foldr_cons, sourceFoldr_append label tail,
        Surface.Derived.ListLaw.denoteDecode_encode]
      rfl

private theorem seatAppend_source_eval (n : Nat) (lane : Lane n) (z : List Nat) :
    (seatAppend (n := n)).eval Carrier.Base.base rfl (lane, sourceSeatList z, ()) =
      sourceSeatList (z ++ [lane.1.val]) := by
  have initial : Phrase.eval Carrier.Base.base
        (Surface.Derived.List.consValue ((laneLabels (n := n)).tensorIndex (Val.var Var.head))
          Surface.Derived.List.nilValue : Val [.index [n + 1], .list .nat] (.list .nat))
        rfl (lane, sourceSeatList z, ()) = sourceSeatList [lane.1.val] := by
    refine (Surface.Derived.ListLaw.eval_consValue Carrier.Base.base _ _).trans ?_
    rw [Surface.Derived.ListLaw.eval_nilValue, Surface.Derived.ListLaw.denoteDecode_encode]
    simp only [phrase_eval, Var.get, laneLabels]
    rfl
  have step : ∀ (head : Nat) (rest : (Ty.list .nat).denote Carrier.Base.base),
      Phrase.eval Carrier.Base.base
          (Surface.Derived.List.consValue (Val.var Var.head.tail) (Val.var Var.head) : Val
            [.list .nat, .nat, .index [n + 1], .list .nat] (.list .nat))
          rfl (rest, head, lane, sourceSeatList z, ()) =
        Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat
          (head :: Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat rest) := by
    intro head rest
    refine (Surface.Derived.ListLaw.eval_consValue Carrier.Base.base _ _).trans ?_
    simp only [phrase_eval, Var.get]
  simp only [seatAppend, Val.listFold, Phrase.listFold]
  rw [Surface.Derived.ListLaw.eval_foldValue Carrier.Base.base rfl rfl rfl]
  simp only [Val.listCons, Phrase.listCons, Val.listNil, Phrase.listNil, phrase_eval, Var.get,
    Ty.share, initial, step]
  rw [show Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat (sourceSeatList z) = z
      from Surface.Derived.ListLaw.denoteDecode_encode _ _ _]
  exact sourceFoldr_append _ z

private theorem seatingStep_reading (n : Nat) :
    Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := [.list .nat])
      (FirstOrderContext.cons (context := []) (.list .nat) seatingClosedContext) (.list .nat)
      (categoricalSeatStep n) :=
  (RePPL.Distributions.Categorical.Call.callInterpretation (n + 1)
      ((ValueEvidence.build? (context := [.list .nat])
          (FirstOrderContext.cons (context := []) (.list .nat) seatingClosedContext)
          (.tensor [n + 1] (.real .nonneg)) (seatWeights (n := n))).reconstruct
        (by repeat constructor))).bind
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (value := seatAppend (n := n)) rfl)

private theorem seatingStep_kernel (n : Nat) (z : List Nat)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := [.list .nat])
      (FirstOrderContext.cons (context := []) (.list .nat) seatingClosedContext) (.list .nat)
      (categoricalSeatStep n)) :
    reading.kernel (sourceSeatList z, ()) =
      ((seatingStepTable n z).map sourceSeatList).toMeasure (FirstOrder.list .nat).space := by
  let append : Lane n → (Ty.list .nat).denote Carrier.Base.base := fun lane =>
    sourceSeatList (z ++ [lane.1.val])
  have measurable : Probability.Measure.MeasurableMap (FirstOrder.index [n + 1]).space
      (FirstOrder.list .nat).space append := Probability.Measure.MeasurableMap.from_discrete _ _
  have evaluated : (fun lane =>
        (seatAppend (n := n)).eval Carrier.Base.base rfl (lane, sourceSeatList z, ())) = append :=
    funext fun lane => seatAppend_source_eval n lane z
  have source0 := Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_ret (.index [n + 1])
    rfl reading
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret (value := seatAppend (n := n)) rfl)
    (sourceSeatList z, ()) (evaluated.symm ▸ measurable)
  erw [Reader.categoricalSeatDraw_law] at source0
  have source :=
    source0.trans (Probability.Measure.Measure.map_congr_function _ _ measurable evaluated)
  refine source.trans ?_
  rw [seatingStepTable, FiniteMeasure.map_bind_eq]
  let kernel := Probability.Measure.Kernel.deterministic append measurable
  have interpreted :=
    FiniteMeasure.toMeasure_bind (Table.pruneFinite (Reader.laneShares n z))
      (fun lane => (FiniteMeasure.dirac (z ++ [lane.1.val])).map sourceSeatList) kernel
      (fun lane => by
        change (FiniteMeasure.dirac (append lane)).toMeasure _ = _
        exact FiniteMeasure.toMeasure_dirac _ _)
  rw [FiniteMeasure.toMeasure_eq_of_equivalent _ (Table.pruneFinite_equivalent _)] at interpreted
  exact (Probability.Measure.Measure.bind_deterministic _ _ measurable).symm.trans interpreted.symm

private theorem categoricalSeating_kernel (n : Nat) :
    ∀ r,
      ∀ reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := []) seatingClosedContext (.list .nat)
        (categoricalSeating n r),
        reading.kernel () =
          ((seatingTable n r).map sourceSeatList).toMeasure (FirstOrder.list .nat).space
  | 0, reading => by
      change reading.kernel () = (FiniteMeasure.dirac (sourceSeatList [])).toMeasure _
      erw [FiniteMeasure.toMeasure_dirac,
        Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_ret_eval rfl reading ()]
      exact congrArg (Probability.Measure.Measure.dirac _)
        (Surface.Derived.ListLaw.eval_nilValue Carrier.Base.base (context := []) (element := .nat)
          rfl ())
  | r + 1, reading => by
      let step := seatingStep_reading n
      let kernel := step.kernel.precomp (fun value => (value, ()))
        (Probability.Measure.Space.pair_measurable
          (Probability.Measure.MeasurableMap.identity (FirstOrder.list .nat).space)
          (Probability.Measure.MeasurableMap.constant (FirstOrder.list .nat).space
            (FirstOrderContext.space (context := []) seatingClosedContext) ()))
      have interpreted :=
        FiniteMeasure.toMeasure_bind (Table.pruneFinite ((seatingTable n r).map sourceSeatList))
          (fun list =>
            (seatingStepTable n
                (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat list)).map
              sourceSeatList)
          kernel (fun list => by
            have law := seatingStep_kernel n
              (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat list) step
            dsimp only [kernel, Probability.Measure.Kernel.precomp_apply]
            simpa only [sourceSeatList, Surface.Derived.ListLaw.denoteEncode_decode] using law.symm)
      rw [FiniteMeasure.toMeasure_eq_of_equivalent _ (Table.pruneFinite_equivalent _),
        ← categoricalSeating_kernel n r (reading.source (a := .list .nat))] at interpreted
      rw [pruneFinite_map, bind_map_eq] at interpreted
      simp only [sourceSeatList, Surface.Derived.ListLaw.denoteDecode_encode] at interpreted
      rw [← FiniteMeasure.map_bind_eq] at interpreted
      exact (Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_bind_apply (.list .nat) reading
          step ()).trans
        interpreted.symm

@[trust_claim] theorem categoricalSeating_law (n r : Nat)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := [])
      (True.intro : FirstOrderContext []) (.list .nat) (categoricalSeating n r)) :
    reading.kernel () = embedMeasure (.list .nat) ((seatingTable n r).map seatList) :=
  (categoricalSeating_kernel n r reading).trans (seatingTable_measure n r).symm

@[trust_claim] theorem categoricalSeating_singleton {n r : Nat} (fits : r ≤ n)
    (reading : Meaning.Safe.FirstOrder.FirstOrderInterpretation (Γ := [])
      (True.intro : FirstOrderContext []) (.list .nat) (categoricalSeating n r))
    (z : List Nat) :
    (reading.kernel ()
        (Probability.Measure.Set.singleton
          (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat z))).toReal =
      if Valid z ∧ z.length = r then eppf 1 (1 / 2) z else 0 := by
  have measurable := FirstOrder.singleton_measurable (FirstOrder.list .nat)
    (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat z)
  rw [categoricalSeating_law, seatingTable_measure, FiniteMeasure.toMeasure_apply _ _ measurable]
  apply Eq.trans (b := ((seatingTable n r).mass z).toENNReal.toReal)
  · apply congrArg (fun value : NNRat => value.toENNReal.toReal)
    rw [FiniteMeasure.integral_map, FiniteMeasure.mass_eq_integral_indicator]
    apply FiniteMeasure.integral_congr
    intro value
    by_cases equal : value = z
    · simp [Probability.Measure.Set.singleton, equal]
    · have differs : Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat value ≠
          Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat z := fun same =>
            equal
              ((Surface.Derived.ListLaw.denoteDecode_encode Carrier.Base.base .nat value).symm.trans
                ((congrArg (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base .nat) same).trans
                  (Surface.Derived.ListLaw.denoteDecode_encode Carrier.Base.base .nat z)))
      simp [Probability.Measure.Set.singleton, equal, differs]
  · exact seatingTable_mass fits z

@[trust_claim] theorem seatingTable_total (n r : Nat) : (seatingTable n r).total = 1 := by
  apply NNRat.toENNReal_injective
  rw [NNRat.toENNReal_one,
    ← FiniteMeasure.total_map (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat),
    ← FiniteMeasure.toMeasure_univ (FirstOrder.list .nat).space]
  have probability := (categoricalSeating_reading n r).kernel_isProbability ()
  rw [categoricalSeating_law, seatingTable_measure] at probability
  exact probability.univ_eq_one

@[trust_claim] theorem seatingTable_canon {n r : Nat} (fits : r ≤ n) :
    (seatingTable n r).map canon ≈ₘ seatingTable n r := by
  intro f
  rw [FiniteMeasure.integral_map]
  apply integral_rows
  intro row member nonzero
  have valid :=
    (seatingTable_support fits row.1 (FiniteMeasure.mass_ne_zero_of_row _ member nonzero)).1
  rw [canon_eq_self valid]

theorem seatingTable_integral_congr {n r : Nat} (fits : r ≤ n) {f g : List Nat → NNRat}
    (same : ∀ z, Valid z → z.length = r → f z = g z) :
    (seatingTable n r).integral f = (seatingTable n r).integral g := by
  apply integral_rows
  intro row member nonzero
  obtain ⟨valid, length⟩ := seatingTable_support fits row.1
    (FiniteMeasure.mass_ne_zero_of_row _ member nonzero)
  exact same row.1 valid length

theorem seatingTable_capacity {n m r : Nat} (left : r ≤ n) (right : r ≤ m) :
    seatingTable n r ≈ₘ seatingTable m r := by
  apply FiniteMeasure.Equivalent.of_mass
  intro z
  apply NNRat.ext
  apply ofRat_injective
  rw [seatingTable_mass left, seatingTable_mass right]

end
end Examples.Studies.PitmanYor.Seating
