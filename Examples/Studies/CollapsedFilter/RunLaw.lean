module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.SMC.Statistic.Producer
public import Examples.Studies.CollapsedFilter.Run

@[expose] public section

set_option autoImplicit false

namespace Examples.Studies.CollapsedFilter.RunLaw

open RePPL

open Examples.Studies.CollapsedFilter.Support.Assignment

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Safe.FirstOrder RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Surface.Derived.Fold RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.SMC.Statistic RePPL.Inference.SMC.Statistic.Genealogy RePPL.Inference.SMC.Statistic.Contract
open RePPL.Inference.SMC.Statistic.Producer
open RePPL.Inference.SMC.Forms.Population RePPL.Inference.Core RePPL.Inference.SMC.Prefixes
open RePPL.Distributions
open Probability Probability.Measure Probability.Real
open Probability.Discrete.Nat
open Probability.Real.Construction.Dedekind
open RePPL.Ch.Carrier.Space.FirstOrderContext (cons)
open Probability.Measure.Real (Carrier)

variable {context : Ctx} {row : Ty} {n cap : Nat}

def Aligned (s : (Run.State cap).denote base) : Prop := s.2.1.val = s.1.1

theorem literal_bool {place : LiteralPlace} (value : Bool) :
    LiteralForm.denote base (place := place) .bool value = value :=
  rfl

theorem literal_index {place : LiteralPlace} {shape : Shape} (value : Shape.Index shape) :
    LiteralForm.denote base (place := place) (.index shape) value = value :=
  rfl

section Reads

variable (c : Shape.Index [cap + 1]) (r : row.denote base) (s : (Run.State cap).denote base)
  (ρ : Env base context)

theorem chosenTable_eval
    (pure : Pure (Run.chosenTable (cap := cap) (row := row) (context := context))) :
    (Run.chosenTable (cap := cap) (row := row) (context := context)).eval base pure (c, r, s, ρ) =
      s.1.2 c := by
  simp only [Run.chosenTable, phrase_eval, Var.get]

theorem opened_eval (pure : Pure (Run.opened (cap := cap) (row := row) (context := context))) :
    (Run.opened (cap := cap) (row := row) (context := context)).eval base pure (c, r, s, ρ) =
      s.1.1 := by
  simp only [Run.opened, phrase_eval, Var.get]

theorem belowNext_eval
    (pure : Pure (Run.belowNext (cap := cap) (row := row) (context := context))) :
    (Run.belowNext (cap := cap) (row := row) (context := context)).eval base pure (c, r, s, ρ) =
      decide (c.1.val < s.2.1.val) := by
  simp only [Run.belowNext, Run.nextSlot, phrase_eval, Var.get, literal_bool]
  by_cases below : c.1.val < s.2.1.val
  · rw [IndexArith.sub_below c s.2 below, decide_eq_true below]
  · rw [IndexArith.sub_inside c s.2 (Nat.le_of_not_lt below), decide_eq_false below]

theorem indexEqual_decide (first second : Shape.Index [cap + 1]) :
    Shape.indexEqual [cap + 1] first second = decide (first.1.val = second.1.val) := by
  by_cases same : first.1.val = second.1.val
  · have equal : first = second := History.Laws.index_ext same
    rw [decide_eq_true same, equal]
    exact Shape.indexEqual_iff.mpr rfl
  · rw [decide_eq_false same]
    cases held : Shape.indexEqual [cap + 1] first second with
    | false => rfl
    | true =>
        exact absurd
          (congrArg (fun value : Shape.Index [cap + 1] => value.1.val)
            (Shape.indexEqual_iff.mp held))
          same

theorem choseNext_eval
    (pure : Pure (Run.choseNext (cap := cap) (row := row) (context := context))) :
    (Run.choseNext (cap := cap) (row := row) (context := context)).eval base pure (c, r, s, ρ) =
      decide (c.1.val = s.2.1.val) := by
  simp only [Run.choseNext, Run.nextSlot, phrase_eval, Var.get]
  exact indexEqual_decide c s.2

theorem massValue_read {r' : Shape.Index [n]} (aligned : Aligned s)
    (pure : Pure (Run.massValue (cap := cap) (row := row) (context := context)))
    (pure' : Pure (Statistic.massValue (n := n) (cap := cap) (context := context))) :
    (Run.massValue (cap := cap) (row := row) (context := context)).eval base pure (c, r, s, ρ) =
      (Statistic.massValue (n := n) (cap := cap) (context := context)).eval base pure'
        (c, r', s.1, ρ) := by
  have alignedRead : s.2.1.val = s.1.1 := aligned
  simp only [Run.massValue, Statistic.massValue, phrase_eval, Var.get, Statistic.labels_eval,
    blt_decide, beq_decide]
  rw [belowNext_eval, choseNext_eval, chosenTable_eval, opened_eval, alignedRead]

end Reads

section Laws

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))} {read : Val (row :: context) (.real .all)}
  (priorP : Pure priorVariance) (likelihoodP : Pure likelihoodVariance)
  (observationsP : Pure observations) (readP : Pure read) (environment : FirstOrderContext context)
  (rowType : FirstOrder row)

include environment rowType in
theorem observedSite_eval (c : Shape.Index [cap + 1]) (r : row.denote base)
    (s : (Run.State cap).denote base) (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base
        (Run.observedSite (cap := cap) (row := row)).substitution
        (Run.observedSite_pure environment rowType) (c, r, s, ρ) = (r, ρ) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  match boundVar with
  | .head | .tail _ => simp only [Run.observedSite, Assignment.substitution, Assignment.get_cons_head, Assignment.get_cons_tail,
    Assignment.get_base, Substitution.ofRenaming, Renaming.shift_cons, Renaming.shift_nil, phrase_eval, Var.get]

include environment rowType in
theorem observed_eval (c : Shape.Index [cap + 1]) (r : row.denote base)
    (s : (Run.State cap).denote base) (ρ : Env base context)
    (pure : Pure (read.call (Run.observedSite (cap := cap)))) :
    (read.call (Run.observedSite (cap := cap))).eval base pure (c, r, s, ρ) =
      read.eval base readP (r, ρ) := by
  rw [eval_call_pure readP _ (Run.observedSite_pure environment rowType),
    observedSite_eval environment rowType]

include priorP likelihoodP in
theorem runPredictiveSite_eval (c : Shape.Index [cap + 1]) (r : row.denote base)
    (s : (Run.State cap).denote base) (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base
        (Run.predictiveSite (cap := cap) priorVariance likelihoodVariance read).substitution
        (Run.predictiveSite_pure priorP likelihoodP readP environment rowType) (c, r, s, ρ) =
      (read.eval base readP (r, ρ), (s.1.2 c).2, (s.1.2 c).1,
        likelihoodVariance.eval base likelihoodP ρ, priorVariance.eval base priorP ρ, ()) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      exact (Phrase.eval_read (right := read.call (Run.observedSite (cap := cap))) rfl _ _).trans
        (observed_eval readP environment rowType c r s ρ _)
  | tail boundVar =>
      cases boundVar with
      | head =>
          refine Eq.trans (Phrase.eval_read (right := .projectSecond Run.chosenTable) rfl _ _) ?_
          simp only [phrase_eval, Run.chosenTable, Var.get]
      | tail boundVar =>
          cases boundVar with
          | head =>
              refine Eq.trans (Phrase.eval_read (right := .projectFirst Run.chosenTable) rfl _ _) ?_
              simp only [phrase_eval, Run.chosenTable, Var.get]
          | tail boundVar =>
              cases boundVar with
              | head =>
                  refine Eq.trans
                    (Phrase.eval_read
                      (right := likelihoodVariance.rename (Renaming.shift [_, _, _])) rfl _ _)
                    ?_
                  simp only [Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval,
                    Renaming.shift_cons, Renaming.shift_nil, Env.tabulate_get]
              | tail boundVar =>
                  cases boundVar with
                  | head =>
                      refine Eq.trans
                        (Phrase.eval_read (right := priorVariance.rename (Renaming.shift [_, _, _]))
                          rfl _ _)
                        ?_
                      simp only [Var.get, Phrase.eval_rename, JDen.comap, Renaming.eval,
                        Renaming.shift_cons, Renaming.shift_nil, Env.tabulate_get]
                  | tail boundVar => nomatch boundVar

include priorP likelihoodP readP environment rowType in
theorem runWeight_eval
    (pure : Pure (Run.weightTerm (cap := cap) priorVariance likelihoodVariance read))
    (c : Shape.Index [cap + 1]) (r : row.denote base) (s : (Run.State cap).denote base)
    (ρ : Env base context) :
    (Run.weightTerm (cap := cap) priorVariance likelihoodVariance read).eval base pure
        (c, r, s, ρ) =
      Normal.Statistic.predictive (priorVariance.eval base priorP ρ)
        (likelihoodVariance.eval base likelihoodP ρ) (s.1.2 c).1 (s.1.2 c).2.val
        (read.eval base readP (r, ρ)).val := by
  simp only [Run.weightTerm, phrase_eval]
  rw [eval_call_pure (value := Normal.Statistic.predictiveCode) rfl _
      (Run.predictiveSite_pure priorP likelihoodP readP environment rowType)]
  rw [runPredictiveSite_eval priorP likelihoodP readP environment rowType]
  exact Normal.Statistic.predictiveCode_eval _ _ _ _ _ _

theorem runFits_eval (pure : Pure (Run.fitsValue (cap := cap) (row := row) (context := context)))
    (c : Shape.Index [cap + 1]) (r : row.denote base) (s : (Run.State cap).denote base)
    (ρ : Env base context) :
    (Run.fitsValue (cap := cap) (row := row) (context := context)).eval base pure (c, r, s, ρ) =
      decide (c.1.val < cap) := by
  simp only [Run.fitsValue, phrase_eval, Var.get, literal_bool, literal_index, indexEqual_decide]
  have bound := c.1.isLt
  by_cases fit : c.1.val < cap
  · have other : c.1.val ≠ cap := by omega
    rw [decide_eq_true fit]
    simp only [other, decide_false]
  · have same : c.1.val = cap := by omega
    rw [decide_eq_false fit]
    simp only [same, decide_true]

include readP environment rowType in
theorem runGrowSite_eval (slot c : Shape.Index [cap + 1]) (r : row.denote base)
    (s : (Run.State cap).denote base) (ρ : Env base context) :
    RePPL.Ch.Syntax.Binding.Substitution.eval base (Run.growSite (cap := cap) read).substitution
        (Run.growSite_pure readP environment rowType) (slot, c, r, s, ρ) =
      (read.eval base readP (r, ρ), (s.1.2 slot).2, (s.1.2 slot).1, ()) := by
  apply Env.ext
  intro ty boundVar
  simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head =>
      refine Eq.trans
        (Phrase.eval_read (right := (read.call (Run.observedSite (cap := cap))).weaken _) rfl _ _)
        ?_
      exact (Phrase.weaken_eval (Run.observed_pure readP environment rowType) _ _ _).trans
        (observed_eval readP environment rowType c r s ρ _)
  | tail boundVar =>
      cases boundVar with
      | head =>
          refine Eq.trans
            (Phrase.eval_read
              (right := .projectSecond (.tensorIndex
                (.projectSecond (.projectFirst (.var (.tail (.tail (.tail .head)))))) (.var .head)))
              rfl _ _)
            ?_
          simp only [phrase_eval, Var.get]
      | tail boundVar =>
          cases boundVar with
          | head =>
              refine Eq.trans
                (Phrase.eval_read
                  (right := .projectFirst (.tensorIndex
                    (.projectSecond (.projectFirst (.var (.tail (.tail (.tail .head))))))
                    (.var .head)))
                  rfl _ _)
                ?_
              simp only [phrase_eval, Var.get]
          | tail boundVar => nomatch boundVar

include readP environment rowType in
theorem runCounts_eval (pure : Pure (Run.updateValue (cap := cap) read)) (c : Shape.Index [cap + 1])
    (r : row.denote base)
    (s : (Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) × Shape.Index [cap + 1])
    (ρ : Env base context) :
    ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).1 =
      ((if c.1.val < s.2.1.val then s.1.1
        else if s.1.1 < cap then s.1.1 + 1
        else s.1.1,
        fun slot =>
          if slot.1.val = c.1.val then
            Statistic.liftRow
              ((s.1.2 slot).1 + 1, add (s.1.2 slot).2.val (read.eval base readP (r, ρ)).val)
          else s.1.2 slot) : Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) := by
  simp only [Run.updateValue, phrase_eval, Var.get, blt_decide, belowNext_eval, opened_eval,
    indexEqual_decide, Statistic.literal_nat]
  show @Eq (Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) _ _
  refine Prod.ext ?_ (funext fun slot => ?_)
  · by_cases below : c.1.val < s.2.1.val <;>
      by_cases room : s.1.1 < cap <;>
      simp only [below, room, decide_true, decide_false, ↓reduceIte] <;>
      rfl
  · by_cases same : slot.1.val = c.1.val
    · simp only [same, decide_true, ↓reduceIte]
      have growP : Pure Normal.Statistic.growCode := rfl
      rw [eval_call_pure growP _ (Run.growSite_pure readP environment rowType),
        runGrowSite_eval readP environment rowType slot c r s ρ]
      simp only [Normal.Statistic.growCode, phrase_eval, Var.get]
      rfl
    · simp only [same, decide_false, ↓reduceIte]

theorem runNext_below (pure : Pure (Run.updateValue (cap := cap) read)) (c : Shape.Index [cap + 1])
    (r : row.denote base) (s : (Run.State cap).denote base) (ρ : Env base context)
    (below : c.1.val < s.2.1.val) :
    ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).2 = s.2 := by
  simp only [Run.updateValue, Run.nextSlot, phrase_eval, Var.get, belowNext_eval,
    decide_eq_true below]

theorem runNext_moves (pure : Pure (Run.updateValue (cap := cap) read)) (c : Shape.Index [cap + 1])
    (r : row.denote base) (s : (Run.State cap).denote base) (ρ : Env base context)
    (above : ¬ c.1.val < s.2.1.val) (room : s.2.1.val + 1 < cap + 1) :
    ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).2.1.val = s.2.1.val + 1 := by
  simp only [Run.updateValue, Run.nextSlot, phrase_eval, Var.get, belowNext_eval,
    decide_eq_false above, literal_index]
  rw [IndexArith.add_inside s.2 ((⟨1, by decide⟩, ()) : Shape.Index [2]) room]

end Laws

theorem probe_pure {priorVariance likelihoodVariance : Val context (.real .positive)}
    {read : Val (row :: context) (.real .all)} (priorP : Pure priorVariance)
    (likelihoodP : Pure likelihoodVariance) (readP : Pure read)
    (environment : FirstOrderContext context) (rowType : FirstOrder row) :
    Pure (Run.probe (cap := cap) priorVariance likelihoodVariance read) := by
  have weightP : (Run.weightTerm (cap := cap) priorVariance likelihoodVariance read).admitted =
      true := Run.weightTerm_pure priorP likelihoodP readP environment rowType
  simp [Core.Pure, Run.probe, Phrase.admitted, Run.chosenTable, Ty.total, weightP]

theorem markLabel_measurable :
    MeasurableMap (Run.markType cap).space (FirstOrder.product FirstOrder.nat FirstOrder.unit).space
      (fun mark : (Run.Mark cap).denote base => ((mark.1.1.val, ()) : Nat × Unit)) := by
  have environment : FirstOrderContext [Run.Mark cap] := ⟨Run.markType cap, trivial⟩
  let value : Val [Run.Mark cap] Statistic.Label :=
    ch% mark ⊢ (Statistic.position mark.1, ())
  have pure : Core.Pure value := rfl
  have composed : MeasurableMap (Run.markType cap).space
      (FirstOrder.product FirstOrder.nat FirstOrder.unit).space
      (fun mark => value.eval base pure (mark, ())) :=
    MeasurableMap.comp
      (valueMeasurable environment (FirstOrder.product FirstOrder.nat FirstOrder.unit) value pure)
      (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ()))
  have same : (fun mark : (Run.Mark cap).denote base => value.eval base pure (mark, ())) =
      fun mark => ((mark.1.1.val, ()) : Nat × Unit) :=
    funext fun mark => by simp only [value, phrase_eval, Var.get, Statistic.labels_eval]
  rw [same] at composed
  exact @composed

section Simulate

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))}
  {read : Val (.index [n] :: context) (.real .all)} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (observationsP : Pure observations) (readP : Pure read)
  (environment : FirstOrderContext context)
  (readLaw : ∀ (r : Shape.Index [n]) (ρ : Env base context),
    read.eval base readP (r, ρ) = observations.eval base observationsP ρ r)

include readP environment in
theorem runUpdate_aligned (pure : Pure (Run.updateValue (cap := cap) read))
    (c : Shape.Index [cap + 1]) (r : Shape.Index [n])
    (s : (Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) × Shape.Index [cap + 1])
    (ρ : Env base context) (aligned : Aligned s) (room : c.1.val < cap) :
    Aligned ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)) := by
  have alignedRead : s.2.1.val = s.1.1 := aligned
  have counted : (((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).1).1 =
      if c.1.val < s.2.1.val then s.1.1
      else if s.1.1 < cap then s.1.1 + 1
      else s.1.1 :=
    congrArg Prod.fst (runCounts_eval readP environment (FirstOrder.index [n]) pure c r s ρ)
  show ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).2.1.val =
    (((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).1).1
  rw [counted]
  by_cases below : c.1.val < s.2.1.val
  · rw [ite_eq_left below, runNext_below pure c r s ρ below]
    exact alignedRead
  · have open_ : s.1.1 < cap := by omega
    rw [ite_eq_right below, ite_eq_left open_, runNext_moves pure c r s ρ below
        (by omega), alignedRead]

include observationsP readP environment readLaw in
theorem runCounts_read (pure : Pure (Run.updateValue (cap := cap) read))
    (pure' : Pure (Statistic.updateValue (cap := cap) observations)) (c : Shape.Index [cap + 1])
    (r : Shape.Index [n])
    (s : (Nat × (Shape.Index [cap + 1] → Nat × base.Refined .all)) × Shape.Index [cap + 1])
    (ρ : Env base context) (aligned : Aligned s) :
    ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).1 =
      (Statistic.updateValue (cap := cap) observations).eval base pure' (c, r, s.1, ρ) := by
  have alignedRead : s.2.1.val = s.1.1 := aligned
  rw [runCounts_eval readP environment (FirstOrder.index [n]) pure c r s ρ,
    Statistic.updateValue_eval observationsP pure' c r s.1 ρ, readLaw, alignedRead]

theorem runPropose_read {environment : FirstOrderContext context}
    (runI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (Run.stateType cap) environment))
      (FirstOrder.index [cap + 1])
      (Run.proposeCode (cap := cap) (row := .index [n]) (context := context)))
    (statI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (Statistic.countsType cap) environment))
      (FirstOrder.index [cap + 1])
      (Statistic.proposeCode (n := n) (cap := cap) (context := context)))
    (r : Shape.Index [n]) (s : (Run.State cap).denote base) (ρ : Env base context)
    (aligned : Aligned s) : runI.kernel (r, s, ρ) = statI.kernel (r, s.1, ρ) := by
  refine (Categorical.Law.code_reading Run.massValues_pure runI _).trans
    (Eq.trans ?_ (Categorical.Law.code_reading Statistic.massValues_pure statI _).symm)
  refine congrArg _ (funext fun c => ?_)
  simp only [phrase_eval]
  exact massValue_read (row := .index [n]) c r s ρ aligned _ _

noncomputable def simulation {count capacity : Nat} [NeZero count]
    {rows : Val context (.list (.index [n]))} {rowsP : Pure rows}
    (terms' : Witness (Statistic.source priorVariance likelihoodVariance observations)
      (Statistic.terms (cap := cap) priorVariance likelihoodVariance observations) rows rowsP
      environment (FirstOrder.index [n]) (FirstOrder.tensor [n] FirstOrder.nat)
      (Statistic.countsType cap) (FirstOrder.index [cap + 1])
      (FirstOrder.product FirstOrder.nat FirstOrder.unit))
    (access : History.Access capacity context (.index [n])) :
    Simulation terms'
      (Run.reading priorP likelihoodP readP environment (FirstOrder.index [n]) count)
      (Run.recording priorVariance likelihoodVariance read access) (Run.markType cap) where
  probeP := probe_pure priorP likelihoodP readP environment (FirstOrder.index [n])
  view := Prod.fst
  viewM := Space.first_measurable _ _
  holds := Aligned
  markLabel mark := (mark.1.1.val, ())
  markLabelM := markLabel_measurable
  start_holds ρ := by
    show (Run.startState.eval base rfl ρ).2.1.val = (Run.startState.eval base rfl ρ).1.1
    simp only [Run.startState, Statistic.startValue, phrase_eval, literal_index,
      Statistic.literal_nat]
  start_view ρ := by
    show (Run.startState.eval base rfl ρ).1 = Statistic.startValue.eval base rfl ρ
    simp only [Run.startState, phrase_eval]
  update_holds c r s ρ aligned fits := by
    have room : c.1.val < cap := of_decide_eq_true ((runFits_eval rfl c r s ρ).symm.trans fits)
    exact runUpdate_aligned readP environment _ c r s ρ aligned room
  propose_view r s ρ aligned := runPropose_read (environment := environment) _ _ r s ρ aligned
  weight_view c r s ρ _ :=
    (runWeight_eval priorP likelihoodP readP environment (FirstOrder.index [n]) _ c r s ρ).trans (by
      rw [readLaw]
      exact (Statistic.weightTerm_eval priorP likelihoodP observationsP _ c r s.1 ρ).symm)
  fits_view c r s ρ _ := by
    refine (runFits_eval rfl c r s ρ).trans
      (Eq.trans ?_ (Statistic.fitsValue_eval terms'.fitsP _ r s.1 ρ).symm)
    exact congrArg (fun l : Nat × Unit => decide (l.1 < cap))
      (Statistic.labelOf_eval terms'.embedP c r s.1 ρ).symm
  update_view c r s ρ aligned _ := runCounts_read observationsP readP environment readLaw _ _ c r s
    ρ aligned
  probe_view c r s ρ _ := by
    show (((Run.probe (cap := cap) priorVariance likelihoodVariance read).eval base
          (probe_pure priorP likelihoodP readP environment (FirstOrder.index [n]))
          (c, r, s, ρ)).1.1.val,
        ()) = _
    simp only [Run.probe, phrase_eval, Var.get]
    exact (Statistic.labelOf_eval terms'.embedP c r s.1 ρ).symm

end Simulate

section Reindex

variable {context' : Ctx} {row' : Ty}

theorem massValue_move (c : Shape.Index [cap + 1]) (s : (Run.State cap).denote base)
    (r : row.denote base) (r' : row'.denote base) (ρ : Env base context) (ρ' : Env base context')
    (pure : Pure (Run.massValue (cap := cap) (row := row) (context := context)))
    (pure' : Pure (Run.massValue (cap := cap) (row := row') (context := context'))) :
    (Run.massValue (cap := cap) (row := row') (context := context')).eval base pure'
        (c, r', s, ρ') =
      (Run.massValue (cap := cap) (row := row) (context := context)).eval base pure
        (c, r, s, ρ) := by
  simp only [Run.massValue, phrase_eval, belowNext_eval, choseNext_eval, chosenTable_eval,
    opened_eval]

theorem attempted_move (c : Shape.Index [cap + 1]) (s : (Run.State cap).denote base)
    (r : row.denote base) (r' : row'.denote base) (ρ : Env base context) (ρ' : Env base context')
    (pure : Pure (Run.attemptedValue (cap := cap) (row := row) (context := context)))
    (pure' : Pure (Run.attemptedValue (cap := cap) (row := row') (context := context'))) :
    (Run.attemptedValue (cap := cap) (row := row') (context := context')).eval base pure'
        (c, r', s, ρ') =
      (Run.attemptedValue (cap := cap) (row := row) (context := context)).eval base pure
        (c, r, s, ρ) := by
  simp only [Run.attemptedValue, phrase_eval, belowNext_eval, opened_eval]

theorem runNext_eval {read : Val (row :: context) (.real .all)}
    (pure : Pure (Run.updateValue (cap := cap) read)) (c : Shape.Index [cap + 1])
    (r : row.denote base) (s : (Run.State cap).denote base) (ρ : Env base context) :
    ((Run.updateValue (cap := cap) read).eval base pure (c, r, s, ρ)).2 =
      if c.1.val < s.2.1.val then s.2
      else
        match IndexArith.add.eval s.2 ((⟨1, by decide⟩, ()) : Shape.Index [2]) with
        | .inl _ => s.2
        | .inr next => next := by
  simp only [Run.updateValue, Run.nextSlot, phrase_eval, Var.get, belowNext_eval, literal_index,
    Statistic.literal_nat]
  by_cases below : c.1.val < s.2.1.val
  · simp only [below, decide_true, ↓reduceIte]
  · simp only [below, decide_false, ↓reduceIte]
    cases IndexArith.add.eval s.2 ((⟨1, by decide⟩, ()) : Shape.Index [2]) with
    | inl missed =>
        refine (Phrase.weaken_eval (a := (Ty.index [cap + 1]).sum (Ty.index [cap + 1]))
            (value := Run.nextSlot (cap := cap) (row := row) (context := context)) rfl _ missed
            (c, r, s, ρ)).trans
          ?_
        simp only [Run.nextSlot, phrase_eval, Var.get]
    | inr next => rfl

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {read : Val (row :: context) (.real .all)}
  {priorVariance' likelihoodVariance' : Val context' (.real .positive)}
  {read' : Val (row' :: context') (.real .all)} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (readP : Pure read)
  (environment : FirstOrderContext context) (rowType : FirstOrder row)
  (priorP' : Pure priorVariance') (likelihoodP' : Pure likelihoodVariance') (readP' : Pure read')
  (environment' : FirstOrderContext context') (rowType' : FirstOrder row') {ρ : Env base context}
  {ρ' : Env base context'} {f : row'.denote base → row.denote base}

theorem runReindexed (count : Nat) [NeZero count]
    (priorSame : priorVariance'.eval base priorP' ρ' = priorVariance.eval base priorP ρ)
    (likelihoodSame : likelihoodVariance'.eval base likelihoodP' ρ' =
      likelihoodVariance.eval base likelihoodP ρ)
    (readSame : ∀ r, read'.eval base readP' (r, ρ') = read.eval base readP (f r, ρ)) :
    Reindexed (Run.reading (cap := cap) priorP likelihoodP readP environment rowType count)
      (Run.reading (cap := cap) priorP' likelihoodP' readP' environment' rowType' count) ρ ρ'
      f where
  start := by
    show (Run.startState (cap := cap)).eval base rfl ρ' =
      (Run.startState (cap := cap)).eval base rfl ρ
    simp only [Run.startState, Statistic.startValue, phrase_eval, literal_index,
      Statistic.literal_nat]
  propose r s := by
    refine (Categorical.Law.code_reading Run.massValues_pure _ _).trans
      (Eq.trans ?_ (Categorical.Law.code_reading Run.massValues_pure _ _).symm)
    refine congrArg _ (funext fun c => ?_)
    simp only [phrase_eval]
    exact massValue_move c s (f r) r ρ ρ' _ _
  weight c r s := by
    refine (runWeight_eval priorP' likelihoodP' readP' environment' rowType' _ c r s ρ').trans
      (Eq.trans ?_ (runWeight_eval priorP likelihoodP readP environment rowType _ c (f r) s ρ).symm)
    rw [priorSame, likelihoodSame, readSame]
  update c r s := by
    refine Prod.ext ?_ ?_
    · refine (runCounts_eval readP' environment' rowType' _ c r s ρ').trans
        (Eq.trans ?_ (runCounts_eval readP environment rowType _ c (f r) s ρ).symm)
      rw [readSame]
    · exact (runNext_eval _ c r s ρ').trans (runNext_eval _ c (f r) s ρ).symm
  fits c r s := (runFits_eval rfl c r s ρ').trans (runFits_eval rfl c (f r) s ρ).symm
  contribution c r s := attempted_move c s (f r) r ρ ρ' _ _
  unit := by
    show ((Phrase.rat .all ⟨0, rfl⟩) : Val context' (.real .all)).eval base rfl ρ' =
      ((Phrase.rat .all ⟨0, rfl⟩) : Val context (.real .all)).eval base rfl ρ
    simp only [phrase_eval]
  combine a b := by
    show (Phrase.ite (.lt .all (.var .head) (.var (.tail .head))) (.var (.tail .head))
          (.var .head) : Val ((.real .all) :: (.real .all) :: context') (.real .all)).eval
        base rfl (a, b, ρ') =
      (Phrase.ite (.lt .all (.var .head) (.var (.tail .head))) (.var (.tail .head)) (.var .head) :
          Val ((.real .all) :: (.real .all) :: context) (.real .all)).eval
        base rfl (a, b, ρ)
    simp only [phrase_eval, Var.get]
  across table := by
    show (Phrase.reduce .max (.real .all rfl) (.var .head) : Val
          (.tensor [count] (.real .all) :: context') (.real .all)).eval
        base rfl (table, ρ') =
      (Phrase.reduce .max (.real .all rfl) (.var .head) : Val
          (.tensor [count] (.real .all) :: context) (.real .all)).eval
        base rfl (table, ρ)
    simp only [phrase_eval, Var.get]

end Reindex

section Items

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {observations : Val context (.tensor [n] (.real .all))}
  {read : Val (.index [n] :: context) (.real .all)} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (observationsP : Pure observations) (readP : Pure read)
  (environment : FirstOrderContext context)
  (readLaw : ∀ (r : Shape.Index [n]) (ρ : Env base context),
    read.eval base readP (r, ρ) = observations.eval base observationsP ρ r)

theorem itemLaws :
    History.Laws (Run.itemAccess n) (Statistic.source priorVariance likelihoodVariance observations)
      (itemCoordinates n) (itemCoordinates_pure n) where
  cursorP := rfl
  slotP := rfl
  initialP := rfl
  writeP := Statistic.writeValue_pure
  cursor_law _ _ r _ rowsEq := (Statistic.cursorValue_eval rfl r _).trans
    (Statistic.itemCoordinates_ordered rowsEq)
  slot_law _ _ _ _ rowsEq := by
    simp only [Run.itemAccess, phrase_eval, Var.get]
    exact Statistic.itemCoordinates_ordered rowsEq
  capacity_law ρ := by
    rw [Statistic.itemCoordinates_eval]
    simp

noncomputable def itemSimulation (count : Nat) [NeZero count] :=
  simulation (count := count) priorP likelihoodP observationsP readP environment readLaw
    (Statistic.itemsWitness (cap := cap) priorP likelihoodP observationsP environment)
    (Run.itemAccess n)

variable {count : Nat} [NeZero count]
  (samplerI : FirstOrderInterpretation
    (FirstOrderContext.cons
      (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat))
      (FirstOrderContext.cons (FirstOrder.index [n]) environment))
    (.product (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat))
      (.real .nonneg))
    ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).laneSampler
      (Statistic.source priorVariance likelihoodVariance observations)))
  (laneI : FirstOrderInterpretation
    (FirstOrderContext.cons (FirstOrder.index [n])
      (FirstOrderContext.cons
        (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat)) environment))
    (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat))
    ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).lane
      (Statistic.source priorVariance likelihoodVariance observations)))
  (liftedI : FirstOrderInterpretation environment
    (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat))
    ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).lifted
      (Statistic.source priorVariance likelihoodVariance observations) (itemCoordinates n)))
  (storedI : FirstOrderInterpretation environment
    (Lanes.storedType count n (Run.stateType cap) (FirstOrder.real .all) (Run.markType cap))
    ((Run.lanes (count := count) (cap := cap) priorVariance likelihoodVariance read).stored
      (Run.recording priorVariance likelihoodVariance read (Run.itemAccess n)) (itemCoordinates n)))
  (coreI : FirstOrderInterpretation environment
    (Lanes.coreType count (Run.stateType cap) (FirstOrder.real .all))
    ((Run.lanes (count := count) (cap := cap) priorVariance likelihoodVariance read).core
      (itemCoordinates n)))
  (deliveredI : FirstOrderInterpretation environment
    (populationType count
      (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat)))
    (Code.foldM
      (.ret (Producer.carriedStart (Statistic.source priorVariance likelihoodVariance observations)
        (Statistic.terms (cap := cap) priorVariance likelihoodVariance observations) count))
      (prefixPopulationStep
        ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).laneSampler
          (Statistic.source priorVariance likelihoodVariance observations)))
      (itemCoordinates n)))
  (guardedI : FirstOrderInterpretation
    (FirstOrderContext.cons (FirstOrder.index [n])
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
    (FirstOrder.tensor [n] FirstOrder.nat)
    ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).guarded
      (Statistic.source priorVariance likelihoodVariance observations)))
  (imageI : FirstOrderInterpretation
    (FirstOrderContext.cons (FirstOrder.index [n])
      (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
    (.product (Statistic.countsType cap) (FirstOrder.tensor [n] FirstOrder.nat))
    ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).guardedImage
      (Statistic.source priorVariance likelihoodVariance observations)))
  (restrictedI : FirstOrderInterpretation environment (FirstOrder.tensor [n] FirstOrder.nat)
    ((Statistic.terms (cap := cap) priorVariance likelihoodVariance observations).restricted
      (Statistic.source priorVariance likelihoodVariance observations) (itemCoordinates n)))

include observationsP readLaw samplerI laneI liftedI storedI deliveredI guardedI imageI in
theorem answer_restricted (ρ : Env base context)
    (pure : Pure (answerValue (report := (.real .all)) (context := context))) :
    lintegral (coreI.kernel ρ) (fun c =>
        ENNReal.finite (answerValue.eval base pure
          (Lanes.summary.eval base
              (summary_pure (reading := Run.reading priorP likelihoodP readP environment
                (FirstOrder.index [n]) count))
              (c, ρ),
            ρ))) = restrictedI.kernel ρ Set.univ :=
  (itemSimulation (cap := cap) priorP likelihoodP observationsP readP environment readLaw
      count).answer_restricted
    itemLaws
    (Run.recordingReading priorP likelihoodP readP environment (FirstOrder.index [n])
      (Run.itemAccess n) rfl)
    samplerI laneI liftedI storedI coreI deliveredI guardedI imageI restrictedI ρ pure

variable {timedContext : Ctx} {timedRow : Ty}
  {timedPrior timedLikelihood : Val timedContext (.real .positive)}
  {timedRead : Val (timedRow :: timedContext) (.real .all)} (timedPriorP : Pure timedPrior)
  (timedLikelihoodP : Pure timedLikelihood) (timedReadP : Pure timedRead)
  (timedEnvironment : FirstOrderContext timedContext) (timedRowType : FirstOrder timedRow)
  {timedItems : Val timedContext (.list timedRow)} (timedItemsP : Pure timedItems)
  (timedI : FirstOrderInterpretation timedEnvironment
    (Lanes.coreType count (Run.stateType cap) (FirstOrder.real .all))
    ((Run.lanes (count := count) (cap := cap) timedPrior timedLikelihood timedRead).core
      timedItems))
  {timedρ : Env base timedContext} {ρ : Env base context}
  {f : Shape.Index [n] → timedRow.denote base}
  (priorSame : priorVariance.eval base priorP ρ = timedPrior.eval base timedPriorP timedρ)
  (likelihoodSame : likelihoodVariance.eval base likelihoodP ρ =
    timedLikelihood.eval base timedLikelihoodP timedρ)
  (readSame : ∀ r, read.eval base readP (r, ρ) = timedRead.eval base timedReadP (f r, timedρ))
  (values : Surface.Derived.ListLaw.denoteDecode base timedRow
      (timedItems.eval base timedItemsP timedρ) =
    (Surface.Derived.ListLaw.denoteDecode base (.index [n])
        ((itemCoordinates (current := context) n).eval base (itemCoordinates_pure n) ρ)).map
      f)

include observationsP readLaw priorSame likelihoodSame readSame values samplerI laneI liftedI storedI coreI deliveredI
  guardedI imageI in
theorem timed_restricted
    (pure : Pure (answerValue (report := (.real .all)) (context := timedContext)))
    (pure' : Pure (answerValue (report := (.real .all)) (context := context))) :
    lintegral (timedI.kernel timedρ) (fun c =>
        ENNReal.finite (answerValue.eval base pure
          (Lanes.summary.eval base
              (summary_pure (reading := Run.reading timedPriorP timedLikelihoodP timedReadP
                timedEnvironment timedRowType count))
              (c, timedρ),
            timedρ))) = restrictedI.kernel ρ Set.univ :=
  (answer_read
      (runReindexed timedPriorP timedLikelihoodP timedReadP timedEnvironment timedRowType priorP
        likelihoodP readP environment (FirstOrder.index [n]) count priorSame likelihoodSame
        readSame)
      timedItemsP (itemCoordinates_pure n) timedI coreI values pure pure').trans
    (answer_restricted priorP likelihoodP observationsP readP environment readLaw samplerI laneI
      liftedI storedI coreI deliveredI guardedI imageI restrictedI ρ pure')

include observationsP readLaw priorSame likelihoodSame readSame values samplerI laneI liftedI storedI coreI deliveredI
  guardedI imageI restrictedI in
theorem timed_source (within : n ≤ cap)
    (stepI : FirstOrderInterpretation
      (FirstOrderContext.cons (FirstOrder.index [n])
        (FirstOrderContext.cons (FirstOrder.tensor [n] FirstOrder.nat) environment))
      (FirstOrder.tensor [n] FirstOrder.nat)
      (Statistic.source priorVariance likelihoodVariance observations).step)
    (filterI : FirstOrderInterpretation environment (FirstOrder.tensor [n] FirstOrder.nat)
      ((Statistic.source priorVariance likelihoodVariance observations).filter (itemCoordinates n)))
    (pure : Pure (answerValue (report := (.real .all)) (context := timedContext)))
    (pure' : Pure (answerValue (report := (.real .all)) (context := context))) :
    lintegral (timedI.kernel timedρ) (fun c =>
        ENNReal.finite (answerValue.eval base pure
          (Lanes.summary.eval base
              (summary_pure (reading := Run.reading timedPriorP timedLikelihoodP timedReadP
                timedEnvironment timedRowType count))
              (c, timedρ),
            timedρ))) = filterI.kernel ρ Set.univ := by
  rw [timed_restricted priorP likelihoodP observationsP readP environment readLaw samplerI laneI
      liftedI storedI coreI deliveredI guardedI imageI restrictedI timedPriorP timedLikelihoodP
      timedReadP timedEnvironment timedRowType timedItemsP timedI priorSame likelihoodSame readSame
      values pure pure',
    (Statistic.itemsWitness (cap := cap) priorP likelihoodP observationsP
        environment).restricted_eq_source
      stepI guardedI restrictedI filterI
      (Statistic.itemsWitness_fitsTotal priorP likelihoodP observationsP environment within) ρ]

end Items

end Examples.Studies.CollapsedFilter.RunLaw
