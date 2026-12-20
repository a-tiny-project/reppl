module
import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp

import RePPL.Ch.Meaning.Safe.Reading
public import RePPL.Inference.Marginal.CellCode
public import RePPL.Distributions.Categorical.Runtime.Call
public import RePPL.Inference.Marginal.Distributions.Categorical.Law

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Categorical

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal.CellCode (CellFamily)
open RePPL.Distributions.Categorical.Runtime.Code (summary pick Weights)

abbrev Table : Ty := .arrow .nat (.real .nonneg)

ch def choiceMove (table : ℕ → ℝ≥0) (weights : List ℝ≥0) ⊢ List ℝ≥0 :=
  let tally := summary weights
  (foldr (fun (weight : ℝ≥0) => fun (state : List ℝ≥0 × ℕ) =>
      (((if 0 < toReal tally.1 then weight else 1) * table (tally.2 - 1 - state.2)) :: state.1,
        state.2 + 1))
    ((if tally.2 == 0 then [1 * table 0] else ([] : List ℝ≥0)), (0 : ℕ)) weights).1

ch def choiceReadTotal (table : ℕ → ℝ≥0) (weights : List ℝ≥0) ⊢ ℝ≥0 :=
  let tally := summary weights
  if tally.2 == 0 then 1
  else foldr (fun (weight : ℝ≥0) => fun (sum : ℝ≥0) =>
    sum + (if 0 < toReal tally.1 then weight else 1)) 0 weights

@[reducible] ch def choiceWeight (table : ℕ → ℝ≥0) (weights : List ℝ≥0) ⊢ ℝ≥0 :=
  let moved := choiceMove
  match toPositive? (toReal (choiceReadTotal table weights)) with
  | inl _ => 0
  | inr total => toNNReal (toReal (summary moved).1 / total)

@[reducible] ch def choiceLikelihood (table : ℕ → ℝ≥0) (position : ℕ) ⊢ ℝ≥0 :=
  table position

theorem choiceLikelihood_safe : Safe choiceLikelihood Measure.Set.univ := by safe
theorem choiceWeight_safe : Safe choiceWeight Measure.Set.univ := by safe
theorem choiceMove_safe : Safe choiceMove Measure.Set.univ := by safe

noncomputable def choice : CellFamily Weights .nat Table where
  draw := pick
  drawSafe := RePPL.Distributions.Categorical.Runtime.Law.pick_safe
  likelihood := choiceLikelihood
  weight := choiceWeight
  move := choiceMove
  likelihoodSafe := choiceLikelihood_safe
  weightSafe := choiceWeight_safe
  moveSafe := choiceMove_safe

section Meaning

open RePPL.Inference.Marginal.Distributions.Categorical.Law
open Probability.Real (NNReal)
open RePPL.Distributions.Categorical.Runtime.Code (law)
open RePPL.Ch.Meaning.FirstOrder.Values (lawMeasure)
open RePPL.Distributions.Categorical.Runtime.Call (weightsEnvironment pick_kernel ofAtomic_weights)

noncomputable def weightsOf (weights : (space Weights).Carrier) : List NNReal :=
  Meaning.FirstOrder.List.decode (element := .real .nonneg) weights

theorem decode_toAtomic (weights : (space Weights).Carrier) :
    Surface.Derived.ListLaw.denoteDecode Carrier.Base.base (.real .nonneg)
        (Meaning.Space.Comparison.toAtomic (Syntax.FirstOrder.list (Syntax.FirstOrder.real .nonneg)) weights) =
      weightsOf weights := by
  have encoded : Meaning.FirstOrder.List.encode (element := .real .nonneg) (weightsOf weights) = weights :=
    Meaning.FirstOrder.List.encode_decode _
  have read : ∀ values : List NNReal,
      Surface.Derived.ListLaw.denoteDecode Carrier.Base.base (.real .nonneg)
          (Meaning.Space.Comparison.toAtomic (Syntax.FirstOrder.list (Syntax.FirstOrder.real .nonneg))
            (Meaning.FirstOrder.List.encode (element := .real .nonneg) values)) = values := fun values => by
    rw [← ofAtomic_weights values, Meaning.Space.Comparison.toAtomic_ofAtomic,
      Surface.Derived.ListLaw.denoteDecode_encode]
  have := read (weightsOf weights)
  rwa [encoded] at this

theorem choice_reading (weights : (space Weights).Carrier) :
    lawMeasure .sfin Syntax.FirstOrder.nat (choice.drawLaw weights) =
      RePPL.Distributions.Categorical.Runtime.Code.law (weightsOf weights) := by
  refine (choice.drawLaw_reading
    (⟨RePPL.Distributions.Categorical.Runtime.Law.pick_safe⟩ :
      Safe.FirstOrder.FirstOrderInterpretation weightsEnvironment .nat pick)
    (fun weights => (weights, ())) (fun _ => rfl) weights).trans ?_
  rw [pick_kernel]
  exact congrArg RePPL.Distributions.Categorical.Runtime.Code.law (decode_toAtomic weights)

theorem choice_likelihoodAt (table : (space Table).Carrier) (position : (space .nat).Carrier) :
    choice.likelihoodAt table position = Real.ENNReal.finite (table position) := by
  show Real.ENNReal.finite (Safe.Meaning.meaning choiceLikelihood choiceLikelihood_safe
    (position, table, ())) = _
  read_meaning

open RePPL.Ch.Surface.Derived.ListLaw (denoteEncode denoteDecode eval_foldValue denoteDecode_encode
  denoteEncode_decode)
open RePPL.Distributions.Categorical.Runtime.Law (summaryValue summaryValue_eq signValue readWith
  readWith_signValue signValue_zero signValue_positive readTotalValue readTotalValue_eq)
open RePPL.Distributions.Categorical.Runtime.Code (total)
open RePPL.Distributions.Categorical.Runtime.Call (callSubstitution)

theorem summary_eval (values : List NNReal) :
    summary.eval Carrier.Base.base rfl (denoteEncode Carrier.Base.base (.real .nonneg) values, ()) =
      summaryValue values := by
  change (Surface.Derived.List.foldValue (element := .real .nonneg)
    (result := RePPL.Distributions.Categorical.Runtime.Code.Summary) _ _ _).eval
      Carrier.Base.base _ _ = _
  rw [eval_foldValue _ rfl rfl rfl]
  simp only [phrase_eval, Var.get, denoteDecode_encode]
  rfl

theorem summary_subst_eval {context : Ctx} (substitution : Substitution [Weights] context)
    (headPure : Pure (substitution .head)) (pure : Pure (summary.subst substitution))
    (environment : Env Carrier.Base.base context) :
    (summary.subst substitution).eval Carrier.Base.base pure environment =
      summaryValue (denoteDecode Carrier.Base.base (.real .nonneg)
        ((substitution .head).eval Carrier.Base.base headPure environment)) := by
  have agrees := Phrase.eval_subst Carrier.Base.base summary substitution
    ((substitution .head).eval Carrier.Base.base headPure environment, ()) environment
    (fun | .head, _ => rfl) rfl pure
  refine agrees.trans ?_
  generalize (substitution .head).eval Carrier.Base.base headPure environment = encoded
  have read := summary_eval (denoteDecode Carrier.Base.base (.real .nonneg) encoded)
  rwa [denoteEncode_decode] at read

theorem summary_call_eval {context : Ctx} (weights : Val context Weights) (weightsPure : Pure weights)
    (pure : Pure (summary.call (.cons weights .nil)))
    (environment : Env Carrier.Base.base context) :
    (summary.call (.cons weights .nil)).eval
        Carrier.Base.base pure environment =
      summaryValue (denoteDecode Carrier.Base.base (.real .nonneg)
        (weights.eval Carrier.Base.base weightsPure environment)) :=
  summary_subst_eval _ weightsPure pure environment

theorem fold_positions {element encoded value : Type} (encode : List value → encoded)
    (decode : encoded → List value) (decode_encode : ∀ values, decode (encode values) = values)
    (read : element → Nat → value) (count : Nat) (rest : List value)
    (step : element → encoded × Nat → encoded × Nat)
    (steps : ∀ item state, step item state =
      (encode (read item (count - 1 - state.2) :: decode state.1), state.2 + 1)) :
    ∀ values : List element, values.length ≤ count →
      values.foldr step (encode rest, 0) =
        (encode (values.mapIdx (fun position item => read item (count - values.length + position)) ++
          rest), values.length)
  | [], _ => by simp
  | item :: later, within => by
    have bound : later.length + 1 ≤ count := by simpa using within
    rw [List.foldr_cons, fold_positions encode decode decode_encode read count rest step steps later
      (by omega), steps, decode_encode, List.mapIdx_cons, List.length_cons]
    have head : count - 1 - later.length = count - (later.length + 1) + 0 := by omega
    have tail : ∀ position, count - later.length + position =
        count - (later.length + 1) + (position + 1) := by intro; omega
    simp only [head, tail, List.cons_append]

theorem move_eval (values : List NNReal) (table : Nat → NNReal) :
    choiceMove.eval Carrier.Base.base rfl
        (denoteEncode Carrier.Base.base (.real .nonneg) values, table, ()) =
      denoteEncode Carrier.Base.base (.real .nonneg) (movedOf values table) := by
  simp only [choiceMove, phrase_eval]
  rw [summary_call_eval]
  case weightsPure => rfl
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode]
  change ((Surface.Derived.List.foldValue (element := .real .nonneg)
    (result := .product (Syntax.List.Declaration.ty (.real .nonneg)) .nat) _ _ _).eval
      Carrier.Base.base _ _).1 = _
  rw [eval_foldValue _ rfl rfl rfl]
  simp only [phrase_eval, Var.get, denoteDecode_encode, Surface.Derived.ListLaw.eval_consValue,
    Surface.Derived.ListLaw.eval_nilValue, Ty.share, BinaryOp.eval, LiteralForm.denote]
  cases values with
  | nil =>
    have count : Nat.beq (summaryValue []).2 0 = true := rfl
    simp only [List.foldr_nil, count, movedOf_nil]
    congr 2
    rw [← NNReal.ofRat_one]
    rfl
  | cons weight rest =>
    have count : Nat.beq (summaryValue (weight :: rest)).2 0 = false := by
      rw [summaryValue_eq]
      rfl
    simp only [count]
    refine (congrArg Prod.fst (fold_positions (denoteEncode Carrier.Base.base (.real .nonneg))
      (denoteDecode Carrier.Base.base (.real .nonneg)) (denoteDecode_encode Carrier.Base.base (.real .nonneg))
      (fun item position => NNReal.mul (readWith (signValue (weight :: rest)) item) (table position))
      (summaryValue (weight :: rest)).2 [] _ (fun item state => ?steps) (weight :: rest)
      (Nat.le_of_eq (by rw [summaryValue_eq])))).trans ?_
    case steps =>
      refine Prod.ext ?_ rfl
      refine congrArg (fun head => denoteEncode Carrier.Base.base (.real .nonneg)
        (head :: denoteDecode Carrier.Base.base (.real .nonneg) state.1)) ?_
      apply Subtype.ext
      show Probability.Real.Construction.Dedekind.mul _ _ = Probability.Real.Construction.Dedekind.mul _ _
      refine congrArg (fun read => Probability.Real.Construction.Dedekind.mul read _) ?_
      unfold readWith signValue
      simp only [NNReal.toReal]
      cases Carrier.Base.base.lt (Carrier.Base.base.rat 0) (summaryValue (weight :: rest)).fst.val
      · rfl
      · rfl
    have nonempty : weight :: rest ≠ [] := List.cons_ne_nil _ _
    simp only [List.append_nil, summaryValue_eq, Nat.sub_self, Nat.zero_add]
    congr 1
    apply List.ext_getElem
    · rw [List.length_mapIdx, movedOf_length, readsOf_length nonempty]
    · intro position within _
      have inside : position < (weight :: rest).length := by simpa using within
      simp only [List.getElem_mapIdx, movedOf, List.getElem_map, List.getElem_range]
      rw [readOf_eq nonempty inside]
      exact congrArg (NNReal.mul · _) (readWith_signValue (weight :: rest) ⟨position, inside⟩)

theorem readsOf_map {values : List NNReal} (nonempty : values ≠ []) :
    readsOf values = values.map (readWith (signValue values)) := by
  unfold readsOf
  rw [ite_eq_right nonempty]
  by_cases zero : total values = NNReal.zero
  · rw [ite_eq_left zero, signValue_zero zero]
    simp [readWith, NNReal.ofRat_one]
  · rw [ite_eq_right zero, signValue_positive zero, show readWith true = id from rfl, List.map_id]

theorem readTotal_eval (values : List NNReal) (table : Nat → NNReal) :
    choiceReadTotal.eval Carrier.Base.base rfl
        (denoteEncode Carrier.Base.base (.real .nonneg) values, table, ()) =
      total (readsOf values) := by
  simp only [choiceReadTotal, phrase_eval]
  rw [summary_call_eval]
  case weightsPure => rfl
  simp only [phrase_eval, Var.get, Ty.share, denoteDecode_encode, BinaryOp.eval, LiteralForm.denote]
  cases values with
  | nil =>
    have count : Nat.beq (summaryValue []).2 0 = true := rfl
    simp only [count]
    rw [show readsOf [] = [NNReal.one] by simp [readsOf]]
    show _ = NNReal.add NNReal.one NNReal.zero
    rw [NNReal.add_zero, ← NNReal.ofRat_one]
    rfl
  | cons weight rest =>
    have count : Nat.beq (summaryValue (weight :: rest)).2 0 = false := by
      rw [summaryValue_eq]
      rfl
    simp only [count]
    have nonempty : weight :: rest ≠ [] := List.cons_ne_nil _ _
    change (Surface.Derived.List.foldValue (element := .real .nonneg) (result := .real .nonneg) _ _ _).eval
      Carrier.Base.base _ _ = _
    rw [eval_foldValue _ rfl rfl rfl]
    simp only [phrase_eval, Var.get, denoteDecode_encode, Ty.share, BinaryOp.eval, LiteralForm.denote]
    rw [readsOf_map nonempty]
    show _ = NNReal.additiveLaws.listSum _
    rw [← readTotalValue_eq]
    unfold readTotalValue
    congr 1
    · funext item sum
      apply Subtype.ext
      show Probability.Real.Construction.Dedekind.add _ _ = Probability.Real.Construction.Dedekind.add _ _
      refine congrArg (fun read => Probability.Real.Construction.Dedekind.add _ read) ?_
      unfold readWith signValue
      simp only [NNReal.toReal]
      cases Carrier.Base.base.lt (Carrier.Base.base.rat 0) (summaryValue (weight :: rest)).fst.val
      · rfl
      · rfl

theorem val_subst_eval {source context : Ctx} {ty : Ty} (phrase : Val source ty)
    (substitution : Substitution source context) (sourceEnvironment : Env Carrier.Base.base source)
    (environment : Env Carrier.Base.base context)
    (agrees : substitution.Agrees Carrier.Base.base sourceEnvironment environment) (pure : Pure phrase)
    (substitutedPure : Pure (phrase.subst substitution)) :
    (phrase.subst substitution).eval Carrier.Base.base substitutedPure environment =
      phrase.eval Carrier.Base.base pure sourceEnvironment :=
  Phrase.eval_subst Carrier.Base.base phrase substitution sourceEnvironment environment agrees pure
    substitutedPure

theorem val_call_eval {source context : Ctx} {ty : Ty} (phrase : Val source ty)
    (arguments : Assignment context source) (sourceEnvironment : Env Carrier.Base.base source)
    (environment : Env Carrier.Base.base context)
    (agrees : Substitution.Agrees Carrier.Base.base arguments.substitution sourceEnvironment environment)
    (pure : Pure phrase) (calledPure : Pure (phrase.call arguments)) :
    (phrase.call arguments).eval Carrier.Base.base calledPure environment =
      phrase.eval Carrier.Base.base pure sourceEnvironment :=
  val_subst_eval phrase arguments.substitution sourceEnvironment environment agrees pure calledPure

theorem weight_eval (values : List NNReal) (table : Nat → NNReal) :
    choiceWeight.eval Carrier.Base.base rfl
        (denoteEncode Carrier.Base.base (.real .nonneg) values, table, ()) =
      NNReal.div (total (movedOf values table)) (total (readsOf values)) := by
  simp only [choiceWeight, phrase_eval]
  rw [move_eval, val_call_eval choiceReadTotal _
    (denoteEncode Carrier.Base.base (.real .nonneg) values, table, ()) _ ?agrees rfl, readTotal_eval]
  case agrees =>
    intro ty bound evidence
    cases bound with
    | head =>
      change Phrase.eval Carrier.Base.base (Val.var Var.head.tail) _ _ = _
      simp only [phrase_eval, Var.get]
    | tail bound =>
      cases bound with
      | head =>
        change Phrase.eval Carrier.Base.base (Val.var Var.head.tail.tail) _ _ = _
        simp only [phrase_eval, Var.get]
      | tail bound => cases bound
  simp only [Ty.share, UnaryOp.eval, Var.get]
  have positive : NNReal.lt NNReal.zero (total (readsOf values)) :=
    (NNReal.zero_lt_iff_ne_zero _).mpr (readsOf_total_ne_zero values)
  rw [show Carrier.Base.base.classify Domain.positive (total (readsOf values)).val = .inr ⟨_, positive⟩ from
    RePPL.Ch.Carrier.Base.classify_of_holds positive]
  simp only []
  rw [summary_call_eval]
  case weightsPure => rfl
  simp only [phrase_eval, Var.get, denoteDecode_encode, summaryValue_eq]
  apply Subtype.ext
  show NNReal.toReal (NNReal.ofReal (Probability.Real.Construction.Dedekind.div
    (total (movedOf values table)).val (total (readsOf values)).val)) = (NNReal.div _ _).val
  rw [NNReal.ofReal_of_nonnegative (Probability.Real.Construction.Dedekind.div_nonnegative
    (total (movedOf values table)).property (total (readsOf values)).property)]
  rfl

theorem weights_related (weights : (space Weights).Carrier) :
    Meaning.Space.Relation.Related Weights weights
      (denoteEncode Carrier.Base.base (.real .nonneg) (weightsOf weights)) := by
  apply (Meaning.FirstOrder.Values.related_iff_toAtomic
    (Syntax.FirstOrder.list (Syntax.FirstOrder.real .nonneg)) _ _).mpr
  rw [← decode_toAtomic, denoteEncode_decode]

theorem meaning_related {ty : Ty} (phrase : Val [Weights, Table] ty) (pure : Pure phrase)
    (safe : Safe phrase Measure.Set.univ) (weights : (space Weights).Carrier)
    (table : (space Table).Carrier) :
    Meaning.Space.Relation.Related ty (Safe.Meaning.meaning phrase safe (weights, table, ()))
      (phrase.eval Carrier.Base.base pure
        (denoteEncode Carrier.Base.base (.real .nonneg) (weightsOf weights),
          (fun position => table position), ())) := by
  rw [Safe.Meaning.meaning_apply]
  exact Safe.Relation.meaningOn_related phrase pure Measure.Set.univ safe ⟨(weights, table, ()), trivial⟩
    _ ⟨weights_related weights, fun _ _ same => same ▸ rfl, trivial⟩

theorem choice_moveAt (table : (space Table).Carrier) (weights : (space Weights).Carrier) :
    weightsOf (choice.moveAt table weights) = movedOf (weightsOf weights) (fun position => table position) := by
  have related := (Meaning.FirstOrder.Values.related_iff_toAtomic
    (Syntax.FirstOrder.list (Syntax.FirstOrder.real .nonneg)) _ _).mp
    (meaning_related choiceMove rfl choiceMove_safe weights table)
  rw [move_eval] at related
  rw [← decode_toAtomic]
  exact (congrArg (denoteDecode Carrier.Base.base (.real .nonneg)) related).trans
    (denoteDecode_encode _ _ _)

theorem choice_weightAt (table : (space Table).Carrier) (weights : (space Weights).Carrier) :
    choice.weightAt table weights =
      Real.ENNReal.finite (NNReal.div (total (movedOf (weightsOf weights) (fun position => table position)))
        (total (readsOf (weightsOf weights)))) := by
  have related : Safe.Meaning.meaning choiceWeight choiceWeight_safe (weights, table, ()) = _ :=
    meaning_related choiceWeight rfl choiceWeight_safe weights table
  rw [weight_eval] at related
  exact congrArg Real.ENNReal.finite related

/-- Certifies exact Bayes rule for a discrete categorical latent: reweighting a
category distribution by any nonnegative likelihood table yields the exact
normalizing evidence sum and updated posterior category weights.

Discharges `CellFamily.Absorbs` for the finite categorical belief family
`choice`. -/
theorem choice_absorbs : choice.Absorbs :=
  choice.absorbs_of_reading Syntax.FirstOrder.nat
    (measure := fun weights => RePPL.Distributions.Categorical.Runtime.Code.law (weightsOf weights))
    choice_reading (fun weights table => by
      have likelihood : (fun entry => choice.likelihoodAt table
          (Meaning.Space.Comparison.ofAtomic Syntax.FirstOrder.nat entry)) =
          fun position => Real.ENNReal.finite (table position) :=
        funext fun position => choice_likelihoodAt table position
      refine (congrArg
          (fun density =>
            (RePPL.Distributions.Categorical.Runtime.Code.law (weightsOf weights)).withDensity
              density)
          likelihood).trans
        ((law_withDensity (weightsOf weights) (fun position => table position)).trans ?_)
      rw [choice_weightAt, choice_moveAt])

end Meaning

end RePPL.Inference.Marginal.Distributions.Categorical
