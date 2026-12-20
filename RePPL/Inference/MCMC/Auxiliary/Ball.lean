module
public import RePPL.Inference.MCMC.Auxiliary.Pick
import RePPL.Ch.Meaning.Reads.Tactic

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.MCMC.Auxiliary.Ball

open Probability.Real Probability.Measure Probability.Inference
open RePPL RePPL.Inference RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Weighting
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open RePPL.Inference.MCMC.Auxiliary.Pairs RePPL.Inference.MCMC.Auxiliary.Neighbourhood
open RePPL.Inference.MCMC.Auxiliary.Pick
open RePPL.Distributions.Categorical.Runtime.Code (law readAt total Weights)

variable {context : Ctx} {τ : Ty}

def onesOf (neighbours : Val (τ :: context) (.list τ)) : Val (τ :: context) Weights :=
  ch% foldr (fun (item : τ) => fun (rest : List ℝ≥0) => (1 : ℝ≥0) :: rest) [] neighbours

def countOf (neighbours : Val (τ :: context) (.list τ)) : Val (τ :: context) (.real .nonneg) :=
  ch% foldr (fun (item : τ) => fun (count : ℝ≥0) => count + 1) 0 neighbours

def shareAt (neighbours : Val (τ :: context) (.list τ)) (weight : Val (τ :: context) (.real .nonneg)) :
    Val (τ :: context) (.real .nonneg) :=
  let count := countOf neighbours
  ch% match toPositive? (toReal count) with
    | inl empty => (0 : ℝ≥0)
    | inr size => toNNReal (toReal weight / size)

def sharesOf (neighbours : Val (τ :: context) (.list τ)) (weight : Val (τ :: context) (.real .nonneg)) :
    Val (τ :: context) Weights :=
  let atItem : Val (Weights :: τ :: τ :: context) (.real .nonneg) :=
    (shareAt neighbours weight).rename (Renaming.skip Weights (Renaming.lift (Renaming.weaken τ)))
  ch% foldr (fun (item : τ) => fun (rest : List ℝ≥0) => atItem :: rest) [] neighbours

def elementAt {Δ : Ctx} (list : Val Δ (.list τ)) (position : Val Δ .nat) (fallback : Val Δ τ) :
    Val Δ τ :=
  let length : Val Δ .nat := ch% foldr (fun (item : τ) => fun (count : ℕ) => count + 1) 0 list
  ch% let total := length; (foldr (fun (item : τ) => fun (state : ℕ × τ) =>
      (state.1 + 1, if state.1 + position + 1 == total then item else state.2))
    ((0 : ℕ), fallback) list).2

def readOf (neighbours : Val (τ :: context) (.list τ)) : Val (.nat :: τ :: context) τ :=
  elementAt (neighbours.weaken .nat) (.var .head) (.var (.tail .head))

theorem point_one {place : LiteralPlace} (value : Domain.RatIn .nonneg) (one : value.val = 1) :
    RePPL.Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := place) Domain.nonneg)
      value = NNReal.one := by
  obtain ⟨rational, holds⟩ := value
  simp only at one
  subst one
  exact NNReal.ext Construction.Dedekind.ofRat_one

theorem point_zero {place : LiteralPlace} (value : Domain.RatIn .nonneg) (zero : value.val = 0) :
    RePPL.Ch.Meaning.Space.Values.literalPoint (LiteralForm.real (place := place) Domain.nonneg)
      value = NNReal.zero := by
  obtain ⟨rational, holds⟩ := value
  simp only at zero
  subst zero
  exact NNReal.ext Construction.Dedekind.ofRat_zero

noncomputable def size {α : Type} (items : List α) : NNReal :=
  NNReal.additiveLaws.listSum (items.map fun _ => NNReal.one)

theorem size_ne_zero {α : Type} {items : List α} (nonempty : items ≠ []) :
    size items ≠ NNReal.zero := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  intro zero
  exact NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp zero).1

theorem length_fold {β : Type} (items : List β) (step : β → Nat → Nat) (start : Nat)
    (steps : ∀ item count, step item count = count + 1) (starts : start = 0) :
    items.foldr step start = items.length := by
  induction items with
  | nil => exact starts
  | cons item rest induction => rw [List.foldr_cons, induction, steps]; rfl

theorem read_fold {β : Type} (fallback : β) (position total : Nat)
    (step : β → Nat × β → Nat × β)
    (steps : ∀ item state, step item state = (state.1 + 1,
      match Nat.beq (state.1 + position + 1) total with
      | true => item
      | false => state.2)) :
    ∀ (items : List β) (before : Nat), before + items.length = total →
      items.foldr step (0, fallback) =
        (items.length, if before ≤ position ∧ position < total then
          items.getD (position - before) fallback else fallback)
  | [], before, length => by
      simp only [List.length_nil, Nat.add_zero] at length
      subst length
      simp only [List.foldr_nil, List.length_nil]
      rw [ite_eq_right (by omega)]
  | item :: rest, before, length => by
      simp only [List.length_cons] at length
      rw [List.foldr_cons, read_fold fallback position total step steps rest (before + 1) (by omega),
        steps]
      simp only [List.length_cons]
      by_cases here : position = before
      · subst here
        rw [show rest.length + position + 1 = total from by omega, Nat.beq_refl,
          ite_eq_left (show position ≤ position ∧ position < total by omega), Nat.sub_self]
        rfl
      · rw [show Nat.beq (rest.length + position + 1) total = false from by
          cases equal : Nat.beq (rest.length + position + 1) total
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true equal) (by omega)]
        by_cases inside : before + 1 ≤ position ∧ position < total
        · rw [ite_eq_left inside, ite_eq_left (by omega),
            show position - before = (position - (before + 1)) + 1 from by omega]
          rfl
        · rw [ite_eq_right inside, ite_eq_right (by omega)]

theorem meaning_reads {Δ : Ctx} {ty : Ty} {value : Val Δ ty}
    {reading : Probability.QuasiBorel.Hom
      (RePPL.Ch.Meaning.Safe.Region.space (Probability.Measure.Set.univ : RePPL.Ch.Meaning.Safe.Region Δ))
      (RePPL.Ch.Meaning.Space.Types.space ty)}
    (reads : RePPL.Ch.Meaning.Reads value Probability.Measure.Set.univ reading)
    (safe : Meaning.Safe value Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning value safe input =
      reading (RePPL.Ch.Meaning.Safe.Region.everywhere Δ input) :=
  (RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning value safe reads.safe
    (RePPL.Ch.Meaning.Safe.Region.everywhere Δ input)).symm.trans
    (reads.apply reads.safe _)

theorem decode_foldr_map {element : Ty} {β : Type}
    (head : β → (RePPL.Ch.Meaning.Space.Types.space element).Carrier)
    (step : β → (RePPL.Ch.Meaning.Space.Types.space (.list element)).Carrier →
      (RePPL.Ch.Meaning.Space.Types.space (.list element)).Carrier)
    (start : (RePPL.Ch.Meaning.Space.Types.space (.list element)).Carrier)
    (starts : RePPL.Ch.Meaning.FirstOrder.List.decode start = [])
    (steps : ∀ item rest, RePPL.Ch.Meaning.FirstOrder.List.decode (step item rest) =
      head item :: RePPL.Ch.Meaning.FirstOrder.List.decode rest) :
    ∀ items : List β,
      RePPL.Ch.Meaning.FirstOrder.List.decode (items.foldr step start) = items.map head
  | [] => starts
  | item :: rest => by
      rw [List.foldr_cons, steps, decode_foldr_map head step start starts steps rest]
      rfl

theorem onesOf_meaning {neighbours : Val (τ :: context) (.list τ)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (safe : Meaning.Safe (onesOf neighbours) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment (τ :: context)).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning (onesOf neighbours) safe input) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode
        (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe input)).map
        fun _ => NNReal.one := by
  have neighboursReads := RePPL.Ch.Meaning.Reads.of_safe neighbours neighboursSafe
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold onesOf
    reads
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply,
    RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning neighbours neighboursSafe]
  refine decode_foldr_map (element := .real .nonneg) (fun _ => NNReal.one) _ _ ?starts ?steps _
  case starts => exact RePPL.Ch.Meaning.FirstOrder.List.decode_encode _
  case steps =>
    intro item rest
    read_point
    exact congrArg (· :: _) (point_one _ rfl)

theorem countOf_meaning {neighbours : Val (τ :: context) (.list τ)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (safe : Meaning.Safe (countOf neighbours) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment (τ :: context)).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning (countOf neighbours) safe input =
      size (RePPL.Ch.Meaning.FirstOrder.List.decode
        (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe input)) := by
  have neighboursReads := RePPL.Ch.Meaning.Reads.of_safe neighbours neighboursSafe
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold countOf
    reads
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply,
    RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning neighbours neighboursSafe]
  read_point
  erw [show ((RePPL.Ch.Meaning.Safe.Region.everywhere (τ :: context)) input).val = input from rfl]
  generalize RePPL.Ch.Meaning.FirstOrder.List.decode
    (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe input) = items
  unfold size
  induction items with
  | nil =>
      refine point_zero _ ?_
      rfl
  | cons item rest induction =>
      rw [List.foldr_cons, induction]
      erw [point_one _ rfl]
      exact NNReal.add_comm _ _

theorem countOf_safe {neighbours : Val (τ :: context) (.list τ)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ) :
    Meaning.Safe (countOf neighbours) Probability.Measure.Set.univ := by
  have neighboursReads := RePPL.Ch.Meaning.Reads.of_safe neighbours neighboursSafe
  obtain ⟨_, reads⟩ : ∃ reading,
      RePPL.Ch.Meaning.Reads (countOf neighbours) Probability.Measure.Set.univ reading := by
    apply Exists.intro
    unfold countOf
    reads
  exact reads.safe

theorem shareAt_meaning {neighbours : Val (τ :: context) (.list τ)}
    {weight : Val (τ :: context) (.real .nonneg)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ)
    (safe : Meaning.Safe (shareAt neighbours weight) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment (τ :: context)).Carrier)
    (nonempty : RePPL.Ch.Meaning.FirstOrder.List.decode
      (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe input) ≠ []) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning (shareAt neighbours weight) safe input =
      NNReal.div (RePPL.Ch.Meaning.Safe.Meaning.meaning weight weightSafe input)
        (size (RePPL.Ch.Meaning.FirstOrder.List.decode
          (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe input))) := by
  have weightReads := RePPL.Ch.Meaning.Reads.of_safe weight weightSafe
  have countReads := RePPL.Ch.Meaning.Reads.of_safe (countOf neighbours) (countOf_safe neighboursSafe)
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold shareAt
    reads
    exact RePPL.Ch.Meaning.Reads.rename_of_safe weight weightSafe (Renaming.weaken _) _
  have counted := countOf_meaning neighboursSafe (countOf_safe neighboursSafe) input
  have positive := (NNReal.zero_lt_iff_ne_zero _).mpr (size_ne_zero nonempty)
  generalize size (RePPL.Ch.Meaning.FirstOrder.List.decode
    (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe input)) = total
    at counted positive ⊢
  have classified : UnaryOp.eval base (UnaryOp.classify Domain.positive)
      (UnaryOp.eval base (UnaryOp.widen (d := .nonneg) (e := .all) (by decide)) total) =
        .inr ⟨total.toReal, positive⟩ :=
    Carrier.Uniform.toPositive_of_positive positive
  erw [RePPL.Ch.Meaning.Safe.Region.cases_right _ _ _ _ ?tagged]
  case tagged =>
    simp only [Probability.QuasiBorel.Hom.comp_apply]
    erw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning (countOf neighbours)
      (countOf_safe neighboursSafe), counted]
    exact classified
  have renamed : ∀ point : (RePPL.Ch.Meaning.Space.Types.space (.real .positive)).Carrier,
      RePPL.Ch.Meaning.Space.Renaming.renameEnvironment (source := τ :: context)
        (Renaming.weaken (Ty.real .positive)) (point, input) = input := fun point =>
    RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_weaken (point, input)
  refine Eq.trans ?_ (congrArg (fun environment => NNReal.div
    (RePPL.Ch.Meaning.Safe.Meaning.meaning weight weightSafe environment) total)
    (renamed ⟨total.toReal, positive⟩))
  apply NNReal.ext
  exact NNReal.toReal_ofReal
    (Construction.Dedekind.div_nonnegative
      (RePPL.Ch.Meaning.Safe.Meaning.meaning weight weightSafe
        (RePPL.Ch.Meaning.Space.Renaming.renameEnvironment (source := τ :: context)
          (Renaming.weaken (Ty.real .positive)) (⟨total.toReal, positive⟩, input))).property
      positive.1)

theorem shareAt_safe {neighbours : Val (τ :: context) (.list τ)}
    {weight : Val (τ :: context) (.real .nonneg)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ) :
    Meaning.Safe (shareAt neighbours weight) Probability.Measure.Set.univ := by
  have weightReads := RePPL.Ch.Meaning.Reads.of_safe weight weightSafe
  have countReads := RePPL.Ch.Meaning.Reads.of_safe (countOf neighbours) (countOf_safe neighboursSafe)
  obtain ⟨_, reads⟩ : ∃ reading,
      RePPL.Ch.Meaning.Reads (shareAt neighbours weight) Probability.Measure.Set.univ reading := by
    apply Exists.intro
    unfold shareAt
    reads
    exact RePPL.Ch.Meaning.Reads.rename_of_safe weight weightSafe (Renaming.weaken _) _
  exact reads.safe

section Shares

attribute [local irreducible] shareAt in
theorem sharesOf_meaning {neighbours : Val (τ :: context) (.list τ)}
    {weight : Val (τ :: context) (.real .nonneg)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (shareSafe : Meaning.Safe (shareAt neighbours weight) Probability.Measure.Set.univ)
    (safe : Meaning.Safe (sharesOf neighbours weight) Probability.Measure.Set.univ)
    (point : (RePPL.Ch.Meaning.Space.Types.space τ).Carrier)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning (sharesOf neighbours weight) safe (point, input)) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode
        (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe (point, input))).map
        fun item => RePPL.Ch.Meaning.Safe.Meaning.meaning (shareAt neighbours weight) shareSafe
          (item, input) := by
  have neighboursReads := RePPL.Ch.Meaning.Reads.of_safe neighbours neighboursSafe
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold sharesOf
    reads
    exact RePPL.Ch.Meaning.Reads.rename_of_safe (shareAt neighbours weight) shareSafe _ _
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply,
    RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning neighbours neighboursSafe]
  refine decode_foldr_map (element := .real .nonneg) _ _ _ ?starts ?steps _
  case starts => exact RePPL.Ch.Meaning.FirstOrder.List.decode_encode _
  case steps =>
    intro item rest
    read_point
    erw [RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_skip,
      RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_lift,
      RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_weaken]

end Shares

theorem elementAt_meaning {Δ : Ctx} {list : Val Δ (.list τ)} {position : Val Δ .nat}
    {fallback : Val Δ τ} (listSafe : Meaning.Safe list Probability.Measure.Set.univ)
    (positionSafe : Meaning.Safe position Probability.Measure.Set.univ)
    (fallbackSafe : Meaning.Safe fallback Probability.Measure.Set.univ)
    (safe : Meaning.Safe (elementAt list position fallback) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning (elementAt list position fallback) safe input =
      (RePPL.Ch.Meaning.FirstOrder.List.decode
          (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).getD
        (RePPL.Ch.Meaning.Safe.Meaning.meaning position positionSafe input)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning fallback fallbackSafe input) := by
  have listReads := RePPL.Ch.Meaning.Reads.of_safe list listSafe
  have positionReads := RePPL.Ch.Meaning.Reads.of_safe position positionSafe
  have fallbackReads := RePPL.Ch.Meaning.Reads.of_safe fallback fallbackSafe
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold elementAt
    reads
    any_goals
      apply RePPL.Ch.Meaning.Reads.rename_of_safe
      repeat first | assumption | apply Meaning.Safe.rename
  read_point
  erw [Probability.QuasiBorel.Space.evaluate_pair, Probability.QuasiBorel.Space.curry_apply]
  read_point
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_apply, RePPL.Ch.Meaning.Safe.List.foldValue_apply]
  read_point
  simp only [RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_weaken]
  have lengthEq : List.foldr (fun _ rest => Nat.add rest 1) 0
      (RePPL.Ch.Meaning.FirstOrder.List.decode
        (RePPL.Ch.Meaning.Safe.meaningOn list Probability.Measure.Set.univ listSafe
          (RePPL.Ch.Meaning.Safe.Region.everywhere Δ input))) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode
        (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).length := by
    erw [RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning list listSafe]
    exact length_fold _ _ _ (fun _ _ => rfl) rfl
  generalize RePPL.Ch.Meaning.Safe.Meaning.meaning fallback fallbackSafe input = point
  obtain ⟨place, index⟩ : ∃ place : Nat,
      RePPL.Ch.Meaning.Safe.Meaning.meaning position positionSafe input = place := ⟨_, rfl⟩
  rw [index]
  refine (congrArg _ (read_fold point place
    (RePPL.Ch.Meaning.FirstOrder.List.decode
      (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).length _ ?steps
    (RePPL.Ch.Meaning.FirstOrder.List.decode
      (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)) 0 (Nat.zero_add _))).trans ?_
  case steps =>
    intro item state
    refine Prod.ext rfl ?_
    read_point
    all_goals
      rename_i condition
      erw [RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_skip,
        RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_skip,
        RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_weaken, index, lengthEq] at condition
    · have decided : Nat.beq (state.1 + place + 1)
          (RePPL.Ch.Meaning.FirstOrder.List.decode
            (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).length = true := condition
      rw [decided]
    · have decided : Nat.beq (state.1 + place + 1)
          (RePPL.Ch.Meaning.FirstOrder.List.decode
            (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).length = false :=
        Bool.eq_false_iff.mpr condition
      rw [decided]
      rfl
  show (if 0 ≤ place ∧ place < _ then _ else point) = _
  generalize RePPL.Ch.Meaning.FirstOrder.List.decode
    (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input) = items
  by_cases within : place < items.length
  · rw [ite_eq_left ⟨Nat.zero_le _, within⟩, Nat.sub_zero]
  · rw [ite_eq_right (fun inside => within inside.2)]
    simp [List.getD_eq_getElem?_getD, within]

theorem safe_of_reads {Δ : Ctx} {ty : Ty} {value : Val Δ ty}
    (reads : ∃ reading, RePPL.Ch.Meaning.Reads value Probability.Measure.Set.univ reading) :
    Meaning.Safe value Probability.Measure.Set.univ :=
  reads.elim fun _ read => read.safe

theorem onesOf_safe {neighbours : Val (τ :: context) (.list τ)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ) :
    Meaning.Safe (onesOf neighbours) Probability.Measure.Set.univ := by
  have neighboursReads := RePPL.Ch.Meaning.Reads.of_safe neighbours neighboursSafe
  refine safe_of_reads ?_
  apply Exists.intro
  unfold onesOf
  reads

section Shares

attribute [local irreducible] shareAt in
theorem sharesOf_safe {neighbours : Val (τ :: context) (.list τ)}
    {weight : Val (τ :: context) (.real .nonneg)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (shareSafe : Meaning.Safe (shareAt neighbours weight) Probability.Measure.Set.univ) :
    Meaning.Safe (sharesOf neighbours weight) Probability.Measure.Set.univ := by
  have neighboursReads := RePPL.Ch.Meaning.Reads.of_safe neighbours neighboursSafe
  refine safe_of_reads ?_
  apply Exists.intro
  unfold sharesOf
  reads
  exact RePPL.Ch.Meaning.Reads.rename_of_safe (shareAt neighbours weight) shareSafe _ _

end Shares

theorem elementAt_safe {Δ : Ctx} {list : Val Δ (.list τ)} {position : Val Δ .nat}
    {fallback : Val Δ τ} (listSafe : Meaning.Safe list Probability.Measure.Set.univ)
    (positionSafe : Meaning.Safe position Probability.Measure.Set.univ)
    (fallbackSafe : Meaning.Safe fallback Probability.Measure.Set.univ) :
    Meaning.Safe (elementAt list position fallback) Probability.Measure.Set.univ := by
  have listReads := RePPL.Ch.Meaning.Reads.of_safe list listSafe
  have positionReads := RePPL.Ch.Meaning.Reads.of_safe position positionSafe
  have fallbackReads := RePPL.Ch.Meaning.Reads.of_safe fallback fallbackSafe
  refine safe_of_reads ?_
  apply Exists.intro
  unfold elementAt
  reads
  any_goals
    apply RePPL.Ch.Meaning.Reads.rename_of_safe
    repeat first | assumption | apply Meaning.Safe.rename

theorem readOf_safe {neighbours : Val (τ :: context) (.list τ)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ) :
    Meaning.Safe (readOf neighbours) Probability.Measure.Set.univ :=
  elementAt_safe (Meaning.Safe.rename _ _ neighboursSafe) (Meaning.Safe.var _) (Meaning.Safe.var _)

theorem readOf_meaning {neighbours : Val (τ :: context) (.list τ)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (safe : Meaning.Safe (readOf neighbours) Probability.Measure.Set.univ) (position : Nat)
    (point : (RePPL.Ch.Meaning.Space.Types.space τ).Carrier)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning (readOf neighbours) safe (position, point, input) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode
        (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe (point, input))).getD
        position point := by
  have weakSafe : Meaning.Safe (neighbours.weaken .nat) Probability.Measure.Set.univ := Meaning.Safe.rename _ _ neighboursSafe
  refine (elementAt_meaning weakSafe (Meaning.Safe.var _) (Meaning.Safe.var _) safe _).trans ?_
  rw [RePPL.Ch.Meaning.Safe.Meaning.weaken neighbours neighboursSafe weakSafe,
    RePPL.Ch.Meaning.Safe.Values.var_apply, RePPL.Ch.Meaning.Safe.Values.var_apply]
  rfl

theorem near_states {ι : Type} {states : List ι} {near : ι → List ι}
    (symmetric : (pairsOut states near).Perm (pairsBack states near)) {point item : ι}
    (inside : point ∈ states) (neighbour : item ∈ near point) : item ∈ states := by
  have listed : (point, item) ∈ pairsBack states near :=
    symmetric.subset (List.mem_flatMap.mpr ⟨point, inside, List.mem_map.mpr ⟨item, neighbour, rfl⟩⟩)
  obtain ⟨aux, auxInside, pair⟩ := List.mem_flatMap.mp listed
  obtain ⟨_, _, same⟩ := List.mem_map.mp pair
  cases same
  exact auxInside

theorem spread_total {α : Type} (items : List α) (mass : NNReal) (nonempty : items ≠ []) :
    NNReal.additiveLaws.listSum (items.map fun _ => NNReal.div mass (size items)) = mass := by
  have total : NNReal.additiveLaws.listSum (items.map fun _ => NNReal.div mass (size items)) =
      NNReal.mul (NNReal.div mass (size items)) (size items) := by
    refine Eq.trans ?_ (NNReal.semiring.listSum_map_mul_left items _ fun _ => NNReal.one)
    exact congrArg NNReal.additiveLaws.listSum
      (List.map_congr_left fun _ _ => (NNReal.mul_one _).symm)
  rw [total, NNReal.div_mul_cancel _ (size_ne_zero nonempty)]

section Ball

variable {current : Ty} {X : Core.Law.QSpace.{0}}
  {encode : Probability.QuasiBorel.Hom X (RePPL.Ch.Meaning.Space.Types.environment context)}

@[macro_inline] def neighbourhoodBall {grade : Grade} {target : Code context grade current}
    {prior : Core.Law.LawFamily (RePPL.Ch.Meaning.Space.Types.environment context)
      (RePPL.Ch.Meaning.Space.Types.space current)}
    (targetReads : Core.Answer.Sem (Core.Law.churchLawSubject context grade current) target prior)
    {neighbours : Val (current :: context) (.list current)}
    {weight : Val (current :: context) (.real .nonneg)}
    (neighboursSafe : Meaning.Safe neighbours Probability.Measure.Set.univ)
    (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ)
    (states : X.Carrier → List (RePPL.Ch.Meaning.Space.Types.space current).Carrier)
    (near : X.Carrier → (RePPL.Ch.Meaning.Space.Types.space current).Carrier →
      List (RePPL.Ch.Meaning.Space.Types.space current).Carrier)
    (mass : X.Carrier → (RePPL.Ch.Meaning.Space.Types.space current).Carrier → NNReal)
    (scale : X.Carrier → ENNReal)
    (symmetric : ∀ x, (pairsOut (states x) (near x)).Perm (pairsBack (states x) (near x)))
    (targets : ∀ x,
      (prior (encode x)).val =
        Measure.smul (scale x)
          (weighted (RePPL.Ch.Meaning.Space.Types.space current).toMeasurable (states x) (mass x)))
    (nonempty : ∀ x value, value ∈ states x → near x value ≠ [])
    (neighboursValue : ∀ x value, value ∈ states x →
      RePPL.Ch.Meaning.FirstOrder.List.decode
          (RePPL.Ch.Meaning.Safe.Meaning.meaning neighbours neighboursSafe (value, encode x)) =
        near x value)
    (weightValue : ∀ x value, value ∈ states x →
      RePPL.Ch.Meaning.Safe.Meaning.meaning weight weightSafe (value, encode x) = mass x value) :
    Core.Law.LawAnswer (MCMC.Invariant.Law.invariantAt encode current) target :=
  have shareSafe := shareAt_safe neighboursSafe weightSafe
  neighbourhoodPick (ones := onesOf neighbours) (weighs := sharesOf neighbours weight)
    (read := readOf neighbours) targetReads (onesOf_safe neighboursSafe)
    (sharesOf_safe neighboursSafe shareSafe) (readOf_safe neighboursSafe)
    states near (fun x item => NNReal.div (mass x item) (size (near x item))) scale symmetric
    (fun x => by
      rw [targets x]
      unfold weighted
      refine congrArg (fun measure => Measure.smul (scale x) (Measure.listSum measure))
        (List.map_congr_left fun value inside => ?_)
      dsimp only
      rw [spread_total _ _ (nonempty x value inside)])
    (fun x value inside => by
      rw [onesOf_meaning neighboursSafe, neighboursValue x value inside])
    (fun x value inside => by
      rw [sharesOf_meaning neighboursSafe shareSafe, neighboursValue x value inside]
      refine List.map_congr_left fun item neighbour => ?_
      have itemInside := near_states (symmetric x) inside neighbour
      rw [shareAt_meaning neighboursSafe weightSafe _ _ (by
          rw [neighboursValue x item itemInside]
          exact nonempty x item itemInside),
        weightValue x item itemInside, neighboursValue x item itemInside])
    (fun x value inside position within => by
      rw [readOf_meaning neighboursSafe, neighboursValue x value inside]
      simp [List.getD_eq_getElem?_getD, within])

end Ball

def weightOf (weights : Val context Weights) : Val (.nat :: context) (.real .nonneg) :=
  elementAt (weights.weaken .nat) (.var .head) (ch% (0 : ℝ≥0))

theorem weightOf_safe {weights : Val context Weights} (weightsSafe : Meaning.Safe weights Probability.Measure.Set.univ) :
    Meaning.Safe (weightOf weights) Probability.Measure.Set.univ :=
  elementAt_safe (Meaning.Safe.rename _ _ weightsSafe) (Meaning.Safe.var _)
    (Meaning.Safe.of_pure rfl _)

theorem weightOf_meaning {weights : Val context Weights} (weightsSafe : Meaning.Safe weights Probability.Measure.Set.univ)
    (safe : Meaning.Safe (weightOf weights) Probability.Measure.Set.univ) (position : Nat)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier) :
    RePPL.Ch.Meaning.Safe.Meaning.meaning (weightOf weights) safe (position, input) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning weights weightsSafe input)).getD position
        NNReal.zero := by
  have weakSafe : Meaning.Safe (weights.weaken .nat) Probability.Measure.Set.univ := Meaning.Safe.rename _ _ weightsSafe
  refine (elementAt_meaning weakSafe (Meaning.Safe.var _) (Meaning.Safe.of_pure rfl _) safe _).trans ?_
  rw [RePPL.Ch.Meaning.Safe.Meaning.weaken weights weightsSafe weakSafe,
    RePPL.Ch.Meaning.Safe.Values.var_apply]
  refine congrArg _ ((RePPL.Ch.Meaning.Safe.Rules.literal_apply _ _ _ _).trans (point_zero _ ?_))
  rfl

theorem range_getD (masses : List NNReal) :
    (List.range masses.length).map (fun position => masses.getD position NNReal.zero) = masses :=
  enumerated masses _ fun position within => by simp [List.getD_eq_getElem?_getD, within]

theorem categorical_law {weights : Val context Weights} (weightsSafe : Meaning.Safe weights Probability.Measure.Set.univ)
    (callSafe : Meaning.Safe (Distributions.Categorical.Runtime.Call.call weights) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier)
    (positive : total (RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
      (RePPL.Ch.Meaning.Safe.Meaning.meaning weights weightsSafe input)) ≠ NNReal.zero) :
    (RePPL.Ch.Meaning.Space.Monad.Laws.embed .prob (RePPL.Ch.Meaning.Space.Types.space .nat)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning
          (Distributions.Categorical.Runtime.Call.call weights) callSafe input)).val =
      Measure.smul (ENNReal.finite (NNReal.div NNReal.one
          (total (RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
            (RePPL.Ch.Meaning.Safe.Meaning.meaning weights weightsSafe input)))))
        (weighted (RePPL.Ch.Meaning.Space.Types.space .nat).toMeasurable
          (List.range (RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
            (RePPL.Ch.Meaning.Safe.Meaning.meaning weights weightsSafe input)).length)
          fun position => (RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
            (RePPL.Ch.Meaning.Safe.Meaning.meaning weights weightsSafe input)).getD position
            NNReal.zero) := by
  have carried := Distributions.Categorical.Runtime.Call.call_law weightsSafe callSafe input
  generalize RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
    (RePPL.Ch.Meaning.Safe.Meaning.meaning weights weightsSafe input) = masses at carried positive ⊢
  generalize (RePPL.Ch.Meaning.Space.Monad.Laws.embed .prob (RePPL.Ch.Meaning.Space.Types.space .nat)
    (RePPL.Ch.Meaning.Safe.Meaning.meaning
      (Distributions.Categorical.Runtime.Call.call weights) callSafe input)).val = law at carried ⊢
  have summed : NNReal.additiveLaws.listSum ((List.range masses.length).map
      fun position => masses.getD position NNReal.zero) = total masses := by
    rw [range_getD]; rfl
  rw [← summed]
  refine Eq.trans ?_ (shares_weighted (X := (RePPL.Ch.Meaning.Space.Types.space .nat).toMeasurable)
    (List.range masses.length) (fun position => masses.getD position NNReal.zero)
    fun zero => positive (summed.symm.trans zero))
  refine Eq.trans ?_ ((law_map masses positive (fun position => position)
    (fun position => masses.getD position NNReal.zero) fun _ _ => rfl).trans (by
      rw [List.map_id']
      rfl))
  refine (Probability.Measure.Measure.map_id law).symm.trans ?_
  rw [← carried]
  refine Eq.trans ?_ (Probability.Measure.Measure.map_comp law _ _ _ _).symm
  rfl

theorem symmetric_filter {ι : Type} (states : List ι) (nodup : states.Nodup)
    (related : ι → ι → Bool) (swap : ∀ first second, related first second = related second first) :
    (pairsOut states fun point => states.filter (related point)).Perm
      (pairsBack states fun point => states.filter (related point)) := by
  have filtered : ∀ point, (states.filter (related point)).Nodup := fun point =>
    nodup.sublist List.filter_sublist
  have outNodup : (pairsOut states fun point => states.filter (related point)).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun point _ => (filtered point).map _ fun _ _ differ same =>
      differ (Prod.mk.inj same).2, nodup.imp fun differ => ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ same
    exact differ (Prod.mk.inj same).1
  have backNodup : (pairsBack states fun point => states.filter (related point)).Nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun point _ => (filtered point).map _ fun _ _ differ same =>
      differ (Prod.mk.inj same).1, nodup.imp fun differ => ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ same
    exact differ (Prod.mk.inj same).2
  refine (List.perm_ext_iff_of_nodup outNodup backNodup).mpr fun ⟨first, second⟩ => ?_
  simp only [pairsOut, pairsBack, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨point, inside, item, ⟨itemInside, holds⟩, rfl, rfl⟩
    exact ⟨item, itemInside, point, ⟨inside, (swap _ _).symm.trans holds⟩, rfl, rfl⟩
  · rintro ⟨item, itemInside, point, ⟨inside, holds⟩, rfl, rfl⟩
    exact ⟨point, inside, item, ⟨itemInside, (swap _ _).symm.trans holds⟩, rfl, rfl⟩

def listed {Δ : Ctx} : List Nat → Val Δ (.list .nat)
  | [] => ch% ([] : List ℕ)
  | item :: rest =>
      let head : Val Δ .nat := .literal .nat item
      let tail := listed rest
      ch% head :: tail

section Reading

theorem listed_reads {Δ : Ctx} (region : RePPL.Ch.Meaning.Safe.Region Δ) (items : List Nat) :
    ∃ reading, RePPL.Ch.Meaning.Reads (listed (Δ := Δ) items) region reading ∧
      ∀ point, RePPL.Ch.Meaning.FirstOrder.List.decode (reading point) = items := by
  induction items with
  | nil => exact ⟨_, RePPL.Ch.Meaning.Reads.listNil region, fun _ => RePPL.Ch.Meaning.FirstOrder.List.decode_encode _⟩
  | cons item rest tailFacts =>
      obtain ⟨tail, tailReads, tailValue⟩ := tailFacts
      refine ⟨_, RePPL.Ch.Meaning.Reads.listCons (RePPL.Ch.Meaning.Reads.literal .nat item region) tailReads,
        fun point => ?_⟩
      erw [RePPL.Ch.Meaning.Safe.List.decode_consValue, tailValue]
      rfl

theorem filter_foldr {element : Ty} (keep : (RePPL.Ch.Meaning.Space.Types.space element).Carrier → Bool)
    (step : (RePPL.Ch.Meaning.Space.Types.space element).Carrier →
      (RePPL.Ch.Meaning.Space.Types.space (.list element)).Carrier →
      (RePPL.Ch.Meaning.Space.Types.space (.list element)).Carrier)
    (start : (RePPL.Ch.Meaning.Space.Types.space (.list element)).Carrier)
    (starts : RePPL.Ch.Meaning.FirstOrder.List.decode start = [])
    (steps : ∀ item rest, RePPL.Ch.Meaning.FirstOrder.List.decode (step item rest) =
      if keep item then item :: RePPL.Ch.Meaning.FirstOrder.List.decode rest
      else RePPL.Ch.Meaning.FirstOrder.List.decode rest) :
    ∀ items : List (RePPL.Ch.Meaning.Space.Types.space element).Carrier,
      RePPL.Ch.Meaning.FirstOrder.List.decode (items.foldr step start) = items.filter keep
  | [] => starts
  | item :: rest => by
      rw [List.foldr_cons, steps, filter_foldr keep step start starts steps rest, List.filter_cons]

theorem listed_safe {Δ : Ctx} (items : List Nat) : Meaning.Safe (listed (Δ := Δ) items) Probability.Measure.Set.univ :=
  (listed_reads Probability.Measure.Set.univ items).elim fun _ facts => facts.1.safe

theorem listed_meaning {Δ : Ctx} (items : List Nat) (safe : Meaning.Safe (listed (Δ := Δ) items) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning (listed items) safe input) = items := by
  obtain ⟨reading, reads, value⟩ := listed_reads (Δ := Δ) Probability.Measure.Set.univ items
  rw [meaning_reads reads safe]
  exact value _

end Reading

def uniform {Δ : Ctx} : Nat → Val Δ (.list (.real .nonneg))
  | 0 => ch% ([] : List ℝ≥0)
  | count + 1 =>
      let tail := uniform count
      ch% (1 : ℝ≥0) :: tail

theorem uniform_reads {Δ : Ctx} (region : RePPL.Ch.Meaning.Safe.Region Δ) (count : Nat) :
    ∃ reading, RePPL.Ch.Meaning.Reads (uniform (Δ := Δ) count) region reading ∧
      ∀ point, RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg) (reading point) =
        List.replicate count NNReal.one := by
  induction count with
  | zero => exact ⟨_, RePPL.Ch.Meaning.Reads.listNil region, fun _ => RePPL.Ch.Meaning.FirstOrder.List.decode_encode _⟩
  | succ count tailFacts =>
      obtain ⟨tail, tailReads, tailValue⟩ := tailFacts
      refine ⟨_, RePPL.Ch.Meaning.Reads.listCons (RePPL.Ch.Meaning.Reads.literal _ _ region) tailReads, fun point => ?_⟩
      erw [RePPL.Ch.Meaning.Safe.List.decode_consValue, tailValue]
      exact congrArg (· :: _) (point_one _ rfl)

theorem uniform_safe {Δ : Ctx} (count : Nat) : Meaning.Safe (uniform (Δ := Δ) count) Probability.Measure.Set.univ :=
  (uniform_reads Probability.Measure.Set.univ count).elim fun _ facts => facts.1.safe

theorem uniform_meaning {Δ : Ctx} (count : Nat) (safe : Meaning.Safe (uniform (Δ := Δ) count) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment Δ).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning (uniform count) safe input) =
      List.replicate count NNReal.one := by
  obtain ⟨reading, reads, value⟩ := uniform_reads (Δ := Δ) Probability.Measure.Set.univ count
  rw [meaning_reads reads safe]
  exact value _

theorem uniform_positive (count : Nat) (nonzero : 0 < count) :
    total (List.replicate count NNReal.one) ≠ NNReal.zero := by
  obtain ⟨smaller, rfl⟩ : ∃ smaller, count = smaller + 1 := ⟨count - 1, by omega⟩
  exact fun zero => NNReal.one_ne_zero (NNReal.add_eq_zero_iff.mp zero).1

def mapWeights {context : Ctx} {τ : Ty} (weight : Val (τ :: context) (.real .nonneg))
    (list : Val context (.list τ)) : Val context Weights :=
  let atItem : Val (Weights :: τ :: context) (.real .nonneg) := weight.weaken Weights
  ch% foldr (fun (item : τ) => fun (rest : List ℝ≥0) => atItem :: rest) [] list

theorem mapWeights_safe {context : Ctx} {τ : Ty} {weight : Val (τ :: context) (.real .nonneg)}
    {list : Val context (.list τ)} (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ)
    (listSafe : Meaning.Safe list Probability.Measure.Set.univ) : Meaning.Safe (mapWeights weight list) Probability.Measure.Set.univ := by
  have listReads := RePPL.Ch.Meaning.Reads.of_safe list listSafe
  refine safe_of_reads ?_
  apply Exists.intro
  unfold mapWeights
  reads
  exact RePPL.Ch.Meaning.Reads.rename_of_safe weight weightSafe _ _

theorem mapWeights_meaning {context : Ctx} {τ : Ty} {weight : Val (τ :: context) (.real .nonneg)}
    {list : Val context (.list τ)} (weightSafe : Meaning.Safe weight Probability.Measure.Set.univ)
    (listSafe : Meaning.Safe list Probability.Measure.Set.univ) (safe : Meaning.Safe (mapWeights weight list) Probability.Measure.Set.univ)
    (input : (RePPL.Ch.Meaning.Space.Types.environment context).Carrier) :
    RePPL.Ch.Meaning.FirstOrder.List.decode (element := .real .nonneg)
        (RePPL.Ch.Meaning.Safe.Meaning.meaning (mapWeights weight list) safe input) =
      (RePPL.Ch.Meaning.FirstOrder.List.decode (RePPL.Ch.Meaning.Safe.Meaning.meaning list listSafe input)).map
        fun item => RePPL.Ch.Meaning.Safe.Meaning.meaning weight weightSafe (item, input) := by
  have listReads := RePPL.Ch.Meaning.Reads.of_safe list listSafe
  rw [meaning_reads ?reads safe]
  case reads =>
    unfold mapWeights
    reads
    exact RePPL.Ch.Meaning.Reads.rename_of_safe weight weightSafe _ _
  erw [RePPL.Ch.Meaning.Safe.List.foldValue_comp_apply, RePPL.Ch.Meaning.Safe.Meaning.meaningOn_eq_meaning list listSafe]
  refine decode_foldr_map (element := .real .nonneg) _ _ _ ?starts ?steps _
  case starts => exact RePPL.Ch.Meaning.FirstOrder.List.decode_encode _
  case steps =>
    intro item rest
    read_point
    erw [RePPL.Ch.Meaning.Safe.Meaning.renameEnvironment_weaken]

end RePPL.Inference.MCMC.Auxiliary.Ball
