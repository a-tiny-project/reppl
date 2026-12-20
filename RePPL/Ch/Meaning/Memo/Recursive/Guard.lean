module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.RecursiveRead
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Values

@[expose] public section

set_option autoImplicit false

/-!
# Rank comparisons and substitution at a key

`keyAt` and `rankAt` evaluate a closed rank phrase at an expression. `rankEqual`,
`rankBelow`, and `rankGuard` compare two rank values by the rank type's
lexicographic order (`rankEqual_apply`, `rankBelow_apply`, `rankGuard_apply`),
read on their raw carriers through `rankValue`.
-/

namespace RePPL.Ch.Meaning.Memo.Recursive

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

/-- A point as the one variable of a closed rank. -/
def keyAt {context : Ctx} {key : Ty} (point : Val context key) : Substitution [key] context
  | _, .head => point

theorem keyAt_head {context : Ctx} {key : Ty} (point : Val context key) : keyAt point .head = point :=
  rfl

/-- A closed rank evaluated at a point. -/
def rankAt {context : Ctx} {key rankTy : Ty} (rank : Val [key] rankTy) (point : Val context key) :
    Val context rankTy :=
  rank.subst (keyAt point)

/-- One of two values, by whether two ranks are equal. -/
def rankEqual {context : Ctx} {σ : Ty} : {ty : Ty} → RankType ty → Val context ty → Val context ty →
    Val context σ → Val context σ → Val context σ
  | _, .nat, first, second, yes, no => ch% if first == second then yes else no
  | _, .product left right, first, second, yes, no =>
      ch% rankEqual left first.1 second.1
        (rankEqual right first.2 second.2 yes no) no

/-- One of two values, by whether one rank is below another. -/
def rankBelow {context : Ctx} {σ : Ty} : {ty : Ty} → RankType ty → Val context ty → Val context ty →
    Val context σ → Val context σ → Val context σ
  | _, .nat, first, second, yes, no => ch% if first < second then yes else no
  | _, .product left right, first, second, yes, no =>
      ch% rankBelow left first.1 second.1 yes
        (rankEqual left first.1 second.1
          (rankBelow right first.2 second.2 yes no) no)

/-- Whether one rank is below another, each rank evaluated once: the ranks
are the arguments of the comparison, which reads them as variables. -/
def rankGuard {context : Ctx} {ty : Ty} (order : RankType ty) (first second : Val context ty) :
    Val context (.sum .unit .unit) :=
  let compare : Val context (.arrow ty (.arrow ty (.sum .unit .unit))) :=
    ch% fun a b => rankBelow order a b (inl ()) (inr ())
  ch% compare first second

/-- A rank on its raw carrier. -/
def rankValue : {ty : Ty} → RankType ty → (Space.Types.space ty).Carrier → ty.denote Carrier.Base.base
  | _, .nat, value => value
  | _, .product left right, value => (rankValue left value.1, rankValue right value.2)

theorem rankValue_injective : {ty : Ty} → (order : RankType ty) →
    Function.Injective (rankValue order)
  | _, .nat, _, _, same => same
  | _, .product left right, first, second, same => by
      have firsts := rankValue_injective left (congrArg Prod.fst same)
      have seconds := rankValue_injective right (congrArg Prod.snd same)
      exact Prod.ext firsts seconds

variable {context : Ctx} {σ : Ty}

theorem keyAt_safe {key : Ty} {point : Val context key} (pointSafe : Safe point Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var [key] ty), Safe (keyAt point boundVar) Measure.Set.univ
  | _, .head => (keyAt_head point).symm ▸ pointSafe

theorem rankAt_safe {key rankTy : Ty} (rank : Val [key] rankTy) (rankSafe : Safe rank Measure.Set.univ)
    {point : Val context key} (pointSafe : Safe point Measure.Set.univ) :
    Safe (rankAt rank point) Measure.Set.univ :=
  Safe.subst rank _ (keyAt_safe pointSafe) rankSafe

theorem rankAt_apply {key rankTy : Ty} (rank : Val [key] rankTy) (rankSafe : Safe rank Measure.Set.univ)
    {point : Val context key} (pointSafe : Safe point Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (rankAt rank point) (rankAt_safe rank rankSafe pointSafe) input =
      Safe.Meaning.meaning rank rankSafe (Safe.Meaning.meaning point pointSafe input, ()) :=
  Safe.Meaning.subst_at rank rankSafe _ (keyAt_safe pointSafe) _ input _ fun
    | .head => by
      rw [Safe.Meaning.meaning_congr (keyAt_safe pointSafe .head) pointSafe (keyAt_head point)]
      rfl

theorem rankEqual_safe : {ty : Ty} → (order : RankType ty) → {first second : Val context ty} →
    {yes no : Val context σ} → Safe first Measure.Set.univ → Safe second Measure.Set.univ →
    Safe yes Measure.Set.univ → Safe no Measure.Set.univ →
    Safe (rankEqual order first second yes no) Measure.Set.univ
  | _, .nat, _, _, _, _, firstSafe, secondSafe, yesSafe, noSafe =>
      Safe.iteOn (Safe.binary _ firstSafe secondSafe) (Safe.safe_restrict _ (fun _ _ => trivial) yesSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) noSafe)
  | _, .product left right, _, _, _, _, firstSafe, secondSafe, yesSafe, noSafe =>
      rankEqual_safe left (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe)
        (rankEqual_safe right (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe) yesSafe noSafe)
        noSafe

theorem rankBelow_safe : {ty : Ty} → (order : RankType ty) → {first second : Val context ty} →
    {yes no : Val context σ} → Safe first Measure.Set.univ → Safe second Measure.Set.univ →
    Safe yes Measure.Set.univ → Safe no Measure.Set.univ →
    Safe (rankBelow order first second yes no) Measure.Set.univ
  | _, .nat, _, _, _, _, firstSafe, secondSafe, yesSafe, noSafe =>
      Safe.iteOn (Safe.binary _ firstSafe secondSafe) (Safe.safe_restrict _ (fun _ _ => trivial) yesSafe)
        (Safe.safe_restrict _ (fun _ _ => trivial) noSafe)
  | _, .product left right, _, _, _, _, firstSafe, secondSafe, yesSafe, noSafe =>
      rankBelow_safe left (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe) yesSafe
        (rankEqual_safe left (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe)
          (rankBelow_safe right (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe) yesSafe noSafe)
          noSafe)

open Classical in
theorem rankEqual_apply : {ty : Ty} → (order : RankType ty) → (first second : Val context ty) →
    (yes no : Val context σ) → (firstSafe : Safe first Measure.Set.univ) →
    (secondSafe : Safe second Measure.Set.univ) → (yesSafe : Safe yes Measure.Set.univ) →
    (noSafe : Safe no Measure.Set.univ) → (input : (Space.Types.environment context).Carrier) →
    Safe.Meaning.meaning (rankEqual order first second yes no)
        (rankEqual_safe order firstSafe secondSafe yesSafe noSafe) input =
      if Safe.Meaning.meaning first firstSafe input = Safe.Meaning.meaning second secondSafe input
      then Safe.Meaning.meaning yes yesSafe input else Safe.Meaning.meaning no noSafe input
  | _, .nat, first, second, yes, no, firstSafe, secondSafe, yesSafe, noSafe, input => by
      refine (Safe.Values.ite_apply (.binary .natEq first second) yes no
        (rankEqual_safe .nat firstSafe secondSafe yesSafe noSafe) (Safe.binary _ firstSafe secondSafe)
        yesSafe noSafe input).trans ?_
      rw [Safe.Values.binary_apply _ _ _ _ firstSafe secondSafe]
      show cond (Nat.beq _ _) _ _ = _
      by_cases same : Safe.Meaning.meaning first firstSafe input = Safe.Meaning.meaning second secondSafe input
      · rw [ite_eq_left same, show Nat.beq _ _ = true from Nat.beq_eq_true_eq _ _ ▸ same]
        rfl
      · rw [ite_eq_right same, show Nat.beq _ _ = false from Bool.eq_false_iff.mpr fun equal =>
          same (Nat.eq_of_beq_eq_true equal)]
        rfl
  | _, .product left right, first, second, yes, no, firstSafe, secondSafe, yesSafe, noSafe, input => by
      show Safe.Meaning.meaning (rankEqual left (.projectFirst first) (.projectFirst second)
        (rankEqual right (.projectSecond first) (.projectSecond second) yes no) no) _ input = _
      rw [rankEqual_apply left _ _ _ _ (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe)
          (rankEqual_safe right (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe) yesSafe noSafe)
          noSafe input,
        rankEqual_apply right _ _ _ _ (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe)
          yesSafe noSafe input]
      rw [Safe.Rules.projectFirst_apply _ _ firstSafe, Safe.Rules.projectFirst_apply _ _ secondSafe,
        Safe.Rules.projectSecond_apply _ _ firstSafe, Safe.Rules.projectSecond_apply _ _ secondSafe]
      by_cases ones : (Safe.Meaning.meaning first firstSafe input).1 = (Safe.Meaning.meaning second secondSafe input).1
      · by_cases twos : (Safe.Meaning.meaning first firstSafe input).2 = (Safe.Meaning.meaning second secondSafe input).2
        · rw [ite_eq_left ones, ite_eq_left twos, ite_eq_left (Prod.ext ones twos)]
        · rw [ite_eq_left ones, ite_eq_right twos, ite_eq_right fun same => twos (congrArg Prod.snd same)]
      · rw [ite_eq_right ones, ite_eq_right fun same => ones (congrArg Prod.fst same)]

open Classical in
theorem rankBelow_apply : {ty : Ty} → (order : RankType ty) → (first second : Val context ty) →
    (yes no : Val context σ) → (firstSafe : Safe first Measure.Set.univ) →
    (secondSafe : Safe second Measure.Set.univ) → (yesSafe : Safe yes Measure.Set.univ) →
    (noSafe : Safe no Measure.Set.univ) → (input : (Space.Types.environment context).Carrier) →
    Safe.Meaning.meaning (rankBelow order first second yes no)
        (rankBelow_safe order firstSafe secondSafe yesSafe noSafe) input =
      if (order.order Carrier.Base.base).lt (rankValue order (Safe.Meaning.meaning first firstSafe input))
          (rankValue order (Safe.Meaning.meaning second secondSafe input))
      then Safe.Meaning.meaning yes yesSafe input else Safe.Meaning.meaning no noSafe input
  | _, .nat, first, second, yes, no, firstSafe, secondSafe, yesSafe, noSafe, input => by
      refine (Safe.Values.ite_apply (.binary .natLt first second) yes no
        (rankBelow_safe .nat firstSafe secondSafe yesSafe noSafe) (Safe.binary _ firstSafe secondSafe)
        yesSafe noSafe input).trans ?_
      rw [Safe.Values.binary_apply _ _ _ _ firstSafe secondSafe, RankType.order_lt]
      show cond (Nat.blt (Safe.Meaning.meaning first firstSafe input)
          (Safe.Meaning.meaning second secondSafe input)) _ _ =
        if Nat.lt (Safe.Meaning.meaning first firstSafe input)
          (Safe.Meaning.meaning second secondSafe input) then _ else _
      by_cases below : Nat.lt (Safe.Meaning.meaning first firstSafe input)
          (Safe.Meaning.meaning second secondSafe input)
      · rw [ite_eq_left below, show Nat.blt _ _ = true from Nat.blt_eq.mpr below]
        rfl
      · rw [ite_eq_right below, show Nat.blt _ _ = false from Bool.eq_false_iff.mpr fun less =>
          below (Nat.blt_eq.mp less)]
        rfl
  | _, .product left right, first, second, yes, no, firstSafe, secondSafe, yesSafe, noSafe, input => by
      show Safe.Meaning.meaning (rankBelow left (.projectFirst first) (.projectFirst second) yes
        (rankEqual left (.projectFirst first) (.projectFirst second)
          (rankBelow right (.projectSecond first) (.projectSecond second) yes no) no)) _ input = _
      rw [rankBelow_apply left _ _ _ _ (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe) yesSafe
          (rankEqual_safe left (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe)
            (rankBelow_safe right (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe) yesSafe noSafe)
            noSafe) input,
        rankEqual_apply left _ _ _ _ (Safe.projectFirst firstSafe) (Safe.projectFirst secondSafe)
          (rankBelow_safe right (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe) yesSafe noSafe)
          noSafe input,
        rankBelow_apply right _ _ _ _ (Safe.projectSecond firstSafe) (Safe.projectSecond secondSafe)
          yesSafe noSafe input]
      rw [Safe.Rules.projectFirst_apply _ _ firstSafe, Safe.Rules.projectFirst_apply _ _ secondSafe,
        Safe.Rules.projectSecond_apply _ _ firstSafe, Safe.Rules.projectSecond_apply _ _ secondSafe]
      generalize Safe.Meaning.meaning first firstSafe input = a
      generalize Safe.Meaning.meaning second secondSafe input = b
      have unfold : ((left.product right).order Carrier.Base.base).lt (rankValue (.product left right) a)
          (rankValue (.product left right) b) ↔
          (left.order Carrier.Base.base).lt (rankValue left a.1) (rankValue left b.1) ∨
            (a.1 = b.1 ∧ (right.order Carrier.Base.base).lt (rankValue right a.2) (rankValue right b.2)) := by
        simp only [RankType.order_lt, RankType.lt, rankValue]
        exact ⟨fun holds => holds.elim Or.inl fun ⟨same, less⟩ => Or.inr ⟨rankValue_injective left same, less⟩,
          fun holds => holds.elim Or.inl fun ⟨same, less⟩ => Or.inr ⟨congrArg _ same, less⟩⟩
      by_cases lower : (left.order Carrier.Base.base).lt (rankValue left a.1) (rankValue left b.1)
      · rw [ite_eq_left lower, ite_eq_left (unfold.mpr (Or.inl lower))]
      · rw [ite_eq_right lower]
        by_cases ones : a.1 = b.1
        · rw [ite_eq_left ones]
          by_cases upper : (right.order Carrier.Base.base).lt (rankValue right a.2) (rankValue right b.2)
          · rw [ite_eq_left upper, ite_eq_left (unfold.mpr (Or.inr ⟨ones, upper⟩))]
          · rw [ite_eq_right upper, ite_eq_right fun holds => (unfold.mp holds).elim lower fun ⟨_, less⟩ => upper less]
        · rw [ite_eq_right ones, ite_eq_right fun holds => (unfold.mp holds).elim lower fun ⟨same, _⟩ => ones same]

theorem rankGuard_safe {ty : Ty} (order : RankType ty) {first second : Val context ty}
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe (rankGuard order first second) Measure.Set.univ :=
  Safe.app (Safe.app (Safe.lamOn (Safe.lamOn (Safe.safe_restrict _ (fun _ _ => trivial)
    (rankBelow_safe order (Safe.var _) (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit)))))
    firstSafe) secondSafe

open Classical in
/-- A rank guard chooses by the rank order of its two ranks' meanings. -/
theorem rankGuard_apply {ty : Ty} (order : RankType ty) (first second : Val context ty)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (rankGuard order first second) (rankGuard_safe order firstSafe secondSafe) input =
      if (order.order Carrier.Base.base).lt (rankValue order (Safe.Meaning.meaning first firstSafe input))
          (rankValue order (Safe.Meaning.meaning second secondSafe input))
      then Sum.inl () else Sum.inr () := by
  have bodySafe : Safe (rankBelow (σ := .sum .unit .unit) order
      (.var (.tail .head) : Val (ty :: ty :: context) ty) (.var .head) (.inl .unit) (.inr .unit))
      Measure.Set.univ :=
    rankBelow_safe order (Safe.var _) (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit)
  have innerSafe : Safe (Phrase.lam (rankBelow (σ := .sum .unit .unit) order
      (.var (.tail .head) : Val (ty :: ty :: context) ty) (.var .head) (.inl .unit) (.inr .unit)))
      Measure.Set.univ := Safe.lamOn (Safe.safe_restrict _ (fun _ _ => trivial) bodySafe)
  have outerSafe := Safe.lamOn (region := Measure.Set.univ) (Safe.safe_restrict _ (fun _ _ => trivial) innerSafe)
  refine (Safe.Values.app_apply _ second (rankGuard_safe order firstSafe secondSafe)
    (Safe.app outerSafe firstSafe) secondSafe input).trans ?_
  rw [Safe.Values.app_apply _ _ (Safe.app outerSafe firstSafe) outerSafe firstSafe,
    Safe.Values.lam_apply _ outerSafe innerSafe, Safe.Values.lam_apply _ innerSafe bodySafe,
    rankBelow_apply order _ _ _ _ (Safe.var _) (Safe.var _) (Safe.inl Safe.unit) (Safe.inr Safe.unit),
    Safe.Values.var_apply, Safe.Values.var_apply, Safe.Rules.inl_apply _ _ Safe.unit,
    Safe.Rules.inr_apply _ _ Safe.unit]
  rfl

end RePPL.Ch.Meaning.Memo.Recursive
