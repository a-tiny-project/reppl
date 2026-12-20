module
import RePPL.Ch.Surface.Notation
public import RePPL.Ch.Syntax.Binding.Call
import RePPL.Ch.Syntax.EvalSimp
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Meaning.Safe.Reading

public import RePPL.Inference.Marginal.Frame.Extend
public import RePPL.Inference.Marginal.Distributions.Categorical

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Distributions.Categorical.Chain

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Inference.Marginal.Frame.Extend (Chain)
open RePPL.Inference.Marginal.Distributions.Categorical (choice choiceMove choiceWeight Table choice_absorbs
  choiceMove_safe choiceWeight_safe)
open RePPL.Distributions.Categorical.Runtime.Code (pick Weights)
open RePPL.Inference.Marginal.Distributions.Categorical.Law (readsOf readOf movedOf range_getD
  readsOf_total_ne_zero)
open RePPL.Distributions.Categorical.Runtime.Code (total)
open RePPL.Distributions.Categorical.Runtime.Law (realLt_of_lt realLt_of_not_lt)
open Probability.Real (NNReal ENNReal)
open Probability.Real.Construction

abbrev Rows : Ty := .arrow .nat Table

abbrev Step : Ty := .product Weights Rows

theorem call₁_eq {context : Ctx} {a ty : Ty} (callee : Val [a] ty)
    (calleeSafe : Safe callee Measure.Set.univ) (substitution : Substitution [a] context)
    (images : ∀ {ty : Ty} (boundVar : Var [a] ty), Safe (substitution boundVar) Measure.Set.univ)
    (callSafe : Safe (callee.subst substitution) Measure.Set.univ)
    (input : (environment context).Carrier) {first : (space a).Carrier}
    (readsFirst : Safe.Meaning.meaning (substitution .head) (images .head) input = first) :
    Safe.Meaning.meaning (callee.subst substitution) callSafe input =
      Safe.Meaning.meaning callee calleeSafe (first, ()) :=
  Safe.Meaning.subst_at callee calleeSafe substitution images callSafe input _ fun boundVar => by
    cases boundVar with
    | head => exact readsFirst
    | tail rest => exact nomatch rest

theorem call₂_eq {context : Ctx} {a b ty : Ty} (callee : Val [a, b] ty)
    (calleeSafe : Safe callee Measure.Set.univ) (substitution : Substitution [a, b] context)
    (images : ∀ {ty : Ty} (boundVar : Var [a, b] ty), Safe (substitution boundVar) Measure.Set.univ)
    (callSafe : Safe (callee.subst substitution) Measure.Set.univ)
    (input : (environment context).Carrier) {first : (space a).Carrier} {second : (space b).Carrier}
    (readsFirst : Safe.Meaning.meaning (substitution .head) (images .head) input = first)
    (readsSecond :
      Safe.Meaning.meaning (substitution (.tail .head)) (images (.tail .head)) input = second) :
    Safe.Meaning.meaning (callee.subst substitution) callSafe input =
      Safe.Meaning.meaning callee calleeSafe (first, second, ()) :=
  Safe.Meaning.subst_at callee calleeSafe substitution images callSafe input _ fun boundVar => by
    cases boundVar with
    | head => exact readsFirst
    | tail rest =>
      cases rest with
      | head => exact readsSecond
      | tail rest => exact nomatch rest

theorem call₃_eq {context : Ctx} {a b c ty : Ty} (callee : Val [a, b, c] ty)
    (calleeSafe : Safe callee Measure.Set.univ) (substitution : Substitution [a, b, c] context)
    (images : ∀ {ty : Ty} (boundVar : Var [a, b, c] ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (callSafe : Safe (callee.subst substitution) Measure.Set.univ)
    (input : (environment context).Carrier) {first : (space a).Carrier} {second : (space b).Carrier}
    {third : (space c).Carrier}
    (readsFirst : Safe.Meaning.meaning (substitution .head) (images .head) input = first)
    (readsSecond :
      Safe.Meaning.meaning (substitution (.tail .head)) (images (.tail .head)) input = second)
    (readsThird : Safe.Meaning.meaning (substitution (.tail (.tail .head)))
      (images (.tail (.tail .head))) input = third) :
    Safe.Meaning.meaning (callee.subst substitution) callSafe input =
      Safe.Meaning.meaning callee calleeSafe (first, second, third, ()) :=
  Safe.Meaning.subst_at callee calleeSafe substitution images callSafe input _ fun boundVar => by
    cases boundVar with
    | head => exact readsFirst
    | tail rest =>
      cases rest with
      | head => exact readsSecond
      | tail rest =>
        cases rest with
        | head => exact readsThird
        | tail rest => exact nomatch rest

local macro "expose_call" : tactic => `(tactic|
  try simp only [Substitution.comp, Substitution.lift, phrase_walk, Substitution.single,
    RePPL.Ch.Meaning.Safe.Reading.weaken_subst_single])

ch def ratio (part : ℝ≥0) (whole : ℝ≥0) ⊢ ℝ≥0 :=
  match toPositive? (toReal whole) with
  | inl _ => 0
  | inr total => toNNReal (toReal part / total)

ch def guardedRow (row : ℕ → ℝ≥0) (mass : ℝ≥0) ⊢ ℕ → ℝ≥0 :=
  fun (child : ℕ) => if 0 < toReal mass then row child else 1

ch def rowTable (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (parent : ℕ) ⊢ ℕ → ℝ≥0 :=
  guardedRow (θ.2 parent) (choiceWeight (θ.2 parent) θ.1)

ch def cell (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (child : ℕ) (parent : ℕ) ⊢ ℝ≥0 :=
  ratio ((rowTable θ parent) child) (choiceWeight (rowTable θ parent) θ.1)

ch def columnTable (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (child : ℕ) ⊢ ℕ → ℝ≥0 :=
  fun (parent : ℕ) => cell θ child parent

ch def evidence (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (weights : List ℝ≥0) (child : ℕ) ⊢ ℝ≥0 :=
  choiceWeight (columnTable θ child) weights

ch def evidenceTable (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (weights : List ℝ≥0) ⊢ ℕ → ℝ≥0 :=
  fun (child : ℕ) => evidence θ weights child

ch def stepWeights (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (parent : ℕ) ⊢ List ℝ≥0 :=
  choiceMove (rowTable θ parent) θ.1

ch def givenWeights (given : (List ℝ≥0 × (List ℝ≥0 × (ℕ → ℕ → ℝ≥0))) × ℕ) ⊢ List ℝ≥0 :=
  choiceMove (columnTable given.1.2 given.2) given.1.1

ch def rootWeights (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (weights : List ℝ≥0) ⊢ List ℝ≥0 :=
  choiceMove (evidenceTable θ weights) θ.1

@[reducible] ch def choiceStep (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (parent : ℕ) ⊢ Prob ℕ :=
  pick (stepWeights θ parent)

@[reducible] ch def choiceGiven
    (given : (List ℝ≥0 × (List ℝ≥0 × (ℕ → ℕ → ℝ≥0))) × ℕ) ⊢ Prob ℕ :=
  pick (givenWeights given)

@[reducible] ch def choiceExtend (θ : List ℝ≥0 × (ℕ → ℕ → ℝ≥0)) (weights : List ℝ≥0) ⊢
    List ℝ≥0 × (List ℝ≥0 × (List ℝ≥0 × (ℕ → ℕ → ℝ≥0))) :=
  (rootWeights θ weights, (weights, θ))

theorem ratio_safe : Safe ratio Measure.Set.univ := by safe

theorem guardedRow_safe : Safe guardedRow Measure.Set.univ := by safe

theorem rowTable_safe : Safe rowTable Measure.Set.univ := by safe

theorem cell_safe : Safe cell Measure.Set.univ := by safe

theorem columnTable_safe : Safe columnTable Measure.Set.univ := by safe

theorem evidence_safe : Safe evidence Measure.Set.univ := by safe

theorem evidenceTable_safe : Safe evidenceTable Measure.Set.univ := by safe

theorem stepWeights_safe : Safe stepWeights Measure.Set.univ := by safe

theorem givenWeights_safe : Safe givenWeights Measure.Set.univ := by safe

theorem rootWeights_safe : Safe rootWeights Measure.Set.univ := by safe

theorem choiceStep_safe : Safe choiceStep Measure.Set.univ :=
  choice.toDrawFamily.call_safe _ (by safe)

theorem choiceGiven_safe : Safe choiceGiven Measure.Set.univ :=
  choice.toDrawFamily.call_safe _ (by safe)

theorem choiceExtend_safe : Safe choiceExtend Measure.Set.univ := by safe

noncomputable def choiceChain : Chain choice.toDrawFamily Step .nat where
  rootStat := Weights
  condStat := .product Weights Step
  root := choice.toDrawFamily
  cond := ⟨choiceGiven, choiceGiven_safe⟩
  kernel := choiceStep
  extend := choiceExtend
  kernelSafe := choiceStep_safe
  extendSafe := choiceExtend_safe

noncomputable def weightOf (table : (space Table).Carrier) (weights : (space Weights).Carrier) :
    NNReal :=
  Safe.Meaning.meaning choiceWeight choiceWeight_safe (weights, table, ())

noncomputable def movedTo (table : (space Table).Carrier) (weights : (space Weights).Carrier) :
    (space Weights).Carrier :=
  Safe.Meaning.meaning choiceMove choiceMove_safe (weights, table, ())

noncomputable def guardOf (row : (space Table).Carrier) (mass : NNReal) : (space Table).Carrier :=
  Safe.Meaning.meaning guardedRow guardedRow_safe (mass, row, ())

noncomputable def ratioOf (part whole : NNReal) : NNReal :=
  Safe.Meaning.meaning ratio ratio_safe (whole, part, ())

noncomputable def rowOf (θ : (space Step).Carrier) (parent : (space .nat).Carrier) :
    (space Table).Carrier :=
  Safe.Meaning.meaning rowTable rowTable_safe (parent, θ, ())

noncomputable def columnOf (θ : (space Step).Carrier) (child : (space .nat).Carrier) :
    (space Table).Carrier :=
  Safe.Meaning.meaning columnTable columnTable_safe (child, θ, ())

noncomputable def evidenceOf (θ : (space Step).Carrier) (weights : (space Weights).Carrier) :
    (space Table).Carrier :=
  Safe.Meaning.meaning evidenceTable evidenceTable_safe (weights, θ, ())

theorem rowOf_eq (θ : (space Step).Carrier) (parent : (space .nat).Carrier) :
    rowOf θ parent = guardOf (θ.2 parent) (weightOf (θ.2 parent) θ.1) := by
  unfold rowOf rowTable
  refine call₂_eq guardedRow guardedRow_safe _ (by images_safe) _ _ ?mass (by read_meaning)
  expose_call
  exact call₂_eq choiceWeight choiceWeight_safe _ (by images_safe) _ _
    (by read_meaning) (by read_meaning)

theorem rowCall {context : Ctx} (substitution : Substitution [.nat, Step] context)
    (images : ∀ {ty : Ty} (boundVar : Var [.nat, Step] ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (callSafe : Safe (rowTable.subst substitution) Measure.Set.univ)
    (input : (environment context).Carrier) {parent : (space .nat).Carrier}
    {θ : (space Step).Carrier}
    (readsParent : Safe.Meaning.meaning (substitution .head) (images .head) input = parent)
    (readsStep : Safe.Meaning.meaning (substitution (.tail .head)) (images (.tail .head)) input = θ) :
    Safe.Meaning.meaning (rowTable.subst substitution) callSafe input = rowOf θ parent :=
  call₂_eq rowTable rowTable_safe substitution images callSafe input readsParent readsStep

theorem cell_eq (θ : (space Step).Carrier) (child parent : (space .nat).Carrier) :
    Safe.Meaning.meaning cell cell_safe (parent, child, θ, ()) =
      ratioOf (rowOf θ parent child) (weightOf (rowOf θ parent) θ.1) := by
  unfold cell
  refine call₂_eq ratio ratio_safe _ (by images_safe) _ _ ?whole ?part
  case whole =>
    expose_call
    refine call₂_eq choiceWeight choiceWeight_safe _ (by images_safe) _ _ (by read_meaning) ?table
    expose_call
    exact rowCall _ (by images_safe) _ _ (by read_meaning) (by read_meaning)
  case part =>
    expose_call
    refine (Safe.Values.app_apply _ _ _ (by safe) (by safe) _).trans ?_
    expose_call
    refine (congrArg (fun table : (space Table).Carrier => table _)
      (rowCall (parent := parent) (θ := θ) _ (by images_safe) _ _ (by read_meaning)
        (by read_meaning))).trans ?_
    read_meaning

theorem columnOf_apply (θ : (space Step).Carrier) (child parent : (space .nat).Carrier) :
    columnOf θ child parent = ratioOf (rowOf θ parent child) (weightOf (rowOf θ parent) θ.1) := by
  unfold columnOf columnTable
  refine (Safe.Values.lam_apply _ _ (by safe) _ _).trans ?_
  exact (call₃_eq cell cell_safe _ (by images_safe) _ _ (by read_meaning) (by read_meaning)
    (by read_meaning)).trans (cell_eq θ child parent)

theorem evidence_eq (θ : (space Step).Carrier) (weights : (space Weights).Carrier)
    (child : (space .nat).Carrier) :
    Safe.Meaning.meaning evidence evidence_safe (child, weights, θ, ()) =
      weightOf (columnOf θ child) weights := by
  unfold evidence
  refine call₂_eq choiceWeight choiceWeight_safe _ (by images_safe) _ _ (by read_meaning) ?table
  expose_call
  exact call₂_eq columnTable columnTable_safe _ (by images_safe) _ _ (by read_meaning)
    (by read_meaning)

theorem evidenceOf_apply (θ : (space Step).Carrier) (weights : (space Weights).Carrier)
    (child : (space .nat).Carrier) :
    evidenceOf θ weights child = weightOf (columnOf θ child) weights := by
  unfold evidenceOf evidenceTable
  refine (Safe.Values.lam_apply _ _ (by safe) _ _).trans ?_
  exact (call₃_eq evidence evidence_safe _ (by images_safe) _ _ (by read_meaning)
    (by read_meaning) (by read_meaning)).trans (evidence_eq θ weights child)

theorem stepWeights_eq (θ : (space Step).Carrier) (parent : (space .nat).Carrier) :
    Safe.Meaning.meaning stepWeights stepWeights_safe (parent, θ, ()) =
      movedTo (rowOf θ parent) θ.1 := by
  unfold stepWeights
  refine call₂_eq choiceMove choiceMove_safe _ (by images_safe) _ _ (by read_meaning) ?table
  expose_call
  exact rowCall _ (by images_safe) _ _ (by read_meaning) (by read_meaning)

theorem givenWeights_eq (weights : (space Weights).Carrier) (θ : (space Step).Carrier)
    (child : (space .nat).Carrier) :
    Safe.Meaning.meaning givenWeights givenWeights_safe (((weights, θ), child), ()) =
      movedTo (columnOf θ child) weights := by
  unfold givenWeights
  refine call₂_eq choiceMove choiceMove_safe _ (by images_safe) _ _ (by read_meaning) ?table
  expose_call
  exact call₂_eq columnTable columnTable_safe _ (by images_safe) _ _ (by read_meaning)
    (by read_meaning)

theorem rootWeights_eq (weights : (space Weights).Carrier) (θ : (space Step).Carrier) :
    Safe.Meaning.meaning rootWeights rootWeights_safe (weights, θ, ()) =
      movedTo (evidenceOf θ weights) θ.1 := by
  unfold rootWeights
  refine call₂_eq choiceMove choiceMove_safe _ (by images_safe) _ _ (by read_meaning) ?table
  expose_call
  exact call₂_eq evidenceTable evidenceTable_safe _ (by images_safe) _ _ (by read_meaning)
    (by read_meaning)

theorem guardOf_apply (row : (space Table).Carrier) (mass : NNReal)
    (child : (space .nat).Carrier) :
    guardOf row mass child =
      bif Carrier.Base.base.lt (Carrier.Base.base.rat 0) (NNReal.toReal mass) then row child
      else NNReal.one := by
  unfold guardOf guardedRow
  refine (Safe.Values.lam_apply _ _ (by safe) _ _).trans ?_
  refine (Safe.Values.ite_apply _ _ _ _ (by safe) (by safe) (by safe) _).trans ?_
  try simp (disch := safe) only [meaning_simps]
  try rfl

theorem guardOf_positive (row : (space Table).Carrier) {mass : NNReal}
    (nonzero : mass ≠ NNReal.zero) : guardOf row mass = row := by
  apply Hom.ext
  intro child
  have below : Carrier.Base.base.lt (Carrier.Base.base.rat 0) (NNReal.toReal mass) = true := by
    apply realLt_of_lt
    show Dedekind.lt (Dedekind.selection.ofRat 0) (NNReal.toReal mass)
    rw [Dedekind.ofRat_zero, ← NNReal.toReal_zero]
    exact (NNReal.zero_lt_iff_ne_zero _).mpr nonzero
  exact (guardOf_apply row mass child).trans (by simp only [below, Bool.cond_true])

theorem guardOf_zero (row : (space Table).Carrier) (child : (space .nat).Carrier) :
    guardOf row NNReal.zero child = NNReal.one := by
  have above : Carrier.Base.base.lt (Carrier.Base.base.rat 0) (NNReal.toReal NNReal.zero) =
      false := by
    apply realLt_of_not_lt
    show ¬Dedekind.lt (Dedekind.selection.ofRat 0) (NNReal.toReal NNReal.zero)
    rw [NNReal.toReal_zero, Dedekind.ofRat_zero]
    exact Dedekind.lt_irrefl _
  exact (guardOf_apply row NNReal.zero child).trans (by simp only [above, Bool.cond_false])

theorem ratio_eval (part whole : NNReal) (positive : NNReal.lt NNReal.zero whole) :
    ratio.eval Carrier.Base.base rfl (whole, part, ()) = NNReal.div part whole := by
  simp only [ratio, phrase_eval, UnaryOp.eval, BinaryOp.eval, Var.get]
  rw [show Carrier.Base.base.classify Domain.positive whole.val = .inr ⟨_, positive⟩ from
    RePPL.Ch.Carrier.Base.classify_of_holds positive]
  simp only [phrase_eval]
  apply Subtype.ext
  show NNReal.toReal (NNReal.ofReal (Dedekind.div part.val whole.val)) = (NNReal.div _ _).val
  rw [NNReal.ofReal_of_nonnegative (Dedekind.div_nonnegative part.property whole.property)]
  rfl

theorem ratioOf_eq (part : NNReal) {whole : NNReal} (nonzero : whole ≠ NNReal.zero) :
    ratioOf part whole = NNReal.div part whole := by
  have related : ratioOf part whole = ratio.eval Carrier.Base.base rfl (whole, part, ()) := by
    unfold ratioOf
    rw [Safe.Meaning.meaning_apply]
    exact Safe.Relation.meaningOn_related ratio rfl Measure.Set.univ ratio_safe
      ⟨(whole, part, ()), trivial⟩ _ ⟨rfl, rfl, trivial⟩
  exact related.trans (ratio_eval part whole ((NNReal.zero_lt_iff_ne_zero _).mpr nonzero))

theorem weightOf_eq (table : (space Table).Carrier) (weights : (space Weights).Carrier) :
    weightOf table weights =
      NNReal.div (total (movedOf (weightsOf weights) (fun position => table position)))
        (total (readsOf (weightsOf weights))) := by
  have related : weightOf table weights = _ :=
    meaning_related choiceWeight rfl choiceWeight_safe weights table
  rw [weight_eval] at related
  exact related

theorem movedOf_one (weights : List NNReal) :
    movedOf weights (fun _ => NNReal.one) = readsOf weights := by
  unfold movedOf readOf
  simp only [NNReal.mul_one]
  exact range_getD _ _

theorem weightOf_ones (table : (space Table).Carrier) (weights : (space Weights).Carrier)
    (ones : ∀ position, table position = NNReal.one) : weightOf table weights = NNReal.one := by
  have moved : movedOf (weightsOf weights) (fun position => table position) =
      readsOf (weightsOf weights) :=
    (congrArg (movedOf (weightsOf weights)) (funext ones)).trans (movedOf_one _)
  rw [weightOf_eq, moved]
  exact NNReal.div_self (readsOf_total_ne_zero _)

theorem normOf_ne_zero (θ : (space Step).Carrier) (parent : (space .nat).Carrier) :
    weightOf (rowOf θ parent) θ.1 ≠ NNReal.zero := by
  classical
  rw [rowOf_eq]
  by_cases zero : weightOf (θ.2 parent) θ.1 = NNReal.zero
  · rw [zero, weightOf_ones _ _ fun position => guardOf_zero _ position]
    exact NNReal.one_ne_zero
  · rw [guardOf_positive _ zero]
    exact zero

noncomputable def columns (θ : (space Step).Carrier) : Hom (space .nat) (space Table) :=
  Hom.comp (Safe.Meaning.meaning columnTable columnTable_safe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment [Step]) (θ, ())))

noncomputable def columnLikelihood (θ : (space Step).Carrier) :
    Hom (Space.product (space .nat) (space .nat)) SFinite.weightSpace :=
  Hom.comp choice.likelihoodJoint
    (Space.pair (Space.first _ _) (Hom.comp (columns θ) (Space.second _ _)))

theorem extendAt_eq (statistic : (space Weights).Carrier) (θ : (space Step).Carrier) :
    choiceChain.extendAt statistic θ =
      (movedTo (evidenceOf θ statistic) θ.1, (statistic, θ)) := by
  show Safe.Meaning.meaning choiceExtend choiceExtend_safe (statistic, θ, ()) = _
  refine (Safe.Rules.pair_apply _ _ _ (by safe) (by safe) _).trans ?_
  refine congr (congrArg Prod.mk ?root) (by read_meaning)
  exact (call₂_eq rootWeights rootWeights_safe _ (by images_safe) _ _ (by read_meaning)
    (by read_meaning)).trans (rootWeights_eq statistic θ)

theorem kernel_law (θ : (space Step).Carrier) (parent : (space .nat).Carrier) :
    choiceChain.kernelAt θ parent = choice.drawLaw (movedTo (rowOf θ parent) θ.1) := by
  rw [Chain.kernelAt_apply]
  show law choiceStep choiceStep_safe (parent, θ, ()) = _
  refine (choice.toDrawFamily.law_call _ (by images_safe) choiceStep_safe _).trans ?_
  refine congrArg (fun weights => choice.drawLaw weights) ?_
  expose_call
  exact (call₂_eq stepWeights stepWeights_safe _ (by images_safe) _ _ (by read_meaning)
    (by read_meaning)).trans (stepWeights_eq θ parent)

theorem kernel_reads (θ : (space Step).Carrier) :
    choiceChain.kernelAt θ = observeBy (choice.drawLaw θ.1) (columnLikelihood θ) := by
  apply Hom.ext
  intro parent
  refine (kernel_law θ parent).trans (Eq.trans ?_ (observeBy_apply _ _ parent).symm)
  have nonzero := normOf_ne_zero θ parent
  let density : Hom (space .nat) SFinite.weightSpace :=
    Hom.comp (columnLikelihood θ)
      (Space.pair (Hom.constant (space .nat) (space .nat) parent) (Hom.identity (space .nat)))
  have product : Hom.comp SFinite.weightMul (Space.pair density
        (Hom.constant _ _ (ENNReal.finite (weightOf (rowOf θ parent) θ.1)))) =
      choice.likelihoodAt (rowOf θ parent) := by
    apply Hom.ext
    intro child
    show ENNReal.mul (choice.likelihoodAt (columnOf θ child) parent) (ENNReal.finite _) =
      choice.likelihoodAt (rowOf θ parent) child
    rw [choice_likelihoodAt, choice_likelihoodAt, columnOf_apply, ratioOf_eq _ nonzero,
      ENNReal.finite_mul_finite, NNReal.div_mul_cancel _ nonzero]
  have scaled : SFinite.scale _ (ENNReal.finite (weightOf (rowOf θ parent) θ.1),
        SFinite.weight density (choice.drawLaw θ.1)) =
      SFinite.scale _ (ENNReal.finite (weightOf (rowOf θ parent) θ.1),
        choice.drawLaw (movedTo (rowOf θ parent) θ.1)) :=
    (SFinite.weight_const _ _).symm.trans ((SFinite.weight_weight density _ _).trans
      ((congrArg (fun weight => SFinite.weight weight (choice.drawLaw θ.1)) product).trans
        (choice_absorbs θ.1 (rowOf θ parent))))
  have cancel := congrArg (fun law => SFinite.scale _
    (ENNReal.finite (NNReal.div NNReal.one (weightOf (rowOf θ parent) θ.1)), law)) scaled
  simp only [SFinite.scale_scale, ENNReal.finite_mul_finite, NNReal.div_mul_cancel _ nonzero]
    at cancel
  rw [show ENNReal.finite NNReal.one = ENNReal.one from rfl, SFinite.scale_one,
    SFinite.scale_one] at cancel
  exact cancel.symm

theorem root_reads (statistic : (space Weights).Carrier) (θ : (space Step).Carrier) :
    SFinite.weight (Hom.comp (choice.evidenceAt statistic) (columns θ)) (choice.drawLaw θ.1) =
      SFinite.scale _ (ENNReal.finite (weightOf (evidenceOf θ statistic) θ.1),
        choiceChain.root.drawLaw (choiceChain.extendAt statistic θ).1) := by
  have density : Hom.comp (choice.evidenceAt statistic) (columns θ) =
      choice.likelihoodAt (evidenceOf θ statistic) := by
    apply Hom.ext
    intro child
    show ENNReal.finite (weightOf (columnOf θ child) statistic) = _
    rw [choice_likelihoodAt, evidenceOf_apply]
  rw [density, extendAt_eq]
  exact choice_absorbs θ.1 (evidenceOf θ statistic)

theorem cond_reads (statistic : (space Weights).Carrier) (θ : (space Step).Carrier) :
    choiceChain.condAt (choiceChain.extendAt statistic θ).2 =
      Hom.comp (choice.posteriorAt statistic) (columns θ) := by
  rw [extendAt_eq]
  apply Hom.ext
  intro child
  show law choiceGiven choiceGiven_safe (((statistic, θ), child), ()) =
    choice.drawLaw (movedTo (columnOf θ child) statistic)
  refine (choice.toDrawFamily.law_call _ (by images_safe) choiceGiven_safe _).trans ?_
  refine congrArg (fun weights => choice.drawLaw weights) ?_
  expose_call
  exact (call₁_eq givenWeights givenWeights_safe _ (by images_safe) _ _ (by read_meaning)).trans
    (givenWeights_eq statistic θ child)

theorem choiceChain_flips : choiceChain.Flips := fun statistic parameter =>
  Chain.flips_of_absorbs choice choiceChain choice_absorbs statistic parameter
    (choice.drawLaw parameter.1) (columns parameter)
    (ENNReal.finite (weightOf (evidenceOf parameter statistic) parameter.1))
    (kernel_reads parameter) (root_reads statistic parameter) (cond_reads statistic parameter)

end RePPL.Inference.Marginal.Distributions.Categorical.Chain
