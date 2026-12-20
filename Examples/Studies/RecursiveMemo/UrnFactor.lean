module

public import Examples.Studies.RecursiveMemo.UrnStep
public import RePPL.Ch.Meaning.Fold.Laws
import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

@[expose] public section
set_option autoImplicit false
namespace Examples.Studies.RecursiveMemo.UrnCollapse
open RePPL Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types Ch.Meaning.Safe.Meaning
open Ch.Meaning.Rewrite Ch.Meaning.Safe.FirstOrder
open Ch.Carrier.Space Ch.Surface.Derived.ListLaw
open Probability Probability.QuasiBorel
open RePPL.Distributions.Functions.List (zipAlongFn zipAlongFn_eval)
open RePPL.Inference.Marginal.Distributions.Normal.Weight (itemWeight)

ch def observationContinuation (α : ℝ>0) (variance : ℝ>0)
    (observations : List ℝ) (values : List ℝ) ⊢ Measure (List ℝ) :=
  observe variance observations values

def factored : Code ModelCtx .sfin (.list (.real .all)) :=
  ch% do
    let values ← prior.rename priorScope
    observationContinuation

def valueRows : Val TailCtx (.list PairReal) :=
  ch% observations, means, labels ⊢ zipAlongFn (labels.map means) observations

def valueTail : Code TailCtx .sfin (.list (.real .all)) :=
  ch% variance, _, _, _ ⊢ do
    for seen in valueRows do
      score (itemWeight seen.2 seen.1 variance)
    return tailPath

theorem model_eq : model =
    .bind (meansDraw.rename priorScope)
      (.bind (seatingDraw.rename (Renaming.lift priorScope)) labelTail) := rfl

abbrev tailContext : FirstOrderContext TailCtx :=
  .cons (.list .nat) (.cons (.memo .nat (.real .all))
    (.cons (.list (.real .all)) (.cons (.real .positive) (.cons (.real .positive) .nil))))

theorem labelRows_safe : Safe labelRows Measure.Set.univ := Safe.of_pure rfl _
theorem valueRows_safe : Safe valueRows Measure.Set.univ := Safe.of_pure rfl _

theorem labelRows_eval (ρ : Env Carrier.Base.base TailCtx) :
    denoteDecode Carrier.Base.base PairLabel (labelRows.eval Carrier.Base.base rfl ρ) =
      (denoteDecode Carrier.Base.base .nat ρ.1).zip
        (denoteDecode Carrier.Base.base (.real .all) ρ.2.2.1) := by
  simpa only [labelRows, phrase_eval, Var.get] using
    (zipAlongFn_eval ρ rfl ρ.1 ρ.2.2.1)

theorem valueRows_eval (ρ : Env Carrier.Base.base TailCtx) :
    denoteDecode Carrier.Base.base PairReal (valueRows.eval Carrier.Base.base rfl ρ) =
      ((denoteDecode Carrier.Base.base .nat ρ.1).map ρ.2.1).zip
        (denoteDecode Carrier.Base.base (.real .all) ρ.2.2.1) := by
  have mapped := eval_mapValue Carrier.Base.base
    (show Pure (.var (.tail .head) : Val TailCtx MeanTy) from rfl)
    (show Pure (.var .head : Val TailCtx (.list .nat)) from rfl) ρ
  have zipped := zipAlongFn_eval ρ
    (show Pure (zipAlongFn (c := TailCtx) (α := .real .all) (β := .real .all)) from rfl)
    ((mapValue (.var (.tail .head) : Val TailCtx MeanTy) (.var .head)).eval
      Carrier.Base.base rfl ρ) ρ.2.2.1
  simp only [valueRows, phrase_eval, Var.get]
  refine zipped.trans ?_
  simp only [mapped, phrase_eval, Var.get, denoteDecode_encode]

theorem mappedRows_eval (ρ : Env Carrier.Base.base TailCtx) :
    denoteDecode Carrier.Base.base PairReal
        ((FirstOrder.Fold.map rowMap labelRows).eval Carrier.Base.base rfl ρ) =
      ((denoteDecode Carrier.Base.base .nat ρ.1).zip
        (denoteDecode Carrier.Base.base (.real .all) ρ.2.2.1)).map
          (fun seen => (ρ.2.1 seen.1, seen.2)) := by
  unfold FirstOrder.Fold.map
  rw [eval_foldValue Carrier.Base.base rfl rfl rfl]
  simp only [phrase_eval, rowMap, Var.get, Ty.share, eval_consValue,
    Phrase.weaken, phrase_walk, Renaming.weaken]
  rw [labelRows_eval]
  have nilEval := eval_nilValue Carrier.Base.base (context := TailCtx) (element := PairReal) rfl ρ
  rw [nilEval]
  generalize (denoteDecode Carrier.Base.base .nat ρ.1).zip
    (denoteDecode Carrier.Base.base (.real .all) ρ.2.2.1) = rows
  induction rows with
  | nil => exact denoteDecode_encode Carrier.Base.base PairReal []
  | cons seen rows induction =>
      simp only [List.foldr_cons, List.map_cons, denoteDecode_encode, induction]

theorem mappedRows_safe :
    Safe (FirstOrder.Fold.map rowMap labelRows) Measure.Set.univ :=
  Fold.Laws.Fold.map_safe rowMap_safe labelRows_safe

theorem rows_eval (ρ : Env Carrier.Base.base TailCtx) :
    valueRows.eval Carrier.Base.base rfl ρ =
      (FirstOrder.Fold.map rowMap labelRows).eval Carrier.Base.base rfl ρ := by
  have decoded : denoteDecode Carrier.Base.base PairReal
      (valueRows.eval Carrier.Base.base rfl ρ) =
      denoteDecode Carrier.Base.base PairReal
        ((FirstOrder.Fold.map rowMap labelRows).eval Carrier.Base.base rfl ρ) := by
    rw [valueRows_eval, mappedRows_eval, List.zip_map_left]
    rfl
  simpa only [denoteEncode_decode] using
    congrArg (denoteEncode Carrier.Base.base PairReal) decoded

theorem rows_meaning : meaning valueRows valueRows_safe =
    meaning (FirstOrder.Fold.map rowMap labelRows) mappedRows_safe := by
  apply Hom.ext
  intro input
  have left := toAtomic_meaning tailContext (.list (.product (.real .all) (.real .all)))
    valueRows rfl valueRows_safe input
  have right := toAtomic_meaning tailContext (.list (.product (.real .all) (.real .all)))
    (FirstOrder.Fold.map rowMap labelRows) rfl mappedRows_safe input
  have equal := left.trans ((rows_eval
    (FirstOrder.Values.toAtomicEnvironment tailContext input)).trans right.symm)
  simpa only [Space.Comparison.ofAtomic_toAtomic] using
    congrArg (Space.Comparison.ofAtomic (.list (.product (.real .all) (.real .all)))) equal

theorem start_safe : Safe start Measure.Set.univ := Safe.lift (Safe.ret Safe.unit)
theorem tailPath_safe : Safe tailPath Measure.Set.univ := Safe.of_pure rfl _
theorem valueFold_safe : Safe (.foldM start scoreStep valueRows) Measure.Set.univ :=
  Fold.Rule.Fold.foldM_safe start_safe scoreStep_safe valueRows_safe
theorem labelFold_safe : Safe (.foldM start labelStep labelRows) Measure.Set.univ :=
  Fold.Rule.Fold.foldM_safe start_safe labelStep_safe labelRows_safe

theorem folds_meaning : meaning (.foldM start scoreStep valueRows) valueFold_safe =
    meaning (.foldM start labelStep labelRows) labelFold_safe := by
  apply Hom.ext
  intro input
  refine (Fold.Laws.foldM_congr valueFold_safe
    (Fold.Rule.Fold.foldM_safe start_safe scoreStep_safe mappedRows_safe)
    start_safe scoreStep_safe valueRows_safe start_safe scoreStep_safe mappedRows_safe
    input rfl (fun _ => rfl) (congrFun (congrArg Hom.toFun rows_meaning) input)).trans ?_
  refine (Fold.Laws.foldM_map start scoreStep rowMap labelRows start_safe scoreStep_safe
    rowMap_safe labelRows_safe input).trans ?_
  exact Fold.Laws.foldM_congr _ labelFold_safe start_safe mappedScore_safe labelRows_safe
    start_safe labelStep_safe labelRows_safe input rfl
    (fun point => congrFun (congrArg Hom.toFun mappedScore_meaning) point) rfl

theorem valueTail_safe : Safe valueTail Measure.Set.univ :=
  Safe.bind valueFold_safe (Safe.ret (Safe.rename tailPath _ tailPath_safe))
theorem labelTail_safe : Safe labelTail Measure.Set.univ :=
  Safe.bind labelFold_safe (Safe.ret (Safe.rename tailPath _ tailPath_safe))

theorem valueTail_refines : LawRefines valueTail labelTail :=
  bind_source_lawRefines (.ret (tailPath.weaken .unit))
    (LawRefines.of_meaning_eq valueFold_safe labelFold_safe folds_meaning.symm)

def continuationAfterMeans : Code (.list (.real .all) :: MeanTy :: ModelCtx) .sfin
    (.list (.real .all)) :=
  observationContinuation.rename (Renaming.lift (Renaming.weaken MeanTy))

def continuationAfterLabels : Code (.list (.real .all) :: TailCtx) .sfin
    (.list (.real .all)) :=
  continuationAfterMeans.rename (Renaming.lift (Renaming.weaken (.list .nat)))

theorem applied_eq :
    continuationAfterLabels.subst (Substitution.single tailPath) = valueTail := by
  unfold continuationAfterLabels continuationAfterMeans observationContinuation observe
    valueTail valueRows
  simp only [phrase_walk, Phrase.rename_comp, Phrase.subst_rename]
  rfl

theorem expanded_factored : LawRefines factored
    (.bind (meansDraw.rename priorScope)
      (.bind (seatingDraw.rename (Renaming.lift priorScope)) valueTail)) := by
  unfold factored prior
  simp only [phrase_walk]
  refine (bind_assoc_lawRefines _ _ observationContinuation).trans ?_
  apply bind_congr_lawRefines
  refine (bind_assoc_lawRefines _ _ continuationAfterMeans).trans ?_
  apply bind_congr_lawRefines
  exact (ret_bind_lawRefines (LawRefines.refl tailPath) continuationAfterLabels).trans
    (LawRefines.of_eq applied_eq)

theorem model_refines : LawRefines factored model :=
  expanded_factored.trans
    (bind_congr_lawRefines (meansDraw.rename priorScope)
      (bind_congr_lawRefines (seatingDraw.rename (Renaming.lift priorScope)) valueTail_refines))

theorem observationContinuation_safe : Safe observationContinuation Measure.Set.univ := by
  unfold observationContinuation observe
  safe

theorem factored_safe : Safe factored Measure.Set.univ :=
  Safe.bind (Safe.rename prior priorScope prior_safe) observationContinuation_safe

theorem factored_refines : LawRefines model factored :=
  LawRefines.of_meaning_eq collapsed.sourceSafe factored_safe
    (model_refines.meaning factored_safe).choose_spec.symm

end Examples.Studies.RecursiveMemo.UrnCollapse
