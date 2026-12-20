module

public import RePPL.Ch.Meaning.Fold.Score
public import RePPL.Ch.Meaning.Fold.Laws
public import RePPL.Ch.Meaning.Safe.Values
import RePPL.Ch.Meaning.Safe.Tactic
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-!
# Folds whose steps score and then return, on global meanings

`Recorder` and `ScoreThenReturn` read through their global meanings.
`Recorder.Ready` and `ScoreThenReturn.Ready` ask each constituent to
be safe everywhere, and `ScoreThenReturn.foldM_separate` proves that a
fold of such steps means its trace fold followed by one score of the record's
product weight. The proof is `interpret_foldM_separate`'s, with every part's
safety its own argument.
-/

namespace RePPL.Ch.HigherOrder

open Probability Probability.QuasiBorel

namespace Recorder

open Meaning.Fold.Score.Recorder (chooseImages updateImages traceInitial)

variable {context : Syntax.Core.Ctx} {element state choice : Syntax.Type.Ty}
  (r : Meaning.Fold.Score.Recorder context element state choice)

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.chooseImages_safe :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (element :: state :: context) ty),
      Meaning.Safe
        (chooseImages (context := context) (element := element) (state := state) (choice := choice)
          boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.var _
  | _, .tail .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail (.tail _) => Meaning.Safe.var _

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.updateImages_safe :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (choice :: element :: state :: context) ty),
      Meaning.Safe
        (updateImages (context := context) (element := element) (state := state) (choice := choice)
          boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.var _
  | _, .tail .head => Meaning.Safe.var _
  | _, .tail (.tail .head) => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail (.tail (.tail _)) => Meaning.Safe.var _

/-- `choose`'s images read the state from the traced pair. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.chooseImages_agree
    (y : (Meaning.Space.Types.space element).Carrier)
    (traced : (Meaning.Space.Types.space (Meaning.Fold.Score.Traced element state choice)).Carrier)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (element :: state :: context) ty),
      Meaning.Safe.Meaning.meaning (chooseImages (choice := choice) boundVar)
          (Meaning.Fold.Score.Recorder.chooseImages_safe boundVar) (y, traced, input) =
        Meaning.Space.Types.lookup boundVar (y, traced.1, input)
  | _, .head => Meaning.Safe.Values.var_apply _ _ _
  | _, .tail .head =>
      (Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
        (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))
  | _, .tail (.tail _) => Meaning.Safe.Values.var_apply _ _ _

/-- `update`'s images read the state from the traced pair beneath the
choice. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.updateImages_agree
    (choiceValue : (Meaning.Space.Types.space choice).Carrier)
    (y : (Meaning.Space.Types.space element).Carrier)
    (traced : (Meaning.Space.Types.space (Meaning.Fold.Score.Traced element state choice)).Carrier)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (choice :: element :: state :: context) ty),
      Meaning.Safe.Meaning.meaning (updateImages boundVar)
          (Meaning.Fold.Score.Recorder.updateImages_safe boundVar) (choiceValue, y, traced, input) =
        Meaning.Space.Types.lookup boundVar (choiceValue, y, traced.1, input)
  | _, .head => Meaning.Safe.Values.var_apply _ _ _
  | _, .tail .head => Meaning.Safe.Values.var_apply _ _ _
  | _, .tail (.tail .head) =>
      (Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
        (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))
  | _, .tail (.tail (.tail _)) => Meaning.Safe.Values.var_apply _ _ _

/-- The parts a recorder reads, each safe everywhere. -/
structure _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.Ready : Prop where
  choose : Meaning.Safe r.choose Measure.Set.univ
  update : Meaning.Safe r.update Measure.Set.univ

variable {r}

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.Ready.traceRecord
    (ready : Meaning.Fold.Score.Recorder.Ready r) : Meaning.Safe r.traceRecord Measure.Set.univ :=
  Meaning.Safe.pair
    (Meaning.Safe.subst _ _ Meaning.Fold.Score.Recorder.updateImages_safe ready.update)
    (Meaning.Safe.listCons
      (Meaning.Safe.pair (Meaning.Safe.var _)
        (Meaning.Safe.pair (Meaning.Safe.projectFirst (Meaning.Safe.var _)) (Meaning.Safe.var _)))
      (Meaning.Safe.projectSecond (Meaning.Safe.var _)))

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.Ready.traceStep
    (ready : Meaning.Fold.Score.Recorder.Ready r) : Meaning.Safe r.traceStep Measure.Set.univ :=
  Meaning.Safe.bind
    (Meaning.Safe.subst _ _ Meaning.Fold.Score.Recorder.chooseImages_safe ready.choose)
    (Meaning.Safe.lift (Meaning.Safe.ret ready.traceRecord))

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.traceInitial_safe
    {initial : Syntax.Core.Code context .sfin state}
    (initialSafe : Meaning.Safe initial Measure.Set.univ) :
    Meaning.Safe (traceInitial (element := element) (choice := choice) initial) Measure.Set.univ :=
  Meaning.Safe.bind initialSafe
    (Meaning.Safe.lift
      (Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) Meaning.Safe.listNil)))

section Host

variable (ready : Meaning.Fold.Score.Recorder.Ready r)
  (input : (Meaning.Space.Types.environment context).Carrier)

/-- The traced state a trace step leaves at a choice. -/
noncomputable def _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.recorded
    (y : (Meaning.Space.Types.space element).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier)
    (record : (Meaning.Space.Types.space
      (.list (Meaning.Fold.Score.Entry element state choice))).Carrier) :
    Hom (Meaning.Space.Types.space choice)
      (Meaning.Space.Types.space (Meaning.Fold.Score.Traced element state choice)) :=
  Hom.comp (Meaning.Safe.Meaning.meaning r.traceRecord ready.traceRecord)
    (Space.pair (Hom.identity _) (Hom.constant _ _ (y, (point, record), input)))

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.recorded_apply
    (y : (Meaning.Space.Types.space element).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier)
    (record : (Meaning.Space.Types.space
      (.list (Meaning.Fold.Score.Entry element state choice))).Carrier)
    (choiceValue : (Meaning.Space.Types.space choice).Carrier) :
    Meaning.Fold.Score.Recorder.recorded ready input y point record choiceValue =
      (Meaning.Safe.Meaning.meaning r.update ready.update (choiceValue, y, point, input),
        Meaning.FirstOrder.List.encode (element := Meaning.Fold.Score.Entry element state choice)
          ((y, point, choiceValue) :: Meaning.FirstOrder.List.decode record)) := by
  refine (Meaning.Safe.Rules.pair_apply _ _ _
      (Meaning.Safe.subst _ _ Meaning.Fold.Score.Recorder.updateImages_safe ready.update)
      (by safe) _).trans
    (Prod.ext ?_ ?_)
  · exact Meaning.Safe.Meaning.subst_at r.update ready.update updateImages
      Meaning.Fold.Score.Recorder.updateImages_safe _ _ _
      (Meaning.Fold.Score.Recorder.updateImages_agree choiceValue y (point, record) input)
  · simp (disch := safe) only [meaning_simps]
    rfl

/-- The trace's first state is the initial state with an empty record. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.traceInitial_apply
    {initial : Syntax.Core.Code context .sfin state}
    (initialSafe : Meaning.Safe initial Measure.Set.univ)
    (traceSafe : Meaning.Safe (traceInitial (element := element) (choice := choice) initial)
      Measure.Set.univ) :
    Meaning.Safe.Meaning.meaning (traceInitial (element := element) (choice := choice) initial)
        traceSafe input =
      SFinite.bind (Meaning.Safe.Meaning.meaning initial initialSafe input)
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.identity (Meaning.Space.Types.space state))
            (Hom.constant _ (Meaning.Space.Types.space (.list _))
              (Meaning.FirstOrder.List.encode [])))) := by
  refine (Meaning.Fold.Laws.bind_sfin_everywhere initial
      (.lift (.ret (.pair (.var .head) .listNil))) traceSafe initialSafe
      (Meaning.Safe.lift
        (Meaning.Safe.ret (Meaning.Safe.pair (Meaning.Safe.var _) Meaning.Safe.listNil)))
      input).trans
    ?_
  refine SFinite.bind_congr rfl fun point => ?_
  refine (Meaning.Safe.Meaning.lift_ret_at (context := state :: context)
      (.pair (.var .head) .listNil) _ (point, input)).trans
    (congrArg (SFinite.unit _) ?_)
  simp (disch := safe) only [meaning_simps]
  rfl

/-- A trace step binds the choice against the recorded state. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.traceRest_cons
    (y : (Meaning.Space.Types.space element).Carrier)
    (ys : List (Meaning.Space.Types.space element).Carrier)
    (traced : (Meaning.Space.Types.space
      (Meaning.Fold.Score.Traced element state choice)).Carrier) :
    Meaning.Fold.Rule.Fold.rest r.traceStep ready.traceStep input (y :: ys) traced =
      SFinite.bind (Meaning.Safe.Meaning.meaning r.choose ready.choose (y, traced.1, input))
        (Hom.comp (Meaning.Fold.Rule.Fold.rest r.traceStep ready.traceStep input ys)
          (Meaning.Fold.Score.Recorder.recorded ready input y traced.1 traced.2)) := by
  have stepAt : Meaning.Safe.Meaning.meaning r.traceStep ready.traceStep (y, traced, input) =
      SFinite.bind (Meaning.Safe.Meaning.meaning r.choose ready.choose (y, traced.1, input))
        (Hom.comp (SFinite.unit _)
          (Meaning.Fold.Score.Recorder.recorded ready input y traced.1 traced.2)) := by
    refine (Meaning.Fold.Laws.bind_sfin_everywhere (r.choose.subst chooseImages)
        (.lift (.ret r.traceRecord)) ready.traceStep
        (Meaning.Safe.subst _ _ Meaning.Fold.Score.Recorder.chooseImages_safe ready.choose)
        (Meaning.Safe.lift (Meaning.Safe.ret ready.traceRecord)) (y, traced, input)).trans
      ?_
    refine SFinite.bind_congr ?_ fun choiceValue => ?_
    · exact Meaning.Safe.Meaning.subst_at r.choose ready.choose chooseImages
        Meaning.Fold.Score.Recorder.chooseImages_safe _ _ _
        (Meaning.Fold.Score.Recorder.chooseImages_agree y traced input)
    · refine (Meaning.Safe.Meaning.lift_ret_at
          (context := choice ::
            element ::
            Meaning.Fold.Score.Traced element state choice ::
            context)
          r.traceRecord (Meaning.Safe.lift (Meaning.Safe.ret ready.traceRecord))
          (choiceValue, y, traced, input)).trans
        (congrArg (SFinite.pure _) ?_)
      rfl
  rw [Meaning.Fold.Laws.Fold.rest_cons_sfin, stepAt, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun choiceValue => ?_
  show SFinite.bind
      (SFinite.pure _
        (Meaning.Fold.Score.Recorder.recorded ready input y traced.1 traced.2 choiceValue))
      (Meaning.Fold.Rule.Fold.rest r.traceStep ready.traceStep input ys) = _
  exact SFinite.pure_bind _ _

end Host

end Recorder

namespace ScoreThenReturn

open Meaning.Fold.Score.ScoreThenReturn (weightImages scoreThen scoreThen_one)

variable {context : Syntax.Core.Ctx} {element state choice : Syntax.Type.Ty}
  (str : Meaning.Fold.Score.ScoreThenReturn context element state choice)

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.weightImages_safe :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (choice :: element :: state :: context) ty),
      Meaning.Safe
        (weightImages (context := context) (element := element) (state := state) (choice := choice)
          boundVar)
        Measure.Set.univ
  | _, .head => Meaning.Safe.projectSecond (Meaning.Safe.projectSecond (Meaning.Safe.var _))
  | _, .tail .head => Meaning.Safe.projectFirst (Meaning.Safe.var _)
  | _, .tail (.tail .head) =>
      Meaning.Safe.projectFirst (Meaning.Safe.projectSecond (Meaning.Safe.var _))
  | _, .tail (.tail (.tail _)) => Meaning.Safe.var _

/-- The weight's images read one record beneath the product's
accumulator. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.weightImages_agree
    (rest : (Meaning.Space.Types.space (.real .nonneg)).Carrier)
    (entry : (Meaning.Space.Types.space (Meaning.Fold.Score.Entry element state choice)).Carrier)
    (traced : (Meaning.Space.Types.space (Meaning.Fold.Score.Traced element state choice)).Carrier)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (choice :: element :: state :: context) ty),
      Meaning.Safe.Meaning.meaning (weightImages boundVar)
          (Meaning.Fold.Score.ScoreThenReturn.weightImages_safe boundVar)
          (rest, entry, traced, input) =
        Meaning.Space.Types.lookup boundVar (entry.2.2, entry.1, entry.2.1, input)
  | _, .head =>
      (Meaning.Safe.Rules.projectSecond_apply _ _ (Meaning.Safe.projectSecond (Meaning.Safe.var _))
          _).trans
        (congrArg Prod.snd
          ((Meaning.Safe.Rules.projectSecond_apply _ _ (Meaning.Safe.var _) _).trans
            (congrArg Prod.snd (Meaning.Safe.Values.var_apply _ _ _))))
  | _, .tail .head =>
      (Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
        (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))
  | _, .tail (.tail .head) =>
      (Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.projectSecond (Meaning.Safe.var _))
          _).trans
        (congrArg Prod.fst
          ((Meaning.Safe.Rules.projectSecond_apply _ _ (Meaning.Safe.var _) _).trans
            (congrArg Prod.snd (Meaning.Safe.Values.var_apply _ _ _))))
  | _, .tail (.tail (.tail _)) => Meaning.Safe.Values.var_apply _ _ _

/-- The parts a separation reads, each safe everywhere. -/
structure _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready : Prop extends Meaning.Fold.Score.Recorder.Ready str.toRecorder where
  weight : Meaning.Safe str.weight Measure.Set.univ

variable {str}

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready.scored
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str) :
    Meaning.Safe str.scored Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.score ready.weight)
    (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.rename _ _ ready.update)))

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready.step
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str) :
    Meaning.Safe str.step Measure.Set.univ :=
  Meaning.Safe.bind ready.choose ready.scored

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready.weightBody
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str) :
    Meaning.Safe
      (Syntax.Core.Phrase.mul rfl (str.weight.subst weightImages)
        (Syntax.Core.Phrase.var Syntax.Core.Var.head) :
        Syntax.Core.Val
          ((.real .nonneg) ::
            Meaning.Fold.Score.Entry element state choice ::
            Meaning.Fold.Score.Traced element state choice ::
            context)
          (.real .nonneg))
      Measure.Set.univ :=
  Meaning.Safe.binary _
    (Meaning.Safe.subst _ _ Meaning.Fold.Score.ScoreThenReturn.weightImages_safe ready.weight)
    (Meaning.Safe.var _)

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready.weightStep
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str) :
    Meaning.Safe
      (Syntax.Core.Phrase.lam (Syntax.Core.Phrase.lam (Syntax.Core.Phrase.mul rfl
        (str.weight.subst weightImages) (Syntax.Core.Phrase.var Syntax.Core.Var.head))) :
        Syntax.Core.Val (Meaning.Fold.Score.Traced element state choice :: context)
          (.arrow (Meaning.Fold.Score.Entry element state choice)
            (.arrow (.real .nonneg) (.real .nonneg))))
      Measure.Set.univ :=
  Meaning.Safe.lam (Meaning.Safe.lam ready.weightBody)

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready.traceWeight
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str) :
    Meaning.Safe str.traceWeight Measure.Set.univ :=
  Meaning.Safe.listFold ready.weightStep (Meaning.Safe.literal (.real .nonneg) ⟨1, rfl⟩)
    (Meaning.Safe.projectSecond (Meaning.Safe.var _))

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.Ready.finish
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str) :
    Meaning.Safe str.finish Measure.Set.univ :=
  Meaning.Safe.bind (Meaning.Safe.score ready.traceWeight)
    (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.projectFirst (Meaning.Safe.var _))))

section Host

variable (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str)
  (input : (Meaning.Space.Types.environment context).Carrier)

/-- A record's weight at the context point. -/
noncomputable def _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.entryWeight
    (entry : (Meaning.Space.Types.space (Meaning.Fold.Score.Entry element state choice)).Carrier) :
    (Meaning.Space.Types.space (.real .nonneg)).Carrier :=
  Meaning.Safe.Meaning.meaning str.weight ready.weight (entry.2.2, entry.1, entry.2.1, input)

/-- The product of the weights over a record. -/
noncomputable def _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.recordWeight
    (record : (Meaning.Space.Types.space
      (.list (Meaning.Fold.Score.Entry element state choice))).Carrier) :
    (Meaning.Space.Types.space (.real .nonneg)).Carrier :=
  (Meaning.FirstOrder.List.decode record).foldr
    (fun entry rest =>
      Probability.Real.NNReal.mul (Meaning.Fold.Score.ScoreThenReturn.entryWeight ready input entry)
        rest)
    (Meaning.Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, rfl⟩)

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.traceWeight_apply
    (traced : (Meaning.Space.Types.space
      (Meaning.Fold.Score.Traced element state choice)).Carrier) :
    Meaning.Safe.Meaning.meaning str.traceWeight ready.traceWeight (traced, input) =
      Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input traced.2 := by
  refine (Meaning.Safe.Values.listFold_apply _ _ _ ready.traceWeight ready.weightStep
      (Meaning.Safe.literal (.real .nonneg) ⟨1, rfl⟩)
      (Meaning.Safe.projectSecond (Meaning.Safe.var _)) (traced, input)).trans
    ?_
  rw [Meaning.Safe.Rules.projectSecond_apply _ _ (Meaning.Safe.var _),
    Meaning.Safe.Values.var_apply, Meaning.Safe.Rules.literal_apply]
  refine congrArg
    (fun step =>
      List.foldr step (Meaning.Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, rfl⟩)
        (Meaning.FirstOrder.List.decode traced.2))
    (funext fun entry => funext fun rest => ?_)
  rw [Meaning.Safe.Values.lam_apply _ ready.weightStep (Meaning.Safe.lam ready.weightBody),
    Meaning.Safe.Values.lam_apply _ (Meaning.Safe.lam ready.weightBody) ready.weightBody,
    Meaning.Safe.Values.binary_apply _ _ _ _
      (Meaning.Safe.subst _ _ Meaning.Fold.Score.ScoreThenReturn.weightImages_safe ready.weight)
      (Meaning.Safe.var _),
    Meaning.Safe.Values.var_apply]
  exact congrArg
    (fun weight =>
      Meaning.Space.Operations.binaryValue (.mul (d := .nonneg) (e := .nonneg) rfl) (weight, rest))
    (Meaning.Safe.Meaning.subst_at str.weight ready.weight weightImages
      Meaning.Fold.Score.ScoreThenReturn.weightImages_safe _ _ _
      (Meaning.Fold.Score.ScoreThenReturn.weightImages_agree rest entry traced input))

theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.finish_apply
    (traced : (Meaning.Space.Types.space
      (Meaning.Fold.Score.Traced element state choice)).Carrier) :
    Meaning.Safe.Meaning.meaning str.finish ready.finish (traced, input) =
      scoreThen (Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input traced.2)
        (SFinite.pure (Meaning.Space.Types.space state) traced.1) := by
  refine (Meaning.Fold.Laws.bind_sfin_everywhere (.score str.traceWeight)
      (.lift (.ret (.projectFirst (.var (.tail .head))))) ready.finish
      (Meaning.Safe.score ready.traceWeight)
      (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.projectFirst (Meaning.Safe.var _))))
      (traced, input)).trans
    ?_
  refine SFinite.bind_congr
    ((Meaning.Safe.Rules.score_apply _ _ ready.traceWeight _).trans (congrArg
      Meaning.Space.Primitive.scoreValue.toFun
      (Meaning.Fold.Score.ScoreThenReturn.traceWeight_apply ready input traced)))
    fun unitValue => ?_
  exact (Meaning.Safe.Meaning.lift_ret_at
      (context := .unit :: Meaning.Fold.Score.Traced element state choice :: context)
      (.projectFirst (.var (.tail .head)))
      (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.projectFirst (Meaning.Safe.var _))))
      (unitValue, traced, input)).trans
    (congrArg (SFinite.unit _)
      ((Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _) _).trans
        (congrArg Prod.fst (Meaning.Safe.Values.var_apply _ _ _))))

/-- A step binds the choice against the scored continuation. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.rest_cons_step
    (y : (Meaning.Space.Types.space element).Carrier)
    (ys : List (Meaning.Space.Types.space element).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier) :
    Meaning.Fold.Rule.Fold.rest str.step ready.step input (y :: ys) point =
      SFinite.bind (Meaning.Safe.Meaning.meaning str.choose ready.choose (y, point, input))
        (Hom.comp (SFinite.extend (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys))
          (Hom.comp (Meaning.Safe.Meaning.meaning str.scored ready.scored)
            (Space.pair (Hom.identity _) (Hom.constant _ _ (y, point, input))))) := by
  rw [Meaning.Fold.Laws.Fold.rest_cons_sfin]
  exact (congrArg
      (fun law => SFinite.bind law (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys))
      (Meaning.Fold.Laws.bind_sfin_everywhere str.choose str.scored ready.step ready.choose
        ready.scored (y, point, input))).trans
    (SFinite.bind_assoc _ _ _)

/-- The scored continuation at a choice scores the weight, then runs the rest
from the update. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.scored_apply
    (y : (Meaning.Space.Types.space element).Carrier)
    (ys : List (Meaning.Space.Types.space element).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier)
    (choiceValue : (Meaning.Space.Types.space choice).Carrier) :
    SFinite.bind
        (Meaning.Safe.Meaning.meaning str.scored ready.scored (choiceValue, y, point, input))
        (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys) =
      scoreThen (Meaning.Fold.Score.ScoreThenReturn.entryWeight ready input (y, point, choiceValue))
        (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys
          (Meaning.Safe.Meaning.meaning str.update ready.update
            (choiceValue, y, point, input))) := by
  refine (congrArg (SFinite.bind · (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys))
      (Meaning.Fold.Laws.bind_sfin_everywhere (.score str.weight)
        (.lift (.ret (str.update.weaken .unit))) ready.scored (Meaning.Safe.score ready.weight)
        (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.rename _ _ ready.update)))
        (choiceValue, y, point, input))).trans
    ?_
  rw [SFinite.bind_assoc]
  refine SFinite.bind_congr (Meaning.Safe.Rules.score_apply _ _ ready.weight _) fun unitValue => ?_
  show SFinite.bind
      (Meaning.Safe.Meaning.meaning
        (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret (str.update.weaken .unit)))
        (Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Safe.rename _ _ ready.update)))
        (unitValue, choiceValue, y, point, input))
      (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys) = _
  refine (congrArg (SFinite.bind · (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys))
      (Meaning.Safe.Meaning.lift_ret_at _ _ _)).trans
    ((SFinite.pure_bind _ _).trans ?_)
  exact congrArg (fun next => Meaning.Fold.Rule.Fold.rest str.step ready.step input ys next)
    (Meaning.Safe.Meaning.rename_at str.update ready.update (Syntax.Binding.Renaming.weaken .unit) _
      _ _ fun _ => rfl)

/-- The trace fold followed by the final score is a score of the record so far,
then the original fold. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.trace_finish :
    ∀ (ys : List (Meaning.Space.Types.space element).Carrier)
      (traced : (Meaning.Space.Types.space
        (Meaning.Fold.Score.Traced element state choice)).Carrier),
      SFinite.bind (Meaning.Fold.Rule.Fold.rest str.traceStep ready.traceStep input ys traced)
          (Hom.comp (Meaning.Safe.Meaning.meaning str.finish ready.finish)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))) =
        scoreThen (Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input traced.2)
          (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys traced.1)
  | [], traced => by
      show SFinite.bind (SFinite.pure _ traced)
          (Hom.comp (Meaning.Safe.Meaning.meaning str.finish ready.finish)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))) =
        scoreThen (Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input traced.2)
          (SFinite.pure _ traced.1)
      rw [SFinite.pure_bind]
      exact Meaning.Fold.Score.ScoreThenReturn.finish_apply ready input traced
  | y :: ys, traced => by
      rw [Meaning.Fold.Score.Recorder.traceRest_cons ready.toReady input y ys traced,
        SFinite.bind_assoc,
        Meaning.Fold.Score.ScoreThenReturn.rest_cons_step ready input y ys traced.1]
      refine Meaning.Space.Laws.bind_exchange
        (Meaning.Safe.Meaning.meaning str.choose ready.choose (y, traced.1, input))
        (Meaning.Space.Primitive.scoreValue
          (Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input traced.2))
        (Hom.comp
          (Hom.comp (SFinite.extend (Meaning.Fold.Rule.Fold.rest str.step ready.step input ys))
            (Hom.comp (Meaning.Safe.Meaning.meaning str.scored ready.scored)
              (Space.pair (Hom.identity _) (Hom.constant _ _ (y, traced.1, input)))))
          (Space.first _ _))
        _ _ (fun choiceValue => ?_) (fun _ => congrArg (SFinite.bind _) (Hom.ext fun _ => rfl))
      have recordedAt := trace_finish ys
        (Meaning.Fold.Score.Recorder.recorded ready.toReady input y traced.1 traced.2 choiceValue)
      have swapped : Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input
            (Meaning.Fold.Score.Recorder.recorded ready.toReady input y traced.1 traced.2
              choiceValue).2 =
          Probability.Real.NNReal.mul
            (Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input traced.2)
            (Meaning.Fold.Score.ScoreThenReturn.entryWeight ready input
              (y, traced.1, choiceValue)) := by
        rw [Meaning.Fold.Score.Recorder.recorded_apply]
        change (Meaning.FirstOrder.List.decode (Meaning.FirstOrder.List.encode (element := Meaning.Fold.Score.Entry element state choice) ((y, traced.1, choiceValue) ::
          Meaning.FirstOrder.List.decode traced.2))).foldr _ _ = _
        rw [Meaning.FirstOrder.List.decode_encode]
        exact Probability.Real.NNReal.mul_comm _ _
      rw [swapped] at recordedAt
      refine recordedAt.trans
        ((Meaning.Space.Laws.score_twice _ _ _).symm.trans (SFinite.bind_congr rfl fun _ => ?_))
      rw [Meaning.Fold.Score.Recorder.recorded_apply]
      exact (Meaning.Fold.Score.ScoreThenReturn.scored_apply ready input y ys traced.1
        choiceValue).symm

end Host

/-- A fold whose steps score and then return has the law of its trace fold
followed by one score of the record's product weight. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Fold.Score.ScoreThenReturn.foldM_separate
    (str : Meaning.Fold.Score.ScoreThenReturn context element state choice)
    (ready : Meaning.Fold.Score.ScoreThenReturn.Ready str)
    (initial : Syntax.Core.Code context .sfin state) (ys : Syntax.Core.Val context (.list element))
    (initialSafe : Meaning.Safe initial Measure.Set.univ)
    (ysSafe : Meaning.Safe ys Measure.Set.univ)
    (safe : Meaning.Safe (Syntax.Core.Code.foldM initial str.step ys) Measure.Set.univ)
    (separatedSafe : Meaning.Safe (str.separated initial ys) Measure.Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (Syntax.Core.Code.foldM initial str.step ys) safe input =
      Meaning.Safe.Meaning.meaning (str.separated initial ys) separatedSafe input := by
  have traceSafe := Meaning.Fold.Score.Recorder.traceInitial_safe (element := element)
    (choice := choice) initialSafe
  have foldSafe : Meaning.Safe
      (Syntax.Core.Code.foldM (Meaning.Fold.Score.Recorder.traceInitial initial) str.traceStep
        ys)
      Measure.Set.univ := Meaning.Fold.Rule.Fold.foldM_safe traceSafe ready.toReady.traceStep ysSafe
  have separatedAt : Meaning.Safe.Meaning.meaning (str.separated initial ys) separatedSafe input =
      SFinite.bind (Meaning.Safe.Meaning.meaning initial initialSafe input)
        (Hom.comp
          (SFinite.extend (Hom.comp
            (SFinite.extend (Hom.comp (Meaning.Safe.Meaning.meaning str.finish ready.finish)
              (Space.pair (Hom.identity _) (Hom.constant _ _ input))))
            (Meaning.Fold.Rule.Fold.rest str.traceStep ready.toReady.traceStep input
              (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input)))))
          (Hom.comp (SFinite.unit _)
            (Space.pair (Hom.identity (Meaning.Space.Types.space state))
              (Hom.constant _
                (Meaning.Space.Types.space (.list (Meaning.Fold.Score.Entry element state choice)))
                (Meaning.FirstOrder.List.encode []))))) := by
    refine (Meaning.Fold.Laws.bind_sfin_everywhere
        (Syntax.Core.Code.foldM (Meaning.Fold.Score.Recorder.traceInitial initial) str.traceStep
          ys)
        str.finish separatedSafe foldSafe ready.finish input).trans
      ?_
    rw [Meaning.Fold.Laws.foldM_sfin_apply (Meaning.Fold.Score.Recorder.traceInitial initial)
        str.traceStep ys foldSafe traceSafe ready.toReady.traceStep ysSafe input,
      Meaning.Fold.Score.Recorder.traceInitial_apply input initialSafe traceSafe,
      SFinite.bind_assoc, SFinite.bind_assoc]
  rw [Meaning.Fold.Laws.foldM_sfin_apply initial str.step ys safe initialSafe ready.step ysSafe
      input,
    separatedAt]
  refine SFinite.bind_congr rfl fun point => ?_
  have finished : SFinite.bind
        (Meaning.Fold.Rule.Fold.rest str.traceStep ready.toReady.traceStep input
          (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input))
          (point, Meaning.FirstOrder.List.encode []))
        (Hom.comp (Meaning.Safe.Meaning.meaning str.finish ready.finish)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) =
      Meaning.Fold.Rule.Fold.rest str.step ready.step input
        (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input)) point := by
    have empty : Meaning.Fold.Score.ScoreThenReturn.recordWeight ready input
          (Meaning.FirstOrder.List.encode []) =
        Meaning.Space.Values.literalPoint (.real (place := .top) .nonneg) ⟨1, rfl⟩ := by
      unfold Meaning.Fold.Score.ScoreThenReturn.recordWeight
      rw [Meaning.FirstOrder.List.decode_encode]
      rfl
    exact (Meaning.Fold.Score.ScoreThenReturn.trace_finish ready input _
        (point, Meaning.FirstOrder.List.encode [])).trans
      ((congrArg
          (fun weight =>
            scoreThen weight
              (Meaning.Fold.Rule.Fold.rest str.step ready.step input
                (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input))
                point))
          empty).trans
        (scoreThen_one _))
  exact finished.symm.trans (SFinite.pure_bind (point, Meaning.FirstOrder.List.encode [])
    (Hom.comp
      (SFinite.extend (Hom.comp (Meaning.Safe.Meaning.meaning str.finish ready.finish)
        (Space.pair (Hom.identity _) (Hom.constant _ _ input))))
      (Meaning.Fold.Rule.Fold.rest str.traceStep ready.toReady.traceStep input
        (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning ys ysSafe input))))).symm

end ScoreThenReturn

end RePPL.Ch.HigherOrder
