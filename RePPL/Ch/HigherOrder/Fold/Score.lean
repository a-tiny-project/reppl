import RePPL.Ch.HigherOrder.Fold

set_option autoImplicit false

/-!
# Folds whose steps score and then return

A `ScoreThenReturn` step draws a choice, scores a weight of the choice, and
returns the state an update of the choice gives. Its only draw is the choice.
Its weight and update are values.

`interpret_foldM_separate` moves every score of such a fold to its end. The
separated program first runs a trace fold. It draws the same choices, applies
the same updates, and records each step's element, prior state and choice,
newest first. It then scores, once, the product of the weights over the
record. The two programs have one law for every list, context and weight.

The trace fold reads only the step's `Recorder`, its choice and update, never
its weight. A weight may therefore read variables that the trace fold does
not, such as a table that `RePPL.Ch.HigherOrder.MemoChain` draws before the
fold.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

/-- One step's record: its element, the state before it, and its choice. -/
abbrev Entry (element state choice : Ty) : Ty := .product element (.product state choice)

/-- A state with the record of the steps that led to it, newest first. -/
abbrev Traced (element state choice : Ty) : Ty :=
  .product state (.list (Entry element state choice))

/-- The drawn half of a step: the choice, and the update it determines. The
step reads its element at the head of its context and the state beneath it. -/
structure Recorder (context : Ctx) (element state choice : Ty) where
  choose : Code (element :: state :: context) .sfin choice
  update : Val (choice :: element :: state :: context) state

/-- A fold step that draws a choice, scores a weight of it, and returns the
state the update gives. -/
structure ScoreThenReturn (context : Ctx) (element state choice : Ty)
    extends Recorder context element state choice where
  weight : Val (choice :: element :: state :: context) .nnreal

namespace Recorder

variable {context : Ctx} {element state choice : Ty}
  (r : Recorder context element state choice)

/-- `choose` reads the state from the traced pair. -/
def chooseImages :
    Ch.Substitution (element :: state :: context)
      (element :: Traced element state choice :: context)
  | _, .head => .var .head
  | _, .tail .head => .projectFirst (.var (.tail .head))
  | _, .tail (.tail boundVar) => .var (.tail (.tail boundVar))

/-- `update` reads the state from the traced pair beneath the choice. -/
def updateImages :
    Ch.Substitution (choice :: element :: state :: context)
      (choice :: element :: Traced element state choice :: context)
  | _, .head => .var .head
  | _, .tail .head => .var (.tail .head)
  | _, .tail (.tail .head) => .projectFirst (.var (.tail (.tail .head)))
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail (.tail boundVar)))

/-- The traced state after a step: the update, and the record with the step's
entry in front. -/
def traceRecord :
    Val (choice :: element :: Traced element state choice :: context) (Traced element state choice) :=
  .pair (r.update.subst updateImages)
    (.listCons (.pair (.var (.tail .head))
        (.pair (.projectFirst (.var (.tail (.tail .head)))) (.var .head)))
      (.projectSecond (.var (.tail (.tail .head)))))

/-- A trace step draws the choice and records the step. -/
def traceStep :
    Code (element :: Traced element state choice :: context) .sfin (Traced element state choice) :=
  Phrase.bind (left := .sfin) (right := .sfin) (r.choose.subst chooseImages) (.lift (.ret r.traceRecord))

/-- The trace starts from the initial state with an empty record. -/
def traceInitial (initial : Code context .sfin state) :
    Code context .sfin (Traced element state choice) :=
  Phrase.bind (left := .sfin) (right := .sfin) initial (.lift (.ret (.pair (.var .head) .listNil)))

theorem chooseImages_interpretable :
    SubstitutionInterpretable (chooseImages (context := context) (element := element)
      (state := state) (choice := choice)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar => cases boundVar <;> trivial

theorem updateImages_interpretable :
    SubstitutionInterpretable (updateImages (context := context) (element := element)
      (state := state) (choice := choice)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar =>
      cases boundVar with
      | head => trivial
      | tail boundVar => cases boundVar <;> trivial

/-- The parts a recorder reads are interpretable. -/
structure Ready : Prop where
  choose : Interpretable r.choose
  update : Interpretable r.update

variable {r}

theorem Ready.traceRecord (ready : r.Ready) : Interpretable r.traceRecord :=
  ⟨ready.update.subst _ updateImages_interpretable, ⟨trivial, trivial, trivial⟩, trivial⟩

theorem Ready.traceStep (ready : r.Ready) : Interpretable r.traceStep :=
  ⟨ready.choose.subst _ chooseImages_interpretable, ready.traceRecord⟩

theorem traceInitial_interpretable {initial : Code context .sfin state}
    (initialI : Interpretable initial) :
    Interpretable (traceInitial (element := element) (choice := choice) initial) :=
  ⟨initialI, trivial, trivial⟩

section Host

variable (ready : r.Ready) (input : (environment context).Carrier)

/-- The traced state a trace step leaves at a choice. -/
noncomputable def recorded (y : (space element).Carrier) (point : (space state).Carrier)
    (record : List (space (Entry element state choice)).Carrier) :
    Hom (space choice) (space (Traced element state choice)) :=
  Space.pair (Hom.comp (interpret r.update ready.update)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (y, point, input))))
    (Hom.comp (Space.listCons _)
      (Space.pair (Space.pair (Hom.constant _ _ y)
          (Space.pair (Hom.constant _ _ point) (Hom.identity _)))
        (Hom.constant _ _ record)))

/-- The trace's first state is the initial state with an empty record. -/
theorem traceInitial_apply {initial : Code context .sfin state} (initialI : Interpretable initial)
    (traceI : Interpretable (traceInitial (element := element) (choice := choice) initial)) :
    interpret (traceInitial (element := element) (choice := choice) initial) traceI input =
      SFinite.bind (interpret initial initialI input)
        (Hom.comp (SFinite.unit _)
          (Space.pair (Hom.identity (space state)) (Hom.constant _ (space (.list _)) []))) := by
  rw [show interpret (traceInitial (element := element) (choice := choice) initial) traceI input = _
    from interpret_bind_sfin_apply initial (.lift (.ret (.pair (.var .head) .listNil))) traceI input]
  refine SFinite.bind_congr rfl fun point => ?_
  show interpret (Phrase.lift (Phrase.ret (Phrase.pair (Phrase.var Var.head)
      (Phrase.listNil (element := Entry element state choice))))) traceI.2 (point, input) =
    SFinite.pure _ (point, [])
  exact interpret_lift_ret_at _ _ _

/-- A trace step binds the choice against the recorded state. -/
theorem traceRest_cons (y : (space element).Carrier) (ys : List (space element).Carrier)
    (traced : (space (Traced element state choice)).Carrier) :
    Fold.rest r.traceStep ready.traceStep input (y :: ys) traced =
      SFinite.bind (interpret r.choose ready.choose (y, traced.1, input))
        (Hom.comp (Fold.rest r.traceStep ready.traceStep input ys)
          (recorded ready input y traced.1 traced.2)) := by
  have stepAt : interpret r.traceStep ready.traceStep (y, traced, input) =
      SFinite.bind (interpret r.choose ready.choose (y, traced.1, input))
        (Hom.comp (SFinite.unit _) (recorded ready input y traced.1 traced.2)) := by
    rw [show interpret r.traceStep ready.traceStep (y, traced, input) = _ from
      interpret_bind_sfin_apply (r.choose.subst chooseImages) (.lift (.ret r.traceRecord))
        ready.traceStep (y, traced, input)]
    refine SFinite.bind_congr ?_ fun choiceValue => ?_
    · exact interpret_subst_at r.choose ready.choose chooseImages chooseImages_interpretable _ _ _
        fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar => cases boundVar <;> rfl
    · show interpret (Phrase.lift (Phrase.ret r.traceRecord)) ready.traceStep.2
          (choiceValue, y, traced, input) =
        SFinite.pure _ (recorded ready input y traced.1 traced.2 choiceValue)
      refine (interpret_lift_ret_at _ _ _).trans (congrArg (SFinite.pure _) (Prod.ext ?_ rfl))
      exact interpret_subst_at r.update ready.update updateImages updateImages_interpretable _ _ _
        fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar => cases boundVar <;> rfl
  rw [Fold.rest_cons_sfin, stepAt, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun choiceValue => ?_
  show SFinite.bind (SFinite.pure _ (recorded ready input y traced.1 traced.2 choiceValue))
      (Fold.rest r.traceStep ready.traceStep input ys) = _
  exact SFinite.pure_bind _ _

end Host

end Recorder

namespace ScoreThenReturn

variable {context : Ctx} {element state choice : Ty}
  (str : ScoreThenReturn context element state choice)

/-- After the choice: score its weight, then return the update. -/
def scored : Code (choice :: element :: state :: context) .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score str.weight) (.lift (.ret (str.update.weaken .unit)))

/-- The step: draw the choice, then score and return. -/
def step : Code (element :: state :: context) .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin) str.choose str.scored

/-- The weight reads one record beneath the product's accumulator. -/
def weightImages :
    Ch.Substitution (choice :: element :: state :: context)
      (.nnreal :: Entry element state choice :: Traced element state choice :: context)
  | _, .head => .projectSecond (.projectSecond (.var (.tail .head)))
  | _, .tail .head => .projectFirst (.var (.tail .head))
  | _, .tail (.tail .head) => .projectFirst (.projectSecond (.var (.tail .head)))
  | _, .tail (.tail (.tail boundVar)) => .var (.tail (.tail (.tail boundVar)))

/-- The product of the weights over a traced state's record. -/
def traceWeight : Val (Traced element state choice :: context) .nnreal :=
  .listFold (.lam (.lam (.nnrealMul (str.weight.subst weightImages) (.var .head))))
    (.nnrat 1) (.projectSecond (.var .head))

/-- Score the record's product, then return the state. -/
def finish : Code (Traced element state choice :: context) .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin) (.score str.traceWeight)
    (.lift (.ret (.projectFirst (.var (.tail .head)))))

/-- The fold with its scores moved to the end. -/
def separated (initial : Code context .sfin state) (ys : Val context (.list element)) :
    Code context .sfin state :=
  Phrase.bind (left := .sfin) (right := .sfin)
    (foldM (Recorder.traceInitial initial) str.traceStep ys) str.finish

theorem weightImages_interpretable :
    SubstitutionInterpretable (weightImages (context := context) (element := element)
      (state := state) (choice := choice)) := by
  intro _ boundVar
  cases boundVar with
  | head => trivial
  | tail boundVar =>
      cases boundVar with
      | head => trivial
      | tail boundVar => cases boundVar <;> trivial

/-- The parts a separation reads are interpretable. -/
structure Ready : Prop extends str.toRecorder.Ready where
  weight : Interpretable str.weight

variable {str}

theorem Ready.scored (ready : str.Ready) : Interpretable str.scored :=
  ⟨ready.weight, ready.update.rename _⟩

theorem Ready.step (ready : str.Ready) : Interpretable str.step :=
  ⟨ready.choose, ready.scored⟩

theorem Ready.traceWeight (ready : str.Ready) : Interpretable str.traceWeight :=
  ⟨⟨ready.weight.subst _ weightImages_interpretable, trivial⟩, trivial, trivial⟩

theorem Ready.finish (ready : str.Ready) : Interpretable str.finish :=
  ⟨ready.traceWeight, trivial⟩

section Host

variable (ready : str.Ready) (input : (environment context).Carrier)

/-- A record's weight at the context point. -/
noncomputable def entryWeight (entry : (space (Entry element state choice)).Carrier) :
    (space .nnreal).Carrier :=
  interpret str.weight ready.weight (entry.2.2, entry.1, entry.2.1, input)

/-- The product of the weights over a record. -/
noncomputable def recordWeight (record : List (space (Entry element state choice)).Carrier) :
    (space .nnreal).Carrier :=
  record.foldr (fun entry rest => Semantics.base.nnrealMul (entryWeight ready input entry) rest)
    (Semantics.base.nnrealLiteral 1)

theorem interpret_traceWeight (traced : (space (Traced element state choice)).Carrier) :
    interpret str.traceWeight ready.traceWeight (traced, input) =
      recordWeight ready input traced.2 := by
  have entries : ∀ entry rest,
      interpret (Phrase.lam (Phrase.lam (Phrase.nnrealMul (str.weight.subst weightImages)
          (Phrase.var Var.head)))) ⟨ready.weight.subst _ weightImages_interpretable, trivial⟩
          (traced, input) entry rest =
        Semantics.base.nnrealMul (entryWeight ready input entry) rest :=
    fun entry rest => congrArg (Semantics.base.nnrealMul · rest)
      (interpret_subst_at str.weight ready.weight weightImages weightImages_interpretable _ _ _
        fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar => cases boundVar <;> rfl)
  refine (interpret_listFold _ _ _ ready.traceWeight (traced, input)).trans ?_
  exact congrArg (fun step => List.foldr step (Semantics.base.nnrealLiteral 1) traced.2)
    (funext fun entry => funext fun rest => entries entry rest)

/-- A score of a weight, then a fixed law. -/
noncomputable def scoreThen {result : Space SFinite.realSource} (weight : (space .nnreal).Carrier)
    (law : SFinite.Law result) : SFinite.Law result :=
  SFinite.bind (scoreValue weight) (Hom.constant (space .unit) (SFinite.object result) law)

theorem scoreThen_one {result : Space SFinite.realSource} (law : SFinite.Law result) :
    scoreThen (Semantics.base.nnrealLiteral 1) law = law := by
  have one : Semantics.base.nnrealLiteral 1 = Problib.Real.NNReal.one :=
    Problib.Real.NNReal.ofRat_one
  rw [scoreThen, one, scoreValue_apply]
  show SFinite.bind (SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
    (SFinite.score Problib.Real.ENNReal.one)) (Hom.constant (space .unit) (SFinite.object result) law) =
      law
  rw [SFinite.score_one, SFinite.map_pure, SFinite.pure_bind]
  rfl

theorem finish_apply (traced : (space (Traced element state choice)).Carrier) :
    interpret str.finish ready.finish (traced, input) =
      scoreThen (recordWeight ready input traced.2) (SFinite.pure (space state) traced.1) := by
  rw [show interpret str.finish ready.finish (traced, input) = _ from
    interpret_bind_sfin_apply (.score str.traceWeight) (.lift (.ret (.projectFirst (.var (.tail .head)))))
      ready.finish (traced, input)]
  refine SFinite.bind_congr (congrArg scoreValue.toFun (interpret_traceWeight ready input traced))
    fun unitValue => ?_
  show interpret (Phrase.lift (Phrase.ret (Phrase.projectFirst
      (Phrase.var (Var.tail (Var.head : Var (Traced element state choice :: context) _))))))
      ready.finish.2 (unitValue, traced, input) = SFinite.pure _ traced.1
  exact interpret_lift_ret_at _ _ _

/-- A step binds the choice against the scored continuation. -/
theorem rest_cons_step (y : (space element).Carrier) (ys : List (space element).Carrier)
    (point : (space state).Carrier) :
    Fold.rest str.step ready.step input (y :: ys) point =
      SFinite.bind (interpret str.choose ready.choose (y, point, input))
        (Hom.comp (SFinite.extend (Fold.rest str.step ready.step input ys))
          (Hom.comp (interpret str.scored ready.scored)
            (Space.pair (Hom.identity _) (Hom.constant _ _ (y, point, input))))) := by
  rw [Fold.rest_cons_sfin]
  exact (congrArg (fun law => SFinite.bind law (Fold.rest str.step ready.step input ys))
    (interpret_bind_sfin_apply str.choose str.scored ready.step (y, point, input))).trans
    (SFinite.bind_assoc _ _ _)

/-- The scored continuation at a choice scores the weight, then runs the rest
from the update. -/
theorem scored_apply (y : (space element).Carrier) (ys : List (space element).Carrier)
    (point : (space state).Carrier) (choiceValue : (space choice).Carrier) :
    SFinite.bind (interpret str.scored ready.scored (choiceValue, y, point, input))
        (Fold.rest str.step ready.step input ys) =
      scoreThen (entryWeight ready input (y, point, choiceValue))
        (Fold.rest str.step ready.step input ys
          (interpret str.update ready.update (choiceValue, y, point, input))) := by
  rw [show interpret str.scored ready.scored (choiceValue, y, point, input) = _ from
    interpret_bind_sfin_apply (.score str.weight) (.lift (.ret (str.update.weaken .unit)))
      ready.scored (choiceValue, y, point, input), SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun unitValue => ?_
  show SFinite.bind (interpret (Phrase.lift (Phrase.ret (str.update.weaken .unit)))
      ready.scored.2 (unitValue, choiceValue, y, point, input))
      (Fold.rest str.step ready.step input ys) = _
  refine (congrArg (SFinite.bind · (Fold.rest str.step ready.step input ys))
    (interpret_lift_ret_at _ _ _)).trans ((SFinite.pure_bind _ _).trans ?_)
  exact congrArg (fun next => Fold.rest str.step ready.step input ys next)
    (interpret_rename_at str.update ready.update (Renaming.weaken .unit) _ _ _ fun _ => rfl)

/-- The trace fold followed by the final score is a score of the record so far,
then the original fold. -/
theorem trace_finish : ∀ (ys : List (space element).Carrier)
    (traced : (space (Traced element state choice)).Carrier),
    SFinite.bind (Fold.rest str.traceStep ready.traceStep input ys traced)
        (Hom.comp (interpret str.finish ready.finish)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) =
      scoreThen (recordWeight ready input traced.2) (Fold.rest str.step ready.step input ys traced.1)
  | [], traced => by
      show SFinite.bind (SFinite.pure _ traced)
          (Hom.comp (interpret str.finish ready.finish)
            (Space.pair (Hom.identity _) (Hom.constant _ _ input))) =
        scoreThen (recordWeight ready input traced.2) (SFinite.pure _ traced.1)
      rw [SFinite.pure_bind]
      exact finish_apply ready input traced
  | y :: ys, traced => by
      rw [Recorder.traceRest_cons ready.toReady input y ys traced, SFinite.bind_assoc,
        rest_cons_step ready input y ys traced.1]
      refine Laws.bind_exchange (interpret str.choose ready.choose (y, traced.1, input))
        (scoreValue (recordWeight ready input traced.2))
        (Hom.comp (Hom.comp (SFinite.extend (Fold.rest str.step ready.step input ys))
          (Hom.comp (interpret str.scored ready.scored)
            (Space.pair (Hom.identity _) (Hom.constant _ _ (y, traced.1, input)))))
          (Space.first _ _)) _ _ (fun choiceValue => ?_)
        (fun _ => congrArg (SFinite.bind _) (Hom.ext fun _ => rfl))
      have recordedAt := trace_finish ys
        (Recorder.recorded ready.toReady input y traced.1 traced.2 choiceValue)
      have swapped : recordWeight ready input
          (Recorder.recorded ready.toReady input y traced.1 traced.2 choiceValue).2 =
          Semantics.base.nnrealMul (recordWeight ready input traced.2)
            (entryWeight ready input (y, traced.1, choiceValue)) :=
        Problib.Real.NNReal.mul_comm _ _
      rw [swapped] at recordedAt
      refine recordedAt.trans ((Laws.score_twice _ _ _).symm.trans
        (SFinite.bind_congr rfl fun _ => ?_))
      exact (scored_apply ready input y ys traced.1 choiceValue).symm

end Host

/-- A fold whose steps score and then return has the law of its trace fold
followed by one score of the record's product weight. -/
@[trust_claim] theorem interpret_foldM_separate (str : ScoreThenReturn context element state choice)
    (ready : str.Ready) (initial : Code context .sfin state) (ys : Val context (.list element))
    (initialI : Interpretable initial) (ysI : Interpretable ys)
    (interpretable : Interpretable (foldM initial str.step ys))
    (separatedI : Interpretable (str.separated initial ys))
    (input : (environment context).Carrier) :
    interpret (foldM initial str.step ys) interpretable input =
      interpret (str.separated initial ys) separatedI input := by
  have traceI := Recorder.traceInitial_interpretable (element := element) (choice := choice) initialI
  have separatedAt : interpret (str.separated initial ys) separatedI input =
      SFinite.bind (interpret initial initialI input)
        (Hom.comp (SFinite.extend (Hom.comp (SFinite.extend (Hom.comp (interpret str.finish ready.finish)
              (Space.pair (Hom.identity _) (Hom.constant _ _ input))))
            (Fold.rest str.traceStep ready.toReady.traceStep input (interpret ys ysI input))))
          (Hom.comp (SFinite.unit _)
            (Space.pair (Hom.identity (space state))
              (Hom.constant _ (space (.list (Entry element state choice))) [])))) := by
    rw [show interpret (str.separated initial ys) separatedI input = _ from
        interpret_bind_sfin_apply (foldM (Recorder.traceInitial initial) str.traceStep ys) str.finish
          separatedI input,
      interpret_foldM_sfin (Recorder.traceInitial initial) str.traceStep ys traceI
        ready.toReady.traceStep ysI separatedI.1 input,
      Recorder.traceInitial_apply input initialI traceI, SFinite.bind_assoc, SFinite.bind_assoc]
  rw [interpret_foldM_sfin initial str.step ys initialI ready.step ysI interpretable input, separatedAt]
  refine SFinite.bind_congr rfl fun point => ?_
  have finished : SFinite.bind
      (Fold.rest str.traceStep ready.toReady.traceStep input (interpret ys ysI input) (point, []))
      (Hom.comp (interpret str.finish ready.finish)
        (Space.pair (Hom.identity _) (Hom.constant _ _ input))) =
      Fold.rest str.step ready.step input (interpret ys ysI input) point :=
    (trace_finish ready input _ (point, [])).trans (scoreThen_one _)
  exact finished.symm.trans (SFinite.pure_bind (point, [])
    (Hom.comp (SFinite.extend (Hom.comp (interpret str.finish ready.finish)
        (Space.pair (Hom.identity _) (Hom.constant _ _ input))))
      (Fold.rest str.traceStep ready.toReady.traceStep input (interpret ys ysI input)))).symm

end ScoreThenReturn

end RePPL.Ch.HigherOrder
