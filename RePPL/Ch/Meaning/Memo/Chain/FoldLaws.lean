module

public import RePPL.Ch.Meaning.Memo.Chain.Fold
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Fold.ScoreLaws
meta import Trust.Claim

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-!
# A table drawn before a fold, on global meanings

`MemoChain.Fold`'s table separation, read through global meanings.
`TableReady` asks each constituent to be safe everywhere, and
`table_fold_separate` proves that a block drawn before a fold whose steps
score and then return means the trace fold, then the block, then one score of
the recorded weights against it. `foldM_ofList` reads a fold over host
values as the host-list chain. The proofs are the `interpret_` forms', with
every part's safety its own argument.
-/

namespace RePPL.Ch.Meaning.Memo.Chain.FoldLaws

open Probability Probability.QuasiBorel

/-- Agreement of a renaming with an environment, variable by variable: split
the variable until each case holds by `rfl`. -/
local macro "agree" : tactic => `(tactic| repeat' first | rfl | cases ‹Syntax.Core.Var _ _›)

namespace Recorder

open Fold.Score.Recorder (traceInitial)

variable {context : Syntax.Core.Ctx} {element state choice : Syntax.Type.Ty}

theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.Ready.under
    {r : Fold.Score.Recorder context element state choice} (ready : Fold.Score.Recorder.Ready r)
    (table : Syntax.Type.Ty) : Fold.Score.Recorder.Ready (r.under table) :=
  ⟨Safe.rename _ _ ready.choose, Safe.rename _ _ ready.update⟩

/-- Beneath a table, the trace fold's steps read nothing of the table. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.rest_under
    {r : Fold.Score.Recorder context element state choice} (ready : Fold.Score.Recorder.Ready r)
    {table : Syntax.Type.Ty} (tab : (Space.Types.space table).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    ∀ (values : List (Space.Types.space element).Carrier)
      (traced : (Space.Types.space (Fold.Score.Traced element state choice)).Carrier),
      Fold.Rule.Fold.rest (r.under table).traceStep (ready.under table).traceStep (tab, input)
          values traced = Fold.Rule.Fold.rest r.traceStep ready.traceStep input values traced
  | [], _ => by simp only [Fold.Rule.Fold.rest, FirstOrder.Fold.kernel_nil_apply]
  | y :: ys, traced => by
      rw [Fold.Score.Recorder.traceRest_cons (ready.under table) (tab, input) y ys traced,
        Fold.Score.Recorder.traceRest_cons ready input y ys traced]
      refine SFinite.bind_congr ?_ fun choiceValue => ?_
      · exact Safe.Meaning.rename_at r.choose ready.choose
          (Syntax.Binding.Renaming.lift
            (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken table)))
          (ready.under table).choose (y, traced.1, tab, input) (y, traced.1, input)
          fun boundVar => by agree
      · show Fold.Rule.Fold.rest (r.under table).traceStep (ready.under table).traceStep
            (tab, input) ys
            (Fold.Score.Recorder.recorded (ready.under table) (tab, input) y traced.1 traced.2
              choiceValue) =
          Fold.Rule.Fold.rest r.traceStep ready.traceStep input ys
            (Fold.Score.Recorder.recorded ready input y traced.1 traced.2 choiceValue)
        rw [rest_under ready tab input ys]
        refine congrArg (Fold.Rule.Fold.rest r.traceStep ready.traceStep input ys) ?_
        rw [Fold.Score.Recorder.recorded_apply, Fold.Score.Recorder.recorded_apply]
        refine Prod.ext ?_ rfl
        exact Safe.Meaning.rename_at r.update ready.update
          (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.lift
            (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken table))))
          (ready.under table).update (choiceValue, y, traced.1, tab, input)
          (choiceValue, y, traced.1, input) fun boundVar => by agree

/-- Beneath a table, the trace fold has the law of the trace fold without it. -/
theorem _root_.RePPL.Ch.Meaning.Fold.Score.Recorder.trace_under
    {r : Fold.Score.Recorder context element state choice} (ready : Fold.Score.Recorder.Ready r)
    {table : Syntax.Type.Ty} {start : Syntax.Core.Code context .sfin state}
    {ys : Syntax.Core.Val context (.list element)} (startSafe : Safe start Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ)
    (underSafe : Safe
      (Syntax.Core.Code.foldM (traceInitial (start.weaken table)) (r.under table).traceStep
        (ys.weaken table))
      Measure.Set.univ)
    (plainSafe : Safe (Syntax.Core.Code.foldM (traceInitial start) r.traceStep ys)
      Measure.Set.univ)
    (tab : (Space.Types.space table).Carrier) (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning
        (Syntax.Core.Code.foldM (traceInitial (start.weaken table)) (r.under table).traceStep
          (ys.weaken table))
        underSafe (tab, input) =
      Safe.Meaning.meaning (Syntax.Core.Code.foldM (traceInitial start) r.traceStep ys)
        plainSafe input := by
  have startAt : Safe.Meaning.meaning (start.weaken table) (Safe.rename _ _ startSafe)
        (tab, input) = Safe.Meaning.meaning start startSafe input :=
    Safe.Meaning.rename_at start startSafe (Syntax.Binding.Renaming.weaken table) _ _ _ fun _ => rfl
  have ysAt : Safe.Meaning.meaning (ys.weaken table) (Safe.rename _ _ ysSafe) (tab, input) =
      Safe.Meaning.meaning ys ysSafe input :=
    Safe.Meaning.rename_at ys ysSafe (Syntax.Binding.Renaming.weaken table) _ _ _ fun _ => rfl
  rw [Fold.Laws.foldM_sfin_apply (traceInitial (start.weaken table)) (r.under table).traceStep
      (ys.weaken table) underSafe
      (Fold.Score.Recorder.traceInitial_safe (Safe.rename _ _ startSafe))
      (ready.under table).traceStep (Safe.rename _ _ ysSafe),
    Fold.Laws.foldM_sfin_apply (traceInitial start) r.traceStep ys plainSafe
      (Fold.Score.Recorder.traceInitial_safe startSafe) ready.traceStep ysSafe,
    Fold.Score.Recorder.traceInitial_apply (context := table :: context)
      (initial := start.weaken table) (tab, input) (Safe.rename _ _ startSafe)
      (Fold.Score.Recorder.traceInitial_safe (Safe.rename _ _ startSafe)),
    Fold.Score.Recorder.traceInitial_apply input startSafe
      (Fold.Score.Recorder.traceInitial_safe startSafe),
    startAt, ysAt]
  exact SFinite.bind_congr rfl fun point => Fold.Score.Recorder.rest_under ready tab input _ point

end Recorder

section Table

variable {context : Syntax.Core.Ctx} {table element state choice observed : Syntax.Type.Ty}

theorem observeImages_safe :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (state :: table :: context) ty),
      Safe
        (Fold.observeImages (context := context) (table := table) (element := element)
          (state := state) (choice := choice) boundVar)
        Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.var _
  | _, .tail (.tail _) => Safe.var _

/-- The observation's images read the state from the traced pair beneath the
table and the score's unit. -/
theorem observeImages_agree (unitValue : (Space.Types.space .unit).Carrier)
    (tab : (Space.Types.space table).Carrier)
    (traced : (Space.Types.space (Fold.Score.Traced element state choice)).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (state :: table :: context) ty),
      Safe.Meaning.meaning (Fold.observeImages (element := element) (choice := choice) boundVar)
          (observeImages_safe boundVar) (unitValue, tab, traced, input) =
        Space.Types.lookup boundVar (traced.1, tab, input)
  | _, .head =>
      ((Safe.Rules.projectFirst_apply _ _ (Safe.var _) _).trans
          (congrArg Prod.fst (Safe.Values.var_apply _ _ _))).trans
        rfl
  | _, .tail .head => Safe.Values.var_apply _ _ _
  | _, .tail (.tail _) => Safe.Values.var_apply _ _ _

/-- The parts a table separation reads, each safe everywhere. -/
structure TableReady (block : Syntax.Core.Code context .prob table) (start : Syntax.Core.Code context .sfin state)
    (r : Fold.Score.Recorder context element state choice)
    (weight : Syntax.Core.Val (choice :: element :: state :: table :: context) (.real .nonneg))
    (observe : Syntax.Core.Val (state :: table :: context) observed) (ys : Syntax.Core.Val context (.list element)) :
    Prop where
  block : Safe block Measure.Set.univ
  start : Safe start Measure.Set.univ
  recorder : Fold.Score.Recorder.Ready r
  weight : Safe weight Measure.Set.univ
  observe : Safe observe Measure.Set.univ
  ys : Safe ys Measure.Set.univ

variable {block : Syntax.Core.Code context .prob table}
  {start : Syntax.Core.Code context .sfin state}
  {r : Fold.Score.Recorder context element state choice}
  {weight : Syntax.Core.Val (choice :: element :: state :: table :: context) (.real .nonneg)}
  {observe : Syntax.Core.Val (state :: table :: context) observed}
  {ys : Syntax.Core.Val context (.list element)}

theorem TableReady.step (ready : TableReady block start r weight observe ys) :
    Fold.Score.ScoreThenReturn.Ready (Fold.tableStep r weight) :=
  { toReady := ready.recorder.under table, weight := ready.weight }

theorem TableReady.returned (ready : TableReady block start r weight observe ys) :
    Safe
      (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret (observe.subst Fold.observeImages)) :
        Syntax.Core.Code (.unit :: table :: Fold.Score.Traced element state choice :: context) .sfin
          observed)
      Measure.Set.univ :=
  Safe.lift (Safe.ret (Safe.subst _ _ observeImages_safe ready.observe))

theorem TableReady.score (ready : TableReady block start r weight observe ys) :
    Safe (Fold.tableScore r weight observe) Measure.Set.univ :=
  Safe.bind (Safe.score (Safe.rename _ _ ready.step.traceWeight)) ready.returned

/-- The fold beneath the drawn table. -/
theorem TableReady.fold (ready : TableReady block start r weight observe ys) :
    Safe
      (Syntax.Core.Code.foldM (start.weaken table) (Fold.tableStep r weight).step
        (ys.weaken table))
      Measure.Set.univ :=
  Fold.Rule.Fold.foldM_safe (Safe.rename _ _ ready.start) ready.step.step (Safe.rename _ _ ready.ys)

/-- The fold, then the observation, beneath the drawn table. -/
theorem TableReady.sourceBody (ready : TableReady block start r weight observe ys) :
    Safe
      (Syntax.Core.Phrase.bind (left := .sfin) (right := .sfin)
        (Syntax.Core.Code.foldM (start.weaken table) (Fold.tableStep r weight).step
          (ys.weaken table))
        (.lift (.ret observe)))
      Measure.Set.univ :=
  Safe.bind ready.fold (Safe.lift (Safe.ret ready.observe))

theorem TableReady.source (ready : TableReady block start r weight observe ys) :
    Safe (Fold.tableSource block start r weight observe ys) Measure.Set.univ :=
  Safe.bind ready.block ready.sourceBody

/-- The trace fold, which never sees the table. -/
theorem TableReady.trace (ready : TableReady block start r weight observe ys) :
    Safe (Syntax.Core.Code.foldM (Fold.Score.Recorder.traceInitial start) r.traceStep ys)
      Measure.Set.univ :=
  Fold.Rule.Fold.foldM_safe (Fold.Score.Recorder.traceInitial_safe ready.start)
    ready.recorder.traceStep ready.ys

/-- The block drawn after the trace, then the score. -/
theorem TableReady.targetBody (ready : TableReady block start r weight observe ys) :
    Safe
      (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) (block.weaken _)
        (Fold.tableScore r weight observe))
      Measure.Set.univ :=
  Safe.bind (Safe.rename _ _ ready.block) ready.score

theorem TableReady.target (ready : TableReady block start r weight observe ys) :
    Safe (Fold.tableTarget block start r weight observe ys) Measure.Set.univ :=
  Safe.bind ready.trace ready.targetBody

/-- The table's score at a drawn table and a traced state. -/
theorem tableScore_apply (ready : TableReady block start r weight observe ys)
    (tab : (Space.Types.space table).Carrier)
    (traced : (Space.Types.space (Fold.Score.Traced element state choice)).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Fold.tableScore r weight observe) ready.score (tab, traced, input) =
      Fold.Score.ScoreThenReturn.scoreThen
        (Fold.Score.ScoreThenReturn.recordWeight ready.step (tab, input) traced.2)
        (SFinite.pure _ (Safe.Meaning.meaning observe ready.observe (traced.1, tab, input))) := by
  refine (Fold.Laws.bind_sfin_everywhere _ (.lift (.ret (observe.subst Fold.observeImages)))
      ready.score (Safe.score (Safe.rename _ _ ready.step.traceWeight)) ready.returned
      (tab, traced, input)).trans
    ?_
  refine SFinite.bind_congr
    ((Safe.Rules.score_apply _ _ (Safe.rename _ _ ready.step.traceWeight) _).trans
      (congrArg Space.Primitive.scoreValue.toFun ?_))
    fun unitValue => ?_
  · refine (Safe.Meaning.rename_at (Fold.tableStep r weight).traceWeight ready.step.traceWeight
        Space.Laws.swap (Safe.rename _ _ ready.step.traceWeight) (tab, traced, input)
        (traced, tab, input) (Space.Laws.swap_agreement tab traced input)).trans
      ?_
    exact Fold.Score.ScoreThenReturn.traceWeight_apply ready.step (tab, input) traced
  · show Safe.Meaning.meaning (.lift (.ret (observe.subst Fold.observeImages))) ready.returned
        (unitValue, tab, traced, input) =
      SFinite.pure _ (Safe.Meaning.meaning observe ready.observe (traced.1, tab, input))
    refine (Safe.Meaning.lift_ret_at _ _ _).trans (congrArg (SFinite.pure _) ?_)
    exact Safe.Meaning.subst_at observe ready.observe Fold.observeImages observeImages_safe _ _ _
      (observeImages_agree unitValue tab traced input)

/-- A block drawn before a fold whose steps score and then return moves past
the fold: the trace fold runs first, then the block, then one score of the
recorded weights against the block. -/
@[trust_claim] theorem table_fold_separate (ready : TableReady block start r weight observe ys)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Fold.tableSource block start r weight observe ys) ready.source input =
      Safe.Meaning.meaning (Fold.tableTarget block start r weight observe ys) ready.target
        input := by
  have sourceAt : Safe.Meaning.meaning (Fold.tableSource block start r weight observe ys)
        ready.source input =
      SFinite.bind (SFinite.ofProbability (Safe.Meaning.meaning block ready.block input))
        (Hom.comp
          (Hom.comp (Space.Monad.Laws.embed .sfin _)
            (Safe.Meaning.meaning
              (Syntax.Core.Phrase.bind (left := .sfin) (right := .sfin)
                (Syntax.Core.Code.foldM (start.weaken table) (Fold.tableStep r weight).step
                  (ys.weaken table))
                (.lift (.ret observe)))
              ready.sourceBody))
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) :=
    Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin) block _ ready.source
      ready.block ready.sourceBody input
  have targetAt : Safe.Meaning.meaning (Fold.tableTarget block start r weight observe ys)
        ready.target input =
      SFinite.bind
        (Safe.Meaning.meaning
          (Syntax.Core.Code.foldM (Fold.Score.Recorder.traceInitial start) r.traceStep ys)
          ready.trace input)
        (Hom.comp
          (Safe.Meaning.meaning
            (Syntax.Core.Phrase.bind (left := .prob) (right := .sfin) (block.weaken _)
              (Fold.tableScore r weight observe))
            ready.targetBody)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) :=
    Fold.Laws.bind_sfin_everywhere _ _ ready.target ready.trace ready.targetBody input
  rw [sourceAt, targetAt]
  refine Space.Laws.bind_exchange _ _
    (Hom.comp (Safe.Meaning.meaning (Fold.tableScore r weight observe) ready.score)
      (Space.pair (Space.first _ _)
        (Space.pair (Space.second _ _) (Hom.constant _ (Space.Types.environment context) input))))
    _ _ (fun tab => ?_) (fun traced => ?_)
  · -- Beneath a drawn table: separate the fold, then read its trace without the table.
                                                                                       have underSafe :
                                                                                           Safe
                                                                                               (Syntax.Core.Code.foldM
                                                                                                 (Fold.Score.Recorder.traceInitial
                                                                                                   (start.weaken
                                                                                                     table))
                                                                                                 (r.under
                                                                                                   table).traceStep
                                                                                                 (ys.weaken
                                                                                                   table))
                                                                                               Measure.Set.univ :=
                                                                                         Fold.Rule.Fold.foldM_safe
                                                                                           (Fold.Score.Recorder.traceInitial_safe
                                                                                             (Safe.rename
                                                                                               _ _
                                                                                               ready.start))
                                                                                           ready.step.toReady.traceStep
                                                                                           (Safe.rename
                                                                                             _ _
                                                                                             ready.ys)
                                                                                       have separatedSafe :
                                                                                           Safe
                                                                                               ((Fold.tableStep
                                                                                                   r
                                                                                                   weight).separated
                                                                                                 (start.weaken
                                                                                                   table)
                                                                                                 (ys.weaken
                                                                                                   table))
                                                                                               Measure.Set.univ :=
                                                                                         Safe.bind
                                                                                           underSafe
                                                                                           ready.step.finish
                                                                                       have separatedAt :=
                                                                                         Fold.Score.ScoreThenReturn.foldM_separate
                                                                                           (Fold.tableStep
                                                                                             r
                                                                                             weight)
                                                                                           ready.step
                                                                                           (start.weaken
                                                                                             table)
                                                                                           (ys.weaken
                                                                                             table)
                                                                                           (Safe.rename
                                                                                             _ _
                                                                                             ready.start)
                                                                                           (Safe.rename
                                                                                             _ _
                                                                                             ready.ys)
                                                                                           ready.fold
                                                                                           separatedSafe
                                                                                           (tab,
                                                                                             input)
                                                                                       have traceAt :=
                                                                                         Fold.Score.Recorder.trace_under
                                                                                           ready.recorder
                                                                                           ready.start
                                                                                           ready.ys
                                                                                           underSafe
                                                                                           ready.trace
                                                                                           tab input
                                                                                       refine (Fold.Laws.bind_sfin_everywhere
                                                                                           _ _
                                                                                           ready.sourceBody
                                                                                           ready.fold
                                                                                           (Safe.lift
                                                                                             (Safe.ret
                                                                                               ready.observe))
                                                                                           (tab,
                                                                                             input)).trans
                                                                                         ?_
                                                                                       have separatedBind :
                                                                                           Safe.Meaning.meaning
                                                                                                 ((Fold.tableStep
                                                                                                     r
                                                                                                     weight).separated
                                                                                                   (start.weaken
                                                                                                     table)
                                                                                                   (ys.weaken
                                                                                                     table))
                                                                                                 separatedSafe
                                                                                                 (tab,
                                                                                                   input) =
                                                                                               SFinite.bind
                                                                                                 (Safe.Meaning.meaning
                                                                                                   _
                                                                                                   underSafe
                                                                                                   (tab,
                                                                                                     input))
                                                                                                 (Hom.comp
                                                                                                   (Safe.Meaning.meaning
                                                                                                     _
                                                                                                     ready.step.finish)
                                                                                                   (Space.pair
                                                                                                     (Hom.identity
                                                                                                       _)
                                                                                                     (Hom.constant
                                                                                                       _
                                                                                                       _
                                                                                                       (tab,
                                                                                                         input)))) :=
                                                                                         Fold.Laws.bind_sfin_everywhere
                                                                                           _ _
                                                                                           separatedSafe
                                                                                           underSafe
                                                                                           ready.step.finish
                                                                                           (tab,
                                                                                             input)
                                                                                       rw [separatedAt,
                                                                                         separatedBind,
                                                                                         traceAt,
                                                                                         SFinite.bind_assoc]
                                                                                       refine SFinite.bind_congr
                                                                                         rfl
                                                                                         fun traced =>
                                                                                           ?_
                                                                                       show SFinite.bind
                                                                                           (Safe.Meaning.meaning
                                                                                             (Fold.tableStep
                                                                                               r
                                                                                               weight).finish
                                                                                             ready.step.finish
                                                                                             (traced,
                                                                                               tab,
                                                                                               input))
                                                                                           (Hom.comp
                                                                                             (Safe.Meaning.meaning
                                                                                               (Syntax.Core.Phrase.lift
                                                                                                 (Syntax.Core.Phrase.ret
                                                                                                   observe))
                                                                                               (Safe.lift
                                                                                                 (Safe.ret
                                                                                                   ready.observe)))
                                                                                             (Space.pair
                                                                                               (Hom.identity
                                                                                                 _)
                                                                                               (Hom.constant
                                                                                                 _ _
                                                                                                 (tab,
                                                                                                   input)))) =
                                                                                         Safe.Meaning.meaning
                                                                                           (Fold.tableScore
                                                                                             r
                                                                                             weight
                                                                                             observe)
                                                                                           ready.score
                                                                                           (tab,
                                                                                             traced,
                                                                                             input)
                                                                                       rw [Fold.Score.ScoreThenReturn.finish_apply
                                                                                           ready.step
                                                                                           (tab,
                                                                                             input)
                                                                                           traced,
                                                                                         tableScore_apply
                                                                                           ready tab
                                                                                           traced,
                                                                                         Fold.Score.ScoreThenReturn.scoreThen,
                                                                                         Fold.Score.ScoreThenReturn.scoreThen,
                                                                                         SFinite.bind_assoc]
                                                                                       refine SFinite.bind_congr
                                                                                         rfl
                                                                                         fun _ => ?_
                                                                                       show SFinite.bind
                                                                                           (SFinite.pure
                                                                                             _
                                                                                             traced.1)
                                                                                           (Hom.comp
                                                                                             (Safe.Meaning.meaning
                                                                                               (Syntax.Core.Phrase.lift
                                                                                                 (Syntax.Core.Phrase.ret
                                                                                                   observe))
                                                                                               (Safe.lift
                                                                                                 (Safe.ret
                                                                                                   ready.observe)))
                                                                                             (Space.pair
                                                                                               (Hom.identity
                                                                                                 _)
                                                                                               (Hom.constant
                                                                                                 _ _
                                                                                                 (tab,
                                                                                                   input)))) =
                                                                                         SFinite.pure
                                                                                           _
                                                                                           (Safe.Meaning.meaning
                                                                                             observe
                                                                                             ready.observe
                                                                                             (traced.1,
                                                                                               tab,
                                                                                               input))
                                                                                       rw [SFinite.pure_bind]
                                                                                       exact Safe.Meaning.lift_ret_at
                                                                                         observe
                                                                                         (Safe.lift
                                                                                           (Safe.ret
                                                                                             ready.observe))
                                                                                         (traced.1,
                                                                                           tab,
                                                                                           input)
  · -- Beneath a traced state: the weakened block draws the table.
                                                                  refine (Safe.Meaning.bind_embed_everywhere
                                                                      (left := .prob)
                                                                      (right := .sfin)
                                                                      (block.weaken _)
                                                                      (Fold.tableScore r weight
                                                                        observe)
                                                                      ready.targetBody
                                                                      (Safe.rename _ _ ready.block)
                                                                      ready.score
                                                                      (traced, input)).trans
                                                                    ?_
                                                                  exact SFinite.bind_congr
                                                                    (congrArg SFinite.ofProbability
                                                                      (Safe.Meaning.rename_at block
                                                                        ready.block
                                                                        (Syntax.Binding.Renaming.weaken
                                                                          _)
                                                                        _ _ _ fun _ => rfl))
                                                                    fun _ => rfl

end Table

/-! ### Lane B's form: a pure read at the choice's key -/

section Block

variable {context : Syntax.Core.Ctx} {table key aux value element state observed : Syntax.Type.Ty}

theorem keyImages_safe :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (key :: table :: context) ty),
      Safe (Fold.keyImages (aux := aux) (element := element) (state := state) boundVar)
        Measure.Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail .head => Safe.var _
  | _, .tail (.tail _) => Safe.var _

/-- Lane B's table-block separation: a block drawn before the fold, read
through a pure `rd` at each choice's key, moves past the fold. -/
@[trust_claim] theorem fold_separate_block (block : Syntax.Core.Code context .prob table)
    (rd : Syntax.Core.Val (key :: table :: context) value)
    (start : Syntax.Core.Code context .sfin state)
    (choose : Syntax.Core.Code (element :: state :: context) .sfin (.product key aux))
    (w : Syntax.Core.Val (value :: .product key aux :: element :: state :: context) (.real .nonneg))
    (u : Syntax.Core.Val (.product key aux :: element :: state :: context) state)
    (observe : Syntax.Core.Val (state :: table :: context) observed)
    (ys : Syntax.Core.Val context (.list element))
    (ready : TableReady block start ⟨choose, u⟩ (Fold.blockWeight rd w) observe ys)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning
        (Fold.tableSource block start ⟨choose, u⟩ (Fold.blockWeight rd w) observe ys) ready.source
        input =
      Safe.Meaning.meaning
        (Fold.tableTarget block start ⟨choose, u⟩ (Fold.blockWeight rd w) observe ys) ready.target
        input :=
  table_fold_separate ready input

/-- The memo instance: a memo table drawn before the fold, read at each
choice's key. -/
@[trust_claim] theorem memo_fold_separate (keyed : Syntax.Core.Key key)
    (body : Syntax.Core.Code (key :: context) .prob value)
    (start : Syntax.Core.Code context .sfin state)
    (choose : Syntax.Core.Code (element :: state :: context) .sfin (.product key aux))
    (w : Syntax.Core.Val (value :: .product key aux :: element :: state :: context) (.real .nonneg))
    (u : Syntax.Core.Val (.product key aux :: element :: state :: context) state)
    (observe : Syntax.Core.Val (state :: .arrow key value :: context) observed)
    (ys : Syntax.Core.Val context (.list element))
    (ready : TableReady (Syntax.Core.Phrase.mem keyed body) start ⟨choose, u⟩
      (Fold.blockWeight (.app (.var (.tail .head)) (.var .head)) w) observe ys)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning
        (Fold.tableSource (Syntax.Core.Phrase.mem keyed body) start ⟨choose, u⟩
          (Fold.blockWeight (.app (.var (.tail .head)) (.var .head)) w) observe ys)
        ready.source input =
      Safe.Meaning.meaning
        (Fold.tableTarget (Syntax.Core.Phrase.mem keyed body) start ⟨choose, u⟩
          (Fold.blockWeight (.app (.var (.tail .head)) (.var .head)) w) observe ys)
        ready.target input :=
  table_fold_separate ready input

end Block

/-! ### Host lists

A fold over a runtime list that holds host values is the host-list chain
`chainCode` that `MemoChain` runs, when the step at each value is the host
step at that value. -/

section Host

variable {context : Syntax.Core.Ctx} {element state : Syntax.Type.Ty} {input : Type}

theorem rest_chainCode (step : Syntax.Core.Code (element :: state :: context) .sfin state)
    (stepSafe : Safe step Measure.Set.univ) (value : input → Syntax.Core.Val context element)
    (hostStep : input → Syntax.Core.Code (state :: context) .sfin state)
    (point : (Space.Types.environment context).Carrier) :
    ∀ (inputs : List input) (valuesSafe : ∀ y ∈ inputs.map value, Safe y Measure.Set.univ)
      (hostSafe : ∀ y ∈ inputs, Safe (hostStep y) Measure.Set.univ)
      (_ : ∀ y (member : y ∈ inputs) state,
        Safe.Meaning.meaning step stepSafe
            (Safe.Meaning.meaning (value y) (valuesSafe _ (List.mem_map_of_mem member)) point,
              state, point) = Safe.Meaning.meaning (hostStep y) (hostSafe y member) (state, point))
      (initial : Syntax.Core.Code context .sfin state) (initialSafe : Safe initial Measure.Set.univ)
      (chainSafe : Safe (FirstOrder.MemoCache.chainCode hostStep inputs initial) Measure.Set.univ),
      Safe.Meaning.meaning (FirstOrder.MemoCache.chainCode hostStep inputs initial) chainSafe
          point =
        SFinite.bind (Safe.Meaning.meaning initial initialSafe point)
          (Fold.Rule.Fold.rest step stepSafe point
            (FirstOrder.List.decode (Safe.Meaning.meaning
              (FirstOrder.Fold.ofList (inputs.map value)) (Fold.Laws.Fold.ofList_safe valuesSafe)
              point))) := by
  intro inputs valuesSafe hostSafe stepEq initial initialSafe chainSafe
  -- The chain carries the context beside the state; the fold's kernel does not.
  let atPoint : Hom (Space.Types.space state)
      (SFinite.object (Space.Types.environment (state :: context))) :=
    Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ point))
  let dropPoint : Hom (Space.Types.environment (state :: context))
      (SFinite.object (Space.Types.space state)) := Hom.comp (SFinite.unit _) (Space.first _ _)
  have fused :=
    FirstOrder.Fold.kernel_fusion atPoint
      (fun y : {y : input // y ∈ inputs} => Cache.chainStep (hostStep y.1) (hostSafe y.1 y.2))
      (fun y : {y : input // y ∈ inputs} =>
        Fold.Rule.Fold.stepKernel step stepSafe point
          (Safe.Meaning.meaning (value y.1) (valuesSafe _ (List.mem_map_of_mem y.2)) point))
      inputs.attach fun y _ s => by
        refine Eq.trans ?_
          (SFinite.pure_bind (domain := Space.Types.environment (state :: context)) (s, point)
            _).symm
        refine Eq.trans ?_ ((SFinite.bind_unit _).symm.trans (Cache.chainStep_apply _ _ _ _)).symm
        show SFinite.bind
            (Space.Monad.Laws.embed .sfin (Space.Types.space state)
              (Safe.Meaning.meaning step stepSafe
                (Safe.Meaning.meaning (value y.1) (valuesSafe _ (List.mem_map_of_mem y.2)) point, s,
                  point)))
            atPoint = _
        rw [stepEq y.1 y.2 s]
        exact SFinite.bind_congr rfl fun _ => rfl
  have listed : Fold.Rule.Fold.rest step stepSafe point
        (FirstOrder.List.decode (Safe.Meaning.meaning (FirstOrder.Fold.ofList (inputs.map value))
          (Fold.Laws.Fold.ofList_safe valuesSafe) point)) =
      FirstOrder.Fold.kernel
        (fun y : {y : input // y ∈ inputs} =>
          Fold.Rule.Fold.stepKernel step stepSafe point
            (Safe.Meaning.meaning (value y.1) (valuesSafe _ (List.mem_map_of_mem y.2)) point))
        inputs.attach := by
    rw [Fold.Laws.Fold.ofList_map_apply value point inputs valuesSafe,
      FirstOrder.List.decode_encode]
    exact FirstOrder.Fold.kernel_map _ _ _
  refine (SFinite.bind_unit _).symm.trans ?_
  refine (SFinite.bind_congr
      (right := Hom.comp dropPoint (Space.pair (Hom.identity _) (Hom.constant _ _ point))) rfl
      fun _ => rfl).trans
    ?_
  refine (Cache.chainCode_kernel hostStep dropPoint point inputs hostSafe initial initialSafe
      chainSafe).trans
    ?_
  refine SFinite.bind_congr rfl fun s => ?_
  refine Eq.trans ?_ (congrArg (fun kernel => kernel s) listed).symm
  show SFinite.bind (Cache.chainKernel hostStep inputs hostSafe (s, point)) dropPoint = _
  rw [Cache.chainKernel_attach]
  refine (congrArg (SFinite.bind · dropPoint)
      ((SFinite.pure_bind (domain := Space.Types.environment (state :: context)) (s, point)
          _).symm.trans
        (fused s).symm)).trans
    ?_
  rw [SFinite.bind_assoc]
  exact (SFinite.bind_congr (right := SFinite.unit _) rfl fun _ => SFinite.pure_bind _ _).trans
    (SFinite.bind_unit _)

/-- A fold over host values is the host-list chain of the host steps. -/
@[trust_claim] theorem foldM_ofList (initial : Syntax.Core.Code context .sfin state)
    (step : Syntax.Core.Code (element :: state :: context) .sfin state)
    (value : input → Syntax.Core.Val context element)
    (hostStep : input → Syntax.Core.Code (state :: context) .sfin state) (inputs : List input)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (valuesSafe : ∀ y ∈ inputs.map value, Safe y Measure.Set.univ)
    (hostSafe : ∀ y ∈ inputs, Safe (hostStep y) Measure.Set.univ)
    (point : (Space.Types.environment context).Carrier)
    (stepEq : ∀ y (member : y ∈ inputs) state,
      Safe.Meaning.meaning step stepSafe
          (Safe.Meaning.meaning (value y) (valuesSafe _ (List.mem_map_of_mem member)) point, state,
            point) = Safe.Meaning.meaning (hostStep y) (hostSafe y member) (state, point))
    (safe : Safe
      (Syntax.Core.Code.foldM initial step (FirstOrder.Fold.ofList (inputs.map value)))
      Measure.Set.univ)
    (chainSafe : Safe (FirstOrder.MemoCache.chainCode hostStep inputs initial) Measure.Set.univ) :
    Safe.Meaning.meaning
        (Syntax.Core.Code.foldM initial step (FirstOrder.Fold.ofList (inputs.map value))) safe
        point =
      Safe.Meaning.meaning (FirstOrder.MemoCache.chainCode hostStep inputs initial) chainSafe
        point :=
  (Fold.Laws.foldM_sfin_apply initial step _ safe initialSafe stepSafe
      (Fold.Laws.Fold.ofList_safe valuesSafe) point).trans
    (rest_chainCode step stepSafe value hostStep point inputs valuesSafe hostSafe stepEq initial
      initialSafe chainSafe).symm

end Host

end RePPL.Ch.Meaning.Memo.Chain.FoldLaws
