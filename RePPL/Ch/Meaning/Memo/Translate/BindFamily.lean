module

public import RePPL.Ch.Meaning.Memo.Translate.Execution

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.BindFamily

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

variable {carried : Carried} {storeTy : Ty}

theorem instantiate_at {context : Ctx} {bound : Ty} {judgment : Judgment}
    (first : Val context bound) (rest : Phrase (bound :: context) judgment)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (rest.instantiate first) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (rest.instantiate first) safe input =
      Safe.Meaning.meaning rest restSafe (Safe.Meaning.meaning first firstSafe input, input) :=
  Safe.Meaning.subst_at rest restSafe _ (Safe.Equations.single_images first firstSafe) safe input _
    (Safe.Equations.single_at first firstSafe input)

theorem instantiate_family {context : Ctx} {bound : Ty} {judgment : Judgment}
    (first : Val context bound) (rest : Phrase (bound :: context) judgment)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (rest.instantiate first) Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom.comp (Safe.Meaning.meaning (rest.instantiate first) safe) family =
      Hom.comp (Safe.Meaning.meaning rest restSafe)
        (Space.pair (Hom.comp (Safe.Meaning.meaning first firstSafe) family) family) :=
  Hom.ext fun table => instantiate_at first rest firstSafe restSafe safe (family table)

noncomputable def sourceEnvironment {context : Ctx} {bound : Ty}
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom (Space.product (Sound.TableSpace carried) (Space.Types.space bound))
      (Space.Types.environment (bound :: context)) :=
  Space.pair (Space.second _ _) (Hom.comp family (Space.first _ _))

noncomputable def sourceValueRest {context : Ctx} {bound ty : Ty}
    (rest : Val (bound :: context) ty) (safe : Safe rest Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom (Space.product (Sound.TableSpace carried) (Space.Types.space bound))
      (SFinite.object (Space.Types.space ty)) :=
  Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning rest safe) (sourceEnvironment family))

noncomputable def sourceCodeRest {context : Ctx} {bound ty : Ty} {grade : Grade}
    (rest : Code (bound :: context) grade ty) (safe : Safe rest Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom (Space.product (Sound.TableSpace carried) (Space.Types.space bound))
      (SFinite.object (Space.Types.space ty)) :=
  Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning rest safe) (sourceEnvironment family))

theorem sourceValueRest_at {context : Ctx} {bound ty : Ty}
    (rest : Val (bound :: context) ty) (safe : Safe rest Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context))
    (value : Hom (Sound.TableSpace carried) (Space.Types.space bound)) :
    Hom.comp (sourceValueRest rest safe family) (Space.pair (Hom.identity _) value) =
      Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning rest safe) (Space.pair value family)) :=
  Hom.ext fun _ => rfl

theorem sourceCodeRest_at {context : Ctx} {bound ty : Ty} {grade : Grade}
    (rest : Code (bound :: context) grade ty) (safe : Safe rest Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context))
    (value : Hom (Sound.TableSpace carried) (Space.Types.space bound)) :
    Hom.comp (sourceCodeRest rest safe family) (Space.pair (Hom.identity _) value) =
      Hom.comp (Space.Monad.Laws.embed grade _)
        (Hom.comp (Safe.Meaning.meaning rest safe) (Space.pair value family)) :=
  Hom.ext fun _ => rfl

theorem value_bind_source {context : Ctx} {bound ty : Ty}
    (first : Val context bound) (rest : Val (bound :: context) ty)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (rest.instantiate first) Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (rest.instantiate first) safe) family) =
      SFinite.bindContext (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning first firstSafe) family))
        (sourceValueRest rest restSafe family) := by
  refine Hom.ext fun table => ?_
  rw [SFinite.bindContext_apply]
  change SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning (rest.instantiate first) safe (family table)) =
    SFinite.bind (SFinite.pure (Space.Types.space bound) (Safe.Meaning.meaning first firstSafe (family table))) _
  rw [SFinite.pure_bind]
  exact congrArg (SFinite.unit (Space.Types.space ty)).toFun
    (instantiate_at first rest firstSafe restSafe safe (family table))

theorem bindCode_source {context : Ctx} {bound ty : Ty} {grade : Grade}
    (first : Val context bound) (rest : Code (bound :: context) grade ty)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (rest.instantiate first) Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom.comp (Space.Monad.Laws.embed grade _) (Hom.comp (Safe.Meaning.meaning (rest.instantiate first) safe) family) =
      SFinite.bindContext (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning first firstSafe) family))
        (sourceCodeRest rest restSafe family) := by
  refine Hom.ext fun table => ?_
  rw [SFinite.bindContext_apply]
  change Space.Monad.Laws.embed grade (Space.Types.space ty)
      (Safe.Meaning.meaning (rest.instantiate first) safe (family table)) =
    SFinite.bind (SFinite.pure (Space.Types.space bound) (Safe.Meaning.meaning first firstSafe (family table))) _
  rw [SFinite.pure_bind]
  exact congrArg (Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun
    (instantiate_at first rest firstSafe restSafe safe (family table))

theorem bind_source {context : Ctx} {bound ty : Ty} {left right : Grade}
    (first : Code context left bound) (rest : Code (bound :: context) right ty)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (Phrase.bind first rest) Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment context)) :
    Hom.comp (Space.Monad.Laws.embed (left.join right) _)
        (Hom.comp (Safe.Meaning.meaning (Phrase.bind first rest) safe) family) =
      SFinite.bindContext
        (Hom.comp (Space.Monad.Laws.embed left _) (Hom.comp (Safe.Meaning.meaning first firstSafe) family))
        (sourceCodeRest rest restSafe family) := by
  refine Hom.ext fun table => ?_
  rw [SFinite.bindContext_apply]
  exact Safe.Meaning.bind_embed_everywhere first rest safe firstSafe restSafe (family table)

noncomputable def valueRun {context : Ctx} {ty : Ty} :
    (effect : Effect) → (value : Evaluation storeTy effect context ty) → Execution.valueSafe effect value →
      (Space.Types.environment context).Carrier →
        Hom (Sound.StoreSpace storeTy) (SFinite.object (Space.product (Space.Types.space ty) (Sound.StoreSpace storeTy)))
  | .pure, value, safe, input =>
      Hom.comp (SFinite.unit _) (Space.pairLeft _ _ (Execution.valueAt (storeTy := storeTy) .pure value safe input))
  | .reads, value, safe, input =>
      Hom.comp (Space.Monad.Laws.embed .prob _) (Execution.valueAt .reads value safe input)

noncomputable def codeRun {context : Ctx} {ty : Ty} {grade : Grade} :
    (effect : Effect) →
      (code : Code (PassedContext storeTy effect context) grade (PassedResult storeTy effect ty)) →
      Safe code Measure.Set.univ → (Space.Types.environment context).Carrier →
        Hom (Sound.StoreSpace storeTy) (SFinite.object (Space.product (Space.Types.space ty) (Sound.StoreSpace storeTy)))
  | .pure, code, safe, input =>
      PureSquare.keepLaw ((Space.Monad.Laws.embed grade _).toFun (Execution.codeAt .pure code safe input))
  | .reads, code, safe, input =>
      Hom.comp (Space.Monad.Laws.embed grade _) (Execution.codeAt .reads code safe input)

noncomputable def valueRestRun {context : Ctx} {bound ty : Ty} :
    (effect : Effect) → (value : Evaluation storeTy effect (bound :: context) ty) →
      Execution.valueSafe effect value → (Space.Types.environment context).Carrier →
        Hom (Space.product (Space.Types.space bound) (Sound.StoreSpace storeTy))
          (SFinite.object (Space.product (Space.Types.space ty) (Sound.StoreSpace storeTy)))
  | .pure, value, safe, input =>
      Hom.comp (SFinite.unit _)
        (Space.pair (Hom.comp (Safe.Meaning.meaning value safe)
          (Space.pair (Space.first _ _) (Hom.constant _ _ input))) (Space.second _ _))
  | .reads, code, safe, input =>
      Hom.comp (Space.Monad.Laws.embed .prob _)
        (Hom.comp (Safe.Meaning.meaning code safe)
          (Space.pair (Space.second _ _) (Space.pair (Space.first _ _) (Hom.constant _ _ input))))

noncomputable def codeRestRun {context : Ctx} {bound ty : Ty} {grade : Grade} :
    (effect : Effect) →
      (code : Code (PassedContext storeTy effect (bound :: context)) grade (PassedResult storeTy effect ty)) →
      Safe code Measure.Set.univ → (Space.Types.environment context).Carrier →
        Hom (Space.product (Space.Types.space bound) (Sound.StoreSpace storeTy))
          (SFinite.object (Space.product (Space.Types.space ty) (Sound.StoreSpace storeTy)))
  | .pure, code, safe, input =>
      SFinite.bindContext
        (Hom.comp (Space.Monad.Laws.embed grade _)
          (Hom.comp (Safe.Meaning.meaning code safe) (Space.pair (Space.first _ _) (Hom.constant _ _ input))))
        (Hom.comp (SFinite.unit _)
          (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))
  | .reads, code, safe, input =>
      Hom.comp (Space.Monad.Laws.embed grade _)
        (Hom.comp (Safe.Meaning.meaning code safe)
          (Space.pair (Space.second _ _) (Space.pair (Space.first _ _) (Hom.constant _ _ input))))

theorem valueRestRun_at {context : Ctx} {bound ty : Ty} (effect : Effect)
    (value : Evaluation storeTy effect (bound :: context) ty) (safe : Execution.valueSafe effect value)
    (input : (Space.Types.environment context).Carrier) (boundValue : (Space.Types.space bound).Carrier) :
    Hom.comp (valueRestRun effect value safe input) (Space.pairLeft _ _ boundValue) =
      valueRun effect value safe (boundValue, input) := by
  cases effect <;> exact Hom.ext fun _ => rfl

theorem codeRestRun_at {context : Ctx} {bound ty : Ty} {grade : Grade} (effect : Effect)
    (code : Code (PassedContext storeTy effect (bound :: context)) grade (PassedResult storeTy effect ty))
    (safe : Safe code Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (boundValue : (Space.Types.space bound).Carrier) :
    Hom.comp (codeRestRun effect code safe input) (Space.pairLeft _ _ boundValue) =
      codeRun effect code safe (boundValue, input) := by
  cases effect with
  | pure =>
      refine Hom.ext fun store => ?_
      change codeRestRun (storeTy := storeTy) .pure code safe input (boundValue, store) = codeRun (storeTy := storeTy) .pure code safe (boundValue, input) store
      rw [show codeRestRun (storeTy := storeTy) .pure code safe input (boundValue, store) = _ from SFinite.bindContext_apply _ _ _]
      unfold codeRun PureSquare.keepLaw
      rw [SFinite.bindContext_apply]
      rfl
  | reads => exact Hom.ext fun _ => rfl

theorem plug_safe {context : Ctx} {bound : Ty}
    (value : Val context bound) (safe : Safe value Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: bound :: context) ty),
      Safe (Evaluation.plug value boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.rename value _ safe
  | _, .tail (.tail _) => Safe.var _

theorem plug_at {context : Ctx} {bound : Ty}
    (value : Val context bound) (safe : Safe value Measure.Set.univ)
    (store : (Sound.StoreSpace storeTy).Carrier) (input : (Space.Types.environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (storeTy :: bound :: context) ty),
      Safe.Meaning.meaning (Evaluation.plug value boundVar) (plug_safe value safe boundVar) (store, input) =
        Space.Types.lookup boundVar (store, (Safe.Meaning.meaning value safe input, input))
  | _, .head => Safe.Values.var_apply .head (Safe.var _) _
  | _, .tail .head => Safe.Meaning.weaken value safe (Safe.rename value _ safe) store input
  | _, .tail (.tail boundVar) => Safe.Values.var_apply (.tail boundVar) (Safe.var _) _

theorem seq_run {context : Ctx} {bound ty : Ty} {left right : Grade}
    (first : Code (storeTy :: context) left (.product bound storeTy))
    (rest : Code (storeTy :: bound :: context) right (.product ty storeTy))
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (seq first rest) Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    codeRun .reads (seq first rest) safe input =
      Hom.comp (SFinite.extend (codeRestRun .reads rest restSafe input)) (codeRun .reads first firstSafe input) := by
  refine Hom.ext fun store => ?_
  have run := Sound.seq_embed first rest firstSafe restSafe safe store input (SFinite.unit _)
  rw [SFinite.bind_unit] at run
  refine run.trans (SFinite.bind_congr rfl fun point => ?_)
  rw [SFinite.bindContext_apply]
  exact SFinite.bind_unit _

theorem codeRun_pure_apply {context : Ctx} {ty : Ty} {grade : Grade}
    (code : Code context grade ty) (safe : Safe code Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (store : (Sound.StoreSpace storeTy).Carrier) :
    codeRun (storeTy := storeTy) .pure code safe input store =
      SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space ty)
        (Safe.Meaning.meaning code safe input))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ store))) := by
  unfold codeRun PureSquare.keepLaw
  rw [SFinite.bindContext_apply]
  exact SFinite.bind_congr rfl fun _ => rfl

theorem keep_run {context : Ctx} {ty : Ty} {grade : Grade}
    (code : Code context grade ty) (safe : Safe code Measure.Set.univ)
    (keptSafe : Safe (keep (store := storeTy) code) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeRun .reads (keep code) keptSafe input = codeRun (storeTy := storeTy) .pure code safe input := by
  refine Hom.ext fun store => ?_
  change Space.Monad.Laws.embed grade (Space.Types.space (.product ty storeTy))
    (Safe.Meaning.meaning (keep code) keptSafe (store, input)) = _
  exact (Sound.keep_embed code safe keptSafe store input).trans
    (codeRun_pure_apply code safe input store).symm

theorem raise_run {context : Ctx} {ty : Ty}
    (value : Val context ty) (valueSafe : Safe value Measure.Set.univ)
    (safe : Safe (Evaluation.raise (store := storeTy) value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    valueRun .reads (Evaluation.raise value) safe input = valueRun (storeTy := storeTy) .pure value valueSafe input := by
  have weakSafe : Safe (value.weaken storeTy) Measure.Set.univ := Safe.rename value _ valueSafe
  have pairSafe : Safe (.pair (value.weaken storeTy) (.var .head)) Measure.Set.univ :=
    Safe.pair weakSafe (Safe.var _)
  refine Hom.ext fun store => ?_
  change Space.Monad.Laws.embed .prob (Space.Types.space (.product ty storeTy))
    (Safe.Meaning.meaning (Code.ret (.pair (value.weaken storeTy) (.var .head))) safe (store, input)) =
      SFinite.pure _ (Safe.Meaning.meaning value valueSafe input, store)
  rw [Sound.ret_embed _ safe pairSafe, Safe.Rules.pair_apply _ _ pairSafe weakSafe (Safe.var _),
    Safe.Meaning.weaken value valueSafe weakSafe, Safe.Values.var_apply]
  rfl

theorem codeRestRun_keep {context : Ctx} {bound ty : Ty} {grade : Grade}
    (rest : Code (bound :: context) grade ty) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (keep (store := storeTy) rest) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeRestRun .reads (keep rest) safe input = codeRestRun (storeTy := storeTy) .pure rest restSafe input := by
  refine Hom.ext fun point => ?_
  obtain ⟨value, store⟩ := point
  exact (congrArg (fun run => run store) (codeRestRun_at .reads (keep rest) safe input value)).trans
    ((congrArg (fun run => run store) (keep_run rest restSafe safe (value, input))).trans
      (congrArg (fun run => run store) (codeRestRun_at (storeTy := storeTy) .pure rest restSafe input value)).symm)

theorem codeRestRun_raise {context : Ctx} {bound ty : Ty}
    (rest : Val (bound :: context) ty) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (Evaluation.raise (store := storeTy) rest) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeRestRun .reads (Evaluation.raise rest) safe input = valueRestRun (storeTy := storeTy) .pure rest restSafe input := by
  refine Hom.ext fun point => ?_
  obtain ⟨value, store⟩ := point
  exact (congrArg (fun run => run store) (valueRestRun_at .reads (Evaluation.raise rest) safe input value)).trans
    ((congrArg (fun run => run store) (raise_run rest restSafe safe (value, input))).trans
      (congrArg (fun run => run store) (valueRestRun_at (storeTy := storeTy) .pure rest restSafe input value)).symm)

theorem value_bind_pure_at {context : Ctx} {bound ty : Ty}
    (first : Val context bound) (rest : Val (bound :: context) ty)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (Evaluation.bind (store := storeTy) .pure .pure first rest) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Execution.valueAt (storeTy := storeTy) .pure (Evaluation.bind .pure .pure first rest) safe input =
      Execution.valueAt (storeTy := storeTy) .pure rest restSafe (Execution.valueAt (storeTy := storeTy) .pure first firstSafe input, input) :=
  instantiate_at first rest firstSafe restSafe safe input

theorem value_bind_run {context : Ctx} {bound ty : Ty} (left right : Effect)
    (first : Evaluation storeTy left context bound) (rest : Evaluation storeTy right (bound :: context) ty)
    (firstSafe : Execution.valueSafe left first) (restSafe : Execution.valueSafe right rest)
    (safe : Execution.valueSafe (left.join right) (Evaluation.bind left right first rest))
    (input : (Space.Types.environment context).Carrier) :
    valueRun (left.join right) (Evaluation.bind left right first rest) safe input =
      Hom.comp (SFinite.extend (valueRestRun right rest restSafe input)) (valueRun left first firstSafe input) := by
  cases left <;> cases right
  · refine Hom.ext fun store => ?_
    change SFinite.pure _ (Safe.Meaning.meaning (rest.instantiate first) safe input, store) =
      SFinite.bind (SFinite.pure _ (Safe.Meaning.meaning first firstSafe input, store))
        (valueRestRun (storeTy := storeTy) .pure rest restSafe input)
    rw [SFinite.pure_bind]
    exact congrArg (fun value => SFinite.pure (Space.product (Space.Types.space ty) (Sound.StoreSpace storeTy)) (value, store))
      (instantiate_at first rest firstSafe restSafe safe input)
  · refine Hom.ext fun store => ?_
    change Space.Monad.Laws.embed .prob (Space.Types.space (.product ty storeTy))
      (Safe.Meaning.meaning (rest.subst (Evaluation.plug first)) safe (store, input)) =
        SFinite.bind (SFinite.pure _ (Safe.Meaning.meaning first firstSafe input, store))
          (valueRestRun .reads rest restSafe input)
    rw [SFinite.pure_bind]
    exact congrArg (Space.Monad.Laws.embed .prob (Space.Types.space (.product ty storeTy))).toFun
      (Safe.Meaning.subst_at rest restSafe (Evaluation.plug first) (plug_safe first firstSafe)
        safe (store, input) _ (plug_at first firstSafe store input))
  · have raisedSafe : Safe (Evaluation.raise (store := storeTy) rest) Measure.Set.univ :=
      Safe.ret (Safe.pair (Safe.rename rest _ restSafe) (Safe.var _))
    change codeRun .reads (seq first (Evaluation.raise rest)) safe input = _
    rw [seq_run first (Evaluation.raise rest) firstSafe raisedSafe safe input,
      codeRestRun_raise rest restSafe raisedSafe input]
    rfl
  · exact seq_run first rest firstSafe restSafe safe input

theorem sequence_run {context : Ctx} {bound ty : Ty} {leftGrade rightGrade : Grade}
    (left right : Effect)
    (first : Code (PassedContext storeTy left context) leftGrade (PassedResult storeTy left bound))
    (rest : Code (PassedContext storeTy right (bound :: context)) rightGrade (PassedResult storeTy right ty))
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (Evaluation.sequence left right first rest) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeRun (left.join right) (Evaluation.sequence left right first rest) safe input =
      Hom.comp (SFinite.extend (codeRestRun right rest restSafe input)) (codeRun left first firstSafe input) := by
  cases left <;> cases right
  · change Code context leftGrade bound at first
    change Code (bound :: context) rightGrade ty at rest
    change Safe (Phrase.bind first rest) Measure.Set.univ at safe
    refine Hom.ext fun store => ?_
    change codeRun (storeTy := storeTy) .pure (Phrase.bind first rest) safe input store =
      SFinite.bind (codeRun (storeTy := storeTy) .pure first firstSafe input store) (codeRestRun (storeTy := storeTy) .pure rest restSafe input)
    rw [codeRun_pure_apply (Phrase.bind first rest) safe input store,
      codeRun_pure_apply first firstSafe input store]
    rw [Safe.Meaning.bind_embed_everywhere first rest safe firstSafe restSafe,
      SFinite.bind_assoc, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun value => ?_
    change SFinite.bind
        (Space.Monad.Laws.embed rightGrade (Space.Types.space ty)
          (Safe.Meaning.meaning rest restSafe (value, input)))
        (Hom.comp (SFinite.unit _) (Space.pair (Hom.identity _) (Hom.constant _ _ store))) =
      SFinite.bind (SFinite.pure (Space.product (Space.Types.space bound) (Sound.StoreSpace storeTy)) (value, store))
        (codeRestRun (storeTy := storeTy) .pure rest restSafe input)
    rw [SFinite.pure_bind]
    rw [show codeRestRun (storeTy := storeTy) .pure rest restSafe input (value, store) = _ from SFinite.bindContext_apply _ _ _]
    exact SFinite.bind_congr rfl fun _ => rfl
  · change Code context leftGrade bound at first
    change Code (storeTy :: bound :: context) rightGrade (.product ty storeTy) at rest
    change Safe (Phrase.bind (first.weaken storeTy) (rest.rename swapTop)) Measure.Set.univ at safe
    have weakSafe : Safe (first.weaken storeTy) Measure.Set.univ := Safe.rename first _ firstSafe
    have renamedSafe : Safe (rest.rename swapTop) Measure.Set.univ := Safe.rename rest _ restSafe
    refine Hom.ext fun store => ?_
    change Space.Monad.Laws.embed (leftGrade.join rightGrade) (Space.Types.space (.product ty storeTy))
        (Safe.Meaning.meaning (Phrase.bind (first.weaken storeTy) (rest.rename swapTop)) safe (store, input)) =
      SFinite.bind (codeRun (storeTy := storeTy) .pure first firstSafe input store) (codeRestRun .reads rest restSafe input)
    rw [codeRun_pure_apply first firstSafe input store]
    rw [Safe.Meaning.bind_embed_everywhere _ _ safe weakSafe renamedSafe,
      Safe.Meaning.weaken first firstSafe weakSafe store input, SFinite.bind_assoc]
    refine SFinite.bind_congr rfl fun value => ?_
    change Space.Monad.Laws.embed rightGrade (Space.Types.space (.product ty storeTy))
        (Safe.Meaning.meaning (rest.rename swapTop) renamedSafe (value, (store, input))) =
      SFinite.bind (SFinite.pure (Space.product (Space.Types.space bound) (Sound.StoreSpace storeTy)) (value, store))
        (codeRestRun .reads rest restSafe input)
    rw [SFinite.pure_bind]
    exact congrArg (Space.Monad.Laws.embed rightGrade (Space.Types.space (.product ty storeTy))).toFun
      (Safe.Meaning.rename_at rest restSafe swapTop renamedSafe (value, (store, input))
        (store, (value, input)) (Sound.swapTop_at value store input))
  · have keptSafe := Sound.keep_safe (storeTy := storeTy) restSafe
    change codeRun .reads (seq first (keep rest)) safe input = _
    rw [seq_run first (keep rest) firstSafe keptSafe safe input, codeRestRun_keep rest restSafe keptSafe input]
  · exact seq_run first rest firstSafe restSafe safe input

theorem bindCode_run {context : Ctx} {bound ty : Ty} {grade : Grade}
    (left right : Effect) (first : Evaluation storeTy left context bound)
    (rest : Code (PassedContext storeTy right (bound :: context)) grade (PassedResult storeTy right ty))
    (firstSafe : Execution.valueSafe left first) (restSafe : Safe rest Measure.Set.univ)
    (safe : Safe (Evaluation.bindCode left right first rest) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeRun (left.join right) (Evaluation.bindCode left right first rest) safe input =
      Hom.comp (SFinite.extend (codeRestRun right rest restSafe input)) (valueRun left first firstSafe input) := by
  cases left <;> cases right
  · refine Hom.ext fun store => ?_
    change PureSquare.keepLaw (storeTy := storeTy)
        ((Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun
          (Safe.Meaning.meaning (rest.instantiate first) safe input)) store =
      SFinite.bind (SFinite.pure _ (Safe.Meaning.meaning first firstSafe input, store))
        (codeRestRun (storeTy := storeTy) .pure rest restSafe input)
    rw [instantiate_at first rest firstSafe restSafe safe input, SFinite.pure_bind]
    unfold PureSquare.keepLaw codeRestRun
    rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
    rfl
  · refine Hom.ext fun store => ?_
    change Space.Monad.Laws.embed grade (Space.Types.space (.product ty storeTy))
      (Safe.Meaning.meaning (rest.subst (Evaluation.plug first)) safe (store, input)) =
        SFinite.bind (SFinite.pure _ (Safe.Meaning.meaning first firstSafe input, store))
          (codeRestRun .reads rest restSafe input)
    rw [SFinite.pure_bind]
    exact congrArg (Space.Monad.Laws.embed grade (Space.Types.space (.product ty storeTy))).toFun
      (Safe.Meaning.subst_at rest restSafe (Evaluation.plug first) (plug_safe first firstSafe)
        safe (store, input) _ (plug_at first firstSafe store input))
  · have keptSafe := Sound.keep_safe (storeTy := storeTy) restSafe
    change codeRun .reads (seq first (keep rest)) safe input = _
    rw [seq_run first (keep rest) firstSafe keptSafe safe input, codeRestRun_keep rest restSafe keptSafe input]
    rfl
  · exact seq_run first rest firstSafe restSafe safe input

end RePPL.Ch.Meaning.Memo.Translate.BindFamily
