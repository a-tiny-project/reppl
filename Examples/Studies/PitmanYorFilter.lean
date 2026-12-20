module
import RePPL.Inference.Derive.ADEV
meta import Trust.Claim

public import RePPL.Inference.SMC.RunSMC
public import Examples.Studies.PitmanYorFilter.Model
public import RePPL.Ch.Meaning.Memo.Chain.ObserveLaws
public import RePPL.Inference.SMC.Prefixes
public import RePPL.Inference.Weighted.ExactBlock
public import RePPL.Inference.Derive

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

/-! The mixture's cache and sequential inference certificates. Model values
and their elementary laws live in Model, which conjugacy also consumes. -/

namespace Examples.Studies.PitmanYorFilter

open RePPL

open RePPL.Distributions.PitmanYor.Labels

open Probability.Measure.Exchangeable.PitmanYor

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)
open Probability.Measure (Set)

variable (n : Nat) {context : Ctx}

/-- Closes structural interpretability goals. -/
local macro "parts" : tactic =>
  `(tactic| repeat' first | assumption | exact True.intro | refine And.intro ?_ ?_)

/-! ### The cache alone carries the means -/

section Cached

open Probability Probability.QuasiBorel

-- The list carrier must unfold when an imported law matches a semantic list.
-- Keep the annotation local until its Probability owner takes the fix.
attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

/-- The cache's keys are the seating's labels in first-use order. -/
abbrev Seen (seating : List Nat) (cache : Meaning.FirstOrder.MemoCache.Cache (.real .all)) : Prop :=
  cache.map Prod.fst = firstUse seating

/-- A read keeps the cache's keys at the seating's labels when the key read is
the label seated. -/
theorem Seen.step {seating : List Nat} {cache : Meaning.FirstOrder.MemoCache.Cache (.real .all)}
    (holds : Seen seating cache) (key : Nat)
    (value : (Meaning.Space.Types.space (.real .all)).Carrier) :
    Seen (seating ++ [key]) (Meaning.FirstOrder.MemoCache.cacheStep cache key value) :=
  (Meaning.FirstOrder.MemoCache.cacheStep_keys cache key value).trans
    ((congrArg (fun held : List Nat => if key ∈ held then held else held ++ [key]) holds).trans
      (firstUse_append key seating).symm)

/-- The step's continuation seats the chosen label after the seating. -/
theorem next_seated {likelihoodVariance : Val context (.real .positive)}
    {observation : Val context (.real .all)}
    (nextS : Meaning.Safe (Model.next likelihoodVariance observation) Set.univ)
    (value : (Meaning.Space.Types.space (.real .all)).Carrier)
    (choice : (Meaning.Space.Types.space (.product .nat .unit)).Carrier) (seating : List Nat)
    (input : (Meaning.Space.Types.environment context).Carrier)
    {after : (Meaning.Space.Types.space (.list .nat)).Carrier → Prop}
    (here : after (Meaning.FirstOrder.List.encode (seating ++ ([choice.1] : List Nat)))) :
    SFinite.Concentrated
      (Meaning.Safe.Meaning.meaning (Model.next likelihoodVariance observation) nextS
        (value, (choice, (Meaning.FirstOrder.List.encode seating, input))))
      after := by
  have bound : Meaning.Safe
      (Phrase.bind (left := .sfin) (right := .sfin)
        (Phrase.score (Model.itemScore likelihoodVariance observation))
        (Phrase.lift (Phrase.ret Model.seatedNext)))
      Set.univ := nextS
  have bodyS : Meaning.Safe
      (Phrase.lift (Phrase.ret Model.seatedNext) : Code
        (.unit :: (.real .all) :: .product .nat .unit :: .list .nat :: context) .sfin (.list .nat))
      Set.univ :=
    Meaning.Safe.lift (Meaning.Safe.ret (Meaning.Memo.Cache.appendAt_safe (Meaning.Safe.var _)
      (Meaning.Safe.projectFirst (Meaning.Safe.var _))))
  intro _ first second agree
  refine Meaning.Safe.Equations.concentrated_bind_embed (left := .sfin) (right := .sfin) _ _ bound
    (Meaning.Safe.bind_source bound) bodyS
    (value, (choice, (Meaning.FirstOrder.List.encode seating, input))) (fun point => ?_) first
    second agree
  have appended := Meaning.Safe.Values.appendAt_apply
    (context := .unit :: (.real .all) :: .product .nat .unit :: .list .nat :: context)
    (.var (.tail (.tail (.tail .head)))) (.projectFirst (.var (.tail (.tail .head))))
    bodyS.lift_body.ret_value (Meaning.Safe.var _) (Meaning.Safe.projectFirst (Meaning.Safe.var _))
    (point, (value, (choice, (Meaning.FirstOrder.List.encode seating, input))))
  rw [Meaning.Safe.Rules.projectFirst_apply _ _ (Meaning.Safe.var _), Meaning.Safe.Values.var_apply,
    Meaning.Safe.Values.var_apply] at appended
  change _ = Meaning.FirstOrder.List.encode
    (Meaning.FirstOrder.List.decode (Meaning.FirstOrder.List.encode (element := .nat) seating) ++
      [choice.1]) at appended
  rw [Meaning.FirstOrder.List.decode_encode] at appended
  intro _ first second agree
  exact Meaning.Safe.Equations.concentrated_lift_ret Model.seatedNext bodyS
    (point, (value, (choice, (Meaning.FirstOrder.List.encode seating, input)))) (holds := after)
    (appended ▸ here) first second agree

/-- At a seen state the observation reads only cached keys. -/
theorem seen_observe (seating : List Nat) (cache : Meaning.FirstOrder.MemoCache.Cache (.real .all))
    (input : (Meaning.Space.Types.environment context).Carrier)
    (table : (Meaning.Space.Types.space (.arrow .nat (.real .all))).Carrier)
    (holds : Seen seating cache) :
    Meaning.Safe.Meaning.meaning Model.observe Model.observe_safe
        (Meaning.FirstOrder.List.encode seating, (Meaning.Memo.Cache.overlay cache table, input)) =
      Meaning.Safe.Meaning.meaning Model.observeCached Model.observeCached_safe
        ((Meaning.FirstOrder.List.encode seating, Meaning.FirstOrder.List.encode cache), input) :=
  (Model.observe_apply Model.observe_safe seating (Meaning.Memo.Cache.overlay cache table)
      input).trans
    ((congrArg (Prod.mk (Meaning.FirstOrder.List.encode (element := .nat) seating))
        (congrArg Meaning.FirstOrder.List.encode
          ((congrArg (List.map fun key => Meaning.Memo.Cache.overlay cache table key)
              holds).symm.trans
            (Meaning.Memo.Chain.ObserveLaws.overlay_keys (holds ▸ firstUse_nodup seating)
              table)))).trans
      (Model.observeCached_apply Model.observeCached_safe seating cache input).symm)

/-- A fixed row-open step as a kernel that retains its outer environment. -/
private noncomputable def rowKernel {row state : Ty}
    (step : Code (row :: state :: context) .sfin state) (stepS : Meaning.Safe step Set.univ)
    (value : (Meaning.Space.Types.space row).Carrier) :
    Hom (Meaning.Space.Types.environment (state :: context))
      (SFinite.object (Meaning.Space.Types.environment (state :: context))) :=
  SFinite.bindContext
    (Hom.comp (Meaning.Safe.Meaning.meaning step stepS)
      (Space.pair (Hom.constant _ _ value) (Hom.identity _)))
    (Hom.comp (SFinite.unit _) Meaning.FirstOrder.MemoCache.shiftHead)

private theorem rowKernel_apply {row state : Ty} (step : Code (row :: state :: context) .sfin state)
    (stepS : Meaning.Safe step Set.univ) (value : (Meaning.Space.Types.space row).Carrier)
    (point : (Meaning.Space.Types.environment (state :: context)).Carrier)
    {target : Space SFinite.realSource}
    (kernel : Hom (Meaning.Space.Types.environment (state :: context)) (SFinite.object target)) :
    SFinite.bind (rowKernel step stepS value point) kernel =
      SFinite.bind (Meaning.Safe.Meaning.meaning step stepS (value, point))
        (Space.curry (Hom.comp kernel Meaning.FirstOrder.MemoCache.shiftHead) point) := by
  rw [rowKernel, SFinite.bindContext_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun _ => SFinite.pure_bind _ _

/-- Retaining a fixed outer environment through a semantic fold agrees with
its state-only kernel. -/
private theorem rowKernel_run {row state : Ty} (step : Code (row :: state :: context) .sfin state)
    (stepS : Meaning.Safe step Set.univ) (outer : (Meaning.Space.Types.environment context).Carrier)
    {target : Space SFinite.realSource}
    (kernel : Hom (Meaning.Space.Types.environment (state :: context)) (SFinite.object target)) :
    ∀ (rows : List (Meaning.Space.Types.space row).Carrier)
      (point : (Meaning.Space.Types.space state).Carrier),
      SFinite.bind (Meaning.FirstOrder.Fold.kernel (rowKernel step stepS) rows (point, outer))
          kernel =
        SFinite.bind (Meaning.Fold.Rule.Fold.rest step stepS outer rows point)
          (Space.curry (Hom.comp kernel Meaning.FirstOrder.MemoCache.shiftHead)
            (point, outer)) := by
  intro rows
  induction rows with
  | nil =>
      intro point
      change SFinite.bind (SFinite.pure _ (point, outer)) kernel =
        SFinite.bind (SFinite.pure _ point)
          (Space.curry (Hom.comp kernel Meaning.FirstOrder.MemoCache.shiftHead) (point, outer))
      rw [SFinite.pure_bind, SFinite.pure_bind]
      rfl
  | cons row rows rest =>
      intro point
      change SFinite.bind (SFinite.bind (rowKernel step stepS row (point, outer))
        (Meaning.FirstOrder.Fold.kernel (rowKernel step stepS) rows)) kernel = _
      rw [SFinite.bind_assoc, rowKernel_apply, Meaning.Fold.Rule.Fold.rest_cons, SFinite.bind_assoc]
      exact SFinite.bind_congr rfl fun moved => rest moved

/-- Observe a runtime fold without reducing its concrete step during the
interpreter proof. The semantic fold retains the fixed outer environment. -/
private theorem observedFold_apply {row state result : Ty} (initial : Code context .sfin state)
    (step : Code (row :: state :: context) .sfin state) (rows : Val context (.list row))
    (observation : Val (state :: context) result) (initialS : Meaning.Safe initial Set.univ)
    (stepS : Meaning.Safe step Set.univ) (rowsS : Meaning.Safe rows Set.univ)
    (observationS : Meaning.Safe observation Set.univ)
    (safe : Meaning.Safe
      (Phrase.bind (left := .sfin) (right := .prob) (Syntax.Core.Code.foldM initial step rows)
        (.ret observation))
      Set.univ)
    (outer : (Meaning.Space.Types.environment context).Carrier)
    (startAt : (Meaning.Space.Types.space state).Carrier)
    (starts : Meaning.Safe.Meaning.meaning initial initialS outer = SFinite.pure _ startAt) :
    Meaning.Safe.Meaning.meaning
        (Phrase.bind (left := .sfin) (right := .prob) (Syntax.Core.Code.foldM initial step rows)
          (.ret observation))
        safe outer =
      SFinite.bind
        (Meaning.FirstOrder.Fold.kernel (rowKernel step stepS)
          (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning rows rowsS outer))
          (startAt, outer))
        (Hom.comp (SFinite.unit _) (Meaning.Safe.Meaning.meaning observation observationS)) := by
  refine Eq.trans ?_
    (rowKernel_run step stepS outer
      (Hom.comp (SFinite.unit _) (Meaning.Safe.Meaning.meaning observation observationS))
      (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning rows rowsS outer)) startAt).symm
  have foldS := Meaning.Fold.Rule.Fold.foldM_safe initialS stepS rowsS
  refine (Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob)
      (Syntax.Core.Code.foldM initial step rows) (.ret observation) safe foldS
      (Meaning.Safe.ret observationS) outer).trans
    ?_
  rw [Meaning.Fold.Laws.foldM_sfin_apply initial step rows foldS initialS stepS rowsS, starts,
    SFinite.pure_bind]
  exact SFinite.bind_congr rfl fun _ =>
    (congrArg (Meaning.Space.Monad.Laws.embed .prob _).toFun
        (Meaning.Safe.Rules.ret_everywhere_of _ _ observationS _)).trans
      (Meaning.Space.Laws.embed_unit .prob _)

/-- Project away the current row without reconstructing the outer context. -/
private noncomputable def forgetRow {row state table : Ty} :
    Hom (Meaning.Space.Types.environment (state :: table :: row :: context))
      (Meaning.Space.Types.environment (state :: table :: context)) :=
  Space.pair (Space.first _ _)
    (Space.pair (Hom.comp (Space.first _ _) (Space.second _ _))
      (Hom.comp (Space.second _ _) (Hom.comp (Space.second _ _) (Space.second _ _))))

/-- Restore the table from a cached state, independently of the current row. -/
private noncomputable def restoreTable (body : Code (.nat :: context) .prob (.real .all))
    (bodyS : Meaning.Safe body Set.univ) :
    Hom (Meaning.Space.Types.environment (Model.Seated :: context))
      (SFinite.object
        (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))) :=
  SFinite.bindContext
    (Hom.comp
      (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat (.real .all))))
      (Hom.comp
        (Meaning.Space.Countable.memValue .nat (.real .all)
          (Meaning.Safe.Meaning.meaning body bodyS))
        (Space.second _ _)))
    (Hom.comp (SFinite.unit _)
      (Space.pair (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
        (Space.pair
          (Meaning.Memo.Cache.overlayHom
            (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))
            (Space.second _ _))
          (Hom.comp (Space.second _ _) (Space.first _ _)))))

private theorem restoreTable_apply {body : Code (.nat :: context) .prob (.real .all)}
    (bodyS : Meaning.Safe body Set.univ)
    (seating : (Meaning.Space.Types.space (.list .nat)).Carrier)
    (cache : Meaning.FirstOrder.MemoCache.Cache (.real .all))
    (outer : (Meaning.Space.Types.environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom
      (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))
      (SFinite.object target)) :
    SFinite.bind (restoreTable body bodyS ((seating, Meaning.FirstOrder.List.encode cache), outer))
        kernel =
      SFinite.bind
        (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.arrow .nat (.real .all)))
          (Meaning.Space.Countable.memValue .nat (.real .all)
            (Meaning.Safe.Meaning.meaning body bodyS) outer))
        (Hom.comp kernel (Meaning.Memo.Chain.MemoChain.sourceAt seating cache outer)) := by
  rw [restoreTable, SFinite.bindContext_apply, SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun _ => SFinite.pure_bind _ _

/-- A row-independent memo body draws the same table beneath that row.
Keep the body abstract so the rename proof does not reduce a sampler. -/
private theorem memoBody_weaken {body : Code (.nat :: context) .prob (.real .all)}
    (bodyS : Meaning.Safe body Set.univ) (row : (Meaning.Space.Types.space (.real .all)).Carrier)
    (outer : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Space.Countable.memValue .nat (.real .all)
        (Meaning.Safe.Meaning.meaning (body.rename (Renaming.lift (Renaming.weaken (.real .all))))
          (Meaning.Safe.rename _ (Renaming.lift (Renaming.weaken (.real .all))) bodyS))
        (row, outer) =
      Meaning.Space.Countable.memValue .nat (.real .all) (Meaning.Safe.Meaning.meaning body bodyS)
        outer :=
  Meaning.Space.Countable.memValue_congr_at .nat (.real .all) _ _ (fun key =>
    Meaning.Safe.Meaning.rename_at body bodyS (Renaming.lift (Renaming.weaken (.real .all)))
      (Meaning.Safe.rename _ (Renaming.lift (Renaming.weaken (.real .all))) bodyS) (key, row, outer)
      (key, outer) (fun boundVar => by cases boundVar <;> rfl))

/-- Forgetting a row commutes with a table restoration whenever its body
law is independent of that row. -/
private theorem restoreTable_row
    (m : Meaning.Memo.Chain.MemoChain ((.real .all) :: context) Unit .unit (.real .all) (.list .nat)
      Model.Observed)
    {body : Code (.nat :: context) .prob (.real .all)} (baseS : Meaning.Safe body Set.univ)
    (bodyS : Meaning.Safe m.body Set.univ)
    (tableAt : ∀ row outer,
      Meaning.Space.Countable.memValue .nat (.real .all) (Meaning.Safe.Meaning.meaning m.body bodyS)
          (row, outer) =
        Meaning.Space.Countable.memValue .nat (.real .all) (Meaning.Safe.Meaning.meaning body baseS)
          outer)
    (seating : (Meaning.Space.Types.space (.list .nat)).Carrier)
    (cache : Meaning.FirstOrder.MemoCache.Cache (.real .all))
    (row : (Meaning.Space.Types.space (.real .all)).Carrier)
    (outer : (Meaning.Space.Types.environment context).Carrier) {target : Space SFinite.realSource}
    (kernel : Hom
      (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))
      (SFinite.object target)) :
    SFinite.bind
        (Meaning.Memo.Chain.MemoChain.relate m bodyS (.real .all)
          ((seating, Meaning.FirstOrder.List.encode cache), row, outer))
        (Hom.comp kernel forgetRow) =
      SFinite.bind
        (restoreTable body baseS ((seating, Meaning.FirstOrder.List.encode cache), outer))
        kernel := by
  refine (Meaning.Memo.Chain.MemoChain.relate_apply m bodyS (.real .all) seating cache (row, outer)
      _).trans
    ?_
  exact (SFinite.bind_congr (congrArg (Meaning.Space.Monad.Laws.embed .prob _) (tableAt row outer))
      (fun _ => rfl)).trans
    (restoreTable_apply (body := body) baseS seating cache outer kernel).symm

/-- The memo-chain fusion law under a runtime row. Keeping the chain and
its body abstract prevents elaboration from traversing a concrete sampler. -/
private theorem rowStep_restore
    (m : Meaning.Memo.Chain.MemoChain ((.real .all) :: context) Unit .unit (.real .all) (.list .nat)
      Model.Observed)
    {body : Code (.nat :: context) .prob (.real .all)} (baseS : Meaning.Safe body Set.univ)
    (bodyS : Meaning.Safe m.body Set.univ) (chooseS : Meaning.Safe (m.choose ()) Set.univ)
    (nextS : Meaning.Safe (m.next ()) Set.univ)
    (tableAt : ∀ row outer,
      Meaning.Space.Countable.memValue .nat (.real .all) (Meaning.Safe.Meaning.meaning m.body bodyS)
          (row, outer) =
        Meaning.Space.Countable.memValue .nat (.real .all) (Meaning.Safe.Meaning.meaning body baseS)
          outer)
    (targetRenamedS : Meaning.Safe ((m.targetStep ()).rename Meaning.Space.Laws.swap) Set.univ)
    (sourceRenamedS : Meaning.Safe ((m.sourceStep ()).rename Model.sourceScope) Set.univ)
    (row : (Meaning.Space.Types.space (.real .all)).Carrier)
    (point : (Meaning.Space.Types.environment (Model.Seated :: context)).Carrier) :
    SFinite.bind
        (rowKernel ((m.targetStep ()).rename Meaning.Space.Laws.swap) targetRenamedS row point)
        (restoreTable body baseS) =
      SFinite.bind (restoreTable body baseS point)
        (rowKernel ((m.sourceStep ()).rename Model.sourceScope) sourceRenamedS row) := by
  obtain ⟨⟨seating, cache⟩, outer⟩ := point
  obtain ⟨cache, rfl⟩ : ∃ held : Meaning.FirstOrder.MemoCache.Cache (.real .all), Meaning.FirstOrder.List.encode (element := .product .nat (.real .all)) held = cache :=
    ⟨Meaning.FirstOrder.List.decode cache, Meaning.FirstOrder.List.encode_decode cache⟩
  have targetS := Meaning.Memo.Chain.MemoChain.targetStep_safe m (y := ()) bodyS chooseS nextS
  have sourceS := Meaning.Memo.Chain.MemoChain.sourceStep_safe m (y := ()) chooseS nextS
  let forget : Hom
      (Meaning.Space.Types.environment
        (.list .nat :: .arrow .nat (.real .all) :: (.real .all) :: context))
      (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context)) :=
    forgetRow
  let dropped := Hom.comp (SFinite.unit _) forget
  have fused := congrArg (fun law => SFinite.bind law dropped)
    (Meaning.Memo.Chain.MemoChain.targetStep_fusion (m := m) bodyS (.real .all) (y := ()) chooseS
      nextS ((seating, Meaning.FirstOrder.List.encode cache), row, outer))
  rw [SFinite.bind_assoc, SFinite.bind_assoc] at fused
  refine Eq.trans ?_ (fused.trans ?_)
  · rw [rowKernel_apply, Meaning.Memo.Cache.chainStep_apply]
    refine SFinite.bind_congr ?_ fun moved => ?_
    · exact Meaning.Safe.Meaning.rename_at (m.targetStep ()) targetS Meaning.Space.Laws.swap _
        (row, (seating, Meaning.FirstOrder.List.encode cache), outer)
        ((seating, Meaning.FirstOrder.List.encode cache), row, outer)
        (Meaning.Space.Laws.swap_agreement _ _ _)
    · obtain ⟨movedSeating, movedCache⟩ := moved
      change restoreTable body baseS ((movedSeating, movedCache), outer) =
        SFinite.bind (Meaning.Memo.Chain.MemoChain.relate m bodyS (.real .all) ((movedSeating, movedCache), row, outer)) dropped
      rw [← Meaning.FirstOrder.List.encode_decode movedCache]
      exact ((restoreTable_row m baseS bodyS tableAt movedSeating
          (Meaning.FirstOrder.List.decode movedCache) row outer (SFinite.unit _)).trans
        (SFinite.bind_unit _)).symm
  · rw [Meaning.Memo.Chain.MemoChain.relate_apply, restoreTable_apply]
    refine SFinite.bind_congr ?_ fun table => ?_
    · exact congrArg (Meaning.Space.Monad.Laws.embed .prob _) (tableAt row outer)
    · change SFinite.bind (Meaning.Memo.Cache.chainStep (m.sourceStep ()) sourceS
          (seating, Meaning.Memo.Cache.overlay cache table, row, outer)) dropped =
        rowKernel ((m.sourceStep ()).rename Model.sourceScope) (Meaning.Safe.rename _ _ sourceS) row
          (seating, Meaning.Memo.Cache.overlay cache table, outer)
      rw [Meaning.Memo.Cache.chainStep_apply]
      rw [show rowKernel ((m.sourceStep ()).rename Model.sourceScope)
            (Meaning.Safe.rename _ _ sourceS) row
            (seating, Meaning.Memo.Cache.overlay cache table, outer) =
          SFinite.bind
            (Meaning.Safe.Meaning.meaning ((m.sourceStep ()).rename Model.sourceScope)
              (Meaning.Safe.rename _ _ sourceS)
              (row, seating, Meaning.Memo.Cache.overlay cache table, outer))
            (Hom.comp (SFinite.unit _)
              (Space.pair (Hom.identity _)
                (Hom.constant _ _ (Meaning.Memo.Cache.overlay cache table, outer))))
          from (SFinite.bind_unit _).symm.trans (rowKernel_apply _ _ _ _ (SFinite.unit _))]
      refine SFinite.bind_congr ?_ fun _ => rfl
      exact (Meaning.Safe.Meaning.rename_at (m.sourceStep ()) sourceS Model.sourceScope _
        (row, seating, Meaning.Memo.Cache.overlay cache table, outer)
        (seating, Meaning.Memo.Cache.overlay cache table, row, outer) (fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail boundVar =>
              cases boundVar with
              | head => rfl
              | tail boundVar =>
                  cases boundVar with
                  | head => rfl
                  | tail boundVar => rfl)).symm

/-- Equal source programs have equal interpretation kernels, with any
interpretability evidence. Keep the programs abstract during transport. -/
private theorem meaning_equal {grade : Grade} {result : Ty}
    {first second : Code context grade result} (same : first = second)
    (firstS : Meaning.Safe first Set.univ) (secondS : Meaning.Safe second Set.univ) :
    Meaning.Safe.Meaning.meaning first firstS = Meaning.Safe.Meaning.meaning second secondS := by
  cases same
  rfl

private theorem rowKernel_equal {row state : Ty}
    {first second : Code (row :: state :: context) .sfin state} (same : first = second)
    (firstS : Meaning.Safe first Set.univ) (secondS : Meaning.Safe second Set.univ)
    (value : (Meaning.Space.Types.space row).Carrier) :
    rowKernel first firstS value = rowKernel second secondS value := by
  cases same
  rfl

private theorem cachedStep_code (priorVariance likelihoodVariance : Val context (.real .positive)) :
    Model.cachedStep n priorVariance likelihoodVariance =
      ((Model.chain n priorVariance likelihoodVariance).targetStep ()).rename
        Meaning.Space.Laws.swap :=
  rfl

private theorem chainBody_read {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (row : (Meaning.Space.Types.space (.real .all)).Carrier)
    (outer : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Space.Countable.memValue .nat (.real .all)
        (Meaning.Safe.Meaning.meaning (Model.chain n priorVariance likelihoodVariance).body
          (Model.chain_body_safe n (priorVariance := priorVariance)
            (likelihoodVariance := likelihoodVariance) priorS))
        (row, outer) =
      Meaning.Space.Countable.memValue .nat (.real .all)
        (Meaning.Safe.Meaning.meaning (Model.means priorVariance)
          (Model.means_safe (priorVariance := priorVariance) priorS))
        outer := by
  have bodyS := Model.means_safe (priorVariance := priorVariance) priorS
  have readings := meaning_equal (Model.chain_body_code n priorVariance likelihoodVariance)
    (Model.chain_body_safe n (priorVariance := priorVariance)
      (likelihoodVariance := likelihoodVariance) priorS)
    (Meaning.Safe.rename _ (Renaming.lift (Renaming.weaken (.real .all))) bodyS)
  exact (congrArg
      (fun reading : Hom (Meaning.Space.Types.environment (.nat :: (.real .all) :: context))
        (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space (.real .all))) =>
          (Meaning.Space.Countable.memValue .nat (.real .all) reading).toFun (row, outer))
      readings).trans (memoBody_weaken (body := Model.means priorVariance) bodyS row outer)

private theorem concentration_equal {current : Ctx} {result : Ty}
    {firstCode secondCode : Code current .sfin result} (same : firstCode = secondCode)
    (firstS : Meaning.Safe firstCode Set.univ) (secondS : Meaning.Safe secondCode Set.univ)
    (input : (Meaning.Space.Types.environment current).Carrier)
    {after : (Meaning.Space.Types.space result).Carrier → Prop}
    (held : SFinite.Concentrated (Meaning.Safe.Meaning.meaning secondCode secondS input) after) :
    SFinite.Concentrated (Meaning.Safe.Meaning.meaning firstCode firstS input) after := by
  intro target first second agree
  have reading := congrArg (fun kernel : Hom (Meaning.Space.Types.environment current)
    (SFinite.object (Meaning.Space.Types.space result)) =>
      kernel input) (meaning_equal same firstS secondS)
  exact (congrArg (fun law => SFinite.bind law first) reading).trans
    ((held first second agree).trans (congrArg (fun law => SFinite.bind law second) reading).symm)

-- Expand this program through its Code equation, rather than while comparing
-- semantic kernels. This keeps Gaussian syntax out of elaboration's search.
attribute [local irreducible] Model.cachedStep Model.chain

/-- Restore the Pitman–Yor table across its one fixed runtime step. -/
private theorem cachedStep_restore
    {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    (row : (Meaning.Space.Types.space (.real .all)).Carrier)
    (point : (Meaning.Space.Types.environment (Model.Seated :: context)).Carrier) :
    SFinite.bind (domain := Meaning.Space.Types.environment (Model.Seated :: context))
        (codomain := Meaning.Space.Types.environment
          (.list .nat :: .arrow .nat (.real .all) :: context))
        (rowKernel (Model.cachedStep n priorVariance likelihoodVariance)
          (Model.cachedStep_safe n (priorVariance := priorVariance)
            (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
          row point)
        (restoreTable (Model.means priorVariance)
          (Model.means_safe (priorVariance := priorVariance) priorS)) =
      SFinite.bind
        (domain := Meaning.Space.Types.environment
          (.list .nat :: .arrow .nat (.real .all) :: context))
        (codomain := Meaning.Space.Types.environment
          (.list .nat :: .arrow .nat (.real .all) :: context))
        (restoreTable (Model.means priorVariance)
          (Model.means_safe (priorVariance := priorVariance) priorS) point)
        (rowKernel
          (((Model.chain n priorVariance likelihoodVariance).sourceStep ()).rename
            Model.sourceScope)
          (Model.sourceStep_safe n (priorVariance := priorVariance)
            (likelihoodVariance := likelihoodVariance) likelihoodS)
          row) := by
  let m := Model.chain n priorVariance likelihoodVariance
  have bodyS : Meaning.Safe m.body Set.univ := Model.chain_body_safe n
    (priorVariance := priorVariance) (likelihoodVariance := likelihoodVariance) priorS
  have chooseS : Meaning.Safe (m.choose ()) Set.univ :=
    Model.chain_choose_safe n priorVariance likelihoodVariance
  have nextS : Meaning.Safe (m.next ()) Set.univ := Model.chain_next_safe n
    (priorVariance := priorVariance) (likelihoodVariance := likelihoodVariance) likelihoodS
  have targetS := Meaning.Memo.Chain.MemoChain.targetStep_safe m (y := ()) bodyS chooseS nextS
  have targetCode : Model.cachedStep n priorVariance likelihoodVariance =
      (m.targetStep ()).rename Meaning.Space.Laws.swap :=
    cachedStep_code n priorVariance likelihoodVariance
  have same := rowKernel_equal targetCode
    (Model.cachedStep_safe n (priorVariance := priorVariance)
      (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
    (Meaning.Safe.rename _ Meaning.Space.Laws.swap targetS) row
  refine (congrArg (fun stepKernel : Hom (Meaning.Space.Types.environment (Model.Seated :: context))
      (SFinite.object (Meaning.Space.Types.environment (Model.Seated :: context))) =>
        SFinite.bind (domain := Meaning.Space.Types.environment (Model.Seated :: context))
          (codomain := Meaning.Space.Types.environment
            (.list .nat :: .arrow .nat (.real .all) :: context))
          (stepKernel point)
          (restoreTable (Model.means priorVariance)
            (Model.means_safe (priorVariance := priorVariance) priorS))) same).trans ?_
  refine rowStep_restore m (body := Model.means priorVariance) ?_ ?_ ?_ ?_ ?_ ?_ ?_ row point
  · exact bodyS
  · exact chooseS
  · exact nextS
  · exact chainBody_read n (priorVariance := priorVariance)
      (likelihoodVariance := likelihoodVariance) priorS

/-! ### The states the chain reaches -/

/-- The weights the chooser reads at a seating are the seating's weights. -/
theorem choose_weights
    (safe : Meaning.Safe
      ((PitmanYor.seatWeights (n := n)).rename (Model.seatingScope (context := context))) Set.univ)
    (seating : List Nat) (input : (Meaning.Space.Types.environment context).Carrier)
    (lane : PitmanYor.Lane n) :
    Meaning.Safe.Meaning.meaning ((PitmanYor.seatWeights (n := n)).rename Model.seatingScope) safe
        (Meaning.FirstOrder.List.encode seating, input) lane =
      PitmanYor.weightsAt n seating lane := by
  rw [Meaning.Safe.Meaning.rename_at (PitmanYor.seatWeights (n := n))
      (Meaning.Safe.of_pure (PitmanYor.seatWeights_pure n) _) Model.seatingScope safe
      (Meaning.FirstOrder.List.encode seating, input) (Meaning.FirstOrder.List.encode seating, ())
      (fun boundVar => by
        cases boundVar with
        | head => rfl
        | tail rest => cases rest)]
  exact Meaning.Safe.Relation.meaning_related (PitmanYor.seatWeights (n := n))
    (PitmanYor.seatWeights_pure n) (Meaning.Safe.of_pure (PitmanYor.seatWeights_pure n) _)
    (Meaning.FirstOrder.List.encode seating, ())
    (Surface.Derived.ListLaw.denoteEncode Carrier.Base.base .nat seating, ())
    ⟨(Meaning.FirstOrder.Values.related_iff_toAtomic (Syntax.FirstOrder.list .nat) _ _).mpr (by
        rw [← Surface.Derived.ListLaw.denoteEncode_decode Carrier.Base.base .nat
            (Meaning.Space.Comparison.toAtomic (Syntax.FirstOrder.list .nat) _),
          Meaning.Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode .nat,
          Meaning.FirstOrder.List.decode_encode]
        exact congrArg _ (List.map_id' seating)), trivial⟩ lane

/-- The chooser as the categorical lift its support law reads. -/
private theorem choose_code :
    Model.choose n (context := context) =
      Phrase.lift (Phrase.bind
        (Distributions.Categorical.Code.code (n + 1)
          ((PitmanYor.seatWeights (n := n)).rename Model.seatingScope))
        (Code.ret
          (Val.pair (Val.tensorIndex (PitmanYor.laneLabels (n := n)) (Val.var .head)) Val.unit))) :=
  rfl

/-- From a valid seating the chooser draws only labels that keep it valid. -/
theorem choose_valid {seating : List Nat} (valid : Valid seating)
    (chooseS : Meaning.Safe (Model.choose n (context := context)) Set.univ)
    (input : (Meaning.Space.Types.environment context).Carrier) :
    SFinite.Concentrated
      (Meaning.Safe.Meaning.meaning (Model.choose n) chooseS
        (Meaning.FirstOrder.List.encode seating, input))
      fun choice => Valid (seating ++ ([choice.1] : List Nat)) := by
  revert chooseS
  rw [choose_code]
  intro chooseS
  intro _ first second agree
  refine Distributions.Categorical.Law.lift_support
    ((PitmanYor.seatWeights (n := n)).rename Model.seatingScope)
    (Code.ret (Val.pair (Val.tensorIndex (PitmanYor.laneLabels (n := n)) (Val.var .head)) Val.unit))
    (Meaning.Safe.rename _ Model.seatingScope
      (Meaning.Safe.of_pure (PitmanYor.seatWeights_pure n) _))
    (Meaning.Safe.ret (Meaning.Safe.of_pure rfl _)) chooseS
    (Meaning.FirstOrder.List.encode seating, input) (PitmanYor.weightsAt n seating)
    (fun lane => choose_weights n _ seating input lane)
    (fun zero =>
      PitmanYor.seatWeights_zero valid ((⟨0, Nat.succ_pos n⟩, ()) : PitmanYor.Lane n) rfl
        (Probability.Inference.weight_eq_zero (lanes := Carrier.Lanes.indexLanes (n + 1))
          (draws := fun lane => ((), PitmanYor.weightsAt n seating lane)) zero _))
    (fun lane supported => ?_) first second agree
  simp (disch := exact Meaning.Safe.of_pure rfl _) only [Meaning.Safe.Rules.ret_everywhere_of,
    Meaning.Safe.Rules.pair_apply, Meaning.Safe.Rules.tensorIndex_apply, PitmanYor.laneLabels,
    Meaning.Safe.Rules.literal_apply, Meaning.Safe.Values.var_apply, Meaning.Safe.Rules.unit_apply,
    Meaning.Space.Laws.embed_unit]
  intro _ first second agree
  exact SFinite.concentrated_pure _ (PitmanYor.seatWeights_valid valid lane supported) first second
    agree

/-- A state after `count` items: that many labels in a valid seating, and the
cache keyed by them. -/
abbrev Reached (count : Nat) (state : (Meaning.Space.Types.space Model.Seated).Carrier) : Prop :=
  (Meaning.FirstOrder.List.decode state.1).length = count ∧
    Valid (Meaning.FirstOrder.List.decode state.1) ∧
    Seen (Meaning.FirstOrder.List.decode state.1)
      (Meaning.FirstOrder.List.decode (element := .product .nat (.real .all)) state.2)

/-- A runtime fold advances a state invariant once per row. The induction is
on semantic rows, and constructs no Church source. -/
theorem reached_of {row : Ty} {step : Code (row :: Model.Seated :: context) .sfin Model.Seated}
    (stepS : Meaning.Safe step Set.univ) (outer : (Meaning.Space.Types.environment context).Carrier)
    (advance : ∀ row count state,
      Reached count state →
        SFinite.Concentrated (Meaning.Safe.Meaning.meaning step stepS (row, state, outer))
          (Reached (count + 1))) :
    ∀ (rows : List (Meaning.Space.Types.space row).Carrier) count state,
      Reached count state →
        SFinite.Concentrated (Meaning.Fold.Rule.Fold.rest step stepS outer rows state)
          (Reached (count + rows.length)) := by
  intro rows
  induction rows with
  | nil =>
      intro count state held
      exact SFinite.concentrated_pure _ held
  | cons row rows rest =>
      intro count state held
      change SFinite.Concentrated (SFinite.bind (Meaning.Safe.Meaning.meaning step stepS (row, state, outer))
        (Meaning.Fold.Rule.Fold.rest step stepS outer rows)) (Reached (count + (row :: rows).length))
      refine SFinite.concentrated_bind_on _ _ ?_
      intro _ first second agree
      exact advance row count state held first second fun moved kept => agree moved (by
        intro target left right same
        exact rest (count + 1) moved kept left right (fun point reached =>
          same point
            ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using reached.1, reached.2⟩))

/-- Exchange the two leading inputs in a concentration certificate while
keeping the step abstract. -/
private theorem rowSwap_concentrated {row state : Ty}
    {step : Code (state :: row :: context) .sfin state} (stepS : Meaning.Safe step Set.univ)
    (value : (Meaning.Space.Types.space row).Carrier)
    (stateValue : (Meaning.Space.Types.space state).Carrier)
    (outer : (Meaning.Space.Types.environment context).Carrier)
    {after : (Meaning.Space.Types.space state).Carrier → Prop}
    (held : SFinite.Concentrated
      (Meaning.Safe.Meaning.meaning step stepS (stateValue, value, outer)) after) :
    SFinite.Concentrated
      (Meaning.Safe.Meaning.meaning (step.rename Meaning.Space.Laws.swap)
        (Meaning.Safe.rename _ Meaning.Space.Laws.swap stepS) (value, stateValue, outer))
      after := by
  intro target first second agree
  have same := Meaning.Safe.Meaning.rename_at step stepS Meaning.Space.Laws.swap
    (Meaning.Safe.rename _ Meaning.Space.Laws.swap stepS) (value, stateValue, outer)
    (stateValue, value, outer) (Meaning.Space.Laws.swap_agreement _ _ _)
  exact (congrArg (fun law => SFinite.bind law first) same).trans
    ((held first second agree).trans (congrArg (fun law => SFinite.bind law second) same).symm)

/-- One cached row seats one label, preserves validity and keeps the cache's
keys in first-use order. -/
theorem cachedStep_reached {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    (outer : (Meaning.Space.Types.environment context).Carrier)
    (row : (Meaning.Space.Types.space (.real .all)).Carrier) (count : Nat)
    (state : (Meaning.Space.Types.space Model.Seated).Carrier) (held : Reached count state) :
    SFinite.Concentrated (domain := Meaning.Space.Types.space Model.Seated)
      (Meaning.Safe.Meaning.meaning (Model.cachedStep n priorVariance likelihoodVariance)
        (Model.cachedStep_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
        (row, state, outer))
      (Reached (count + 1)) := by
  obtain ⟨rawSeating, rawCache⟩ := state
  obtain ⟨seating, rfl⟩ : ∃ held : List Nat, Meaning.FirstOrder.List.encode (element := .nat) held = rawSeating :=
    ⟨Meaning.FirstOrder.List.decode rawSeating, Meaning.FirstOrder.List.encode_decode rawSeating⟩
  obtain ⟨cache, rfl⟩ : ∃ held : Meaning.FirstOrder.MemoCache.Cache (.real .all), Meaning.FirstOrder.List.encode (element := .product .nat (.real .all)) held = rawCache :=
    ⟨Meaning.FirstOrder.List.decode rawCache, Meaning.FirstOrder.List.encode_decode rawCache⟩
  simp only [Reached, Meaning.FirstOrder.List.decode_encode] at held
  have bodyS := Model.chain_body_safe n (priorVariance := priorVariance)
    (likelihoodVariance := likelihoodVariance) priorS
  have chooseS := Model.chain_choose_safe n priorVariance likelihoodVariance
  have nextS := Model.chain_next_safe n (priorVariance := priorVariance)
    (likelihoodVariance := likelihoodVariance) likelihoodS
  have targetS := Meaning.Memo.Chain.MemoChain.targetStep_safe
    (Model.chain n priorVariance likelihoodVariance) (y := ()) bodyS chooseS nextS
  rw [meaning_equal (cachedStep_code n priorVariance likelihoodVariance)
      (Model.cachedStep_safe n (priorVariance := priorVariance)
        (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
      (Meaning.Safe.rename _ Meaning.Space.Laws.swap targetS)]
  intro target first second agree
  -- The code equation spells the state as `Carried`; unfold `Seated` so the
  -- swap lemma meets the goal syntactically instead of by search.
  delta Model.Seated
  refine rowSwap_concentrated (state := Meaning.Memo.Chain.Carried (.list .nat) (.real .all))
    targetS row (Meaning.FirstOrder.List.encode seating, Meaning.FirstOrder.List.encode cache) outer
    (after := Reached (count + 1)) ?_ first second agree
  intro codomain left right agreeing
  refine Meaning.Memo.Chain.MemoChain.targetStep_concentrated
    (m := Model.chain n priorVariance likelihoodVariance) bodyS () chooseS nextS targetS
    (Meaning.FirstOrder.List.encode seating) cache (row, outer)
    (good := fun choice => Valid (seating ++ ([choice.1] : List Nat))) ?_ ?_ left right agreeing
  · intro target left right agreeing
    have renamedS := Meaning.Safe.rename _ (Renaming.lift (Renaming.weaken (.real .all)))
      (Model.choose_safe n (context := context))
    have sameCode :=
      meaning_equal (Model.chain_choose_code n priorVariance likelihoodVariance) chooseS renamedS
    have sameChoice := (congrArg (fun reading : Hom
        (Meaning.Space.Types.environment (.list .nat :: (.real .all) :: context))
        (SFinite.object (Meaning.Space.Types.space (.product .nat .unit))) =>
          reading.toFun (Meaning.FirstOrder.List.encode seating, row, outer)) sameCode).trans
      (Meaning.Safe.Meaning.rename_at (Model.choose n) (Model.choose_safe n)
        (Renaming.lift (Renaming.weaken (.real .all))) renamedS
        (Meaning.FirstOrder.List.encode seating, row, outer)
        (Meaning.FirstOrder.List.encode seating, outer) (fun boundVar => by cases boundVar <;> rfl))
    exact (congrArg (fun law => SFinite.bind law left) sameChoice).trans
      ((choose_valid n held.2.1 (Model.choose_safe n) outer left right agreeing).trans
        (congrArg (fun law => SFinite.bind law right) sameChoice).symm)
  · intro choice value valid target left right agreeing
    have concreteS := Model.next_safe (likelihoodVariance := likelihoodVariance.weaken (.real .all))
      (observation := (.var .head : Val ((.real .all) :: context) (.real .all)))
      (Meaning.Safe.rename _ (Renaming.weaken (.real .all)) likelihoodS)
      (Meaning.Safe.of_pure rfl _)
    exact concentration_equal (Model.chain_next_code n priorVariance likelihoodVariance) nextS
      concreteS (value, choice, Meaning.FirstOrder.List.encode seating, row, outer) (next_seated
        concreteS value choice seating (row, outer)
        (after := fun seated =>
          Reached (count + 1)
            (seated,
              Meaning.FirstOrder.List.encode
                (Meaning.FirstOrder.MemoCache.cacheStep cache choice.1 value)))
        (by
          simp only [Reached, Meaning.FirstOrder.List.decode_encode]
          exact ⟨List.length_append.trans (congrArg (· + 1) held.1), valid,
            Seen.step held.2.2 choice.1 value⟩)) left right agreeing

private theorem cachedRest_reached
    {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    (outer : (Meaning.Space.Types.environment context).Carrier)
    (values : List (Meaning.Space.Types.space (.real .all)).Carrier) :
    SFinite.Concentrated
      (Meaning.Fold.Rule.Fold.rest (Model.cachedStep n priorVariance likelihoodVariance)
        (Model.cachedStep_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
        outer values (Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []))
      (Reached values.length) := by
  intro target first second agree
  exact reached_of
    (Model.cachedStep_safe n (priorVariance := priorVariance)
      (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
    outer (cachedStep_reached n priorS likelihoodS outer) values 0
    (Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode [])
    (by simp only [Reached, Meaning.FirstOrder.List.decode_encode]; exact ⟨rfl, .nil, rfl⟩) first
    second (fun point held => agree point (by simpa only [Nat.zero_add] using held))

/-- Every runtime observation list reaches a valid seating of its own length. -/
theorem chain_reached {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    {observations : Val context (.list (.real .all))}
    (observationsS : Meaning.Safe observations Set.univ)
    (outer : (Meaning.Space.Types.environment context).Carrier) :
    SFinite.Concentrated
      (Meaning.Safe.Meaning.meaning
        (Syntax.Core.Code.foldM (.lift Model.cachedStart)
          (Model.cachedStep n priorVariance likelihoodVariance) observations)
        (Meaning.Fold.Rule.Fold.foldM_safe Model.cachedStart_safe
          (Model.cachedStep_safe n (priorVariance := priorVariance)
            (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
          observationsS)
        outer)
      (Reached (Meaning.FirstOrder.List.decode
        (Meaning.Safe.Meaning.meaning observations observationsS outer)).length) := by
  intro target first second agree
  have atStart : Meaning.Safe.Meaning.meaning
        (Syntax.Core.Code.foldM (.lift Model.cachedStart)
          (Model.cachedStep n priorVariance likelihoodVariance) observations)
        (Meaning.Fold.Rule.Fold.foldM_safe Model.cachedStart_safe
          (Model.cachedStep_safe n (priorVariance := priorVariance)
            (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
          observationsS)
        outer =
      Meaning.Fold.Rule.Fold.rest (Model.cachedStep n priorVariance likelihoodVariance)
        (Model.cachedStep_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
        outer
        (Meaning.FirstOrder.List.decode
          (Meaning.Safe.Meaning.meaning observations observationsS outer))
        (Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []) := by
    rw [Meaning.Fold.Laws.foldM_sfin_apply (.lift Model.cachedStart) _ _ _ Model.cachedStart_safe
        (Model.cachedStep_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) priorS likelihoodS)
        observationsS,
      Model.cachedStart_apply, SFinite.pure_bind]
  exact (congrArg (fun law => SFinite.bind law first) atStart).trans
    ((cachedRest_reached n priorS likelihoodS outer
        (Meaning.FirstOrder.List.decode
          (Meaning.Safe.Meaning.meaning observations observationsS outer))
        first second agree).trans
      (congrArg (fun law => SFinite.bind law second) atStart).symm)

/-- Interpret the source fold while its body and step are abstract. -/
private theorem sourceFold_apply {body : Code (.nat :: context) .prob (.real .all)}
    (bodyS : Meaning.Safe body Set.univ)
    {source : Code ((.real .all) :: .list .nat :: .arrow .nat (.real .all) :: context) .sfin
      (.list .nat)}
    (sourceS : Meaning.Safe source Set.univ) {observations : Val context (.list (.real .all))}
    (observationsS : Meaning.Safe observations Set.univ)
    (outer : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning
        (Phrase.bind (left := .prob) (right := .sfin) (.mem .nat body)
          (Phrase.bind (left := .sfin) (right := .prob)
            (Syntax.Core.Code.foldM (.lift (Model.start.weaken (.arrow .nat (.real .all))))
              source (observations.weaken (.arrow .nat (.real .all))))
            (.ret Model.observe)))
        (Meaning.Safe.bind (Meaning.Safe.mem_firstOrder .nat bodyS (.real .all))
          (Meaning.Safe.bind
            (Meaning.Fold.Rule.Fold.foldM_safe
              (Meaning.Safe.lift (Meaning.Safe.rename _ (Renaming.weaken (.arrow .nat (.real .all)))
                Model.start_safe.lift_body))
              sourceS (Meaning.Safe.rename _ _ observationsS))
            (Meaning.Safe.ret Model.observe_safe)))
        outer =
      SFinite.bind
        (restoreTable body bodyS
          ((Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []), outer))
        (Hom.comp
          (SFinite.extend (Hom.comp (SFinite.unit _)
            (Meaning.Safe.Meaning.meaning Model.observe Model.observe_safe)))
          (Meaning.FirstOrder.Fold.kernel (rowKernel source sourceS)
            (Meaning.FirstOrder.List.decode
              (Meaning.Safe.Meaning.meaning observations observationsS outer)))) := by
  let observeSource : Hom
      (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))
      (SFinite.object (Meaning.Space.Types.space Model.Observed)) :=
    Hom.comp (SFinite.unit _) (Meaning.Safe.Meaning.meaning Model.observe Model.observe_safe)
  let sourceRows := Meaning.FirstOrder.Fold.kernel (rowKernel source sourceS)
    (Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning observations observationsS outer))
  have initialS : Meaning.Safe
      (.lift (Model.start.weaken (.arrow .nat (.real .all))) : Code
        (.arrow .nat (.real .all) :: context) .sfin (.list .nat))
      Set.univ :=
    Meaning.Safe.lift (Meaning.Safe.rename _ (Renaming.weaken (.arrow .nat (.real .all)))
      Model.start_safe.lift_body)
  have observationsUnderS : Meaning.Safe (observations.weaken (.arrow .nat (.real .all)))
      Set.univ := Meaning.Safe.rename _ (Renaming.weaken (.arrow .nat (.real .all))) observationsS
  have foldS := Meaning.Fold.Rule.Fold.foldM_safe initialS sourceS observationsUnderS
  have observeRetS : Meaning.Safe
      (Phrase.ret (Model.observe (context := context)) : Code
        (.list .nat :: .arrow .nat (.real .all) :: context) .prob Model.Observed)
      Set.univ := Meaning.Safe.ret Model.observe_safe
  have insideS : Meaning.Safe
      (Phrase.bind (left := .sfin) (right := .prob)
        (Syntax.Core.Code.foldM (.lift (Model.start.weaken (.arrow .nat (.real .all)))) source
          (observations.weaken (.arrow .nat (.real .all))))
        (.ret Model.observe))
      Set.univ := Meaning.Safe.bind foldS observeRetS
  rw [restoreTable_apply]
  refine (Meaning.Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .sfin)
      (.mem .nat body)
      (Phrase.bind (left := .sfin) (right := .prob)
        (Syntax.Core.Code.foldM (.lift (Model.start.weaken (.arrow .nat (.real .all)))) source
          (observations.weaken (.arrow .nat (.real .all))))
        (.ret Model.observe))
      (Meaning.Safe.bind (Meaning.Safe.mem_firstOrder .nat bodyS (.real .all)) insideS)
      (Meaning.Safe.mem_firstOrder .nat bodyS (.real .all)) insideS outer).trans
    ?_
  refine SFinite.bind_congr
    (congrArg _
      (Meaning.Safe.Values.mem_apply .nat body _ bodyS (.firstOrder .nat (.real .all)) outer))
    fun table => ?_
  change Meaning.Safe.Meaning.meaning _ insideS (table, outer) =
    SFinite.bind (sourceRows (Meaning.FirstOrder.List.encode [], Meaning.Memo.Cache.overlay [] table, outer)) observeSource
  have initialAt : Meaning.Safe.Meaning.meaning
        (.lift (Model.start.weaken (.arrow .nat (.real .all)))) initialS (table, outer) =
      SFinite.pure _ (Meaning.FirstOrder.List.encode []) :=
    (Meaning.Safe.Meaning.rename_at (.lift (Model.start (context := context))) Model.start_safe
        (Renaming.weaken (.arrow .nat (.real .all))) initialS (table, outer) outer
        (fun _ => rfl)).trans
      (Model.start_apply outer)
  have observationsAt : Meaning.Safe.Meaning.meaning
        (observations.weaken (.arrow .nat (.real .all))) observationsUnderS (table, outer) =
      Meaning.Safe.Meaning.meaning observations observationsS outer :=
    Meaning.Safe.Meaning.rename_at observations observationsS
      (Renaming.weaken (.arrow .nat (.real .all))) observationsUnderS (table, outer) outer
      (fun _ => rfl)
  rw [Meaning.Memo.Cache.overlay_nil, rowKernel_run]
  rw [show Meaning.Safe.Meaning.meaning _ insideS (table, outer) = _
      from Meaning.Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .prob) _ _ insideS
        foldS observeRetS (table, outer),
    Meaning.Fold.Laws.foldM_sfin_apply (.lift (Model.start.weaken (.arrow .nat (.real .all))))
      source (observations.weaken (.arrow .nat (.real .all))) foldS initialS sourceS
      observationsUnderS,
    initialAt, SFinite.pure_bind, observationsAt]
  exact SFinite.bind_congr rfl fun _ =>
    (congrArg (Meaning.Space.Monad.Laws.embed .prob _).toFun
        (Meaning.Safe.Rules.ret_everywhere_of _ _ Model.observe_safe _)).trans
      (Meaning.Space.Laws.embed_unit .prob _)

/-- The cache-only runtime fold has the mixture's law for every row list,
including the empty list. -/
@[trust_claim] theorem mixture_cached
    {priorVariance likelihoodVariance : Val context (.real .positive)}
    (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    (observations : Val context (.list (.real .all)))
    (observationsS : Meaning.Safe observations Set.univ) :
    Meaning.Safe.Meaning.meaning
        (Model.cachedMixture n priorVariance likelihoodVariance observations)
        (Model.cachedMixture_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) (observations := observations) priorS
          likelihoodS observationsS) =
      Meaning.Safe.Meaning.meaning (Model.mixture n priorVariance likelihoodVariance observations)
        (Model.mixture_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) (observations := observations) priorS
          likelihoodS observationsS) := by
  apply Hom.ext
  intro outer
  let values : List (Meaning.Space.Types.space (.real .all)).Carrier :=
    Meaning.FirstOrder.List.decode (Meaning.Safe.Meaning.meaning observations observationsS outer)
  let m := Model.chain n priorVariance likelihoodVariance
  let cached : Code ((.real .all) :: Model.Seated :: context) .sfin Model.Seated :=
    Model.cachedStep n priorVariance likelihoodVariance
  let source : Code ((.real .all) :: .list .nat :: .arrow .nat (.real .all) :: context) .sfin
      (.list .nat) := (m.sourceStep ()).rename Model.sourceScope
  have cachedS := Model.cachedStep_safe n (priorVariance := priorVariance)
    (likelihoodVariance := likelihoodVariance) priorS likelihoodS
  have sourceS : Meaning.Safe source Set.univ := Model.sourceStep_safe n
    (priorVariance := priorVariance) (likelihoodVariance := likelihoodVariance) likelihoodS
  let observeSource : Hom
      (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))
      (SFinite.object (Meaning.Space.Types.space Model.Observed)) :=
    Hom.comp (SFinite.unit _) (Meaning.Safe.Meaning.meaning Model.observe Model.observe_safe)
  let observeCache : Hom (Meaning.Space.Types.environment (Model.Seated :: context))
      (SFinite.object (Meaning.Space.Types.space Model.Observed)) :=
    Hom.comp (SFinite.unit _)
      (Meaning.Safe.Meaning.meaning Model.observeCached Model.observeCached_safe)
  let cachedRows : SFinite.Law (Meaning.Space.Types.environment (Model.Seated :: context)) :=
    Meaning.FirstOrder.Fold.kernel (rowKernel cached cachedS) values
      ((Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []), outer)
  let sourceRows : Hom
      (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))
      (SFinite.object
        (Meaning.Space.Types.environment (.list .nat :: .arrow .nat (.real .all) :: context))) :=
    Meaning.FirstOrder.Fold.kernel (rowKernel source sourceS) values
  have cachedAt : Meaning.Safe.Meaning.meaning
        (Model.cachedMixture n priorVariance likelihoodVariance observations)
        (Model.cachedMixture_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) (observations := observations) priorS
          likelihoodS observationsS)
        outer =
      SFinite.bind (domain := Meaning.Space.Types.environment (Model.Seated :: context))
        (codomain := Meaning.Space.Types.space Model.Observed) cachedRows observeCache := by
    exact observedFold_apply (.lift Model.cachedStart) cached observations Model.observeCached
      Model.cachedStart_safe cachedS observationsS Model.observeCached_safe
      (Model.cachedMixture_safe n (priorVariance := priorVariance)
        (likelihoodVariance := likelihoodVariance) (observations := observations) priorS likelihoodS
        observationsS)
      outer (Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode [])
      (Model.cachedStart_apply outer)
  have sourceAt : Meaning.Safe.Meaning.meaning
        (Model.mixture n priorVariance likelihoodVariance observations)
        (Model.mixture_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) (observations := observations) priorS
          likelihoodS observationsS)
        outer =
      SFinite.bind
        (domain := Meaning.Space.Types.environment
          (.list .nat :: .arrow .nat (.real .all) :: context))
        (codomain := Meaning.Space.Types.space Model.Observed)
        (restoreTable (Model.means priorVariance)
          (Model.means_safe (priorVariance := priorVariance) priorS)
          ((Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []), outer))
        (Hom.comp (SFinite.extend observeSource) sourceRows) := by
    have mixtureCode : Model.mixture n priorVariance likelihoodVariance observations =
        Phrase.bind (left := .prob) (right := .sfin) (.mem .nat (Model.means priorVariance))
          (Phrase.bind (left := .sfin) (right := .prob)
            (Syntax.Core.Code.foldM (.lift (Model.start.weaken (.arrow .nat (.real .all))))
              source (observations.weaken (.arrow .nat (.real .all))))
            (.ret Model.observe)) := rfl
    rw [meaning_equal mixtureCode
        (Model.mixture_safe n (priorVariance := priorVariance)
          (likelihoodVariance := likelihoodVariance) (observations := observations) priorS
          likelihoodS observationsS)
        (Meaning.Safe.bind
          (Meaning.Safe.mem_firstOrder .nat
            (Model.means_safe (priorVariance := priorVariance) priorS) (.real .all))
          (Meaning.Safe.bind
            (Meaning.Fold.Rule.Fold.foldM_safe
              (Meaning.Safe.lift (Meaning.Safe.rename _ (Renaming.weaken (.arrow .nat (.real .all)))
                Model.start_safe.lift_body))
              sourceS (Meaning.Safe.rename _ _ observationsS))
            (Meaning.Safe.ret Model.observe_safe)))]
    exact sourceFold_apply (body := Model.means priorVariance) (source := source)
      (Model.means_safe (priorVariance := priorVariance) priorS) sourceS observationsS outer
  have fused := Meaning.FirstOrder.Fold.kernel_fusion
    (restoreTable (Model.means priorVariance)
      (Model.means_safe (priorVariance := priorVariance) priorS))
    (rowKernel source sourceS) (rowKernel cached cachedS) values
    (fun row _ point => cachedStep_restore n priorS likelihoodS row point)
    ((Meaning.FirstOrder.List.encode [], Meaning.FirstOrder.List.encode []), outer)
  have observedFusion := congrArg (fun law => SFinite.bind law observeSource) fused
  rw [SFinite.bind_assoc, SFinite.bind_assoc] at observedFusion
  rw [cachedAt, sourceAt]
  refine Eq.trans ?_ observedFusion
  rw [rowKernel_run, rowKernel_run]
  refine cachedRest_reached n priorS likelihoodS outer values _ _ fun state held => ?_
  change observeCache (state, outer) =
    SFinite.bind (restoreTable (Model.means priorVariance) (Model.means_safe (priorVariance := priorVariance) priorS) (state, outer)) observeSource
  obtain ⟨rawSeating, rawCache⟩ := state
  obtain ⟨seating, rfl⟩ : ∃ seated : List Nat, Meaning.FirstOrder.List.encode (element := .nat) seated = rawSeating :=
    ⟨Meaning.FirstOrder.List.decode rawSeating, Meaning.FirstOrder.List.encode_decode rawSeating⟩
  obtain ⟨cache, rfl⟩ : ∃ held : Meaning.FirstOrder.MemoCache.Cache (.real .all), Meaning.FirstOrder.List.encode (element := .product .nat (.real .all)) held = rawCache :=
    ⟨Meaning.FirstOrder.List.decode rawCache, Meaning.FirstOrder.List.encode_decode rawCache⟩
  simp only [Reached, Meaning.FirstOrder.List.decode_encode] at held
  rw [restoreTable_apply]
  have same : ∀ table,
      observeSource
          (Meaning.FirstOrder.List.encode seating, Meaning.Memo.Cache.overlay cache table, outer) =
        observeCache
          ((Meaning.FirstOrder.List.encode seating, Meaning.FirstOrder.List.encode cache),
            outer) := by
    intro table
    exact congrArg (SFinite.pure _) (seen_observe seating cache outer table held.2.2)
  let tableLaw : Probability.Law (Meaning.Space.Types.space (.arrow .nat (.real .all))) :=
    Meaning.Space.Countable.memValue .nat (.real .all)
      (Meaning.Safe.Meaning.meaning (Model.means priorVariance)
        (Model.means_safe (priorVariance := priorVariance) priorS))
      outer
  refine (SFinite.bind_probability_const (SFinite.ofProbability tableLaw)
      (SFinite.ofProbability_probability tableLaw)
      (observeCache ((Meaning.FirstOrder.List.encode seating, Meaning.FirstOrder.List.encode cache),
        outer))).symm.trans
    ?_
  exact SFinite.bind_congr rfl fun table => (same table).symm

end Cached

/-! ### The filter over an open step -/

section Filter

open Probability.Measure RePPL.Ch.Syntax RePPL.Ch.Meaning.FirstOrder.Buildable RePPL.Ch.Carrier.Space RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.ADEV RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.SMC RePPL.Inference.Exact.Plan RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded RePPL.Inference.Weighted.Answer RePPL.Inference.SMC.RunSMC RePPL.Inference.SMC.Templates RePPL.Inference.SMC.Prefixes

variable {α : Type} {source : Space α} {environment : FirstOrderContext context}
  {encoding : Encoding source environment} {count : Nat} [NeZero count]
  {priorVariance likelihoodVariance : Val context (.real .positive)}

/-- The observation as a pure value, its evidence from its buildability alone. -/
noncomputable def observation :
    ChurchValue (FirstOrderContext.cons Model.stateType environment) Model.observedType :=
  ⟨Model.observeCached,
    ⟨Buildable.pure Model.observedType rfl,
      Meaning.Measurable.Evidence.valueMeasurable _ Model.observedType Model.observeCached
        (Buildable.pure Model.observedType rfl)⟩⟩

/-- The first cached state in every particle, including at an empty row list. -/
noncomputable def first :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (.lift (Model.cachedStart (context := context))) encoding := by
  apply_rule populationOfWeighted (initial := by apply_rule liftWeighted)

/-- One row-open step is reused by the population fold at every runtime row. -/
@[trust_claim] noncomputable def filter (priorS : Meaning.Safe priorVariance Set.univ)
    (likelihoodS : Meaning.Safe likelihoodVariance Set.univ)
    (observations : Val context (.list (.real .all))) (observationsP : Pure observations)
    (extend : Encoded.WeightedStepAnswer (Space.product source (FirstOrder.real .all).space)
      (FirstOrderContext.cons (.real .all) environment) Model.stateType
      ((Model.chain n priorVariance likelihoodVariance).targetStep ())
      (Encoding.extend (.real .all) (inner := encoding))) :
    RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (Model.mixture n priorVariance likelihoodVariance observations) encoding := by
  let rowEnv := FirstOrderContext.cons (.real .all) environment
  let rowEncoding := Encoding.extend (.real .all) (inner := encoding)
  let stepAnswer : Encoded.WeightedSamplerAnswer
      (Space.product (Space.product source (FirstOrder.real .all).space) Model.stateType.space)
      (FirstOrderContext.cons Model.stateType rowEnv)
      (((Model.chain n priorVariance likelihoodVariance).targetStep ()).rename
          Meaning.Space.Laws.swap |>.rename
        Meaning.Space.Laws.swap)
      (Encoding.extend Model.stateType (inner := rowEncoding)) :=
    Answer.retarget
      (prefixSwap_twice ((Model.chain n priorVariance likelihoodVariance).targetStep ())).symm
      extend
  let population : RePPL.Inference.Exact.Encoded.WeightedPopulationAnswer source environment count
      (Syntax.Core.Code.foldM (.lift Model.cachedStart)
        (Model.cachedStep n priorVariance likelihoodVariance) observations)
      encoding := by
    let rows : ChurchValue environment (.list (FirstOrder.real .all)) :=
      ⟨observations,
        ⟨observationsP,
          Meaning.Measurable.Evidence.valueMeasurable environment (.list (FirstOrder.real .all))
            observations observationsP⟩⟩
    exact runSMC (rowType := (FirstOrder.real .all)) (rows := rows) (first (count := count))
      (bootstrapRow (rowType := (FirstOrder.real .all)) stepAnswer)
  let answer := observed (currentType := Model.stateType) (observation (environment := environment)) population
  exact { exhibit := answer.exhibit
          holds := answer.holds.elim fun target held =>
            held.elim fun witness held =>
              ⟨target, witness,
                ⟨Model.mixture_safe n priorS likelihoodS (Meaning.Safe.of_pure observationsP _),
                  held.1.elim fun _ denotes =>
                    denotes.trans (congrArg (Probability.QuasiBorel.Hom.comp _)
                      (mixture_cached n priorS likelihoodS observations
                        (Meaning.Safe.of_pure observationsP _)))⟩,
                held.2⟩ }

end Filter

/-! ### The filter as a program

`filter`'s exhibit written out over its steps' samplers, so a caller can lower
and run what the answer delivers. -/

section Program

open RePPL.Inference.Core.Agreement RePPL.Inference.Core.Algebra RePPL.Inference.Core.Answer RePPL.Inference.Core RePPL.Inference.Core.Explain RePPL.Inference.Core.Guarantee RePPL.Inference.Core.Law RePPL.Inference.Core.Request RePPL.Inference.Core.RequestMetadata RePPL.Inference.Core.RequestMetadata.State RePPL.Inference.Core.Rules RePPL.Inference.Core.Tactic.LoadFault RePPL.Inference.Derive RePPL.Inference.Derive.ADEV RePPL.Inference.Derive.Continuous RePPL.Inference.Core.Tactic.Decision RePPL.Inference.Derive.Density RePPL.Inference.Derive.Jacobian RePPL.Inference.Derive.Laws RePPL.Inference.Derive.Reexhibit RePPL.Inference.Derive.Refute RePPL.Inference.Derive.Refute.Point RePPL.Inference.Derive.Request RePPL.Inference.Core.Tactic.SiteFold RePPL.Inference.Derive.Cut RePPL.Inference.Derive.Trace RePPL.Inference.Derive.Trace.Evidence RePPL.Inference.Derive.Trace.Runs RePPL.Inference.SMC RePPL.Inference.Exact.Plan RePPL.Inference.SMC.Forms.Population RePPL.Inference.Exact.Tools RePPL.Inference.Exact.Encoded

/-- One sampler reads the current state and the runtime observation. -/
abbrev StepProgram (context : Ctx) : Type :=
  Code (Model.Seated :: (.real .all) :: context) .prob (.product Model.Seated (.real .nonneg))

variable (count : Nat) [NeZero count]

/-- The empty seating and cache at unit weight. -/
def firstProgram : Code context .prob (.product Model.Seated (.real .nonneg)) :=
  weightedProgram Model.cachedStart (ch% 1)

/-- One fixed population fold, observed through each lane's cache. -/
def filterProgram (step : StepProgram context) (observations : Val context (.list (.real .all))) :
    Code context .prob (populationTy count Model.Observed) :=
  ch% do
    let population ← Syntax.Core.Code.foldM (replicateProgram count firstProgram)
      (Prefixes.prefixPopulationStep step) observations
    lanewiseProgram count Model.observeCached

/-- A run's summary of a population: its mean weight, and the lengths of its
lanes' seatings added up. It is not part of what `filter` delivers. -/
def runSummary :
    Val (populationTy count Model.Observed :: context) (.product (.real .nonneg) (.real .all)) :=
  ch% population ⊢ (meanWeightValue count,
    ∑ lane : Fin [count], foldr (fun (label : ℕ) => fun (total : ℝ) => total + 1) 0 population[lane].1.1)

/-- The filter's program followed by the caller's two-scalar summary. -/
def filterRun (step : StepProgram context) (observations : Val context (.list (.real .all))) :
    Code context .prob (.product (.real .nonneg) (.real .all)) :=
  ch% do
    let population ← filterProgram count step observations
    return runSummary count

end Program

end Examples.Studies.PitmanYorFilter
