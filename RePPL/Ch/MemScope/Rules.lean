module

public import RePPL.Ch.MemScope.Fragment

/-!
# The rules for folds and tables

`fold_related` carries a runtime list through a related step, and `mem_related` is
the table's rule. Each takes related inputs and gives a related computation, with
no law of the whole program among its premises.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Rules

open Probability Probability.QuasiBorel

/-- Two source laws that agree where the overlay lands are related alike. -/
theorem _root_.RePPL.Ch.MemScope.Relation.Comp.congr_overlay {ty : Syntax.Type.Ty}
    {related : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop}
    {state : World.St}
    {first second : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space ty))}
    {cached : (Cache (Cache.CV ty)).Carrier} (holds : Relation.Comp related state first cached)
    (same : ∀ point,
      first (World.overlayAt state.world state.heap point) =
        second (World.overlayAt state.world state.heap point)) :
    Relation.Comp related state second cached := by
  intro Z kernel observer hypothesis
  refine Eq.trans (World.run_congr state fun point => ?_) (holds Z kernel observer hypothesis)
  refine Eq.trans (SFinite.bindContext_apply second kernel _) ?_
  refine Eq.trans ?_ (SFinite.bindContext_apply first kernel _).symm
  exact congrArg (fun law => SFinite.bind law _) (same point).symm

/-- A cache computation given in context is the same computation at its point. -/
theorem cunit_point {P A : Space Meaning.Space.Types.randomSource} (value : Hom P A)
    (point : P.Carrier) : Cache.cunit value point = Relation.cret (value point) :=
  Hom.ext fun _ => rfl

theorem _root_.RePPL.Ch.MemScope.Relation.Comp.cunit {ty : Syntax.Type.Ty}
    {related : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop}
    {P : Space Meaning.Space.Types.randomSource} {state : World.St}
    {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)}
    (image : Hom P (Cache.CV ty)) (point : P.Carrier) (held : related state value (image point)) :
    Relation.Comp related state (Hom.comp (SFinite.unit _) value) (Cache.cunit image point) := by
  rw [cunit_point]
  exact Relation.Comp.pure held

/-- Sequencing, with the cache's `cbind` as the computation. -/
theorem _root_.RePPL.Ch.MemScope.Relation.Comp.cbind {ty result : Syntax.Type.Ty}
    {related : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop}
    {further : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space result) →
      (Cache.CV result).Carrier →
      Prop}
    {P : Space Meaning.Space.Types.randomSource} {state : World.St}
    {law : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space ty))}
    (source : Hom P (Cache (Cache.CV ty)))
    (next : Hom (Space.product P (Cache.CV ty)) (Cache (Cache.CV result))) (point : P.Carrier)
    (first : Relation.Comp related state law (source point))
    (body : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
      (SFinite.object (Meaning.Space.Types.space result)))
    (rest : ∀ (later : World.St) (order : World.Le state later)
      (value : Hom (World.Omega later.world) (Meaning.Space.Types.space ty))
      (image : (Cache.CV ty).Carrier),
      related later value image →
        Relation.Comp further later (Hom.comp body (Space.pair order.extension.proj value))
          (next (point, image))) :
    Relation.Comp further state (SFinite.bindContext law body) (Cache.cbind source next point) :=
  Relation.Comp.bind first body (Cache.ckont next point) (fun image => next (point, image))
    (fun _ _ => rfl) rest _ fun heap => Cache.cbind_apply source next point heap

/-! ### Environments -/

/-- The relation on environments. -/
def EnvRel :
    (context : Syntax.Core.Ctx) →
      (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.environment context) →
      (Cache.CEnv context).Carrier →
      Prop
  | [], _, _, _ => True
  | ty :: context, state, env, image =>
      Relation.V ty state (Hom.comp (Space.first _ _) env) image.1 ∧
        EnvRel context state (Hom.comp (Space.second _ _) env) image.2

theorem EnvRel.mono :
    (context : Syntax.Core.Ctx) →
      {state later : World.St} →
      (order : World.Le state later) →
      {env : Hom (World.Omega state.world) (Meaning.Space.Types.environment context)} →
      {image : (Cache.CEnv context).Carrier} →
      EnvRel context state env image →
      EnvRel context later (Hom.comp env order.extension.proj) image
  | [], _, _, _, _, _, _ => trivial
  | ty :: context, _, _, order, _, _, held =>
      ⟨Relation.V.mono ty order held.1, EnvRel.mono context order held.2⟩

theorem EnvRel.lookup :
    {context : Syntax.Core.Ctx} →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var context ty) →
      {state : World.St} →
      {env : Hom (World.Omega state.world) (Meaning.Space.Types.environment context)} →
      {image : (Cache.CEnv context).Carrier} →
      EnvRel context state env image →
      Relation.V ty state (Hom.comp (Meaning.Space.Types.lookup boundVar) env)
        (Cache.clookup boundVar image)
  | _, _, .head, _, _, _, held => held.1
  | _, _, .tail boundVar, _, _, _, held => EnvRel.lookup boundVar held.2

/-- A data variable's cache value. -/
theorem data_lookup :
    {data context : Syntax.Core.Ctx} →
      (select : Syntax.Binding.Renaming data context) →
      (dataVars : Fragment.AllData data) →
      {ty : Syntax.Type.Ty} →
      (boundVar : Syntax.Core.Var data ty) →
      (image : (Cache.CEnv context).Carrier) →
      ∃ isData : Cache.Data ty,
        Meaning.Space.Types.lookup boundVar (Fragment.dataEnv select dataVars image) =
          Cache.toSpace isData (Cache.clookup (select boundVar) image)
  | _ :: _, _, _, dataVars, _, .head, _ => ⟨dataVars.1, rfl⟩
  | _ :: _, _, select, dataVars, _, .tail boundVar, image =>
      data_lookup (fun other => select (.tail other)) dataVars.2 boundVar image

/-- A data selection reads the same at every point the overlay lands. -/
theorem select_agree {data context : Syntax.Core.Ctx}
    (select : Syntax.Binding.Renaming data context) (dataVars : Fragment.AllData data)
    {state : World.St}
    {env : Hom (World.Omega state.world) (Meaning.Space.Types.environment context)}
    {image : (Cache.CEnv context).Carrier} (held : EnvRel context state env image)
    (point : (World.Omega state.world).Carrier) {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var data ty) :
    Meaning.Space.Types.lookup (select boundVar)
        (env (World.overlayAt state.world state.heap point)) =
      Meaning.Space.Types.lookup boundVar (Fragment.dataEnv select dataVars image) := by
  obtain ⟨isData, same⟩ := data_lookup select dataVars boundVar image
  rw [same]
  exact Relation.V.to_data ty isData (EnvRel.lookup (select boundVar) held) point

/-- A renamed phrase over data variables does not move across the overlay. -/
theorem rename_fixed {data context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (select : Syntax.Binding.Renaming data context) (dataVars : Fragment.AllData data)
    (phrase : Syntax.Core.Phrase data judgment) (safe : Meaning.Safe phrase Measure.Set.univ)
    (renamed : Meaning.Safe (phrase.rename select) Measure.Set.univ) {state : World.St}
    {env : Hom (World.Omega state.world) (Meaning.Space.Types.environment context)}
    {image : (Cache.CEnv context).Carrier} (held : EnvRel context state env image)
    (point : (World.Omega state.world).Carrier) :
    Meaning.Safe.Meaning.meaning (phrase.rename select) renamed
        (env (World.overlayAt state.world state.heap point)) =
      Meaning.Safe.Meaning.meaning phrase safe (Fragment.dataEnv select dataVars image) :=
  Meaning.Safe.Meaning.rename_at phrase safe select renamed _ _
    (select_agree select dataVars held point)

/-! ### Folds -/

section Fold

variable {element result : Syntax.Type.Ty}

/-- The source fold's step, read at a context. -/
noncomputable def foldValueStep {X : Space Meaning.Space.Types.randomSource}
    (step : Hom X (Meaning.Space.Types.space (.arrow element (.arrow result result)))) :
    Hom
      (Space.product (Meaning.Space.Types.space element)
        (Space.product (Meaning.Space.Types.space result) X))
      (Meaning.Space.Types.space result) :=
  Hom.comp (Space.evaluate _ _)
    (Space.pair
      (Hom.comp (Space.evaluate _ _)
        (Space.pair (Hom.comp step (Hom.comp (Space.second _ _) (Space.second _ _)))
          (Space.first _ _)))
      (Hom.comp (Space.first _ _) (Space.second _ _)))

theorem fold_next {X : Space Meaning.Space.Types.randomSource} (elementData : Cache.Data element)
    (stepAt : Hom X (Cache.CV (.arrow element (.arrow result result)))) (point : X.Carrier)
    (state : World.St)
    (step : Hom (World.Omega state.world)
      (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (stepHeld : Relation.V (.arrow element (.arrow result result)) state step (stepAt point))
    (head : (Meaning.Space.Types.space element).Carrier)
    (restCache : (Cache (Cache.CV result)).Carrier) (later : World.St)
    (order : World.Le state later)
    (value : Hom (World.Omega later.world) (Meaning.Space.Types.space result))
    (image : (Cache.CV result).Carrier) (held : Relation.V result later value image) :
    Relation.Comp (Relation.V result) later
      (Hom.comp (SFinite.unit _)
        (Hom.comp (Space.evaluate _ _)
          (Space.pair
            (Hom.comp (Space.evaluate _ _)
              (Space.pair (Hom.comp step order.extension.proj)
                (Hom.constant _ (Meaning.Space.Types.space element) head)))
            value)))
      (Fragment.foldNext elementData stepAt ((head, restCache, point), image)) := by
  have function := stepHeld later order (Hom.constant _ _ head) (Cache.ofSpace elementData head)
    (Relation.V.constant _ elementData later head)
  refine Relation.Comp.congr
    (Relation.Comp.cbind (related := Relation.V (.arrow result result))
      (further := Relation.V result)
      (P := Space.product
        (Space.product (Meaning.Space.Types.space element)
          (Space.product (Cache (Cache.CV result)) X))
        (Cache.CV result))
      (Hom.comp (Space.evaluate _ _)
        (Space.pair
          (Hom.comp stepAt
            (Hom.comp (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))
          (Hom.comp (Cache.ofSpace elementData) (Hom.comp (Space.first _ _) (Space.first _ _)))))
      (Hom.comp (Space.evaluate _ _)
        (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))
      ((head, restCache, point), image) function
      (Hom.comp (SFinite.unit _)
        (Hom.comp (Space.evaluate _ _)
          (Space.pair (Space.second _ _) (Hom.comp value (Space.first _ _)))))
      fun later' order' function' functionImage functionHeld =>
        Relation.Comp.congr
          (functionHeld later' (World.Le.refl later') (Hom.comp value order'.extension.proj) image
            (Relation.V.mono result order' held))
          fun _ => rfl)
    fun other =>
      Relation.bindContext_unit
        (Hom.comp (Space.evaluate _ _)
          (Space.pair (Hom.comp step order.extension.proj)
            (Hom.constant _ (Meaning.Space.Types.space element) head)))
        _ other

theorem fold_cons {X : Space Meaning.Space.Types.randomSource} (elementData : Cache.Data element)
    (stepAt : Hom X (Cache.CV (.arrow element (.arrow result result))))
    (initialAt : Hom X (Cache.CV result)) (point : X.Carrier) (state : World.St)
    (step : Hom (World.Omega state.world)
      (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (initial : Hom (World.Omega state.world) (Meaning.Space.Types.space result))
    (stepHeld : Relation.V (.arrow element (.arrow result result)) state step (stepAt point))
    (head : (Meaning.Space.Types.space element).Carrier)
    (tail : List (Meaning.Space.Types.space element).Carrier)
    (rest : Relation.Comp (Relation.V result) state
      (Hom.comp (SFinite.unit _) (Space.listFoldAt initial (foldValueStep step) tail))
      (tail.foldr (fun head rest => Fragment.foldStep elementData stepAt (head, rest, point))
        (Cache.cunit initialAt point))) :
    Relation.Comp (Relation.V result) state
      (Hom.comp (SFinite.unit _) (Space.listFoldAt initial (foldValueStep step) (head :: tail)))
      ((head :: tail).foldr
        (fun head rest => Fragment.foldStep elementData stepAt (head, rest, point))
        (Cache.cunit initialAt point)) := by
  let restCache := tail.foldr
    (fun head rest => Fragment.foldStep elementData stepAt (head, rest, point))
    (Cache.cunit initialAt point)
  exact Relation.Comp.congr
    (Relation.Comp.cbind (related := Relation.V result) (further := Relation.V result)
      (P := Space.product (Meaning.Space.Types.space element)
        (Space.product (Cache (Cache.CV result)) X))
      (Hom.comp (Space.first _ _) (Space.second _ _)) (Fragment.foldNext elementData stepAt)
      (head, restCache, point) rest
      (Hom.comp (SFinite.unit _)
        (Hom.comp (Space.evaluate _ _)
          (Space.pair
            (Hom.comp (Space.evaluate _ _)
              (Space.pair (Hom.comp step (Space.first _ _))
                (Hom.constant _ (Meaning.Space.Types.space element) head)))
            (Space.second _ _))))
      fun later order value image held =>
        Relation.Comp.congr
          (fold_next elementData stepAt point state step stepHeld head restCache later order value
            image held)
          fun _ => rfl)
    fun other =>
      Relation.bindContext_unit (Space.listFoldAt initial (foldValueStep step) tail) _ other

/-- **The fold rule.** At a list the cache has as data, a source fold is related
to the cache's fold, however the step's reads depend on the state so far. -/
theorem fold_related {X : Space Meaning.Space.Types.randomSource} (elementData : Cache.Data element)
    (stepAt : Hom X (Cache.CV (.arrow element (.arrow result result))))
    (initialAt : Hom X (Cache.CV result)) (point : X.Carrier) (state : World.St)
    (step : Hom (World.Omega state.world)
      (Meaning.Space.Types.space (.arrow element (.arrow result result))))
    (initial : Hom (World.Omega state.world) (Meaning.Space.Types.space result))
    (stepHeld : Relation.V (.arrow element (.arrow result result)) state step (stepAt point))
    (initialHeld : Relation.V result state initial (initialAt point)) :
    (values : List (Meaning.Space.Types.space element).Carrier) →
      Relation.Comp (Relation.V result) state
        (Hom.comp (SFinite.unit _) (Space.listFoldAt initial (foldValueStep step) values))
        (values.foldr (fun head rest => Fragment.foldStep elementData stepAt (head, rest, point))
          (Cache.cunit initialAt point))
  | [] => Relation.Comp.cunit initialAt point initialHeld
  | head :: tail =>
      fold_cons elementData stepAt initialAt point state step initial stepHeld head tail
        (fold_related elementData stepAt initialAt point state step initial stepHeld initialHeld
          tail)

end Fold

/-! ### The fundamental lemma -/

/-- The source's lift, everywhere. -/
theorem lift_everywhere {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code .prob ty))
    (safe : Meaning.Safe (Syntax.Core.Phrase.lift body) Measure.Set.univ)
    (bodySafe : Meaning.Safe body Measure.Set.univ)
    (point : (Meaning.Space.Types.environment context).Carrier) :
    Meaning.Safe.Meaning.meaning (Syntax.Core.Phrase.lift body) safe point =
      SFinite.ofProbability (Meaning.Safe.Meaning.meaning body bodySafe point) := by
  refine (Meaning.Safe.Meaning.meaning_apply _ safe point).trans
    ((Meaning.Safe.lift_apply body safe ⟨point, trivial⟩).trans ?_)
  exact congrArg SFinite.ofProbability (Meaning.Safe.Meaning.meaningOn_eq_meaning body bodySafe _ _)

/-! ### `mem` -/

section Mem

variable {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}

theorem map_eq_bind {A B : Space Meaning.Space.Types.randomSource} (function : Hom A B)
    (law : (SFinite.object A).Carrier) :
    SFinite.map function law = SFinite.bind law (Hom.comp (SFinite.unit _) function) :=
  rfl

theorem readKernel_hit (equality : KeyEquality (Meaning.Space.Types.space key))
    (keyIsData : Cache.Data key)
    (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)))
    (identity : Nat) (captured : (Meaning.Space.Types.environment data).Carrier)
    (given : (Cache.CV key).Carrier) (heap : Cache.Heap.Carrier)
    {value : (Meaning.Space.Types.space result).Carrier}
    (stored : Cache.cells key result heap identity (Cache.toSpace keyIsData given) =
      Sum.inl value) :
    Fragment.readKernel equality keyIsData resultData body
        (((identity, captured), given), heap) =
      SFinite.pure _ (Cache.ofSpace resultData value, heap) :=
  Cache.caseSum_inl (scrutinee := Fragment.readCell result keyIsData) stored

theorem readKernel_miss (equality : KeyEquality (Meaning.Space.Types.space key))
    (keyIsData : Cache.Data key)
    (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)))
    (identity : Nat) (captured : (Meaning.Space.Types.environment data).Carrier)
    (given : (Cache.CV key).Carrier) (heap : Cache.Heap.Carrier)
    (unread : Cache.cells key result heap identity (Cache.toSpace keyIsData given) = Sum.inr ()) :
    Fragment.readKernel equality keyIsData resultData body
        (((identity, captured), given), heap) =
      SFinite.map
        (Space.pair (Cache.ofSpace resultData)
          (Hom.comp (Cache.storeHom key result equality)
            (Space.pair (Hom.constant _ _ ((heap, identity), Cache.toSpace keyIsData given))
              (Hom.identity _))))
        (SFinite.ofProbability (body (Cache.toSpace keyIsData given, captured))) := by
  have unreadAt : Fragment.readCell (data := data) result keyIsData
        (((identity, captured), given), heap) = Sum.inr () := unread
  refine (Cache.caseSum_inr (scrutinee := Fragment.readCell result keyIsData)
      (left := Fragment.readHit resultData)
      (right := Hom.comp (Fragment.readMiss equality keyIsData resultData body)
        (Space.first _ _))
      unreadAt).trans
    ?_
  let function : Hom (Meaning.Space.Types.space result)
      (Space.product (Cache.CV result) Cache.Heap) :=
    Space.pair (Cache.ofSpace resultData)
      (Hom.comp (Cache.storeHom key result equality)
        (Space.pair (Hom.constant _ _ ((heap, identity), Cache.toSpace keyIsData given))
          (Hom.identity _)))
  refine Eq.trans ?_ (map_eq_bind function _).symm
  refine (SFinite.bindContext_apply (Fragment.readLaw keyIsData body)
      (Fragment.readStore equality keyIsData resultData)
      (((identity, captured), given), heap)).trans
    ?_
  exact congrArg
    (SFinite.bind (SFinite.ofProbability (body (Cache.toSpace keyIsData given, captured))))
    (Hom.ext fun _ => rfl)

/-- The world's entry for a table allocated at captured data. -/
noncomputable def memEntry (keyEvidence : Syntax.Core.Key key)
    (resultEvidence : Syntax.FirstOrder result) (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)))
    (captured : (Meaning.Space.Types.environment data).Carrier) : World.Entry where
  key := key
  result := result
  keyEvidence := keyEvidence
  resultEvidence := resultEvidence
  resultData := resultData
  body := fun at_ => body (at_, captured)
  law := Meaning.Space.Countable.memValue keyEvidence resultEvidence body captured
  product := Table.memValue_product keyEvidence resultEvidence body captured

end Mem

/-- **The `mem` rule.** A table whose initializer reads only data is related to the
handle the cache allocates. -/
theorem mem_related {context data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (select : Syntax.Binding.Renaming data context) (dataVars : Fragment.AllData data)
    (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
    (resultData : Cache.Data result) (body : Syntax.Core.Phrase (key :: data) (.code .prob result))
    (safe : Meaning.Safe body Measure.Set.univ)
    (whole : Meaning.Safe (Syntax.Core.Phrase.mem keyEvidence (body.rename select.lift))
      Measure.Set.univ)
    (state : World.St)
    (env : Hom (World.Omega state.world) (Meaning.Space.Types.environment context))
    (image : (Cache.CEnv context).Carrier) (held : EnvRel context state env image) :
    Relation.Comp (Relation.V (.arrow key result)) state
      (Hom.comp (Meaning.Space.Monad.Laws.embed .prob _)
        (Hom.comp
          (Meaning.Safe.Meaning.meaning
            (Syntax.Core.Phrase.mem keyEvidence (body.rename select.lift)) whole)
          env))
      ((Fragment.Frag.mem select dataVars keyEvidence resultEvidence resultData body safe).translate
        image) := by
  let captured := Fragment.dataEnv select dataVars image
  let equality := Cache.keyEquality keyEvidence
  let entry :=
    memEntry keyEvidence resultEvidence resultData (Meaning.Safe.Meaning.meaning body safe) captured
  let handle := Fragment.handleHom equality (Cache.keyData keyEvidence) resultData
    (Meaning.Safe.Meaning.meaning body safe) (state.world.length, captured)
  have renamedSafe : Meaning.Safe (body.rename select.lift) Measure.Set.univ :=
    Meaning.Safe.rename body _ safe
  refine Relation.alloc_related state entry _ ?_ handle ?_ _ ?_
  · intro point
    have tableLaw : Meaning.Safe.Meaning.meaning
          (Syntax.Core.Phrase.mem keyEvidence (body.rename select.lift)) whole =
        Meaning.Space.Countable.memValue keyEvidence resultEvidence
          (Meaning.Safe.Meaning.meaning (body.rename select.lift) renamedSafe) :=
      Meaning.Safe.Values.mem_firstOrder keyEvidence _ renamedSafe resultEvidence
    show SFinite.ofProbability (Meaning.Safe.Meaning.meaning
        (Syntax.Core.Phrase.mem keyEvidence (body.rename select.lift)) whole
        (env (World.overlayAt state.world state.heap point))) = SFinite.ofProbability entry.law
    rw [tableLaw]
    refine congrArg SFinite.ofProbability
      (Meaning.Space.Countable.memValue_congr_at keyEvidence resultEvidence _ _ fun at_ => ?_)
    refine Meaning.Safe.Meaning.rename_at body safe select.lift renamedSafe _ _ ?_
    exact Meaning.Space.Renaming.renamed_agreement select _ _
      (select_agree select dataVars held point) at_
  · intro later extension input given inputHeld
    refine Relation.read_related entry state.world equality later extension input given
      (Cache.keyData keyEvidence) inputHeld (handle given) ?_ ?_
    · intro value stored
      exact readKernel_hit equality (Cache.keyData keyEvidence) resultData
        (Meaning.Safe.Meaning.meaning body safe) state.world.length captured given later.heap stored
    · intro unread
      exact readKernel_miss equality (Cache.keyData keyEvidence) resultData
        (Meaning.Safe.Meaning.meaning body safe) state.world.length captured given later.heap unread
  · have counter : state.heap.1 = state.world.length := state.fresh
    show SFinite.pure (Space.product (Cache.CV (.arrow key result)) Cache.Heap)
        (Fragment.handleHom equality (Cache.keyData keyEvidence) resultData
            (Meaning.Safe.Meaning.meaning body safe) (state.heap.1, captured),
          Fragment.bumpHom state.heap) = _
    rw [counter]
    rfl

/-- Sequencing after a value. -/
theorem _root_.RePPL.Ch.MemScope.Relation.Comp.vbind {ty result : Syntax.Type.Ty}
    {related : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space ty) →
      (Cache.CV ty).Carrier →
      Prop}
    {further : (state : World.St) →
      Hom (World.Omega state.world) (Meaning.Space.Types.space result) →
      (Cache.CV result).Carrier →
      Prop}
    {P : Space Meaning.Space.Types.randomSource} {state : World.St}
    {value : Hom (World.Omega state.world) (Meaning.Space.Types.space ty)}
    (source : Hom P (Cache (Cache.CV ty)))
    (next : Hom (Space.product P (Cache.CV ty)) (Cache (Cache.CV result))) (point : P.Carrier)
    (first : Relation.Comp related state (Hom.comp (SFinite.unit _) value) (source point))
    (target : Hom (World.Omega state.world) (SFinite.object (Meaning.Space.Types.space result)))
    (body : Hom (Space.product (World.Omega state.world) (Meaning.Space.Types.space ty))
      (SFinite.object (Meaning.Space.Types.space result)))
    (same : ∀ other, body (other, value other) = target other)
    (rest : ∀ (later : World.St) (order : World.Le state later)
      (input : Hom (World.Omega later.world) (Meaning.Space.Types.space ty))
      (image : (Cache.CV ty).Carrier),
      related later input image →
        Relation.Comp further later (Hom.comp body (Space.pair order.extension.proj input))
          (next (point, image))) :
    Relation.Comp further state target (Cache.cbind source next point) :=
  Relation.Comp.congr (Relation.Comp.cbind source next point first body rest) fun other =>
    (Relation.bindContext_unit value body other).trans (same other)

end RePPL.Ch.MemScope.Rules
