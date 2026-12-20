module
meta import Trust.Claim

public import RePPL.Distributions.Stick.CanonicalSource
public import RePPL.Distributions.Stick.History

@[expose] public section

set_option autoImplicit false

namespace RePPL.Distributions.Stick.JointSource

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Fold.Laws RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Rules RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Traversal RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Substitution RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Safe.Values
open Probability Probability.QuasiBorel
open Probability.Real.Construction.Dedekind

attribute [local instance] Classical.propDecidable
attribute [local implicit_reducible] Probability.QuasiBorel.Space.list

variable {context : Ctx} {element : Ty}

abbrev View (element : Ty) : Ty := .product (.list .nat) (.list element)
abbrev RawContext (context : Ctx) (element : Ty) : Ctx :=
  .list .nat :: .arrow .nat element :: context

def capture :
    Renaming (element :: .nat :: View element :: context)
      (element :: .nat :: View element :: RawContext context element) :=
  Renaming.lift (Renaming.lift (Renaming.lift (fun {_} boundVar => .tail (.tail boundVar))))

def localProject (effect : Code (element :: .nat :: View element :: context) .sfin .unit) :
    Code (RawContext context element) .sfin (View element) :=
  let canonical : Val (RawContext context element) (View element) :=
    CanonicalSource.view (ch% table, keys ⊢ table) (ch% table, keys ⊢ keys)
  let retained : Val (View element :: RawContext context element) (.list element) :=
    Replay.read (ch% table, keys, saved ⊢ table) (ch% table, keys, saved ⊢ keys)
  ch% do
    let canonicalView ← lift (pure canonical)
    Replay.project (effect.rename capture) retained (ch% table, keys, saved ⊢ saved)

@[trust_claim] theorem localProject_safe
    {effect : Code (element :: .nat :: View element :: context) .sfin .unit}
    (effectSafe : Safe effect Measure.Set.univ) : Safe (localProject effect) Measure.Set.univ :=
  Safe.bind (Safe.lift (Safe.ret (CanonicalSource.view_safe (Safe.var _) (Safe.var _))))
    (Replay.project_safe (Safe.rename _ _ effectSafe) (Replay.read_safe (Safe.var _) (Safe.var _))
      (Safe.var _))

@[trust_claim] theorem capture_apply
    (effect : Code (element :: .nat :: View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (view : (space (View element)).Carrier) (keys : (space (.list .nat)).Carrier)
    (table : (space (.arrow .nat element)).Carrier) (index : Nat)
    (value : (space element).Carrier) :
    meaning (effect.rename capture) (Safe.rename _ _ effectSafe)
        (value, index, view, keys, table, input) =
      meaning effect effectSafe (value, index, view, input) := by
  apply rename_at effect effectSafe capture (Safe.rename _ _ effectSafe)
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          cases boundVar with
          | head => rfl
          | tail boundVar => rfl

@[trust_claim] theorem chronological_capture
    (effect : Code (element :: .nat :: View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (view : (space (View element)).Carrier) (keys : (space (.list .nat)).Carrier)
    (table : (space (.arrow .nat element)).Carrier) (values : List (space element).Carrier)
    (index : Nat) :
    Replay.chronologicalWeight (effect.rename capture) (Safe.rename _ _ effectSafe)
        (view, keys, table, input) index values =
      Replay.chronologicalWeight effect effectSafe (view, input) index values := by
  induction values generalizing index with
  | nil => rfl
  | cons value values induction =>
      change Real.ENNReal.mul (SFinite.mass (space .unit)
        (meaning (effect.rename capture) (Safe.rename _ _ effectSafe)
          (value, index, view, keys, table, input))) _ = _
      rw [capture_apply effect effectSafe input view keys table index value]
      exact congrArg (Real.ENNReal.mul _) (induction (index + 1))

noncomputable def canonicalWeight
    (effect : Code (element :: .nat :: View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (fallback : (space element).Carrier) (view : (space (View element)).Carrier) : Real.ENNReal :=
  Replay.chronologicalWeight effect effectSafe (view, input) 0
    (Measure.Stick.replayAtoms (FirstOrder.List.decode (element := .nat) view.1) fallback
      (FirstOrder.List.decode (element := element) view.2))

@[trust_claim] theorem localProject_apply
    (effect : Code (element :: .nat :: View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (keys : (space (.list .nat)).Carrier) (table : (space (.arrow .nat element)).Carrier)
    (fallback : (space element).Carrier) :
    meaning (localProject effect) (localProject_safe effectSafe) (keys, table, input) =
      SFinite.scale (space (View element))
        (canonicalWeight effect effectSafe input fallback
            (FirstOrder.List.encode (element := .nat)
                (Measure.Exchangeable.PitmanYor.canon
                  (FirstOrder.List.decode (element := .nat) keys)),
              FirstOrder.List.encode (element := element)
                (Measure.Stick.readAtoms
                  (Measure.Exchangeable.PitmanYor.firstUse
                    (FirstOrder.List.decode (element := .nat) keys))
                  table)),
          SFinite.pure (space (View element))
            (FirstOrder.List.encode (element := .nat)
                (Measure.Exchangeable.PitmanYor.canon
                  (FirstOrder.List.decode (element := .nat) keys)),
              FirstOrder.List.encode (element := element)
                (Measure.Stick.readAtoms
                  (Measure.Exchangeable.PitmanYor.firstUse
                    (FirstOrder.List.decode (element := .nat) keys))
                  table))) := by
  refine (bind_sfin_everywhere _ _ (localProject_safe effectSafe)
      (Safe.lift (Safe.ret (CanonicalSource.view_safe (Safe.var _) (Safe.var _))))
      (Replay.project_safe (Safe.rename _ _ effectSafe) (Replay.read_safe (Safe.var _) (Safe.var _))
        (Safe.var _))
      (keys, table, input)).trans
    ?_
  rw [lift_ret_apply _ _ (CanonicalSource.view_safe (Safe.var _) (Safe.var _))]
  change SFinite.bind (SFinite.pure (space (View element))
    (meaning (CanonicalSource.view (.var (.tail .head)) (.var .head))
      (CanonicalSource.view_safe (Safe.var _) (Safe.var _)) (keys, table, input))) _ = _
  rw [SFinite.pure_bind]
  rw [CanonicalSource.view_apply _ _ (Safe.var _) (Safe.var _), var_apply, var_apply]
  change meaning (Replay.project (effect.rename capture)
    (Replay.read (.var (.tail (.tail .head))) (.var (.tail .head))) (.var .head))
    (Replay.project_safe (Safe.rename _ _ effectSafe)
      (Replay.read_safe (Safe.var _) (Safe.var _)) (Safe.var _))
    ((FirstOrder.List.encode (element := .nat) (Measure.Exchangeable.PitmanYor.canon (FirstOrder.List.decode (element := .nat) keys)),
      FirstOrder.List.encode (element := element) (Measure.Stick.readAtoms
            (Measure.Exchangeable.PitmanYor.firstUse (FirstOrder.List.decode (element := .nat) keys)) table)), keys, table, input) = _
  rw [Replay.project_read_apply _ _ _ _ (Safe.var _) (Safe.var _) (Safe.rename _ _ effectSafe)
      (Safe.var _),
    var_apply, var_apply, var_apply, chronological_capture effect effectSafe]
  unfold canonicalWeight
  rw [FirstOrder.List.decode_encode (element := .nat),
    FirstOrder.List.decode_encode (element := element), Measure.Stick.replay_firstUse]
  simp only [lookup, Hom.comp_apply, Space.first, Space.second]

def retainedHistory (context : Ctx) (element : Ty) (count : Nat) :
    Code (.arrow .nat element :: Memo.ShapeContext context) .prob (.list .nat) :=
  ch% (History.pitmanYorHistory context count).rename (Renaming.weaken (.arrow .nat element))

@[trust_claim] theorem retainedHistory_safe (context : Ctx) (element : Ty) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta) :
    Safe (retainedHistory context element count)
      ((Memo.PitmanYorShapes context theta discount).extend (.arrow .nat element)) :=
  Safe.renameOn _ _ (fun point => point.property)
    (History.pitmanYorHistory_safe context count theta discount nonnegative below above)

@[trust_claim] theorem retainedHistory_apply (context : Ctx) (element : Ty) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier)
    (table : (space (.arrow .nat element)).Carrier) :
    meaningOn (retainedHistory context element count) _
        (retainedHistory_safe context element count theta discount nonnegative below above)
        ⟨(table, point.val), point.property⟩ =
      meaningOn (History.pitmanYorHistory context count) _
        (History.pitmanYorHistory_safe context count theta discount nonnegative below above)
        point := by
  refine (rename_on (History.pitmanYorHistory context count) (Renaming.weaken (.arrow .nat element))
      (fun point => point.property)
      (History.pitmanYorHistory_safe context count theta discount nonnegative below above)
      (retainedHistory_safe context element count theta discount nonnegative below above)
      ⟨(table, point.val), point.property⟩).trans
    ?_
  apply congrArg (meaningOn (History.pitmanYorHistory context count) _
    (History.pitmanYorHistory_safe context count theta discount nonnegative below above))
  apply Subtype.ext
  exact environment_ext _ _ fun boundVar =>
    lookup_assemble (source := Memo.ShapeContext context)
      (target := .arrow .nat element :: Memo.ShapeContext context)
      (fun boundVar => lookup (Renaming.weaken (.arrow .nat element) boundVar)) boundVar
      (table, point.val)

@[trust_claim] theorem retainedHistory_allocation (context : Ctx) (element : Ty) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier)
    (table : (space (.arrow .nat element)).Carrier) :
    History.historyLaw (meaningOn (retainedHistory context element count) _
        (retainedHistory_safe context element count theta discount nonnegative below above)
        ⟨(table, point.val), point.property⟩) =
      Measure.Stick.allocation Measure.Stick.unitBreak
        ((SFinite.ofProbability (meaning (Memo.pitmanYorTable context)
            (Memo.pitmanYorTable_safe context) point.val)).val.map
          Memo.tableRaw Memo.tableRaw_measurable)
        count := by
  rw [retainedHistory_apply context element count theta discount nonnegative below above point
      table]
  exact History.pitmanYorHistory_law context count theta discount nonnegative below above point

def historyProject (context : Ctx) (count : Nat)
    (effect : Code (element :: .nat :: View element :: Memo.ShapeContext context) .sfin .unit) :
    Code (.arrow .nat element :: Memo.ShapeContext context) .sfin (View element) :=
  ch% do
    let history ← retainedHistory context element count
    localProject effect

@[trust_claim] theorem historyProject_safe (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    {effect : Code (element :: .nat :: View element :: Memo.ShapeContext context) .sfin .unit}
    (effectSafe : Safe effect Measure.Set.univ) :
    Safe (historyProject context count effect)
      ((Memo.PitmanYorShapes context theta discount).extend (.arrow .nat element)) :=
  bind_safe _ _ (retainedHistory_safe context element count theta discount nonnegative below above)
    (safe_restrict _ (fun _ _ => trivial) (localProject_safe effectSafe))

def joint (context : Ctx) (count : Nat) (base : Code (Memo.ShapeContext context) .prob element)
    (effect : Code (element :: .nat :: View element :: Memo.ShapeContext context) .sfin .unit) :
    Code (Memo.ShapeContext context) .sfin (View element) :=
  ch% do
    let table ← Replay.memo base
    historyProject context count effect

@[trust_claim] theorem joint_safe (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (firstOrder : Syntax.FirstOrder element) {base : Code (Memo.ShapeContext context) .prob element}
    {effect : Code (element :: .nat :: View element :: Memo.ShapeContext context) .sfin .unit}
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ) :
    Safe (joint context count base effect) (Memo.PitmanYorShapes context theta discount) :=
  bind_safe _ _ (safe_restrict _ (fun _ _ => trivial) (Replay.memo_safe firstOrder baseSafe))
    (historyProject_safe context count theta discount nonnegative below above effectSafe)

noncomputable def localKernel
    (effect : Code (element :: .nat :: View element :: context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ) (input : (environment context).Carrier)
    (table : (space (.arrow .nat element)).Carrier) :
    Hom (space (.list .nat)) (SFinite.object (space (View element))) :=
  Hom.comp (meaning (localProject effect) (localProject_safe effectSafe))
    (Space.pair (Hom.identity _) (Hom.constant _ _ (table, input)))

@[trust_claim] theorem historyProject_apply (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (effect : Code (element :: .nat :: View element :: Memo.ShapeContext context) .sfin .unit)
    (effectSafe : Safe effect Measure.Set.univ)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier)
    (table : (space (.arrow .nat element)).Carrier) :
    meaningOn (historyProject context count effect) _
        (historyProject_safe context count theta discount nonnegative below above effectSafe)
        ⟨(table, point.val), point.property⟩ =
      SFinite.bind
        (SFinite.ofProbability (meaningOn (History.pitmanYorHistory context count) _
          (History.pitmanYorHistory_safe context count theta discount nonnegative below above)
          point))
        (localKernel effect effectSafe point.val table) := by
  have read := bind_embed (retainedHistory context element count) (localProject effect)
    (historyProject_safe context count theta discount nonnegative below above effectSafe)
    (retainedHistory_safe context element count theta discount nonnegative below above)
    (safe_restrict _ (fun _ _ => trivial) (localProject_safe effectSafe))
    ⟨(table, point.val), point.property⟩
  change meaningOn (historyProject context count effect) _ _ _ = _ at read
  rw [read]
  apply SFinite.bind_congr
  · exact congrArg SFinite.ofProbability
      (retainedHistory_apply context element count theta discount nonnegative below above point
        table)
  · intro keys
    exact meaningOn_eq_meaning (localProject effect) (localProject_safe effectSafe) _ _

@[trust_claim] theorem joint_apply (context : Ctx) (count : Nat)
    (theta discount : Measure.Real.Carrier) (nonnegative : le zero discount)
    (below : lt discount one) (above : lt (neg discount) theta)
    (firstOrder : Syntax.FirstOrder element) (base : Code (Memo.ShapeContext context) .prob element)
    (effect : Code (element :: .nat :: View element :: Memo.ShapeContext context) .sfin .unit)
    (baseSafe : Safe base Measure.Set.univ) (effectSafe : Safe effect Measure.Set.univ)
    (point : (Memo.PitmanYorShapes context theta discount).space.Carrier)
    (fallback : (space element).Carrier) (region : Measure.Set (space (View element)).Carrier)
    (measured : (space (View element)).toMeasurable.Measurable region) :
    (meaningOn (joint context count base effect) _
          (joint_safe context count theta discount nonnegative below above firstOrder baseSafe
            effectSafe)
          point).val
        region =
      Measure.lintegral
        (SFinite.ofProbability
          (meaning (Replay.memo base) (Replay.memo_safe firstOrder baseSafe) point.val)).val
        (fun table =>
          Measure.lintegral
            (SFinite.ofProbability (meaningOn (History.pitmanYorHistory context count) _
              (History.pitmanYorHistory_safe context count theta discount nonnegative below above)
              point)).val
            (fun keys =>
              let view :=
                (FirstOrder.List.encode (element := .nat)
                    (Measure.Exchangeable.PitmanYor.canon
                      (FirstOrder.List.decode (element := .nat) keys)),
                  FirstOrder.List.encode (element := element)
                    (Measure.Stick.readAtoms
                      (Measure.Exchangeable.PitmanYor.firstUse
                        (FirstOrder.List.decode (element := .nat) keys))
                      table))
              Real.ENNReal.mul (canonicalWeight effect effectSafe point.val fallback view)
                (if region view then Real.ENNReal.one else Real.ENNReal.zero))) := by
  have read := bind_embed (Replay.memo base) (historyProject context count effect)
    (joint_safe context count theta discount nonnegative below above firstOrder baseSafe effectSafe)
    (safe_restrict _ (fun _ _ => trivial) (Replay.memo_safe firstOrder baseSafe))
    (historyProject_safe context count theta discount nonnegative below above effectSafe) point
  change meaningOn (joint context count base effect) _ _ point = _ at read
  rw [read, meaningOn_eq_meaning _ (Replay.memo_safe firstOrder baseSafe), SFinite.bind_val,
    Measure.Measure.bind_apply _ _ (by exact measured)]
  apply Measure.lintegral_congr
  intro table
  change (meaningOn (historyProject context count effect) _ _
    ⟨(table, point.val), point.property⟩).val region = _
  rw [historyProject_apply context count theta discount nonnegative below above effect effectSafe
      point table,
    SFinite.bind_val, Measure.Measure.bind_apply _ _ (by exact measured)]
  apply Measure.lintegral_congr
  intro keys
  change (meaning (localProject effect) (localProject_safe effectSafe) (keys, table, point.val)).val region = _
  rw [localProject_apply effect effectSafe point.val keys table fallback, SFinite.scale_val,
    SFinite.pure_val, Measure.Measure.smul_apply_measurable _ _
      (by exact measured), Measure.Measure.dirac_apply _ _ (by exact measured)]

end RePPL.Distributions.Stick.JointSource
