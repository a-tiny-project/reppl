module

import RePPL.Ch.Surface
public import RePPL.Ch.Cps.AppliedFold.Env
public import RePPL.Ch.Cps.Promote
public import RePPL.Ch.Meaning.Safe.Conditional
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section SharedCall

/-- Lift `.prob` code to `.sfin` and leave `.sfin` code unchanged. -/
@[expose] def toSfin {ctx : Ctx} {ty : Ty} : {grade : Grade} → Code ctx grade ty → Code ctx .sfin ty
  | .prob, code => .lift code
  | .sfin, code => code

theorem toSfin_safe {ctx : Ctx} {ty : Ty} :
    {grade : Grade} → {code : Code ctx grade ty} →
      Safe code Measure.Set.univ → Safe (toSfin code) Measure.Set.univ
  | .prob, _, safe => Safe.lift safe
  | .sfin, _, safe => safe

theorem toSfin_apply {ctx : Ctx} {ty : Ty} :
    {grade : Grade} → {code : Code ctx grade ty} → (safe : Safe code Measure.Set.univ) →
      (env : (Space.Types.environment ctx).Carrier) →
      Safe.Meaning.meaning (toSfin code) (toSfin_safe safe) env =
        Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning code safe env)
  | .prob, code, safe, env =>
      (Safe.Meaning.meaning_apply (.lift code) (Safe.lift safe) env).trans
        ((Safe.lift_apply code (Safe.lift safe) (Region.everywhere ctx env)).trans
          (congrArg SFinite.ofProbability (Safe.Meaning.meaning_apply code safe env).symm))
  | .sfin, _, _, _ => rfl

theorem lift_ret_apply {ctx : Ctx} {ty : Ty} {val : Val ctx ty}
    (valSafe : Safe val Measure.Set.univ)
    (env : (Space.Types.environment ctx).Carrier) :
    Safe.Meaning.meaning (.lift (.ret val)) (Safe.lift (Safe.ret valSafe)) env =
      SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning val valSafe env) := by
  refine (toSfin_apply (grade := .prob) (Safe.ret valSafe) env).trans ?_
  rw [Safe.Rules.ret_everywhere_of val (Safe.ret valSafe) valSafe env]
  exact Space.Laws.embed_unit .prob _

theorem bind_sfin_pure_apply {ctx : Ctx} {first result : Ty}
    {source : Code ctx .sfin first} {body : Code (first :: ctx) .sfin result}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (env : (Space.Types.environment ctx).Carrier)
    (v : (Space.Types.space first).Carrier)
    (hSrc : Safe.Meaning.meaning source sourceSafe env = SFinite.pure (Space.Types.space first) v) :
    Safe.Meaning.meaning (.bind (left := .sfin) (right := .sfin) source body)
        (Safe.bind sourceSafe bodySafe) env =
      Safe.Meaning.meaning body bodySafe (v, env) := by
  change Space.Monad.Laws.embed (Grade.join .sfin .sfin) (Space.Types.space result) _ = _
  rw [Safe.Meaning.bind_embed_everywhere source body _ sourceSafe bodySafe env]
  change SFinite.bind (Safe.Meaning.meaning source sourceSafe env) _ = _
  rw [hSrc, SFinite.pure_bind]
  rfl

/-- Direct `fix` recursive call on `(childTree, subArg)` without runtime rank
guards or sum unwrapping. -/
@[expose] def callAgain {target : Ctx} {D argTy resTy : Ty}
    (againVar : Var target (again (.product D argTy) resTy))
    (childTree : Val target D) (subArg : Val target argTy) : Code target .sfin resTy :=
  .force (.app (.var againVar) (.pair childTree subArg))

theorem callAgain_safe {target : Ctx} {D argTy resTy : Ty}
    (againVar : Var target (again (.product D argTy) resTy))
    {childTree : Val target D} (treeSafe : Safe childTree Measure.Set.univ)
    {subArg : Val target argTy} (argSafe : Safe subArg Measure.Set.univ) :
    Safe (callAgain againVar childTree subArg) Measure.Set.univ :=
  Safe.force (Safe.app (Safe.var againVar) (Safe.pair treeSafe argSafe))

theorem callAgain_apply {target : Ctx} {D argTy resTy : Ty}
    (againVar : Var target (again (.product D argTy) resTy))
    {childTree : Val target D} (treeSafe : Safe childTree Measure.Set.univ)
    {subArg : Val target argTy} (argSafe : Safe subArg Measure.Set.univ)
    (targetEnv : (Space.Types.environment target).Carrier)
    (law : (Space.Monad.laws .sfin (Space.Types.space resTy)).Carrier)
    (handleEq : (Space.Types.lookup againVar targetEnv)
        (Safe.Meaning.meaning childTree treeSafe targetEnv,
          Safe.Meaning.meaning subArg argSafe targetEnv) = law) :
    Safe.Meaning.meaning (callAgain againVar childTree subArg)
        (callAgain_safe againVar treeSafe argSafe) targetEnv = law := by
  unfold callAgain
  rw [Safe.Values.force_apply _ (callAgain_safe againVar treeSafe argSafe)
      (Safe.app (Safe.var againVar) (Safe.pair treeSafe argSafe)),
    Safe.Values.app_apply _ _ _ (Safe.var againVar) (Safe.pair treeSafe argSafe),
    Safe.Values.var_apply, Safe.Rules.pair_apply _ _ _ treeSafe argSafe]
  exact handleEq

/-- Compile a readable `.sfin` `fix` body directly into an explicit-stack
`Code.stateLoop` when `Ch.Cps.Compile.compile` succeeds and every site body is
accepted, falling back to `Code.promote (Code.fix init step)` otherwise. -/
@[expose] def finalizeFixLoop (accept : Safe.Accept) {context : Ctx} {state resTy : Ty}
    (init : Val context state)
    (step : Code (state :: again state resTy :: context) .sfin resTy) :
    Option (Code context .prob resTy) :=
  if Fix.Congr.readable accept Safe.FixScope.dropSecond (.tail .head) step then
    let step' :=
      if (compile accept step).isSome then step
      else
        let stepNorm := Rewrite.Pass.normalize
          [Rewrite.Pass.association, Rewrite.Pass.commuting, Rewrite.Pass.returning, Rewrite.Pass.forcing]
          Safe.Accept.nothing 64 step
        if Fix.Congr.readable accept Safe.FixScope.dropSecond (.tail .head) stepNorm then
          stepNorm
        else step
    match compile accept step' with
    | some compiled =>
        if (paths compiled.layout).all fun path => accept.code (compiled.bodies path) then
          some (loop init compiled.entry compiled.bodies)
        else some (.promote (.fix init step))
    | none => some (.promote (.fix init step))
  else none

theorem finalizeFixLoop_lawRefines (accept : Safe.Accept) {context : Ctx} {state resTy : Ty}
    (init : Val context state)
    (step : Code (state :: again state resTy :: context) .sfin resTy)
    {out : Code context .prob resTy}
    (found : finalizeFixLoop accept init step = some out) :
    Fix.Congr.Readable Fix.Congr.Opened.root step ∧
      Rewrite.LawRefines (.promote (.fix init step)) out := by
  unfold finalizeFixLoop at found
  by_cases readableOk : Fix.Congr.readable accept Safe.FixScope.dropSecond (.tail .head) step = true
  · rw [ite_eq_left readableOk] at found
    dsimp only at found
    have stepReadable : Fix.Congr.Readable Fix.Congr.Opened.root step :=
      Fix.Congr.readable_sound (accept := accept) _ Fix.Congr.Opened.root step (Nat.le_refl _) readableOk
    let stepNorm := Rewrite.Pass.normalize
      [Rewrite.Pass.association, Rewrite.Pass.commuting, Rewrite.Pass.returning, Rewrite.Pass.forcing]
      Safe.Accept.nothing 64 step
    let step' :=
      if (compile accept step).isSome then step
      else if Fix.Congr.readable accept Safe.FixScope.dropSecond (.tail .head) stepNorm then
        stepNorm
      else step
    have normRefines := Rewrite.Pass.normalize_lawRefines
      [Rewrite.Pass.association, Rewrite.Pass.commuting, Rewrite.Pass.returning, Rewrite.Pass.forcing]
      Safe.Accept.nothing 64 step
    have promoteRefines : Rewrite.LawRefines (.promote (.fix init step)) (.promote (.fix init step')) := by
      apply Rewrite.promote_congr_lawRefines
      dsimp only [step']
      split
      · exact Rewrite.LawRefines.refl _
      · split
        next normOk =>
          exact Fix.Congr.fix_congr_lawRefines stepReadable
            (Fix.Congr.readable_sound (accept := accept) _ Fix.Congr.Opened.root stepNorm (Nat.le_refl _) normOk)
            normRefines
        next => exact Rewrite.LawRefines.refl _
    refine ⟨stepReadable, ?_⟩
    cases compiledEq : compile accept step' with
    | none =>
        rw [compiledEq] at found
        cases found
        exact Rewrite.LawRefines.refl _
    | some compiled =>
        rw [compiledEq] at found
        dsimp only at found
        by_cases ok : ((paths compiled.layout).all fun path => accept.code (compiled.bodies path)) = true
        · rw [ite_eq_left ok, Option.some.injEq] at found
          subst found
          simp only [List.all_eq_true] at ok
          have bodiesSafe : ∀ path, Safe (compiled.bodies path) Measure.Set.univ :=
            fun path => accept.code_safe (compiled.bodies path) (ok path (mem_paths path))
          exact promoteRefines.trans (Ch.Cps.promote_lawRefines compiledEq bodiesSafe)
        · rw [ite_eq_right ok, Option.some.injEq] at found
          subst found
          exact Rewrite.LawRefines.refl _
  · rw [ite_eq_right readableOk] at found
    cases found

/-- Lazy boolean branch in `Code`: evaluates only the taken branch. -/
@[expose] def lazyBoolCode {target : Ctx} {grade : Grade} {ty : Ty}
    (condition : Val target .bool)
    (thenCode elseCode : Code (.unit :: target) grade ty) : Code target grade ty :=
  ch% do
    if condition then thenCode else elseCode

theorem lazyBoolCode_safe {target : Ctx} {grade : Grade} {ty : Ty}
    {condition : Val target .bool} (condSafe : Safe condition Measure.Set.univ)
    {thenCode elseCode : Code (.unit :: target) grade ty}
    (thenSafe : Safe thenCode Measure.Set.univ) (elseSafe : Safe elseCode Measure.Set.univ) :
    Safe (lazyBoolCode condition thenCode elseCode) Measure.Set.univ :=
  Safe.Conditional.branches condSafe thenSafe elseSafe

theorem lazyBoolCode_apply {target : Ctx} {grade : Grade} {ty : Ty}
    {condition : Val target .bool} (condSafe : Safe condition Measure.Set.univ)
    {thenCode elseCode : Code (.unit :: target) grade ty}
    (thenSafe : Safe thenCode Measure.Set.univ) (elseSafe : Safe elseCode Measure.Set.univ)
    (targetEnv : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (lazyBoolCode condition thenCode elseCode)
        (lazyBoolCode_safe condSafe thenSafe elseSafe) targetEnv =
      _root_.cond (Safe.Meaning.meaning condition condSafe targetEnv)
        (Safe.Meaning.meaning thenCode thenSafe ((), targetEnv))
        (Safe.Meaning.meaning elseCode elseSafe ((), targetEnv)) :=
  Safe.Conditional.branches_apply condSafe thenSafe elseSafe targetEnv

/-- Helper lemma for splitting a `.layer` binding at a multi-constructor
`FieldList.cons field (.cons next rest)`. -/
theorem layer_split_inl {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {kids : List Nat} {nextKids : List Nat} {restCtors : List (List Nat)}
    {field : Ty} {nextField : Ty} {rest : FieldList restCtors}
    {hz : ctorsAllZero (kids :: nextKids :: restCtors) = true}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (partVal : (Space.Types.space (Ty.part (.data [ctors] (.cons list .nil)) kids field)).Carrier)
    (sourceVal : (Space.Types.space
      (Ty.sumOf ((FieldList.cons (children := kids) field
        (FieldList.cons (children := nextKids) nextField rest)).parts
        (fun sort => [R].getD sort .unit)))).Carrier)
    (hLayer :
      let list' : FieldList (kids :: nextKids :: restCtors) :=
        FieldList.cons (children := kids) field (FieldList.cons (children := nextKids) nextField rest)
      let opened := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list').apply
        (Sum.inl partVal)
      (∀ index : Fin ((kids :: nextKids :: restCtors).get opened.1).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get _ (ctorsAllZero_get hz opened.1) index)
            (opened.2.2 index)) <
          Probability.Tree.rank curTree) ∧
      sourceVal = (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list').apply
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get _ (ctorsAllZero_get hz opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩) :
    ∃ (sourcePart : (Space.Types.space
        (Ty.part (fun sort => [R].getD sort .unit) kids field)).Carrier),
      sourceVal = Sum.inl sourcePart ∧
      ∀ {target : Ctx} (targetEnv : (Space.Types.environment target).Carrier),
        BindingRel (ctors := ctors) (list := list) (R := R)
          (target := Ty.part (.data [ctors] (.cons list .nil)) kids field :: target)
          foldFn curTree (partVal, targetEnv)
          (deconstructPart kids field (Bool.and_eq_true_iff.mp hz).1 (.var .head))
          (deconstructPart_safe kids field (Bool.and_eq_true_iff.mp hz).1 (.var .head) (Safe.var .head))
          sourcePart := by
  obtain ⟨hRank, hSource⟩ := hLayer
  let openedPart := (Space.Data.Ty.openPartHom (.data [ctors] (.cons list .nil)) kids field).apply partVal
  refine ⟨(Space.Data.Ty.closePartHom (fun sort => [R].getD sort .unit) kids field).apply
    (openedPart.1, fun index =>
      let hZero := kidsAllZero_get kids (Bool.and_eq_true_iff.mp hz).1 index
      ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
        (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
          hZero (openedPart.2 index)))),
    hSource, fun {target} targetEnv => ?_⟩
  exact deconstructPart_rel (target := Ty.part (.data [ctors] (.cons list .nil)) kids field :: target)
    foldFn curTree (partVal, targetEnv) kids field
    (Bool.and_eq_true_iff.mp hz).1 (.var .head) (Safe.var .head) openedPart.1 openedPart.2
    ((Safe.Values.var_apply .head (Safe.var .head) (partVal, targetEnv)).trans
      (Space.Data.Ty.closePart_openPart (.data [ctors] (.cons list .nil)) kids field partVal).symm)
    hRank

theorem layer_split_inr {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {kids : List Nat} {nextKids : List Nat} {restCtors : List (List Nat)}
    {field : Ty} {nextField : Ty} {rest : FieldList restCtors}
    {hz : ctorsAllZero (kids :: nextKids :: restCtors) = true}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (laterVal : (Space.Types.space
      (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (.data [ctors] (.cons list .nil))))).Carrier)
    (sourceVal : (Space.Types.space
      (Ty.sumOf ((FieldList.cons (children := kids) field
        (FieldList.cons (children := nextKids) nextField rest)).parts
        (fun sort => [R].getD sort .unit)))).Carrier)
    (hLayer :
      let list' : FieldList (kids :: nextKids :: restCtors) :=
        FieldList.cons (children := kids) field (FieldList.cons (children := nextKids) nextField rest)
      let opened := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list').apply
        (Sum.inr laterVal)
      (∀ index : Fin ((kids :: nextKids :: restCtors).get opened.1).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get _ (ctorsAllZero_get hz opened.1) index)
            (opened.2.2 index)) <
          Probability.Tree.rank curTree) ∧
      sourceVal = (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list').apply
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get _ (ctorsAllZero_get hz opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩) :
    ∃ (sourceLater : (Space.Types.space
        (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
          (fun sort => [R].getD sort .unit)))).Carrier),
      sourceVal = Sum.inr sourceLater ∧
      ∀ {target : Ctx} (targetEnv : (Space.Types.environment target).Carrier),
        BindingRel (ctors := ctors) (list := list) (R := R)
          (target := Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
            (.data [ctors] (.cons list .nil))) :: target)
          foldFn curTree (laterVal, targetEnv)
          (deconstructLayer (FieldList.cons (children := nextKids) nextField rest)
            (Bool.and_eq_true_iff.mp hz).2 (.var .head))
          (deconstructLayer_safe (FieldList.cons (children := nextKids) nextField rest)
            (Bool.and_eq_true_iff.mp hz).2 (.var .head) (Safe.var .head))
          sourceLater := by
  obtain ⟨hRank, hSource⟩ := hLayer
  let tailList : FieldList (nextKids :: restCtors) :=
    FieldList.cons (children := nextKids) nextField rest
  let openedLater := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) tailList).apply laterVal
  have hzTail : ctorsAllZero (nextKids :: restCtors) = true := (Bool.and_eq_true_iff.mp hz).2
  let srcLater := (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) tailList).apply
    ⟨openedLater.1, openedLater.2.1, fun index =>
      let hZero := kidsAllZero_get _ (ctorsAllZero_get hzTail openedLater.1) index
      ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
        (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
          hZero (openedLater.2.2 index)))⟩
  refine ⟨srcLater, hSource, fun {target} targetEnv => ?_⟩
  let P : (Space.Types.space (Ty.sumOf (tailList.parts (.data [ctors] (.cons list .nil))))).Carrier → Prop :=
    fun v =>
      let opened := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) tailList).apply v
      (∀ index : Fin ((nextKids :: restCtors).get opened.1).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get _ (ctorsAllZero_get hzTail opened.1) index)
            (opened.2.2 index)) <
          Probability.Tree.rank curTree) ∧
      srcLater = (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) tailList).apply
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get _ (ctorsAllZero_get hzTail opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩
  have hVar : Safe.Meaning.meaning
      (.var .head : Val (Ty.sumOf (tailList.parts (.data [ctors] (.cons list .nil))) :: target) _)
      (Safe.var .head) (laterVal, targetEnv) = laterVal :=
    Safe.Values.var_apply .head (Safe.var .head) (laterVal, targetEnv)
  exact deconstructLayer_rel
    (target := Ty.sumOf (tailList.parts (.data [ctors] (.cons list .nil))) :: target)
    foldFn curTree (laterVal, targetEnv)
    tailList hzTail (.var .head) (Safe.var .head) srcLater
    (hVar.symm ▸ (⟨hRank, rfl⟩ : P laterVal))

private theorem layer_split_val {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {kids : List Nat} {nextKids : List Nat} {restCtors : List (List Nat)}
    {field : Ty} {nextField : Ty} {rest : FieldList restCtors}
    {hz : ctorsAllZero (kids :: nextKids :: restCtors) = true}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (sourceVal : (Space.Types.space
      (Ty.sumOf ((FieldList.cons (children := kids) field
        (FieldList.cons (children := nextKids) nextField rest)).parts
        (fun sort => [R].getD sort .unit)))).Carrier)
    (runtimeVal : (Space.Types.space
      (Ty.sumOf ((FieldList.cons (children := kids) field
        (FieldList.cons (children := nextKids) nextField rest)).parts
        (.data [ctors] (.cons list .nil))))).Carrier)
    (hLayer :
      let list' : FieldList (kids :: nextKids :: restCtors) :=
        FieldList.cons (children := kids) field (FieldList.cons (children := nextKids) nextField rest)
      let opened := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list').apply
        runtimeVal
      (∀ index : Fin ((kids :: nextKids :: restCtors).get opened.1).length,
        Probability.Tree.rank
          (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
            (kidsAllZero_get _ (ctorsAllZero_get hz opened.1) index)
            (opened.2.2 index)) <
          Probability.Tree.rank curTree) ∧
      sourceVal = (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list').apply
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get _ (ctorsAllZero_get hz opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩) :
    (∃ partVal srcPart,
      runtimeVal = Sum.inl partVal ∧
      sourceVal = Sum.inl srcPart ∧
      ∀ {target : Ctx} (targetEnv : (Space.Types.environment target).Carrier),
        BindingRel (ctors := ctors) (list := list) (R := R)
          (target := Ty.part (.data [ctors] (.cons list .nil)) kids field :: target)
          foldFn curTree (partVal, targetEnv)
          (deconstructPart kids field (Bool.and_eq_true_iff.mp hz).1 (.var .head))
          (deconstructPart_safe kids field (Bool.and_eq_true_iff.mp hz).1 (.var .head) (Safe.var .head))
          srcPart) ∨
    (∃ laterVal srcLater,
      runtimeVal = Sum.inr laterVal ∧
      sourceVal = Sum.inr srcLater ∧
      ∀ {target : Ctx} (targetEnv : (Space.Types.environment target).Carrier),
        BindingRel (ctors := ctors) (list := list) (R := R)
          (target := Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
            (.data [ctors] (.cons list .nil))) :: target)
          foldFn curTree (laterVal, targetEnv)
          (deconstructLayer (FieldList.cons (children := nextKids) nextField rest)
            (Bool.and_eq_true_iff.mp hz).2 (.var .head))
          (deconstructLayer_safe (FieldList.cons (children := nextKids) nextField rest)
            (Bool.and_eq_true_iff.mp hz).2 (.var .head) (Safe.var .head))
          srcLater) := by
  cases runtimeVal with
  | inl partVal =>
      obtain ⟨srcPart, hSrcEq, hPartRel⟩ :=
        layer_split_inl (hz := hz) foldFn curTree partVal sourceVal hLayer
      exact Or.inl ⟨partVal, srcPart, rfl, hSrcEq, hPartRel⟩
  | inr laterVal =>
      obtain ⟨srcLater, hSrcEq, hLaterRel⟩ :=
        layer_split_inr (hz := hz) foldFn curTree laterVal sourceVal hLayer
      exact Or.inr ⟨laterVal, srcLater, rfl, hSrcEq, hLaterRel⟩


@[expose] def layerLeftEnv {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {source target : Ctx} {kids nextKids : List Nat} {restCtors : List (List Nat)}
    (field : Ty) (hz : ctorsAllZero (kids :: nextKids :: restCtors) = true)
    (env : Env ctors list R source target) :
    Env ctors list R (Ty.part (fun sort => [R].getD sort .unit) kids field :: source)
      (Ty.part (.data [ctors] (.cons list .nil)) kids field :: target) :=
  Env.cons (deconstructPart _ field (Bool.and_eq_true_iff.mp hz).1 (.var .head)) (env.weaken _)

@[expose] def layerRightEnv {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {source target : Ctx} {kids nextKids : List Nat} {restCtors : List (List Nat)}
    (nextField : Ty) (rest : FieldList restCtors)
    (hz : ctorsAllZero (kids :: nextKids :: restCtors) = true)
    (env : Env ctors list R source target) :
    Env ctors list R
      (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (fun sort => [R].getD sort .unit)) :: source)
      (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (.data [ctors] (.cons list .nil))) :: target) :=
  Env.cons (deconstructLayer (.cons nextField rest) (Bool.and_eq_true_iff.mp hz).2 (.var .head))
    (env.weaken _)

theorem layerLeftEnv_safe {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {source target : Ctx} {kids nextKids : List Nat} {restCtors : List (List Nat)}
    (field : Ty) (hz : ctorsAllZero (kids :: nextKids :: restCtors) = true)
    {env : Env ctors list R source target} (envSafe : EnvSafe env) :
    EnvSafe (layerLeftEnv field hz env) :=
  EnvSafe.cons (deconstructPart_safe _ field _ (.var .head) (Safe.var .head))
    (EnvSafe.weaken _ envSafe)

theorem layerRightEnv_safe {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {source target : Ctx} {kids nextKids : List Nat} {restCtors : List (List Nat)}
    (nextField : Ty) (rest : FieldList restCtors)
    (hz : ctorsAllZero (kids :: nextKids :: restCtors) = true)
    {env : Env ctors list R source target} (envSafe : EnvSafe env) :
    EnvSafe (layerRightEnv nextField rest hz env) :=
  EnvSafe.cons (deconstructLayer_safe (.cons nextField rest) _ (.var .head) (Safe.var .head))
    (EnvSafe.weaken _ envSafe)

/-- Whether a runtime value is a zero-cost variable, unit, literal, or
projection that can be bound symbolically via `Env.cons` without emitting a
`Code.bind (.ret ...)` or duplicating computation. -/
@[expose] def isTrivialVal {ctx : Ctx} : {ty : Ty} → Val ctx ty → Bool
  | _, .var _ => true
  | _, .unit => true
  | _, .literal _ _ => true
  | _, .projectFirst v => isTrivialVal v
  | _, .projectSecond v => isTrivialVal v
  | _, _ => false

/-- Return `some val` only for non-trivial plain bindings that should be shared
through a runtime `Code.bind (.ret val)` rather than substituted symbolically. -/
@[expose] def Binding.asPlain? {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {target : Ctx} {ty : Ty} :
    Binding ctors list R target ty → Option (Val target ty)
  | .plain val => if isTrivialVal val then none else some val
  | _ => none

theorem Binding.asPlain?_eq_some {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {target : Ctx} {ty : Ty}
    {b : Binding ctors list R target ty} {val : Val target ty}
    (h : b.asPlain? = some val) : b = .plain val := by
  cases b with
  | plain v =>
      simp only [Binding.asPlain?] at h
      split at h
      · cases h
      · simp only [Option.some.injEq] at h; rw [h]
  | child _ | pair _ _ | layer _ _ _ _ _ => simp only [Binding.asPlain?] at h; cases h

@[expose] def asRet? {ctx : Ctx} {g : Grade} {a : Ty} :
    Code ctx g a → Option (PLift (g = .prob) × Val ctx a)
  | .ret v => some (⟨rfl⟩, v)
  | _ => none

theorem asRet?_eq_some {ctx : Ctx} {g : Grade} {a : Ty}
    {c : Code ctx g a} {eq : g = .prob} {rhs : Val ctx a}
    (h : asRet? c = some (⟨eq⟩, rhs)) :
    ∃ (hEq : g = .prob), c = hEq ▸ .ret rhs := by
  cases c with
  | ret v =>
      simp only [asRet?, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, congrArg Code.ret h.2⟩
  | _ => simp only [asRet?] at h; cases h

@[expose] def compileLetBind {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {target : Ctx} {dom outTy : Ty}
    (binding : Binding ctors list R target dom)
    (compilePlain : Option (Code (dom :: target) .sfin outTy))
    (compileSym : Option (Code target .sfin outTy)) : Option (Code target .sfin outTy) :=
  match binding.asPlain? with
  | some rhs' => compilePlain.map (.bind (left := .prob) (right := .sfin) (.ret rhs'))
  | none => compileSym

theorem layer_sumCases_meaning {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {source target : Ctx} {env : Env ctors list R source target} (envSafe : EnvSafe env)
    {kids nextKids : List Nat} {restCtors : List (List Nat)}
    {field nextField : Ty} {rest : FieldList restCtors}
    {hz : ctorsAllZero (kids :: nextKids :: restCtors) = true}
    {runtimeScrut : Val target (.sum
      (Ty.part (.data [ctors] (.cons list .nil)) kids field)
      (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (.data [ctors] (.cons list .nil)))))}
    (bSafe : Safe runtimeScrut Measure.Set.univ)
    {outTy : Ty} {codomain : QuasiBorel.Space Space.Types.randomSource}
    {l' : Code (Ty.part (.data [ctors] (.cons list .nil)) kids field :: target) .sfin outTy}
    {r' : Code (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
      (.data [ctors] (.cons list .nil))) :: target) .sfin outTy}
    (l'Safe : Safe l' Measure.Set.univ) (r'Safe : Safe r' Measure.Set.univ)
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (sEnv : (Space.Types.environment source).Carrier)
    (tEnv : (Space.Types.environment target).Carrier)
    (eRel : EnvRel foldFn curTree env envSafe sEnv tEnv)
    (scrutHom : Hom (Space.Types.environment source) (Space.Types.space (.sum
      (Ty.part (fun sort => [R].getD sort .unit) kids field)
      (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (fun sort => [R].getD sort .unit))))))
    (leftHom : Hom (Space.Types.environment (Ty.part (fun sort => [R].getD sort .unit) kids field :: source)) codomain)
    (rightHom : Hom (Space.Types.environment (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
      (fun sort => [R].getD sort .unit)) :: source)) codomain)
    (wrap : codomain.Carrier → (Space.Monad.laws .sfin (Space.Types.space outTy)).Carrier)
    (bRel : BindingRel foldFn curTree tEnv (.layer field nextField rest hz runtimeScrut) bSafe (scrutHom sEnv))
    (hLeft : ∀ (partVal : (Space.Types.space (Ty.part (.data [ctors] (.cons list .nil)) kids field)).Carrier)
      (srcPart : (Space.Types.space (Ty.part (fun sort => [R].getD sort .unit) kids field)).Carrier),
      EnvRel foldFn curTree (layerLeftEnv field hz env) (layerLeftEnv_safe field hz envSafe)
        (srcPart, sEnv) (partVal, tEnv) →
      Safe.Meaning.meaning l' l'Safe (partVal, tEnv) = wrap (leftHom (srcPart, sEnv)))
    (hRight : ∀ (laterVal : (Space.Types.space (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (.data [ctors] (.cons list .nil))))).Carrier)
      (srcLater : (Space.Types.space (Ty.sumOf ((FieldList.cons (children := nextKids) nextField rest).parts
        (fun sort => [R].getD sort .unit)))).Carrier),
      EnvRel foldFn curTree (layerRightEnv nextField rest hz env) (layerRightEnv_safe nextField rest hz envSafe)
        (srcLater, sEnv) (laterVal, tEnv) →
      Safe.Meaning.meaning r' r'Safe (laterVal, tEnv) = wrap (rightHom (srcLater, sEnv))) :
    Safe.Meaning.meaning (.sumCases runtimeScrut l' r')
      (Safe.sumCases bSafe
        (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
        (Safe.safe_restrict r' (fun _ _ => trivial) r'Safe)) tEnv =
      wrap (Space.Operations.sumCases scrutHom leftHom rightHom sEnv) := by
  rw [Safe.Meaning.sumCases_everywhere runtimeScrut l' r' _ bSafe l'Safe r'Safe tEnv,
    Space.Operations.sumCases_apply, Space.Operations.sumCases_apply]
  rcases layer_split_val (field := field) (nextField := nextField) (rest := rest) (hz := hz)
      foldFn curTree (scrutHom sEnv) (Safe.Meaning.meaning runtimeScrut bSafe tEnv) bRel with
    ⟨partVal, srcPart, hVal, hSrcEq, hPartRel⟩ | ⟨laterVal, srcLater, hVal, hSrcEq, hLaterRel⟩
  · rw [hVal, hSrcEq]
    exact hLeft partVal srcPart
      (EnvRel.cons (bSafe := deconstructPart_safe _ field _ (.var .head) (Safe.var .head))
        (envSafe := EnvSafe.weaken _ envSafe)
        (hPartRel tEnv) (EnvRel.weaken (envSafe := envSafe) _ eRel partVal))
  · rw [hVal, hSrcEq]
    exact hRight laterVal srcLater
      (EnvRel.cons (bSafe := deconstructLayer_safe (.cons nextField rest) _ (.var .head) (Safe.var .head))
        (envSafe := EnvSafe.weaken _ envSafe)
        (hLaterRel tEnv) (EnvRel.weaken (envSafe := envSafe) _ eRel laterVal))

theorem plain_sumCases_meaning {ctors : List (List Nat)} {list : FieldList ctors} {R : Ty}
    {source target : Ctx} {env : Env ctors list R source target} (envSafe : EnvSafe env)
    {leftT rightT outTy : Ty} {codomain : QuasiBorel.Space Space.Types.randomSource}
    {s' : Val target (.sum leftT rightT)} (s'Safe : Safe s' Measure.Set.univ)
    {l' : Code (leftT :: target) .sfin outTy} {r' : Code (rightT :: target) .sfin outTy}
    (l'Safe : Safe l' Measure.Set.univ) (r'Safe : Safe r' Measure.Set.univ)
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space R).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (sEnv : (Space.Types.environment source).Carrier)
    (tEnv : (Space.Types.environment target).Carrier)
    (eRel : EnvRel foldFn curTree env envSafe sEnv tEnv)
    (scrutHom : Hom (Space.Types.environment source) (Space.Types.space (.sum leftT rightT)))
    (leftHom : Hom (Space.Types.environment (leftT :: source)) codomain)
    (rightHom : Hom (Space.Types.environment (rightT :: source)) codomain)
    (wrap : codomain.Carrier → (Space.Monad.laws .sfin (Space.Types.space outTy)).Carrier)
    (sEq : Safe.Meaning.meaning s' s'Safe tEnv = scrutHom sEnv)
    (hLeft : ∀ (x : (Space.Types.space leftT).Carrier),
      EnvRel foldFn curTree env.consPlain (EnvSafe.consPlain envSafe) (x, sEnv) (x, tEnv) →
      Safe.Meaning.meaning l' l'Safe (x, tEnv) = wrap (leftHom (x, sEnv)))
    (hRight : ∀ (y : (Space.Types.space rightT).Carrier),
      EnvRel foldFn curTree env.consPlain (EnvSafe.consPlain envSafe) (y, sEnv) (y, tEnv) →
      Safe.Meaning.meaning r' r'Safe (y, tEnv) = wrap (rightHom (y, sEnv))) :
    Safe.Meaning.meaning (.sumCases s' l' r')
      (Safe.sumCases s'Safe
        (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
        (Safe.safe_restrict r' (fun _ _ => trivial) r'Safe)) tEnv =
      wrap (Space.Operations.sumCases scrutHom leftHom rightHom sEnv) := by
  rw [Safe.Meaning.sumCases_everywhere s' l' r' _ s'Safe l'Safe r'Safe tEnv,
    Space.Operations.sumCases_apply, Space.Operations.sumCases_apply, sEq]
  cases scrutHom sEnv with
  | inl x => exact hLeft x (EnvRel.consPlain (envSafe := envSafe) eRel x)
  | inr y => exact hRight y (EnvRel.consPlain (envSafe := envSafe) eRel y)

theorem pureUnary_sound {target : Ctx} {a b : Ty}
    {cCode : Code target .sfin a} (cCodeSafe : Safe cCode Measure.Set.univ)
    {op : Val (a :: target) b} (opSafe : Safe op Measure.Set.univ)
    (tEnv : (Space.Types.environment target).Carrier)
    (x : (Space.Types.space a).Carrier) (y : (Space.Types.space b).Carrier)
    (hChild : Safe.Meaning.meaning cCode cCodeSafe tEnv = SFinite.pure (Space.Types.space a) x)
    (hOp : Safe.Meaning.meaning op opSafe (x, tEnv) = y) :
    Safe.Meaning.meaning (.bind (left := .sfin) (right := .sfin) cCode (.lift (.ret op)))
      (Safe.bind cCodeSafe (Safe.lift (Safe.ret opSafe))) tEnv =
      SFinite.pure (Space.Types.space b) y := by
  refine (bind_sfin_pure_apply cCodeSafe (Safe.lift (Safe.ret opSafe)) tEnv x hChild).trans ?_
  rw [lift_ret_apply opSafe (x, tEnv), hOp]

theorem pureBinary_sound {target : Ctx} {a b c : Ty}
    {lCode : Code target .sfin a} (lCodeSafe : Safe lCode Measure.Set.univ)
    {rCode : Code (a :: target) .sfin b} (rCodeSafe : Safe rCode Measure.Set.univ)
    {op : Val (b :: a :: target) c} (opSafe : Safe op Measure.Set.univ)
    (tEnv : (Space.Types.environment target).Carrier)
    (x : (Space.Types.space a).Carrier) (y : (Space.Types.space b).Carrier)
    (z : (Space.Types.space c).Carrier)
    (hL : Safe.Meaning.meaning lCode lCodeSafe tEnv = SFinite.pure (Space.Types.space a) x)
    (hR : Safe.Meaning.meaning rCode rCodeSafe (x, tEnv) = SFinite.pure (Space.Types.space b) y)
    (hOp : Safe.Meaning.meaning op opSafe (y, (x, tEnv)) = z) :
    Safe.Meaning.meaning
      (.bind (left := .sfin) (right := .sfin) lCode
        (.bind (left := .sfin) (right := .sfin) rCode (.lift (.ret op))))
      (Safe.bind lCodeSafe (Safe.bind rCodeSafe (Safe.lift (Safe.ret opSafe)))) tEnv =
      SFinite.pure (Space.Types.space c) z := by
  refine (bind_sfin_pure_apply lCodeSafe
    (Safe.bind rCodeSafe (Safe.lift (Safe.ret opSafe))) tEnv x hL).trans ?_
  exact pureUnary_sound rCodeSafe opSafe (x, tEnv) y z hR hOp

@[expose] def liftUnary {target : Ctx} {a b : Ty}
    (child : Option (Code target .sfin a)) (op : Val (a :: target) b) :
    Option (Code target .sfin b) :=
  child.map fun cCode => .bind (left := .sfin) (right := .sfin) cCode (.lift (.ret op))

@[expose] def liftBinary {target : Ctx} {a b c : Ty}
    (left : Option (Code target .sfin a)) (right : Option (Code (a :: target) .sfin b))
    (op : Val (b :: a :: target) c) : Option (Code target .sfin c) :=
  match left, right with
  | some lCode, some rCode =>
      some (.bind (left := .sfin) (right := .sfin) lCode
        (.bind (left := .sfin) (right := .sfin) rCode (.lift (.ret op))))
  | _, _ => none

@[expose] def compileLazyIte {target : Ctx} {ty : Ty}
    (cond : Option (Val target .bool))
    (left right : Option (Code (.unit :: target) .sfin ty)) : Option (Code target .sfin ty) :=
  match cond, left, right with
  | some c', some l', some r' => some (lazyBoolCode c' l' r')
  | _, _, _ => none

end SharedCall

end RePPL.Ch.Cps.AppliedFold
