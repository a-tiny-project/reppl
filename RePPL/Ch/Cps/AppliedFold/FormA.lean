module

public import RePPL.Ch.Cps.AppliedFold.ReturnDescriptor
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section FormA

variable {ctors : List (List Nat)} {list : FieldList ctors} {argTy resTy : Ty}

/-- Keep a child-free sub-code via partial renaming when `accept` certifies
both the original and renamed code. -/
@[expose] def keptCodeA? (accept : Safe.Accept) {source target : Ctx}
    (env : Env ctors list (ThunkRes argTy resTy) source target)
    {grade : Grade} {ty : Ty} (code : Code source grade ty) : Option (Code target grade ty) :=
  match PartialRenaming.renameOption code env.partialRenaming with
  | some kept => if accept.code code && accept.code kept then some kept else none
  | none => none

inductive ThunkValCase (ctx : Ctx) (grade : Grade) (ty : Ty) (val : Val ctx (.thunk grade ty)) where
  | thunk (inner : Code ctx grade ty) (hEq : val = .thunk inner) (hLt : sizeOf inner < sizeOf val)
  | appLam {dom : Ty} (lamBody : Val (dom :: ctx) (.thunk grade ty)) (arg : Val ctx dom)
      (hEq : val = .app (.lam lamBody) arg) (hLt : sizeOf lamBody < sizeOf val)
  | appOther {dom : Ty} (fn : Val ctx (.arrow dom (.thunk grade ty))) (arg : Val ctx dom)
      (hEq : val = .app fn arg)
  | valueSumCases {leftT rightT : Ty} (scrutinee : Val ctx (.sum leftT rightT))
      (left : Val (leftT :: ctx) (.thunk grade ty)) (right : Val (rightT :: ctx) (.thunk grade ty))
      (hEq : val = .valueSumCases scrutinee left right)
      (hLtL : sizeOf left < sizeOf val) (hLtR : sizeOf right < sizeOf val)
  | ite (cond : Val ctx .bool) (left right : Val ctx (.thunk grade ty))
      (hEq : val = .ite cond left right)
      (hLtL : sizeOf left < sizeOf val) (hLtR : sizeOf right < sizeOf val)
  | other

@[expose] def classifyThunkVal {ctx : Ctx} {grade : Grade} {ty : Ty}
    (val : Val ctx (.thunk grade ty)) : ThunkValCase ctx grade ty val :=
  match val with
  | .thunk inner => .thunk inner rfl (by simp_wf; omega)
  | .app fn arg =>
      match hLam : asLam? fn with
      | some ⟨lamBody, hLt⟩ =>
          .appLam lamBody arg (by rw [asLam?_eq_some hLam]) (by
            have hFn : sizeOf fn < sizeOf (Val.app fn arg) := by simp_wf; omega
            exact Nat.lt_trans hLt hFn)
      | none => .appOther fn arg rfl
  | .valueSumCases scrutinee left right =>
      .valueSumCases scrutinee left right rfl (by simp_wf; omega) (by simp_wf; omega)
  | .ite cond left right =>
      .ite cond left right rfl (by simp_wf; omega) (by simp_wf; omega)
  | _ => .other

@[expose] def compileCodeAStep (accept : Safe.Accept)
    (recCode : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Code source grade ty → Option (Code target .sfin ty))
    (recThunk : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Val source (.thunk grade ty) → Option (Code target .sfin ty))
    {source target : Ctx}
    (env : Env ctors list (ThunkRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty}
    (code : Code source grade ty) : Option (Code target .sfin ty) :=
  match keptCodeA? accept env code with
  | some kept => some (toSfin kept)
  | none =>
      match code with
      | .ret val => (evalPlainVal env val).map fun v => .lift (.ret v)
      | .bind src body =>
          match asRet? src with
          | some (⟨_⟩, rhs) =>
              match evalBinding env rhs with
              | some binding =>
                  compileLetBind binding
                    (recCode env.consPlain (.tail againVar) body)
                    (recCode (Env.cons binding env) againVar body)
              | none => none
          | none =>
              match recCode env againVar src, recCode env.consPlain (.tail againVar) body with
              | some src', some body' => some (.bind (left := .sfin) (right := .sfin) src' body')
              | _, _ => none
      | .sumCases scrutinee left right =>
          match evalBinding env scrutinee with
          | some (.layer field next rest hz runtimeScrut) =>
              match recCode (layerLeftEnv field hz env) (.tail againVar) left,
                  recCode (layerRightEnv next rest hz env) (.tail againVar) right with
              | some l', some r' => some (.sumCases runtimeScrut l' r')
              | _, _ => none
          | some b =>
              match b.toPlain?,
                  recCode env.consPlain (.tail againVar) left,
                  recCode env.consPlain (.tail againVar) right with
              | some s', some l', some r' => some (.sumCases s' l' r')
              | _, _, _ => none
          | none => none
      | .force suspended => recThunk env againVar suspended
      | .lift inner => recCode env againVar inner
      | .prim primitive arguments => (evalPlainArgs env arguments).map fun args => toSfin (.prim primitive args)
      | .score weight => (evalPlainVal env weight).map .score
      | .fail => some .fail
      | _ => none

@[expose] def compileThunkValAStep
    (recCode : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Code source grade ty → Option (Code target .sfin ty))
    (recThunk : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Val source (.thunk grade ty) → Option (Code target .sfin ty))
    {source target : Ctx}
    (env : Env ctors list (ThunkRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty}
    (val : Val source (.thunk grade ty)) : Option (Code target .sfin ty) :=
  match classifyThunkVal val with
  | .thunk inner _ _ => recCode env againVar inner
  | .appLam body arg _ _ =>
      match evalBinding env arg with
      | some binding =>
          compileLetBind binding
            (recThunk env.consPlain (.tail againVar) body)
            (recThunk (Env.cons binding env) againVar body)
      | none => none
  | .appOther fn arg _ =>
      match evalBinding env fn with
      | none => none
      | some b =>
          match evalPlainVal env arg with
          | none => none
          | some arg' =>
              match b with
              | .child childTree => some (callAgain againVar childTree arg')
              | .plain fn' => some (toSfin (.force (.app fn' arg')))
  | .valueSumCases scrutinee left right _ _ _ =>
      match evalBinding env scrutinee with
      | some (.layer field next rest hz runtimeScrut) =>
          match recThunk (layerLeftEnv field hz env) (.tail againVar) left,
              recThunk (layerRightEnv next rest hz env) (.tail againVar) right with
          | some l', some r' => some (.sumCases runtimeScrut l' r')
          | _, _ => none
      | some b =>
          match b.toPlain?,
              recThunk env.consPlain (.tail againVar) left,
              recThunk env.consPlain (.tail againVar) right with
          | some s', some l', some r' => some (.sumCases s' l' r')
          | _, _, _ => none
      | none => none
  | .ite cond left right _ _ _ =>
      compileLazyIte (evalPlainVal env cond)
        (recThunk (env.weaken .unit) (.tail againVar) left)
        (recThunk (env.weaken .unit) (.tail againVar) right)
  | .other => (evalPlainVal env val).map fun v => toSfin (.force v)

mutual

@[expose] def compileCodeAAt (accept : Safe.Accept) : Nat →
    {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
    Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
    {grade : Grade} → {ty : Ty} → Code source grade ty → Option (Code target .sfin ty)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, _, _, env, againVar, _, _, code =>
      compileCodeAStep accept (compileCodeAAt accept n) (compileThunkValAAt accept n)
        env againVar code

@[expose] def compileThunkValAAt (accept : Safe.Accept) : Nat →
    {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
    Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
    {grade : Grade} → {ty : Ty} → Val source (.thunk grade ty) → Option (Code target .sfin ty)
  | 0, _, _, _, _, _, _, _ => none
  | n + 1, _, _, env, againVar, _, _, val =>
      compileThunkValAStep (compileCodeAAt accept n) (compileThunkValAAt accept n)
        env againVar val

end

/-- Compile a `Code` phrase inside a thunk-returning applied fold arm into
`.sfin`-graded `Code`, replacing symbolic child calls with direct `fix` calls. -/
@[expose] def compileCodeA (accept : Safe.Accept)
    {source target : Ctx}
    (env : Env ctors list (ThunkRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty}
    (code : Code source grade ty) : Option (Code target .sfin ty) :=
  compileCodeAAt accept code.size env againVar code

/-- Compile a `Val` of type `.thunk grade ty` into `.sfin`-graded `Code` of
type `ty`. -/
@[expose] def compileThunkValA (accept : Safe.Accept)
    {source target : Ctx}
    (env : Env ctors list (ThunkRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty}
    (val : Val source (.thunk grade ty)) : Option (Code target .sfin ty) :=
  compileThunkValAAt accept val.size env againVar val

/-- Soundness invariant for `FormA` recursive handle `againVar`: on every
strictly smaller tree `c`, the handle returns `SFinite.ofProbability (foldFn c a')`. -/
@[expose] def HandleAgreesA {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space (ThunkRes argTy resTy)).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (targetEnv : (Space.Types.environment target).Carrier) : Prop :=
  HandleAgrees .thunk foldFn curTree againVar targetEnv

theorem HandleAgreesA.weaken {target : Ctx} {extra : Ty}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space (ThunkRes argTy resTy)).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {targetEnv : (Space.Types.environment target).Carrier}
    (h : HandleAgreesA foldFn curTree againVar targetEnv)
    (extraVal : (Space.Types.space extra).Carrier) :
    HandleAgreesA foldFn curTree (.tail againVar) (extraVal, targetEnv) :=
  HandleAgrees.weaken h extraVal

private theorem keptCodeA?_sound (accept : Safe.Accept) {source target : Ctx}
    {env : Env ctors list (ThunkRes argTy resTy) source target} (envSafe : EnvSafe env)
    {grade : Grade} {ty : Ty} {code : Code source grade ty} {kept : Code target grade ty}
    (found : keptCodeA? accept env code = some kept) :
    ∃ (codeSafe : Safe code Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (ThunkRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        Safe.Meaning.meaning kept keptSafe targetEnv = Safe.Meaning.meaning code codeSafe sourceEnv := by
  unfold keptCodeA? at found
  cases hRen : PartialRenaming.renameOption code env.partialRenaming with
  | none => rw [hRen] at found; cases found
  | some candidate =>
      rw [hRen] at found; dsimp only at found
      by_cases ok : (accept.code code && accept.code candidate) = true
      · rw [ite_eq_left ok, Option.some.injEq] at found; subst found
        simp only [Bool.and_eq_true] at ok
        have codeSafe := accept.code_safe code ok.1
        have keptSafe := accept.code_safe candidate ok.2
        refine ⟨codeSafe, keptSafe, fun foldFn curTree sEnv tEnv eRel => ?_⟩
        exact (Safe.PartialRenaming.meaning_at code candidate env.partialRenaming hRen
          codeSafe keptSafe sEnv tEnv eRel.partialRenaming_agree).symm
      · rw [ite_eq_right ok] at found; cases found

private theorem compileCodeAStep_sound (accept : Safe.Accept)
    {recCode : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Code source grade ty → Option (Code target .sfin ty)}
    {recThunk : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Val source (.thunk grade ty) → Option (Code target .sfin ty)}
    (ihCode : ∀ {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {grade : Grade} {ty : Ty} (code : Code source grade ty) {out : Code target .sfin ty},
      recCode env againVar code = some out →
      ∃ (codeSafe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (ThunkRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesA foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning code codeSafe sourceEnv))
    (ihThunk : ∀ {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {grade : Grade} {ty : Ty} (val : Val source (.thunk grade ty)) {out : Code target .sfin ty},
      recThunk env againVar val = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (ThunkRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesA foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv))
    {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty} (code : Code source grade ty) {out : Code target .sfin ty}
    (found : compileCodeAStep accept recCode recThunk env againVar code = some out) :
    ∃ (codeSafe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (ThunkRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgreesA foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning code codeSafe sourceEnv) := by
  unfold compileCodeAStep at found
  cases hKept : keptCodeA? accept env code with
  | some kept =>
      rw [hKept] at found; cases found
      obtain ⟨cSafe, kSafe, eq⟩ := keptCodeA?_sound accept envSafe hKept
      refine ⟨cSafe, toSfin_safe kSafe, fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
      rw [toSfin_apply kSafe tEnv, eq foldFn curTree sEnv tEnv eRel]
  | none =>
      rw [hKept] at found; clear hKept; dsimp only at found
      cases code with
      | ret val =>
          simp only at found
          obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨vSafe, v'Safe, vEq⟩ := evalPlainVal_sound envSafe val hv'
          refine ⟨Safe.ret vSafe, Safe.lift (Safe.ret v'Safe), fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
          refine (toSfin_apply (grade := .prob) (Safe.ret v'Safe) tEnv).trans ?_
          rw [Safe.Rules.ret_everywhere_of v' _ v'Safe tEnv,
            Safe.Rules.ret_everywhere_of val _ vSafe sEnv, vEq foldFn curTree sEnv tEnv eRel]
      | @bind _ _ _ _ bodyGrade src body =>
          simp only at found
          cases hRet : asRet? src with
          | some p =>
              rw [hRet] at found
              rcases p with ⟨⟨eq⟩, rhs⟩; subst eq
              obtain ⟨_, rfl⟩ := asRet?_eq_some hRet; dsimp only at found
              cases hRhs : evalBinding env rhs with
              | none => rw [hRhs] at found; cases found
              | some binding =>
                  rw [hRhs] at found; dsimp only at found
                  obtain ⟨rhsSafe, bSafe, bRel⟩ := evalBinding_sound envSafe rhs hRhs
                  obtain ⟨bodySafe, outSafe, bodyEq⟩ :=
                    compileLetBind_sound (k := .thunk) envSafe bSafe
                      (rhsVal := fun sEnv => Safe.Meaning.meaning rhs rhsSafe sEnv) bRel found
                      (BodySafe := Safe body Measure.Set.univ)
                      (bodyMeaning := fun bs sEnv _ =>
                        Space.Monad.Laws.embed bodyGrade (Space.Types.space ty) (Safe.Meaning.meaning body bs sEnv))
                      (fun body' hB =>
                        let ⟨bs, b's, eq⟩ := ihCode (EnvSafe.consPlain envSafe) (.tail againVar) body hB
                        ⟨bs, b's, fun foldFn curTree sEnv tEnv x hRel hAg => eq foldFn curTree (x, sEnv) (x, tEnv) hRel hAg⟩)
                      (fun hS => ihCode (EnvSafe.cons bSafe envSafe) againVar body hS)
                  refine ⟨Safe.bind (Safe.ret rhsSafe) bodySafe, outSafe,
                    fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                  rw [Safe.Equations.bind_ret_apply rhs body _ rhsSafe bodySafe sEnv]
                  exact bodyEq foldFn curTree sEnv tEnv eRel hAgain
          | none =>
              rw [hRet] at found; dsimp only at found
              cases hSrc : recCode env againVar src with
              | none => rw [hSrc] at found; cases found
              | some src' =>
                  rw [hSrc] at found
                  cases hBody : recCode env.consPlain (.tail againVar) body with
                  | none => rw [hBody] at found; cases found
                  | some body' =>
                      rw [hBody] at found; cases found
                      obtain ⟨srcSafe, src'Safe, srcEq⟩ := ihCode envSafe againVar src hSrc
                      obtain ⟨bodySafe, body'Safe, bodyEq⟩ :=
                        ihCode (EnvSafe.consPlain envSafe) (.tail againVar) body hBody
                      refine ⟨Safe.bind srcSafe bodySafe, Safe.bind src'Safe body'Safe,
                        fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                      change Space.Monad.Laws.embed (Grade.join .sfin .sfin) (Space.Types.space ty) _ = _
                      rw [Safe.Meaning.bind_embed_everywhere src' body' _ src'Safe body'Safe tEnv,
                        Safe.Meaning.bind_embed_everywhere src body _ srcSafe bodySafe sEnv]
                      change SFinite.bind (Safe.Meaning.meaning src' src'Safe tEnv) _ = _
                      rw [srcEq foldFn curTree sEnv tEnv eRel hAgain]
                      exact SFinite.bind_congr rfl fun v =>
                        bodyEq foldFn curTree (v, sEnv) (v, tEnv)
                          (EnvRel.consPlain (envSafe := envSafe) eRel v) (hAgain.weaken v)
      | sumCases scrutinee left right =>
          simp only at found
          cases hScrut : evalBinding env scrutinee with
          | none => rw [hScrut] at found; cases found
          | some b =>
              rw [hScrut] at found
              obtain ⟨sSafe, bSafe, bRel⟩ := evalBinding_sound envSafe scrutinee hScrut
              cases b with
              | layer field next rest hz runtimeScrut =>
                  simp only at found
                  cases hl : recCode (layerLeftEnv field hz env) (.tail againVar) left with
                  | none => rw [hl] at found; cases found
                  | some l' =>
                      rw [hl] at found
                      cases hr : recCode (layerRightEnv next rest hz env) (.tail againVar) right with
                      | none => rw [hr] at found; cases found
                      | some r' =>
                          rw [hr] at found; cases found
                          obtain ⟨lSafe, l'Safe, lEq⟩ :=
                            ihCode (layerLeftEnv_safe field hz envSafe) (.tail againVar) left hl
                          obtain ⟨rSafe', r''Safe, rEq⟩ :=
                            ihCode (layerRightEnv_safe next rest hz envSafe) (.tail againVar) right hr
                          refine ⟨Safe.sumCases sSafe
                              (Safe.safe_restrict left (fun _ _ => trivial) lSafe)
                              (Safe.safe_restrict right (fun _ _ => trivial) rSafe'),
                            Safe.sumCases bSafe
                              (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
                              (Safe.safe_restrict r' (fun _ _ => trivial) r''Safe),
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          rw [Safe.Meaning.sumCases_everywhere scrutinee left right _ sSafe lSafe rSafe' sEnv]
                          exact layer_sumCases_meaning envSafe bSafe l'Safe r''Safe
                            foldFn curTree sEnv tEnv eRel
                            (Safe.Meaning.meaning scrutinee sSafe)
                            (Safe.Meaning.meaning left lSafe) (Safe.Meaning.meaning right rSafe')
                            (Space.Monad.Laws.embed grade (Space.Types.space ty))
                            (bRel foldFn curTree sEnv tEnv eRel)
                            (fun partVal srcPart hRel => lEq foldFn curTree _ _ hRel (hAgain.weaken partVal))
                            (fun laterVal srcLater hRel => rEq foldFn curTree _ _ hRel (hAgain.weaken laterVal))
              | plain s' =>
                  dsimp only [Binding.toPlain?] at found
                  cases hl : recCode env.consPlain (.tail againVar) left with
                  | none => rw [hl] at found; cases found
                  | some l' =>
                      rw [hl] at found
                      cases hr : recCode env.consPlain (.tail againVar) right with
                      | none => rw [hr] at found; cases found
                      | some r' =>
                          rw [hr] at found; cases found
                          obtain ⟨lSafe, l'Safe, lEq⟩ :=
                            ihCode (EnvSafe.consPlain envSafe) (.tail againVar) left hl
                          obtain ⟨rSafe, r'Safe, rEq⟩ :=
                            ihCode (EnvSafe.consPlain envSafe) (.tail againVar) right hr
                          refine ⟨Safe.sumCases sSafe
                              (Safe.safe_restrict left (fun _ _ => trivial) lSafe)
                              (Safe.safe_restrict right (fun _ _ => trivial) rSafe),
                            Safe.sumCases bSafe
                              (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
                              (Safe.safe_restrict r' (fun _ _ => trivial) r'Safe),
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          rw [Safe.Meaning.sumCases_everywhere scrutinee left right _ sSafe lSafe rSafe sEnv]
                          exact plain_sumCases_meaning envSafe bSafe l'Safe r'Safe
                            foldFn curTree sEnv tEnv eRel
                            (Safe.Meaning.meaning scrutinee sSafe)
                            (Safe.Meaning.meaning left lSafe) (Safe.Meaning.meaning right rSafe)
                            (Space.Monad.Laws.embed grade (Space.Types.space ty))
                            (bRel foldFn curTree sEnv tEnv eRel)
                            (fun x hRel => lEq foldFn curTree _ _ hRel (hAgain.weaken x))
                            (fun y hRel => rEq foldFn curTree _ _ hRel (hAgain.weaken y))
      | force suspended =>
          simp only at found
          obtain ⟨sSafe, outSafe, sEq⟩ := ihThunk envSafe againVar suspended found
          refine ⟨Safe.force sSafe, outSafe, fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
          rw [Safe.Values.force_apply suspended _ sSafe sEnv]
          exact sEq foldFn curTree sEnv tEnv eRel hAgain
      | lift inner =>
          simp only at found
          obtain ⟨iSafe, outSafe, iEq⟩ := ihCode envSafe againVar inner found
          refine ⟨Safe.lift iSafe, outSafe, fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
          exact (iEq foldFn curTree sEnv tEnv eRel hAgain).trans (toSfin_apply (grade := .prob) iSafe sEnv).symm
      | prim primitive arguments =>
          simp only at found
          obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨aSafe, a'Safe, aEq⟩ := evalPlainArgs_sound envSafe arguments ha'
          refine ⟨Safe.prim primitive aSafe, toSfin_safe (Safe.prim primitive a'Safe),
            fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
          rw [toSfin_apply (Safe.prim primitive a'Safe) tEnv,
            Safe.Rules.prim_apply primitive _ _ a'Safe tEnv,
            Safe.Rules.prim_apply primitive _ _ aSafe sEnv, aEq foldFn curTree sEnv tEnv eRel]
      | score weight =>
          simp only at found
          obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp found
          obtain ⟨wSafe, w'Safe, wEq⟩ := evalPlainVal_sound envSafe weight hw'
          refine ⟨Safe.score wSafe, Safe.score w'Safe, fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
          change Safe.Meaning.meaning (.score w') (Safe.score w'Safe) tEnv =
            Safe.Meaning.meaning (.score weight) (Safe.score wSafe) sEnv
          rw [Safe.Rules.score_apply _ _ w'Safe tEnv, Safe.Rules.score_apply _ _ wSafe sEnv,
            wEq foldFn curTree sEnv tEnv eRel]
      | fail =>
          simp only at found
          cases found
          refine ⟨Safe.fail, Safe.fail, fun _ _ sEnv tEnv _ _ => ?_⟩
          exact (Safe.Meaning.meaning_apply _ Safe.fail tEnv).trans
            ((Safe.failOn_apply Safe.fail _).trans
              ((Safe.Meaning.meaning_apply _ Safe.fail sEnv).trans (Safe.failOn_apply Safe.fail _)).symm)
      | _ => simp only at found; cases found

private theorem compileThunkValAStep_sound
    {recCode : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Code source grade ty → Option (Code target .sfin ty)}
    {recThunk : {source target : Ctx} → Env ctors list (ThunkRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {grade : Grade} → {ty : Ty} → Val source (.thunk grade ty) → Option (Code target .sfin ty)}
    (ihCode : ∀ {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {grade : Grade} {ty : Ty} (code : Code source grade ty) {out : Code target .sfin ty},
      recCode env againVar code = some out →
      ∃ (codeSafe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (ThunkRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesA foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning code codeSafe sourceEnv))
    (ihThunk : ∀ {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {grade : Grade} {ty : Ty} (val : Val source (.thunk grade ty)) {out : Code target .sfin ty},
      recThunk env againVar val = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (ThunkRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesA foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv))
    {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty} (val : Val source (.thunk grade ty)) {out : Code target .sfin ty}
    (found : compileThunkValAStep recCode recThunk env againVar val = some out) :
    ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (ThunkRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgreesA foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv) := by
  unfold compileThunkValAStep at found
  cases hCls : classifyThunkVal val with
  | thunk inner hEq _ =>
      rw [hCls] at found; dsimp only at found
      obtain ⟨iSafe, outSafe, iEq⟩ := ihCode envSafe againVar inner found
      clear hCls found; subst hEq
      refine ⟨Safe.thunk iSafe, outSafe, fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
      rw [Safe.Values.thunk_apply inner _ iSafe sEnv]
      exact iEq foldFn curTree sEnv tEnv eRel hAgain
  | appLam body arg hEq _ =>
      rw [hCls] at found; dsimp only at found
      cases hRhs : evalBinding env arg with
      | none => rw [hRhs] at found; cases found
      | some binding =>
          rw [hRhs] at found; dsimp only at found
          obtain ⟨rhsSafe, bSafe, bRel⟩ := evalBinding_sound envSafe arg hRhs
          obtain ⟨bodySafe, outSafe, bodyEq⟩ :=
            compileLetBind_sound (k := .thunk) envSafe bSafe
              (rhsVal := fun sEnv => Safe.Meaning.meaning arg rhsSafe sEnv) bRel found
              (BodySafe := Safe body Measure.Set.univ)
              (bodyMeaning := fun bs sEnv _ =>
                Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning body bs sEnv))
              (fun body' hB =>
                let ⟨bs, b's, eq⟩ := ihThunk (EnvSafe.consPlain envSafe) (.tail againVar) body hB
                ⟨bs, b's, fun foldFn curTree sEnv tEnv x hRel hAg => eq foldFn curTree (x, sEnv) (x, tEnv) hRel hAg⟩)
              (fun hS => ihThunk (EnvSafe.cons bSafe envSafe) againVar body hS)
          clear hCls found; subst hEq
          refine ⟨Safe.app (Safe.lam bodySafe) rhsSafe, outSafe,
            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
          rw [Safe.Values.app_apply _ _ _ (Safe.lam bodySafe) rhsSafe sEnv,
            Safe.Values.lam_apply _ _ bodySafe sEnv]
          exact bodyEq foldFn curTree sEnv tEnv eRel hAgain
  | appOther fn arg hEq =>
      rw [hCls] at found; dsimp only at found
      cases hFn : evalBinding env fn with
      | none => rw [hFn] at found; cases found
      | some fb =>
          rw [hFn] at found; dsimp only at found
          cases hArg : evalPlainVal env arg with
          | none => rw [hArg] at found; cases found
          | some arg' =>
              rw [hArg] at found; dsimp only at found
              obtain ⟨fnSafe, fbSafe, fnRel⟩ := evalBinding_sound envSafe fn hFn
              obtain ⟨argSafe, arg'Safe, argEq⟩ := evalPlainVal_sound envSafe arg hArg
              cases fb with
              | child childTree =>
                  cases found; clear hCls; subst hEq
                  refine ⟨Safe.app fnSafe argSafe, callAgain_safe againVar fbSafe arg'Safe,
                    fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                  obtain ⟨hLt, hFoldEq⟩ := fnRel foldFn curTree sEnv tEnv eRel
                  rw [Safe.Values.app_apply _ _ _ fnSafe argSafe sEnv,
                    ← argEq foldFn curTree sEnv tEnv eRel, ← hFoldEq]
                  exact callAgain_apply againVar fbSafe arg'Safe tEnv _ (hAgain _ _ hLt)
              | plain fn' =>
                  cases found; clear hCls; subst hEq
                  refine ⟨Safe.app fnSafe argSafe, toSfin_safe (Safe.force (Safe.app fbSafe arg'Safe)),
                    fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
                  rw [toSfin_apply (Safe.force (Safe.app fbSafe arg'Safe)) tEnv,
                    Safe.Values.force_apply _ _ (Safe.app fbSafe arg'Safe) tEnv,
                    Safe.Values.app_apply _ _ _ fbSafe arg'Safe tEnv,
                    Safe.Values.app_apply _ _ _ fnSafe argSafe sEnv,
                    fnRel foldFn curTree sEnv tEnv eRel, argEq foldFn curTree sEnv tEnv eRel]
  | valueSumCases scrutinee left right hEq _ _ =>
      rw [hCls] at found; dsimp only at found
      cases hScrut : evalBinding env scrutinee with
      | none => rw [hScrut] at found; cases found
      | some b =>
          rw [hScrut] at found
          obtain ⟨sSafe, bSafe, bRel⟩ := evalBinding_sound envSafe scrutinee hScrut
          cases b with
          | layer field next rest hz runtimeScrut =>
              simp only at found
              cases hl : recThunk (layerLeftEnv field hz env) (.tail againVar) left with
              | none => rw [hl] at found; cases found
              | some l' =>
                  rw [hl] at found
                  cases hr : recThunk (layerRightEnv next rest hz env) (.tail againVar) right with
                  | none => rw [hr] at found; cases found
                  | some r' =>
                      rw [hr] at found; cases found
                      obtain ⟨lSafe, l'Safe, lEq⟩ :=
                        ihThunk (layerLeftEnv_safe field hz envSafe) (.tail againVar) left hl
                      obtain ⟨rSafe', r''Safe, rEq⟩ :=
                        ihThunk (layerRightEnv_safe next rest hz envSafe) (.tail againVar) right hr
                      clear hCls; subst hEq
                      refine ⟨Safe.valueSumCases sSafe lSafe rSafe',
                        Safe.sumCases bSafe
                          (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
                          (Safe.safe_restrict r' (fun _ _ => trivial) r''Safe),
                        fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                      rw [Safe.Values.valueSumCases_apply scrutinee left right _ sSafe lSafe rSafe' sEnv]
                      exact layer_sumCases_meaning envSafe bSafe l'Safe r''Safe
                        foldFn curTree sEnv tEnv eRel
                        (Safe.Meaning.meaning scrutinee sSafe)
                        (Safe.Meaning.meaning left lSafe) (Safe.Meaning.meaning right rSafe')
                        (Space.Monad.Laws.embed grade (Space.Types.space ty))
                        (bRel foldFn curTree sEnv tEnv eRel)
                        (fun partVal srcPart hRel => lEq foldFn curTree _ _ hRel (hAgain.weaken partVal))
                        (fun laterVal srcLater hRel => rEq foldFn curTree _ _ hRel (hAgain.weaken laterVal))
          | plain s' =>
              dsimp only [Binding.toPlain?] at found
              cases hl : recThunk env.consPlain (.tail againVar) left with
              | none => rw [hl] at found; cases found
              | some l' =>
                  rw [hl] at found
                  cases hr : recThunk env.consPlain (.tail againVar) right with
                  | none => rw [hr] at found; cases found
                  | some r' =>
                      rw [hr] at found; cases found
                      obtain ⟨lSafe, l'Safe, lEq⟩ :=
                        ihThunk (EnvSafe.consPlain envSafe) (.tail againVar) left hl
                      obtain ⟨rSafe, r'Safe, rEq⟩ :=
                        ihThunk (EnvSafe.consPlain envSafe) (.tail againVar) right hr
                      clear hCls; subst hEq
                      refine ⟨Safe.valueSumCases sSafe lSafe rSafe,
                        Safe.sumCases bSafe
                          (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
                          (Safe.safe_restrict r' (fun _ _ => trivial) r'Safe),
                        fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                      rw [Safe.Values.valueSumCases_apply scrutinee left right _ sSafe lSafe rSafe sEnv]
                      exact plain_sumCases_meaning envSafe bSafe l'Safe r'Safe
                        foldFn curTree sEnv tEnv eRel
                        (Safe.Meaning.meaning scrutinee sSafe)
                        (Safe.Meaning.meaning left lSafe) (Safe.Meaning.meaning right rSafe)
                        (Space.Monad.Laws.embed grade (Space.Types.space ty))
                        (bRel foldFn curTree sEnv tEnv eRel)
                        (fun x hRel => lEq foldFn curTree _ _ hRel (hAgain.weaken x))
                        (fun y hRel => rEq foldFn curTree _ _ hRel (hAgain.weaken y))
  | ite cond left right hEq _ _ =>
      rw [hCls] at found; dsimp only at found
      obtain ⟨vSafe, outSafe, vEq⟩ :=
        compileLazyIte_sound (k := .thunk) (ty := .thunk grade ty) envSafe found
          (fun _ v => Space.Monad.Laws.embed grade (Space.Types.space ty) v)
          (fun _ hl =>
            let ⟨ls, l's, eq⟩ := ihThunk (EnvSafe.weaken .unit envSafe) (.tail againVar) left hl
            ⟨ls, l's, fun foldFn curTree sEnv tEnv hRel hAg => eq foldFn curTree sEnv ((), tEnv) hRel hAg⟩)
          (fun _ hr =>
            let ⟨rs, r's, eq⟩ := ihThunk (EnvSafe.weaken .unit envSafe) (.tail againVar) right hr
            ⟨rs, r's, fun foldFn curTree sEnv tEnv hRel hAg => eq foldFn curTree sEnv ((), tEnv) hRel hAg⟩)
      clear hCls found; subst hEq
      exact ⟨vSafe, outSafe, vEq⟩
  | other =>
      rw [hCls] at found; dsimp only at found
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨vSafe, v'Safe, vEq⟩ := evalPlainVal_sound envSafe val hv'
      refine ⟨vSafe, toSfin_safe (Safe.force v'Safe), fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
      rw [toSfin_apply (Safe.force v'Safe) tEnv, Safe.Values.force_apply _ _ v'Safe tEnv,
        vEq foldFn curTree sEnv tEnv eRel]

private theorem compileAAt_sound (accept : Safe.Accept) (n : Nat) :
    (∀ {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {grade : Grade} {ty : Ty} (code : Code source grade ty) {out : Code target .sfin ty},
      compileCodeAAt accept n env againVar code = some out →
      ∃ (codeSafe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (ThunkRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesA foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning code codeSafe sourceEnv)) ∧
    (∀ {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {grade : Grade} {ty : Ty} (val : Val source (.thunk grade ty)) {out : Code target .sfin ty},
      compileThunkValAAt accept n env againVar val = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (ThunkRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesA foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv)) := by
  induction n with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ found; cases found
      · intro _ _ _ _ _ _ _ _ _ found; cases found
  | succ n ih =>
      refine ⟨?_, ?_⟩
      · intro _ _ _ envSafe againVar _ _ code _ found
        exact compileCodeAStep_sound accept ih.1 ih.2 envSafe againVar code found
      · intro _ _ _ envSafe againVar _ _ val _ found
        exact compileThunkValAStep_sound ih.1 ih.2 envSafe againVar val found

theorem compileCodeA_sound (accept : Safe.Accept)
    {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty} (code : Code source grade ty) {out : Code target .sfin ty}
    (found : compileCodeA accept env againVar code = some out) :
    ∃ (codeSafe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (ThunkRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgreesA foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning code codeSafe sourceEnv) :=
  (compileAAt_sound accept code.size).1 envSafe againVar code found

theorem compileThunkValA_sound (accept : Safe.Accept)
    {source target : Ctx} {env : Env ctors list (ThunkRes argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {grade : Grade} {ty : Ty} (val : Val source (.thunk grade ty)) {out : Code target .sfin ty}
    (found : compileThunkValA accept env againVar val = some out) :
    ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (ThunkRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgreesA foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          Space.Monad.Laws.embed grade (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv) :=
  (compileAAt_sound accept val.size).2 envSafe againVar val found

end FormA

end RePPL.Ch.Cps.AppliedFold
