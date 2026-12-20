module

public import RePPL.Ch.Cps.AppliedFold.FormA
public import RePPL.Ch.Cps.AppliedFold.FormB
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section UnifiedApplied

variable {ctors : List (List Nat)} {list : FieldList ctors} {argTy resTy : Ty}

@[expose] def ReturnKind.compileBody : (k : ReturnKind) → k.Accept →
    {source target : Ctx} →
    Env ctors list (k.resTy argTy resTy) source target →
    Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
    Val source (k.bodyTy resTy) → Option (Code target .sfin resTy)
  | .thunk, accept, _, _, env, againVar, body => compileThunkValA accept env againVar body
  | .pure, _, _, _, env, againVar, body => compilePureValB env againVar body

theorem ReturnKind.compileBody_sound : (k : ReturnKind) → (acc : k.Accept) →
    {source target : Ctx} → {env : Env ctors list (k.resTy argTy resTy) source target} →
    (envSafe : EnvSafe env) →
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)) →
    (body : Val source (k.bodyTy resTy)) → {out : Code target .sfin resTy} →
    k.compileBody acc env againVar body = some out →
    ∃ (bodySafe : Safe body Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (k.resTy argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgrees k foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          k.sfinMeaning (Safe.Meaning.meaning body bodySafe sourceEnv)
  | .thunk, accept, _, _, _, envSafe, againVar, body, _, found =>
      compileThunkValA_sound accept envSafe againVar body found
  | .pure, _, _, _, _, envSafe, againVar, body, _, found =>
      compilePureValB_sound envSafe againVar body found

@[expose] def ReturnKind.compilePureRhs : (k : ReturnKind) →
    {source target : Ctx} →
    Env ctors list (k.resTy argTy resTy) source target →
    Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
    {ty : Ty} → Val source ty → Option (Code target .sfin ty)
  | .thunk, _, _, _, _, _, _ => none
  | .pure, _, _, env, againVar, _, rhs => compilePureValB env againVar rhs

theorem ReturnKind.compilePureRhs_sound : (k : ReturnKind) →
    {source target : Ctx} → {env : Env ctors list (k.resTy argTy resTy) source target} →
    (envSafe : EnvSafe env) →
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)) →
    {ty : Ty} → (rhs : Val source ty) → {out : Code target .sfin ty} →
    k.compilePureRhs env againVar rhs = some out →
    ∃ (rhsSafe : Safe rhs Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (k.resTy argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgrees k foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning rhs rhsSafe sourceEnv)
  | .thunk, _, _, _, _, _, _, _, _, found => by cases found
  | .pure, _, _, _, envSafe, againVar, _, rhs, _, found =>
      compilePureValB_sound envSafe againVar rhs found

inductive AppliedValView {source : Ctx} {argTy resTy : Ty} {k : ReturnKind}
    (val : Val source (k.resTy argTy resTy)) where
  | lam (body : Val (argTy :: source) (k.bodyTy resTy)) (eq : val = .lam body)
  | appLam {bindTy : Ty} (body : Val (bindTy :: source) (k.resTy argTy resTy))
      (rhs : Val source bindTy) (eq : val = .app (.lam body) rhs)
  | valueSumCases {leftTy rightTy : Ty} (scrutinee : Val source (.sum leftTy rightTy))
      (left : Val (leftTy :: source) (k.resTy argTy resTy))
      (right : Val (rightTy :: source) (k.resTy argTy resTy))
      (eq : val = .valueSumCases scrutinee left right)
  | ite (cond : Val source .bool) (left right : Val source (k.resTy argTy resTy))
      (eq : val = .ite cond left right)
  | other

@[expose] def classifyAppliedVal {source : Ctx} {argTy resTy : Ty} {k : ReturnKind} :
    (val : Val source (k.resTy argTy resTy)) → AppliedValView val
  | .lam body => .lam body rfl
  | .app fn rhs =>
      match hLam : asLam? fn with
      | some ⟨body, _⟩ => .appLam body rhs (by rw [asLam?_eq_some hLam])
      | none => .other
  | .valueSumCases scrutinee left right => .valueSumCases scrutinee left right rfl
  | .ite cond left right => .ite cond left right rfl
  | _ => .other

@[expose] def compileAppliedValStep (k : ReturnKind) (acc : k.Accept)
    (rec : {source target : Ctx} → Env ctors list (k.resTy argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      Val source (k.resTy argTy resTy) → Val target argTy → Option (Code target .sfin resTy))
    {source target : Ctx}
    (env : Env ctors list (k.resTy argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (val : Val source (k.resTy argTy resTy)) (arg : Val target argTy) :
    Option (Code target .sfin resTy) :=
  match classifyAppliedVal val with
  | .lam body _ =>
      if isTrivialVal arg then
        k.compileBody acc (Env.cons (.plain arg) env) againVar body
      else
        (k.compileBody acc env.consPlain (.tail againVar) body).map
          (.bind (left := .prob) (right := .sfin) (.ret arg))
  | .appLam body rhs _ =>
      match evalBinding env rhs with
      | some binding =>
          compileLetBind binding
            (rec env.consPlain (.tail againVar) body (arg.weaken _))
            (rec (Env.cons binding env) againVar body arg)
      | none =>
          match k.compilePureRhs env againVar rhs,
              rec env.consPlain (.tail againVar) body (arg.weaken _) with
          | some rhsCode, some bodyCode =>
              some (.bind (left := .sfin) (right := .sfin) rhsCode bodyCode)
          | _, _ => none
  | .valueSumCases scrutinee left right _ =>
      match evalBinding env scrutinee with
      | some (.layer field next rest hz runtimeScrut) =>
          match rec (layerLeftEnv field hz env) (.tail againVar) left (arg.weaken _),
              rec (layerRightEnv next rest hz env) (.tail againVar) right (arg.weaken _) with
          | some l', some r' => some (.sumCases runtimeScrut l' r')
          | _, _ => none
      | some b =>
          match b.toPlain?,
              rec env.consPlain (.tail againVar) left (arg.weaken _),
              rec env.consPlain (.tail againVar) right (arg.weaken _) with
          | some s', some l', some r' => some (.sumCases s' l' r')
          | _, _, _ => none
      | none => none
  | .ite cond left right _ =>
      compileLazyIte (evalPlainVal env cond)
        (rec (env.weaken .unit) (.tail againVar) left (arg.weaken .unit))
        (rec (env.weaken .unit) (.tail againVar) right (arg.weaken .unit))
  | .other =>
      match evalBinding env val with
      | some (.child childTree) => some (callAgain againVar childTree arg)
      | some b => b.toPlain?.map fun fn' => .lift (k.rootCode (.app fn' arg))
      | none => none

@[expose] def compileAppliedValAt (k : ReturnKind) (acc : k.Accept) : Nat →
    {source target : Ctx} →
    Env ctors list (k.resTy argTy resTy) source target →
    Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
    Val source (k.resTy argTy resTy) → Val target argTy → Option (Code target .sfin resTy)
  | 0, _, _, _, _, _, _ => none
  | n + 1, _, _, env, againVar, val, arg =>
      compileAppliedValStep k acc (compileAppliedValAt k acc n) env againVar val arg

/-- Compile an applied fold-result `Val` of type `k.resTy argTy resTy` applied
to `arg` into `.sfin`-graded `Code`. -/
@[expose] def compileAppliedVal (k : ReturnKind) (acc : k.Accept)
    {source target : Ctx}
    (env : Env ctors list (k.resTy argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (val : Val source (k.resTy argTy resTy)) (arg : Val target argTy) :
    Option (Code target .sfin resTy) :=
  compileAppliedValAt k acc val.size env againVar val arg

private theorem compileAppliedValStep_sound (k : ReturnKind) (acc : k.Accept)
    {rec : {source target : Ctx} → Env ctors list (k.resTy argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      Val source (k.resTy argTy resTy) → Val target argTy → Option (Code target .sfin resTy)}
    (ih : ∀ {source target : Ctx} {env : Env ctors list (k.resTy argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      (val : Val source (k.resTy argTy resTy)) {arg : Val target argTy} (argSafe : Safe arg Measure.Set.univ)
      {out : Code target .sfin resTy},
      rec env againVar val arg = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (k.resTy argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgrees k foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            k.sfinMeaning
              ((Safe.Meaning.meaning val valSafe sourceEnv) (Safe.Meaning.meaning arg argSafe targetEnv)))
    {source target : Ctx} {env : Env ctors list (k.resTy argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (val : Val source (k.resTy argTy resTy)) {arg : Val target argTy} (argSafe : Safe arg Measure.Set.univ)
    {out : Code target .sfin resTy}
    (found : compileAppliedValStep k acc rec env againVar val arg = some out) :
    ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (k.resTy argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgrees k foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          k.sfinMeaning
            ((Safe.Meaning.meaning val valSafe sourceEnv) (Safe.Meaning.meaning arg argSafe targetEnv)) := by
  unfold compileAppliedValStep at found
  cases hCls : classifyAppliedVal val with
  | lam body hEq =>
      rw [hCls] at found; dsimp only at found; clear hCls; subst hEq
      by_cases hTriv : isTrivialVal arg = true
      · rw [ite_eq_left hTriv] at found
        obtain ⟨bodySafe, outSafe, bodyEq⟩ :=
          k.compileBody_sound acc (EnvSafe.cons (binding := .plain arg) argSafe envSafe) againVar body found
        refine ⟨Safe.lam bodySafe, outSafe, fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
        rw [Safe.Values.lam_apply body _ bodySafe sEnv]
        exact bodyEq foldFn curTree _ tEnv
          (EnvRel.cons (binding := .plain arg) (bSafe := argSafe) (envSafe := envSafe) rfl eRel) hAgain
      · rw [ite_eq_right hTriv] at found
        simp only [Option.map_eq_some_iff] at found
        obtain ⟨body', hBody', rfl⟩ := found
        obtain ⟨bodySafe, body'Safe, bodyEq⟩ :=
          k.compileBody_sound acc (EnvSafe.consPlain envSafe) (.tail againVar) body hBody'
        refine ⟨Safe.lam bodySafe, Safe.bind (Safe.ret argSafe) body'Safe,
          fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
        rw [Safe.Equations.bind_ret_apply arg body' _ argSafe body'Safe tEnv,
          Safe.Values.lam_apply body _ bodySafe sEnv]
        exact bodyEq foldFn curTree _ _ (EnvRel.consPlain (envSafe := envSafe) eRel _) (hAgain.weaken _)
  | appLam body rhs hEq =>
      rw [hCls] at found; dsimp only at found; clear hCls; subst hEq
      cases hRhs : evalBinding env rhs with
      | some binding =>
          rw [hRhs] at found; dsimp only at found
          obtain ⟨rhsSafe, bSafe, bRel⟩ := evalBinding_sound envSafe rhs hRhs
          obtain ⟨bodySafe, outSafe, bodyEq⟩ :=
            compileLetBind_sound (k := k) envSafe bSafe
              (rhsVal := fun sEnv => Safe.Meaning.meaning rhs rhsSafe sEnv) bRel found
              (BodySafe := Safe body Measure.Set.univ)
              (bodyMeaning := fun bs sEnv tEnv =>
                k.sfinMeaning ((Safe.Meaning.meaning body bs sEnv) (Safe.Meaning.meaning arg argSafe tEnv)))
              (fun body' hB =>
                let ⟨bs, b's, eq⟩ := ih (EnvSafe.consPlain envSafe)
                  (.tail againVar) body (Safe.rename arg _ argSafe) hB
                ⟨bs, b's, fun foldFn curTree sEnv tEnv x hRel hAg =>
                  (eq foldFn curTree (x, sEnv) (x, tEnv) hRel hAg).trans
                    (congrArg k.sfinMeaning (congrArg _
                      (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken _) argSafe) x tEnv)))⟩)
              (fun hS => ih (EnvSafe.cons bSafe envSafe) againVar body argSafe hS)
          refine ⟨Safe.app (Safe.lam bodySafe) rhsSafe, outSafe,
            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
          rw [Safe.Values.app_apply _ _ _ (Safe.lam bodySafe) rhsSafe sEnv,
            Safe.Values.lam_apply _ _ bodySafe sEnv]
          exact bodyEq foldFn curTree sEnv tEnv eRel hAgain
      | none =>
          rw [hRhs] at found
          cases hRhsC : k.compilePureRhs env againVar rhs with
          | none => rw [hRhsC] at found; cases found
          | some rhsCode =>
              rw [hRhsC] at found
              cases hBodyC : rec env.consPlain (.tail againVar) body (arg.weaken _) with
              | none => rw [hBodyC] at found; cases found
              | some bodyCode =>
                  rw [hBodyC] at found; cases found
                  obtain ⟨rhsSafe, rhsCodeSafe, rhsEq⟩ := k.compilePureRhs_sound envSafe againVar rhs hRhsC
                  obtain ⟨bodySafe, bodyCodeSafe, bodyEq⟩ :=
                    ih (EnvSafe.consPlain envSafe) (.tail againVar)
                      body (Safe.rename arg _ argSafe) hBodyC
                  refine ⟨Safe.app (Safe.lam bodySafe) rhsSafe, Safe.bind rhsCodeSafe bodyCodeSafe,
                    fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                  rw [bind_sfin_pure_apply rhsCodeSafe bodyCodeSafe tEnv _
                      (rhsEq foldFn curTree sEnv tEnv eRel hAgain),
                    Safe.Values.app_apply _ _ _ (Safe.lam bodySafe) rhsSafe sEnv,
                    Safe.Values.lam_apply _ _ bodySafe sEnv]
                  refine (bodyEq foldFn curTree _ _ (EnvRel.consPlain (envSafe := envSafe) eRel _)
                    (hAgain.weaken _)).trans ?_
                  exact congrArg k.sfinMeaning (congrArg _
                    (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken _) argSafe) _ tEnv))
  | valueSumCases scrutinee left right hEq =>
      rw [hCls] at found; dsimp only at found
      cases hScrut : evalBinding env scrutinee with
      | none => rw [hScrut] at found; cases found
      | some b =>
          rw [hScrut] at found
          obtain ⟨sSafe, bSafe, bRel⟩ := evalBinding_sound envSafe scrutinee hScrut
          cases b with
          | layer field next rest hz runtimeScrut =>
              simp only at found
              cases hl : rec (layerLeftEnv field hz env) (.tail againVar) left (arg.weaken _) with
              | none => rw [hl] at found; cases found
              | some l' =>
                  rw [hl] at found
                  cases hr : rec (layerRightEnv next rest hz env) (.tail againVar) right (arg.weaken _) with
                  | none => rw [hr] at found; cases found
                  | some r' =>
                      rw [hr] at found; cases found
                      obtain ⟨lSafe, l'Safe, lEq⟩ :=
                        ih (layerLeftEnv_safe field hz envSafe) (.tail againVar) left
                          (Safe.rename arg _ argSafe) hl
                      obtain ⟨rSafe', r''Safe, rEq⟩ :=
                        ih (layerRightEnv_safe next rest hz envSafe) (.tail againVar) right
                          (Safe.rename arg _ argSafe) hr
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
                        (fun f => k.sfinMeaning (f (Safe.Meaning.meaning arg argSafe tEnv)))
                        (bRel foldFn curTree sEnv tEnv eRel)
                        (fun partVal srcPart hRel =>
                          (lEq foldFn curTree _ _ hRel (hAgain.weaken partVal)).trans
                            (congrArg k.sfinMeaning (congrArg _
                              (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken _) argSafe) partVal tEnv))))
                        (fun laterVal srcLater hRel =>
                          (rEq foldFn curTree _ _ hRel (hAgain.weaken laterVal)).trans
                            (congrArg k.sfinMeaning (congrArg _
                              (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken _) argSafe) laterVal tEnv))))
          | plain s' =>
              dsimp only [Binding.toPlain?] at found
              cases hl : rec env.consPlain (.tail againVar) left (arg.weaken _) with
              | none => rw [hl] at found; cases found
              | some l' =>
                  rw [hl] at found
                  cases hr : rec env.consPlain (.tail againVar) right (arg.weaken _) with
                  | none => rw [hr] at found; cases found
                  | some r' =>
                      rw [hr] at found; cases found
                      obtain ⟨lSafe, l'Safe, lEq⟩ :=
                        ih (EnvSafe.consPlain envSafe) (.tail againVar) left
                          (Safe.rename arg _ argSafe) hl
                      obtain ⟨rSafe, r'Safe, rEq⟩ :=
                        ih (EnvSafe.consPlain envSafe) (.tail againVar) right
                          (Safe.rename arg _ argSafe) hr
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
                        (fun f => k.sfinMeaning (f (Safe.Meaning.meaning arg argSafe tEnv)))
                        (bRel foldFn curTree sEnv tEnv eRel)
                        (fun x hRel =>
                          (lEq foldFn curTree _ _ hRel (hAgain.weaken x)).trans
                            (congrArg k.sfinMeaning (congrArg _
                              (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken _) argSafe) x tEnv))))
                        (fun y hRel =>
                          (rEq foldFn curTree _ _ hRel (hAgain.weaken y)).trans
                            (congrArg k.sfinMeaning (congrArg _
                              (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken _) argSafe) y tEnv))))
  | ite cond left right hEq =>
      rw [hCls] at found; dsimp only at found; clear hCls; subst hEq
      exact compileLazyIte_sound (k := k) (ty := k.resTy argTy resTy) envSafe found
        (fun tEnv f => k.sfinMeaning (f (Safe.Meaning.meaning arg argSafe tEnv)))
        (fun _ hl =>
          let ⟨ls, l's, eq⟩ := ih (EnvSafe.weaken .unit envSafe)
            (.tail againVar) left (Safe.rename arg _ argSafe) hl
          ⟨ls, l's, fun foldFn curTree sEnv tEnv hRel hAg =>
            (eq foldFn curTree sEnv ((), tEnv) hRel hAg).trans
              (congrArg k.sfinMeaning (congrArg _
                (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken .unit) argSafe) () tEnv)))⟩)
        (fun _ hr =>
          let ⟨rs, r's, eq⟩ := ih (EnvSafe.weaken .unit envSafe)
            (.tail againVar) right (Safe.rename arg _ argSafe) hr
          ⟨rs, r's, fun foldFn curTree sEnv tEnv hRel hAg =>
            (eq foldFn curTree sEnv ((), tEnv) hRel hAg).trans
              (congrArg k.sfinMeaning (congrArg _
                (Safe.Meaning.weaken arg argSafe (Safe.rename arg (Renaming.weaken .unit) argSafe) () tEnv)))⟩)
  | other =>
      rw [hCls] at found; dsimp only at found; clear hCls
      cases hEv : evalBinding env val with
      | none => rw [hEv] at found; cases found
      | some fb =>
          rw [hEv] at found
          obtain ⟨fnSafe, fbSafe, fnRel⟩ := evalBinding_sound envSafe val hEv
          cases fb with
          | child childTree =>
              cases found
              refine ⟨fnSafe, callAgain_safe againVar fbSafe argSafe,
                fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
              obtain ⟨hLt, hFoldEq⟩ := fnRel foldFn curTree sEnv tEnv eRel
              rw [← hFoldEq]
              exact callAgain_apply againVar fbSafe argSafe tEnv _ (hAgain _ _ hLt)
          | plain fn' =>
              simp only [Binding.toPlain?, Option.map_some, Option.some.injEq] at found; subst found
              refine ⟨fnSafe, Safe.lift (k.rootCode_safe (Safe.app fbSafe argSafe)),
                fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
              rw [k.liftRootCode_apply (Safe.app fbSafe argSafe) tEnv,
                Safe.Values.app_apply _ _ _ fbSafe argSafe tEnv, fnRel foldFn curTree sEnv tEnv eRel]

private theorem compileAppliedValAt_sound (k : ReturnKind) (acc : k.Accept) (n : Nat) :
    ∀ {source target : Ctx} {env : Env ctors list (k.resTy argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      (val : Val source (k.resTy argTy resTy)) {arg : Val target argTy} (argSafe : Safe arg Measure.Set.univ)
      {out : Code target .sfin resTy},
      compileAppliedValAt k acc n env againVar val arg = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (k.resTy argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgrees k foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            k.sfinMeaning
              ((Safe.Meaning.meaning val valSafe sourceEnv) (Safe.Meaning.meaning arg argSafe targetEnv)) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ found; cases found
  | succ n ih =>
      intro _ _ _ envSafe againVar val _ argSafe _ found
      exact compileAppliedValStep_sound k acc ih envSafe againVar val argSafe found

theorem compileAppliedVal_sound (k : ReturnKind) (acc : k.Accept)
    {source target : Ctx} {env : Env ctors list (k.resTy argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (val : Val source (k.resTy argTy resTy)) {arg : Val target argTy} (argSafe : Safe arg Measure.Set.univ)
    {out : Code target .sfin resTy}
    (found : compileAppliedVal k acc env againVar val arg = some out) :
    ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (k.resTy argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgrees k foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          k.sfinMeaning
            ((Safe.Meaning.meaning val valSafe sourceEnv) (Safe.Meaning.meaning arg argSafe targetEnv)) :=
  compileAppliedValAt_sound k acc val.size envSafe againVar val argSafe found

/-- Compile a `Val` of type `argTy → Thunk .prob resTy` applied to `arg` into
`.sfin`-graded `Code`. -/
@[expose] def compileAppliedValA (accept : Safe.Accept)
    {source target : Ctx}
    (env : Env ctors list (ThunkRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (val : Val source (ThunkRes argTy resTy)) (arg : Val target argTy) : Option (Code target .sfin resTy) :=
  compileAppliedVal .thunk accept env againVar val arg

/-- Compile a `Val` of type `argTy → resTy` applied to `arg` into `.sfin`
`Code`. -/
@[expose] def compileAppliedValB
    {source target : Ctx}
    (env : Env ctors list (PureRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (val : Val source (PureRes argTy resTy)) (arg : Val target argTy) : Option (Code target .sfin resTy) :=
  compileAppliedVal .pure .unit env againVar val arg

private theorem root_unroll_layer {ctors : List (List Nat)} (list : FieldList ctors)
    (hz : ctorsAllZero ctors = true) {R : Ty}
    (algVal : (Space.Types.space (Ty.algebra (.cons list .nil) [R])).Carrier)
    (t : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier) :
    let foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
        (Space.Types.space R).Carrier :=
      fun c => Space.Data.fold (.cons list .nil) [R] 0 (c, algVal)
    let opened := Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list
      (Space.Data.unroll (.cons list .nil) 0 t)
    (∀ index : Fin (ctors.get opened.1).length,
      Probability.Tree.rank
        (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
          (kidsAllZero_get (ctors.get opened.1) (ctorsAllZero_get hz opened.1) index)
          (opened.2.2 index)) <
        Probability.Tree.rank t) ∧
    foldFn t =
      algVal (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list
        ⟨opened.1, opened.2.1, fun index =>
          let hZero := kidsAllZero_get (ctors.get opened.1) (ctorsAllZero_get hz opened.1) index
          ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) hZero
            (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
              hZero (opened.2.2 index)))⟩) := by
  change Tree (Children.signature [ctors])
    (fun s c => (Space.Data.Fields.signatureFields (.cons list .nil) s c).Carrier) 0 at t
  cases t with
  | node ctor field kids =>
      have hOpen : Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list
          (Space.Data.unroll (.cons list .nil) 0 (Probability.Tree.node ctor field kids)) =
          ⟨ctor, field, kids⟩ :=
        Space.Data.FieldList.openLayer_closeLayer (.data [ctors] (.cons list .nil)) list ⟨ctor, field, kids⟩
      dsimp only; rw [hOpen]
      refine ⟨fun index => ?_, ?_⟩
      · have rankToZero : ∀ (s : Nat) (h : s = 0)
            (c : (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier),
            Probability.Tree.rank
              (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier) h c) =
              Probability.Tree.rank c := fun _ h _ => by cases h; rfl
        rw [rankToZero _ (kidsAllZero_get (ctors.get ctor) (ctorsAllZero_get hz ctor) index) (kids index)]
        exact Probability.Tree.rank_child_lt ctor field kids index
      · change algVal (Space.Data.FieldList.closeLayerHom (fun sort => [R].getD sort .unit) list
          ⟨ctor, field, fun index =>
            Space.Data.fold (.cons list .nil) [R] ((ctors.get ctor).get index) (kids index, algVal)⟩) = _
        congr 1; congr 1
        refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext fun index => ?_)))
        have foldToZero : ∀ (s : Nat) (h : s = 0)
            (c : (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier),
            Space.Data.fold (.cons list .nil) [R] s (c, algVal) =
              ofSortZero (F := fun s => (Space.Types.space ([R].getD s .unit)).Carrier) h
                (Space.Data.fold (.cons list .nil) [R] 0
                  (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier) h c,
                    algVal)) := fun _ h _ => by cases h; rfl
        exact foldToZero _ (kidsAllZero_get (ctors.get ctor) (ctorsAllZero_get hz ctor) index) (kids index)

@[expose] def mkRootEnv (k : ReturnKind) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors) (hz : ctorsAllZero ctors = true)
    (argTy resTy : Ty) :
    Env ctors list (k.resTy argTy resTy)
      (Ty.sumOf (list.parts (fun sort => [k.resTy argTy resTy].getD sort .unit)) :: context)
      (argTy :: Ty.product (.data [ctors] (.cons list .nil) 0) argTy ::
        again (Ty.product (.data [ctors] (.cons list .nil) 0) argTy) resTy :: context) :=
  Env.cons
    (deconstructLayer list hz (.unroll (.projectFirst (.var (.tail .head))) ⟨rfl⟩))
    ⟨fun boundVar => .plain (.var (.tail (.tail (.tail boundVar))))⟩

theorem mkRootEnv_safe (k : ReturnKind) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors) (hz : ctorsAllZero ctors = true)
    (argTy resTy : Ty) :
    EnvSafe (mkRootEnv (context := context) k list hz argTy resTy) :=
  EnvSafe.cons
    (deconstructLayer_safe list hz (.unroll (.projectFirst (.var (.tail .head))) ⟨rfl⟩)
      (Safe.unroll (Safe.projectFirst (Safe.var (.tail .head)))))
    (fun boundVar => Safe.var (.tail (.tail (.tail boundVar))))

/-- Rewrite an applied single-sort fold of kind `k` directly into an
explicit-stack `Code.stateLoop` (or promoted `.sfin` `fix` fallback). -/
@[expose] def compileRoot? (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {argTy resTy : Ty}
    (algebraBody : Val (Ty.sumOf (list.parts (fun sort => [k.resTy argTy resTy].getD sort .unit)) :: context)
      (k.resTy argTy resTy))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy) : Option (Code context .prob resTy) :=
  if hz : ctorsAllZero ctors = true then
    let state := Ty.product (.data [ctors] (.cons list .nil) 0) argTy
    (compileAppliedVal k (k.mkAccept accept) (mkRootEnv k list hz argTy resTy)
      (.tail (.tail .head)) algebraBody (.var .head)).bind fun inner =>
      let step : Code (state :: again state resTy :: context) .sfin resTy :=
        .bind (left := .prob) (right := .sfin) (.ret (.projectSecond (.var .head))) inner
      finalizeFixLoop accept (.pair tree arg) step
  else none

theorem compileRoot?_lawRefines (k : ReturnKind) (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {argTy resTy : Ty}
    (algebraBody : Val (Ty.sumOf (list.parts (fun sort => [k.resTy argTy resTy].getD sort .unit)) :: context)
      (k.resTy argTy resTy))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy)
    {out : Code context .prob resTy}
    (found : compileRoot? k accept list algebraBody tree arg = some out) :
    Rewrite.LawRefines
      (k.rootCode (.app (.fold (children := [ctors]) (fields := .cons list .nil)
        (results := [k.resTy argTy resTy]) (sort := 0) (.lam algebraBody) tree ⟨rfl⟩) arg))
      out := by
  unfold compileRoot? at found
  split at found
  next hz =>
    let state := Ty.product (.data [ctors] (.cons list .nil) 0) argTy
    dsimp only at found
    obtain ⟨inner, hComp, hFinal⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨algBodySafe, innerSafe, bodyEq⟩ :=
      compileAppliedVal_sound k (k.mkAccept accept) (mkRootEnv_safe k list hz argTy resTy)
        (.tail (.tail .head)) algebraBody (Safe.var .head) hComp
    let step : Code (state :: again state resTy :: context) .sfin resTy :=
      .bind (left := .prob) (right := .sfin) (.ret (.projectSecond (.var .head))) inner
    have stepSafe : Safe step Measure.Set.univ :=
      Safe.bind (Safe.ret (Safe.projectSecond (Safe.var .head))) innerSafe
    obtain ⟨readable, loopRefines⟩ := finalizeFixLoop_lawRefines accept (.pair tree arg) step hFinal
    have fixRefines : Rewrite.LawRefines
        (k.rootCode (.app (.fold (children := [ctors]) (fields := .cons list .nil)
          (results := [k.resTy argTy resTy]) (sort := 0) (.lam algebraBody) tree ⟨rfl⟩) arg))
        (.promote (.fix (.pair tree arg) step)) := by
          intro region safe
          have appSafe := k.rootCode_child_safe safe
          have treeSafe : Safe tree region := appSafe.app_function.fold_tree
          have argSafe : Safe arg region := appSafe.app_argument
          have algSafe : Safe (Phrase.lam algebraBody) Measure.Set.univ := Safe.lam algBodySafe
          let evalTree : region.space.Carrier →
              (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
              (Space.Types.space argTy).Carrier →
              (Space.Monad.laws .prob (Space.Types.space resTy)).Carrier :=
            fun point c a =>
              let f : (Space.Types.space (k.resTy argTy resTy)).Carrier :=
                Space.Data.fold (.cons list .nil) [k.resTy argTy resTy] 0
                  (c, Safe.Meaning.meaning (.lam algebraBody) algSafe point.val)
              k.probMeaning (f a)
          obtain ⟨outSafe, outEq⟩ := promoteFix_eq_of_oneStep list treeSafe argSafe step readable
            stepSafe evalTree fun point t a handle hHandle => by
              let algVal := Safe.Meaning.meaning (.lam algebraBody) algSafe point.val
              let foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
                  (Space.Types.space (k.resTy argTy resTy)).Carrier :=
                fun c => Space.Data.fold (.cons list .nil) [k.resTy argTy resTy] 0 (c, algVal)
              obtain ⟨hRank, hUnfold⟩ := root_unroll_layer list hz algVal t
              let opened := Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list
                (Space.Data.unroll (.cons list .nil) 0 t)
              let foldedLayer := Space.Data.FieldList.closeLayerHom
                (fun sort => [k.resTy argTy resTy].getD sort .unit) list
                ⟨opened.1, opened.2.1, fun index =>
                  let hZero := kidsAllZero_get (ctors.get opened.1) (ctorsAllZero_get hz opened.1) index
                  ofSortZero (F := fun s => (Space.Types.space ([k.resTy argTy resTy].getD s .unit)).Carrier) hZero
                    (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
                      hZero (opened.2.2 index)))⟩
              have rootRel : EnvRel foldFn t (mkRootEnv k list hz argTy resTy)
                  (mkRootEnv_safe k list hz argTy resTy)
                  (foldedLayer, point.val) (a, ((t, a), (handle, point.val))) := by
                refine EnvRel.cons
                  (bSafe := deconstructLayer_safe list hz (.unroll (.projectFirst (.var (.tail .head))) ⟨rfl⟩)
                    (Safe.unroll (Safe.projectFirst (Safe.var (.tail .head)))))
                  (envSafe := fun boundVar => Safe.var (.tail (.tail (.tail boundVar))))
                  ?_ (fun boundVar => by dsimp only [BindingRel]; rw [Safe.Values.var_apply]; rfl)
                have hUnrollEq : Safe.Meaning.meaning
                    (.unroll (.projectFirst (.var (.tail .head) :
                      Val (argTy :: state :: again state resTy :: context) _)) ⟨rfl⟩)
                    (Safe.unroll (Safe.projectFirst (Safe.var (.tail .head))))
                    (a, ((t, a), (handle, point.val))) =
                    Space.Data.unroll (.cons list .nil) 0 t := by
                  refine (Safe.Meaning.meaning_apply _ (Safe.unroll (Safe.projectFirst (Safe.var (.tail .head)))) _).trans ?_
                  refine (Safe.unrollOn_apply _ (Safe.unroll (Safe.projectFirst (Safe.var (.tail .head))))
                    (Safe.projectFirst (Safe.var (.tail .head)))
                    (Region.everywhere (argTy :: state :: again state resTy :: context)
                      (a, ((t, a), (handle, point.val))))).trans ?_
                  refine congrArg (Space.Data.unroll (.cons list .nil) 0).apply ?_
                  refine (Safe.Meaning.meaning_apply _ (Safe.projectFirst (Safe.var (.tail .head))) _).symm.trans ?_
                  rw [Safe.Rules.projectFirst_apply _ _ (Safe.var (.tail .head)), Safe.Values.var_apply]; rfl
                let P : (Space.Types.space (Ty.sumOf (list.parts (.data [ctors] (.cons list .nil))))).Carrier → Prop :=
                  fun v =>
                    let op := (Space.Data.FieldList.openLayerHom (.data [ctors] (.cons list .nil)) list).apply v
                    (∀ index : Fin (ctors.get op.1).length,
                      Probability.Tree.rank
                        (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
                          (kidsAllZero_get _ (ctorsAllZero_get hz op.1) index) (op.2.2 index)) <
                        Probability.Tree.rank t) ∧
                    foldedLayer = (Space.Data.FieldList.closeLayerHom
                      (fun sort => [k.resTy argTy resTy].getD sort .unit) list).apply
                      ⟨op.1, op.2.1, fun index =>
                        let hZero := kidsAllZero_get _ (ctorsAllZero_get hz op.1) index
                        ofSortZero (F := fun s => (Space.Types.space ([k.resTy argTy resTy].getD s .unit)).Carrier) hZero
                          (foldFn (toSortZero (F := fun s => (Space.Types.space (.data [ctors] (.cons list .nil) s)).Carrier)
                            hZero (op.2.2 index)))⟩
                exact deconstructLayer_rel (target := argTy :: state :: again state resTy :: context)
                  foldFn t (a, ((t, a), (handle, point.val))) list hz
                  (.unroll (.projectFirst (.var (.tail .head))) ⟨rfl⟩)
                  (Safe.unroll (Safe.projectFirst (Safe.var (.tail .head))))
                  foldedLayer (hUnrollEq.symm ▸ (⟨hRank, rfl⟩ : P _))
              have sndEq : Safe.Meaning.meaning (.projectSecond (.var .head : Val (state :: again state resTy :: context) _))
                  (Safe.projectSecond (Safe.var .head)) ((t, a), (handle, point.val)) = a := by
                rw [Safe.Rules.projectSecond_apply _ _ (Safe.var .head), Safe.Values.var_apply]; rfl
              have stepBindEq : Safe.Meaning.meaning step stepSafe ((t, a), (handle, point.val)) =
                  Safe.Meaning.meaning inner innerSafe (a, ((t, a), (handle, point.val))) := by
                dsimp only [step, stepSafe]
                rw [Safe.Equations.bind_ret_apply _ inner _ (Safe.projectSecond (Safe.var .head)) innerSafe, sndEq]
              have hHandleK : HandleAgrees k (target := argTy :: state :: again state resTy :: context)
                  foldFn t (.tail (.tail .head)) (a, ((t, a), (handle, point.val))) :=
                fun c a' hLt => (hHandle c a' hLt).trans (k.sfinMeaning_eq (foldFn c a')).symm
              have stepEq := bodyEq foldFn t (foldedLayer, point.val) (a, ((t, a), (handle, point.val)))
                rootRel hHandleK
              have varEq : Safe.Meaning.meaning (.var .head : Val (argTy :: state :: again state resTy :: context) _)
                  (Safe.var .head) (a, ((t, a), (handle, point.val))) = a :=
                Safe.Values.var_apply .head (Safe.var .head)
                  ((a, ((t, a), (handle, point.val))) :
                    (Space.Types.environment (argTy :: state :: again state resTy :: context)).Carrier)
              have lamEq : algVal foldedLayer =
                  Safe.Meaning.meaning algebraBody algBodySafe (foldedLayer, point.val) :=
                Safe.Values.lam_apply algebraBody algSafe algBodySafe point.val foldedLayer
              rw [stepBindEq, stepEq, varEq, ← lamEq, ← hUnfold]
              exact k.sfinMeaning_eq (foldFn t a)
          refine ⟨outSafe, Hom.ext fun point => ?_⟩
          rw [outEq point]
          have algOnEq : Safe.meaningOn (.lam algebraBody) region
              appSafe.app_function.fold_algebra point =
              Safe.Meaning.meaning (.lam algebraBody) algSafe point.val :=
            Safe.Meaning.meaningOn_eq_meaning (.lam algebraBody) algSafe _ point
          have hFold := Safe.foldOn_apply (.lam algebraBody) tree
            appSafe.app_function appSafe.app_function.fold_algebra treeSafe point
          have hApp := Safe.appOn_apply _ arg appSafe appSafe.app_function argSafe point
          have hRoot := k.rootCodeOn_apply _ safe appSafe point
          refine Eq.trans ?_ hRoot.symm
          refine congrArg k.probMeaning ?_
          refine Eq.trans ?_ hApp.symm
          exact congrFun (congrArg Hom.apply (congrArg (fun x => Space.Data.fold (.cons list .nil) [k.resTy argTy resTy] 0
            (Safe.meaningOn tree region treeSafe point, x)) algOnEq.symm |>.trans hFold.symm)) _
    exact fixRefines.trans loopRefines
  next => cases found

/-- Rewrite an applied thunk-returning single-sort fold directly into an
explicit-stack `Code.stateLoop` (or promoted `.sfin` `fix` fallback). -/
@[expose] def compileRootA? (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {argTy resTy : Ty}
    (algebraBody : Val (Ty.sumOf (list.parts (fun sort => [ThunkRes argTy resTy].getD sort .unit)) :: context)
      (ThunkRes argTy resTy))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy) : Option (Code context .prob resTy) :=
  compileRoot? .thunk accept list algebraBody tree arg

/-- Rewrite a returned applied pure single-sort fold directly into an
explicit-stack `Code.stateLoop` (or promoted `.sfin` `fix` fallback). -/
@[expose] def compileRootB? (accept : Safe.Accept) {context : Ctx}
    {ctors : List (List Nat)} (list : FieldList ctors)
    {argTy resTy : Ty}
    (algebraBody : Val (Ty.sumOf (list.parts (fun sort => [PureRes argTy resTy].getD sort .unit)) :: context)
      (PureRes argTy resTy))
    (tree : Val context (.data [ctors] (.cons list .nil) 0))
    (arg : Val context argTy) : Option (Code context .prob resTy) :=
  compileRoot? .pure accept list algebraBody tree arg

end UnifiedApplied

end RePPL.Ch.Cps.AppliedFold
