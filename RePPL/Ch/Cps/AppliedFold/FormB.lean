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

section FormB

variable {ctors : List (List Nat)} {list : FieldList ctors} {argTy resTy : Ty}

@[expose] def compilePureValBStep
    (rec : {source target : Ctx} → Env ctors list (PureRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {ty : Ty} → Val source ty → Option (Code target .sfin ty))
    {source target : Ctx}
    (env : Env ctors list (PureRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {ty : Ty} (val : Val source ty) : Option (Code target .sfin ty) :=
  match evalPlainVal env val with
  | some val' => some (.lift (.ret val'))
  | none =>
      match val with
      | .app fn arg =>
          match asLam? fn with
          | some ⟨body, _⟩ =>
              match evalBinding env arg with
              | some binding =>
                  compileLetBind binding
                    (rec env.consPlain (.tail againVar) body)
                    (rec (Env.cons binding env) againVar body)
              | none =>
                  match rec env againVar arg, rec env.consPlain (.tail againVar) body with
                  | some rhsCode, some bodyCode =>
                      some (.bind (left := .sfin) (right := .sfin) rhsCode bodyCode)
                  | _, _ => none
          | none =>
              match evalBinding env fn with
              | some (.child childTree) =>
                  match evalPlainVal env arg with
                  | some arg' => some (callAgain againVar childTree arg')
                  | none =>
                      (rec env againVar arg).map fun argCode =>
                        .bind (left := .sfin) (right := .sfin) argCode
                          (callAgain (.tail againVar) (childTree.weaken _) (.var .head))
              | _ =>
                  liftBinary (rec env againVar fn)
                    (rec (env.weaken _) (.tail againVar) arg)
                    (.app (.var (.tail .head)) (.var .head))
      | .ite cond left right =>
          match evalPlainVal env cond with
          | some c' =>
              compileLazyIte (some c')
                (rec (env.weaken .unit) (.tail againVar) left)
                (rec (env.weaken .unit) (.tail againVar) right)
          | none =>
              match rec env againVar cond,
                  rec ((env.weaken .bool).weaken .unit) (.tail (.tail againVar)) left,
                  rec ((env.weaken .bool).weaken .unit) (.tail (.tail againVar)) right with
              | some cCode, some l', some r' =>
                  some (.bind (left := .sfin) (right := .sfin) cCode (lazyBoolCode (.var .head) l' r'))
              | _, _, _ => none
      | .valueSumCases scrutinee left right =>
          match evalBinding env scrutinee with
          | some (.layer field next rest hz runtimeScrut) =>
              match rec (layerLeftEnv field hz env) (.tail againVar) left,
                  rec (layerRightEnv next rest hz env) (.tail againVar) right with
              | some l', some r' => some (.sumCases runtimeScrut l' r')
              | _, _ => none
          | some b =>
              match b.toPlain?,
                  rec env.consPlain (.tail againVar) left,
                  rec env.consPlain (.tail againVar) right with
              | some s', some l', some r' => some (.sumCases s' l' r')
              | _, _, _ => none
          | none =>
              match rec env againVar scrutinee,
                  rec (env.weaken _).consPlain (.tail (.tail againVar)) left,
                  rec (env.weaken _).consPlain (.tail (.tail againVar)) right with
              | some sCode, some l', some r' =>
                  some (.bind (left := .sfin) (right := .sfin) sCode (.sumCases (.var .head) l' r'))
              | _, _, _ => none
      | .pair first second =>
          liftBinary (rec env againVar first)
            (rec (env.weaken _) (.tail againVar) second)
            (.pair (.var (.tail .head)) (.var .head))
      | .projectFirst child =>
          liftUnary (rec env againVar child) (.projectFirst (.var .head))
      | .projectSecond child =>
          liftUnary (rec env againVar child) (.projectSecond (.var .head))
      | .inl child =>
          liftUnary (rec env againVar child) (.inl (.var .head))
      | .inr child =>
          liftUnary (rec env againVar child) (.inr (.var .head))
      | .unary op operand =>
          liftUnary (rec env againVar operand) (.unary op (.var .head))
      | .binary op left right =>
          liftBinary (rec env againVar left)
            (rec (env.weaken _) (.tail againVar) right)
            (.binary op (.var (.tail .head)) (.var .head))
      | .atomEq left right =>
          liftBinary (rec env againVar left)
            (rec (env.weaken _) (.tail againVar) right)
            (.atomEq (.var (.tail .head)) (.var .head))
      | .indexEq left right =>
          liftBinary (rec env againVar left)
            (rec (env.weaken _) (.tail againVar) right)
            (.indexEq (.var (.tail .head)) (.var .head))
      | .indexArith op left right =>
          liftBinary (rec env againVar left)
            (rec (env.weaken _) (.tail againVar) right)
            (.indexArith op (.var (.tail .head)) (.var .head))
      | .reduce op numeric tensor =>
          liftUnary (rec env againVar tensor) (.reduce op numeric (.var .head))
      | .tensorIndex tensor index =>
          liftBinary (rec env againVar tensor)
            (rec (env.weaken _) (.tail againVar) index)
            (.tensorIndex (.var (.tail .head)) (.var .head))
      | Phrase.dotGeneral spec numeric valid lhs rhs =>
          liftBinary (rec env againVar lhs)
            (rec (env.weaken _) (.tail againVar) rhs)
            (Phrase.dotGeneral spec numeric valid (.var (.tail .head)) (.var .head))
      | .roll child =>
          liftUnary (rec env againVar child) (.roll (.var .head))
      | .unroll child h =>
          liftUnary (rec env againVar child) (.unroll (.var .head) h)
      | _ => none

@[expose] def compilePureValBAt : Nat →
    {source target : Ctx} → Env ctors list (PureRes argTy resTy) source target →
    Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
    {ty : Ty} → Val source ty → Option (Code target .sfin ty)
  | 0, _, _, _, _, _, _ => none
  | n + 1, _, _, env, againVar, _, val => compilePureValBStep (compilePureValBAt n) env againVar val

/-- Compile a pure `Val` expression inside a pure applied fold arm into
`.sfin`-graded `Code`, emitting direct `fix` calls for child applications and
lazy `Code.sumCases` for `Val.ite`. -/
@[expose] def compilePureValB
    {source target : Ctx}
    (env : Env ctors list (PureRes argTy resTy) source target)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {ty : Ty} (val : Val source ty) : Option (Code target .sfin ty) :=
  compilePureValBAt val.size env againVar val

/-- Soundness invariant for `FormB` recursive handle `againVar`: on every
strictly smaller tree `c`, the handle returns the Dirac `SFinite.pure` law of
`foldFn c a'`. -/
@[expose] def HandleAgreesB {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space (PureRes argTy resTy)).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (targetEnv : (Space.Types.environment target).Carrier) : Prop :=
  HandleAgrees .pure foldFn curTree againVar targetEnv

theorem HandleAgreesB.weaken {target : Ctx} {extra : Ty}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space (PureRes argTy resTy)).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {targetEnv : (Space.Types.environment target).Carrier}
    (h : HandleAgreesB foldFn curTree againVar targetEnv)
    (extraVal : (Space.Types.space extra).Carrier) :
    HandleAgreesB foldFn curTree (.tail againVar) (extraVal, targetEnv) :=
  HandleAgrees.weaken h extraVal

private theorem liftUnary_sound {source target : Ctx}
    {env : Env ctors list (PureRes argTy resTy) source target} (envSafe : EnvSafe env)
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {a b : Ty} {child : Val source a} {srcVal : Val source b}
    {op : Val (a :: target) b} (opSafe : Safe op Measure.Set.univ)
    {cOpt : Option (Code target .sfin a)} {out : Code target .sfin b}
    (found : liftUnary cOpt op = some out)
    (hChild : ∀ cCode, cOpt = some cCode →
      ∃ (cSafe : Safe child Measure.Set.univ) (cCodeSafe : Safe cCode Measure.Set.univ),
        ∀ foldFn curTree sEnv tEnv,
          EnvRel foldFn curTree env envSafe sEnv tEnv →
          HandleAgreesB foldFn curTree againVar tEnv →
          Safe.Meaning.meaning cCode cCodeSafe tEnv =
            SFinite.pure (Space.Types.space a) (Safe.Meaning.meaning child cSafe sEnv))
    (hSrc : ∀ (cSafe : Safe child Measure.Set.univ),
      ∃ (vSafe : Safe srcVal Measure.Set.univ),
        ∀ sEnv tEnv,
          Safe.Meaning.meaning op opSafe (Safe.Meaning.meaning child cSafe sEnv, tEnv) =
            Safe.Meaning.meaning srcVal vSafe sEnv) :
    ∃ (vSafe : Safe srcVal Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ foldFn curTree sEnv tEnv,
        EnvRel foldFn curTree env envSafe sEnv tEnv →
        HandleAgreesB foldFn curTree againVar tEnv →
        Safe.Meaning.meaning out outSafe tEnv =
          SFinite.pure (Space.Types.space b) (Safe.Meaning.meaning srcVal vSafe sEnv) := by
  simp only [liftUnary, Option.map_eq_some_iff] at found
  obtain ⟨cCode, hc, rfl⟩ := found
  obtain ⟨cSafe, cCodeSafe, cEq⟩ := hChild cCode hc
  obtain ⟨vSafe, vEq⟩ := hSrc cSafe
  exact ⟨vSafe, Safe.bind cCodeSafe (Safe.lift (Safe.ret opSafe)),
    fun foldFn curTree sEnv tEnv eRel hAgain =>
      pureUnary_sound cCodeSafe opSafe tEnv _ _
        (cEq foldFn curTree sEnv tEnv eRel hAgain) (vEq sEnv tEnv)⟩

private theorem liftBinary_sound {source target : Ctx}
    {env : Env ctors list (PureRes argTy resTy) source target} (envSafe : EnvSafe env)
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {a b c : Ty} {left : Val source a} {right : Val source b} {srcVal : Val source c}
    {op : Val (b :: a :: target) c} (opSafe : Safe op Measure.Set.univ)
    {lOpt : Option (Code target .sfin a)} {rOpt : Option (Code (a :: target) .sfin b)}
    {out : Code target .sfin c}
    (found : liftBinary lOpt rOpt op = some out)
    (hLeft : ∀ lCode, lOpt = some lCode →
      ∃ (lSafe : Safe left Measure.Set.univ) (lCodeSafe : Safe lCode Measure.Set.univ),
        ∀ foldFn curTree sEnv tEnv,
          EnvRel foldFn curTree env envSafe sEnv tEnv →
          HandleAgreesB foldFn curTree againVar tEnv →
          Safe.Meaning.meaning lCode lCodeSafe tEnv =
            SFinite.pure (Space.Types.space a) (Safe.Meaning.meaning left lSafe sEnv))
    (hRight : ∀ rCode, rOpt = some rCode →
      ∃ (rSafe : Safe right Measure.Set.univ) (rCodeSafe : Safe rCode Measure.Set.univ),
        ∀ foldFn curTree sEnv tEnv,
          EnvRel foldFn curTree (env.weaken a) (EnvSafe.weaken a envSafe) sEnv tEnv →
          HandleAgreesB foldFn curTree (.tail againVar) tEnv →
          Safe.Meaning.meaning rCode rCodeSafe tEnv =
            SFinite.pure (Space.Types.space b) (Safe.Meaning.meaning right rSafe sEnv))
    (hSrc : ∀ (lSafe : Safe left Measure.Set.univ) (rSafe : Safe right Measure.Set.univ),
      ∃ (vSafe : Safe srcVal Measure.Set.univ),
        ∀ sEnv tEnv,
          Safe.Meaning.meaning op opSafe
            (Safe.Meaning.meaning right rSafe sEnv, (Safe.Meaning.meaning left lSafe sEnv, tEnv)) =
            Safe.Meaning.meaning srcVal vSafe sEnv) :
    ∃ (vSafe : Safe srcVal Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ foldFn curTree sEnv tEnv,
        EnvRel foldFn curTree env envSafe sEnv tEnv →
        HandleAgreesB foldFn curTree againVar tEnv →
        Safe.Meaning.meaning out outSafe tEnv =
          SFinite.pure (Space.Types.space c) (Safe.Meaning.meaning srcVal vSafe sEnv) := by
  unfold liftBinary at found
  cases hl : lOpt with
  | none => rw [hl] at found; cases found
  | some lCode =>
      rw [hl] at found
      cases hr : rOpt with
      | none => rw [hr] at found; cases found
      | some rCode =>
          rw [hr] at found; cases found
          obtain ⟨lSafe, lCodeSafe, lEq⟩ := hLeft lCode hl
          obtain ⟨rSafe, rCodeSafe, rEq⟩ := hRight rCode hr
          obtain ⟨vSafe, vEq⟩ := hSrc lSafe rSafe
          exact ⟨vSafe, Safe.bind lCodeSafe (Safe.bind rCodeSafe (Safe.lift (Safe.ret opSafe))),
            fun foldFn curTree sEnv tEnv eRel hAgain =>
              pureBinary_sound lCodeSafe rCodeSafe opSafe tEnv _ _ _
                (lEq foldFn curTree sEnv tEnv eRel hAgain)
                (rEq foldFn curTree sEnv _ (EnvRel.weaken (envSafe := envSafe) a eRel _) (hAgain.weaken _))
                (vEq sEnv tEnv)⟩

private theorem compilePureValBStep_sound
    {rec : {source target : Ctx} → Env ctors list (PureRes argTy resTy) source target →
      Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy) →
      {ty : Ty} → Val source ty → Option (Code target .sfin ty)}
    (ih : ∀ {source target : Ctx} {env : Env ctors list (PureRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {ty : Ty} (val : Val source ty) {out : Code target .sfin ty},
      rec env againVar val = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (PureRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesB foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv))
    {source target : Ctx} {env : Env ctors list (PureRes argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {ty : Ty} (val : Val source ty) {out : Code target .sfin ty}
    (found : compilePureValBStep rec env againVar val = some out) :
    ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (PureRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgreesB foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv) := by
  unfold compilePureValBStep at found
  cases hPlain : evalPlainVal env val with
  | some val' =>
      rw [hPlain] at found; cases found
      obtain ⟨vSafe, v'Safe, vEq⟩ := evalPlainVal_sound envSafe val hPlain
      refine ⟨vSafe, Safe.lift (Safe.ret v'Safe), fun foldFn curTree sEnv tEnv eRel _ => ?_⟩
      rw [lift_ret_apply v'Safe tEnv, vEq foldFn curTree sEnv tEnv eRel]
  | none =>
      rw [hPlain] at found; clear hPlain; dsimp only at found
      cases val with
      | app fn arg =>
          simp only at found
          cases hLam : asLam? fn with
          | some p =>
              rw [hLam] at found
              rcases p with ⟨body, _⟩
              obtain rfl := asLam?_eq_some hLam
              dsimp only at found
              cases hRhs : evalBinding env arg with
              | some binding =>
                  rw [hRhs] at found; dsimp only at found
                  obtain ⟨rhsSafe, bSafe, bRel⟩ := evalBinding_sound envSafe arg hRhs
                  obtain ⟨bodySafe, outSafe, bodyEq⟩ :=
                    compileLetBind_sound (k := .pure) envSafe bSafe
                      (rhsVal := fun sEnv => Safe.Meaning.meaning arg rhsSafe sEnv) bRel found
                      (BodySafe := Safe body Measure.Set.univ)
                      (bodyMeaning := fun bs sEnv _ =>
                        SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning body bs sEnv))
                      (fun body' hB =>
                        let ⟨bs, b's, eq⟩ := ih (EnvSafe.consPlain envSafe) (.tail againVar) body hB
                        ⟨bs, b's, fun foldFn curTree sEnv tEnv x hRel hAg => eq foldFn curTree (x, sEnv) (x, tEnv) hRel hAg⟩)
                      (fun hS => ih (EnvSafe.cons bSafe envSafe) againVar body hS)
                  refine ⟨Safe.app (Safe.lam bodySafe) rhsSafe, outSafe,
                    fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                  rw [Safe.Values.app_apply _ _ _ (Safe.lam bodySafe) rhsSafe sEnv,
                    Safe.Values.lam_apply _ _ bodySafe sEnv]
                  exact bodyEq foldFn curTree sEnv tEnv eRel hAgain
              | none =>
                  rw [hRhs] at found
                  cases hRhsCode : rec env againVar arg with
                  | none => rw [hRhsCode] at found; cases found
                  | some rhsCode =>
                      rw [hRhsCode] at found
                      cases hBodyCode : rec env.consPlain (.tail againVar) body with
                      | none => rw [hBodyCode] at found; cases found
                      | some bodyCode =>
                          rw [hBodyCode] at found; cases found
                          obtain ⟨rhsSafe, rhsCodeSafe, rhsEq⟩ := ih envSafe againVar arg hRhsCode
                          obtain ⟨bodySafe, bodyCodeSafe, bodyEq⟩ :=
                            ih (EnvSafe.consPlain envSafe) (.tail againVar) body hBodyCode
                          refine ⟨Safe.app (Safe.lam bodySafe) rhsSafe, Safe.bind rhsCodeSafe bodyCodeSafe,
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          rw [bind_sfin_pure_apply rhsCodeSafe bodyCodeSafe tEnv _
                              (rhsEq foldFn curTree sEnv tEnv eRel hAgain),
                            Safe.Values.app_apply _ _ _ (Safe.lam bodySafe) rhsSafe sEnv,
                            Safe.Values.lam_apply _ _ bodySafe sEnv]
                          exact bodyEq foldFn curTree _ _ (EnvRel.consPlain (envSafe := envSafe) eRel _) (hAgain.weaken _)
          | none =>
              rw [hLam] at found; dsimp only at found
              have fallbackApp :
                  liftBinary (rec env againVar fn)
                    (rec (env.weaken _) (.tail againVar) arg)
                    (.app (.var (.tail .head)) (.var .head)) = some out →
                  ∃ (valSafe : Safe (.app fn arg) Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
                    ∀ foldFn curTree sEnv tEnv,
                      EnvRel foldFn curTree env envSafe sEnv tEnv → HandleAgreesB foldFn curTree againVar tEnv →
                      Safe.Meaning.meaning out outSafe tEnv =
                        SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning (.app fn arg) valSafe sEnv) :=
                fun hFb => liftBinary_sound envSafe (Safe.app (Safe.var (.tail .head)) (Safe.var .head)) hFb
                  (fun _ hc => ih envSafe againVar fn hc)
                  (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) arg hc)
                  (fun fnSafe argSafe => ⟨Safe.app fnSafe argSafe, fun sEnv tEnv => by
                    rw [Safe.Values.app_apply _ _ _ (Safe.var _) (Safe.var _),
                      Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                      Safe.Values.app_apply _ _ _ fnSafe argSafe sEnv]; rfl⟩)
              cases hFn : evalBinding env fn with
              | some fb =>
                  rw [hFn] at found
                  cases fb with
                  | child childTree =>
                      simp only at found
                      obtain ⟨fnSafe, fbSafe, fnRel⟩ := evalBinding_sound envSafe fn hFn
                      cases hArgP : evalPlainVal env arg with
                      | some arg' =>
                          rw [hArgP] at found; cases found
                          obtain ⟨argSafe, arg'Safe, argEq⟩ := evalPlainVal_sound envSafe arg hArgP
                          refine ⟨Safe.app fnSafe argSafe, callAgain_safe againVar fbSafe arg'Safe,
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          obtain ⟨hLt, hFoldEq⟩ := fnRel foldFn curTree sEnv tEnv eRel
                          rw [Safe.Values.app_apply _ _ _ fnSafe argSafe sEnv,
                            ← argEq foldFn curTree sEnv tEnv eRel, ← hFoldEq]
                          exact callAgain_apply againVar fbSafe arg'Safe tEnv _ (hAgain _ _ hLt)
                      | none =>
                          rw [hArgP] at found
                          obtain ⟨argCode, hArgC, rfl⟩ := Option.map_eq_some_iff.mp found
                          obtain ⟨argSafe, argCodeSafe, argEq⟩ := ih envSafe againVar arg hArgC
                          have treeWeakSafe : Safe (childTree.weaken argTy) Measure.Set.univ :=
                            Safe.rename childTree (Renaming.weaken argTy) fbSafe
                          have callSafe := callAgain_safe (.tail againVar) treeWeakSafe (Safe.var .head)
                          refine ⟨Safe.app fnSafe argSafe, Safe.bind argCodeSafe callSafe,
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          obtain ⟨hLt, hFoldEq⟩ := fnRel foldFn curTree sEnv tEnv eRel
                          rw [bind_sfin_pure_apply argCodeSafe callSafe tEnv _
                              (argEq foldFn curTree sEnv tEnv eRel hAgain),
                            Safe.Values.app_apply _ _ _ fnSafe argSafe sEnv, ← hFoldEq]
                          refine callAgain_apply (.tail againVar) treeWeakSafe (Safe.var .head) _ _ ?_
                          rw [Safe.Meaning.weaken childTree fbSafe treeWeakSafe, Safe.Values.var_apply .head]
                          exact hAgain _ _ hLt
                  | plain _ => exact fallbackApp found
              | none => rw [hFn] at found; exact fallbackApp found
      | ite cond left right =>
          simp only at found
          cases hc : evalPlainVal env cond with
          | some c' =>
              rw [hc] at found
              have hIte : compileLazyIte (evalPlainVal env cond)
                  (rec (env.weaken .unit) (.tail againVar) left)
                  (rec (env.weaken .unit) (.tail againVar) right) = some out := by
                rw [hc]; exact found
              exact compileLazyIte_sound (k := .pure) envSafe hIte
                (fun _ v => SFinite.pure (Space.Types.space ty) v)
                (fun _ hl =>
                  let ⟨ls, l's, eq⟩ := ih (EnvSafe.weaken .unit envSafe) (.tail againVar) left hl
                  ⟨ls, l's, fun foldFn curTree sEnv tEnv hRel hAg => eq foldFn curTree sEnv ((), tEnv) hRel hAg⟩)
                (fun _ hr =>
                  let ⟨rs, r's, eq⟩ := ih (EnvSafe.weaken .unit envSafe) (.tail againVar) right hr
                  ⟨rs, r's, fun foldFn curTree sEnv tEnv hRel hAg => eq foldFn curTree sEnv ((), tEnv) hRel hAg⟩)
          | none =>
              rw [hc] at found
              cases hcc : rec env againVar cond with
              | none => rw [hcc] at found; cases found
              | some cCode =>
                  rw [hcc] at found
                  cases hl : rec ((env.weaken .bool).weaken .unit) (.tail (.tail againVar)) left with
                  | none => rw [hl] at found; cases found
                  | some l' =>
                      rw [hl] at found
                      cases hr : rec ((env.weaken .bool).weaken .unit) (.tail (.tail againVar)) right with
                      | none => rw [hr] at found; cases found
                      | some r' =>
                          rw [hr] at found; cases found
                          obtain ⟨cSafe, cCodeSafe, cEq⟩ := ih envSafe againVar cond hcc
                          obtain ⟨lSafe, l'Safe, lEq⟩ :=
                            ih (EnvSafe.weaken .unit (EnvSafe.weaken .bool envSafe))
                              (.tail (.tail againVar)) left hl
                          obtain ⟨rSafe, r'Safe, rEq⟩ :=
                            ih (EnvSafe.weaken .unit (EnvSafe.weaken .bool envSafe))
                              (.tail (.tail againVar)) right hr
                          have brSafe := lazyBoolCode_safe (Safe.var .head) l'Safe r'Safe
                          refine ⟨Safe.ite cSafe lSafe rSafe, Safe.bind cCodeSafe brSafe,
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          rw [bind_sfin_pure_apply cCodeSafe brSafe tEnv _ (cEq foldFn curTree sEnv tEnv eRel hAgain),
                            lazyBoolCode_apply (Safe.var .head) l'Safe r'Safe _, Safe.Values.var_apply,
                            Safe.Values.ite_apply cond left right _ cSafe lSafe rSafe sEnv]
                          cases Safe.Meaning.meaning cond cSafe sEnv with
                          | true =>
                              exact lEq foldFn curTree sEnv ((), (true, tEnv))
                                (EnvRel.weaken (envSafe := EnvSafe.weaken .bool envSafe) .unit
                                  (EnvRel.weaken (envSafe := envSafe) .bool eRel true) ())
                                ((hAgain.weaken (extra := .bool) true).weaken (extra := .unit) ())
                          | false =>
                              exact rEq foldFn curTree sEnv ((), (false, tEnv))
                                (EnvRel.weaken (envSafe := EnvSafe.weaken .bool envSafe) .unit
                                  (EnvRel.weaken (envSafe := envSafe) .bool eRel false) ())
                                ((hAgain.weaken (extra := .bool) false).weaken (extra := .unit) ())
      | @valueSumCases _ leftT rightT _ scrutinee left right =>
          simp only at found
          cases hScrut : evalBinding env scrutinee with
          | some b =>
              rw [hScrut] at found
              obtain ⟨sSafe, bSafe, bRel⟩ := evalBinding_sound envSafe scrutinee hScrut
              cases b with
              | layer field next rest hz runtimeScrut =>
                  simp only at found
                  cases hl : rec (layerLeftEnv field hz env) (.tail againVar) left with
                  | none => rw [hl] at found; cases found
                  | some l' =>
                      rw [hl] at found
                      cases hr : rec (layerRightEnv next rest hz env) (.tail againVar) right with
                      | none => rw [hr] at found; cases found
                      | some r' =>
                          rw [hr] at found; cases found
                          obtain ⟨lSafe, l'Safe, lEq⟩ :=
                            ih (layerLeftEnv_safe field hz envSafe) (.tail againVar) left hl
                          obtain ⟨rSafe', r''Safe, rEq⟩ :=
                            ih (layerRightEnv_safe next rest hz envSafe) (.tail againVar) right hr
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
                            (SFinite.pure (Space.Types.space ty))
                            (bRel foldFn curTree sEnv tEnv eRel)
                            (fun partVal srcPart hRel => lEq foldFn curTree _ _ hRel (hAgain.weaken partVal))
                            (fun laterVal srcLater hRel => rEq foldFn curTree _ _ hRel (hAgain.weaken laterVal))
              | plain s' =>
                  dsimp only [Binding.toPlain?] at found
                  cases hl : rec env.consPlain (.tail againVar) left with
                  | none => rw [hl] at found; cases found
                  | some l' =>
                      rw [hl] at found
                      cases hr : rec env.consPlain (.tail againVar) right with
                      | none => rw [hr] at found; cases found
                      | some r' =>
                          rw [hr] at found; cases found
                          obtain ⟨lSafe, l'Safe, lEq⟩ :=
                            ih (EnvSafe.consPlain envSafe) (.tail againVar) left hl
                          obtain ⟨rSafe, r'Safe, rEq⟩ :=
                            ih (EnvSafe.consPlain envSafe) (.tail againVar) right hr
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
                            (SFinite.pure (Space.Types.space ty))
                            (bRel foldFn curTree sEnv tEnv eRel)
                            (fun x hRel => lEq foldFn curTree _ _ hRel (hAgain.weaken x))
                            (fun y hRel => rEq foldFn curTree _ _ hRel (hAgain.weaken y))
          | none =>
              rw [hScrut] at found; dsimp only at found
              cases hsc : rec env againVar scrutinee with
              | none => rw [hsc] at found; cases found
              | some sCode =>
                  rw [hsc] at found
                  cases hl : rec (env.weaken _).consPlain (.tail (.tail againVar)) left with
                  | none => rw [hl] at found; cases found
                  | some l' =>
                      rw [hl] at found
                      cases hr : rec (env.weaken _).consPlain (.tail (.tail againVar)) right with
                      | none => rw [hr] at found; cases found
                      | some r' =>
                          rw [hr] at found; cases found
                          obtain ⟨sSafe, sCodeSafe, sEq⟩ := ih envSafe againVar scrutinee hsc
                          obtain ⟨lSafe, l'Safe, lEq⟩ :=
                            ih (EnvSafe.consPlain (EnvSafe.weaken _ envSafe))
                              (.tail (.tail againVar)) left hl
                          obtain ⟨rSafe, r'Safe, rEq⟩ :=
                            ih (EnvSafe.consPlain (EnvSafe.weaken _ envSafe))
                              (.tail (.tail againVar)) right hr
                          have casesSafe : Safe (.sumCases (.var .head) l' r') Measure.Set.univ :=
                            Safe.sumCases (Safe.var .head)
                              (Safe.safe_restrict l' (fun _ _ => trivial) l'Safe)
                              (Safe.safe_restrict r' (fun _ _ => trivial) r'Safe)
                          refine ⟨Safe.valueSumCases sSafe lSafe rSafe, Safe.bind sCodeSafe casesSafe,
                            fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
                          rw [bind_sfin_pure_apply sCodeSafe casesSafe tEnv _ (sEq foldFn curTree sEnv tEnv eRel hAgain),
                            Safe.Values.valueSumCases_apply scrutinee left right _ sSafe lSafe rSafe sEnv]
                          exact plain_sumCases_meaning (EnvSafe.weaken (.sum leftT rightT) envSafe)
                            (Safe.var .head) l'Safe r'Safe foldFn curTree sEnv
                            (Safe.Meaning.meaning scrutinee sSafe sEnv, tEnv)
                            (EnvRel.weaken (envSafe := envSafe) (.sum leftT rightT) eRel _)
                            (Safe.Meaning.meaning scrutinee sSafe)
                            (Safe.Meaning.meaning left lSafe) (Safe.Meaning.meaning right rSafe)
                            (SFinite.pure (Space.Types.space ty))
                            (Safe.Values.var_apply .head (Safe.var .head) _)
                            (fun x hRel => lEq foldFn curTree _ _ hRel ((hAgain.weaken _).weaken x))
                            (fun y hRel => rEq foldFn curTree _ _ hRel ((hAgain.weaken _).weaken y))
      | pair first second =>
          simp only at found
          exact liftBinary_sound envSafe (Safe.pair (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar first hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) second hc)
            (fun fSafe sSafe => ⟨Safe.pair fSafe sSafe, fun sEnv tEnv => by
              rw [Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Rules.pair_apply first second _ fSafe sSafe sEnv]; rfl⟩)
      | projectFirst child =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.projectFirst (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar child hc)
            (fun cSafe => ⟨Safe.projectFirst cSafe, fun sEnv tEnv => by
              rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply .head,
                Safe.Rules.projectFirst_apply child _ cSafe sEnv]; rfl⟩)
      | projectSecond child =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.projectSecond (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar child hc)
            (fun cSafe => ⟨Safe.projectSecond cSafe, fun sEnv tEnv => by
              rw [Safe.Rules.projectSecond_apply _ _ (Safe.var .head), Safe.Values.var_apply .head,
                Safe.Rules.projectSecond_apply child _ cSafe sEnv]; rfl⟩)
      | inl child =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.inl (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar child hc)
            (fun cSafe => ⟨Safe.inl cSafe, fun sEnv tEnv => by
              rw [Safe.Rules.inl_apply _ _ (Safe.var .head), Safe.Values.var_apply .head,
                Safe.Rules.inl_apply child _ cSafe sEnv]; rfl⟩)
      | inr child =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.inr (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar child hc)
            (fun cSafe => ⟨Safe.inr cSafe, fun sEnv tEnv => by
              rw [Safe.Rules.inr_apply _ _ (Safe.var .head), Safe.Values.var_apply .head,
                Safe.Rules.inr_apply child _ cSafe sEnv]; rfl⟩)
      | unary op operand =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.unary op (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar operand hc)
            (fun cSafe => ⟨Safe.unary op cSafe, fun sEnv tEnv => by
              rw [Safe.Values.unary_apply op _ _ (Safe.var .head), Safe.Values.var_apply .head,
                Safe.Values.unary_apply op operand _ cSafe sEnv]; rfl⟩)
      | binary op left right =>
          simp only at found
          exact liftBinary_sound envSafe (Safe.binary op (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar left hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) right hc)
            (fun lSafe rSafe => ⟨Safe.binary op lSafe rSafe, fun sEnv tEnv => by
              rw [Safe.Values.binary_apply op _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Values.binary_apply op left right _ lSafe rSafe sEnv]; rfl⟩)
      | atomEq left right =>
          simp only at found
          exact liftBinary_sound envSafe (Safe.atomEq (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar left hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) right hc)
            (fun lSafe rSafe => ⟨Safe.atomEq lSafe rSafe, fun sEnv tEnv => by
              rw [Safe.Rules.atomEq_apply _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Rules.atomEq_apply left right _ lSafe rSafe sEnv]; rfl⟩)
      | indexEq left right =>
          simp only at found
          exact liftBinary_sound envSafe (Safe.indexEq (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar left hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) right hc)
            (fun lSafe rSafe => ⟨Safe.indexEq lSafe rSafe, fun sEnv tEnv => by
              rw [Safe.Rules.indexEq_apply _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Rules.indexEq_apply left right _ lSafe rSafe sEnv]; rfl⟩)
      | indexArith op left right =>
          simp only at found
          exact liftBinary_sound envSafe (Safe.indexArith op (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar left hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) right hc)
            (fun lSafe rSafe => ⟨Safe.indexArith op lSafe rSafe, fun sEnv tEnv => by
              rw [Safe.Rules.indexArith_apply op _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Rules.indexArith_apply op left right _ lSafe rSafe sEnv]; rfl⟩)
      | reduce op numeric tensor =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.reduce op numeric (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar tensor hc)
            (fun tSafe => ⟨Safe.reduce op numeric tSafe, fun sEnv tEnv => by
              rw [Safe.Values.reduce_apply op numeric _ _ (Safe.var .head), Safe.Values.var_apply .head,
                Safe.Values.reduce_apply op numeric tensor _ tSafe sEnv]; rfl⟩)
      | tensorIndex tensor index =>
          simp only at found
          exact liftBinary_sound envSafe (Safe.tensorIndex (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar tensor hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) index hc)
            (fun tSafe iSafe => ⟨Safe.tensorIndex tSafe iSafe, fun sEnv tEnv => by
              rw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Rules.tensorIndex_apply tensor index _ tSafe iSafe sEnv]; rfl⟩)
      | dotGeneral spec numeric valid lhs rhs =>
          simp only at found
          exact liftBinary_sound envSafe
            (Safe.dotGeneral spec numeric valid (Safe.var (.tail .head)) (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar lhs hc)
            (fun _ hc => ih (EnvSafe.weaken _ envSafe) (.tail againVar) rhs hc)
            (fun lSafe rSafe => ⟨Safe.dotGeneral spec numeric valid lSafe rSafe, fun sEnv tEnv => by
              rw [Safe.Rules.dotGeneral_apply spec numeric valid _ _ _ (Safe.var _) (Safe.var _),
                Safe.Values.var_apply (.tail .head), Safe.Values.var_apply .head,
                Safe.Rules.dotGeneral_apply spec numeric valid lhs rhs _ lSafe rSafe sEnv]; rfl⟩)
      | roll child =>
          simp only at found
          exact liftUnary_sound envSafe (Safe.roll (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar child hc)
            (fun cSafe => ⟨Safe.roll cSafe, fun sEnv tEnv => by
              refine (Safe.Meaning.meaning_apply _ (Safe.roll (Safe.var .head)) _).trans ?_
              refine (Safe.rollOn_apply _ (Safe.roll (Safe.var .head)) (Safe.var .head)
                ((Region.everywhere _).apply ((Safe.Meaning.meaning child cSafe sEnv), tEnv))).trans ?_
              refine Eq.trans ?_ ((Safe.Meaning.meaning_apply _ (Safe.roll cSafe) sEnv).trans
                (Safe.rollOn_apply child (Safe.roll cSafe) cSafe (Region.everywhere source sEnv))).symm
              exact congrArg _ ((Safe.Meaning.meaning_apply _ (Safe.var .head) _).symm.trans
                ((Safe.Values.var_apply .head (Safe.var .head) _).trans
                  (Safe.Meaning.meaning_apply child cSafe sEnv)))⟩)
      | unroll child eq =>
          obtain ⟨rfl⟩ := eq
          simp only at found
          exact liftUnary_sound envSafe (Safe.unroll (Safe.var .head)) found
            (fun _ hc => ih envSafe againVar child hc)
            (fun cSafe => ⟨Safe.unroll cSafe, fun sEnv tEnv => by
              refine (Safe.Meaning.meaning_apply _ (Safe.unroll (Safe.var .head)) _).trans ?_
              refine (Safe.unrollOn_apply _ (Safe.unroll (Safe.var .head)) (Safe.var .head)
                ((Region.everywhere _).apply ((Safe.Meaning.meaning child cSafe sEnv), tEnv))).trans ?_
              refine Eq.trans ?_ ((Safe.Meaning.meaning_apply _ (Safe.unroll cSafe) sEnv).trans
                (Safe.unrollOn_apply child (Safe.unroll cSafe) cSafe (Region.everywhere source sEnv))).symm
              exact congrArg _ ((Safe.Meaning.meaning_apply _ (Safe.var .head) _).symm.trans
                ((Safe.Values.var_apply .head (Safe.var .head) _).trans
                  (Safe.Meaning.meaning_apply child cSafe sEnv)))⟩)
      | _ => simp only at found; cases found

private theorem compilePureValBAt_sound (n : Nat) :
    ∀ {source target : Ctx} {env : Env ctors list (PureRes argTy resTy) source target}
      (envSafe : EnvSafe env)
      (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
      {ty : Ty} (val : Val source ty) {out : Code target .sfin ty},
      compilePureValBAt n env againVar val = some out →
      ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
        ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
            (Space.Types.space (PureRes argTy resTy)).Carrier)
          (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
          (sourceEnv : (Space.Types.environment source).Carrier)
          (targetEnv : (Space.Types.environment target).Carrier),
          EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
          HandleAgreesB foldFn curTree againVar targetEnv →
          Safe.Meaning.meaning out outSafe targetEnv =
            SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv) := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ found; cases found
  | succ n ih => intro _ _ _ envSafe againVar _ val _ found; exact compilePureValBStep_sound ih envSafe againVar val found

theorem compilePureValB_sound
    {source target : Ctx} {env : Env ctors list (PureRes argTy resTy) source target}
    (envSafe : EnvSafe env)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    {ty : Ty} (val : Val source ty) {out : Code target .sfin ty}
    (found : compilePureValB env againVar val = some out) :
    ∃ (valSafe : Safe val Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
          (Space.Types.space (PureRes argTy resTy)).Carrier)
        (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
        (sourceEnv : (Space.Types.environment source).Carrier)
        (targetEnv : (Space.Types.environment target).Carrier),
        EnvRel foldFn curTree env envSafe sourceEnv targetEnv →
        HandleAgreesB foldFn curTree againVar targetEnv →
        Safe.Meaning.meaning out outSafe targetEnv =
          SFinite.pure (Space.Types.space ty) (Safe.Meaning.meaning val valSafe sourceEnv) :=
  compilePureValBAt_sound val.size envSafe againVar val found

end FormB

end RePPL.Ch.Cps.AppliedFold
