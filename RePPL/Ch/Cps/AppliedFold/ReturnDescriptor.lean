module

public import RePPL.Ch.Cps.AppliedFold.SharedCall
meta import Trust.Claim

public section

set_option autoImplicit false

namespace RePPL.Ch.Cps.AppliedFold

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe
open RePPL.Ch.Cps.Translate (again loop)
open RePPL.Ch.Cps.Compile (compile compile_translates paths mem_paths)

section ReturnDescriptor

/-- Descriptor distinguishing the two supported arrow-returning fold shapes:
effectful thunk-returning (`FormA`) and pure value-returning (`FormB`). -/
inductive ReturnKind where
  | thunk
  | pure
  deriving DecidableEq

@[reducible, expose] def ReturnKind.bodyTy (k : ReturnKind) (resTy : Ty) : Ty :=
  match k with
  | .thunk => .thunk .prob resTy
  | .pure => resTy

abbrev ReturnKind.resTy (k : ReturnKind) (argTy resTy : Ty) : Ty :=
  .arrow argTy (k.bodyTy resTy)

@[reducible, expose] def ReturnKind.Accept : ReturnKind → Type
  | .thunk => Safe.Accept
  | .pure => PUnit

@[expose] def ReturnKind.mkAccept (k : ReturnKind) (accept : Safe.Accept) : k.Accept :=
  match k with
  | .thunk => accept
  | .pure => .unit

@[expose] def ReturnKind.rootCode (k : ReturnKind) {ctx : Ctx} {resTy : Ty}
    (val : Val ctx (k.bodyTy resTy)) : Code ctx .prob resTy :=
  match k with
  | .thunk => .force val
  | .pure => .ret val

theorem ReturnKind.rootCode_safe (k : ReturnKind) {ctx : Ctx} {resTy : Ty}
    {val : Val ctx (k.bodyTy resTy)} {region : Region ctx}
    (h : Safe val region) : Safe (k.rootCode val) region :=
  match k with
  | .thunk => Safe.force h
  | .pure => Safe.ret h

theorem ReturnKind.rootCode_child_safe (k : ReturnKind) {ctx : Ctx} {resTy : Ty}
    {val : Val ctx (k.bodyTy resTy)} {region : Region ctx}
    (h : Safe (k.rootCode val) region) : Safe val region :=
  match k with
  | .thunk => h.force_child
  | .pure => h.ret_value

@[reducible, expose] noncomputable def ReturnKind.probMeaning (k : ReturnKind) {resTy : Ty} :
    (Space.Types.space (k.bodyTy resTy)).Carrier →
    (Space.Monad.laws .prob (Space.Types.space resTy)).Carrier :=
  match k with
  | .thunk => id
  | .pure => Space.Monad.Laws.unit .prob (Space.Types.space resTy)

@[reducible, expose] noncomputable def ReturnKind.sfinMeaning (k : ReturnKind) {resTy : Ty} :
    (Space.Types.space (k.bodyTy resTy)).Carrier →
    (Space.Monad.laws .sfin (Space.Types.space resTy)).Carrier :=
  match k with
  | .thunk => SFinite.ofProbability
  | .pure => SFinite.pure (Space.Types.space resTy)

theorem ReturnKind.sfinMeaning_eq (k : ReturnKind) {resTy : Ty}
    (x : (Space.Types.space (k.bodyTy resTy)).Carrier) :
    k.sfinMeaning x = SFinite.ofProbability (k.probMeaning x) :=
  match k with
  | .thunk => rfl
  | .pure => (Space.Laws.embed_unit .prob x).symm

theorem ReturnKind.rootCodeOn_apply (k : ReturnKind) {ctx : Ctx} {resTy : Ty}
    (val : Val ctx (k.bodyTy resTy)) {region : Region ctx}
    (codeSafe : Safe (k.rootCode val) region) (valSafe : Safe val region)
    (point : region.space.Carrier) :
    Safe.meaningOn (k.rootCode val) region codeSafe point =
      k.probMeaning (Safe.meaningOn val region valSafe point) :=
  match k with
  | .thunk => Safe.forceOn_apply val codeSafe valSafe point
  | .pure => Safe.ret_apply val codeSafe point

theorem ReturnKind.liftRootCode_apply (k : ReturnKind) {ctx : Ctx} {resTy : Ty}
    {val : Val ctx (k.bodyTy resTy)} (valSafe : Safe val Measure.Set.univ)
    (env : (Space.Types.environment ctx).Carrier) :
    Safe.Meaning.meaning (.lift (k.rootCode val)) (Safe.lift (k.rootCode_safe valSafe)) env =
      k.sfinMeaning (Safe.Meaning.meaning val valSafe env) :=
  match k with
  | .thunk => by
      refine (toSfin_apply (grade := .prob) (Safe.force valSafe) env).trans ?_
      rw [Safe.Values.force_apply val _ valSafe env]
      rfl
  | .pure => lift_ret_apply valSafe env

abbrev ThunkRes (argTy resTy : Ty) : Ty := ReturnKind.thunk.resTy argTy resTy
abbrev PureRes (argTy resTy : Ty) : Ty := ReturnKind.pure.resTy argTy resTy

/-- Unified soundness invariant for the recursive handle `againVar`: on every
strictly smaller tree `c`, the handle denotes `k.sfinMeaning (foldFn c a')`. -/
@[expose] def HandleAgrees (k : ReturnKind) {ctors : List (List Nat)} {list : FieldList ctors}
    {argTy resTy : Ty} {target : Ctx}
    (foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space (k.resTy argTy resTy)).Carrier)
    (curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy))
    (targetEnv : (Space.Types.environment target).Carrier) : Prop :=
  ∀ (c : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier)
    (a' : (Space.Types.space argTy).Carrier),
    Probability.Tree.rank c < Probability.Tree.rank curTree →
    (Space.Types.lookup againVar targetEnv) (c, a') =
      k.sfinMeaning (foldFn c a')

theorem HandleAgrees.weaken {k : ReturnKind} {ctors : List (List Nat)} {list : FieldList ctors}
    {argTy resTy : Ty} {target : Ctx} {extra : Ty}
    {foldFn : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier →
      (Space.Types.space (k.resTy argTy resTy)).Carrier}
    {curTree : (Space.Types.space (.data [ctors] (.cons list .nil) 0)).Carrier}
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {targetEnv : (Space.Types.environment target).Carrier}
    (h : HandleAgrees k foldFn curTree againVar targetEnv)
    (extraVal : (Space.Types.space extra).Carrier) :
    HandleAgrees k foldFn curTree (.tail againVar) (extraVal, targetEnv) :=
  h

theorem compileLetBind_sound {k : ReturnKind} {ctors : List (List Nat)} {list : FieldList ctors}
    {argTy resTy : Ty} {source target : Ctx}
    {env : Env ctors list (k.resTy argTy resTy) source target} (envSafe : EnvSafe env)
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {dom outTy : Ty} {binding : Binding ctors list (k.resTy argTy resTy) target dom}
    (bSafe : BindingSafe binding)
    {rhsVal : (Space.Types.environment source).Carrier → (Space.Types.space dom).Carrier}
    (bRel : ∀ foldFn curTree sEnv tEnv,
      EnvRel foldFn curTree env envSafe sEnv tEnv →
      BindingRel foldFn curTree tEnv binding bSafe (rhsVal sEnv))
    {plainOpt : Option (Code (dom :: target) .sfin outTy)}
    {symOpt : Option (Code target .sfin outTy)}
    {out : Code target .sfin outTy}
    (found : compileLetBind binding plainOpt symOpt = some out)
    {BodySafe : Prop}
    {bodyMeaning : BodySafe → (Space.Types.environment (dom :: source)).Carrier →
      (Space.Types.environment target).Carrier →
      (Space.Monad.laws .sfin (Space.Types.space outTy)).Carrier}
    (hPlain : ∀ body', plainOpt = some body' →
      ∃ (bodySafe : BodySafe) (body'Safe : Safe body' Measure.Set.univ),
        ∀ foldFn curTree sEnv tEnv (x : (Space.Types.space dom).Carrier),
          EnvRel foldFn curTree env.consPlain (EnvSafe.consPlain envSafe) (x, sEnv) (x, tEnv) →
          HandleAgrees k foldFn curTree (.tail againVar) (x, tEnv) →
          Safe.Meaning.meaning body' body'Safe (x, tEnv) = bodyMeaning bodySafe (x, sEnv) tEnv)
    (hSym : symOpt = some out →
      ∃ (bodySafe : BodySafe) (outSafe : Safe out Measure.Set.univ),
        ∀ foldFn curTree (sourceEnv : (Space.Types.environment (dom :: source)).Carrier) tEnv,
          EnvRel foldFn curTree (Env.cons binding env) (EnvSafe.cons bSafe envSafe) sourceEnv tEnv →
          HandleAgrees k foldFn curTree againVar tEnv →
          Safe.Meaning.meaning out outSafe tEnv = bodyMeaning bodySafe sourceEnv tEnv) :
    ∃ (bodySafe : BodySafe) (outSafe : Safe out Measure.Set.univ),
      ∀ foldFn curTree sEnv tEnv,
        EnvRel foldFn curTree env envSafe sEnv tEnv →
        HandleAgrees k foldFn curTree againVar tEnv →
        Safe.Meaning.meaning out outSafe tEnv = bodyMeaning bodySafe (rhsVal sEnv, sEnv) tEnv := by
  unfold compileLetBind at found
  cases hPl : binding.asPlain? with
  | some rhs' =>
      rw [hPl] at found
      obtain rfl := Binding.asPlain?_eq_some hPl
      simp only [Option.map_eq_some_iff] at found
      obtain ⟨body', hBody', rfl⟩ := found
      obtain ⟨bodySafe, body'Safe, bodyEq⟩ := hPlain body' hBody'
      refine ⟨bodySafe, Safe.bind (Safe.ret bSafe) body'Safe,
        fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
      rw [Safe.Equations.bind_ret_apply rhs' body' _ bSafe body'Safe tEnv,
        bRel foldFn curTree sEnv tEnv eRel]
      exact bodyEq foldFn curTree sEnv tEnv (rhsVal sEnv)
        (EnvRel.consPlain (envSafe := envSafe) eRel _) (hAgain.weaken _)
  | none =>
      rw [hPl] at found
      obtain ⟨bodySafe, outSafe, bodyEq⟩ := hSym found
      exact ⟨bodySafe, outSafe, fun foldFn curTree sEnv tEnv eRel hAgain =>
        bodyEq foldFn curTree (rhsVal sEnv, sEnv) tEnv
          (EnvRel.cons (bSafe := bSafe) (envSafe := envSafe) (bRel foldFn curTree sEnv tEnv eRel) eRel) hAgain⟩

theorem compileLazyIte_sound {k : ReturnKind} {ctors : List (List Nat)} {list : FieldList ctors}
    {argTy resTy : Ty} {source target : Ctx}
    {env : Env ctors list (k.resTy argTy resTy) source target} (envSafe : EnvSafe env)
    {againVar : Var target (again (.product (.data [ctors] (.cons list .nil) 0) argTy) resTy)}
    {ty outTy : Ty} {cond : Val source .bool} {left right : Val source ty}
    {lOpt rOpt : Option (Code (.unit :: target) .sfin outTy)} {out : Code target .sfin outTy}
    (found : compileLazyIte (evalPlainVal env cond) lOpt rOpt = some out)
    (wrap : (Space.Types.environment target).Carrier →
      (Space.Types.space ty).Carrier → (Space.Monad.laws .sfin (Space.Types.space outTy)).Carrier)
    (hLeft : ∀ l', lOpt = some l' →
      ∃ (lSafe : Safe left Measure.Set.univ) (l'Safe : Safe l' Measure.Set.univ),
        ∀ foldFn curTree sEnv tEnv,
          EnvRel foldFn curTree (env.weaken .unit) (EnvSafe.weaken .unit envSafe) sEnv ((), tEnv) →
          HandleAgrees k (target := .unit :: target) foldFn curTree (.tail againVar) ((), tEnv) →
          Safe.Meaning.meaning l' l'Safe ((), tEnv) = wrap tEnv (Safe.Meaning.meaning left lSafe sEnv))
    (hRight : ∀ r', rOpt = some r' →
      ∃ (rSafe : Safe right Measure.Set.univ) (r'Safe : Safe r' Measure.Set.univ),
        ∀ foldFn curTree sEnv tEnv,
          EnvRel foldFn curTree (env.weaken .unit) (EnvSafe.weaken .unit envSafe) sEnv ((), tEnv) →
          HandleAgrees k (target := .unit :: target) foldFn curTree (.tail againVar) ((), tEnv) →
          Safe.Meaning.meaning r' r'Safe ((), tEnv) = wrap tEnv (Safe.Meaning.meaning right rSafe sEnv)) :
    ∃ (vSafe : Safe (.ite cond left right) Measure.Set.univ) (outSafe : Safe out Measure.Set.univ),
      ∀ foldFn curTree sEnv tEnv,
        EnvRel foldFn curTree env envSafe sEnv tEnv →
        HandleAgrees k foldFn curTree againVar tEnv →
        Safe.Meaning.meaning out outSafe tEnv = wrap tEnv (Safe.Meaning.meaning (.ite cond left right) vSafe sEnv) := by
  unfold compileLazyIte at found
  cases hc : evalPlainVal env cond with
  | none => rw [hc] at found; cases found
  | some c' =>
      rw [hc] at found
      cases hl : lOpt with
      | none => rw [hl] at found; cases found
      | some l' =>
          rw [hl] at found
          cases hr : rOpt with
          | none => rw [hr] at found; cases found
          | some r' =>
              rw [hr] at found; cases found
              obtain ⟨cSafe, c'Safe, cEq⟩ := evalPlainVal_sound envSafe cond hc
              obtain ⟨lSafe, l'Safe, lEq⟩ := hLeft l' hl
              obtain ⟨rSafe, r'Safe, rEq⟩ := hRight r' hr
              refine ⟨Safe.ite cSafe lSafe rSafe, lazyBoolCode_safe c'Safe l'Safe r'Safe,
                fun foldFn curTree sEnv tEnv eRel hAgain => ?_⟩
              rw [lazyBoolCode_apply c'Safe l'Safe r'Safe tEnv,
                Safe.Values.ite_apply cond left right _ cSafe lSafe rSafe sEnv,
                cEq foldFn curTree sEnv tEnv eRel]
              cases Safe.Meaning.meaning cond cSafe sEnv with
              | true =>
                  exact lEq foldFn curTree sEnv tEnv
                    (EnvRel.weaken (envSafe := envSafe) .unit eRel ()) (hAgain.weaken (extra := .unit) ())
              | false =>
                  exact rEq foldFn curTree sEnv tEnv
                    (EnvRel.weaken (envSafe := envSafe) .unit eRel ()) (hAgain.weaken (extra := .unit) ())

end ReturnDescriptor

end RePPL.Ch.Cps.AppliedFold
