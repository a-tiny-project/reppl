module

public import RePPL.Inference.Marginal.Linear
public import RePPL.Ch.Syntax.FirstOrderDecision
public meta import Lean.Elab.Term
public meta import Lean.Elab.Tactic.Basic
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Marginal.Linear.Script

open Lean Elab Tactic Meta

/-- The kernel's weak head normal form. The affine reader runs here: the
elaborator's own reduction does not finish it on a mean with two parents. -/
meta def kernelWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok e => return e
  | .error error => throwError "affine_row%: {error.toMessageData (← getOptions)}"

meta partial def normalOnce (e : Expr) : StateRefT (Std.HashMap Expr Expr) MetaM Expr := do
  if let some found := (← get)[e]? then return found
  let env ← getEnv
  let normal ← if (← isProof e) || (← isType e) then pure e else
    match e.getAppFn with
    | .const name _ =>
        if env.isConstructor name then
          pure (mkAppN e.getAppFn (← e.getAppArgs.mapM normalOnce))
        else
          let reduced ← kernelWhnf e
          match reduced.getAppFn with
          | .const name' _ =>
              if env.isConstructor name' then
                pure (mkAppN reduced.getAppFn (← reduced.getAppArgs.mapM normalOnce))
              else pure reduced
          | _ => pure reduced
    | _ =>
        let reduced ← kernelWhnf e
        match reduced.getAppFn with
        | .const name _ =>
            if env.isConstructor name then
              pure (mkAppN reduced.getAppFn (← reduced.getAppArgs.mapM normalOnce))
            else pure reduced
        | _ => pure reduced
  modify (·.insert e normal)
  return normal

/-- A value brought to constructors by the kernel, proofs and types left as
they are. A subterm is normalized once: a value of syntax names its context
at every node, and the contexts are one shared term. -/
meta def normal (e : Expr) : MetaM Expr :=
  (normalOnce e).run' {}

/-- A proof the kernel checks when the declaration is added, held at its
stated type so the elaborator does not reduce it. -/
meta def certified (type : Expr) (proof : Expr) : MetaM Expr := do
  let hole ← mkFreshExprMVar type
  hole.mvarId!.assign proof
  return hole

/-- A refusal: the sentence is logged and elaboration is abandoned. Lean logs
an error thrown by an elaborator it resumed and goes on, which leaves the
goal the fact would have closed reported after it; abandoning does not. -/
meta def refuse {α : Type} (sentence : MessageData) : TermElabM α := do
  logError m!"affine_row%: {sentence}"
  throwAbortTerm

theorem substAdmitsEmpty {target : Ch.Syntax.Core.Ctx}
    (σ : Ch.Syntax.Binding.Substitution [] target) :
    Ch.Syntax.Binding.Substitution.Admits σ :=
  fun _ boundVar => nomatch boundVar

theorem substAdmitsPush {source target : Ch.Syntax.Core.Ctx}
    {bound : Ch.Syntax.Type.Ty}
    {rest : Ch.Syntax.Binding.Substitution source target}
    {replacement : Ch.Syntax.Core.Val target bound}
    (restAdmits : Ch.Syntax.Binding.Substitution.Admits rest)
    (repAdmitted : bound.total = true → replacement.admitted = true) :
    Ch.Syntax.Binding.Substitution.Admits (Ch.Syntax.Binding.Substitution.push rest replacement) := by
  intro _ boundVar total
  cases boundVar with
  | head => exact repAdmitted total
  | tail inner => exact restAdmits inner total

theorem substAdmitsCons {head : Ch.Syntax.Type.Ty} {rest target : Ch.Syntax.Core.Ctx}
    (σ : Ch.Syntax.Binding.Substitution (head :: rest) target)
    (hHead : head.total = true → (σ .head).admitted = true)
    (hTail : Ch.Syntax.Binding.Substitution.Admits
      (fun {ty} (v : Ch.Syntax.Core.Var rest ty) => σ (.tail v))) :
    Ch.Syntax.Binding.Substitution.Admits σ := by
  intro _ boundVar total
  cases boundVar with
  | head => exact hHead total
  | tail inner => exact hTail inner total

theorem readsAdmitsNil {Δ L : Ch.Syntax.Core.Ctx} :
    Ch.Syntax.Binding.Substitution.Admits
      (RePPL.Inference.Marginal.Frame.Reads.nil : RePPL.Inference.Marginal.Frame.Reads Δ L []).subst :=
  fun _ v => nomatch v

theorem readsAdmitsCons {Δ L Γ : Ch.Syntax.Core.Ctx} {A : Ch.Syntax.Type.Ty}
    {value : Ch.Syntax.Core.Val (L ++ Δ) A} {rest : RePPL.Inference.Marginal.Frame.Reads Δ L Γ}
    (hVal : A.total = true → value.admitted = true)
    (hRest : Ch.Syntax.Binding.Substitution.Admits rest.subst) :
    Ch.Syntax.Binding.Substitution.Admits (RePPL.Inference.Marginal.Frame.Reads.cons value rest).subst := by
  intro _ boundVar total
  cases boundVar with
  | head => exact hVal total
  | tail w => exact hRest w total

theorem readsAdmitsSame {Δ L Γ : Ch.Syntax.Core.Ctx}
    (suffix : Ch.Syntax.Binding.Suffix Γ Δ) :
    Ch.Syntax.Binding.Substitution.Admits
      (RePPL.Inference.Marginal.Frame.Reads.same (L := L) suffix).subst := by
  intro _ _ total
  exact total

theorem rowBodyPure {Γ Δ : Ch.Syntax.Core.Ctx} (b : RePPL.Inference.Marginal.Frame.Frame Δ Γ)
    (mean : Ch.Syntax.Core.Val Γ (.real .all)) (index : Ch.Syntax.Core.Var b.latents (.list (.real .all)))
    (hMean : Ch.Syntax.Core.Pure mean)
    (hReads : Ch.Syntax.Binding.Substitution.Admits b.reads.subst) :
    Ch.Syntax.Core.Pure (RePPL.Inference.Marginal.Linear.rowBody b mean index) :=
  (Ch.Syntax.Core.Phrase.admitted_rename _ _).trans
    (Ch.Syntax.Core.Phrase.admitted_subst mean hReads hMean)

theorem pureVar {ctx : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (v : Ch.Syntax.Core.Var ctx ty) (ht : ty.total = true) :
    (Ch.Syntax.Core.Phrase.var v).admitted = true := ht

theorem pureUnit {ctx : Ch.Syntax.Core.Ctx} :
    (@Ch.Syntax.Core.Phrase.unit ctx).admitted = true := rfl

theorem pureLiteral {ctx : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (form : Ch.Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
    (@Ch.Syntax.Core.Phrase.literal ctx ty form value).admitted = true := rfl

theorem purePair {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {first : Ch.Syntax.Core.Val ctx left} {second : Ch.Syntax.Core.Val ctx right}
    (hf : first.admitted = true) (hs : second.admitted = true) :
    (Ch.Syntax.Core.Phrase.pair first second).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hf, hs⟩

theorem pureProjectFirst {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx (.product left right)}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (Ch.Syntax.Core.Phrase.projectFirst child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pureProjectSecond {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx (.product left right)}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (Ch.Syntax.Core.Phrase.projectSecond child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pureInl {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx left}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (@Ch.Syntax.Core.Phrase.inl ctx left right child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pureInr {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx right}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (@Ch.Syntax.Core.Phrase.inr ctx left right child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pureUnary {ctx : Ch.Syntax.Core.Ctx} {arg res : Ch.Syntax.Type.Ty}
    (op : Ch.Syntax.Core.UnaryOp arg res) {child : Ch.Syntax.Core.Val ctx arg}
    (hc : child.admitted = true) :
    (Ch.Syntax.Core.Phrase.unary op child).admitted = true := hc

theorem pureBinary {ctx : Ch.Syntax.Core.Ctx} {left right res : Ch.Syntax.Type.Ty}
    (op : Ch.Syntax.Core.BinaryOp left right res)
    {first : Ch.Syntax.Core.Val ctx left} {second : Ch.Syntax.Core.Val ctx right}
    (hf : first.admitted = true) (hs : second.admitted = true) :
    (Ch.Syntax.Core.Phrase.binary op first second).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hf, hs⟩

private meta def reflTrueEq? (expr : Expr) : MetaM (Option Expr) := do
  let eqTp ← mkEq expr (mkConst ``Bool.true)
  match Kernel.whnf (← getEnv) (← getLCtx) expr with
  | .ok (.const ``Bool.true _) =>
      return some (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) eqTp)
  | _ => return none

private meta def constPureProof? (function : Expr) : MetaM (Option Expr) := do
  let fn := (← instantiateMVars function).consumeMData
  if let .const (.str pre base) _ := fn then
    for cand in #[Name.str (Name.str pre base) "pure", Name.str pre (base ++ "_pure")] do
      if (← getEnv).contains cand then
        try
          let fact ← mkConstWithFreshMVarLevels cand
          let (arguments, _, conclusion) ← forallMetaTelescope (← inferType fact)
          let targetFn? :=
            if conclusion.isAppOfArity ``RePPL.Ch.Syntax.Core.Pure 3 then
              some (conclusion.getArg! 2)
            else if let some (_, left, right) := conclusion.eq? then
              if left.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.admitted 3 &&
                 right.consumeMData.isConstOf ``Bool.true then
                some left.appArg!
              else none
            else none
          if let some targetFn := targetFn? then
            if ← isDefEq targetFn fn then
              let fact ← instantiateMVars (mkAppN fact arguments)
              unless fact.hasExprMVar do
                return some fact
        catch _ => pure ()
  if fn.hasFVar || fn.hasMVar || fn.hasLevelParam then
    return none
  let fnType ← whnfR (← inferType fn)
  unless fnType.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do return none
  let adm := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.admitted)
    (fnType.getArg! 0) (fnType.getArg! 1) fn
  unless (← kernelWhnf adm).isConstOf ``Bool.true do
    return none
  let eqTp ← mkEq adm (mkConst ``Bool.true)
  return some (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) eqTp)

mutual

private meta partial def structuralPure? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, phrase => do
      let phrase := (← instantiateMVars phrase).consumeMData
      let env ← getEnv
      let phrase ←
        if phrase.getAppFn.constName?.any fun n => (env.find? n matches some (.recInfo _)) then
          whnfCore phrase
        else pure phrase
      match phrase.getAppFnArgs with
      | (`RePPL.Inference.Marginal.Network.placeAt, #[ctx, index, nodes]) =>
          if env.contains `RePPL.Inference.Marginal.Network.placeAt_pure then
            return some (mkAppN (mkConst `RePPL.Inference.Marginal.Network.placeAt_pure) #[ctx, index, nodes])
          else
            return none
      | (``RePPL.Ch.Syntax.Core.Phrase.subst, #[_, _, callee, _, substitution]) =>
          let some admits ← structuralAdmits? fuel substitution | return none
          let some fnPure ← constPureProof? callee | return none
          return some (← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.admitted_subst #[callee, admits, fnPure])
      | (``RePPL.Ch.Syntax.Core.Phrase.call, #[src, tgt, _, callee, assign]) =>
          let sub := mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.substitution) src tgt assign
          let some admits ← structuralAdmits? fuel sub | return none
          let some fnPure ← constPureProof? callee | return none
          return some (← mkAppM ``RePPL.Ch.Syntax.Core.Phrase.admitted_call #[callee, admits, fnPure])
      | (``RePPL.Ch.Syntax.Core.Phrase.rename, #[_, _, inner, _, contextMap]) =>
          let some hp ← structuralPure? fuel inner | return none
          let eq := mkAppM ``RePPL.Ch.Syntax.Core.Phrase.admitted_rename #[inner, contextMap]
          return some (← mkAppM ``Eq.trans #[← eq, hp])
      | (``RePPL.Ch.Syntax.Core.Phrase.weaken, #[_, _, bound, inner]) =>
          let some hp ← structuralPure? fuel inner | return none
          let rk := mkApp2 (mkConst ``RePPL.Ch.Syntax.Binding.Renaming.weaken) (← whnfR (← inferType inner)).getAppArgs[0]! bound
          let eq := mkAppM ``RePPL.Ch.Syntax.Core.Phrase.admitted_rename #[inner, rk]
          return some (← mkAppM ``Eq.trans #[← eq, hp])
      | (``RePPL.Ch.Syntax.Core.Phrase.var, #[ctx, ty, v]) =>
          let some ht ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) ty) | return none
          return some (mkAppN (mkConst ``pureVar) #[ctx, ty, v, ht])
      | (``RePPL.Ch.Syntax.Core.Phrase.unit, #[ctx]) =>
          return some (mkApp (mkConst ``pureUnit) ctx)
      | (``RePPL.Ch.Syntax.Core.Phrase.literal, #[ctx, ty, form, value]) =>
          return some (mkAppN (mkConst ``pureLiteral) #[ctx, ty, form, value])
      | (``RePPL.Ch.Syntax.Core.Phrase.pair, #[ctx, left, right, first, second]) =>
          let some pf₁ ← structuralPure? fuel first | return none
          let some pf₂ ← structuralPure? fuel second | return none
          return some (mkAppN (mkConst ``purePair) #[ctx, left, right, first, second, pf₁, pf₂])
      | (``RePPL.Ch.Syntax.Core.Phrase.projectFirst, #[ctx, left, right, child]) =>
          let some hc ← structuralPure? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pureProjectFirst) #[ctx, left, right, child, hl, hr, hc])
      | (``RePPL.Ch.Syntax.Core.Phrase.projectSecond, #[ctx, left, right, child]) =>
          let some hc ← structuralPure? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pureProjectSecond) #[ctx, left, right, child, hl, hr, hc])
      | (``RePPL.Ch.Syntax.Core.Phrase.inl, #[ctx, left, right, child]) =>
          let some hc ← structuralPure? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pureInl) #[ctx, left, right, child, hl, hr, hc])
      | (``RePPL.Ch.Syntax.Core.Phrase.inr, #[ctx, left, right, child]) =>
          let some hc ← structuralPure? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pureInr) #[ctx, left, right, child, hl, hr, hc])
      | (``RePPL.Ch.Syntax.Core.Phrase.unary, #[ctx, arg, res, op, child]) =>
          let some hc ← structuralPure? fuel child | return none
          return some (mkAppN (mkConst ``pureUnary) #[ctx, arg, res, op, child, hc])
      | (``RePPL.Ch.Syntax.Core.Phrase.binary, #[ctx, left, right, res, op, first, second]) =>
          let some pf₁ ← structuralPure? fuel first | return none
          let some pf₂ ← structuralPure? fuel second | return none
          return some (mkAppN (mkConst ``pureBinary) #[ctx, left, right, res, op, first, second, pf₁, pf₂])
      | _ => return none

private meta partial def structuralAdmits? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, substitution => do
      let core := substitution.consumeMData
      match core.getAppFnArgs with
      | (``RePPL.Ch.Syntax.Binding.Substitution.lift, #[source, target, bound, inner]) =>
          let some admits ← structuralAdmits? fuel inner | return none
          return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Substitution.Admits.lift
            #[source, target, bound, inner, admits])
      | (``RePPL.Ch.Syntax.Binding.Substitution.comp, #[_, _, _, first, second]) =>
          let (some fA, some sA) ← pure (← structuralAdmits? fuel first, ← structuralAdmits? fuel second)
            | return none
          return some (← mkAppM ``RePPL.Ch.Syntax.Binding.Substitution.Admits.comp #[fA, sA])
      | (``RePPL.Ch.Syntax.Binding.Substitution.single, #[context, bound, replacement]) =>
          let some repPf ← structuralPure? fuel replacement | return none
          let total ← mkEq (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
          return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Substitution.Admits.single
            #[context, bound, replacement, Expr.lam `total total repPf .default])
      | (``RePPL.Ch.Syntax.Binding.Substitution.push, #[source, target, bound, rest, replacement]) =>
          let some restAdmits ← structuralAdmits? fuel rest | return none
          let some repPf ← structuralPure? fuel replacement | return none
          let total ← mkEq (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
          return some (← mkAppOptM ``substAdmitsPush
            #[source, target, bound, rest, replacement, restAdmits, Expr.lam `total total repPf .default])
      | (``RePPL.Ch.Syntax.Binding.Substitution.empty, #[target]) =>
          return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Substitution.empty_admits #[target])
      | (``RePPL.Ch.Syntax.Binding.Substitution.id, #[target]) =>
          return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Substitution.id_admits #[target])
      | (``RePPL.Ch.Syntax.Binding.Assignment.substitution, #[_, _, assign]) =>
          match assign.consumeMData.getAppFnArgs with
          | (``RePPL.Ch.Syntax.Binding.Assignment.nil, #[target]) =>
              return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Assignment.admits_nil #[target])
          | (``RePPL.Ch.Syntax.Binding.Assignment.id, #[target]) =>
              return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Assignment.admits_id #[target])
          | (``RePPL.Ch.Syntax.Binding.Assignment.base, #[target, source, images]) =>
              let some inner ← structuralAdmits? fuel images | return none
              return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Assignment.admits_base
                #[source, target, images, inner])
          | (``RePPL.Ch.Syntax.Binding.Assignment.cons, #[target, bound, source, value, rest]) =>
              let some repPf ← structuralPure? fuel value | return none
              let restSub := mkApp3 (mkConst ``RePPL.Ch.Syntax.Binding.Assignment.substitution)
                source target rest
              let some tailPf ← structuralAdmits? fuel restSub | return none
              let total ← mkEq (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
              return some (← mkAppOptM ``RePPL.Ch.Syntax.Binding.Assignment.admits_cons
                #[source, target, bound, value, rest, Expr.lam `total total repPf .default, tailPf])
          | _ => return none
      | _ =>
          let subTy ← whnfR (← inferType core)
          if let .forallE _ _ body _ := subTy then
            if let .forallE _ varTy retTy _ := ← whnfR body then
              let varTy ← whnfR varTy
              if varTy.isAppOfArity ``RePPL.Ch.Syntax.Core.Var 2 then
                let srcCtx ← whnfR (varTy.getArg! 0)
                if srcCtx.isAppOfArity ``List.nil 1 then
                  return some (← mkAppM ``substAdmitsEmpty #[core])
                if let (``List.cons, #[_, headTy, restCtx]) := srcCtx.getAppFnArgs then
                  let retTy ← whnfR retTy
                  if retTy.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 then
                    let tgtCtx := retTy.getArg! 0
                    let headVal ← whnfCore (mkApp2 core headTy
                      (mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var.head) restCtx headTy))
                    let some hHead ← structuralPure? fuel headVal | return none
                    let total ← mkEq (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) headTy) (mkConst ``Bool.true)
                    let tailSub ← withLocalDecl `ty .implicit (mkConst ``RePPL.Ch.Syntax.Type.Ty) fun ty =>
                      withLocalDeclD `v (mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var) restCtx ty) fun v => do
                        let body ← whnfCore (mkApp2 core ty
                          (mkApp4 (mkConst ``RePPL.Ch.Syntax.Core.Var.tail) restCtx ty headTy v))
                        mkLambdaFVars #[ty, v] body
                    let some hTail ← structuralAdmits? fuel tailSub | return none
                    return some (← mkAppOptM ``substAdmitsCons
                      #[some headTy, some restCtx, some tgtCtx, some core,
                        some (Expr.lam `total total hHead .default), some hTail])
          return none

end

private meta partial def readsAdmits? (fuel : Nat) (reads : Expr) : MetaM (Option Expr) := do
  let reads ← whnf reads
  match reads.getAppFnArgs with
  | (``RePPL.Inference.Marginal.Frame.Reads.nil, #[residual, latents]) =>
      return some (mkApp2 (mkConst ``readsAdmitsNil) residual latents)
  | (``RePPL.Inference.Marginal.Frame.Reads.cons, #[residual, latents, bound, restCtx, value, rest]) =>
      let some hVal ← structuralPure? fuel value | return none
      let some hRest ← readsAdmits? fuel rest | return none
      let total ← mkEq (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
      return some (mkAppN (mkConst ``readsAdmitsCons)
        #[residual, latents, restCtx, bound, value, rest, Expr.lam `total total hVal .default, hRest])
  | (``RePPL.Inference.Marginal.Frame.Reads.same, #[residual, latents, source, suffix]) =>
      return some (mkAppN (mkConst ``readsAdmitsSame) #[residual, latents, source, suffix])
  | _ => return none

private meta def pureAtExpr (what : String) (phrase : Expr) : TermElabM Expr := do
  if let some pf ← structuralPure? 64 phrase then
    return pf
  let phraseType ← whnfR (← inferType phrase)
  unless phraseType.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase 2 do
    refuse m!"{what} is not a phrase"
  let ctx := phraseType.getArg! 0
  let judgment := phraseType.getArg! 1
  let admitted := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Phrase.admitted) ctx judgment phrase
  unless (← kernelWhnf admitted).isConstOf ``Bool.true do
    refuse m!"{what} is not pure"
  let type := mkApp3 (mkConst ``RePPL.Ch.Syntax.Core.Pure) ctx judgment phrase
  certified type (← mkEqRefl admitted)

private meta partial def firstOrderContextProof? (ctxExpr : Expr) : MetaM (Option Expr) := do
  let ctx ← whnf ctxExpr
  if ctx.isAppOfArity ``List.nil 1 then
    return some (mkConst ``True.intro)
  if ctx.isAppOfArity ``List.cons 3 then
    let ty := ctx.appFn!.appArg!
    let rest := ctx.appArg!
    let some restPf ← firstOrderContextProof? rest | return none
    let foOpt := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrderDecision.firstOrder?) ty
    let pliftFo := mkApp (mkConst ``PLift [Level.zero]) (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder) ty)
    let isSomeEq ← mkEq (mkApp2 (mkConst ``Option.isSome [Level.zero]) pliftFo foOpt) (mkConst ``Bool.true)
    let foPf := mkApp2 (mkConst ``RePPL.Ch.Syntax.FirstOrder.of_isSome) ty
      (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) isSomeEq)
    let restTp ← inferType restPf
    let foTp ← inferType foPf
    return some (mkApp4 (mkConst ``And.intro) foTp restTp foPf restPf)
  return none

/-- `affine_row% index` reads the mean of the expected `RowAt` fact as a row
of the list cell at `index`: it runs the affine reader on the mean at the
frame's reads, in the kernel, reduces what it answers (`Reduce.reduce`), and
returns `RowAt.affine` at the offset and the coefficients of the reduced answer. It
refuses when the reader refuses the mean, when the intercept or a coefficient
reads a latent cell, or when the mean is not pure. -/
syntax (name := affineRow) "affine_row% " term:max : term

/-- The nested steps `affine_row%` gives the reduction of a row. -/
meta def reduceFuel : Nat := 512

@[term_elab affineRow] meta def elabAffineRow : Term.TermElab := fun stx expected? => do
  let some expected := expected? | Term.tryPostpone; throwError "affine_row%: no row fact is expected here"
  let expected ← instantiateMVars (← whnfR expected)
  unless expected.isAppOf ``RePPL.Inference.Marginal.Linear.RowAt do
    Term.tryPostpone
    throwError "affine_row%: no row fact is expected here{indentExpr expected}"
  let arguments := expected.getAppArgs
  let gamma := arguments[0]!
  let delta := arguments[1]!
  let frame := arguments[arguments.size - 5]!
  let mean := arguments[arguments.size - 4]!
  if frame.hasExprMVar || mean.hasExprMVar then
    Term.tryPostpone
    throwError "affine_row%: the frame and the mean are not determined{indentExpr expected}"
  let latents := mkApp3 (mkConst ``RePPL.Inference.Marginal.Frame.Frame.latents) delta gamma frame
  let nodesListTy := mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.list)
    (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.real) (mkConst ``RePPL.Ch.Syntax.Type.Domain.all))
  let indexType := mkApp2 (mkConst ``RePPL.Ch.Syntax.Core.Var) latents nodesListTy
  let indexExpr ← Term.elabTermEnsuringType stx[1] indexType
  Term.synthesizeSyntheticMVarsNoPostponing
  let indexExpr ← instantiateMVars indexExpr
  let body := mkApp5 (mkConst ``RePPL.Inference.Marginal.Linear.rowBody) gamma delta frame mean indexExpr
  let ctxExpr := mkApp3 (mkConst ``List.append [Level.zero]) (mkConst ``RePPL.Ch.Syntax.Type.Ty) latents delta
  let read := mkApp2 (mkConst ``RePPL.Inference.Marginal.Affine.Emit.affine?) ctxExpr body
  let value ← kernelWhnf read
  unless value.isAppOf ``Except.ok do
    refuse m!"the affine reader refuses the mean over the nodes of this cell{indentExpr (← normal value.appArg!)}"
  let lifted ← normal value.appArg!
  let okCon := mkApp3 (mkConst ``Except.ok value.getAppFn.constLevels!)
    value.getAppArgs[0]! value.getAppArgs[1]! lifted
  let held ← certified (← mkEq read okCon) (← mkEqRefl read)
  let reducedCore := mkApp4 (mkConst ``RePPL.Ch.Surface.Derived.Reduce.reduce)
    (mkNatLit reduceFuel) ctxExpr (mkConst ``RePPL.Inference.Marginal.Linear.ReadRow) lifted
  let reducedResult := mkApp4 (mkConst ``RePPL.Ch.Surface.Derived.Reduce.Reduced.result)
    ctxExpr (mkConst ``RePPL.Inference.Marginal.Linear.ReadRow) lifted reducedCore
  let pairedStep := mkApp4 (mkConst ``RePPL.Ch.Surface.Derived.Reduce.paired)
    ctxExpr (mkApp (mkConst ``RePPL.Ch.Syntax.Type.Ty.real) (mkConst ``RePPL.Ch.Syntax.Type.Domain.all))
    nodesListTy reducedResult
  let fullReduced := mkApp5 (mkConst ``RePPL.Ch.Surface.Derived.Reduce.Reduced.trans)
    ctxExpr (mkConst ``RePPL.Inference.Marginal.Linear.ReadRow)
    lifted reducedCore pairedStep
  let fullResult := mkApp4 (mkConst ``RePPL.Ch.Surface.Derived.Reduce.Reduced.result)
    ctxExpr (mkConst ``RePPL.Inference.Marginal.Linear.ReadRow) lifted fullReduced
  let renamed := mkApp5 (mkConst ``RePPL.Ch.Syntax.Binding.PartialRenaming.renameOption)
    ctxExpr (mkApp (mkConst ``RePPL.Ch.Syntax.Core.Judgment.val) (mkConst ``RePPL.Inference.Marginal.Linear.ReadRow))
    fullResult delta
    (mkApp2 (mkConst ``RePPL.Ch.Syntax.Binding.Append.dropFront) delta latents)
  let kept ← kernelWhnf renamed
  unless kept.isAppOf ``Option.some do
    refuse m!"the intercept or a coefficient of the mean reads a latent cell"
  let answer ← normal kept.appArg!
  unless answer.isAppOfArity ``RePPL.Ch.Syntax.Core.Phrase.pair 5 do
    refuse m!"the row read is not a pair of an offset and coefficients{indentExpr answer}"
  let offset := answer.appFn!.appArg!
  let coefficients := answer.appArg!
  let someAnswer := mkApp2 (mkConst ``Option.some [Level.zero]) kept.getAppArgs[0]! answer
  let readsAnswer ← certified (← mkEq renamed someAnswer) (← mkEqRefl renamed)
  let meanPure ← pureAtExpr "the mean" mean
  let readsExpr := mkApp3 (mkConst ``RePPL.Inference.Marginal.Frame.Frame.reads) delta gamma frame
  let bodyPure ← match ← readsAdmits? 64 readsExpr with
    | some hReads =>
        pure (mkAppN (mkConst ``rowBodyPure) #[gamma, delta, frame, mean, indexExpr, meanPure, hReads])
    | none => pureAtExpr "the mean at the frame's reads" body
  let liftedPure ← mkAppM ``RePPL.Inference.Marginal.Affine.Emit.affine_pure #[body, lifted, held]
  let offsetPure ← pureAtExpr "the row's offset" offset
  let coefficientsPure ← pureAtExpr "the row's coefficients" coefficients
  let foType := mkApp (mkConst ``RePPL.Ch.Carrier.Space.FirstOrderContext) ctxExpr
  let foProof ← match ← firstOrderContextProof? ctxExpr with
    | some pf =>
        if ← isDefEq (← inferType pf) foType then pure pf
        else do
          let hole ← mkFreshExprMVar foType
          discard <| Tactic.run hole.mvarId! (evalTactic (← `(tactic| first_order_context)))
          instantiateMVars hole
    | none =>
        let hole ← mkFreshExprMVar foType
        discard <| Tactic.run hole.mvarId! (evalTactic (← `(tactic| first_order_context)))
        instantiateMVars hole
  let res := mkAppN (mkConst ``RePPL.Inference.Marginal.Linear.RowAt.affine)
    #[gamma, delta, frame, mean, indexExpr, lifted, offset, coefficients,
      foProof, bodyPure, held, liftedPure, fullReduced, readsAnswer,
      meanPure, offsetPure, coefficientsPure]
  unless ← isDefEq (← inferType res) expected do
    throwError "affine_row%: answer does not match expected row{indentExpr res}"
  return res

end RePPL.Inference.Marginal.Linear.Script

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
