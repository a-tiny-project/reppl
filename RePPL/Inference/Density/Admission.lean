module

public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Inference.Density.Registry
public import RePPL.Meta.Kernel

@[expose] public section

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.Density.Admission

open Lean Meta

theorem substitution_admits_empty {target : Ch.Syntax.Core.Ctx}
    (substitution : Ch.Syntax.Binding.Substitution [] target) :
    Ch.Syntax.Binding.Substitution.Admits substitution :=
  fun _ boundVar => nomatch boundVar

theorem substitution_admits_push {source target : Ch.Syntax.Core.Ctx}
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

theorem pure_pair {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {first : Ch.Syntax.Core.Val ctx left} {second : Ch.Syntax.Core.Val ctx right}
    (hf : first.admitted = true) (hs : second.admitted = true) :
    (Ch.Syntax.Core.Phrase.pair first second).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hf, hs⟩

theorem pure_projectFirst {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx (.product left right)}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (Ch.Syntax.Core.Phrase.projectFirst child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pure_projectSecond {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx (.product left right)}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (Ch.Syntax.Core.Phrase.projectSecond child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pure_inl {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx left}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (@Ch.Syntax.Core.Phrase.inl ctx left right child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pure_inr {ctx : Ch.Syntax.Core.Ctx} {left right : Ch.Syntax.Type.Ty}
    {child : Ch.Syntax.Core.Val ctx right}
    (hl : left.total = true) (hr : right.total = true) (hc : child.admitted = true) :
    (@Ch.Syntax.Core.Phrase.inr ctx left right child).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hl, Bool.and_eq_true_iff.mpr ⟨hr, hc⟩⟩

theorem pure_unary {ctx : Ch.Syntax.Core.Ctx} {arg res : Ch.Syntax.Type.Ty}
    (op : Ch.Syntax.Core.UnaryOp arg res) {child : Ch.Syntax.Core.Val ctx arg}
    (hc : child.admitted = true) :
    (Ch.Syntax.Core.Phrase.unary op child).admitted = true :=
  hc

theorem substitution_admits_cons {head : Ch.Syntax.Type.Ty} {rest target : Ch.Syntax.Core.Ctx}
    (σ : Ch.Syntax.Binding.Substitution (head :: rest) target)
    (hHead : head.total = true → (σ .head).admitted = true)
    (hTail : Ch.Syntax.Binding.Substitution.Admits
      (fun {ty} (v : Ch.Syntax.Core.Var rest ty) => σ (.tail v))) :
    Ch.Syntax.Binding.Substitution.Admits σ := by
  intro _ boundVar total
  cases boundVar with
  | head => exact hHead total
  | tail inner => exact hTail inner total

theorem substitution_admits_rename {source middle target : Ch.Syntax.Core.Ctx}
    (σ : Ch.Syntax.Binding.Substitution source middle)
    (ρ : Ch.Syntax.Binding.Renaming middle target)
    (h : Ch.Syntax.Binding.Substitution.Admits σ) :
    Ch.Syntax.Binding.Substitution.Admits (Ch.Syntax.Binding.Substitution.rename σ ρ) := by
  intro _ boundVar total
  exact (Ch.Syntax.Core.Phrase.admitted_rename (σ boundVar) ρ).trans (h boundVar total)

theorem pure_var {ctx : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (v : Ch.Syntax.Core.Var ctx ty) (ht : ty.total = true) :
    (Ch.Syntax.Core.Phrase.var v).admitted = true :=
  ht

theorem pure_unit {ctx : Ch.Syntax.Core.Ctx} :
    (@Ch.Syntax.Core.Phrase.unit ctx).admitted = true :=
  rfl

theorem pure_literal {ctx : Ch.Syntax.Core.Ctx} {ty : Ch.Syntax.Type.Ty}
    (form : Ch.Syntax.Core.LiteralForm .top ty) (value : form.Carrier) :
    (@Ch.Syntax.Core.Phrase.literal ctx ty form value).admitted = true :=
  rfl

theorem pure_rename {source target : Ch.Syntax.Core.Ctx} {judgment : Ch.Syntax.Core.Judgment}
    (phrase : Ch.Syntax.Core.Phrase source judgment)
    (contextMap : Ch.Syntax.Binding.Renaming source target)
    (hp : phrase.admitted = true) :
    (phrase.rename contextMap).admitted = true :=
  (Ch.Syntax.Core.Phrase.admitted_rename phrase contextMap).trans hp

theorem pure_weaken {context : Ch.Syntax.Core.Ctx} {judgment : Ch.Syntax.Core.Judgment}
    (bound : Ch.Syntax.Type.Ty) (phrase : Ch.Syntax.Core.Phrase context judgment)
    (hp : phrase.admitted = true) :
    (phrase.weaken bound).admitted = true :=
  (Ch.Syntax.Core.Phrase.admitted_rename phrase _).trans hp

theorem pure_lam {ctx : Ch.Syntax.Core.Ctx} {arg res : Ch.Syntax.Type.Ty}
    {body : Ch.Syntax.Core.Phrase (arg :: ctx) (.val res)}
    (ha : arg.total = true) (hr : res.total = true) (hb : body.admitted = true) :
    (Ch.Syntax.Core.Phrase.lam body).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, Bool.and_eq_true_iff.mpr ⟨hr, hb⟩⟩

theorem pure_app {ctx : Ch.Syntax.Core.Ctx} {arg res : Ch.Syntax.Type.Ty}
    {fn : Ch.Syntax.Core.Val ctx (.arrow arg res)} {a : Ch.Syntax.Core.Val ctx arg}
    (hf : fn.admitted = true) (ha : a.admitted = true) :
    (Ch.Syntax.Core.Phrase.app fn a).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hf, ha⟩

theorem pure_ite {ctx : Ch.Syntax.Core.Ctx} {res : Ch.Syntax.Type.Ty}
    {c : Ch.Syntax.Core.Val ctx .bool} {t e : Ch.Syntax.Core.Val ctx res}
    (hc : c.admitted = true) (ht : t.admitted = true) (he : e.admitted = true) :
    (Ch.Syntax.Core.Phrase.ite c t e).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hc, Bool.and_eq_true_iff.mpr ⟨ht, he⟩⟩

theorem pure_valueSumCases {ctx : Ch.Syntax.Core.Ctx} {left right res : Ch.Syntax.Type.Ty}
    {s : Ch.Syntax.Core.Val ctx (.sum left right)}
    {l : Ch.Syntax.Core.Val (left :: ctx) res} {r : Ch.Syntax.Core.Val (right :: ctx) res}
    (hs : s.admitted = true) (hl : l.admitted = true) (hr : r.admitted = true) :
    (Ch.Syntax.Core.Phrase.valueSumCases s l r).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hs, Bool.and_eq_true_iff.mpr ⟨hl, hr⟩⟩

theorem pure_binary {ctx : Ch.Syntax.Core.Ctx} {left right res : Ch.Syntax.Type.Ty}
    (op : Ch.Syntax.Core.BinaryOp left right res)
    {first : Ch.Syntax.Core.Val ctx left} {second : Ch.Syntax.Core.Val ctx right}
    (hf : first.admitted = true) (hs : second.admitted = true) :
    (Ch.Syntax.Core.Phrase.binary op first second).admitted = true :=
  Bool.and_eq_true_iff.mpr ⟨hf, hs⟩

def admitsDepth : Nat := 64

partial def hasSubstTerm (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isConstOf ``Ch.Syntax.Core.Phrase.subst ||
    sub.isConstOf ``Ch.Syntax.Core.Phrase.call ||
    sub.isConstOf ``Ch.Syntax.Binding.Substitution.push ||
    sub.isConstOf ``Ch.Syntax.Core.Var.rec).isSome

def registeredProof? (function : Expr) : MetaM (Option Expr) := do
  let function := (← instantiateMVars function).consumeMData
  if let some head ← Density.Registry.termHead? function then
    for entry in ← Density.Registry.consultFor .admission head do
      let fact ← mkConstWithFreshMVarLevels entry.declName
      let (arguments, _, conclusion) ← forallMetaTelescope (← inferType fact)
      let some (_, left, _) := (← whnfR conclusion).eq? | continue
      if left.isAppOfArity ``Ch.Syntax.Core.Phrase.admitted 3 then
        if ← isDefEq left.appArg! function then
          let fact ← instantiateMVars (mkAppN fact arguments)
          unless fact.hasExprMVar do
            return some fact
  return none

def calleeAdmittedProof? (function : Expr) : MetaM (Option Expr) := do
  let function := (← instantiateMVars function).consumeMData
  if let some proof ← registeredProof? function then return some proof
  if let .const (.str pre base) _ := function then
    for cand in #[Name.str (Name.str pre base) "pure", Name.str pre (base ++ "_pure")] do
      if (← getEnv).contains cand then
        try
          let fact ← mkConstWithFreshMVarLevels cand
          let (arguments, _, conclusion) ← forallMetaTelescope (← inferType fact)
          let targetFn? :=
            if conclusion.isAppOfArity ``Ch.Syntax.Core.Pure 3 then
              some (conclusion.getArg! 2)
            else if let some (_, left, right) := conclusion.eq? then
              if left.isAppOfArity ``Ch.Syntax.Core.Phrase.admitted 3 && right.consumeMData.isConstOf ``Bool.true then
                some left.appArg!
              else none
            else none
          if let some targetFn := targetFn? then
            if ← isDefEq targetFn function then
              let fact ← instantiateMVars (mkAppN fact arguments)
              unless fact.hasExprMVar do
                return some fact
        catch _ => pure ()
  if function.hasFVar || function.hasMVar || function.hasLevelParam then
    return none
  let fnType ← whnfR (← inferType function)
  unless fnType.isAppOfArity ``Ch.Syntax.Core.Phrase 2 do return none
  let adm := mkApp3 (mkConst ``Ch.Syntax.Core.Phrase.admitted)
    (fnType.getArg! 0) (fnType.getArg! 1) function
  try
    let eqTp ← mkEq adm (mkConst ``Bool.true)
    let names ← getDeclNGen
    try
      setDeclNGen { names with namePrefix := names.namePrefix ++ `_pure }
      return some (← RePPL.Meta.Kernel.kernelEquation eqTp)
    finally
      setDeclNGen names
  catch _ => return none

def reflTrueEq? (expr : Expr) : MetaM (Option Expr) := do
  let eqTp ← mkEq expr (mkConst ``Bool.true)
  match Kernel.whnf (← getEnv) (← getLCtx) expr with
  | .ok (.const ``Bool.true _) =>
      return some (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) eqTp)
  | _ => return none

mutual

partial def proveAdmitted? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, phrase => do
      let phrase ← instantiateMVars phrase
      let phrase := phrase.consumeMData
      let env ← getEnv
      let phrase ←
        if phrase.getAppFn.constName?.any fun n =>
            (env.find? n matches some (.recInfo _)) then
          whnfCore phrase
        else pure phrase
      match ← Ch.Surface.Program.Layer.PhraseLayer.peel? phrase with
      | some (.subst substitution, function) =>
          let some admits ← admitsProof? fuel substitution | return none
          let some fnPure ← calleeAdmittedProof? function | return none
          return some (← mkAppM ``Ch.Syntax.Core.Phrase.admitted_subst #[function, admits, fnPure])
      | some (.rename contextMap, inner) =>
          let some hp ← proveAdmitted? fuel inner | return none
          return some (← mkAppM ``pure_rename #[inner, contextMap, hp])
      | some (.weaken _ bound, inner) =>
          let some hp ← proveAdmitted? fuel inner | return none
          return some (← mkAppM ``pure_weaken #[bound, inner, hp])
      | none => pure ()
      if !hasSubstTerm phrase then
        let phType ← whnfR (← inferType phrase)
        if phType.isAppOfArity ``Ch.Syntax.Core.Phrase 2 then
          let adm := mkApp3 (mkConst ``Ch.Syntax.Core.Phrase.admitted)
            (phType.getArg! 0) (phType.getArg! 1) phrase
          if let some pf ← reflTrueEq? adm then
            return some pf
      match phrase.getAppFnArgs with
      | (``Ch.Syntax.Core.Phrase.var, #[ctx, ty, v]) =>
          let some ht ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) ty) | return none
          return some (mkAppN (mkConst ``pure_var) #[ctx, ty, v, ht])
      | (``Ch.Syntax.Core.Phrase.unit, #[ctx]) =>
          return some (mkApp (mkConst ``pure_unit) ctx)
      | (``Ch.Syntax.Core.Phrase.literal, #[ctx, ty, form, value]) =>
          return some (mkAppN (mkConst ``pure_literal) #[ctx, ty, form, value])
      | (``Ch.Syntax.Core.Phrase.pair, #[ctx, left, right, first, second]) =>
          let some pf₁ ← proveAdmitted? fuel first | return none
          let some pf₂ ← proveAdmitted? fuel second | return none
          return some (mkAppN (mkConst ``pure_pair) #[ctx, left, right, first, second, pf₁, pf₂])
      | (``Ch.Syntax.Core.Phrase.projectFirst, #[ctx, left, right, child]) =>
          let some hc ← proveAdmitted? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pure_projectFirst) #[ctx, left, right, child, hl, hr, hc])
      | (``Ch.Syntax.Core.Phrase.projectSecond, #[ctx, left, right, child]) =>
          let some hc ← proveAdmitted? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pure_projectSecond) #[ctx, left, right, child, hl, hr, hc])
      | (``Ch.Syntax.Core.Phrase.inl, #[ctx, left, right, child]) =>
          let some hc ← proveAdmitted? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pure_inl) #[ctx, left, right, child, hl, hr, hc])
      | (``Ch.Syntax.Core.Phrase.inr, #[ctx, left, right, child]) =>
          let some hc ← proveAdmitted? fuel child | return none
          let some hl ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) left) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) right) | return none
          return some (mkAppN (mkConst ``pure_inr) #[ctx, left, right, child, hl, hr, hc])
      | (``Ch.Syntax.Core.Phrase.lam, #[ctx, arg, res, body]) =>
          let some ha ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) arg) | return none
          let some hr ← reflTrueEq? (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) res) | return none
          let some hb ← proveAdmitted? fuel body | return none
          return some (mkAppN (mkConst ``pure_lam) #[ctx, arg, res, body, ha, hr, hb])
      | (``Ch.Syntax.Core.Phrase.app, #[ctx, arg, res, fn, a]) =>
          let some hf ← proveAdmitted? fuel fn | return none
          let some ha ← proveAdmitted? fuel a | return none
          return some (mkAppN (mkConst ``pure_app) #[ctx, arg, res, fn, a, hf, ha])
      | (``Ch.Syntax.Core.Phrase.ite, #[ctx, res, c, t, e]) =>
          let some hc ← proveAdmitted? fuel c | return none
          let some ht ← proveAdmitted? fuel t | return none
          let some he ← proveAdmitted? fuel e | return none
          return some (mkAppN (mkConst ``pure_ite) #[ctx, res, c, t, e, hc, ht, he])
      | (``Ch.Syntax.Core.Phrase.valueSumCases, #[ctx, left, right, res, s, l, r]) =>
          let some hs ← proveAdmitted? fuel s | return none
          let some hl ← proveAdmitted? fuel l | return none
          let some hr ← proveAdmitted? fuel r | return none
          return some (mkAppN (mkConst ``pure_valueSumCases) #[ctx, left, right, res, s, l, r, hs, hl, hr])
      | (``Ch.Syntax.Core.Phrase.unary, #[ctx, arg, res, op, child]) =>
          let some hc ← proveAdmitted? fuel child | return none
          return some (mkAppN (mkConst ``pure_unary) #[ctx, arg, res, op, child, hc])
      | (``Ch.Syntax.Core.Phrase.binary, #[ctx, left, right, res, op, first, second]) =>
          let some pf₁ ← proveAdmitted? fuel first | return none
          let some pf₂ ← proveAdmitted? fuel second | return none
          return some (mkAppN (mkConst ``pure_binary) #[ctx, left, right, res, op, first, second, pf₁, pf₂])
      | _ => registeredProof? phrase

partial def admitsAssignmentProof? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, assign =>
      match assign.consumeMData.getAppFnArgs with
      | (``Ch.Syntax.Binding.Assignment.nil, #[target]) =>
          return some (← mkAppOptM ``Ch.Syntax.Binding.Assignment.admits_nil #[target])
      | (``Ch.Syntax.Binding.Assignment.id, #[target]) =>
          return some (← mkAppOptM ``Ch.Syntax.Binding.Assignment.admits_id #[target])
      | (``Ch.Syntax.Binding.Assignment.base, #[target, source, images]) => do
          let some inner ← admitsProof? fuel images | return none
          return some (← mkAppOptM ``Ch.Syntax.Binding.Assignment.admits_base
            #[source, target, images, inner])
      | (``Ch.Syntax.Binding.Assignment.cons, #[target, bound, source, value, rest]) => do
          let some valPf ← proveAdmitted? fuel value | return none
          let some tailPf ← admitsAssignmentProof? fuel rest | return none
          let total ← mkEq (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
          return some (← mkAppOptM ``Ch.Syntax.Binding.Assignment.admits_cons
            #[source, target, bound, value, rest, Expr.lam `total total valPf .default, tailPf])
      | _ => return none

partial def admitsProof? : Nat → Expr → MetaM (Option Expr)
  | 0, _ => return none
  | fuel + 1, substitution =>
      do
        let core := Density.Registry.substitutionCore substitution
        match core.getAppFnArgs with
        | (``Ch.Syntax.Binding.Substitution.empty, #[target]) =>
            return some (← mkAppOptM ``Ch.Syntax.Binding.Substitution.empty_admits #[target])
        | (``Ch.Syntax.Binding.Substitution.id, #[target]) =>
            return some (← mkAppOptM ``Ch.Syntax.Binding.Substitution.id_admits #[target])
        | (``Ch.Syntax.Binding.Assignment.substitution, #[_, _, assign]) =>
            admitsAssignmentProof? fuel assign
        | (``Ch.Syntax.Binding.Substitution.lift, #[source, target, bound, inner]) =>
            let some admits ← admitsProof? fuel inner | return none
            return some (← mkAppOptM ``Ch.Syntax.Binding.Substitution.Admits.lift
              #[source, target, bound, inner, admits])
        | (``Ch.Syntax.Binding.Substitution.rename, #[source, middle, target, inner, contextMap]) =>
            let some admits ← admitsProof? fuel inner | return none
            return some (← mkAppOptM ``substitution_admits_rename
              #[some source, some middle, some target, some inner, some contextMap, some admits])
        | (``Ch.Syntax.Binding.Substitution.comp, #[_, _, _, first, second]) =>
            let (some firstAdmits, some secondAdmits) ←
                pure (← admitsProof? fuel first, ← admitsProof? fuel second)
              | return none
            return some (← mkAppM ``Ch.Syntax.Binding.Substitution.Admits.comp #[firstAdmits, secondAdmits])
        | (``Ch.Syntax.Binding.Substitution.single, #[context, bound, replacement]) =>
            let some repPf ← proveAdmitted? fuel replacement | return none
            let total ← mkEq (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
            return some (← mkAppOptM ``Ch.Syntax.Binding.Substitution.Admits.single
              #[context, bound, replacement, Expr.lam `total total repPf .default])
        | (``Ch.Syntax.Binding.Substitution.push, #[source, target, bound, rest, replacement]) =>
            let some restAdmits ← admitsProof? fuel rest | return none
            let some repPf ← proveAdmitted? fuel replacement | return none
            let total ← mkEq (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) bound) (mkConst ``Bool.true)
            return some (← mkAppOptM ``substitution_admits_push
              #[source, target, bound, rest, replacement, restAdmits, Expr.lam `total total repPf .default])
        | _ =>
            let subTy ← whnfR (← inferType core)
            if let .forallE _ _ body _ := subTy then
              if let .forallE _ varTy retTy _ := ← whnfR body then
                let varTy ← whnfR varTy
                if varTy.isAppOfArity ``Ch.Syntax.Core.Var 2 then
                  let srcCtx ← whnfR (varTy.getArg! 0)
                  if srcCtx.isAppOfArity ``List.nil 1 then
                    return some (← mkAppM ``substitution_admits_empty #[core])
                  if let (``List.cons, #[_, headTy, restCtx]) := srcCtx.getAppFnArgs then
                    let retTy ← whnfR retTy
                    if retTy.isAppOfArity ``Ch.Syntax.Core.Phrase 2 then
                      let tgtCtx := retTy.getArg! 0
                      let headVal ← whnfCore (mkApp2 core headTy
                        (mkApp2 (mkConst ``Ch.Syntax.Core.Var.head) restCtx headTy))
                      let some hHead ← proveAdmitted? fuel headVal | return none
                      let total ← mkEq (mkApp (mkConst ``Ch.Syntax.Type.Ty.total) headTy) (mkConst ``Bool.true)
                      let tailSub ← withLocalDecl `ty .implicit (mkConst ``Ch.Syntax.Type.Ty) fun ty =>
                        withLocalDeclD `v (mkApp2 (mkConst ``Ch.Syntax.Core.Var) restCtx ty) fun v => do
                          let body ← whnfCore (mkApp2 core ty
                            (mkApp4 (mkConst ``Ch.Syntax.Core.Var.tail) restCtx ty headTy v))
                          mkLambdaFVars #[ty, v] body
                      let some hTail ← admitsProof? fuel tailSub | return none
                      return some (← mkAppOptM ``substitution_admits_cons
                        #[some headTy, some restCtx, some tgtCtx, some core,
                          some (Expr.lam `total total hHead .default), some hTail])
            return none

end

end RePPL.Inference.Density.Admission
