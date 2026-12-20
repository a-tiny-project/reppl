module

public import RePPL.Inference.ADEV.Reverse.Plan
public import RePPL.Inference.Derive.Assign
public import Lean.Elab.Tactic.Basic
public meta import RePPL.Inference.Derive.Assign

@[expose] public section

set_option compiler.relaxedMetaCheck true

set_option autoImplicit false

/-! Reverse-mode `derive` site fold and syntax-directed proof builders.

Discharges `ExactReversePremise` (for `GradientAnswer`), `StagedReversePremise`
(for `StagedAnswer` / `LineUnbiasedGradientAnswer`), and `Request.Regular` (for
`UnbiasedGradientAnswer`) bottom-up without kernel unfolding of `unzipVal?` or
`AdmissibleVia`.

Intermediate site constructions (`ValueSplit`, `ValDiff`, `AdmissibleAll`,
`PosVal`, `NonnegVal`) are cached by premise (`context × value`, with
definitional fallback for equivalent expressions), repeated value subtrees and
sequential `SplitBuilt`/`CodeExpectation` sites are bound with local `let`s,
and closed `Prop` certificates are hoisted via `mkAuxLemma` so elaboration and
kernel checking stay linear under the `200,000 kHb` synchronous heartbeat cap. -/

namespace RePPL.Inference.Derive.Reverse

open Lean Elab Tactic Meta
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Inference.ADEV.Reverse.Plan

/-! ### Proof-term helper lemmas -/

theorem and_pure {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true :=
  Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem pure_cast {context : Ctx} {ty : Ty} (val : Val context ty) (h : Pure val) : Pure val :=
  h

theorem posVal_cast {context : Ctx} {d : Domain} (val : Val context (.real d)) (p : Pure val)
    (h : RePPL.Inference.ADEV.Reverse.Regular.PosVal val p) :
    RePPL.Inference.ADEV.Reverse.Regular.PosVal val p :=
  h

theorem nonnegVal_cast {context : Ctx} {d : Domain} (val : Val context (.real d)) (p : Pure val)
    (h : RePPL.Inference.ADEV.Reverse.Regular.NonnegVal val p) :
    RePPL.Inference.ADEV.Reverse.Regular.NonnegVal val p :=
  h

theorem admissibleAll_cast {context : Ctx} {ty : Ty} (val : Val context ty) (p : Pure val)
    (h : AdmissibleAll val p) : AdmissibleAll val p :=
  h

theorem valDiff_cast {context : Ctx} {ty : Ty} (val : Val context ty) (p : Pure val)
    (h : RePPL.Inference.ADEV.Reverse.Regular.ValDiff val p) :
    RePPL.Inference.ADEV.Reverse.Regular.ValDiff val p :=
  h

theorem valConstIn_cast {context : Ctx} {ty : Ty}
    (val : Val context ty)
    (envOf : RePPL.Ch.Carrier.Domain.DomainReal →
      Env RePPL.Ch.Carrier.Base.base context)
    (p : Pure val) (h : ValConstIn envOf val p) :
    ValConstIn envOf val p :=
  h

theorem valAffineIn_cast {context : Ctx} {d : Domain}
    (val : Val context (.real d))
    (envOf : RePPL.Ch.Carrier.Domain.DomainReal →
      Env RePPL.Ch.Carrier.Base.base context)
    (p : Pure val) (h : ValAffineIn envOf val p) :
    ValAffineIn envOf val p :=
  h

theorem valQuadIn_cast {context : Ctx} {d : Domain}
    (val : Val context (.real d))
    (envOf : RePPL.Ch.Carrier.Domain.DomainReal →
      Env RePPL.Ch.Carrier.Base.base context)
    (p : Pure val) (h : ValQuadIn envOf val p) :
    ValQuadIn envOf val p :=
  h

theorem affineAt_pair_of_affine_const {context : Ctx}
    {envOf : RePPL.Ch.Carrier.Domain.DomainReal → Env RePPL.Ch.Carrier.Base.base context}
    {meanVal : Val context (.real .all)} {varVal : Val context (.real .positive)}
    {pM : Pure meanVal} {pV : Pure varVal} {pPair : Pure (Phrase.pair meanVal varVal)}
    (hMean : ValAffineIn envOf meanVal pM)
    (hVar : ValConstIn envOf varVal pV)
    (d2 : RePPL.Ch.Carrier.Domain.DomainReal) :
    RePPL.Inference.ADEV.Reverse.Envelope.Quadratic.AffineIn fun d1 =>
      RePPL.Distributions.Normal.Affine.affineAt
        ((Phrase.pair meanVal varVal).eval RePPL.Ch.Carrier.Base.base pPair (envOf d1)) d2 := by
  refine (ValAffineIn.affineAt_affine_const
    (v := varVal.eval RePPL.Ch.Carrier.Base.base pV
      (envOf Probability.Real.Construction.Dedekind.zero)) hMean d2).congr fun d1 => ?_
  simp only [phrase_eval]
  exact congrArg (fun v => RePPL.Distributions.Normal.Affine.affineAt
    (meanVal.eval RePPL.Ch.Carrier.Base.base pM (envOf d1), v) d2) (hVar d1).symm

theorem ratDiv_pos {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (0 : Rat) < (OfNat.ofNat n : Rat) / (OfNat.ofNat d : Rat) :=
  Rat.mul_pos (Rat.natCast_pos.mpr hn) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hd))

theorem firstOrderCtx_tail {context : Ctx} {bound : Ty}
    (h : RePPL.Ch.Carrier.Space.FirstOrderContext (bound :: context)) :
    RePPL.Ch.Carrier.Space.FirstOrderContext context :=
  h.2

theorem trackedCtx_nil : RePPL.Inference.ADEV.Reverse.Staging.TrackedCtx [] :=
  trivial

theorem trackedCtx_cons {context : Ctx} {bound : Ty}
    (hHead : RePPL.Inference.ADEV.Reverse.Staging.Tracked bound)
    (hTail : RePPL.Inference.ADEV.Reverse.Staging.TrackedCtx context) :
    RePPL.Inference.ADEV.Reverse.Staging.TrackedCtx (bound :: context) :=
  ⟨hHead, hTail⟩

theorem ctxFree_nil : RePPL.Inference.ADEV.Reverse.Interface.SumFree
    (RePPL.Inference.ADEV.Reverse.Staging.ctxTy []) :=
  .unit

theorem ctxFree_cons {context : Ctx} {bound : Ty}
    (hHead : RePPL.Inference.ADEV.Reverse.Interface.SumFree bound)
    (hTail : RePPL.Inference.ADEV.Reverse.Interface.SumFree
      (RePPL.Inference.ADEV.Reverse.Staging.ctxTy context)) :
    RePPL.Inference.ADEV.Reverse.Interface.SumFree
      (RePPL.Inference.ADEV.Reverse.Staging.ctxTy (bound :: context)) :=
  .product hHead hTail

theorem tracked_unit : RePPL.Inference.ADEV.Reverse.Staging.Tracked .unit := trivial
theorem tracked_bool : RePPL.Inference.ADEV.Reverse.Staging.Tracked .bool := trivial
theorem tracked_atom : RePPL.Inference.ADEV.Reverse.Staging.Tracked .atom := trivial
theorem tracked_nat : RePPL.Inference.ADEV.Reverse.Staging.Tracked .nat := trivial
theorem tracked_real (d : Domain) : RePPL.Inference.ADEV.Reverse.Staging.Tracked (.real d) := trivial
theorem tracked_index (s : Shape) : RePPL.Inference.ADEV.Reverse.Staging.Tracked (.index s) := trivial

theorem tracked_product {l r : Ty}
    (hL : RePPL.Inference.ADEV.Reverse.Staging.Tracked l)
    (hR : RePPL.Inference.ADEV.Reverse.Staging.Tracked r) :
    RePPL.Inference.ADEV.Reverse.Staging.Tracked (.product l r) :=
  ⟨hL, hR⟩

theorem tracked_tensor (s : Shape) {e : Ty}
    (hE : RePPL.Inference.ADEV.Reverse.Staging.Tracked e) :
    RePPL.Inference.ADEV.Reverse.Staging.Tracked (.tensor s e) :=
  hE

theorem tracked_fst {l r : Ty}
    (h : RePPL.Inference.ADEV.Reverse.Staging.Tracked (.product l r)) :
    RePPL.Inference.ADEV.Reverse.Staging.Tracked l :=
  h.1

theorem tracked_snd {l r : Ty}
    (h : RePPL.Inference.ADEV.Reverse.Staging.Tracked (.product l r)) :
    RePPL.Inference.ADEV.Reverse.Staging.Tracked r :=
  h.2

theorem tracked_of_tensor {s : Shape} {e : Ty}
    (h : RePPL.Inference.ADEV.Reverse.Staging.Tracked (.tensor s e)) :
    RePPL.Inference.ADEV.Reverse.Staging.Tracked e :=
  h

theorem alongRelated_of_forall_env {context : Ctx}
    {domain : Env RePPL.Ch.Carrier.Base.base context → Prop}
    {P : Env RePPL.Ch.Carrier.Base.base context → Prop}
    (h : ∀ env, P env) :
    RePPL.Inference.ADEV.Rules.AlongRelated context domain (fun curve _ => ∀ step, P (curve step)) .two :=
  fun curve _ _ _ step => h (curve step)

theorem foInterp_ret {context : Ctx} {ty : Ty}
    (e : RePPL.Ch.Carrier.Space.FirstOrderContext context) (o : RePPL.Ch.Syntax.FirstOrder ty)
    (v : Val context ty) (hv : Pure v) :
    RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.ret v) :=
  RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.ret hv

theorem foInterp_lift {context : Ctx} {ty : Ty}
    {e : RePPL.Ch.Carrier.Space.FirstOrderContext context} {o : RePPL.Ch.Syntax.FirstOrder ty}
    {p : Code context .prob ty}
    (h : RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o p) :
    RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.lift p) :=
  h.lift

theorem foInterp_bind {context : Ctx} {left right : Grade} {first ty : Ty}
    {e : RePPL.Ch.Carrier.Space.FirstOrderContext context}
    {a : RePPL.Ch.Syntax.FirstOrder first} {o : RePPL.Ch.Syntax.FirstOrder ty}
    {src : Code context left first} {body : Code (first :: context) right ty}
    (hs : RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e a src)
    (hb : RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation
      (RePPL.Ch.Carrier.Space.FirstOrderContext.cons a e) o body) :
    RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.bind src body) :=
  hs.bind hb

theorem foInterp_gaussian {context : Ctx}
    (e : RePPL.Ch.Carrier.Space.FirstOrderContext context)
    (arg : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (ev : RePPL.Ch.Meaning.Measurable.ValueEvidence e
      RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg) :
    RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.real .all)
      (Phrase.subst RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian
        (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg)) :=
  RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst e
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg)
    (fun v => RePPL.Ch.Meaning.Safe.of_pure
      ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable e arg ev).pure v) _)

theorem foInterp_categorical {context : Ctx} (count : Nat) [NeZero count]
    (e : RePPL.Ch.Carrier.Space.FirstOrderContext context)
    (weights : Val context (.tensor [count] (.real .nonneg)))
    (hw : Pure weights) :
    RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation e (.index [count])
      (RePPL.Distributions.Categorical.Code.code count weights) :=
  RePPL.Distributions.Categorical.Call.callInterpretation (environment := e) count
    ⟨hw, RePPL.Ch.Meaning.Measurable.Evidence.valueMeasurable _ _ _ _⟩

def realCarrierExpr : Expr :=
  mkConst ``RePPL.Ch.Carrier.Domain.DomainReal

def isDefEqSafe (a b : Expr) : MetaM Bool :=
  withoutModifyingState (withNewMCtxDepth (isDefEq a b))

/-! ### Context and premise-keyed cache state -/

/-- Typing, first-order, tracking, and sum-free metadata for a Church context. -/
structure CtxInfo where
  ctx : Expr
  fo : Expr
  tracked : Expr
  free : Expr
  parent? : Option (Expr × Expr × Expr × Expr × CtxInfo) := none

/-- Cached reverse-mode `ValueSplit` site entry keyed by `(context, value)`. -/
structure ValueSiteEntry where
  val : Expr
  ty : Expr
  pureProof : Expr
  tracked : Expr
  split : Expr

/-- Premise-keyed cache shared across all value and code sites of one derivation. -/
structure ReverseState where
  peeledVals : Std.HashMap Expr Expr := {}
  pures : Std.HashMap (Expr × Expr) Expr := {}
  valSplits : Std.HashMap (Expr × Expr) ValueSiteEntry := {}
  valDiffs : Std.HashMap (Expr × Expr) Expr := {}
  admissibles : Std.HashMap (Expr × Expr) Expr := {}
  posVals : Std.HashMap (Expr × Expr) Expr := {}
  nonnegVals : Std.HashMap (Expr × Expr) Expr := {}
  auxCount : Nat := 0
  failMsg? : Option MessageData := none

abbrev ReverseM := StateRefT ReverseState MetaM

def noteFailure (msg : MessageData) : ReverseM Unit := do
  modify fun st =>
    match st.failMsg? with
    | some _ => st
    | none => { st with failMsg? := some msg }

def failWith {α : Type} (msg : MessageData) : ReverseM (Option α) := do
  noteFailure msg
  return none

/-- Hoist a closed `Prop` proof under an explicit expected type `expectedType`
via `mkAuxLemma` so downstream applications see the exact syntactic head. -/
def hoistPropAs (tag : String) (expectedType proof : Expr) : ReverseM Expr := do
  let proof ← instantiateMVars proof
  let expectedType ← instantiateMVars expectedType
  if expectedType.hasFVar || expectedType.hasMVar || expectedType.hasLevelParam ||
      proof.hasFVar || proof.hasMVar || proof.hasLevelParam then
    return proof
  unless ← isProp expectedType do
    return proof
  let st ← get
  set { st with auxCount := st.auxCount + 1 }
  let name ← mkAuxLemma [] expectedType proof
    (kind? := some (`_reverse_aux ++ Name.mkSimple s!"{tag}_{st.auxCount}")) (cache := false)
  return mkConst name

/-- Hoist a closed `Prop` proof via `mkAuxLemma` so repeated uses and
downstream checks never re-check the proof body. -/
def hoistProp (tag : String) (proof : Expr) : ReverseM Expr := do
  let proof ← instantiateMVars proof
  let propType ← instantiateMVars (← inferType proof)
  hoistPropAs tag propType proof

/-- Look up a cached `ValueSiteEntry` by `(context, value)` in O(1). -/
def lookupValSplit? (ctx val : Expr) : ReverseM (Option ValueSiteEntry) := do
  return (← get).valSplits.get? (ctx, val)

/-- Record a `ValueSiteEntry` under both its original and unfolded premise keys. -/
def recordValSplit (ctx origVal peeledVal : Expr) (entry : ValueSiteEntry) : ReverseM Unit := do
  modify fun st =>
    let m := st.valSplits.insert (ctx, origVal) entry
    let m := if origVal == peeledVal then m else m.insert (ctx, peeledVal) entry
    { st with valSplits := m }

/-! ### Type metadata builders -/

/-- Build `(FirstOrder ty, Tracked ty, SumFree ty)` structurally on sum-free
first-order Church types. -/
def buildTyMeta : Nat → Expr → MetaM (Option (Expr × Expr × Expr))
  | 0, _ => return none
  | fuel + 1, ty => do
      let ty ← whnfR (← instantiateMVars ty)
      match ty.consumeMData.getAppFnArgs with
      | (``Ty.unit, #[]) =>
          return some (mkConst ``RePPL.Ch.Syntax.FirstOrder.unit,
            mkConst ``tracked_unit,
            mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.unit)
      | (``Ty.bool, #[]) =>
          return some (mkConst ``RePPL.Ch.Syntax.FirstOrder.bool,
            mkConst ``tracked_bool,
            mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.bool)
      | (``Ty.atom, #[]) =>
          return some (mkConst ``RePPL.Ch.Syntax.FirstOrder.atom,
            mkConst ``tracked_atom,
            mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.atom)
      | (``Ty.nat, #[]) =>
          return some (mkConst ``RePPL.Ch.Syntax.FirstOrder.nat,
            mkConst ``tracked_nat,
            mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.nat)
      | (``Ty.real, #[dom]) =>
          return some (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) dom,
            mkApp (mkConst ``tracked_real) dom,
            mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real) dom)
      | (``Ty.index, #[shape]) =>
          return some (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape,
            mkApp (mkConst ``tracked_index) shape,
            mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape)
      | (``Ty.product, #[l, r]) => do
          let some (foL, trL, frL) ← buildTyMeta fuel l | return none
          let some (foR, trR, frR) ← buildTyMeta fuel r | return none
          let fo ← mkAppM ``RePPL.Ch.Syntax.FirstOrder.product #[foL, foR]
          let tr ← mkAppM ``tracked_product #[trL, trR]
          let fr ← mkAppM ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.product #[frL, frR]
          return some (fo, tr, fr)
      | (``Ty.tensor, #[shape, elem]) => do
          let some (foE, trE, frE) ← buildTyMeta fuel elem | return none
          let fo ← mkAppM ``RePPL.Ch.Syntax.FirstOrder.tensor #[shape, foE]
          let tr ← mkAppM ``tracked_tensor #[shape, trE]
          let fr ← mkAppM ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.tensor #[shape, frE]
          return some (fo, tr, fr)
      | _ => return none

/-- Extend `CtxInfo` with one new binder at the head. -/
def CtxInfo.cons (info : CtxInfo) (bound boundFO boundTracked boundFree : Expr) :
    MetaM CtxInfo := do
  let tyConst := mkConst ``Ty
  let ctx := mkApp3 (mkConst ``List.cons [Level.zero]) tyConst bound info.ctx
  let fo ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons #[boundFO, info.fo]
  let tracked ← mkAppM ``trackedCtx_cons #[boundTracked, info.tracked]
  let free ← mkAppM ``ctxFree_cons #[boundFree, info.free]
  return { ctx, fo, tracked, free, parent? := some (bound, boundFO, boundTracked, boundFree, info) }

/-- Build the root single-parameter `CtxInfo` for a Euclidean parameter type. -/
def rootCtxInfo (ty euclidean : Expr) : MetaM CtxInfo := do
  let tyConst := mkConst ``Ty
  let nilCtx := mkApp (mkConst ``List.nil [Level.zero]) tyConst
  let nilInfo : CtxInfo := {
    ctx := nilCtx
    fo := mkConst ``RePPL.Ch.Carrier.Space.FirstOrderContext.nil
    tracked := mkConst ``trackedCtx_nil
    free := mkConst ``ctxFree_nil
    parent? := none
  }
  let ctx := mkApp3 (mkConst ``List.cons [Level.zero]) tyConst ty nilCtx
  let fo ← mkAppM ``RePPL.Inference.ADEV.Requests.Directional.Euclidean.parameter_context #[euclidean]
  let tracked ← mkAppM ``RePPL.Inference.ADEV.Requests.Directional.Euclidean.trackedCtx #[euclidean]
  let reals ← mkAppM ``RePPL.Inference.ADEV.Requests.Directional.Euclidean.reals #[euclidean]
  let tyFree ← mkAppM ``RePPL.Inference.ADEV.Reverse.Interface.Reals.sumFree #[reals]
  let tyFO ← mkAppM ``RePPL.Inference.ADEV.Requests.Directional.Euclidean.firstOrder #[euclidean]
  let tyTr ← mkAppM ``RePPL.Inference.ADEV.Requests.Directional.Euclidean.tracked #[euclidean]
  let free ← mkAppM ``ctxFree_cons #[tyFree, mkConst ``ctxFree_nil]
  return { ctx, fo, tracked, free, parent? := some (ty, tyFO, tyTr, tyFree, nilInfo) }

/-- Extract the result Church type `ty` from `Val ctx ty`. -/
def valTy? (val : Expr) : MetaM (Option Expr) := do
  let t ← whnfR (← inferType val)
  match t.consumeMData.getAppFnArgs with
  | (``Phrase, #[_, judg]) =>
      let judg ← whnfR judg
      match judg.consumeMData.getAppFnArgs with
      | (``Judgment.val, #[ty]) => return some ty
      | _ => return none
  | _ => return none

/-- Extract `(grade, ty)` from `Code ctx grade ty`. -/
def codeInfo? (code : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let t ← whnfR (← inferType code)
  match t.consumeMData.getAppFnArgs with
  | (``Phrase, #[ctx, judg]) =>
      let judg ← whnfR judg
      match judg.consumeMData.getAppFnArgs with
      | (``Judgment.code, #[grade, ty]) => return some (ctx, grade, ty)
      | _ => return none
  | _ => return none

/-! ### Controlled phrase peeling (preserving `recompute` and `weaken`) -/

/-- Head names that are terminal phrase forms and must not be unfolded during peeling. -/
def valStopHeads : Array Name := #[
  ``Phrase.var,
  ``Phrase.unit,
  ``Phrase.atomEq,
  ``Phrase.indexEq,
  ``Phrase.literal,
  ``Phrase.pair,
  ``Phrase.projectFirst,
  ``Phrase.projectSecond,
  ``Phrase.valueSumCases,
  ``Phrase.lam,
  ``Phrase.app,
  ``Phrase.ite,
  ``Phrase.nullary,
  ``Phrase.unary,
  ``Phrase.binary,
  ``Phrase.reduce,
  ``Phrase.tabulate,
  ``Phrase.tensorIndex,
  ``Phrase.dotGeneral,
  ``Phrase.scatterAdd,
  ``Phrase.rename,
  ``Phrase.weaken,
  ``RePPL.Ch.Surface.Derived.Recompute.recompute
]

/-- Unfold aliases, `letVal`, `Val.*` surface helpers, and user `ch def` values
until reaching a core `Phrase` constructor, `Phrase.weaken`, or `recompute`. -/
def peelVal : Nat → Expr → MetaM Expr
  | 0, e => instantiateMVars e
  | fuel + 1, e => do
      let e := (← instantiateMVars e).consumeMData
      match e with
      | .letE _ _ v b _ => peelVal fuel (b.instantiate1 v)
      | _ =>
          let e := e.headBeta
          if let some name := e.getAppFn.constName? then
            if valStopHeads.contains name then
              return e
            if let some unfolded ← unfoldDefinition? e then
              return ← peelVal fuel unfolded
          return e

/-- Premise-keyed cached wrapper over `peelVal`. -/
def peelValCached (fuel : Nat) (e : Expr) : ReverseM Expr := do
  let e ← instantiateMVars e
  if let some cached := (← get).peeledVals.get? e then
    return cached
  let res ← peelVal fuel e
  modify fun st => { st with peeledVals := st.peeledVals.insert e res }
  return res

/-- Head names that are terminal `Code` forms during program peeling. -/
def codeStopHeads : Array Name := #[
  ``Phrase.ret,
  ``Phrase.lift,
  ``Phrase.bind,
  ``Phrase.score,
  ``Phrase.subst,
  ``RePPL.Distributions.Categorical.Code.code,
  ``RePPL.Distributions.Prelude.Categorical.categorical,
  ``RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian,
  ``RePPL.Distributions.DiagonalNormal.Code.diagonalNormal
]

/-- Peel surface wrappers and user `ch def` program definitions until reaching a
core `Code` constructor or distribution head. -/
def peelCode : Nat → Expr → MetaM Expr
  | 0, e => instantiateMVars e
  | fuel + 1, e => do
      let e := (← instantiateMVars e).consumeMData
      match e with
      | .letE _ _ v b _ => peelCode fuel (b.instantiate1 v)
      | _ =>
          let e := e.headBeta
          if let some name := e.getAppFn.constName? then
            if codeStopHeads.contains name then
              return e
            if let some unfolded ← unfoldDefinition? e then
              return ← peelCode fuel unfolded
          return e

/-- Check whether `e` is `recompute inner` (either folded or expanded to
`Phrase.projectFirst (Phrase.pair inner Phrase.unit)`). -/
def matchRecompute? (e : Expr) : MetaM (Option Expr) := do
  match e.consumeMData.getAppFnArgs with
  | (``RePPL.Ch.Surface.Derived.Recompute.recompute, #[_, _, inner]) =>
      return some inner
  | (``Phrase.projectFirst, #[_, _, _, p]) => do
      let p ← peelVal 16 p
      match p.consumeMData.getAppFnArgs with
      | (``Phrase.pair, #[_, _, _, inner, u]) => do
          let u ← peelVal 8 u
          if u.isAppOf ``Phrase.unit then
            return some inner
          return none
      | _ => return none
  | _ => return none

/-- Build `@Renaming.weaken srcCtx bound` with an explicit source context. -/
def mkWeakenRenaming (srcCtx bound : Expr) : MetaM Expr :=
  mkAppOptM ``Renaming.weaken #[some srcCtx, some bound]

/-- Check whether `e` is `Phrase.weaken bound inner` or `Phrase.rename inner (Renaming.weaken bound)`. -/
def matchWeaken? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match e.consumeMData.getAppFnArgs with
  | (``Phrase.weaken, #[srcCtx, _, bound, inner]) => return some (srcCtx, bound, inner)
  | (``Phrase.rename, #[srcCtx, _, inner, _, ρ]) => do
      let ρ := (← instantiateMVars ρ).consumeMData
      match ρ.getAppFnArgs with
      | (``Renaming.weaken, #[_, bound]) => return some (srcCtx, bound, inner)
      | _ => return none
  | _ => return none

/-- Extract the argument of a scalar Gaussian draw call (`gaussian arg`). -/
def matchGaussianCall? (ctx : Expr) (code : Expr) : MetaM (Option Expr) := do
  let code ← peelCode 32 code
  let sub? :=
    match code.consumeMData.getAppFnArgs with
    | (``Phrase.subst, #[_, _, fn, _, sub]) =>
        if fn.consumeMData.isConstOf ``RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian then
          some sub
        else none
    | _ => none
  let some sub := sub? | return none
  let sub := (← instantiateMVars sub).consumeMData
  match sub.getAppFnArgs with
  | (``RePPL.Distributions.Normal.Polar.Reading.callSubstitution, #[_, arg]) =>
      return some arg
  | (``Assignment.substitution, #[_, _, assign]) =>
      match (← instantiateMVars assign).consumeMData.getAppFnArgs with
      | (``Assignment.cons, #[_, _, _, arg, _]) => return some arg
      | _ => pure ()
  | _ => pure ()
  let paramTy := mkConst ``RePPL.Distributions.Normal.Polar.Proposal.parameterType
  let argType := mkApp2 (mkConst ``Val) ctx paramTy
  let argMVar ← mkFreshExprMVar argType
  let patSub ← mkAppM ``RePPL.Distributions.Normal.Polar.Reading.callSubstitution #[argMVar]
  let pat ← mkAppM ``Phrase.subst
    #[mkConst ``RePPL.Distributions.Normal.Polar.Family.Kernel.gaussian, patSub]
  if ← isDefEq code pat then
    return some (← instantiateMVars argMVar)
  return none

/-- Extract `(count, neZeroInst, weights)` from a categorical draw call. -/
def matchCategoricalCall? (code : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let code ← peelCode 32 code
  match code.consumeMData.getAppFnArgs with
  | (``RePPL.Distributions.Categorical.Code.code, #[_, count, neZ, weights]) =>
      return some (count, neZ, weights)
  | (``RePPL.Distributions.Prelude.Categorical.categorical, #[_, count, neZ, weights]) =>
      return some (count, neZ, weights)
  | _ => return none

/-! ### Kernel decision helper for closed rational / shape propositions -/

/-- Prove a closed decidable `Prop` by kernel reduction of `decide`. -/
def proveDecidable (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasFVar || prop.hasMVar then return none
  try
    return some (← mkDecideProof prop)
  catch _ =>
    return none

/-- Prove `(0 : Rat) < q.val` for a rational literal `q : Domain.RatIn d`. -/
def proveRatPos (q : Expr) : MetaM (Option Expr) := do
  let q ← instantiateMVars q
  let qVal ← mkAppM ``Subtype.val #[q]
  let zeroRat ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Rat), some (mkRawNatLit 0), none]
  let goal ← mkAppM ``LT.lt #[zeroRat, qVal]
  if let some p ← proveDecidable goal then
    return some p
  let qTy ← whnfR (← inferType q)
  match qTy.consumeMData.getAppFnArgs with
  | (``RePPL.Ch.Syntax.Type.Domain.RatIn, #[dom]) => do
      if (← whnfR dom).isConstOf ``Domain.positive then
        let hProp ← mkAppM ``Subtype.property #[q]
        let prf ← mkAppM ``RePPL.Ch.Syntax.Type.Domain.holdsRat_positive #[hProp]
        if ← isDefEq (← inferType prf) goal then
          return some prf
  | _ => pure ()
  let qR ← whnfR q
  match qR.consumeMData.getAppFnArgs with
  | (``Subtype.mk, #[_, _, innerVal, _]) => do
      let innerVal := (← instantiateMVars innerVal).consumeMData
      match innerVal.getAppFnArgs with
      | (``HDiv.hDiv, #[_, _, _, _, numE, denE]) => do
          let natOf (e : Expr) : Option Nat :=
            match e.consumeMData.getAppFnArgs with
            | (``OfNat.ofNat, #[_, n, _]) => n.rawNatLit? <|> n.nat?
            | _ => e.rawNatLit? <|> e.nat?
          if let (some n, some d) := (natOf numE, natOf denE) then
            if 1 ≤ n && 1 ≤ d then
              let nPrf := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit 1) (mkRawNatLit n)
                (← mkEqRefl (mkConst ``Bool.true))
              let dPrf := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkRawNatLit 1) (mkRawNatLit d)
                (← mkEqRefl (mkConst ``Bool.true))
              let prf ← mkAppOptM ``ratDiv_pos #[some (mkRawNatLit n), some (mkRawNatLit d), some nPrf, some dPrf]
              if ← isDefEq (← inferType prf) goal then
                return some prf
          return none
      | (``Subtype.val, #[_, _, h]) => do
          let hTy ← whnfR (← inferType h)
          match hTy.consumeMData.getAppFnArgs with
          | (``RePPL.Ch.Syntax.Type.Domain.RatIn, #[dom]) => do
              if (← whnfR dom).isConstOf ``Domain.positive then
                let hProp ← mkAppM ``Subtype.property #[h]
                let prf ← mkAppM ``RePPL.Ch.Syntax.Type.Domain.holdsRat_positive #[hProp]
                if ← isDefEq (← inferType prf) goal then
                  return some prf
              return none
          | _ => return none
      | _ => return none
  | _ => return none

/-- Prove `(0 : Rat) ≤ q.val` for a rational literal `q : Domain.RatIn d`. -/
def proveRatNonneg (q : Expr) : MetaM (Option Expr) := do
  let q ← instantiateMVars q
  let qVal ← mkAppM ``Subtype.val #[q]
  let zeroRat ← mkAppOptM ``OfNat.ofNat #[some (mkConst ``Rat), some (mkRawNatLit 0), none]
  let goal ← mkAppM ``LE.le #[zeroRat, qVal]
  if let some p ← proveDecidable goal then
    return some p
  let qTy ← whnfR (← inferType q)
  match qTy.consumeMData.getAppFnArgs with
  | (``RePPL.Ch.Syntax.Type.Domain.RatIn, #[dom]) => do
      if (← whnfR dom).isConstOf ``Domain.nonneg then
        let hProp ← mkAppM ``Subtype.property #[q]
        let prf ← mkAppM ``RePPL.Ch.Syntax.Type.Domain.holdsRat_nonneg #[hProp]
        if ← isDefEq (← inferType prf) goal then
          return some prf
  | _ => pure ()
  if let some hPos ← proveRatPos q then
    return some (← mkAppM ``Rat.le_of_lt #[hPos])
  return none

/-! ### Compositional `Pure`, `PosVal`, and `NonnegVal` builders -/

/-- Build a bottom-up `Pure val` proof without unfolding `Phrase.admitted` on
compound terms, cached by `(firstOrderCtx, val)`. -/
def buildPure : Nat → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _ => return none
  | fuel + 1, fo, origVal => do
      let origVal ← instantiateMVars origVal
      if let some cached := (← get).pures.get? (fo, origVal) then
        return some cached
      let val ← peelValCached 64 origVal
      if let some cached := (← get).pures.get? (fo, val) then
        let wrapped ← mkAppM ``pure_cast #[origVal, cached]
        modify fun st => { st with pures := st.pures.insert (fo, origVal) wrapped }
        return some wrapped
      let wrap (p : Expr) : ReverseM (Option Expr) := do
        let wrapped ← mkAppM ``pure_cast #[origVal, p]
        modify fun st =>
          let m := st.pures.insert (fo, origVal) wrapped
          let m := if origVal == val then m else m.insert (fo, val) wrapped
          { st with pures := m }
        return some wrapped
      if let some inner ← matchRecompute? val then
        let some pIn ← buildPure fuel fo inner | return none
        return ← wrap (← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.recompute_pure #[pIn])
      if let some (srcCtx, bound, inner) ← matchWeaken? val then
        let foTail ← mkAppM ``firstOrderCtx_tail #[fo]
        let some pIn ← buildPure fuel foTail inner | return none
        let ren ← mkWeakenRenaming srcCtx bound
        return ← wrap (← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.rename_pure_val #[pIn, ren])
      match val.consumeMData.getAppFnArgs with
      | (``Phrase.var, #[_, _, v]) => do
          let foVar ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.firstOrderVar #[fo, v]
          wrap (← mkAppM ``RePPL.Ch.Syntax.FirstOrder.total #[foVar])
      | (``Phrase.unit, _)
      | (``Phrase.literal, _)
      | (``Phrase.nullary, _) =>
          wrap (← mkEqRefl (mkConst ``Bool.true))
      | (``Phrase.atomEq, #[_, l, r])
      | (``Phrase.indexEq, #[_, _, l, r])
      | (``Phrase.pair, #[_, _, _, l, r])
      | (``Phrase.tensorIndex, #[_, _, _, l, r])
      | (``Phrase.binary, #[_, _, _, _, _, l, r])
      | (``Phrase.dotGeneral, #[_, _, _, _, _, _, _, _, l, r]) => do
          let some pL ← buildPure fuel fo l | return none
          let some pR ← buildPure fuel fo r | return none
          wrap (← mkAppM ``and_pure #[pL, pR])
      | (``Phrase.projectFirst, #[_, _, _, p]) => do
          let some pP ← buildPure fuel fo p | return none
          wrap (← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.projectFirst_pure_val #[pP])
      | (``Phrase.projectSecond, #[_, _, _, p]) => do
          let some pP ← buildPure fuel fo p | return none
          wrap (← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.projectSecond_pure_val #[pP])
      | (``Phrase.app, #[_, bound, _, fn, arg]) => do
          let fn ← peelVal 32 fn
          match fn.consumeMData.getAppFnArgs with
          | (``Phrase.lam, #[_, _, _, body]) => do
              let some pArg ← buildPure fuel fo arg | return none
              let some (boundFO, _, _) ← buildTyMeta 64 bound | return none
              let fo' ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons #[boundFO, fo]
              let some pBody ← buildPure fuel fo' body | return none
              wrap (← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.letIn_pure_val #[pArg, pBody])
          | _ => return none
      | (``Phrase.ite, #[_, _, c, t, f]) => do
          let some pC ← buildPure fuel fo c | return none
          let some pT ← buildPure fuel fo t | return none
          let some pF ← buildPure fuel fo f | return none
          let p2 ← mkAppM ``and_pure #[pT, pF]
          wrap (← mkAppM ``and_pure #[pC, p2])
      | (``Phrase.unary, #[_, _, _, _, x])
      | (``Phrase.reduce, #[_, _, _, _, _, x]) => do
          let some pX ← buildPure fuel fo x | return none
          wrap pX
      | (``Phrase.tabulate, #[_, shape, _, body]) => do
          let idxFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape
          let fo' ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons #[idxFO, fo]
          let some pB ← buildPure fuel fo' body | return none
          wrap pB
      | (``Phrase.scatterAdd, #[_, _, _, _, _, b, i, u]) => do
          let some pB ← buildPure fuel fo b | return none
          let some pI ← buildPure fuel fo i | return none
          let some pU ← buildPure fuel fo u | return none
          let p2 ← mkAppM ``and_pure #[pI, pU]
          wrap (← mkAppM ``and_pure #[pB, p2])
      | (``Phrase.valueSumCases, #[_, lTy, rTy, _, s, l, r]) => do
          let some pS ← buildPure fuel fo s | return none
          let some (lFO, _, _) ← buildTyMeta 64 lTy | return none
          let some (rFO, _, _) ← buildTyMeta 64 rTy | return none
          let foL ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons #[lFO, fo]
          let foR ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons #[rFO, fo]
          let some pL ← buildPure fuel foL l | return none
          let some pR ← buildPure fuel foR r | return none
          let p2 ← mkAppM ``and_pure #[pL, pR]
          wrap (← mkAppM ``and_pure #[pS, p2])
      | (``Phrase.rename, #[_, _, inner, _, ρ]) => do
          let innerTy ← whnfR (← inferType inner)
          match innerTy.consumeMData.getAppFnArgs with
          | (``Phrase, #[srcCtx, _]) => do
              let some srcFO ← buildCtxFO 64 srcCtx | return none
              let some pIn ← buildPure fuel srcFO inner | return none
              wrap (← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.rename_pure_val #[pIn, ρ])
          | _ => return none
      | _ => return none
where
  buildCtxFO : Nat → Expr → MetaM (Option Expr)
    | 0, _ => return none
    | fuel + 1, ctx => do
        match (← whnfR ctx).consumeMData.getAppFnArgs with
        | (``List.nil, _) => return some (mkConst ``RePPL.Ch.Carrier.Space.FirstOrderContext.nil)
        | (``List.cons, #[_, h, t]) => do
            let some (hFO, _, _) ← buildTyMeta 64 h | return none
            let some tFO ← buildCtxFO fuel t | return none
            return some (← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons #[hFO, tFO])
        | _ => return none

mutual

/-- Build a `PosVal val pure` proof compositionally for neural expressions. -/
def buildPosVal : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, val, valPure => do
      let origVal ← instantiateMVars val
      if let some cached := (← get).posVals.get? (info.ctx, origVal) then
        return some cached
      if let some ty ← valTy? origVal then
        let ty ← whnfR ty
        match ty.consumeMData.getAppFnArgs with
        | (``Ty.real, #[dom]) => do
            if (← whnfR dom).isConstOf ``Domain.positive then
              let prf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.of_positive #[origVal, valPure]
              modify fun st => { st with posVals := st.posVals.insert (info.ctx, origVal) prf }
              return some prf
        | _ => pure ()
      let peeled ← peelValCached 64 origVal
      let res? ← do
        if let some inner ← matchRecompute? peeled then
          let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
          let some hIn ← buildPosVal fuel info inner pIn | return none
          some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.recompute
            #[none, none, some inner, some valPure, some hIn]
        else if let some (_, bound, inner) ← matchWeaken? peeled then
          let some (_, _, _, _, tailInfo) := info.parent? | return none
          let some pIn ← buildPure 128 tailInfo.fo inner | return none
          let some hIn ← buildPosVal fuel tailInfo inner pIn | return none
          let ren ← mkWeakenRenaming tailInfo.ctx bound
          some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.rename #[ren, hIn]
        else match peeled.consumeMData.getAppFnArgs with
        | (``Phrase.literal, #[_, _, form, q]) => do
            let form ← whnfR form
            match form.consumeMData.getAppFnArgs with
            | (``LiteralForm.real, #[_, dom]) => do
                let some hq ← proveRatPos q | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.rat
                  #[some info.ctx, some dom, some q, some hq]
            | _ => return none
        | (``Phrase.nullary, #[_, _, op]) => do
            if (← whnfR op).isConstOf ``NullaryOp.pi then
              some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.pi #[some info.ctx]
            else return none
        | (``Phrase.unary, #[_, _, _, op, x]) => do
            let pX ← mkAppM ``pure_cast #[x, valPure]
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``UnaryOp.exp, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.exp
                  #[some info.ctx, some x, some pX]
            | (``UnaryOp.widen, #[d, e, leD]) => do
                let some hX ← buildPosVal fuel info x pX | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.widen
                  #[some info.ctx, some d, some e, some leD, some x, some pX, some hX]
            | (``UnaryOp.clamp, #[]) => do
                let some hX ← buildPosVal fuel info x pX | return none
                some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.clamp_of_pos #[hX]
            | (``UnaryOp.sqrt, #[d, _, _]) => do
                if (← whnfR d).isConstOf ``Domain.nonneg then
                  let some hX ← buildPosVal fuel info x pX | return none
                  some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.sqrt_nonneg #[hX]
                else return none
            | _ => return none
        | (``Phrase.binary, #[_, _, _, _, op, x, y]) => do
            let some pX ← buildPure 128 info.fo x | return none
            let some pY ← buildPure 128 info.fo y | return none
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``BinaryOp.add, #[d, e, r, row]) => do
                if let some hX ← buildPosVal fuel info x pX then
                  if let some hY ← buildNonnegVal fuel info y pY then
                    return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.add_pos_nonneg
                      #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY])
                if let some hX ← buildNonnegVal fuel info x pX then
                  if let some hY ← buildPosVal fuel info y pY then
                    return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.add_nonneg_pos
                      #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY])
                return none
            | (``BinaryOp.mul, #[d, e, r, row]) => do
                let some hX ← buildPosVal fuel info x pX | return none
                let some hY ← buildPosVal fuel info y pY | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.mul
                  #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY]
            | (``BinaryOp.div, #[d, e, r, row]) => do
                let some hX ← buildPosVal fuel info x pX | return none
                let some hY ← buildPosVal fuel info y pY | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.div
                  #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY]
            | _ => return none
        | (``Phrase.reduce, #[_, shape, _, op, num, tensor]) => do
            if !(← whnfR op).isConstOf ``Reduction.sum then return none
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let pT ← mkAppM ``pure_cast #[tensor, valPure]
                let enumExpr ← mkAppM ``Shape.enumerate #[shape]
                let nilExpr ← mkAppOptM ``List.nil #[some (← mkAppM ``Shape.Index #[shape])]
                let neProp ← mkAppM ``Ne #[enumExpr, nilExpr]
                let some hNe ← proveDecidable neProp | return none
                let some hAll ← buildAllPos fuel info tensor pT | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.reduce_sum
                  #[some info.ctx, some shape, some d, some row, some tensor, some pT, some hNe, some hAll]
            | _ => return none
        | (``Phrase.tensorIndex, #[_, _, _, tensor, idx]) => do
            let some pT ← buildPure 128 info.fo tensor | return none
            let some pI ← buildPure 128 info.fo idx | return none
            let some hAll ← buildAllPos fuel info tensor pT | return none
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.tensorIndex_of_all
              #[none, none, none, some tensor, some idx, some pT, some pI, some hAll]
        | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
            let fn ← peelVal 32 fn
            match fn.consumeMData.getAppFnArgs with
            | (``Phrase.lam, #[_, _, _, body]) => do
                let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
                let info' ← info.cons bound bFO bTr bFr
                let some pBody ← buildPure 128 info'.fo body | return none
                let some hBody ← buildPosVal fuel info' body pBody | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.letIn
                  #[none, none, none, some rhs, some body, some valPure, some pBody, some hBody]
            | _ => return none
        | (``Phrase.ite, #[_, _, c, t, f]) => do
            let some pC ← buildPure 128 info.fo c | return none
            let some pT ← buildPure 128 info.fo t | return none
            let some pF ← buildPure 128 info.fo f | return none
            let some hT ← buildPosVal fuel info t pT | return none
            let some hF ← buildPosVal fuel info f pF | return none
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.ite
              #[none, none, some c, some t, some f, some pC, some pT, some pF, some hT, some hF]
        | _ => return none
      if let some prf := res? then
        let prf ← mkAppM ``posVal_cast #[origVal, valPure, prf]
        modify fun st => { st with posVals := st.posVals.insert (info.ctx, origVal) prf }
        return some prf
      return none

/-- Build a `NonnegVal val pure` proof compositionally for neural expressions. -/
def buildNonnegVal : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, val, valPure => do
      let origVal ← instantiateMVars val
      if let some cached := (← get).nonnegVals.get? (info.ctx, origVal) then
        return some cached
      if let some ty ← valTy? origVal then
        let ty ← whnfR ty
        match ty.consumeMData.getAppFnArgs with
        | (``Ty.real, #[dom]) => do
            let dom ← whnfR dom
            if dom.isConstOf ``Domain.nonneg then
              let prf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.of_nonneg #[origVal, valPure]
              modify fun st => { st with nonnegVals := st.nonnegVals.insert (info.ctx, origVal) prf }
              return some prf
            if dom.isConstOf ``Domain.unitInterval then
              let prf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.of_unitInterval #[origVal, valPure]
              modify fun st => { st with nonnegVals := st.nonnegVals.insert (info.ctx, origVal) prf }
              return some prf
            if dom.isConstOf ``Domain.positive then
              let hp ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.of_positive #[origVal, valPure]
              let prf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.of_pos #[hp]
              modify fun st => { st with nonnegVals := st.nonnegVals.insert (info.ctx, origVal) prf }
              return some prf
        | _ => pure ()
      let peeled ← peelValCached 64 origVal
      let res? ← do
        if let some inner ← matchRecompute? peeled then
          let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
          let some hIn ← buildNonnegVal fuel info inner pIn | return none
          some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.recompute
            #[none, none, some inner, some valPure, some hIn]
        else if let some (_, bound, inner) ← matchWeaken? peeled then
          let some (_, _, _, _, tailInfo) := info.parent? | return none
          let some pIn ← buildPure 128 tailInfo.fo inner | return none
          let some hIn ← buildNonnegVal fuel tailInfo inner pIn | return none
          let ren ← mkWeakenRenaming tailInfo.ctx bound
          some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.rename #[ren, hIn]
        else match peeled.consumeMData.getAppFnArgs with
        | (``Phrase.literal, #[_, _, form, q]) => do
            let form ← whnfR form
            match form.consumeMData.getAppFnArgs with
            | (``LiteralForm.real, #[_, dom]) => do
                let some hq ← proveRatNonneg q | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.rat
                  #[some info.ctx, some dom, some q, some hq]
            | _ => return none
        | (``Phrase.unary, #[_, _, _, op, x]) => do
            let pX ← mkAppM ``pure_cast #[x, valPure]
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``UnaryOp.widen, #[d, e, leD]) => do
                let some hX ← buildNonnegVal fuel info x pX | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.widen
                  #[some info.ctx, some d, some e, some leD, some x, some pX, some hX]
            | _ => return none
        | (``Phrase.binary, #[_, _, _, _, op, x, y]) => do
            let some pX ← buildPure 128 info.fo x | return none
            let some pY ← buildPure 128 info.fo y | return none
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``BinaryOp.mul, #[d, e, r, row]) => do
                if x == y then
                  return some (← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.mul_self
                    #[some info.ctx, some d, some r, some row, some x, some pX])
                let some hX ← buildNonnegVal fuel info x pX | return none
                let some hY ← buildNonnegVal fuel info y pY | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.mul
                  #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY]
            | (``BinaryOp.add, #[d, e, r, row]) => do
                let some hX ← buildNonnegVal fuel info x pX | return none
                let some hY ← buildNonnegVal fuel info y pY | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.add
                  #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY]
            | (``BinaryOp.div, #[d, e, r, row]) => do
                let some hX ← buildNonnegVal fuel info x pX | return none
                let some hY ← buildPosVal fuel info y pY | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.div
                  #[some info.ctx, some d, some e, some r, some row, some x, some y, some pX, some pY, some hX, some hY]
            | _ => return none
        | (``Phrase.reduce, #[_, shape, _, op, num, tensor]) => do
            if !(← whnfR op).isConstOf ``Reduction.sum then return none
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let pT ← mkAppM ``pure_cast #[tensor, valPure]
                let some hAll ← buildAllNonneg fuel info tensor pT | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.reduce_sum
                  #[some info.ctx, some shape, some d, some row, some tensor, some pT, some hAll]
            | _ => return none
        | (``Phrase.tensorIndex, #[_, _, _, tensor, idx]) => do
            let some pT ← buildPure 128 info.fo tensor | return none
            let some pI ← buildPure 128 info.fo idx | return none
            let some hAll ← buildAllNonneg fuel info tensor pT | return none
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.tensorIndex_of_all
              #[none, none, none, some tensor, some idx, some pT, some pI, some hAll]
        | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
            let fn ← peelVal 32 fn
            match fn.consumeMData.getAppFnArgs with
            | (``Phrase.lam, #[_, _, _, body]) => do
                let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
                let info' ← info.cons bound bFO bTr bFr
                let some pBody ← buildPure 128 info'.fo body | return none
                let some hBody ← buildNonnegVal fuel info' body pBody | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.letIn
                  #[none, none, none, some rhs, some body, some valPure, some pBody, some hBody]
            | _ => return none
        | (``Phrase.ite, #[_, _, c, t, f]) => do
            let some pC ← buildPure 128 info.fo c | return none
            let some pT ← buildPure 128 info.fo t | return none
            let some pF ← buildPure 128 info.fo f | return none
            let some hT ← buildNonnegVal fuel info t pT | return none
            let some hF ← buildNonnegVal fuel info f pF | return none
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.ite
              #[none, none, some c, some t, some f, some pC, some pT, some pF, some hT, some hF]
        | _ => return none
      if let some prf := res? then
        let prf ← mkAppM ``nonnegVal_cast #[origVal, valPure, prf]
        modify fun st => { st with nonnegVals := st.nonnegVals.insert (info.ctx, origVal) prf }
        return some prf
      if let some hPos ← buildPosVal fuel info origVal valPure then
        let prf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.of_pos #[hPos]
        let prf ← mkAppM ``nonnegVal_cast #[origVal, valPure, prf]
        modify fun st => { st with nonnegVals := st.nonnegVals.insert (info.ctx, origVal) prf }
        return some prf
      return none

/-- Prove `∀ env idx, lt zero ((tensor.eval base pt env) idx).val` for a real tensor. -/
def buildAllPos : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, tensor, pt => do
      let orig ← instantiateMVars tensor
      if let some ty ← valTy? orig then
        match (← whnfR ty).consumeMData.getAppFnArgs with
        | (``Ty.tensor, #[shape, elem]) => do
            match (← whnfR elem).consumeMData.getAppFnArgs with
            | (``Ty.real, #[dom]) => do
                if (← whnfR dom).isConstOf ``Domain.positive then
                  let envTy ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info.ctx]
                  let idxTy ← mkAppM ``Shape.Index #[shape]
                  return some (← withLocalDeclD `env envTy fun env =>
                    withLocalDeclD `idx idxTy fun idx => do
                      let ev ← mkAppM ``Phrase.eval
                        #[mkConst ``RePPL.Ch.Carrier.Base.base, orig, pt, env]
                      let pr ← mkAppM ``Subtype.property #[mkApp ev idx]
                      mkLambdaFVars #[env, idx] pr)
            | _ => pure ()
        | _ => pure ()
      let peeled ← peelValCached 64 orig
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.tabulate, #[_, shape, _, body]) => do
          let idxTy := mkApp (mkConst ``Ty.index) shape
          let info' ← info.cons idxTy
            (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape)
            (mkApp (mkConst ``tracked_index) shape)
            (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape)
          let pB ← mkAppM ``pure_cast #[body, pt]
          let some hBody ← buildPosVal fuel info' body pB | return none
          some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.PosVal.tabulate_all #[hBody]
      | _ => return none

/-- Prove `∀ env idx, le zero ((tensor.eval base pt env) idx).val` for a real tensor. -/
def buildAllNonneg : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, tensor, pt => do
      let orig ← instantiateMVars tensor
      if let some ty ← valTy? orig then
        match (← whnfR ty).consumeMData.getAppFnArgs with
        | (``Ty.tensor, #[shape, elem]) => do
            match (← whnfR elem).consumeMData.getAppFnArgs with
            | (``Ty.real, #[dom]) => do
                let dom ← whnfR dom
                if dom.isConstOf ``Domain.nonneg then
                  let envTy ← mkAppM ``Env #[mkConst ``RePPL.Ch.Carrier.Base.base, info.ctx]
                  let idxTy ← mkAppM ``Shape.Index #[shape]
                  return some (← withLocalDeclD `env envTy fun env =>
                    withLocalDeclD `idx idxTy fun idx => do
                      let ev ← mkAppM ``Phrase.eval
                        #[mkConst ``RePPL.Ch.Carrier.Base.base, orig, pt, env]
                      let pr ← mkAppM ``Subtype.property #[mkApp ev idx]
                      mkLambdaFVars #[env, idx] pr)
            | _ => pure ()
        | _ => pure ()
      let peeled ← peelValCached 64 orig
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.tabulate, #[_, shape, _, body]) => do
          let idxTy := mkApp (mkConst ``Ty.index) shape
          let info' ← info.cons idxTy
            (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape)
            (mkApp (mkConst ``tracked_index) shape)
            (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape)
          let pB ← mkAppM ``pure_cast #[body, pt]
          let some hBody ← buildNonnegVal fuel info' body pB | return none
          some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.tabulate_all #[hBody]
      | (``Phrase.dotGeneral, #[_, lhsShape, rhsShape, outShape, _, spec, num, valid, lhs, rhs]) => do
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[d, row]) => do
              let some pL ← buildPure 128 info.fo lhs | return none
              let some pR ← buildPure 128 info.fo rhs | return none
              let some hL ← buildAllNonneg fuel info lhs pL | return none
              let some hR ← buildAllNonneg fuel info rhs pR | return none
              some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.NonnegVal.dotGeneral_all
                #[some info.ctx, some lhsShape, some rhsShape, some outShape, some d, some spec,
                  some row, some valid, some lhs, some rhs, some pL, some pR, some hL, some hR]
          | _ => return none
      | _ => return none

end

/-! ### Compositional `ValueSplit` builder (premise-keyed, zero `unzipVal?`) -/

/-- Build `ValueSplit` directly from flat constructors with premise-keyed
caching and local `let`-sharing for repeated binary operands. -/
def buildValueSplit : Nat → CtxInfo → Expr → ReverseM (Option ValueSiteEntry)
  | 0, _, _ => return none
  | fuel + 1, info, val => do
      let origVal ← instantiateMVars val
      if let some entry ← lookupValSplit? info.ctx origVal then
        return some entry
      let peeled ← peelValCached 64 origVal
      if let some entry ← lookupValSplit? info.ctx peeled then
        recordValSplit info.ctx origVal peeled entry
        return some entry
      let some ty ← valTy? peeled | return none
      let mkResult (pureProof tracked split : Expr) : ReverseM (Option ValueSiteEntry) := do
        let pureProof ← mkAppM ``pure_cast #[origVal, pureProof]
        modify fun st =>
          let m := st.pures.insert (info.fo, origVal) pureProof
          let m := if origVal == peeled then m else m.insert (info.fo, peeled) pureProof
          { st with pures := m }
        let entry : ValueSiteEntry := { val := origVal, ty, pureProof, tracked, split }
        recordValSplit info.ctx origVal peeled entry
        return some entry
      if let some inner ← matchRecompute? peeled then
        let some eIn ← buildValueSplit fuel info inner | return none
        let fullPure ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.recompute_pure #[eIn.pureProof]
        let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.recompute
          #[some info.ctx, some ty, some info.tracked, some eIn.tracked, some info.free,
            some inner, some eIn.pureProof, some eIn.split, some fullPure]
        return ← mkResult fullPure eIn.tracked split
      if let some (_, bound, inner) ← matchWeaken? peeled then
        let some (_, _, headTr, headFr, tailInfo) := info.parent? | return none
        let some eIn ← buildValueSplit fuel tailInfo inner | return none
        let ren ← mkWeakenRenaming tailInfo.ctx bound
        let fullPure ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.rename_pure_val #[eIn.pureProof, ren]
        let split ← mkAppOptM ``valueSplitWeaken
          #[some tailInfo.ctx, some ty, some tailInfo.tracked, some eIn.tracked, some tailInfo.free,
            some bound, some headFr, some headTr, some inner, some eIn.pureProof, some eIn.split]
        return ← mkResult fullPure eIn.tracked split
      match peeled.consumeMData.getAppFnArgs with
      | (``Phrase.var, #[_, _, v]) => do
          let foVar ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.firstOrderVar #[info.fo, v]
          let total ← mkAppM ``RePPL.Ch.Syntax.FirstOrder.total #[foVar]
          let tr ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.trackedVar #[info.tracked, v]
          let split ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.var
            #[info.tracked, info.free, v, foVar, total]
          mkResult total tr split
      | (``Phrase.unit, #[_]) => do
          let split ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.unit
            #[info.tracked, info.free]
          mkResult (← mkEqRefl (mkConst ``Bool.true)) (mkConst ``tracked_unit) split
      | (``Phrase.literal, #[_, _, form, c]) => do
          let some (_, tr, _) ← buildTyMeta 64 ty | return none
          let split ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.literal
            #[info.tracked, tr, info.free, form, c]
          mkResult (← mkEqRefl (mkConst ``Bool.true)) tr split
      | (``Phrase.nullary, #[_, _, op]) => do
          let some (_, tr, fr) ← buildTyMeta 64 ty | return none
          let split ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.nullary
            #[info.tracked, tr, info.free, fr, op]
          mkResult (← mkEqRefl (mkConst ``Bool.true)) tr split
      | (``Phrase.atomEq, #[_, l, r]) => do
          let some eL ← buildValueSplit fuel info l | return none
          let some eR ← buildValueSplit fuel info r | return none
          let p ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.pair_pure_val #[eL.pureProof, eR.pureProof]
          let split ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.atomEq
            #[info.tracked, info.free, eL.split, eR.split]
          mkResult p (mkConst ``tracked_bool) split
      | (``Phrase.indexEq, #[_, _, l, r]) => do
          let some eL ← buildValueSplit fuel info l | return none
          let some eR ← buildValueSplit fuel info r | return none
          let p ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.pair_pure_val #[eL.pureProof, eR.pureProof]
          let split ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.indexEq
            #[info.tracked, info.free, eL.split, eR.split]
          mkResult p (mkConst ``tracked_bool) split
      | (``Phrase.pair, #[_, _, _, l, r]) => do
          let some eL ← buildValueSplit fuel info l | return none
          let some eR ← buildValueSplit fuel info r | return none
          let p ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.pair_pure_val #[eL.pureProof, eR.pureProof]
          let tr ← mkAppM ``tracked_product #[eL.tracked, eR.tracked]
          let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.pair
            #[some info.ctx, none, none, some info.tracked, some eL.tracked, some eR.tracked,
              some info.free, some l, some eL.pureProof, some r, some eR.pureProof, some eL.split, some eR.split]
          mkResult p tr split
      | (``Phrase.projectFirst, #[_, _, _, p]) => do
          let some eP ← buildValueSplit fuel info p | return none
          let purePrf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.projectFirst_pure_val #[eP.pureProof]
          let trL ← mkAppM ``tracked_fst #[eP.tracked]
          let trR ← mkAppM ``tracked_snd #[eP.tracked]
          let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.projectFirst
            #[some info.ctx, none, none, some info.tracked, some trL, some trR, some info.free,
              some p, some eP.pureProof, some eP.split]
          mkResult purePrf trL split
      | (``Phrase.projectSecond, #[_, _, _, p]) => do
          let some eP ← buildValueSplit fuel info p | return none
          let purePrf ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.projectSecond_pure_val #[eP.pureProof]
          let trL ← mkAppM ``tracked_fst #[eP.tracked]
          let trR ← mkAppM ``tracked_snd #[eP.tracked]
          let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.projectSecond
            #[some info.ctx, none, none, some info.tracked, some trL, some trR, some info.free,
              some p, some eP.pureProof, some eP.split]
          mkResult purePrf trR split
      | (``Phrase.app, #[_, bound, _, fn, arg]) => do
          let fn ← peelVal 32 fn
          match fn.consumeMData.getAppFnArgs with
          | (``Phrase.lam, #[_, _, _, body]) => do
              let some eArg ← buildValueSplit fuel info arg | return none
              let some (bFO, _, bFr) ← buildTyMeta 64 bound | return none
              let info' ← info.cons bound bFO eArg.tracked bFr
              let some eBody ← buildValueSplit fuel info' body | return none
              let fullPure ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.letIn_pure_val
                #[eArg.pureProof, eBody.pureProof]
              let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.letIn
                #[some info.ctx, some bound, some ty, some info.tracked, some eArg.tracked, some eBody.tracked,
                  some info.free, some arg, some eArg.pureProof, some body, some eBody.pureProof,
                  some eArg.split, some eBody.split, some fullPure]
              mkResult fullPure eBody.tracked split
          | _ => return none
      | (``Phrase.ite, #[_, _, c, t, f]) => do
          let some eC ← buildValueSplit fuel info c | return none
          let some eT ← buildValueSplit fuel info t | return none
          let some eF ← buildValueSplit fuel info f | return none
          let p ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.ite_pure_val
            #[eC.pureProof, eT.pureProof, eF.pureProof]
          let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.ite
            #[some info.ctx, some ty, some info.tracked, some eT.tracked, some info.free,
              some c, some eC.pureProof, some t, some f, some eT.pureProof, some eF.pureProof,
              some eC.split, some eT.split, some eF.split]
          mkResult p eT.tracked split
      | (``Phrase.tensorIndex, #[_, shape, _, tensor, idx]) => do
          let some eT ← buildValueSplit fuel info tensor | return none
          let some eI ← buildValueSplit fuel info idx | return none
          let p ← mkAppM ``and_pure #[eT.pureProof, eI.pureProof]
          let trElem ← mkAppM ``tracked_of_tensor #[eT.tracked]
          let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.tensorIndex
            #[some info.ctx, some shape, some ty, some info.tracked, some trElem, some info.free,
              some tensor, some eT.pureProof, some idx, some eI.pureProof, some eT.split, some eI.split]
          mkResult p trElem split
      | (``Phrase.tabulate, #[_, shape, elem, body]) => do
          let idxTy := mkApp (mkConst ``Ty.index) shape
          let idxFO := mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape
          let idxFr := mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape
          let info' ← info.cons idxTy idxFO (mkApp (mkConst ``tracked_index) shape) idxFr
          let bodyPeeled ← peelVal 32 body
          let mut gathered? : Option ValueSiteEntry := none
          match (← whnfR elem).consumeMData.getAppFnArgs, bodyPeeled.consumeMData.getAppFnArgs with
          | (``Ty.real, #[dom]), (``Phrase.tensorIndex, #[_, targetShape, _, tensor, idxExpr]) => do
              let dom ← whnfR dom
              if dom.isConstOf ``Domain.all || dom.isConstOf ``Domain.nonneg then
                if let some (_, _, table) ← matchWeaken? (← peelVal 16 tensor) then
                  if let (some eTab, some eIdx) :=
                      (← buildValueSplit fuel info table, ← buildValueSplit fuel info' idxExpr) then
                    let row ← mkEqRefl (mkConst ``Bool.true)
                    let split ← mkAppOptM ``valueSplitTabulateGather
                      #[some info.ctx, some targetShape, some shape, some dom, some row, some info.tracked,
                        some info.free, some table, some eTab.pureProof, some idxExpr, some eIdx.pureProof,
                        some eTab.split, some eIdx.split]
                    let ren ← mkWeakenRenaming info.ctx idxTy
                    let tabW ← mkAppM ``RePPL.Inference.ADEV.Reverse.Unzip.rename_pure_val #[eTab.pureProof, ren]
                    let p ← mkAppM ``and_pure #[tabW, eIdx.pureProof]
                    let trG ← mkAppM ``tracked_tensor #[shape, mkApp (mkConst ``tracked_real) dom]
                    gathered? ← mkResult p trG split
          | _, _ => pure ()
          if let some entry := gathered? then
            return some entry
          let some eB ← buildValueSplit fuel info' body | return none
          let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.tabulate
            #[some info.ctx, some shape, some elem, some info.tracked, some eB.tracked, some info.free,
              some body, some eB.pureProof, some eB.split]
          let trTab ← mkAppM ``tracked_tensor #[shape, eB.tracked]
          mkResult eB.pureProof trTab split
      | (``Phrase.reduce, #[_, shape, _, op, num, tensor]) => do
          if !(← whnfR op).isConstOf ``Reduction.sum then return none
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[dom, row]) => do
              let some eT ← buildValueSplit fuel info tensor | return none
              let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.reduceSum
                #[some info.ctx, some shape, some dom, some row, some info.tracked, some info.free,
                  some tensor, some eT.pureProof, some eT.split]
              mkResult eT.pureProof (mkApp (mkConst ``tracked_real) dom) split
          | _ => return none
      | (``Phrase.dotGeneral, #[_, lhsShape, rhsShape, outShape, _, spec, num, valid, lhs, rhs]) => do
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[dom, row]) => do
              let some eL ← buildValueSplit fuel info lhs | return none
              let some eR ← buildValueSplit fuel info rhs | return none
              let p ← mkAppM ``and_pure #[eL.pureProof, eR.pureProof]
              let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.dotGeneral
                #[some info.ctx, some lhsShape, some rhsShape, some outShape, some spec, some dom, some row,
                  some valid, some info.tracked, some info.free, some lhs, some eL.pureProof,
                  some rhs, some eR.pureProof, some eL.split, some eR.split]
              let trOut ← mkAppM ``tracked_tensor #[outShape, mkApp (mkConst ``tracked_real) dom]
              mkResult p trOut split
          | _ => return none
      | (``Phrase.scatterAdd, #[_, targetShape, updateShape, _, num, baseTen, indices, updates]) => do
          match (← whnfR num).consumeMData.getAppFnArgs with
          | (``Numeric.real, #[dom, row]) => do
              let some eB ← buildValueSplit fuel info baseTen | return none
              let some eI ← buildValueSplit fuel info indices | return none
              let some eU ← buildValueSplit fuel info updates | return none
              let p2 ← mkAppM ``and_pure #[eI.pureProof, eU.pureProof]
              let p ← mkAppM ``and_pure #[eB.pureProof, p2]
              let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.scatterAdd
                #[some info.ctx, some targetShape, some updateShape, some dom, some row, some info.tracked,
                  some info.free, some baseTen, some eB.pureProof, some indices, some eI.pureProof,
                  some updates, some eU.pureProof, some eB.split, some eI.split, some eU.split]
              let trOut ← mkAppM ``tracked_tensor #[targetShape, mkApp (mkConst ``tracked_real) dom]
              mkResult p trOut split
          | _ => return none
      | (``Phrase.unary, #[_, _, _, op, x]) => do
          let some eX ← buildValueSplit fuel info x | return none
          let op ← whnfR op
          let uArgs := #[some info.ctx, some info.tracked, some info.free, some x, some eX.pureProof, some eX.split]
          let split? ← match op.consumeMData.getAppFnArgs with
            | (``UnaryOp.tanh, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.tanh uArgs
            | (``UnaryOp.exp, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.exp uArgs
            | (``UnaryOp.log, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.log uArgs
            | (``UnaryOp.log1p, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.log1p uArgs
            | (``UnaryOp.sqrt, #[d, r, row]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.sqrt
                  #[some info.ctx, some d, some r, some row, some info.tracked, some info.free,
                    some x, some eX.pureProof, some eX.split]
            | (``UnaryOp.sin, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.sin uArgs
            | (``UnaryOp.cos, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.cos uArgs
            | (``UnaryOp.atan, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.atan uArgs
            | (``UnaryOp.logNormalCdf, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.logNormalCdf uArgs
            | (``UnaryOp.neg, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.neg uArgs
            | (``UnaryOp.widen, #[d, e, leD]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.widen
                  #[some info.ctx, some d, some e, some leD, some info.tracked, some info.free,
                    some x, some eX.pureProof, some eX.split]
            | (``UnaryOp.clamp, #[]) => do
                let some hPos ← buildPosVal 128 info x eX.pureProof | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.clampPositive
                  #[some info.ctx, some info.tracked, some info.free, some x, some eX.pureProof,
                    some eX.split, some hPos]
            | _ => pure none
          let some split := split? | return none
          let some (_, tr, _) ← buildTyMeta 64 ty | return none
          mkResult eX.pureProof tr split
      | (``Phrase.valueSumCases, #[_, _, _, _, scrut, leftArm, rightArm]) => do
          let scrut ← peelVal 32 scrut
          match scrut.consumeMData.getAppFnArgs with
          | (``Phrase.unary, #[_, _, _, op, x]) => do
              match (← whnfR op).consumeMData.getAppFnArgs with
              | (``UnaryOp.classify, #[dom]) => do
                  if !(← whnfR dom).isConstOf ``Domain.positive then return none
                  let some eX ← buildValueSplit fuel info x | return none
                  let some hPos ← buildPosVal 128 info x eX.pureProof | return none
                  let foL ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons
                    #[mkConst ``RePPL.Ch.Syntax.FirstOrder.unit, info.fo]
                  let some pL ← buildPure 128 foL leftArm | return none
                  let posTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.positive)
                  let infoR ← info.cons posTy
                    (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.positive))
                    (mkApp (mkConst ``tracked_real) (mkConst ``Domain.positive))
                    (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                      (mkConst ``Domain.positive))
                  let some eR ← buildValueSplit fuel infoR rightArm | return none
                  let split ← mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.classifyPositive
                    #[some info.ctx, some ty, some info.tracked, some eR.tracked, some info.free,
                      some x, some eX.pureProof, some eX.split, some hPos, some leftArm, some pL,
                      some rightArm, some eR.pureProof, some eR.split]
                  let p2 ← mkAppM ``and_pure #[pL, eR.pureProof]
                  let fullPure ← mkAppM ``and_pure #[eX.pureProof, p2]
                  mkResult fullPure eR.tracked split
              | _ => return none
          | _ => return none
      | (``Phrase.binary, #[_, _, _, _, op, l, r]) => do
          let some eL ← buildValueSplit fuel info l | return none
          let sameOperands := l == r
          let op ← whnfR op
          let mkBin (pR sL sR : Expr) : MetaM (Option Expr) :=
            match op.consumeMData.getAppFnArgs with
            | (``BinaryOp.add, #[d, e, resD, row]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.binAdd
                  #[some info.ctx, some d, some e, some resD, some row, some info.tracked, some info.free,
                    some l, some r, some eL.pureProof, some pR, some sL, some sR]
            | (``BinaryOp.sub, #[]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.binSub
                  #[some info.ctx, some info.tracked, some info.free,
                    some l, some r, some eL.pureProof, some pR, some sL, some sR]
            | (``BinaryOp.mul, #[d, e, resD, row]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.binMul
                  #[some info.ctx, some d, some e, some resD, some row, some info.tracked, some info.free,
                    some l, some r, some eL.pureProof, some pR, some sL, some sR]
            | (``BinaryOp.div, #[d, e, resD, row]) =>
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Unzip.ValueSplit.binDiv
                  #[some info.ctx, some d, some e, some resD, some row, some info.tracked, some info.free,
                    some l, some r, some eL.pureProof, some pR, some sL, some sR]
            | _ => pure none
          let some (_, tr, _) ← buildTyMeta 64 ty | return none
          if sameOperands then
            let p ← mkAppM ``and_pure #[eL.pureProof, eL.pureProof]
            let sType ← inferType eL.split
            let split? ← withLetDecl `s_shared sType eL.split fun shared => do
              let some body ← mkBin eL.pureProof shared shared | return none
              some <$> mkLetFVars #[shared] body
            let some split := split? | return none
            mkResult p tr split
          else
            let some eR ← buildValueSplit fuel info r | return none
            let p ← mkAppM ``and_pure #[eL.pureProof, eR.pureProof]
            let some split ← mkBin eR.pureProof eL.split eR.split | return none
            mkResult p tr split
      | (``Phrase.rename, #[_, _, _, _, _]) => do
          let reduced ← whnf peeled
          if reduced == peeled then return ← failWith m!"buildValueSplit: stuck rename {peeled}"
          buildValueSplit fuel info reduced
      | _ => failWith m!"buildValueSplit: unsupported head {peeled.getAppFn}"

/-! ### Compositional `AdmissibleAll` and `ValDiff` builders -/

/-- Build `AdmissibleAll val pure` without kernel unfolding of `AdmissibleVia`. -/
def buildAdmissibleAll : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, val, valPure => do
      let orig ← instantiateMVars val
      if let some cached := (← get).admissibles.get? (info.ctx, orig) then
        return some cached
      let peeled ← peelValCached 64 orig
      let res? ← do
        if let some inner ← matchRecompute? peeled then
          let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
          let some hIn ← buildAdmissibleAll fuel info inner pIn | return none
          some <$> mkAppOptM ``AdmissibleAll.recompute #[none, none, some inner, some valPure, some hIn]
        else if let some (_, bound, inner) ← matchWeaken? peeled then
          let some (_, _, _, _, tailInfo) := info.parent? | return none
          let some pIn ← buildPure 128 tailInfo.fo inner | return none
          let some hIn ← buildAdmissibleAll fuel tailInfo inner pIn | return none
          let ren ← mkWeakenRenaming tailInfo.ctx bound
          some <$> mkAppM ``AdmissibleAll.rename #[ren, hIn]
        else match peeled.consumeMData.getAppFnArgs with
        | (``Phrase.var, #[_, _, v]) =>
            some <$> mkAppM ``AdmissibleAll.var #[v, valPure]
        | (``Phrase.unit, #[_]) =>
            some <$> mkAppOptM ``AdmissibleAll.unit #[some info.ctx]
        | (``Phrase.literal, #[_, _, form, c]) =>
            some <$> mkAppOptM ``AdmissibleAll.literal #[some info.ctx, none, some form, some c]
        | (``Phrase.nullary, #[_, _, op]) =>
            some <$> mkAppOptM ``AdmissibleAll.nullary #[some info.ctx, none, some op]
        | (``Phrase.pair, #[_, _, _, a, b]) => do
            let some pA ← buildPure 128 info.fo a | return none
            let some pB ← buildPure 128 info.fo b | return none
            let some hA ← buildAdmissibleAll fuel info a pA | return none
            let some hB ← buildAdmissibleAll fuel info b pB | return none
            some <$> mkAppM ``AdmissibleAll.pair #[hA, hB]
        | (``Phrase.projectFirst, #[_, _, _, p]) => do
            let some pP ← buildPure 128 info.fo p | return none
            let some hP ← buildAdmissibleAll fuel info p pP | return none
            some <$> mkAppOptM ``AdmissibleAll.projectFirst #[none, none, none, some p, some pP, some valPure, some hP]
        | (``Phrase.projectSecond, #[_, _, _, p]) => do
            let some pP ← buildPure 128 info.fo p | return none
            let some hP ← buildAdmissibleAll fuel info p pP | return none
            some <$> mkAppOptM ``AdmissibleAll.projectSecond #[none, none, none, some p, some pP, some valPure, some hP]
        | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
            let fn ← peelVal 32 fn
            match fn.consumeMData.getAppFnArgs with
            | (``Phrase.lam, #[_, _, _, body]) => do
                let some pRhs ← buildPure 128 info.fo rhs | return none
                let some hRhs ← buildAdmissibleAll fuel info rhs pRhs | return none
                let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
                let info' ← info.cons bound bFO bTr bFr
                let some pBody ← buildPure 128 info'.fo body | return none
                let some hBody ← buildAdmissibleAll fuel info' body pBody | return none
                some <$> mkAppOptM ``AdmissibleAll.letIn
                  #[none, none, none, some rhs, some body, some pRhs, some pBody, some valPure, some hRhs, some hBody]
            | _ => return none
        | (``Phrase.tabulate, #[_, shape, _, body]) => do
            let idxTy := mkApp (mkConst ``Ty.index) shape
            let info' ← info.cons idxTy
              (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape)
              (mkApp (mkConst ``tracked_index) shape)
              (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape)
            let pB ← mkAppM ``pure_cast #[body, valPure]
            let some hB ← buildAdmissibleAll fuel info' body pB | return none
            some <$> mkAppM ``AdmissibleAll.tabulate #[hB]
        | (``Phrase.tensorIndex, #[_, _, _, t, idx]) => do
            let some pT ← buildPure 128 info.fo t | return none
            let some pI ← buildPure 128 info.fo idx | return none
            let some hT ← buildAdmissibleAll fuel info t pT | return none
            let some hI ← buildAdmissibleAll fuel info idx pI | return none
            some <$> mkAppM ``AdmissibleAll.tensorIndex #[hT, hI]
        | (``Phrase.reduce, #[_, shape, _, op, num, tensor]) => do
            if !(← whnfR op).isConstOf ``Reduction.sum then return none
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let pT ← mkAppM ``pure_cast #[tensor, valPure]
                let some hT ← buildAdmissibleAll fuel info tensor pT | return none
                some <$> mkAppOptM ``AdmissibleAll.reduce_sum
                  #[some info.ctx, some shape, some d, some row, some tensor, some pT, some hT]
            | _ => return none
        | (``Phrase.dotGeneral, #[_, lhsShape, rhsShape, outShape, _, spec, num, valid, lhs, rhs]) => do
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let some pL ← buildPure 128 info.fo lhs | return none
                let some pR ← buildPure 128 info.fo rhs | return none
                let some hL ← buildAdmissibleAll fuel info lhs pL | return none
                let some hR ← buildAdmissibleAll fuel info rhs pR | return none
                some <$> mkAppOptM ``AdmissibleAll.dotGeneral
                  #[some info.ctx, some lhsShape, some rhsShape, some outShape, some d, some spec,
                    some row, some valid, some lhs, some rhs, some pL, some pR, some hL, some hR]
            | _ => return none
        | (``Phrase.scatterAdd, #[_, targetShape, updateShape, _, num, b, i, u]) => do
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let some pB ← buildPure 128 info.fo b | return none
                let some pI ← buildPure 128 info.fo i | return none
                let some pU ← buildPure 128 info.fo u | return none
                let some hB ← buildAdmissibleAll fuel info b pB | return none
                let some hI ← buildAdmissibleAll fuel info i pI | return none
                let some hU ← buildAdmissibleAll fuel info u pU | return none
                some <$> mkAppOptM ``AdmissibleAll.scatterAdd
                  #[some info.ctx, some targetShape, some updateShape, some d, some row,
                    some b, some i, some u, some pB, some pI, some pU, some hB, some hI, some hU]
            | _ => return none
        | (``Phrase.unary, #[_, _, _, op, x]) => do
            let pX ← mkAppM ``pure_cast #[x, valPure]
            let some hX ← buildAdmissibleAll fuel info x pX | return none
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``UnaryOp.widen, #[d, e, leD]) =>
                some <$> mkAppOptM ``AdmissibleAll.widen
                  #[some info.ctx, some d, some e, some leD, some x, some pX, some hX]
            | (``UnaryOp.neg, #[]) => some <$> mkAppM ``AdmissibleAll.neg #[hX]
            | (``UnaryOp.exp, #[]) => some <$> mkAppM ``AdmissibleAll.exp #[hX]
            | (``UnaryOp.log, #[]) => some <$> mkAppM ``AdmissibleAll.log #[hX]
            | (``UnaryOp.log1p, #[]) => some <$> mkAppM ``AdmissibleAll.log1p #[hX]
            | (``UnaryOp.sqrt, #[d, _, _]) => do
                let d ← whnfR d
                if d.isConstOf ``Domain.positive then
                  some <$> mkAppM ``AdmissibleAll.sqrt_pos #[hX]
                else if d.isConstOf ``Domain.nonneg then
                  let some hPos ← buildPosVal 128 info x pX | return none
                  some <$> mkAppM ``AdmissibleAll.sqrt_nonneg #[hX, hPos]
                else return none
            | (``UnaryOp.sin, #[]) => some <$> mkAppM ``AdmissibleAll.sin #[hX]
            | (``UnaryOp.cos, #[]) => some <$> mkAppM ``AdmissibleAll.cos #[hX]
            | (``UnaryOp.atan, #[]) => some <$> mkAppM ``AdmissibleAll.atan #[hX]
            | (``UnaryOp.tanh, #[]) => some <$> mkAppM ``AdmissibleAll.tanh #[hX]
            | (``UnaryOp.logNormalCdf, #[]) => some <$> mkAppM ``AdmissibleAll.logNormalCdf #[hX]
            | (``UnaryOp.clamp, #[]) => do
                let some hPos ← buildPosVal 128 info x pX | return none
                some <$> mkAppM ``AdmissibleAll.clamp_pos #[hX, hPos]
            | _ => return none
        | (``Phrase.valueSumCases, #[_, _, _, _, scrut, leftArm, rightArm]) => do
            let scrut ← peelVal 32 scrut
            match scrut.consumeMData.getAppFnArgs with
            | (``Phrase.unary, #[_, _, _, op, x]) => do
                match (← whnfR op).consumeMData.getAppFnArgs with
                | (``UnaryOp.classify, #[dom]) => do
                    if !(← whnfR dom).isConstOf ``Domain.positive then return none
                    let some pX ← buildPure 128 info.fo x | return none
                    let some hX ← buildAdmissibleAll fuel info x pX | return none
                    let some hPos ← buildPosVal 128 info x pX | return none
                    let foL ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons
                      #[mkConst ``RePPL.Ch.Syntax.FirstOrder.unit, info.fo]
                    let some pL ← buildPure 128 foL leftArm | return none
                    let posTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.positive)
                    let infoR ← info.cons posTy
                      (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.positive))
                      (mkApp (mkConst ``tracked_real) (mkConst ``Domain.positive))
                      (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                        (mkConst ``Domain.positive))
                    let some pR ← buildPure 128 infoR.fo rightArm | return none
                    let some hR ← buildAdmissibleAll fuel infoR rightArm pR | return none
                    some <$> mkAppOptM ``AdmissibleAll.classifyPositive
                      #[none, none, some x, some pX, some hX, some hPos, some leftArm, some pL,
                        some rightArm, some pR, some hR]
                | _ => return none
            | _ => return none
        | (``Phrase.binary, #[_, _, _, _, op, l, r]) => do
            let some pL ← buildPure 128 info.fo l | return none
            let some pR ← buildPure 128 info.fo r | return none
            let some hL ← buildAdmissibleAll fuel info l pL | return none
            let some hR ← buildAdmissibleAll fuel info r pR | return none
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``BinaryOp.add, #[d, e, res, row]) =>
                some <$> mkAppOptM ``AdmissibleAll.add
                  #[some info.ctx, some d, some e, some res, some row, some l, some r, some pL, some pR, some hL, some hR]
            | (``BinaryOp.sub, #[]) => some <$> mkAppM ``AdmissibleAll.sub #[hL, hR]
            | (``BinaryOp.mul, #[d, e, res, row]) =>
                some <$> mkAppOptM ``AdmissibleAll.mul
                  #[some info.ctx, some d, some e, some res, some row, some l, some r, some pL, some pR, some hL, some hR]
            | (``BinaryOp.div, #[d, e, res, row]) =>
                some <$> mkAppOptM ``AdmissibleAll.div
                  #[some info.ctx, some d, some e, some res, some row, some l, some r, some pL, some pR, some hL, some hR]
            | _ => return none
        | (``Phrase.atomEq, #[_, l, r]) => do
            let some pL ← buildPure 128 info.fo l | return none
            let some pR ← buildPure 128 info.fo r | return none
            let some hL ← buildAdmissibleAll fuel info l pL | return none
            let some hR ← buildAdmissibleAll fuel info r pR | return none
            some <$> mkAppM ``AdmissibleAll.atomEq #[hL, hR]
        | (``Phrase.indexEq, #[_, _, l, r]) => do
            let some pL ← buildPure 128 info.fo l | return none
            let some pR ← buildPure 128 info.fo r | return none
            let some hL ← buildAdmissibleAll fuel info l pL | return none
            let some hR ← buildAdmissibleAll fuel info r pR | return none
            some <$> mkAppM ``AdmissibleAll.indexEq #[hL, hR]
        | (``Phrase.ite, #[_, _, c, t, f]) => do
            let some pC ← buildPure 128 info.fo c | return none
            let some pT ← buildPure 128 info.fo t | return none
            let some pF ← buildPure 128 info.fo f | return none
            let some hC ← buildAdmissibleAll fuel info c pC | return none
            let some hT ← buildAdmissibleAll fuel info t pT | return none
            let some hF ← buildAdmissibleAll fuel info f pF | return none
            some <$> mkAppM ``AdmissibleAll.ite #[hC, hT, hF]
        | (``Phrase.rename, #[_, _, inner, _, ρ]) => do
            let innerTy ← whnfR (← inferType inner)
            match innerTy.consumeMData.getAppFnArgs with
            | (``Phrase, #[srcCtx, _]) => do
                let some srcInfo ← buildCtxInfo 64 srcCtx | return none
                let some pIn ← buildPure 128 srcInfo.fo inner | return none
                let some hIn ← buildAdmissibleAll fuel srcInfo inner pIn | return none
                some <$> mkAppM ``AdmissibleAll.rename #[ρ, hIn]
            | _ => return none
        | _ => failWith m!"buildAdmissibleAll: unsupported head {peeled.getAppFn}"
      if let some prf := res? then
        let prf ← if orig == peeled then pure prf else mkAppM ``admissibleAll_cast #[orig, valPure, prf]
        modify fun st => { st with admissibles := st.admissibles.insert (info.ctx, orig) prf }
        return some prf
      return none
where
  buildCtxInfo : Nat → Expr → MetaM (Option CtxInfo)
    | 0, _ => return none
    | fuel + 1, ctx => do
        match (← whnfR ctx).consumeMData.getAppFnArgs with
        | (``List.nil, _) =>
            return some {
              ctx := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Ty)
              fo := mkConst ``RePPL.Ch.Carrier.Space.FirstOrderContext.nil
              tracked := mkConst ``trackedCtx_nil
              free := mkConst ``ctxFree_nil
            }
        | (``List.cons, #[_, h, t]) => do
            let some (hFO, hTr, hFr) ← buildTyMeta 64 h | return none
            let some tailInfo ← buildCtxInfo fuel t | return none
            some <$> tailInfo.cons h hFO hTr hFr
        | _ => return none

/-- Prove `d.dualPrimal.isSome = true` (or `false` for `.unitInterval`). -/
def domainMovingProof (dom : Expr) : MetaM (Bool × Expr) := do
  let dom ← whnfR dom
  if dom.isConstOf ``Domain.unitInterval then
    return (false, ← mkEqRefl (mkConst ``Bool.false))
  return (true, ← mkEqRefl (mkConst ``Bool.true))

/-- Build `ValDiff val pure` compositionally for Fréchet differentiability. -/
def buildValDiff : Nat → CtxInfo → Expr → Expr → ReverseM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, info, val, valPure => do
      let orig ← instantiateMVars val
      if let some cached := (← get).valDiffs.get? (info.ctx, orig) then
        return some cached
      let peeled ← peelValCached 64 orig
      let res? ← do
        if let some inner ← matchRecompute? peeled then
          let pIn ← mkAppM ``RePPL.Ch.Surface.Derived.Recompute.pure_of_recompute #[valPure]
          let some hIn ← buildValDiff fuel info inner pIn | return none
          some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.recompute
            #[none, none, some inner, some valPure, some hIn]
        else if let some (_, bound, inner) ← matchWeaken? peeled then
          let some (_, _, _, _, tailInfo) := info.parent? | return none
          let some pIn ← buildPure 128 tailInfo.fo inner | return none
          let some hIn ← buildValDiff fuel tailInfo inner pIn | return none
          let ren ← mkWeakenRenaming tailInfo.ctx bound
          some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.rename #[ren, hIn]
        else match peeled.consumeMData.getAppFnArgs with
        | (``Phrase.var, #[_, _, v]) =>
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.var #[v, valPure]
        | (``Phrase.unit, #[_]) =>
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.unit #[some info.ctx]
        | (``Phrase.literal, #[_, _, form, c]) =>
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.literal
              #[some info.ctx, none, some form, some c]
        | (``Phrase.nullary, #[_, _, op]) =>
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.nullary
              #[some info.ctx, none, some op]
        | (``Phrase.pair, #[_, _, _, a, b]) => do
            let some pA ← buildPure 128 info.fo a | return none
            let some pB ← buildPure 128 info.fo b | return none
            let some hA ← buildValDiff fuel info a pA | return none
            let some hB ← buildValDiff fuel info b pB | return none
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.pair #[hA, hB]
        | (``Phrase.projectFirst, #[_, _, _, p]) => do
            let some pP ← buildPure 128 info.fo p | return none
            let some hP ← buildValDiff fuel info p pP | return none
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.projectFirst
              #[none, none, none, some p, some pP, some valPure, some hP]
        | (``Phrase.projectSecond, #[_, _, _, p]) => do
            let some pP ← buildPure 128 info.fo p | return none
            let some hP ← buildValDiff fuel info p pP | return none
            some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.projectSecond
              #[none, none, none, some p, some pP, some valPure, some hP]
        | (``Phrase.app, #[_, bound, _, fn, rhs]) => do
            let fn ← peelVal 32 fn
            match fn.consumeMData.getAppFnArgs with
            | (``Phrase.lam, #[_, _, _, body]) => do
                let some pRhs ← buildPure 128 info.fo rhs | return none
                let some hRhs ← buildValDiff fuel info rhs pRhs | return none
                let some (bFO, bTr, bFr) ← buildTyMeta 64 bound | return none
                let info' ← info.cons bound bFO bTr bFr
                let some pBody ← buildPure 128 info'.fo body | return none
                let some hBody ← buildValDiff fuel info' body pBody | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.letIn
                  #[none, none, none, some rhs, some body, some pRhs, some pBody, some valPure, some hRhs, some hBody]
            | _ => return none
        | (``Phrase.tabulate, #[_, shape, _, body]) => do
            let idxTy := mkApp (mkConst ``Ty.index) shape
            let info' ← info.cons idxTy
              (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.index) shape)
              (mkApp (mkConst ``tracked_index) shape)
              (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.index) shape)
            let pB ← mkAppM ``pure_cast #[body, valPure]
            let some hB ← buildValDiff fuel info' body pB | return none
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.tabulate #[hB]
        | (``Phrase.tensorIndex, #[_, _, _, t, idx]) => do
            let some pT ← buildPure 128 info.fo t | return none
            let some pI ← buildPure 128 info.fo idx | return none
            let some hT ← buildValDiff fuel info t pT | return none
            let some hI ← buildValDiff fuel info idx pI | return none
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.tensorIndex #[hT, hI]
        | (``Phrase.reduce, #[_, shape, _, op, num, tensor]) => do
            if !(← whnfR op).isConstOf ``Reduction.sum then return none
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let pT ← mkAppM ``pure_cast #[tensor, valPure]
                let some hT ← buildValDiff fuel info tensor pT | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.reduce_sum
                  #[some info.ctx, some shape, some d, some row, some tensor, some pT, some hT]
            | _ => return none
        | (``Phrase.dotGeneral, #[_, lhsShape, rhsShape, outShape, _, spec, num, valid, lhs, rhs]) => do
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let some pL ← buildPure 128 info.fo lhs | return none
                let some pR ← buildPure 128 info.fo rhs | return none
                let some hL ← buildValDiff fuel info lhs pL | return none
                let some hR ← buildValDiff fuel info rhs pR | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.dotGeneral
                  #[some info.ctx, some lhsShape, some rhsShape, some outShape, some d, some spec,
                    some row, some valid, some lhs, some rhs, some pL, some pR, some hL, some hR]
            | _ => return none
        | (``Phrase.scatterAdd, #[_, targetShape, updateShape, _, num, b, i, u]) => do
            match (← whnfR num).consumeMData.getAppFnArgs with
            | (``Numeric.real, #[d, row]) => do
                let some pB ← buildPure 128 info.fo b | return none
                let some pI ← buildPure 128 info.fo i | return none
                let some pU ← buildPure 128 info.fo u | return none
                let some hB ← buildValDiff fuel info b pB | return none
                let some hI ← buildValDiff fuel info i pI | return none
                let some hU ← buildValDiff fuel info u pU | return none
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.scatterAdd
                  #[some info.ctx, some targetShape, some updateShape, some d, some row,
                    some b, some i, some u, some pB, some pI, some pU, some hB, some hI, some hU]
            | _ => return none
        | (``Phrase.unary, #[_, _, _, op, x]) => do
            let pX ← mkAppM ``pure_cast #[x, valPure]
            let some hX ← buildValDiff fuel info x pX | return none
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``UnaryOp.widen, #[d, e, leD]) => do
                let (mD, hd) ← domainMovingProof d
                let (mE, he) ← domainMovingProof e
                if mD && mE then
                  some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.widen
                    #[some info.ctx, some d, some e, some leD, some hd, some he, some x, some pX, some hX]
                else if !mD && mE then
                  some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.widen_nonmoving
                    #[some info.ctx, some d, some e, some leD, some hd, some he, some x, some pX, some hX]
                else return none
            | (``UnaryOp.neg, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.neg #[hX]
            | (``UnaryOp.exp, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.exp #[hX]
            | (``UnaryOp.log, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.log #[hX]
            | (``UnaryOp.log1p, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.log1p #[hX]
            | (``UnaryOp.sqrt, #[d, _, _]) => do
                let d ← whnfR d
                if d.isConstOf ``Domain.positive then
                  some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.sqrt_pos #[hX]
                else if d.isConstOf ``Domain.nonneg then
                  let some hPos ← buildPosVal 128 info x pX | return none
                  some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.sqrt_nonneg #[hX, hPos]
                else return none
            | (``UnaryOp.sin, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.sin #[hX]
            | (``UnaryOp.cos, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.cos #[hX]
            | (``UnaryOp.atan, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.atan #[hX]
            | (``UnaryOp.tanh, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.tanh #[hX]
            | (``UnaryOp.logNormalCdf, #[]) => some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.logNormalCdf #[hX]
            | (``UnaryOp.clamp, #[]) => do
                let some hPos ← buildPosVal 128 info x pX | return none
                some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.clamp_pos #[hX, hPos]
            | _ => return none
        | (``Phrase.valueSumCases, #[_, _, _, _, scrut, leftArm, rightArm]) => do
            let scrut ← peelVal 32 scrut
            match scrut.consumeMData.getAppFnArgs with
            | (``Phrase.unary, #[_, _, _, op, x]) => do
                match (← whnfR op).consumeMData.getAppFnArgs with
                | (``UnaryOp.classify, #[dom]) => do
                    if !(← whnfR dom).isConstOf ``Domain.positive then return none
                    let some pX ← buildPure 128 info.fo x | return none
                    let some hX ← buildValDiff fuel info x pX | return none
                    let some hPos ← buildPosVal 128 info x pX | return none
                    let foL ← mkAppM ``RePPL.Ch.Carrier.Space.FirstOrderContext.cons
                      #[mkConst ``RePPL.Ch.Syntax.FirstOrder.unit, info.fo]
                    let some pL ← buildPure 128 foL leftArm | return none
                    let posTy := mkApp (mkConst ``Ty.real) (mkConst ``Domain.positive)
                    let infoR ← info.cons posTy
                      (mkApp (mkConst ``RePPL.Ch.Syntax.FirstOrder.real) (mkConst ``Domain.positive))
                      (mkApp (mkConst ``tracked_real) (mkConst ``Domain.positive))
                      (mkApp (mkConst ``RePPL.Inference.ADEV.Reverse.Interface.SumFree.real)
                        (mkConst ``Domain.positive))
                    let some pR ← buildPure 128 infoR.fo rightArm | return none
                    let some hR ← buildValDiff fuel infoR rightArm pR | return none
                    some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.classifyPositive
                      #[none, none, some x, some pX, some hX, some hPos, some leftArm, some pL,
                        some rightArm, some pR, some hR]
                | _ => return none
            | _ => return none
        | (``Phrase.binary, #[_, _, _, _, op, l, r]) => do
            let some pL ← buildPure 128 info.fo l | return none
            let some pR ← buildPure 128 info.fo r | return none
            let some hL ← buildValDiff fuel info l pL | return none
            let some hR ← buildValDiff fuel info r pR | return none
            let op ← whnfR op
            match op.consumeMData.getAppFnArgs with
            | (``BinaryOp.add, #[d, e, res, row]) => do
                let (_, hd) ← domainMovingProof d
                let (_, he) ← domainMovingProof e
                let (_, hr) ← domainMovingProof res
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.add
                  #[some info.ctx, some d, some e, some res, some row, some hd, some he, some hr,
                    some l, some r, some pL, some pR, some hL, some hR]
            | (``BinaryOp.sub, #[]) =>
                some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.sub #[hL, hR]
            | (``BinaryOp.mul, #[d, e, res, row]) => do
                let (_, hd) ← domainMovingProof d
                let (_, he) ← domainMovingProof e
                let (_, hr) ← domainMovingProof res
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.mul
                  #[some info.ctx, some d, some e, some res, some row, some hd, some he, some hr,
                    some l, some r, some pL, some pR, some hL, some hR]
            | (``BinaryOp.div, #[d, e, res, row]) => do
                let (_, hd) ← domainMovingProof d
                let (_, he) ← domainMovingProof e
                let (_, hr) ← domainMovingProof res
                some <$> mkAppOptM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.div_nonzero
                  #[some info.ctx, some d, some e, some res, some row, some hd, some he, some hr,
                    some l, some r, some pL, some pR, some hL, some hR]
            | _ => return none
        | (``Phrase.atomEq, #[_, l, r]) => do
            let some pL ← buildPure 128 info.fo l | return none
            let some pR ← buildPure 128 info.fo r | return none
            let some hL ← buildValDiff fuel info l pL | return none
            let some hR ← buildValDiff fuel info r pR | return none
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.atomEq #[hL, hR]
        | (``Phrase.indexEq, #[_, _, l, r]) => do
            let some pL ← buildPure 128 info.fo l | return none
            let some pR ← buildPure 128 info.fo r | return none
            let some hL ← buildValDiff fuel info l pL | return none
            let some hR ← buildValDiff fuel info r pR | return none
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.indexEq #[hL, hR]
        | (``Phrase.ite, #[_, _, c, t, f]) => do
            let some pC ← buildPure 128 info.fo c | return none
            let some pT ← buildPure 128 info.fo t | return none
            let some pF ← buildPure 128 info.fo f | return none
            let some hC ← buildValDiff fuel info c pC | return none
            let some hT ← buildValDiff fuel info t pT | return none
            let some hF ← buildValDiff fuel info f pF | return none
            some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.ite #[hC, hT, hF]
        | (``Phrase.rename, #[_, _, inner, _, ρ]) => do
            let innerTy ← whnfR (← inferType inner)
            match innerTy.consumeMData.getAppFnArgs with
            | (``Phrase, #[srcCtx, _]) => do
                let some srcInfo ← buildAdmissibleAll.buildCtxInfo 64 srcCtx | return none
                let some pIn ← buildPure 128 srcInfo.fo inner | return none
                let some hIn ← buildValDiff fuel srcInfo inner pIn | return none
                some <$> mkAppM ``RePPL.Inference.ADEV.Reverse.Regular.ValDiff.rename #[ρ, hIn]
            | _ => return none
        | _ => return none
      if let some prf := res? then
        let prf ← if orig == peeled then pure prf else mkAppM ``valDiff_cast #[orig, valPure, prf]
        modify fun st => { st with valDiffs := st.valDiffs.insert (info.ctx, orig) prf }
        return some prf
      return none


end RePPL.Inference.Derive.Reverse
