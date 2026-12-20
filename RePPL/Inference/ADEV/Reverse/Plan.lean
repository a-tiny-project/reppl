module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.ADEV.Reverse.ReverseExact
public import RePPL.Inference.ADEV.Reverse.ReverseUnbiased
public import RePPL.Inference.ADEV.Reverse.Unzip.DiagonalNormal
public import RePPL.Inference.ADEV.Reverse.Unzip.Positive
public import RePPL.Inference.ADEV.Reverse.Envelope
import RePPL.Inference.Core.RequestMetadata
meta import RePPL.Inference.Core.RequestMetadata
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! Flat reverse-mode plan combinators (`SplitBuilt`) and `@[qualified_plan]`
registrations (`adevReverseExactPlan`, `adevStagedPlan`) for `derive`.

`SplitBuilt` couples a sound ADEV `Built` with its reverse-mode `CodeSplit` and
optional unweighted/point-mass witnesses. Every combinator constructs `Built`
and `CodeSplit` side-by-side without `Refinement.reconstruct (adevBuild ...)`,
so `derive`'s reverse site fold can bind intermediate sites with local `let`
names and keep heartbeat costs linear in program size.

`adevReverseExactPlan` (`@[qualified_plan drawFree]`) answers `GradientAnswer`
on draw-free regular programs and refuses stochastic programs in O(1) via
`Continuous.drawFreeReader`. `adevStagedPlan` (`@[qualified_plan]`) answers
`StagedAnswer` on general programs, composing with `gradientOfStaged` and
`unbiasedOfLine` to discharge `LineUnbiasedGradientAnswer` and
`UnbiasedGradientAnswer`. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Plan

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Reduce RePPL.Ch.Syntax RePPL.Ch.Meaning.Measurable RePPL.Ch.Carrier.Space
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Code
open RePPL.Inference.ADEV.Dual.Core
open RePPL.Inference.ADEV.Dual.Admissibility
open RePPL.Inference.ADEV.Rules
open RePPL.Inference.ADEV.Rules.Score
open RePPL.Inference.ADEV.Reverse.Interface
open RePPL.Inference.ADEV.Reverse.Linear.Phrase
open RePPL.Inference.ADEV.Reverse.Staging
open RePPL.Inference.ADEV.Reverse.Staged
open RePPL.Inference.ADEV.Reverse.Unzip
open RePPL.Inference.ADEV.Reverse.Regular
open RePPL.Inference.ADEV.Reverse.Envelope
open Probability.Real.Construction
open Probability.Analysis.Real.FiniteVector
open RePPL.Ch.Carrier.Scalar
open RePPL.Ch.Surface.Derived.Recompute
open RePPL.Inference.ADEV.Dual
open RePPL.Distributions.Normal.Polar.Family.Kernel (gaussian)

/-! ### Compositional `AdmissibleAll` combinators (zero `AdmissibleVia` unfolding) -/

/-- Uniform admissibility under any environment lift, allowing O(AST size)
compositional admissibility proofs without kernel unfolding of `AdmissibleVia`. -/
def AdmissibleAll {context : Ctx} {ty : Ty} (value : Val context ty) (pure : Pure value) : Prop :=
  ∀ {outer : Ctx} (lift : Env base outer → Env base context) (env : Env base outer),
    AdmissibleVia .two lift value pure env

namespace AdmissibleAll

theorem toForall {context : Ctx} {ty : Ty} {value : Val context ty} {pure : Pure value}
    (h : AdmissibleAll value pure) : ∀ env, Admissible .two value pure env :=
  fun env => h id env

theorem toAlongRelated {context : Ctx} {ty : Ty} {domain : Env base context → Prop}
    {value : Val context ty} {pure : Pure value}
    (h : AdmissibleAll value pure) :
    AlongRelated context domain fun curve _ => Admissible .two value pure (curve zero) :=
  fun curve _ _ _ => h id (curve zero)

theorem toAlongRelated1 {context : Ctx} {first ty : Ty} {domain : Env base context → Prop}
    {value : Val (first :: context) ty} {pure : Pure value}
    (h : AdmissibleAll value pure) :
    AlongRelated context domain fun curve _ => ∀ z, Admissible .two value pure (z, curve zero) :=
  fun curve _ _ _ z => h id (z, curve zero)

theorem toAlongRelated2 {context : Ctx} {a b ty : Ty} {domain : Env base context → Prop}
    {value : Val (b :: a :: context) ty} {pure : Pure value}
    (h : AdmissibleAll value pure) :
    AlongRelated context domain fun curve _ => ∀ z1 z2, Admissible .two value pure (z2, z1, curve zero) :=
  fun curve _ _ _ z1 z2 => h id (z2, z1, curve zero)

theorem var {context : Ctx} {ty : Ty} (v : Var context ty) (ht : ty.total = true) :
    AdmissibleAll (Phrase.var v) ht := fun _ _ => True.intro

theorem unit {context : Ctx} : AdmissibleAll (Phrase.unit (context := context)) rfl :=
  fun _ _ => True.intro

theorem literal {context : Ctx} {ty : Ty} (form : LiteralForm .top ty) (c : form.Carrier) :
    AdmissibleAll (Phrase.literal (context := context) form c) rfl := fun _ _ => True.intro

theorem nullary {context : Ctx} {ty : Ty} (op : NullaryOp ty) :
    AdmissibleAll (Phrase.nullary (context := context) op) rfl := fun _ _ => True.intro

theorem pair {context : Ctx} {l r : Ty} {a : Val context l} {b : Val context r}
    {pa : Pure a} {pb : Pure b} (ha : AdmissibleAll a pa) (hb : AdmissibleAll b pb) :
    AdmissibleAll (Phrase.pair a b) (Bool.and_eq_true_iff.mpr ⟨pa, pb⟩) :=
  fun lift env => ⟨ha lift env, hb lift env⟩

theorem projectFirst {context : Ctx} {l r : Ty} {p : Val context (.product l r)}
    {pp : Pure p} {fullPure : Pure (Phrase.projectFirst p)} (hp : AdmissibleAll p pp) :
    AdmissibleAll (Phrase.projectFirst p) fullPure := fun lift env => hp lift env

theorem projectSecond {context : Ctx} {l r : Ty} {p : Val context (.product l r)}
    {pp : Pure p} {fullPure : Pure (Phrase.projectSecond p)} (hp : AdmissibleAll p pp) :
    AdmissibleAll (Phrase.projectSecond p) fullPure := fun lift env => hp lift env

theorem recompute {context : Ctx} {ty : Ty} {x : Val context ty}
    {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (hx : AdmissibleAll x (pure_of_recompute fullPure)) :
    AdmissibleAll (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure :=
  fun lift env => ⟨hx lift env, True.intro⟩

theorem letIn {context : Ctx} {bound res : Ty}
    {rhs : Val context bound} {body : Val (bound :: context) res}
    {prhs : Pure rhs} {pbody : Pure body} {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)}
    (hrhs : AdmissibleAll rhs prhs) (hbody : AdmissibleAll body pbody) :
    AdmissibleAll (Phrase.app (Phrase.lam body) rhs) fullPure :=
  fun lift env => ⟨fun input => hbody (liftHead lift) (input, env), hrhs lift env⟩

theorem tabulate {context : Ctx} {shape : Shape} {elem : Ty}
    {body : Val (.index shape :: context) elem} {pbody : Pure body}
    (hbody : AdmissibleAll body pbody) :
    AdmissibleAll (Phrase.tabulate body) pbody :=
  fun lift env idx => hbody (liftHead lift) (idx, env)

theorem tensorIndex {context : Ctx} {shape : Shape} {elem : Ty}
    {tensor : Val context (.tensor shape elem)} {index : Val context (.index shape)}
    {pt : Pure tensor} {pi : Pure index}
    (ht : AdmissibleAll tensor pt) (hi : AdmissibleAll index pi) :
    AdmissibleAll (Phrase.tensorIndex tensor index) (Bool.and_eq_true_iff.mpr ⟨pt, pi⟩) :=
  fun lift env => ⟨ht lift env, hi lift env⟩

theorem reduce_sum {context : Ctx} {shape : Shape} {d : Domain}
    {row : Domain.numericRow d = true}
    {tensor : Val context (.tensor shape (.real d))} {pt : Pure tensor}
    (ht : AdmissibleAll tensor pt) :
    AdmissibleAll (Phrase.reduce .sum (.real d row) tensor) pt :=
  fun lift env => ⟨ht lift env, True.intro⟩

theorem dotGeneral {context : Ctx} {lhsShape rhsShape outShape : Shape} {d : Domain}
    {spec : DotGeneralSpec} {row : Domain.numericRow d = true}
    {valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)}
    {lhs : Val context (.tensor lhsShape (.real d))}
    {rhs : Val context (.tensor rhsShape (.real d))}
    {pl : Pure lhs} {pr : Pure rhs}
    (hl : AdmissibleAll lhs pl) (hr : AdmissibleAll rhs pr) :
    AdmissibleAll (Phrase.dotGeneral spec (.real d row) valid lhs rhs)
      (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) :=
  fun lift env => ⟨hl lift env, hr lift env⟩

theorem scatterAdd {context : Ctx} {targetShape updateShape : Shape} {d : Domain}
    {row : Domain.numericRow d = true}
    {baseTensor : Val context (.tensor targetShape (.real d))}
    {indices : Val context (.tensor updateShape (.index targetShape))}
    {updates : Val context (.tensor updateShape (.real d))}
    {pb : Pure baseTensor} {pi : Pure indices} {pu : Pure updates}
    (hb : AdmissibleAll baseTensor pb) (hi : AdmissibleAll indices pi) (hu : AdmissibleAll updates pu) :
    AdmissibleAll (Phrase.scatterAdd (.real d row) baseTensor indices updates)
      (Bool.and_eq_true_iff.mpr ⟨pb, Bool.and_eq_true_iff.mpr ⟨pi, pu⟩⟩) :=
  fun lift env => ⟨hb lift env, hi lift env, hu lift env⟩

theorem widen {context : Ctx} {d e : Domain} (leD : d ≤ e)
    {x : Val context (.real d)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary (.widen leD) x) px := fun lift env => hx lift env

theorem neg {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .neg x) px := fun lift env => hx lift env

theorem exp {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .exp x) px := fun lift env => hx lift env

theorem log {context : Ctx} {x : Val context (.real .positive)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .log x) px := fun lift env => hx lift env

theorem log1p {context : Ctx} {x : Val context (.real .aboveMinusOne)} {px : Pure x}
    (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .log1p x) px := fun lift env => hx lift env

theorem sqrt_pos {context : Ctx} {x : Val context (.real .positive)} {px : Pure x}
    (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary (.sqrt (d := .positive) (r := .positive) rfl) x) px :=
  fun lift env => hx lift env

theorem sqrt_nonneg {context : Ctx} {x : Val context (.real .nonneg)} {px : Pure x}
    (hx : AdmissibleAll x px) (pos : PosVal x px) :
    AdmissibleAll (Phrase.unary (.sqrt (d := .nonneg) (r := .nonneg) rfl) x) px :=
  fun lift env => ⟨hx lift env, Or.inl (pos (lift env))⟩

theorem sin {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .sin x) px := fun lift env => hx lift env

theorem cos {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .cos x) px := fun lift env => hx lift env

theorem atan {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .atan x) px := fun lift env => hx lift env

theorem tanh {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .tanh x) px := fun lift env => hx lift env

theorem logNormalCdf {context : Ctx} {x : Val context (.real .all)} {px : Pure x}
    (hx : AdmissibleAll x px) :
    AdmissibleAll (Phrase.unary .logNormalCdf x) px := fun lift env => hx lift env

theorem clamp_pos {context : Ctx} {x : Val context (.real .all)} {px : Pure x}
    (hx : AdmissibleAll x px) (pos : PosVal x px) :
    AdmissibleAll (Phrase.unary .clamp x) px :=
  fun lift env => ⟨hx lift env, Or.inl (nonzero_of_positive (pos (lift env)))⟩

theorem classifyPositive {context : Ctx} {res : Ty}
    {x : Val context (.real .all)} {px : Pure x} (hx : AdmissibleAll x px) (pos : PosVal x px)
    {leftArm : Val (.unit :: context) res} {pl : Pure leftArm}
    {rightArm : Val (.real .positive :: context) res} {pr : Pure rightArm}
    (hr : AdmissibleAll rightArm pr) :
    AdmissibleAll (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm)
      (Bool.and_eq_true_iff.mpr ⟨px, Bool.and_eq_true_iff.mpr ⟨pl, pr⟩⟩) := by
  intro outer lift env
  refine ⟨⟨hx lift env, Or.inl (nonzero_of_positive (pos (lift env)))⟩, ?_⟩
  have hCl : (Phrase.unary (.classify .positive) x).eval base px (lift env) =
      Sum.inr ⟨(x.eval base px (lift env)).val, pos (lift env)⟩ := by
    simp only [phrase_eval, UnaryOp.eval]
    exact RePPL.Ch.Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) (pos (lift env))
  refine ⟨fun value hv => ?_, fun value _ => hr _ env⟩
  rw [hCl] at hv
  cases hv

theorem add {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : AdmissibleAll x px) (hy : AdmissibleAll y py) :
    AdmissibleAll (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  fun lift env => ⟨hx lift env, hy lift env⟩

theorem sub {context : Ctx} {x y : Val context (.real .all)}
    {px : Pure x} {py : Pure y} (hx : AdmissibleAll x px) (hy : AdmissibleAll y py) :
    AdmissibleAll (Phrase.binary .sub x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  fun lift env => ⟨hx lift env, hy lift env⟩

theorem mul {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : AdmissibleAll x px) (hy : AdmissibleAll y py) :
    AdmissibleAll (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  fun lift env => ⟨hx lift env, hy lift env⟩

theorem div {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : AdmissibleAll x px) (hy : AdmissibleAll y py) :
    AdmissibleAll (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  fun lift env => ⟨hx lift env, hy lift env⟩

theorem atomEq {context : Ctx} {x y : Val context .atom}
    {px : Pure x} {py : Pure y} (hx : AdmissibleAll x px) (hy : AdmissibleAll y py) :
    AdmissibleAll (Phrase.atomEq x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  fun lift env => ⟨hx lift env, hy lift env⟩

theorem indexEq {context : Ctx} {shape : Shape} {x y : Val context (.index shape)}
    {px : Pure x} {py : Pure y} (hx : AdmissibleAll x px) (hy : AdmissibleAll y py) :
    AdmissibleAll (Phrase.indexEq x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  fun lift env => ⟨hx lift env, hy lift env⟩

theorem ite {context : Ctx} {res : Ty}
    {c : Val context .bool} {t f : Val context res}
    {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (hc : AdmissibleAll c pc) (ht : AdmissibleAll t pt) (hf : AdmissibleAll f pf) :
    AdmissibleAll (Phrase.ite c t f) (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) :=
  fun lift env => ⟨hc lift env, fun _ => ht lift env, fun _ => hf lift env⟩

theorem rename {src tgt : Ctx} {ty : Ty} (ρ : Renaming src tgt)
    {x : Val src ty} {px : Pure x} (hx : AdmissibleAll x px) :
    AdmissibleAll (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) := fun lift env =>
  (AdmissibleVia.rename_iff (side := .two) x ρ lift ((Phrase.admitted_rename x ρ).trans px) env).mpr
    (hx (fun e => ρ.eval base (lift e)) env)

end AdmissibleAll

/-- Transport a `ValueSplit` across a syntactic equality of values. -/
@[trust_claim] noncomputable def valueSplitOfEq {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resTracked : Tracked ty}
    {v1 v2 : Val context ty} {p1 : Pure v1} {p2 : Pure v2}
    (eq : v1 = v2) (split : ValueSplit tracked resTracked v2 p2) :
    ValueSplit tracked resTracked v1 p1 := by
  subst eq
  exact split

/-- Weaken a `ValueSplit` under one additional context binder `bound` in O(1),
without pushing `Phrase.rename` into the value AST. -/
@[trust_claim] noncomputable def valueSplitWeaken {context : Ctx} {ty : Ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    (ctxFree : SumFree (ctxTy context))
    (bound : Ty) (boundFree : SumFree bound) (boundTracked : Tracked bound)
    {value : Val context ty} {pure : Pure value}
    (s : ValueSplit tracked resultTracked value pure) :
    ValueSplit (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) resultTracked
      (value.weaken bound) (rename_pure_val pure (Renaming.weaken bound)) where
  free := s.free
  firstOrder := s.firstOrder
  saved := s.saved
  savedType := s.savedType
  primalAndTape := s.primalAndTape.weaken bound
  primalAndTape_pure := rename_pure_val s.primalAndTape_pure (Renaming.weaken bound)
  primal_eq env := by
    rcases env with ⟨head, tail⟩
    rw [Val.eval_weakened s.primalAndTape bound _ s.primalAndTape_pure head tail,
      Val.eval_weakened value bound _ pure head tail]
    exact s.primal_eq tail
  residual {tapeContext} env envSubst tape :=
    let envTail := fun st => (env st).2
    let substTail : TapeSubst context tapeContext :=
      ⟨fun v => envSubst.subst (.tail v), fun v h => envSubst.admits (.tail v) h⟩
    .compose
      (.transport (sourcePoint := fun st => value.eval base pure (envTail st))
        (targetPoint := fun st =>
          (value.weaken bound).eval base (rename_pure_val pure (Renaming.weaken bound)) (env st))
        s.free)
      (.compose (s.residual envTail substTail tape) .snd)
  reads _ _ _ := by
    dsimp only [Linear.Lin.Reads, Linear.Lin.Every]
    exact ⟨freeEnds (.product boundFree ctxFree) s.free,
      freeEnds s.free s.free,
      freeEnds (.product boundFree ctxFree) s.free,
      s.reads _ _ _,
      freeEnds (.product boundFree ctxFree) ctxFree⟩
  dual_eq {tapeContext} env envSubst tape recorded dir envAgrees consistent := by
    let envTail := fun st => (env st).2
    let substTail : TapeSubst context tapeContext :=
      ⟨fun v => envSubst.subst (.tail v), fun v h => envSubst.admits (.tail v) h⟩
    have hAgreesTail : Substitution.Agrees base substTail.subst (envTail recorded) recorded :=
      fun {_} v h => envAgrees (.tail v) h
    have hConsistentTail :
        tape.at recorded = s.primalAndTape.eval base s.primalAndTape_pure (envTail recorded) := by
      refine consistent.trans ?_
      exact Val.eval_weakened s.primalAndTape bound _ s.primalAndTape_pure _ _
    have hS := s.dual_eq envTail substTail tape recorded dir.2 hAgreesTail hConsistentTail
    have hDualTail : ∀ (ctx : Ctx) {target : Ctx} (b : Ty) (r : Renaming ctx target)
        {t : Ty} (v : Var (Dual.Core.dualCtx ctx) t),
        Dual.Core.dualRenaming (fun {u} (w : Var ctx u) => @Var.tail target u b (r w)) v =
          @Var.tail (Dual.Core.dualCtx target) t (Dual.Core.dualTy b)
            (Dual.Core.dualRenaming r v) := by
      intro ctx
      induction ctx with
      | nil => intro _ _ _ _ v; nomatch v
      | cons _ _ ih =>
          intro _ b r _ v
          cases v with
          | head => rfl
          | tail v => exact ih b (fun w => r (.tail w)) v
    have hDualId : ∀ (ctx : Ctx) {t : Ty} (v : Var (Dual.Core.dualCtx ctx) t),
        Dual.Core.dualRenaming (fun {u} (w : Var ctx u) => w) v = v := by
      intro ctx
      induction ctx with
      | nil => intro _ v; nomatch v
      | cons head _ ih =>
          intro _ v
          cases v with
          | head => rfl
          | tail v =>
              exact (hDualTail _ head (fun w => w) v).trans (congrArg Var.tail (ih v))
    have hDualWeaken :
        (Dual.Core.dualRenaming (Renaming.weaken (context := context) bound) :
          Renaming (Dual.Core.dualCtx context) (Dual.Core.dualCtx (bound :: context))) =
        (Renaming.weaken (context := Dual.Core.dualCtx context) (Dual.Core.dualTy bound) :
          Renaming (Dual.Core.dualCtx context) (Dual.Core.dualCtx (bound :: context))) := by
      funext t v
      exact (hDualTail context bound (fun w => w) v).trans
        (congrArg Var.tail (hDualId context v))
    have hRen :
        Dual.Core.dualValue (value.weaken bound) =
          (Dual.Core.dualValue value).rename
            (Dual.Core.dualRenaming (Renaming.weaken (context := context) bound)) :=
      Dual.Core.dualPhrase_rename value (Renaming.weaken (context := context) bound)
    have hEvalEq : ∀ {p q : Val (Dual.Core.dualCtx (bound :: context)) (Dual.Core.dualTy ty)}
        (hp : Pure p) (hq : Pure q) (_ : p = q)
        (e : Env base (Dual.Core.dualCtx (bound :: context))),
        p.eval base hp e = q.eval base hq e := by
      intro _ _ _ _ h _; subst h; rfl
    have hLHS :
        (Dual.Core.dualValue (value.weaken bound)).eval base
            (Dual.Core.dualValue_pure (rename_pure_val pure (Renaming.weaken bound)))
            (zipEnv (⟨boundTracked, tracked⟩ : TrackedCtx (bound :: context)) (env recorded) dir) =
          (Dual.Core.dualValue value).eval base (Dual.Core.dualValue_pure pure)
            (zipEnv tracked (envTail recorded) dir.2) := by
      refine (hEvalEq _ (rename_pure_val (Dual.Core.dualValue_pure pure) _) hRen _).trans ?_
      refine (Val.eval_renamed _ _ _ (Dual.Core.dualValue_pure pure) _).trans ?_
      dsimp only [zipEnv]
      rw [hDualWeaken, Renaming.eval_weaken]
    refine hLHS.trans (hS.trans ?_)
    have hValEq :
        value.eval base pure (envTail recorded) =
          (value.weaken bound).eval base (rename_pure_val pure (Renaming.weaken bound)) (env recorded) :=
      (Val.eval_weakened value bound _ pure (env recorded).1 (env recorded).2).symm
    exact (zip_transport s.free resultTracked hValEq _).symm

/-- Build `ValueSplit.tabulateGather` directly from `ValueSplit`s of the table and index expression. -/
@[trust_claim] noncomputable def valueSplitTabulateGather {context : Ctx}
    {targetShape updateShape : Shape} {domain : Domain} (row : domain.numericRow = true)
    {tracked : TrackedCtx context} (ctxFree : SumFree (ctxTy context))
    {table : Val context (.tensor targetShape (.real domain))} {tablePure : Pure table}
    {idxExpr : Val (.index updateShape :: context) (.index targetShape)} {idxPure : Pure idxExpr}
    (sTable : ValueSplit tracked trivial table tablePure)
    (sIdx : ValueSplit (⟨trivial, tracked⟩ : TrackedCtx (.index updateShape :: context))
      (trivial : Tracked (.index targetShape)) idxExpr idxPure) :
    ValueSplit tracked (trivial : Tracked (.tensor updateShape (.real domain)))
      (Phrase.tabulate (Phrase.tensorIndex (table.weaken (.index updateShape)) idxExpr))
      (Bool.and_eq_true_iff.mpr ⟨rename_pure_val tablePure _, idxPure⟩) :=
  ValueSplit.tabulateGather (idxExpr := idxExpr) (idxPure := idxPure) row ctxFree sTable fun env dir u => by
    have h := sIdx.dual_root (u, env) ((), dir)
    simpa only [zipEnv, zip, ty_walk, zipAlgebra] using h

/-! ### Compositional draw-polynomial combinators (`ValConstIn`, `ValAffineIn`, `ValQuadIn`) -/

/-- `value` does not depend on the standard Normal draw along `envOf`. -/
def ValConstIn {context : Ctx} {ty : Ty} (envOf : selection.Carrier → Env base context)
    (value : Val context ty) (pure : Pure value) : Prop :=
  ∀ draw, value.eval base pure (envOf draw) = value.eval base pure (envOf zero)

/-- Real-valued `value` is affine in the standard Normal draw along `envOf`. -/
def ValAffineIn {context : Ctx} {d : Domain} (envOf : selection.Carrier → Env base context)
    (value : Val context (.real d)) (pure : Pure value) : Prop :=
  Quadratic.AffineIn (fun draw => (value.eval base pure (envOf draw)).val)

/-- Real-valued `value` is quadratic in the standard Normal draw along `envOf`. -/
def ValQuadIn {context : Ctx} {d : Domain} (envOf : selection.Carrier → Env base context)
    (value : Val context (.real d)) (pure : Pure value) : Prop :=
  RePPL.Inference.ADEV.Distributions.Normal.Quadratic
    (fun draw => (value.eval base pure (envOf draw)).val)

namespace ValConstIn

theorem of_env_const {context : Ctx} {ty : Ty} (env : Env base context)
    (value : Val context ty) (pure : Pure value) :
    ValConstIn (fun _ => env) value pure := fun _ => rfl

theorem of_var {context : Ctx} {ty : Ty} {envOf : selection.Carrier → Env base context}
    (v : Var context ty) (ht : ty.total = true)
    (h : ∀ draw, Var.get base v (envOf draw) = Var.get base v (envOf zero)) :
    ValConstIn envOf (Phrase.var v) ht := fun draw => by
  simp only [phrase_eval]
  exact h draw

theorem unit {context : Ctx} (envOf : selection.Carrier → Env base context) :
    ValConstIn envOf (Phrase.unit (context := context)) rfl := fun _ => by
  simp only [phrase_eval]

theorem literal {context : Ctx} {ty : Ty} (envOf : selection.Carrier → Env base context)
    (form : LiteralForm .top ty) (c : form.Carrier) :
    ValConstIn envOf (Phrase.literal form c) rfl := fun _ => by
  simp only [phrase_eval]

theorem nullary {context : Ctx} {ty : Ty} (envOf : selection.Carrier → Env base context)
    (op : NullaryOp ty) :
    ValConstIn envOf (Phrase.nullary op) rfl := fun _ => by
  simp only [phrase_eval]

theorem rename {src tgt : Ctx} {ty : Ty} {envOf : selection.Carrier → Env base tgt}
    (ρ : Renaming src tgt) {x : Val src ty} {px : Pure x}
    (hx : ValConstIn (fun d => ρ.eval base (envOf d)) x px) :
    ValConstIn envOf (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) := fun draw => by
  rw [Phrase.eval_rename]
  exact hx draw

theorem weaken_const {context : Ctx} {bound ty : Ty}
    (headOf : selection.Carrier → bound.denote base) (tail : Env base context)
    (x : Val context ty) (px : Pure x) :
    ValConstIn (context := bound :: context) (fun d => (headOf d, tail)) (x.weaken bound)
      (rename_pure_val px (Renaming.weaken bound)) := fun draw => by
  rw [Val.eval_weakened x bound _ px (headOf draw) tail,
    Val.eval_weakened x bound _ px (headOf zero) tail]

theorem pair {context : Ctx} {l r : Ty} {envOf : selection.Carrier → Env base context}
    {a : Val context l} {b : Val context r} {pa : Pure a} {pb : Pure b}
    (ha : ValConstIn envOf a pa) (hb : ValConstIn envOf b pb) :
    ValConstIn envOf (Phrase.pair a b) (Bool.and_eq_true_iff.mpr ⟨pa, pb⟩) := fun draw => by
  simp only [phrase_eval]; rw [ha draw, hb draw]

theorem projectFirst {context : Ctx} {l r : Ty} {envOf : selection.Carrier → Env base context}
    {p : Val context (.product l r)} {pp : Pure p} {fullPure : Pure (Phrase.projectFirst p)}
    (hp : ValConstIn envOf p pp) :
    ValConstIn envOf (Phrase.projectFirst p) fullPure := fun draw => by
  simp only [phrase_eval]; exact congrArg Prod.fst (hp draw)

theorem projectSecond {context : Ctx} {l r : Ty} {envOf : selection.Carrier → Env base context}
    {p : Val context (.product l r)} {pp : Pure p} {fullPure : Pure (Phrase.projectSecond p)}
    (hp : ValConstIn envOf p pp) :
    ValConstIn envOf (Phrase.projectSecond p) fullPure := fun draw => by
  simp only [phrase_eval]; exact congrArg Prod.snd (hp draw)

theorem recompute {context : Ctx} {ty : Ty} {envOf : selection.Carrier → Env base context}
    {x : Val context ty} {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (hx : ValConstIn envOf x (pure_of_recompute fullPure)) :
    ValConstIn envOf (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure := fun draw => by
  rw [recompute_eval, recompute_eval]; exact hx draw

theorem letIn {context : Ctx} {bound res : Ty} {envOf : selection.Carrier → Env base context}
    {rhs : Val context bound} {body : Val (bound :: context) res}
    {prhs : Pure rhs} {pbody : Pure body} {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)}
    (hBody : ValConstIn (context := bound :: context)
      (fun d => (Ty.share base bound (rhs.eval base prhs (envOf d)), envOf d)) body pbody) :
    ValConstIn envOf (Phrase.app (Phrase.lam body) rhs) fullPure := fun draw => by
  simp only [phrase_eval]
  exact hBody draw

theorem atomEq {context : Ctx} {envOf : selection.Carrier → Env base context}
    {l r : Val context .atom} {pl : Pure l} {pr : Pure r}
    (hl : ValConstIn envOf l pl) (hr : ValConstIn envOf r pr) :
    ValConstIn envOf (Phrase.atomEq l r) (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := fun draw => by
  simp only [phrase_eval]; rw [hl draw, hr draw]

theorem indexEq {context : Ctx} {shape : Shape} {envOf : selection.Carrier → Env base context}
    {l r : Val context (.index shape)} {pl : Pure l} {pr : Pure r}
    (hl : ValConstIn envOf l pl) (hr : ValConstIn envOf r pr) :
    ValConstIn envOf (Phrase.indexEq l r) (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := fun draw => by
  simp only [phrase_eval]; rw [hl draw, hr draw]

theorem ite {context : Ctx} {res : Ty} {envOf : selection.Carrier → Env base context}
    {c : Val context .bool} {t f : Val context res} {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (hc : ValConstIn envOf c pc) (ht : ValConstIn envOf t pt) (hf : ValConstIn envOf f pf) :
    ValConstIn envOf (Phrase.ite c t f)
      (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) := fun draw => by
  simp only [phrase_eval]; rw [hc draw, ht draw, hf draw]

theorem unary {context : Ctx} {a b : Ty} {envOf : selection.Carrier → Env base context}
    (op : UnaryOp a b) {x : Val context a} {px : Pure x}
    (hx : ValConstIn envOf x px) :
    ValConstIn envOf (Phrase.unary op x) px := fun draw => by
  simp only [phrase_eval]; rw [hx draw]

theorem binary {context : Ctx} {a b c : Ty} {envOf : selection.Carrier → Env base context}
    (op : BinaryOp a b c) {l : Val context a} {r : Val context b} {pl : Pure l} {pr : Pure r}
    (hl : ValConstIn envOf l pl) (hr : ValConstIn envOf r pr) :
    ValConstIn envOf (Phrase.binary op l r) (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := fun draw => by
  simp only [phrase_eval]; rw [hl draw, hr draw]

theorem reduce_sum {context : Ctx} {shape : Shape} {d : Domain}
    {envOf : selection.Carrier → Env base context}
    {row : Domain.numericRow d = true} {t : Val context (.tensor shape (.real d))} {pt : Pure t}
    (ht : ValConstIn envOf t pt) :
    ValConstIn envOf (Phrase.reduce .sum (.real d row) t) pt := fun draw => by
  simp only [phrase_eval]; rw [ht draw]

theorem tabulate {context : Ctx} {shape : Shape} {elem : Ty}
    {envOf : selection.Carrier → Env base context}
    {body : Val (.index shape :: context) elem} {pb : Pure body}
    (hb : ∀ idx : Shape.Index shape,
      ValConstIn (context := .index shape :: context) (fun d => (idx, envOf d)) body pb) :
    ValConstIn envOf (Phrase.tabulate body) pb := fun draw => by
  simp only [phrase_eval]; funext idx; exact hb idx draw

theorem tensorIndex {context : Ctx} {shape : Shape} {elem : Ty}
    {envOf : selection.Carrier → Env base context}
    {t : Val context (.tensor shape elem)} {i : Val context (.index shape)}
    {pt : Pure t} {pi : Pure i}
    (ht : ValConstIn envOf t pt) (hi : ValConstIn envOf i pi) :
    ValConstIn envOf (Phrase.tensorIndex t i) (Bool.and_eq_true_iff.mpr ⟨pt, pi⟩) := fun draw => by
  simp only [phrase_eval]; rw [ht draw, hi draw]

theorem dotGeneral {context : Ctx} {lhsShape rhsShape outShape : Shape} {d : Domain}
    {envOf : selection.Carrier → Env base context}
    {spec : DotGeneralSpec} {row : Domain.numericRow d = true}
    {valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)}
    {lhs : Val context (.tensor lhsShape (.real d))}
    {rhs : Val context (.tensor rhsShape (.real d))}
    {pl : Pure lhs} {pr : Pure rhs}
    (hl : ValConstIn envOf lhs pl) (hr : ValConstIn envOf rhs pr) :
    ValConstIn envOf (Phrase.dotGeneral spec (.real d row) valid lhs rhs)
      (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := fun draw => by
  simp only [phrase_eval]; rw [hl draw, hr draw]

theorem scatterAdd {context : Ctx} {targetShape updateShape : Shape} {d : Domain}
    {envOf : selection.Carrier → Env base context}
    {row : Domain.numericRow d = true}
    {baseTensor : Val context (.tensor targetShape (.real d))}
    {indices : Val context (.tensor updateShape (.index targetShape))}
    {updates : Val context (.tensor updateShape (.real d))}
    {pb : Pure baseTensor} {pi : Pure indices} {pu : Pure updates}
    (hb : ValConstIn envOf baseTensor pb) (hi : ValConstIn envOf indices pi)
    (hu : ValConstIn envOf updates pu) :
    ValConstIn envOf (Phrase.scatterAdd (.real d row) baseTensor indices updates)
      (Bool.and_eq_true_iff.mpr ⟨pb, Bool.and_eq_true_iff.mpr ⟨pi, pu⟩⟩) := fun draw => by
  simp only [phrase_eval]; rw [hb draw, hi draw, hu draw]

end ValConstIn

namespace ValAffineIn

theorem of_const {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {px : Pure x} (h : ValConstIn envOf x px) :
    ValAffineIn envOf x px :=
  (Quadratic.AffineIn.const (x.eval base px (envOf zero)).val).congr fun draw =>
    congrArg Subtype.val (h draw).symm

theorem of_var {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    (v : Var context (.real d)) (ht : (Ty.real d).total = true)
    (h : Quadratic.AffineIn (fun draw => (Var.get base v (envOf draw)).val)) :
    ValAffineIn envOf (Phrase.var v) ht :=
  h.congr fun _ => by simp only [phrase_eval]

theorem affineAt_affine_const {m : selection.Carrier → selection.Carrier}
    {v : (Ty.real .positive).denote base} (hm : Quadratic.AffineIn m) (d2 : selection.Carrier) :
    Quadratic.AffineIn (fun d1 =>
      RePPL.Distributions.Normal.Affine.affineAt (Carrier.Stock.Real.realLift (m d1), v) d2) :=
  Quadratic.AffineIn.add hm
    (Quadratic.AffineIn.const
      (mul (Probability.Analysis.sqrt (NNReal.ofReal v.val)).val d2))

theorem widen {context : Ctx} {d e : Domain} (leD : d ≤ e)
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {px : Pure x} (hx : ValAffineIn envOf x px) :
    ValAffineIn envOf (Phrase.unary (.widen leD) x) px :=
  hx.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]

theorem neg {context : Ctx} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real .all)} {px : Pure x} (hx : ValAffineIn envOf x px) :
    ValAffineIn envOf (Phrase.unary .neg x) px :=
  (Quadratic.AffineIn.neg hx).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem recompute {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (hx : ValAffineIn envOf x (pure_of_recompute fullPure)) :
    ValAffineIn envOf (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure :=
  hx.congr fun draw => congrArg Subtype.val (recompute_eval base x fullPure (envOf draw)).symm

theorem letIn {context : Ctx} {bound : Ty} {d : Domain}
    {envOf : selection.Carrier → Env base context}
    {rhs : Val context bound} {body : Val (bound :: context) (.real d)}
    {prhs : Pure rhs} {pbody : Pure body} {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)}
    (hBody : ValAffineIn (context := bound :: context)
      (fun draw => (Ty.share base bound (rhs.eval base prhs (envOf draw)), envOf draw))
      body pbody) :
    ValAffineIn envOf (Phrase.app (Phrase.lam body) rhs) fullPure :=
  hBody.congr fun _ => by simp only [phrase_eval]

theorem rename {src tgt : Ctx} {d : Domain} {envOf : selection.Carrier → Env base tgt}
    (ρ : Renaming src tgt) {x : Val src (.real d)} {px : Pure x}
    (hx : ValAffineIn (fun draw => ρ.eval base (envOf draw)) x px) :
    ValAffineIn envOf (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) :=
  hx.congr fun draw => by rw [Phrase.eval_rename]; rfl

theorem add {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValAffineIn envOf x px) (hy : ValAffineIn envOf y py) :
    ValAffineIn envOf (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.AffineIn.add hx hy).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem sub {context : Ctx} {envOf : selection.Carrier → Env base context}
    {x y : Val context (.real .all)} {px : Pure x} {py : Pure y}
    (hx : ValAffineIn envOf x px) (hy : ValAffineIn envOf y py) :
    ValAffineIn envOf (Phrase.binary .sub x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.AffineIn.sub hx hy).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem mul_const_left {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValConstIn envOf x px) (hy : ValAffineIn envOf y py) :
    ValAffineIn envOf (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.AffineIn.scaleLeft (x.eval base px (envOf zero)).val hy).congr fun draw => by
    simp only [phrase_eval, BinaryOp.eval]
    exact congrArg (fun a => mul a.val _) (hx draw).symm

theorem mul_const_right {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValAffineIn envOf x px) (hy : ValConstIn envOf y py) :
    ValAffineIn envOf (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.AffineIn.scaleRight (y.eval base py (envOf zero)).val hx).congr fun draw => by
    simp only [phrase_eval, BinaryOp.eval]
    exact congrArg (fun b => mul _ b.val) (hy draw).symm

theorem div_const_right {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValAffineIn envOf x px) (hy : ValConstIn envOf y py) :
    ValAffineIn envOf (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.AffineIn.divRight (y.eval base py (envOf zero)).val hx).congr fun draw => by
    simp only [phrase_eval, BinaryOp.eval]
    exact congrArg (fun b => Dedekind.div _ b.val) (hy draw).symm

theorem ite_const {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {c : Val context .bool} {t f : Val context (.real d)} {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (hc : ValConstIn envOf c pc) (ht : ValAffineIn envOf t pt) (hf : ValAffineIn envOf f pf) :
    ValAffineIn envOf (Phrase.ite c t f)
      (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) :=
  (Quadratic.AffineIn.ite_const (c.eval base pc (envOf zero)) ht hf).congr fun draw => by
    simp only [phrase_eval]
    rw [hc draw]
    cases c.eval base pc (envOf zero) <;> rfl

theorem reduce_sum {context : Ctx} {shape : Shape} {d : Domain} {row : Domain.numericRow d = true}
    {envOf : selection.Carrier → Env base context}
    {tensor : Val context (.tensor shape (.real d))} {pt : Pure tensor}
    (each : ∀ idx, Quadratic.AffineIn (fun draw => ((tensor.eval base pt (envOf draw)) idx).val)) :
    ValAffineIn envOf (Phrase.reduce .sum (.real d row) tensor) pt :=
  (Quadratic.AffineIn.foldr_add each (Shape.enumerate shape)).congr fun draw => by
    simp only [phrase_eval, Base.reduce]
    change _ = (base.reduceAt .sum d row (tensor.eval base pt (envOf draw))).val
    rw [reduceAt_val]
    rfl

end ValAffineIn

namespace ValQuadIn

theorem of_affine {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {px : Pure x} (h : ValAffineIn envOf x px) :
    ValQuadIn envOf x px := h.toQuadratic

theorem of_const {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {px : Pure x} (h : ValConstIn envOf x px) :
    ValQuadIn envOf x px := (ValAffineIn.of_const h).toQuadratic

theorem widen {context : Ctx} {d e : Domain} (leD : d ≤ e)
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {px : Pure x} (hx : ValQuadIn envOf x px) :
    ValQuadIn envOf (Phrase.unary (.widen leD) x) px :=
  hx.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]

theorem neg {context : Ctx} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real .all)} {px : Pure x} (hx : ValQuadIn envOf x px) :
    ValQuadIn envOf (Phrase.unary .neg x) px :=
  (Quadratic.neg hx).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem recompute {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (hx : ValQuadIn envOf x (pure_of_recompute fullPure)) :
    ValQuadIn envOf (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure :=
  hx.congr fun draw => congrArg Subtype.val (recompute_eval base x fullPure (envOf draw)).symm

theorem letIn {context : Ctx} {bound : Ty} {d : Domain}
    {envOf : selection.Carrier → Env base context}
    {rhs : Val context bound} {body : Val (bound :: context) (.real d)}
    {prhs : Pure rhs} {pbody : Pure body} {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)}
    (hBody : ValQuadIn (context := bound :: context)
      (fun draw => (Ty.share base bound (rhs.eval base prhs (envOf draw)), envOf draw))
      body pbody) :
    ValQuadIn envOf (Phrase.app (Phrase.lam body) rhs) fullPure :=
  hBody.congr fun _ => by simp only [phrase_eval]

theorem rename {src tgt : Ctx} {d : Domain} {envOf : selection.Carrier → Env base tgt}
    (ρ : Renaming src tgt) {x : Val src (.real d)} {px : Pure x}
    (hx : ValQuadIn (fun draw => ρ.eval base (envOf draw)) x px) :
    ValQuadIn envOf (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) :=
  hx.congr fun draw => by rw [Phrase.eval_rename]; rfl

theorem add {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValQuadIn envOf x px) (hy : ValQuadIn envOf y py) :
    ValQuadIn envOf (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.add hx hy).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem sub {context : Ctx} {envOf : selection.Carrier → Env base context}
    {x y : Val context (.real .all)} {px : Pure x} {py : Pure y}
    (hx : ValQuadIn envOf x px) (hy : ValQuadIn envOf y py) :
    ValQuadIn envOf (Phrase.binary .sub x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.sub hx hy).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem mul_affine {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValAffineIn envOf x px) (hy : ValAffineIn envOf y py) :
    ValQuadIn envOf (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.mul_affine hx hy).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem mul_const_left {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValConstIn envOf x px) (hy : ValQuadIn envOf y py) :
    ValQuadIn envOf (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.scaleLeft (x.eval base px (envOf zero)).val hy).congr fun draw => by
    simp only [phrase_eval, BinaryOp.eval]
    exact congrArg (fun a => mul a.val _) (hx draw).symm

theorem mul_const_right {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValQuadIn envOf x px) (hy : ValConstIn envOf y py) :
    ValQuadIn envOf (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.scaleRight (y.eval base py (envOf zero)).val hx).congr fun draw => by
    simp only [phrase_eval, BinaryOp.eval]
    exact congrArg (fun b => mul _ b.val) (hy draw).symm

theorem div_const_right {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    {envOf : selection.Carrier → Env base context}
    {x : Val context (.real d)} {y : Val context (.real e)} {px : Pure x} {py : Pure y}
    (hx : ValQuadIn envOf x px) (hy : ValConstIn envOf y py) :
    ValQuadIn envOf (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) :=
  (Quadratic.divRight (y.eval base py (envOf zero)).val hx).congr fun draw => by
    simp only [phrase_eval, BinaryOp.eval]
    exact congrArg (fun b => Dedekind.div _ b.val) (hy draw).symm

theorem ite_const {context : Ctx} {d : Domain} {envOf : selection.Carrier → Env base context}
    {c : Val context .bool} {t f : Val context (.real d)} {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (hc : ValConstIn envOf c pc) (ht : ValQuadIn envOf t pt) (hf : ValQuadIn envOf f pf) :
    ValQuadIn envOf (Phrase.ite c t f)
      (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) :=
  (Quadratic.ite_const (c.eval base pc (envOf zero)) ht hf).congr fun draw => by
    simp only [phrase_eval]
    rw [hc draw]
    cases c.eval base pc (envOf zero) <;> rfl

theorem reduce_sum {context : Ctx} {shape : Shape} {d : Domain} {row : Domain.numericRow d = true}
    {envOf : selection.Carrier → Env base context}
    {tensor : Val context (.tensor shape (.real d))} {pt : Pure tensor}
    (each : ∀ idx, RePPL.Inference.ADEV.Distributions.Normal.Quadratic
      (fun draw => ((tensor.eval base pt (envOf draw)) idx).val)) :
    ValQuadIn envOf (Phrase.reduce .sum (.real d row) tensor) pt :=
  (Quadratic.foldr_add each (Shape.enumerate shape)).congr fun draw => by
    simp only [phrase_eval, Base.reduce]
    change _ = (base.reduceAt .sum d row (tensor.eval base pt (envOf draw))).val
    rw [reduceAt_val]
    rfl

end ValQuadIn

/-! ### Coupled `Built` + `CodeSplit` (`SplitBuilt`) -/

/-- A sound ADEV build paired with its reverse-mode `CodeSplit` and optional
unweighted / point-mass certificates. -/
structure SplitBuilt {context : Ctx} {ty : Ty} {grade : Grade}
    (environment : FirstOrderContext context) (result : FirstOrder ty)
    (tracked : TrackedCtx context) (resultTracked : Tracked ty)
    (ctxFree : SumFree (ctxTy context)) (resultFree : SumFree ty)
    (program : Code context grade ty)
    (loss : Loss context result .two) : Type where
  built : Inference.ADEV.Plan.Built environment result program loss
  split : CodeSplit tracked resultTracked ctxFree resultFree built.generated
  unweighted? : Option (PLift split.IsUnweighted) := none
  pointMass? : Option (PLift split.IsPointMass) := none

namespace SplitBuilt

/-- Pure return site: unweighted point mass, preserving `recompute` tape boundaries. -/
@[trust_claim] noncomputable def ret {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {value : Val context ty} {pure : Pure value}
    (loss : Loss context result .two)
    (valueSplit : ValueSplit tracked resultTracked value pure)
    (admissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two value pure (curve zero)) :
    SplitBuilt environment result tracked resultTracked ctxFree resultFree
      (.ret value : Code context .prob ty) loss :=
  let built : Inference.ADEV.Plan.Built environment result (.ret value) loss :=
    ⟨FirstOrderInterpretation.ret pure, Generated.ret value pure,
      Sound.ret value pure loss admissible⟩
  let split : CodeSplit tracked resultTracked ctxFree resultFree built.generated :=
    CodeSplit.ret (environment := environment) (result := result) (ctxFree := ctxFree) valueSplit
  ⟨built, split, some ⟨CodeSplit.ret_isUnweighted valueSplit⟩,
    some ⟨CodeSplit.ret_isPointMass valueSplit⟩⟩

/-- Grade lift from `.prob` to `.sfin`, keeping the split and certificates unchanged. -/
@[trust_claim] noncomputable def lift {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {program : Code context .prob ty} {loss : Loss context result .two}
    (inner : SplitBuilt environment result tracked resultTracked ctxFree resultFree program loss) :
    SplitBuilt environment result tracked resultTracked ctxFree resultFree
      (.lift program : Code context .sfin ty) loss where
  built := ⟨FirstOrderInterpretation.lift inner.built.interpretation,
    inner.built.generated, Sound.lift inner.built.sound⟩
  split := inner.split
  unweighted? := inner.unweighted?
  pointMass? := inner.pointMass?

/-- Multiplicative score site: weighted point mass. -/
@[trust_claim] noncomputable def score {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    {weight : Val context (.real .nonneg)} {pure : Pure weight}
    (loss : Loss context .unit .two)
    (weightSplit : ValueSplit tracked (trivial : Tracked (.real .nonneg)) weight pure)
    (admissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two weight pure (curve zero)) :
    SplitBuilt environment .unit tracked (trivial : Tracked .unit) ctxFree .unit
      (.score weight) loss :=
  let built : Inference.ADEV.Plan.Built environment .unit (.score weight) loss :=
    ⟨FirstOrderInterpretation.score pure, Generated.score weight pure,
      Sound.score weight pure loss admissible⟩
  let split : CodeSplit tracked (trivial : Tracked .unit) ctxFree .unit built.generated :=
    CodeSplit.score (environment := environment) (ctxFree := ctxFree) weightSplit
  ⟨built, split, none, some ⟨CodeSplit.score_isPointMass weightSplit⟩⟩

/-- General sequential `bind` site composing two `SplitBuilt` children. -/
@[trust_claim] noncomputable def bind {context : Ctx} {first ty : Ty} {left right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty}
    {tracked : TrackedCtx context} {firstTracked : Tracked first} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {firstFree : SumFree first} {resultFree : SumFree ty}
    {sourceCode : Code context left first} {bodyCode : Code (first :: context) right ty}
    {loss : Loss context result .two}
    (body : SplitBuilt (FirstOrderContext.cons firstType environment) result
      ⟨firstTracked, tracked⟩ resultTracked (.product firstFree ctxFree) resultFree
      bodyCode (loss.weaken first))
    (source : SplitBuilt environment firstType tracked firstTracked ctxFree firstFree
      sourceCode (Loss.bind (environment := environment) loss body.built.interpretation body.built.generated body.built.sound))
    (integrable : AlongRelated context loss.domain fun curve dualInput =>
      BindIntegrable source.built.interpretation body.built.interpretation
        source.built.generated body.built.generated loss.toLossData curve dualInput .two) :
    SplitBuilt environment result tracked resultTracked ctxFree resultFree
      (.bind sourceCode bodyCode) loss :=
  let built : Inference.ADEV.Plan.Built environment result (.bind sourceCode bodyCode) loss :=
    ⟨FirstOrderInterpretation.bind source.built.interpretation body.built.interpretation,
      Generated.bind source.built.generated body.built.generated,
      Sound.bind loss body.built.sound source.built.sound integrable⟩
  let split : CodeSplit tracked resultTracked ctxFree resultFree built.generated :=
    CodeSplit.bind source.split body.split
  let uw? := match source.unweighted?, body.unweighted? with
    | some ⟨hu1⟩, some ⟨hu2⟩ => some ⟨CodeSplit.bind_isUnweighted source.split body.split hu1 hu2⟩
    | _, _ => none
  let pm? := match source.pointMass?, body.pointMass? with
    | some ⟨hp1⟩, some ⟨hp2⟩ => some ⟨CodeSplit.bind_isPointMass source.split body.split hp1 hp2⟩
    | _, _ => none
  ⟨built, split, uw?, pm?⟩

/-- Pure `let`-bind site (`bind (.ret value) body`): discharges `BindIntegrable`
automatically from `body.built.sound` and `admissible` alone. -/
@[trust_claim] noncomputable def bindRet {context : Ctx} {first ty : Ty} {right : Grade}
    {environment : FirstOrderContext context} {firstType : FirstOrder first}
    {result : FirstOrder ty}
    {tracked : TrackedCtx context} {firstTracked : Tracked first} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {firstFree : SumFree first} {resultFree : SumFree ty}
    {value : Val context first} {valuePure : Pure value}
    {bodyCode : Code (first :: context) right ty}
    {loss : Loss context result .two}
    (valueSplit : ValueSplit tracked firstTracked value valuePure)
    (admissible : AlongRelated context loss.domain fun curve _ =>
      Admissible .two value valuePure (curve zero))
    (body : SplitBuilt (FirstOrderContext.cons firstType environment) result
      ⟨firstTracked, tracked⟩ resultTracked (.product firstFree ctxFree) resultFree
      bodyCode (loss.weaken first)) :
    SplitBuilt environment result tracked resultTracked ctxFree resultFree
      (.bind (.ret value) bodyCode) loss :=
  let src := SplitBuilt.ret
    (environment := environment) (result := firstType)
    (ctxFree := ctxFree) (resultFree := firstFree)
    (Loss.bind (environment := environment) loss body.built.interpretation body.built.generated body.built.sound)
    valueSplit admissible
  SplitBuilt.bind body src
    (bindIntegrable_of_ret valuePure body.built.interpretation body.built.generated
      loss admissible body.built.sound)

/-- Reparameterized scalar Gaussian draw site. -/
@[trust_claim] noncomputable def gaussianSite {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    (argument : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (evidence : ValueEvidence environment RePPL.Distributions.Normal.Polar.Proposal.parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) (dualValue argument))
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked RePPL.Distributions.Normal.Polar.Proposal.parameterType)
      argument evidence.pure)
    (loss : Loss context (.real .all : FirstOrder (ty% ℝ)) .two)
    (interchange : AlongRelated context loss.domain fun curve dualInput =>
      Admissible .two argument evidence.pure (curve zero) ∧
        ∃ (family : IntegralFamily RePPL.Inference.ADEV.Distributions.Normal.standardNormal)
          (slope : selection.Carrier),
          (∀ step draw,
              family.integrand step draw =
                loss.value (curve step)
                  (Carrier.Stock.Real.realLift
                    (RePPL.Distributions.Normal.Affine.affineAt
                      (argument.eval base evidence.pure (curve step)) draw))) ∧
            DifferentiatesUnderIntegral family zero (fun draw =>
                let jets := (dualValue argument).eval base dualEvidence.pure dualInput
                (loss.dual dualInput
                  (RePPL.Inference.ADEV.Distributions.Normal.drawJet jets
                    (RePPL.Distributions.Normal.Affine.affineAt
                      (RePPL.Inference.ADEV.Distributions.Normal.primalOf jets) draw))).2)
              slope) :
    SplitBuilt environment (.real .all) tracked (trivial : Tracked (.real .all))
      ctxFree (.real .all) (ch% gaussian argument : Code context .prob (.real .all)) loss :=
  let built := Inference.ADEV.Distributions.Normal.gaussianCall environment argument
    evidence dualEvidence loss interchange
  let split := CodeSplit.gaussian environment
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable environment argument evidence)
    dualEvidence (ctxFree := ctxFree) argSplit
  ⟨built, split, some ⟨CodeSplit.gaussian_isUnweighted environment
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
    (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable environment argument evidence)
    dualEvidence (ctxFree := ctxFree) argSplit⟩, none⟩

/-- Reparameterized vector `diagonalNormal` draw site. -/
@[trust_claim] noncomputable def diagonalNormal {D : Nat} {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    (argument : Val context (RePPL.Distributions.DiagonalNormal.Code.parameterType D))
    (evidence : ValueEvidence environment (RePPL.Distributions.DiagonalNormal.Code.parameterOrder D) argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder (RePPL.Distributions.DiagonalNormal.Code.parameterOrder D)) (dualValue argument))
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked (RePPL.Distributions.DiagonalNormal.Code.parameterType D))
      argument evidence.pure)
    (loss : Loss context (.tensor [D] (.real .all) : FirstOrder (ty% ℝ^[D])) .two)
    (interchange : Inference.ADEV.Distributions.DiagonalNormal.Interchange argument
      evidence.pure dualEvidence.pure loss) :
    SplitBuilt environment (.tensor [D] (.real .all)) tracked (trivial : Tracked (.tensor [D] (.real .all)))
      ctxFree (.tensor [D] (.real .all))
      ((RePPL.Distributions.DiagonalNormal.Code.diagonalNormal (D := D)).subst
        (RePPL.Distributions.DiagonalNormal.Law.callSubstitution argument)) loss :=
  let built := Inference.ADEV.Distributions.DiagonalNormal.diagonalNormalCall environment argument
    evidence dualEvidence loss interchange
  let split := CodeSplit.diagonalNormal environment
    (RePPL.Distributions.DiagonalNormal.Law.callSubstitution argument)
    (Inference.ADEV.Distributions.DiagonalNormal.callSubstitution_measurable environment argument evidence)
    dualEvidence (ctxFree := ctxFree) argSplit
  ⟨built, split, some ⟨CodeSplit.diagonalNormal_isUnweighted environment
    (RePPL.Distributions.DiagonalNormal.Law.callSubstitution argument)
    (Inference.ADEV.Distributions.DiagonalNormal.callSubstitution_measurable environment argument evidence)
    dualEvidence (ctxFree := ctxFree) argSplit⟩, none⟩

/-- Use the score function rule for a categorical draw followed by a sound
body. `bindIntegrable_of_categorical` supplies the integrability proof for the
bind. -/
@[trust_claim] noncomputable def bindCategorical {context : Ctx} {count : Nat} [NeZero count]
    {ty : Ty} {right : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {weights : Val context (.tensor [count] (.real .nonneg))} {weightsPure : Pure weights}
    {bodyCode : Code (.index [count] :: context) right ty}
    {loss : Loss context result .two}
    (weightsSplit : ValueSplit tracked (trivial : Tracked (.tensor [count] (.real .nonneg)))
      weights weightsPure)
    (support : AlongRelated context loss.domain fun curve _ =>
      CategoricalSupport .two weights weightsPure curve)
    (body : SplitBuilt (FirstOrderContext.cons (.index [count]) environment) result
      ⟨trivial, tracked⟩ resultTracked (.product (.index [count]) ctxFree) resultFree
      bodyCode (loss.weaken (.index [count]))) :
    SplitBuilt environment result tracked resultTracked ctxFree resultFree
      (.bind (RePPL.Distributions.Categorical.Code.code count weights) bodyCode) loss :=
  let srcBuilt := Inference.ADEV.Distributions.Categorical.categoricalCall count environment
    weights weightsPure
    (Loss.bind (environment := environment) loss body.built.interpretation body.built.generated body.built.sound)
    support
  let srcSplit : CodeSplit tracked (trivial : Tracked (.index [count])) ctxFree (.index [count])
      srcBuilt.generated :=
    CodeSplit.categorical (environment := environment) (ctxFree := ctxFree) weightsSplit
  let src : SplitBuilt environment (.index [count]) tracked (trivial : Tracked (.index [count]))
      ctxFree (.index [count])
      (RePPL.Distributions.Categorical.Code.code count weights)
      (Loss.bind (environment := environment) loss body.built.interpretation body.built.generated body.built.sound) :=
    ⟨srcBuilt, srcSplit, none, none⟩
  SplitBuilt.bind body src
    (bindIntegrable_of_categorical weightsPure body.built.interpretation body.built.generated
      loss body.built.sound)

/-- Single-site Gaussian bound into a quadratic pure return: discharges both
`Interchange` and `BindIntegrable` from algebraic `Normal.Quadratic` alone. -/
@[trust_claim] noncomputable def bindGaussianRet {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    {domain : Env base context → Prop}
    (argument : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (evidence : ValueEvidence environment RePPL.Distributions.Normal.Polar.Proposal.parameterOrder argument)
    (dualEvidence : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) (dualValue argument))
    (argSplit : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked RePPL.Distributions.Normal.Polar.Proposal.parameterType)
      argument evidence.pure)
    (value : Val (.real .all :: context) (.real .all)) (valuePure : Pure value)
    (valueSplit : ValueSplit (⟨trivial, tracked⟩ : TrackedCtx (.real .all :: context))
      (trivial : Tracked (.real .all)) value valuePure)
    (argAdmissible : AlongRelated context domain fun curve _ =>
      Admissible .two argument evidence.pure (curve zero))
    (valueAdmissible : AlongRelated context domain fun curve _ =>
      ∀ z, Admissible .two value valuePure (z, curve zero))
    (quad : AlongRelated context domain fun curve _ =>
      ∀ step,
        RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun draw =>
          (value.eval base valuePure
            (Carrier.Stock.Real.realLift
              (RePPL.Distributions.Normal.Affine.affineAt
                (argument.eval base evidence.pure (curve step)) draw),
             curve step)).val) :
    SplitBuilt environment (.real .all) tracked (trivial : Tracked (.real .all))
      ctxFree (.real .all)
      (.bind (ch% gaussian argument : Code context .prob (.real .all)) (.ret value))
      (Loss.identity context domain) :=
  let body := SplitBuilt.ret (environment := FirstOrderContext.cons (.real .all) environment)
    (result := .real .all) (ctxFree := .product (.real .all) ctxFree) (resultFree := .real .all)
    ((Loss.identity context domain).weaken (.real .all))
    valueSplit
    (fun curve dualInput related inside => valueAdmissible (fun s => (curve s).2) dualInput.2
      related.2 inside (curve zero).1)
  let bindLoss := Loss.bind (environment := environment) (Loss.identity context domain)
    body.built.interpretation body.built.generated body.built.sound
  let interchange := RePPL.Inference.ADEV.Distributions.Normal.Quadratic.quadratic_interchange
    environment argument evidence dualEvidence bindLoss argAdmissible
    (fun curve dualInput related inside step => by
      refine (quad curve dualInput related inside step).congr fun draw => ?_
      exact (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.return_value environment
        (Loss.identity context domain) value valuePure
        body.built.interpretation body.built.generated body.built.sound (curve step) _).symm)
  let src := SplitBuilt.gaussianSite argument evidence dualEvidence argSplit bindLoss interchange
  SplitBuilt.bind body src
    (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.BindIntegrable.ofGaussianReturn
      environment argument evidence dualEvidence value valuePure domain
      argAdmissible valueAdmissible quad)

/-- Two-site Gaussian `ELBO` (`z1 ← gaussian arg1; z2 ← gaussian arg2; return value`):
discharges both outer `Interchange` (via `hermiteMean` + `quadratic_interchange`)
and outer `BindIntegrable` (via `bindIntegrable_of_gaussian_gaussian_ret`) from
biquadraticity alone. -/
@[trust_claim] noncomputable def bindGaussianGaussianRet {context : Ctx}
    {environment : FirstOrderContext context}
    {tracked : TrackedCtx context} {ctxFree : SumFree (ctxTy context)}
    {domain : Env base context → Prop}
    (arg1 : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (ev1 : ValueEvidence environment RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg1)
    (dualEv1 : ValueEvidence (dual_firstOrderContext environment)
      (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) (dualValue arg1))
    (arg1Split : ValueSplit tracked
      (⟨trivial, trivial⟩ : Tracked RePPL.Distributions.Normal.Polar.Proposal.parameterType)
      arg1 ev1.pure)
    (arg2 : Val (.real .all :: context) RePPL.Distributions.Normal.Polar.Proposal.parameterType)
    (ev2 : ValueEvidence (FirstOrderContext.cons (.real .all) environment)
      RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg2)
    (dualEv2 : ValueEvidence
      (dual_firstOrderContext (FirstOrderContext.cons (.real .all) environment))
      (dual_firstOrder RePPL.Distributions.Normal.Polar.Proposal.parameterOrder) (dualValue arg2))
    (arg2Split : ValueSplit (⟨trivial, tracked⟩ : TrackedCtx (.real .all :: context))
      (⟨trivial, trivial⟩ : Tracked RePPL.Distributions.Normal.Polar.Proposal.parameterType)
      arg2 ev2.pure)
    (value : Val (.real .all :: .real .all :: context) (.real .all)) (valuePure : Pure value)
    (valueSplit : ValueSplit (⟨trivial, ⟨trivial, tracked⟩⟩ : TrackedCtx (.real .all :: .real .all :: context))
      (trivial : Tracked (.real .all)) value valuePure)
    (admissible1 : AlongRelated context domain fun curve _ =>
      Admissible .two arg1 ev1.pure (curve zero))
    (admissible2 : AlongRelated context domain fun curve _ =>
      ∀ z1, Admissible .two arg2 ev2.pure (z1, curve zero))
    (valueAdmissible : AlongRelated context domain fun curve _ =>
      ∀ z1 z2, Admissible .two value valuePure (z2, z1, curve zero))
    (biquad : AlongRelated context domain fun curve _ =>
      ∀ step,
        Biquadratic fun d1 d2 =>
          let z1 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1)
          let z2 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt
              (arg2.eval base ev2.pure (z1, curve step)) d2)
          (value.eval base valuePure (z2, z1, curve step)).val)
    (innerQuad : AlongRelated (.real .all :: context) (fun e => domain e.2) fun curve _ =>
      ∀ step,
        RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun draw =>
          (value.eval base valuePure
            (Carrier.Stock.Real.realLift
              (RePPL.Distributions.Normal.Affine.affineAt
                (arg2.eval base ev2.pure (curve step)) draw),
             curve step)).val) :
    SplitBuilt environment (.real .all) tracked (trivial : Tracked (.real .all))
      ctxFree (.real .all)
      (.bind (ch% gaussian arg1 : Code context .prob (.real .all))
        (.bind (ch% gaussian arg2 : Code (.real .all :: context) .prob (.real .all)) (.ret value)))
      (Loss.identity context domain) :=
  let inner := SplitBuilt.bindGaussianRet (environment := FirstOrderContext.cons (.real .all) environment)
    (ctxFree := .product (.real .all) ctxFree) (domain := fun e => domain e.2)
    arg2 ev2 dualEv2 arg2Split value valuePure valueSplit
    (fun curve dualInput related inside => admissible2 (fun s => (curve s).2) dualInput.2
      related.2 inside (curve zero).1)
    (fun curve dualInput related inside z2 => valueAdmissible (fun s => (curve s).2) dualInput.2
      related.2 inside (curve zero).1 z2)
    innerQuad
  let bindLoss := Loss.bind (environment := environment) (Loss.identity context domain)
    inner.built.interpretation inner.built.generated inner.built.sound
  let interchange := RePPL.Inference.ADEV.Distributions.Normal.Quadratic.quadratic_interchange
    environment arg1 ev1 dualEv1 bindLoss admissible1
    (fun curve dualInput related inside step => by
      have hB := biquad curve dualInput related inside step
      have hQuadMean : RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun d1 =>
          RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean fun d2 =>
            (value.eval base valuePure
              (Carrier.Stock.Real.realLift
                (RePPL.Distributions.Normal.Affine.affineAt
                  (arg2.eval base ev2.pure
                    (Carrier.Stock.Real.realLift
                      (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
                     curve step)) d2),
               Carrier.Stock.Real.realLift
                (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1),
               curve step)).val :=
        Envelope.Quadratic.divRight (selection.ofRat 2)
          (Envelope.Quadratic.add (hB.1 one) (hB.1 (Dedekind.neg one)))
      refine hQuadMean.congr fun d1 => ?_
      let z1 := Carrier.Stock.Real.realLift
        (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (curve step)) d1)
      have hInt := RePPL.Inference.ADEV.Distributions.Normal.Quadratic.return_integral
        (FirstOrderContext.cons (.real .all) environment) arg2 ev2 value valuePure (z1, curve step)
        (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.integral (hB.2 d1))
      refine (signedIntegral_eq (real_inclusion_measurable .all) hInt).symm.trans ?_
      show _ = signedIntegral (inner.built.interpretation.kernel (z1, curve step))
        ((Loss.identity context domain).value (curve step))
      rfl)
  let src := SplitBuilt.gaussianSite arg1 ev1 dualEv1 arg1Split bindLoss interchange
  SplitBuilt.bind inner src
    (bindIntegrable_of_gaussian_gaussian_ret environment arg1 ev1 dualEv1 arg2 ev2 dualEv2
      value valuePure domain inner.built.sound admissible1 admissible2 valueAdmissible biquad)

/-- Transport a `SplitBuilt` across a syntactic program equality (e.g. unfolding a
user `ch def` or substitution). -/
@[trust_claim] noncomputable def ofEq {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {program program' : Code context grade ty}
    {loss : Loss context result .two}
    (eq : program = program')
    (inner : SplitBuilt environment result tracked resultTracked ctxFree resultFree program' loss) :
    SplitBuilt environment result tracked resultTracked ctxFree resultFree program loss :=
  eq ▸ inner

/-- Extract `split.IsPointMass` from a `SplitBuilt` whose `pointMass?` is `some`. -/
@[trust_claim] theorem isPointMass_of_some {context : Ctx} {ty : Ty} {grade : Grade}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {tracked : TrackedCtx context} {resultTracked : Tracked ty}
    {ctxFree : SumFree (ctxTy context)} {resultFree : SumFree ty}
    {program : Code context grade ty} {loss : Loss context result .two}
    (sb : SplitBuilt environment result tracked resultTracked ctxFree resultFree program loss)
    (hSome : sb.pointMass?.isSome = true) :
    sb.split.IsPointMass := by
  cases h : sb.pointMass? with
  | none => rw [h] at hSome; cases hSome
  | some pm => exact pm.down

end SplitBuilt

/-! ### Compositional `CodeExpectation` for `Request.Regular` -/

/-- Compositional certified expectation and Fréchet differentiability for any
`FirstOrderInterpretation` of a scalar-valued Church program. -/
structure CodeExpectation {context : Ctx} {grade : Grade}
    (environment : FirstOrderContext context)
    (program : Code context grade (ty% ℝ))
    (interp : FirstOrderInterpretation environment (.real .all) program) where
  expectation : Env base context → selection.Carrier
  hasIntegral : ∀ env,
    HasRealIntegral (interp.kernel env) (fun sample => sample.val) (expectation env)
  diff : ∀ {d : Nat} {f : carrier d → Env base context} {point : carrier d},
    EnvDiffAt context f point → ScalarDiffAt (fun x => expectation (f x)) point

namespace CodeExpectation

/-- Any pure `ret value` whose value is `ValDiff` has a `CodeExpectation`. -/
@[trust_claim] noncomputable def ret {context : Ctx}
    {environment : FirstOrderContext context}
    {value : Val context (.real .all)} (pure : Pure value)
    (interp : FirstOrderInterpretation environment (.real .all) (.ret value))
    (vdiff : ValDiff value pure) :
    CodeExpectation environment (.ret value) interp where
  expectation env := (value.eval base pure env).val
  hasIntegral env := by
    have hSame : interp.kernel =
        (FirstOrderInterpretation.ret (e := environment) (o := .real .all) (value := value) pure).kernel := rfl
    rw [hSame, FirstOrderInterpretation.kernel_ret_eval pure]
    exact Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (real_inclusion_measurable .all)
  diff hEnv := vdiff hEnv

/-- Grade lift from `.prob` to `.sfin` preserves `CodeExpectation`. -/
@[trust_claim] noncomputable def lift {context : Ctx}
    {environment : FirstOrderContext context}
    {program : Code context .prob (.real .all)}
    {innerInterp : FirstOrderInterpretation environment (.real .all) program}
    (interp : FirstOrderInterpretation environment (.real .all) (.lift program))
    (inner : CodeExpectation environment program innerInterp) :
    CodeExpectation environment (.lift program) interp where
  expectation := inner.expectation
  hasIntegral env := by
    rw [FirstOrderInterpretation.kernel_lift_apply interp env]
    exact inner.hasIntegral env
  diff := inner.diff

/-- Pure `let`-bind (`bind (.ret value) body`) composes `ValDiff` with `body`. -/
@[trust_claim] noncomputable def bindRet {context : Ctx} {first : Ty} {right : Grade}
    {environment : FirstOrderContext context}
    (firstType : FirstOrder first)
    {value : Val context first} (valuePure : Pure value)
    {body : Code (first :: context) right (.real .all)}
    {bodyInterp : FirstOrderInterpretation (FirstOrderContext.cons firstType environment) (.real .all) body}
    (interp : FirstOrderInterpretation environment (.real .all) (.bind (.ret value) body))
    (vdiff : ValDiff value valuePure)
    (bodyExp : CodeExpectation (FirstOrderContext.cons firstType environment) body bodyInterp) :
    CodeExpectation environment (.bind (.ret value) body) interp where
  expectation env := bodyExp.expectation (value.eval base valuePure env, env)
  hasIntegral env := by
    have hSame : interp.kernel =
        (FirstOrderInterpretation.bind
          (FirstOrderInterpretation.ret (e := environment) (o := firstType) (value := value) valuePure)
          bodyInterp).kernel := rfl
    rw [hSame, FirstOrderInterpretation.kernel_ret_bind firstType valuePure (k := bodyInterp)]
    exact bodyExp.hasIntegral _
  diff hEnv := bodyExp.diff ⟨vdiff hEnv, hEnv⟩

/-- Helper: positive lane sum from every lane being strictly positive. -/
theorem totalPos_of_allPos {context : Ctx} {count : Nat} [NeZero count]
    {weights : Val context (.tensor [count] (.real .nonneg))} {weightsPure : Pure weights}
    (allPos : ∀ env (lane : Shape.Index [count]),
      lt zero (weights.eval base weightsPure env lane).val) :
    ∀ env,
      lt zero ((Shape.enumerate [count]).foldr
        (fun lane acc => add (weights.eval base weightsPure env lane).val acc) zero) := by
  intro env
  have go : ∀ (xs : List (Shape.Index [count])), xs ≠ [] →
      lt zero (xs.foldr (fun lane acc => add (weights.eval base weightsPure env lane).val acc) zero) := by
    intro xs hne
    cases xs with
    | nil => exact absurd rfl hne
    | cons head tail =>
        have hHead := allPos env head
        have hTail : le zero (tail.foldr
            (fun lane acc => add (weights.eval base weightsPure env lane).val acc) zero) := by
          clear hne hHead
          induction tail with
          | nil => exact le_refl zero
          | cons t ts ih =>
              exact add_nonnegative (weights.eval base weightsPure env t).property ih
        change lt zero (add (weights.eval base weightsPure env head).val _)
        have hSum := add_lt_add_le hHead hTail
        rwa [add_zero] at hSum
  have hNonempty : Shape.enumerate [count] ≠ [] := by
    intro hEmpty
    have hMem := Shape.mem_enumerate [count] ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne count)⟩, ()⟩
    rw [hEmpty] at hMem
    exact nomatch hMem
  exact go (Shape.enumerate [count]) hNonempty

/-- Score-function `categorical` draw bound into any `CodeExpectation` continuation. -/
@[trust_claim] noncomputable def bindCategorical {context : Ctx} {count : Nat} [NeZero count]
    {right : Grade} {environment : FirstOrderContext context}
    {weights : Val context (.tensor [count] (.real .nonneg))} (weightsPure : Pure weights)
    {body : Code (.index [count] :: context) right (.real .all)}
    {bodyInterp : FirstOrderInterpretation
      (FirstOrderContext.cons (.index [count]) environment) (.real .all) body}
    (interp : FirstOrderInterpretation environment (.real .all)
      (.bind (RePPL.Distributions.Categorical.Code.code count weights) body))
    (weightsDiff : ValDiff weights weightsPure)
    (totalPos : ∀ env,
      lt zero ((Shape.enumerate [count]).foldr
        (fun lane acc => add (weights.eval base weightsPure env lane).val acc) zero))
    (bodyExp : CodeExpectation
      (FirstOrderContext.cons (.index [count]) environment) body bodyInterp) :
    CodeExpectation environment
      (.bind (RePPL.Distributions.Categorical.Code.code count weights) body) interp where
  expectation env :=
    let total := (Shape.enumerate [count]).foldr
      (fun lane acc => add (weights.eval base weightsPure env lane).val acc) zero
    (Shape.enumerate [count]).foldr
      (fun lane acc =>
        add (mul (div (weights.eval base weightsPure env lane).val total)
              (bodyExp.expectation (lane, env))) acc)
      zero
  hasIntegral env := by
    let w := weights.eval base weightsPure env
    have hTotalGo : ∀ xs : List (Shape.Index [count]),
        (NNReal.additiveLaws.listSum (xs.map w)).toReal =
          xs.foldr (fun l acc => add (w l).val acc) zero := by
      intro xs
      induction xs with
      | nil => exact NNReal.toReal_zero
      | cons l ls ih =>
          show (NNReal.add _ _).toReal = add (w l).val _
          rw [NNReal.toReal_add, ih]
          rfl
    have hLaneEq : (RePPL.Ch.Carrier.Lanes.laneTotal count w).toReal =
        (Shape.enumerate [count]).foldr (fun l acc => add (w l).val acc) zero :=
      hTotalGo (Shape.enumerate [count])
    have hTotNe : RePPL.Ch.Carrier.Lanes.laneTotal count w ≠ NNReal.zero := by
      intro hz
      have h0 : (RePPL.Ch.Carrier.Lanes.laneTotal count w).toReal = zero := by
        rw [hz]; exact NNReal.toReal_zero
      rw [hLaneEq] at h0
      exact nonzero_of_positive (totalPos env) h0
    let catInterp := RePPL.Distributions.Categorical.Call.callInterpretation (environment := environment) count
      ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩
    have hSame : interp.kernel = (FirstOrderInterpretation.bind catInterp bodyInterp).kernel := rfl
    rw [hSame, FirstOrderInterpretation.kernel_bind_apply (.index [count]) _ bodyInterp]
    have hSrc : (FirstOrderInterpretation.bind catInterp bodyInterp).source (a := .index [count]) = catInterp := rfl
    rw [hSrc]
    have hCall := RePPL.Distributions.Categorical.Call.call_law (environment := environment) count
      ⟨weightsPure, Evidence.valueMeasurable _ _ _ _⟩ catInterp
    have hCatK : catInterp.kernel env = RePPL.Ch.Carrier.Lanes.laneDraw count w := by
      rw [hCall]; rfl
    rw [hCatK, RePPL.Ch.Carrier.Lanes.laneDraw_positive count _ hTotNe]
    unfold Probability.Analysis.categorical
    rw [listSum_bind]
    have hEqList :
        (List.map (fun m => m.bind (bodyInterp.kernel.precomp (fun l => (l, env))
              (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))))
          (List.map (fun category => Measure.smul
              (Probability.Analysis.categoricalShare
                (RePPL.Ch.Carrier.Lanes.indexLanes count).list w category)
            (Measure.dirac (Space.discrete (Shape.Index [count])) category))
            (RePPL.Ch.Carrier.Lanes.indexLanes count).list)) =
        (Shape.enumerate [count]).map fun lane =>
          Measure.smul
              (Probability.Analysis.categoricalShare
                (RePPL.Ch.Carrier.Lanes.indexLanes count).list w lane)
            (bodyInterp.kernel (lane, env)) := by
      rw [List.map_map]
      refine List.map_congr_left fun lane _ => ?_
      show (Measure.smul _ (Measure.dirac _ lane)).bind _ = _
      rw [Measure.smul_bind, Measure.dirac_bind]
      rfl
    erw [hEqList]
    refine listSum_hasRealIntegral (real_inclusion_measurable .all) _ _ (fun lane => ?_)
      (Shape.enumerate [count])
    have hSmul := smul_hasRealIntegral
      (bodyInterp.kernel (lane, env)) (fun sample => sample.val)
      (NNReal.div (w lane) (RePPL.Ch.Carrier.Lanes.laneTotal count w))
      (bodyExp.hasIntegral (lane, env))
    have hShareEq : (NNReal.div (w lane) (RePPL.Ch.Carrier.Lanes.laneTotal count w)).toReal =
        div (w lane).val ((Shape.enumerate [count]).foldr (fun l acc => add (w l).val acc) zero) := by
      rw [NNReal.toReal_div]
      exact congrArg (div (w lane).val) hLaneEq
    rwa [hShareEq] at hSmul
  diff {d f point} hEnv := by
    have hW : ∀ lane, ScalarDiffAt (fun x => (weights.eval base weightsPure (f x) lane).val) point :=
      fun lane => weightsDiff hEnv lane
    have hTot : ScalarDiffAt (fun x =>
        (Shape.enumerate [count]).foldr
          (fun l acc => add (weights.eval base weightsPure (f x) l).val acc) zero) point := by
      have go : ∀ xs : List (Shape.Index [count]),
          ScalarDiffAt (fun x => xs.foldr
            (fun l acc => add (weights.eval base weightsPure (f x) l).val acc) zero) point := by
        intro xs
        induction xs with
        | nil => exact ScalarDiffAt.const zero point
        | cons l ls ih => exact (hW l).add ih
      exact go (Shape.enumerate [count])
    have hTerm : ∀ lane,
        ScalarDiffAt (fun x =>
          mul (div (weights.eval base weightsPure (f x) lane).val
                ((Shape.enumerate [count]).foldr
                  (fun l acc => add (weights.eval base weightsPure (f x) l).val acc) zero))
            (bodyExp.expectation (lane, f x))) point := fun lane =>
      ((hW lane).div hTot (nonzero_of_positive (totalPos (f point)))).mul
        (bodyExp.diff ⟨DenoteDiffAt.const (.index [count]) lane point, hEnv⟩)
    have go : ∀ xs : List (Shape.Index [count]),
        ScalarDiffAt (fun x => xs.foldr (fun l acc =>
          add (mul (div (weights.eval base weightsPure (f x) l).val
                    ((Shape.enumerate [count]).foldr
                      (fun k acc' => add (weights.eval base weightsPure (f x) k).val acc') zero))
                (bodyExp.expectation (l, f x))) acc) zero) point := by
      intro xs
      induction xs with
      | nil => exact ScalarDiffAt.const zero point
      | cons l ls ih => exact (hTerm l).add ih
    exact go (Shape.enumerate [count])

/-- Helper: `ScalarDiffAt` of `affineAt (argument env) draw` from `ValDiff argument`. -/
theorem affineAt_scalarDiffAt {d : Nat} {context : Ctx}
    {argument : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType}
    {pure : Pure argument} (argDiff : ValDiff argument pure)
    {f : carrier d → Env base context} {point : carrier d}
    (hEnv : EnvDiffAt context f point) (draw : selection.Carrier) :
    ScalarDiffAt (fun x =>
      RePPL.Distributions.Normal.Affine.affineAt (argument.eval base pure (f x)) draw) point := by
  have hArg := argDiff hEnv
  have hVarPos : lt zero (argument.eval base pure (f point)).2.val :=
    (argument.eval base pure (f point)).2.property
  exact hArg.1.add ((hArg.2.sqrt hVarPos).mul (ScalarDiffAt.const draw point))

theorem two_ne_zero : selection.ofRat 2 ≠ zero := by
  refine nonzero_of_positive ?_
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 2).mpr (by decide)

/-- Single-site Gaussian bound into a quadratic pure return. -/
@[trust_claim] noncomputable def bindGaussianRet {context : Ctx}
    {environment : FirstOrderContext context}
    {argument : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType}
    (argEvidence : ValueEvidence environment RePPL.Distributions.Normal.Polar.Proposal.parameterOrder argument)
    {value : Val (.real .all :: context) (.real .all)} (valuePure : Pure value)
    (interp : FirstOrderInterpretation environment (.real .all)
      (.bind (ch% gaussian argument : Code context .prob (.real .all)) (.ret value)))
    (argDiff : ValDiff argument argEvidence.pure)
    (valueDiff : ValDiff value valuePure)
    (quad : ∀ env : Env base context,
      RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun draw =>
        (value.eval base valuePure
          (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt
              (argument.eval base argEvidence.pure env) draw),
           env)).val) :
    CodeExpectation environment
      (.bind (ch% gaussian argument : Code context .prob (.real .all)) (.ret value)) interp where
  expectation env :=
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean fun draw =>
      (value.eval base valuePure
        (Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt
            (argument.eval base argEvidence.pure env) draw),
         env)).val
  hasIntegral env := by
    have hSame : interp.kernel =
        (FirstOrderInterpretation.bind
          (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst environment
            (RePPL.Distributions.Normal.Polar.Reading.callSubstitution argument)
            (fun v => Meaning.Safe.of_pure
              ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                environment argument argEvidence).pure v) _))
          (FirstOrderInterpretation.ret (o := .real .all) (value := value) valuePure)).kernel := rfl
    rw [hSame]
    exact RePPL.Inference.ADEV.Distributions.Normal.Quadratic.return_integral
      environment argument argEvidence value valuePure env
      (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.integral (quad env))
  diff {d f point} hEnv :=
    let atDraw (draw : selection.Carrier) :
        ScalarDiffAt (fun x =>
          (value.eval base valuePure
            (Carrier.Stock.Real.realLift
              (RePPL.Distributions.Normal.Affine.affineAt
                (argument.eval base argEvidence.pure (f x)) draw),
             f x)).val) point :=
      valueDiff ⟨affineAt_scalarDiffAt argDiff hEnv draw, hEnv⟩
    ((atDraw one).add (atDraw (Dedekind.neg one))).div
      (ScalarDiffAt.const (selection.ofRat 2) point) two_ne_zero

/-- Two-site Gaussian `ELBO` (`z1 ← gaussian arg1; z2 ← gaussian arg2; return value`)
whose return value is `Biquadratic` in the two standard Normal draws. -/
@[trust_claim] noncomputable def bindGaussianGaussianRet {context : Ctx}
    {environment : FirstOrderContext context}
    {arg1 : Val context RePPL.Distributions.Normal.Polar.Proposal.parameterType}
    (ev1 : ValueEvidence environment RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg1)
    {arg2 : Val (.real .all :: context) RePPL.Distributions.Normal.Polar.Proposal.parameterType}
    (ev2 : ValueEvidence (FirstOrderContext.cons (.real .all) environment)
      RePPL.Distributions.Normal.Polar.Proposal.parameterOrder arg2)
    {value : Val (.real .all :: .real .all :: context) (.real .all)} (valuePure : Pure value)
    (interp : FirstOrderInterpretation environment (.real .all)
      (.bind (ch% gaussian arg1 : Code context .prob (.real .all))
        (.bind (ch% gaussian arg2 : Code (.real .all :: context) .prob (.real .all)) (.ret value))))
    (arg1Diff : ValDiff arg1 ev1.pure)
    (arg2Diff : ValDiff arg2 ev2.pure)
    (valueDiff : ValDiff value valuePure)
    (biquad : ∀ env : Env base context,
      Biquadratic fun d1 d2 =>
        let z1 := Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1)
        let z2 := Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt (arg2.eval base ev2.pure (z1, env)) d2)
        (value.eval base valuePure (z2, z1, env)).val) :
    CodeExpectation environment
      (.bind (ch% gaussian arg1 : Code context .prob (.real .all))
        (.bind (ch% gaussian arg2 : Code (.real .all :: context) .prob (.real .all)) (.ret value)))
      interp where
  expectation env :=
    RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean fun d1 =>
      RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean fun d2 =>
        let z1 := Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1)
        let z2 := Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt (arg2.eval base ev2.pure (z1, env)) d2)
        (value.eval base valuePure (z2, z1, env)).val
  hasIntegral env := by
    let g1 := RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst environment
      (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg1)
      (fun v => Meaning.Safe.of_pure
        ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable environment arg1 ev1).pure v) _)
    let g2 := RePPL.Distributions.Normal.Polar.Reading.gaussianReading.subst
      (FirstOrderContext.cons (.real .all) environment)
      (RePPL.Distributions.Normal.Polar.Reading.callSubstitution arg2)
      (fun v => Meaning.Safe.of_pure
        ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
          (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure v) _)
    let bodyInterp := FirstOrderInterpretation.bind g2
      (FirstOrderInterpretation.ret (o := .real .all) (value := value) valuePure)
    let affineMap : selection.Carrier → (ty% ℝ).denote base := fun d1 =>
      Carrier.Stock.Real.realLift
        (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1)
    have hAffineMeas : MeasurableMap borel (realSpace .all) affineMap :=
      MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
        (RePPL.Distributions.Normal.Affine.affineAt_measurable _)
    let slicedKernel : Kernel borel (realSpace .all) :=
      (bodyInterp.kernel.precomp (fun z => (z, env))
        (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ _))).precomp
        affineMap hAffineMeas
    have hBind : interp.kernel env =
        RePPL.Inference.ADEV.Distributions.Normal.standardNormal.bind slicedKernel := by
      have hSame : interp.kernel = (FirstOrderInterpretation.bind g1 bodyInterp).kernel := rfl
      rw [hSame, FirstOrderInterpretation.kernel_bind_apply (.real .all) _ bodyInterp]
      have hSrc : (FirstOrderInterpretation.bind g1 bodyInterp).source (a := .real .all) = g1 := rfl
      rw [hSrc]
      erw [FirstOrderInterpretation.kernel_subst_apply _
        RePPL.Distributions.Normal.Polar.Reading.gaussianReading
        (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable environment arg1 ev1).pure
        (fun v => Meaning.Safe.of_pure
          ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable environment arg1 ev1).pure v) _)]
      change (RePPL.Distributions.Normal.Polar.Reading.gaussianReading.kernel
        (arg1.eval base ev1.pure env, ())).bind _ = _
      rw [RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine, Measure.bind_map]
    rw [hBind]
    let hB := biquad env
    have hOuterQuad : RePPL.Inference.ADEV.Distributions.Normal.Quadratic fun d1 =>
        RePPL.Inference.ADEV.Distributions.Normal.Quadratic.hermiteMean fun d2 =>
          let z1 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1)
          let z2 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg2.eval base ev2.pure (z1, env)) d2)
          (value.eval base valuePure (z2, z1, env)).val :=
      Envelope.Quadratic.divRight (selection.ofRat 2)
        (Envelope.Quadratic.add (hB.1 one) (hB.1 (Dedekind.neg one)))
    have hSize : ENNReal.Finite (lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d1 =>
        lintegral (bodyInterp.kernel
          (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1), env))
          fun sample => ENNReal.ofReal (abs sample.val)) := by
      have hEq : ∀ d1,
          lintegral (bodyInterp.kernel
            (Carrier.Stock.Real.realLift
              (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1), env))
            (fun sample => ENNReal.ofReal (abs sample.val)) =
          lintegral RePPL.Inference.ADEV.Distributions.Normal.standardNormal fun d2 =>
            ENNReal.ofReal (abs (value.eval base valuePure
              (Carrier.Stock.Real.realLift
                (RePPL.Distributions.Normal.Affine.affineAt
                  (arg2.eval base ev2.pure
                    (Carrier.Stock.Real.realLift
                      (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1), env)) d2),
               Carrier.Stock.Real.realLift
                 (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1),
               env)).val) := by
        intro d1
        let z1 := Carrier.Stock.Real.realLift
          (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1)
        have hK : bodyInterp.kernel (z1, env) =
            RePPL.Inference.ADEV.Distributions.Normal.standardNormal.map
              (fun d2 => value.eval base valuePure
                (Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg2.eval base ev2.pure (z1, env)) d2),
                 z1, env))
              (MeasurableMap.comp
                (Evidence.valueMeasurable
                  (FirstOrderContext.cons (.real .all) (FirstOrderContext.cons (.real .all) environment))
                  (.real .all) value valuePure)
                (Space.pair_measurable
                  (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
                    (RePPL.Distributions.Normal.Affine.affineAt_measurable _))
                  (MeasurableMap.constant _ _ (z1, env)))) := by
          rw [RePPL.Inference.ADEV.Rules.bind_return_apply (.real .all) value valuePure bodyInterp (z1, env)]
          have hS2 : (bodyInterp.source (a := .real .all)).kernel (z1, env) =
              RePPL.Inference.ADEV.Distributions.Normal.standardNormal.map
                (fun d2 => Carrier.Stock.Real.realLift
                  (RePPL.Distributions.Normal.Affine.affineAt (arg2.eval base ev2.pure (z1, env)) d2))
                (MeasurableMap.comp Carrier.Stock.Real.realLift_measurable
                  (RePPL.Distributions.Normal.Affine.affineAt_measurable _)) := by
            show g2.kernel (z1, env) = _
            erw [FirstOrderInterpretation.kernel_subst_apply _
              RePPL.Distributions.Normal.Polar.Reading.gaussianReading
              (RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure
              (fun v => Meaning.Safe.of_pure
                ((RePPL.Distributions.Normal.Polar.Reading.callSubstitution_measurable
                  (FirstOrderContext.cons (.real .all) environment) arg2 ev2).pure v) _)]
            exact RePPL.Inference.ADEV.Distributions.Normal.gaussian_affine _
          rw [hS2, Measure.map_comp]
        rw [hK]
        erw [lintegral_map _ _ _ (abs_measurable (real_inclusion_measurable .all))]
      simp only [hEq]
      exact biquadratic_lintegral_finite hB
    exact Probability.Inference.Derivative.Continuous.hasRealIntegral_bind
      RePPL.Inference.ADEV.Distributions.Normal.standardNormal _
      (real_inclusion_measurable .all) hSize
      (Measure.ae_of_forall fun d1 =>
        RePPL.Inference.ADEV.Distributions.Normal.Quadratic.return_integral
          (FirstOrderContext.cons (.real .all) environment) arg2 ev2 value valuePure
          (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure env) d1), env)
          (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.integral (hB.2 d1)))
      (RePPL.Inference.ADEV.Distributions.Normal.Quadratic.integral hOuterQuad)
  diff {d f point} hEnv :=
    let atPair (d1 d2 : selection.Carrier) :
        ScalarDiffAt (fun x =>
          let z1 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (f x)) d1)
          let z2 := Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg2.eval base ev2.pure (z1, f x)) d2)
          (value.eval base valuePure (z2, z1, f x)).val) point :=
      let hEnv1 : EnvDiffAt (.real .all :: context)
          (fun x => (Carrier.Stock.Real.realLift
            (RePPL.Distributions.Normal.Affine.affineAt (arg1.eval base ev1.pure (f x)) d1), f x)) point :=
        ⟨affineAt_scalarDiffAt arg1Diff hEnv d1, hEnv⟩
      valueDiff ⟨affineAt_scalarDiffAt arg2Diff hEnv1 d2, hEnv1⟩
    let atD1 (d1 : selection.Carrier) :=
      ((atPair d1 one).add (atPair d1 (Dedekind.neg one))).div
        (ScalarDiffAt.const (selection.ofRat 2) point) two_ne_zero
    ((atD1 one).add (atD1 (Dedekind.neg one))).div
      (ScalarDiffAt.const (selection.ofRat 2) point) two_ne_zero

/-- Transport `CodeExpectation` across syntactic program equality. -/
@[trust_claim] noncomputable def ofEq {context : Ctx} {grade : Grade}
    {environment : FirstOrderContext context}
    {program program' : Code context grade (.real .all)}
    (eq : program = program')
    {interp : FirstOrderInterpretation environment (.real .all) program}
    (inner : CodeExpectation environment program' (eq ▸ interp)) :
    CodeExpectation environment program interp := by
  subst eq
  exact inner

/-- Package `CodeExpectation` + `ValidBalls` directly into `Request.Regular`. -/
@[trust_claim] theorem toRegular {ty : Ty} {grade : Grade}
    {euclidean : Euclidean ty} {valid : ty.denote base → Prop}
    {program : Code [ty] grade (ty% ℝ)}
    {interp : FirstOrderInterpretation euclidean.parameter_context (.real .all) program}
    (exp : CodeExpectation euclidean.parameter_context program interp)
    (balls : ValidBalls euclidean valid) :
    Request.Regular euclidean valid
      (interp.kernel.precomp (encodeParameter valid) (encodeParameter_measurable euclidean valid)) :=
  regular_of_expectation (fun coords => exp.expectation (euclidean.unflatten coords, ()))
    (fun point => by
      rw [Kernel.precomp_apply]
      dsimp only [encodeParameter]
      rw [euclidean.unflatten_flatten]
      exact exp.hasIntegral (point.val, ()))
    balls
    (fun point => exp.diff (euclidean_env_diffAt euclidean (euclidean.flatten point.val)))

end CodeExpectation

/-! ### Premise structures and `@[qualified_plan]` registrations -/

/-- Single flat premise structure for exact reverse-mode gradient answers. -/
structure ExactReversePremise {ty : Ty} {grade : Grade}
    (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) : Type where
  splitBuilt : SplitBuilt euclidean.parameter_context (.real .all)
    euclidean.trackedCtx (trivial : Tracked (.real .all))
    (.product euclidean.reals.sumFree .unit) (.real .all)
    program (Loss.identity [ty] (ADEV.Sound.validDomain valid))
  pointMass : splitBuilt.split.IsPointMass
  neighborhood : ∀ point : { point // valid point },
    DirectionalNeighborhood euclidean valid point.val
  regular : Request.Regular euclidean valid
    ((splitBuilt.built.interpretation).kernel.precomp
      (encodeParameter valid) (encodeParameter_measurable euclidean valid))

/-- Single flat premise structure for staged reverse-mode gradient answers. -/
structure StagedReversePremise {ty : Ty} {grade : Grade}
    (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) : Type where
  splitBuilt : SplitBuilt euclidean.parameter_context (.real .all)
    euclidean.trackedCtx (trivial : Tracked (.real .all))
    (.product euclidean.reals.sumFree .unit) (.real .all)
    program (Loss.identity [ty] (ADEV.Sound.validDomain valid))
  neighborhood : ∀ point : { point // valid point },
    DirectionalNeighborhood euclidean valid point.val

/-- Qualified plan delivering exact reverse-mode gradients on draw-free regular
programs via `adevReverse_exact_unweighted` (when unweighted) or `adevReverse_exact`.
Refuses programs with draws in O(1) via `drawFree`. -/
@[trust_claim] noncomputable def adevReverseExactPlan {ty : Ty} {grade : Grade}
    (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) (drawFree : True) :
    Refinement.{1, 1} (Request.GradientAnswer euclidean valid program) where
  Premise := ExactReversePremise euclidean valid program
  reconstruct premise :=
    let _ := drawFree
    match premise.splitBuilt.unweighted? with
    | some ⟨unweighted⟩ =>
        adevReverse_exact_unweighted euclidean valid premise.splitBuilt.built
          premise.neighborhood premise.regular premise.splitBuilt.split
          unweighted premise.pointMass
    | none =>
        adevReverse_exact euclidean valid premise.splitBuilt.built
          premise.neighborhood premise.regular premise.splitBuilt.split
          premise.pointMass

/-- Qualified plan delivering staged reverse-mode answers on stochastic and
draw-free programs via `CodeSplit.toUnweightedStagedAnswer` or `toStagedAnswer`. -/
@[trust_claim] noncomputable def adevStagedPlan {ty : Ty} {grade : Grade}
    (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (program : Code [ty] grade (ty% ℝ)) :
    Refinement.{1, 1} (StagedAnswer euclidean valid program) where
  Premise := StagedReversePremise euclidean valid program
  reconstruct premise :=
    match premise.splitBuilt.unweighted? with
    | some ⟨unweighted⟩ =>
        premise.splitBuilt.split.toUnweightedStagedAnswer euclidean valid
          premise.splitBuilt.built premise.neighborhood unweighted
    | none =>
        premise.splitBuilt.split.toStagedAnswer euclidean valid
          premise.splitBuilt.built premise.neighborhood

attribute [qualified_plan drawFree] adevReverseExactPlan
attribute [qualified_plan] adevStagedPlan

end RePPL.Inference.ADEV.Reverse.Plan

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
