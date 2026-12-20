module

public meta import RePPL.Ch.Syntax.Type.WalkSimp
public import RePPL.Ch.Syntax.Type.WalkSimp
public import RePPL.Inference.ADEV.Built.At
public import RePPL.Inference.ADEV.Rules.Score
public import RePPL.Inference.ADEV.Rules.Phantom
public import RePPL.Inference.ADEV.Rules.Normalize
public import RePPL.Inference.ADEV.Rules.Constructs
public import RePPL.Inference.ADEV.Rules.MassAnswer
public import RePPL.Ch.Syntax.Notation
import RePPL.Inference.Core.Tactic.SiteFold
public meta import RePPL.Inference.Core.Tactic.SiteFold
import RePPL.Inference.Density.Registry
public meta import RePPL.Inference.Density.Registry
meta import Trust.Claim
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

set_option compiler.relaxedMetaCheck true
set_option autoImplicit false

namespace RePPL.Inference.ADEV.Plan.At

open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Walk.Step RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Inference.ADEV.Plan

variable {side : Side}

/-! ### Standalone law-level `BuiltAt` constructor rules -/

/-- Law-level return rule at arbitrary QBS `context` and result type `ty`. -/
@[trust_claim] def retRule {context : Ctx} {ty : Ty} {value : context ⊢ ty}
    {loss : Rules.LossAt context ty side} (pure : Pure value)
    (admissible : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      Rules.AdmissibleAt side value pure (curve zero)) :
    BuiltAt (.ret value) loss where
  safe := Safe.ret (Safe.of_pure pure Measure.Set.univ)
  generated := Code.GeneratedAt.ret value pure
  sound := Rules.SoundAt.ret value pure loss admissible

/-- Law-level uniform rule at arbitrary QBS `context`. -/
@[trust_claim] def uniformRule {context : Ctx}
    {loss : Rules.LossAt context (.real .unitInterval) side}
    (dominated : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      ∃ family : IntegralFamily uniform01,
        (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
          HasDominatedDifferenceQuotients family zero side) :
    BuiltAt (.prim .uniform .argsNil) loss where
  safe := Safe.prim .uniform Safe.argsNil
  generated := Code.GeneratedAt.uniform context
  sound := Rules.SoundAt.uniform loss dominated

/-- Law-level lift rule at arbitrary QBS `context` and result type `ty`. -/
@[trust_claim] def liftRule {context : Ctx} {ty : Ty} {code : Code context .prob ty}
    {loss : Rules.LossAt context ty side} (body : BuiltAt code loss) :
    BuiltAt (.lift code) loss where
  safe := Safe.lift body.safe
  generated := body.generated
  sound := Rules.SoundAt.lift body.sound

/-- Law-level score rule at arbitrary QBS `context`. -/
@[trust_claim] def scoreRule {context : Ctx} {weight : context ⊢ ℝ≥0}
    {loss : Rules.LossAt context .unit side} (pure : Pure weight)
    (admissible : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      Rules.AdmissibleAt side weight pure (curve zero)) :
    BuiltAt (.score weight) loss where
  safe := Safe.score (Safe.of_pure pure Measure.Set.univ)
  generated := Code.GeneratedAt.score weight pure
  sound := Rules.SoundAt.score weight pure loss admissible

/-- Law-level sum-case rule at arbitrary QBS `context` and arbitrary branch
types `left`, `right`, and result type `ty`. -/
@[trust_claim] def sumCasesRule {context : Ctx} {left right ty : Ty} {grade : Grade}
    {scrutinee : context ⊢ left ⊕ right}
    {firstBranch : Code (left :: context) grade ty}
    {secondBranch : Code (right :: context) grade ty}
    {loss : Rules.LossAt context ty side} (pure : Pure scrutinee)
    (first : BuiltAt firstBranch (loss.weaken left))
    (second : BuiltAt secondBranch (loss.weaken right))
    (admissible : Rules.AlongRelatedAt (side := side) context loss.domain fun curve _ =>
      Rules.AdmissibleAt side scrutinee pure (curve zero)) :
    BuiltAt (.sumCases scrutinee firstBranch secondBranch) loss where
  safe := Safe.sumCases (Safe.of_pure pure Measure.Set.univ)
    (Safe.safe_restrict _ (fun _ _ => trivial) first.safe)
    (Safe.safe_restrict _ (fun _ _ => trivial) second.safe)
  generated := Code.GeneratedAt.sumCases scrutinee pure first.generated second.generated
  sound := Rules.SoundAt.sumCases scrutinee pure loss admissible first.sound second.sound

/-- Law-level finite nonempty superposition rule at arbitrary QBS `context` and
result type `ty`. -/
@[trust_claim] noncomputable def superposeFiniteRule {context : Ctx} {index ty : Ty}
    {countable : Key index} (fk : Ch.Surface.Derived.Memo.FiniteKey index)
    (fkKey : fk.key = countable)
    {body : Code (index :: context) .sfin ty}
    (head : index.denote base) (tail : List (index.denote base))
    (hList : (Exact.Enumerate.Superpose.FiniteKey.finite fk).values = head :: tail)
    {loss : Rules.LossAt context ty side}
    (built : BuiltAt body (loss.weaken index)) :
    BuiltAt (.superpose countable body) loss where
  safe := Safe.superpose countable (Safe.safe_restrict _ (fun _ _ => trivial) built.safe)
  generated := Rules.Constructs.superposeGeneratedAt fk head tail built.generated
  sound := Rules.Constructs.superposeFiniteSoundAt countable fk fkKey head tail hList loss
    built.sound

/-- Law-level force-thunk rule at arbitrary QBS `context` and result type `ty`. -/
@[trust_claim] def forceThunkRule {context : Ctx} {grade : Grade} {ty : Ty}
    {body : Code context grade ty} {loss : Rules.LossAt context ty side}
    (built : BuiltAt body loss) :
    BuiltAt (.force (.thunk body)) loss where
  safe := Safe.force (Safe.thunk built.safe)
  generated := built.generated
  sound := Rules.SoundAt.forceThunk built.sound

/-- Law-level empty-list fold rule at arbitrary QBS `context` and state type. -/
@[trust_claim] def foldMNilRule {context : Ctx} {grade : Grade} {row state : Ty}
    {initial : Code context grade state} {step : Code (row :: state :: context) grade state}
    {loss : Rules.LossAt context state side}
    (built : BuiltAt initial loss) (stepSafe : Safe step Measure.Set.univ) :
    BuiltAt (.foldM initial step .listNil) loss where
  safe := Safe.foldM built.safe stepSafe Safe.listNil
  generated := built.generated
  sound := Rules.SoundAt.foldMNil stepSafe built.sound

/-- Law-level promoted-normalizer rule at arbitrary QBS `context` and result
type `ty`. -/
@[trust_claim] def promoteNormalizeOkRule {context : Ctx} {ty : Ty}
    {body : Code context .sfin ty} {loss : Rules.LossAt context ty side}
    (built : BuiltAt body loss)
    (obligation : Rules.NormalizeMassAt built.safe loss.domain side) :
    BuiltAt (.promote (Code.normalizeOk body)) loss where
  safe := Safe.promote_normalizeOk built.safe obligation.weights.normalizable
  generated := built.generated.normalize obligation.mass obligation.pure
  sound := Rules.SoundAt.promoteNormalizeOk loss built.sound obligation

/-! ### Declarative law-level refinement fold -/

def cutAt {Result : Type} (plan : Refinement.{1, 1} Result) : Refinement.{1, 1} Result :=
  plan.withCut

def andThenAt {Result : Type} {Next : Result → Type} (first : Refinement.{1, 1} Result)
    (next : (result : Result) → Refinement.{1, 1} (Next result)) :
    Refinement.{1, 1} ((result : Result) ×' Next result) :=
  Refinement.andThen first next

noncomputable def valueSiteAt {context : Ctx} {ty : Ty} {Result : Type} (value : context ⊢ ty)
    (rest : Pure value → Refinement.{1, 1} Result) : Refinement.{1, 1} Result :=
  (andThenAt (Refinement.identity (PLift (Pure value))) fun pure => rest pure.down).map
    fun built => built.2

def assumeAt {Result : Type} (claim : Prop) (finish : claim → Result) :
    Refinement.{1, 1} Result where
  Premise := PLift claim
  reconstruct := fun proof => finish proof.down

def assumeAlongAt {context : Ctx} {ty : Ty} {Result : Type}
    (data : Rules.LossDataAt context ty)
    (property : (selection.Carrier → (environment context).Carrier) →
      (environment (Dual.Core.dualCtx context)).Carrier → Prop)
    (finish : Rules.AlongRelatedAt (side := side) context data.domain property → Result) :
    Refinement.{1, 1} Result :=
  match data, finish with
  | { domain, .. }, finish =>
      assumeAt (Rules.AlongRelatedAt (side := side) context domain property) finish

def massObligationAt {context : Ctx} {ty : Ty} {code : Code context .sfin ty} {Result : Type}
    (loss : Rules.LossAt context ty side) (safe : Safe code Measure.Set.univ)
    (finish : Rules.NormalizeMassAt safe loss.domain side → Result) :
    Refinement.{1, 1} Result :=
  match loss, finish with
  | { domain, .. }, finish =>
      (Refinement.identity (Rules.NormalizeMassAt safe domain side)).map finish

/-- Law-level fold motive: no `FirstOrderContext` or `FirstOrder ty`. -/
def AdevMotiveAt {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .code _ ty, program =>
      ∀ (side : Side), (loss : Rules.LossAt context ty side) →
        Refinement.{1, 1} (BuiltAt program loss)
  | .val _, _ => PUnit.{2}
  | .args _, _ => PUnit.{2}

noncomputable def phantomPlanAt {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : Rules.Phantom.PhantomSite value) (loss : Rules.LossAt context ty side)
    (boundaryPure : Pure site.boundary) (thenPure : Pure site.thenValue)
    (elsePure : Pure site.elseValue) :
    Refinement.{1, 1} (BuiltAt (.bind (.prim .uniform .argsNil) (.ret value)) loss) :=
  assumeAlongAt loss.toLossDataAt
    (fun curve _ =>
      Rules.Phantom.PhantomAdmissibleAt (side := side) site boundaryPure thenPure elsePure curve)
    (phantomDerivAt site loss boundaryPure thenPure elsePure)

noncomputable def phantomBuildAt {context : Ctx} {ty : Ty} {value : (context, 𝕀) ⊢ ty}
    (site : Rules.Phantom.PhantomSite value) :
    AdevMotiveAt (Phrase.bind (.prim .uniform .argsNil) (.ret value) : Code context _ ty) :=
  fun _ loss =>
    cutAt <| valueSiteAt site.boundary fun boundaryPure =>
      valueSiteAt site.thenValue fun thenPure =>
        valueSiteAt site.elseValue fun elsePure =>
          phantomPlanAt site loss boundaryPure thenPure elsePure

def AdevInnerAt {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | _, .normalizeTotal source => AdevMotiveAt source
  | _, .thunk body => AdevMotiveAt body
  | _, _ => PUnit.{2}

def AdevPromotedAt {context : Ctx} : {judgment : Judgment} → Phrase context judgment → Type 1
  | .code .sfin _, body => AdevMotiveAt (Phrase.promote body)
  | _, _ => PUnit.{2}

noncomputable def AdevPromotedAt.identity {context : Ctx} :
    {judgment : Judgment} → (phrase : Phrase context judgment) → AdevPromotedAt phrase
  | .code .sfin _, _ => fun _ _ => Refinement.identity _
  | .code .prob _, _ => PUnit.unit
  | .val _, _ => PUnit.unit
  | .args _, _ => PUnit.unit

structure AdevStepAt {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Type 1 where
  plan : AdevMotiveAt phrase
  inner : AdevInnerAt phrase
  promoted : AdevPromotedAt phrase

noncomputable def adevNothingAt {context : Ctx} {grade : Grade} {ty : Ty}
    (phrase : Phrase context (.code grade ty)) : AdevMotiveAt phrase :=
  fun _ _ => Refinement.identity _

noncomputable def adevPromoteBindAt {context : Ctx} {first ty : Ty} {left right : Grade} :
    (source : Phrase context (.code left first)) →
      (body : Phrase (first :: context) (.code right ty)) →
      AdevInnerAt source →
      AdevPromotedAt (Phrase.bind source body)
  | .normalizeTotal source, body, plan =>
      match Code.okTail? body with
      | none => AdevPromotedAt.identity _
      | some found => by
          have grade := found.down.grade
          have same := found.down.same
          have code := found.down.code
          cases grade
          cases same
          cases eq_of_heq code
          exact fun side loss =>
            cutAt <| (andThenAt (plan side loss) fun built =>
                massObligationAt loss built.safe fun obligation =>
                  promoteNormalizeOkRule built obligation).map
              fun built => built.2
  | _, _, _ => AdevPromotedAt.identity _

noncomputable def adevForceAt {context : Ctx} {grade : Grade} {ty : Ty} :
    (value : Phrase context (.val (.thunk grade ty))) →
      AdevInnerAt value →
      AdevMotiveAt (Phrase.force value)
  | .thunk _body, plan =>
      fun side loss => cutAt <| (plan side loss).map forceThunkRule
  | _, _ => adevNothingAt _

noncomputable def adevFoldMAt {context : Ctx} {grade : Grade} {row state : Ty}
    (initial : Phrase context (.code grade state))
    (step : Phrase (row :: state :: context) (.code grade state)) :
    (rows : Phrase context (.val (.list row))) →
      AdevMotiveAt initial →
      AdevMotiveAt (Phrase.foldM initial step rows)
  | .listNil, initPlan =>
      fun side loss =>
        cutAt <| (andThenAt (initPlan side loss) fun built =>
          assumeAt (Safe step Measure.Set.univ) fun stepSafe =>
            foldMNilRule built stepSafe).map
          fun pair => pair.2
  | _, _ => adevNothingAt _

noncomputable def adevSuperposeAt {context : Ctx} {index ty : Ty}
    (countable : Key index) (body : Phrase (index :: context) (.code .sfin ty))
    (bodyPlan : AdevMotiveAt body) : AdevMotiveAt (Phrase.superpose countable body) :=
  match hInfer : Exact.Enumerate.Superpose.infer countable with
  | none => adevNothingAt _
  | some fk =>
      match hVals : (Exact.Enumerate.Superpose.FiniteKey.finite fk).values with
      | [] => adevNothingAt _
      | head :: tail =>
          fun side loss =>
            cutAt <| (bodyPlan side (loss.weaken index)).map fun built =>
              superposeFiniteRule fk (Exact.Enumerate.Superpose.infer_key_eq hInfer) head tail
                hVals built

noncomputable def adevBindAt {context : Ctx} {first ty : Ty} {left right : Grade} :
    (source : Code context left first) →
      (continuation : Code (first :: context) right ty) →
      AdevMotiveAt source →
      AdevMotiveAt continuation →
      AdevMotiveAt (.bind source continuation)
  | .ret value, _continuation, _, bodyPlan =>
      fun side loss =>
        cutAt <| valueSiteAt value fun pure =>
          (andThenAt (bodyPlan side (loss.weaken first)) fun later =>
            assumeAlongAt loss.toLossDataAt
              (fun curve _ => Rules.AdmissibleAt side value pure (curve zero))
              fun admissible => bindRetDerivRuleAt pure admissible later).map
            fun pair => pair.2
  | source, continuation, sourcePlan, bodyPlan =>
      Rules.Phantom.phantomOr (fun {_} code => AdevMotiveAt code) phantomBuildAt source continuation
        fun side loss =>
          cutAt <|
            (andThenAt
                (andThenAt (bodyPlan side (loss.weaken first)) fun later =>
                  sourcePlan side (Rules.LossAt.bind loss later.safe later.generated later.sound))
                fun built =>
                  assumeAlongAt loss.toLossDataAt
                    (fun curve dualInput =>
                      Rules.BindIntegrableAt built.2.safe built.1.safe built.2.generated
                        built.1.generated loss.toLossDataAt curve dualInput side)
                    fun integrable =>
                      bindDerivRuleAt built.1 built.2 integrable).map
              fun built => built.2

/-- Law-level ADEV fold algebra with zero `firstOrder?` refusals. -/
noncomputable def adevAlgebraAt : Phrase.Algebra (fun _ _ phrase => AdevStepAt phrase) where
  var := fun _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  roll := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  unroll := fun _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  fold := fun _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  unit := ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  atomEq := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  indexEq := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  indexArith := fun _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  literal := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  pair := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  projectFirst := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  projectSecond := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  inl := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  inr := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  valueSumCases := fun _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  lam := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  app := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  ite := fun _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  nullary := fun _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  unary := fun _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  binary := fun _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  reduce := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  tabulate := fun _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  tensorIndex := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  dotGeneral := fun _ _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  scatterAdd := fun _ _ _ _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  argsNil := ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  argsCons := fun _ _ _ _ => ⟨PUnit.unit, PUnit.unit, PUnit.unit⟩
  thunk := fun _ body => ⟨PUnit.unit, body.plan, PUnit.unit⟩
  ret := fun value _ =>
    ⟨fun side loss =>
        cutAt <| valueSiteAt value fun pure =>
          assumeAlongAt loss.toLossDataAt
            (fun curve _ => Rules.AdmissibleAt side value pure (curve zero))
            fun admissible => retRule pure admissible,
      PUnit.unit, AdevPromotedAt.identity _⟩
  prim := fun primitive arguments _ =>
    ⟨match primitive, arguments with
      | .uniform, .argsNil =>
          fun side loss =>
            cutAt <| assumeAlongAt loss.toLossDataAt
              (fun curve _ =>
                ∃ family : IntegralFamily uniform01,
                  (∀ step draw, family.integrand step draw = loss.value (curve step) draw) ∧
                    HasDominatedDifferenceQuotients family zero side)
              fun dominated => uniformRule dominated
      | .require _, _ => adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  lift := fun _ source =>
    ⟨fun side loss => cutAt <| (source.plan side loss).map liftRule,
      PUnit.unit, AdevPromotedAt.identity _⟩
  bind := fun source continuation sourceStep bodyStep =>
    ⟨adevBindAt source continuation sourceStep.plan bodyStep.plan,
      PUnit.unit, adevPromoteBindAt source continuation sourceStep.inner⟩
  score := fun weight _ =>
    ⟨fun side loss =>
        cutAt <| valueSiteAt weight fun pure =>
          assumeAlongAt loss.toLossDataAt
            (fun curve _ => Rules.AdmissibleAt side weight pure (curve zero))
            fun admissible => scoreRule pure admissible,
      PUnit.unit, AdevPromotedAt.identity _⟩
  sumCases := fun {_} {left} {right} {_} {_} scrutinee _ _ _ leftStep rightStep =>
    ⟨fun side loss =>
        cutAt <|
          (andThenAt
              ((leftStep.plan side (loss.weaken left)).pair (rightStep.plan side (loss.weaken right)))
              fun branches =>
                valueSiteAt scrutinee fun pure =>
                  assumeAlongAt loss.toLossDataAt
                    (fun curve _ => Rules.AdmissibleAt side scrutinee pure (curve zero))
                    fun admissible =>
                      sumCasesRule pure branches.1 branches.2 admissible).map
            fun built => built.2,
      PUnit.unit, AdevPromotedAt.identity _⟩
  superpose := fun countable body bodyStep =>
    ⟨adevSuperposeAt countable body bodyStep.plan, PUnit.unit, AdevPromotedAt.identity _⟩
  mem := fun _ _ _ => ⟨adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  memRec := fun _ _ _ _ _ _ => ⟨adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  vmap := fun _ _ _ _ => ⟨adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  force := fun value valueStep =>
    ⟨adevForceAt value valueStep.inner, PUnit.unit, AdevPromotedAt.identity _⟩
  promote := fun _ body => ⟨body.promoted, PUnit.unit, AdevPromotedAt.identity _⟩
  fail := ⟨adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  fix := fun _ _ _ _ => ⟨adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  rankFix := fun _ _ _ _ _ _ _ => ⟨adevNothingAt _, PUnit.unit, AdevPromotedAt.identity _⟩
  foldM := fun initial step rows initialStep _ _ =>
    ⟨adevFoldMAt initial step rows initialStep.plan, PUnit.unit, AdevPromotedAt.identity _⟩
  normalizeTotal := fun _ body => ⟨adevNothingAt _, body.plan, AdevPromotedAt.identity _⟩

noncomputable def adevStepAt {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : AdevStepAt phrase :=
  Phrase.walk adevAlgebraAt phrase

run_meta addFoldUnfolding ``adevStepAt

@[trust_claim] noncomputable def adevBuildAt {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) : AdevMotiveAt phrase :=
  (adevStepAt phrase).plan

@[trust_claim] noncomputable def adevPromoteAt {context : Ctx} {ty : Ty}
    (body : Phrase context (.code .sfin ty)) : AdevMotiveAt (Phrase.promote body) :=
  (adevStepAt body).promoted

/-! ### Automatic `derive` integration via `Core.Tactic.SiteFold` -/

section SiteFold

open Lean Elab Tactic Meta

/-- Persistent registry of law-level ADEV summaries keyed by call head name. -/
meta initialize lawSummaryExtension :
    ScopedEnvExtension (Name × Name) (Name × Name) (Array (Name × Name)) ←
  registerScopedEnvExtension {
    mkInitial := pure #[]
    ofOLeanEntry := fun _ entry => pure entry
    toOLeanEntry := id
    addEntry := Array.push
  }

/-- Register a law-level ADEV summary concluding `BuiltAt` at calls of `head`. -/
meta def registerLawSummary (head summary : Name) : MetaM Unit :=
  modifyEnv fun env => lawSummaryExtension.addEntry env (head, summary)

/-- Registered law-level ADEV summaries for `head`. -/
meta def lawSummariesFor (env : Environment) (head : Name) : Array Name :=
  (lawSummaryExtension.getState env).filterMap fun (h, s) =>
    if h == head then some s else none

/-- Close a goal consisting solely of `True`, `And`, definitional equalities,
and universal quantifiers after reducing to WHNF. -/
meta partial def closeTrivialProp (goal : MVarId) (fuel : Nat := 256) : MetaM Bool := do
  if fuel == 0 then return false
  goal.withContext do
    let target ← whnf (← instantiateMVars (← goal.getType))
    if target.isConstOf ``True then
      goal.assign (mkConst ``True.intro)
      return true
    if let some (_, lhs, rhs) := target.eq? then
      if ← isDefEq lhs rhs then
        goal.assign (← mkEqRefl lhs)
        return true
      return false
    if target.isAppOfArity ``And 2 then
      let lhsType := target.appFn!.appArg!
      let rhsType := target.appArg!
      let lhs ← mkFreshExprMVar lhsType
      let rhs ← mkFreshExprMVar rhsType
      if ← closeTrivialProp lhs.mvarId! (fuel - 1) then
        if ← closeTrivialProp rhs.mvarId! (fuel - 1) then
          goal.assign (mkApp4 (mkConst ``And.intro) lhsType rhsType lhs rhs)
          return true
      return false
    if target.isForall then
      let (_, inner) ← goal.intro1
      return ← closeTrivialProp inner (fuel - 1)
    return false

/-- Try to close an `AlongRelatedAt` goal whose conclusion is an `AdmissibleAt`
obligation that reduces to trivial structural `True`/`And`/`∀` facts. -/
meta def tryCloseAlongRelatedAt (goal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let target ← instantiateMVars (← goal.getType)
    let inner ←
      if target.isAppOfArity ``PLift 1 then
        let sub ← mkFreshExprMVar target.appArg!
        goal.assign (mkApp2 (.const ``PLift.up target.getAppFn.constLevels!) target.appArg! sub)
        pure sub.mvarId!
      else
        pure goal
    let innerType ← instantiateMVars (← inner.getType)
    unless innerType.isAppOf ``Rules.AlongRelatedAt do
      saved.restore
      return false
    let (_, bodyGoal) ← inner.introN 4
    let bodyType ← instantiateMVars (← bodyGoal.getType)
    unless bodyType.isAppOf ``Rules.AdmissibleAt do
      saved.restore
      return false
    let (_, rawGoal) ← bodyGoal.introN 2
    if ← closeTrivialProp rawGoal then
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Try to close a `Pure value` or `PLift (Pure value)` goal by `rfl`. -/
meta def tryClosePure (goal : MVarId) : MetaM Bool := do
  let saved ← saveState
  try
    let target ← instantiateMVars (← goal.getType)
    let inner ←
      if target.isAppOfArity ``PLift 1 then
        let sub ← mkFreshExprMVar target.appArg!
        goal.assign (mkApp2 (.const ``PLift.up target.getAppFn.constLevels!) target.appArg! sub)
        pure sub.mvarId!
      else
        pure goal
    let innerType ← instantiateMVars (← inner.getType)
    unless innerType.isAppOf ``Core.Pure do
      saved.restore
      return false
    let innerType ← whnf innerType
    let some (_, lhs, rhs) := innerType.eq? | do saved.restore; return false
    if ← isDefEq lhs rhs then
      inner.assign (← mkEqRefl lhs)
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Try applying a declaration by name to `goal`, rolling back on failure. -/
meta def tryApplyDecl (goal : MVarId) (decl : Name) : MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try
    let term ← mkConstWithFreshMVarLevels decl
    let subgoals ← goal.apply term
    return some subgoals
  catch _ =>
    saved.restore
    return none

/-- Extract the program argument from a `BuiltAt` goal type. -/
meta def builtAtProgram? (target : Expr) : Option Expr := do
  unless target.isAppOf ``BuiltAt do none
  let args := target.getAppArgs
  if args.size ≥ 6 then some args[4]! else none

/-- Simplify any immediately-closable `Pure`, `AlongRelatedAt AdmissibleAt`, or
definitional equality subgoals in place while returning the remaining subgoals. -/
meta def dischargeImmediate (goals : List MVarId) : MetaM (List MVarId) := do
  let mut remaining : List MVarId := []
  for g in goals do
    if ← g.isAssigned then
      continue
    if ← tryClosePure g then
      continue
    if ← tryCloseAlongRelatedAt g then
      continue
    if ← closeTrivialProp g then
      continue
    remaining := remaining ++ [g]
  return remaining

/-- Step a `BuiltAt program loss` goal: first registered law summaries, then
structural law rules for each constructor. -/
meta def stepBuiltAt (goal : MVarId) (target : Expr) (only : Bool) : TacticM Bool := do
  let some program := builtAtProgram? target | return false
  if !only then
    if let some head ← Density.Registry.callHead? program then
      let candidates := lawSummariesFor (← getEnv) head
      for summary in candidates do
        if let some subgoals ← tryApplyDecl goal summary then
          let remaining ← dischargeImmediate subgoals
          replaceMainGoal remaining
          return true
  let headProg ← whnfR program
  let fnName := headProg.getAppFn.constName?
  let tryRule (decl : Name) : TacticM Bool := do
    if let some subgoals ← tryApplyDecl goal decl then
      let remaining ← dischargeImmediate subgoals
      replaceMainGoal remaining
      return true
    return false
  match fnName with
  | some ``Phrase.ret =>
      tryRule ``retRule
  | some ``Phrase.prim =>
      tryRule ``uniformRule
  | some ``Phrase.lift =>
      tryRule ``liftRule
  | some ``Phrase.score =>
      tryRule ``scoreRule
  | some ``Phrase.sumCases =>
      tryRule ``sumCasesRule
  | some ``Phrase.force =>
      tryRule ``forceThunkRule
  | some ``Phrase.foldM =>
      tryRule ``foldMNilRule
  | some ``Phrase.promote =>
      tryRule ``promoteNormalizeOkRule
  | some ``Phrase.bind =>
      let bindArgs := headProg.getAppArgs
      if bindArgs.size ≥ 7 then
        let source := bindArgs[5]!
        let continuation := bindArgs[6]!
        let sourceWhnf ← whnfR source
        let contWhnf ← whnfR continuation
        if sourceWhnf.isAppOf ``Phrase.prim && contWhnf.isAppOf ``Phrase.ret then
          let value := contWhnf.getAppArgs.back!
          let saved ← saveState
          try
            let siteOpt ← whnf (← mkAppM ``Rules.Phantom.phantomSite? #[value])
            if siteOpt.isAppOfArity ``Option.some 2 then
              let site := siteOpt.appArg!
              let term ← mkAppM ``Plan.phantomDerivAt #[site]
              let subgoals ← goal.apply term
              let remaining ← dischargeImmediate subgoals
              replaceMainGoal remaining
              return true
          catch _ =>
            saved.restore
        if sourceWhnf.isAppOf ``Phrase.ret then
          if ← tryRule ``Plan.bindRetDerivRuleAt then
            return true
      tryRule ``Plan.bindDerivRuleAt
  | some ``Phrase.superpose =>
      let supArgs := headProg.getAppArgs
      if supArgs.size ≥ 5 then
        let countable := supArgs[3]!
        let saved ← saveState
        try
          let fkOpt ← whnf (← mkAppM ``Exact.Enumerate.Superpose.infer #[countable])
          if fkOpt.isAppOfArity ``Option.some 2 then
            let fk := fkOpt.appArg!
            let vals ← whnf (← mkAppM ``Exact.Enumerate.Superpose.Finite.values
              #[← mkAppM ``Exact.Enumerate.Superpose.FiniteKey.finite #[fk]])
            if vals.isAppOfArity ``List.cons 3 then
              let hd := vals.appFn!.appArg!
              let tl := vals.appArg!
              let fkKey ← mkAppM ``Exact.Enumerate.Superpose.infer_key_eq #[← mkEqRefl fkOpt]
              let hList ← mkEqRefl vals
              let term ← mkAppM ``superposeFiniteRule #[fk, fkKey, hd, tl, hList]
              let subgoals ← goal.apply term
              let remaining ← dischargeImmediate subgoals
              replaceMainGoal remaining
              return true
        catch _ =>
          saved.restore
      return false
  | _ =>
      if let some unfolded ← unfoldDefinition? program then
        let newTarget := target.replace fun sub =>
          if sub == program then some unfolded else none
        if newTarget != target then
          let newGoal ← goal.change newTarget
          replaceMainGoal [newGoal]
          return true
      return false

/-- Law-level ADEV site fold registered with `Core.Tactic.SiteFold`. -/
meta def adevAtSiteFold : Core.Tactic.SiteFold.SiteFold where
  step goal site only := do
    if site.isAppOf ``BuiltAt then
      return some (← stepBuiltAt goal site only)
    if site.isAppOf ``Rules.AlongRelatedAt ||
        (site.isAppOfArity ``PLift 1 && site.appArg!.isAppOf ``Rules.AlongRelatedAt) then
      if ← tryCloseAlongRelatedAt goal then
        replaceMainGoal []
        return some true
      return none
    return none
  trial _ _ _ := return false
  refusal _ := return none
  explain _ hole := hole.withContext do
    let target ← instantiateMVars (← hole.getType)
    let some program := builtAtProgram? target | return none
    let program ← whnfR program
    let construct := match program.getAppFn.constName? with
      | some name => m!"`{name.getString!}`"
      | none => m!"this construct"
    return some m!"the law-level ADEV fold has no rule for {construct}\n\
      tools: register a law-level ADEV summary concluding `BuiltAt`"

meta initialize Core.Tactic.SiteFold.registerSiteFold adevAtSiteFold

end SiteFold

end RePPL.Inference.ADEV.Plan.At

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
