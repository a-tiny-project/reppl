module
public meta import Lean.Meta.Tactic.Replace
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Weighted.Law
public import RePPL.Ch.Meaning.Fix.Skeleton
public import RePPL.Inference.Weighted.Answer
public import RePPL.Inference.Exact.Plan
public import RePPL.Inference.Exact.Encoded
public import RePPL.Inference.Core.Rules
public meta import RePPL.Inference.Core.RequestMetadata
public meta import RePPL.Inference.Core.Rules
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Class
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Class
import all Lean.Elab.Tactic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Tactic.Basic
import all Lean.Elab.Term.TermElabM
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
import all Lean.Meta.SynthInstance
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.SynthInstance
import all Lean.Parser.Extension
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Parser.Extension
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

/-!
# The marginal of a weighted answer

A weighted sampler draws pairs of a value and a weight. Its marginal is the
law of the values with the weights dropped. `Marginal resultType answer child` says that
`child`, a score-free program at the answer's context, has that law at every
encoded parameter: its kernel is the answer's exhibit read through `fst`. The
fact is about the exhibit's law, never its syntax, so a child that reads as
the target does can stand in for the exhibit wherever only the values matter.

At `fix` this is the skeleton of an own child (`Ch.Meaning.Fix.Skeleton`):
`keeping_marginal` relates `child` to the sampler's own child under the
projection tests. The child is at the target's grade, so a skeleton keeps
each child's own form, a probability draw unlifted. Every answer has the child
`unweighAt grade exhibit`, its exhibit's draws read through `fst`
(`marginal_unweigh`). An answer built from the target's own pieces has a
child built from the same pieces, which a certificate reading the skeleton can
read: a theorem registered with `@[fix_marginal]` gives it for one answer
constructor, from the marginals of the constructor's answer arguments.

`fix_marginal` closes a `Marginal resultType answer ?child` goal. It reads the head
constant of the answer term, which is the answer's construction: it applies
the theorems registered at that head and closes their premises in turn, and a
head with none it unfolds to its definition. A head it cannot read, a
constructor or a variable, gets `marginal_unweigh`. The exhibit itself is never
unfolded.

The own route at `fix` asks `OwnMarginal resultType answer` after its answer, so
`fix_marginal` runs once the answer is solved: its one template computes the
child.
-/

@[expose] public section

set_option autoImplicit false
set_option compiler.relaxedMetaCheck true

namespace RePPL.Inference.Weighted.Fix.Marginal

open Lean Meta
open Probability Probability.Measure Probability.Measure.Real Probability.Real Probability.Inference
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax
open RePPL.Ch.Carrier.Space RePPL.Inference.Exact.Plan RePPL.Inference.Exact.Encoded
open RePPL.Ch.Meaning.Fix.Weighted (Paired weight)
open Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-! ### Laws on the first-order carriers -/

section Laws

variable {Γ : Ctx} {g : Grade} {τ : Ty} {e : FirstOrderContext Γ} {o : FirstOrder τ}
  {p : Code Γ g τ}

/-- A first-order program's kernel integrates a test as its law integrates the
test read on the quasi-Borel carrier. -/
@[trust_claim] theorem kernel_lintegral (i : FirstOrderInterpretation e o p)
    (ρ : Env base Γ) {test : τ.denote base → ENNReal}
    (measurable : ENNRealMeasurable o.space test) :
    lintegral (i.kernel ρ) test =
      lintegral
        (Meaning.Space.Monad.Laws.embed g (Meaning.Space.Types.space τ)
          (Meaning.Safe.Meaning.meaning p i.safe
            (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e ρ))).val
        (fun value => test (Meaning.Space.Comparison.toAtomic o value)) := by
  rw [i.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq]
  exact lintegral_map _ _ _ measurable

/-- A first-order program's law integrates a test as its kernel integrates the
test carried back from the first-order carrier. -/
@[trust_claim] theorem lintegral_meaning (i : FirstOrderInterpretation e o p)
    (input : (Meaning.Space.Types.environment Γ).Carrier)
    {test : (Meaning.Space.Types.space τ).Carrier → ENNReal}
    (measurable : ENNRealMeasurable (Meaning.Space.Types.space τ).toMeasurable test) :
    lintegral
        (Meaning.Space.Monad.Laws.embed g (Meaning.Space.Types.space τ)
          (Meaning.Safe.Meaning.meaning p i.safe input)).val test =
      lintegral (i.kernel (Meaning.FirstOrder.Values.toAtomicEnvironment e input))
        (fun value => test (Meaning.Space.Comparison.ofAtomic o value)) := by
  rw [kernel_lintegral i _ (ENNRealMeasurable.comp measurable
      (Meaning.FirstOrder.Values.ofAtomic_measurable o)),
    Meaning.FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment]
  exact lintegral_congr _ fun value => by rw [Meaning.Space.Comparison.ofAtomic_toAtomic]

end Laws

/-- `fst` on a weighted result's first-order carrier. -/
@[trust_claim] theorem first_measurable {ty : Ty} (resultType : FirstOrder ty) :
    MeasurableMap (FirstOrder.product resultType (.real .nonneg)).space resultType.space
      Prod.fst :=
  Probability.Measure.Space.first_measurable _ _

/-- `child` has the law of `answer`'s draws with their weights dropped, at
every encoded parameter. -/
def Marginal {α : Type} {source : Probability.Measure.Space α} {context : Ctx}
    {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
    (resultType : FirstOrder ty) {program : Code context grade ty}
    {encoding : Encoding source environment}
    (answer : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment program encoding)
    (child : Code context grade ty) : Prop :=
  ∃ (childMeaning : FirstOrderInterpretation environment resultType child)
    (reading : FirstOrderInterpretation environment (.product resultType (.real .nonneg))
      answer.exhibit),
    ∀ parameter, childMeaning.kernel (encoding.encode parameter) =
      (reading.kernel (encoding.encode parameter)).map Prod.fst (first_measurable resultType)

section Answers

variable {α : Type} {source : Probability.Measure.Space α} {context : Ctx}
  {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
  {resultType : FirstOrder ty} {program : Code context grade ty}
  {encoding : Encoding source environment}

/-- A weighted program's draws with their weights dropped, at a grade. -/
def unweighAt {context : Ctx} {ty : Ty} :
    (grade : Grade) → Code context .prob (.product ty weight) → Code context grade ty
  | .prob, sampler => .bind sampler (.ret (.projectFirst (.var .head)))
  | .sfin, sampler => Meaning.Fix.Skeleton.unweigh (Phrase.lift sampler)

/-- Every answer's draws, unweighed at the target's grade, have its marginal. -/
@[trust_claim] theorem marginal_unweigh
    (answer : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment program encoding) :
    Marginal resultType answer (unweighAt grade answer.exhibit) := by
  obtain ⟨_, _, _, reading, _⟩ := Weighted.Law.view resultType answer
  have pure : Pure (.projectFirst (.var .head) :
      Phrase (.product ty weight :: context) (.val ty)) := by
    change (ty.total && ((Ty.real .nonneg).total && (Ty.product ty (.real .nonneg)).total)) = true
    rw [total_reads.1 ty (.real .nonneg), resultType.total]
    rfl
  let first : FirstOrderInterpretation
      (FirstOrderContext.cons (.product resultType (.real .nonneg)) environment) resultType
      (.ret (.projectFirst (.var .head))) :=
    FirstOrderInterpretation.ret pure
  have point : ∀ (ρ : Env base context) draw, first.kernel (draw, ρ) =
      Kernel.deterministic Prod.fst (first_measurable resultType) draw := fun ρ draw => by
    rw [FirstOrderInterpretation.kernel_ret_eval pure, Kernel.deterministic_apply]
    simp only [phrase_eval, Var.get]
  cases grade with
  | prob =>
    refine ⟨reading.bind first, reading, fun parameter => ?_⟩
    refine (FirstOrderInterpretation.kernel_bind reading first _).trans ?_
    rw [← Measure.Measure.bind_deterministic]
    refine congrArg (Measure.Measure.bind _) (Kernel.ext fun draw => ?_)
    rw [Kernel.precomp_apply]
    exact point _ draw
  | sfin =>
    refine ⟨reading.lift.bind first.lift, reading, fun parameter => ?_⟩
    refine (FirstOrderInterpretation.kernel_bind reading.lift first.lift _).trans ?_
    rw [FirstOrderInterpretation.kernel_lift_apply reading.lift,
      ← Measure.Measure.bind_deterministic]
    refine congrArg (Measure.Measure.bind _) (Kernel.ext fun draw => ?_)
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_lift_apply first.lift]
    exact point _ draw

/-- A weighted answer's marginal at the parameters that are the environment,
read at every quasi-Borel environment: the child integrates every measurable
test as the exhibit integrates it at its draws' values. -/
@[trust_claim] theorem marginal_weighs
    {answer : Weighted.Answer.Encoded.WeightedSamplerAnswer environment.space
      environment program (Encoding.closed environment)}
    {child : Code context grade ty} (marginal : Marginal resultType answer child) :
    ∃ (safe : Meaning.Safe child Set.univ) (safe' : Meaning.Safe answer.exhibit Set.univ),
      ∀ input t, ENNRealMeasurable (Meaning.Space.Types.space ty).toMeasurable t →
        lintegral
            (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty)
              (Meaning.Safe.Meaning.meaning child safe input)).val t =
          lintegral
            (Meaning.Space.Monad.Laws.embed .prob (Meaning.Space.Types.space (.product ty weight))
              (Meaning.Safe.Meaning.meaning answer.exhibit safe' input)).val
            (fun pair => t pair.1) := by
  obtain ⟨childMeaning, reading, marginal⟩ := marginal
  refine ⟨childMeaning.safe, reading.safe, fun input t measurable => ?_⟩
  have equal : childMeaning.kernel (Meaning.FirstOrder.Values.toAtomicEnvironment environment input) =
      (reading.kernel (Meaning.FirstOrder.Values.toAtomicEnvironment environment input)).map
        Prod.fst (first_measurable resultType) :=
    marginal _
  rw [lintegral_meaning childMeaning input measurable,
    lintegral_meaning reading input
      (Meaning.Fix.Skeleton.projection_measurable ⟨measurable, rfl⟩),
    equal, lintegral_map _ _ _ (ENNRealMeasurable.comp measurable
      (Meaning.FirstOrder.Values.ofAtomic_measurable resultType))]
  rfl

end Answers

/-- At `fix`, a marginal of an own child's answer is a skeleton of the child:
it keeps the projection tests with the sampler's own child. -/
@[trust_claim] theorem keeping_marginal {state result : Ty} {context current current' : Ctx}
    (paired : Paired state result context current current')
    {environment : FirstOrderContext paired.scope.erased} {grade : Grade} {ty : Ty}
    {resultType : FirstOrder ty} {erased : Phrase paired.scope.erased (.code grade ty)}
    {answer : Weighted.Answer.Encoded.WeightedSamplerAnswer environment.space
      environment erased (Encoding.closed environment)}
    {child : Phrase paired.scope.erased (.code grade ty)}
    (marginal : Marginal resultType answer child) :
    Meaning.Fix.Weighted.KeepingAt Meaning.Fix.Skeleton.projection paired
      (child.rename paired.insert)
      ((Phrase.lift (answer.exhibit.subst paired.values)).rename paired.insert') := by
  obtain ⟨safe, safe', weighs⟩ := marginal_weighs marginal
  have substituted : Meaning.Safe (answer.exhibit.subst paired.values) Set.univ :=
    Meaning.Safe.subst _ paired.values (Paired.values_safe paired) safe'
  refine Meaning.Fix.Weighted.keeping_inserted paired child _ safe (Meaning.Safe.lift substituted)
    fun input t t' paired_ => ?_
  obtain ⟨measurable, rfl⟩ := paired_
  rw [weighs (paired.down input) t measurable,
    ← paired.meaning_values answer.exhibit safe' substituted input,
    (Meaning.Safe.Meaning.meaning_apply _ _ _).trans ((Meaning.Safe.lift_apply _ _ _).trans
      (congrArg (fun law => Probability.QuasiBorel.SFinite.ofProbability law)
        (Meaning.Safe.Meaning.meaningOn_eq_meaning _ substituted _ _)))]
  rfl

/-! ### Registration and the tactic -/

/-- The registered marginal theorems, each under the head constant of the
answer it concludes about. -/
initialize marginalExtension : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun rules (head, rule) => rules.insert head (((rules.find? head).getD #[]).push rule)
  }

/-- The answer and the child of a statement `Marginal resultType answer child`. -/
meta def marginalParts? (type : Expr) : Option (Expr × Expr) :=
  if type.isAppOf ``Marginal && 2 ≤ type.getAppNumArgs then
    some (type.appFn!.appArg!.consumeMData, type.appArg!)
  else none

initialize registerBuiltinAttribute {
  name := `fix_marginal
  descr := "register a theorem `… → Marginal resultType answer child` under its answer's head constant, \
    which `fix_marginal` applies at a goal whose answer has that head"
  applicationTime := .afterTypeChecking
  add := fun declName stx attributeKind => do
    Attribute.Builtin.ensureNoArgs stx
    let type := (← getConstInfo declName).type
    let head? ← MetaM.run' <| forallTelescope type fun _ conclusion =>
      return (marginalParts? conclusion).bind fun (answer, _) => answer.getAppFn.constName?
    let some head := head?
      | throwError "{declName}: `@[fix_marginal]` needs a statement `… → Marginal resultType answer child` \
          whose answer has a head constant"
    marginalExtension.add (head, declName) attributeKind
}

/-- The theorems registered at an answer head, in registration order. -/
meta def marginalRules (environment : Environment) (head : Name) : Array Name :=
  ((marginalExtension.getState environment).find? head).getD #[]

/-- The answer with its head constant unfolded, when the head is a definition. -/
meta def unfoldAnswer? (answer : Expr) : MetaM (Option Expr) := do
  let some head := answer.getAppFn.constName? | return none
  let some (.defnInfo _) := (← getEnv).find? head | return none
  return (← unfoldDefinition? answer).map (·.headBeta)

/-- Close `Marginal resultType answer child` by the registered theorems at the answer's
head, unfolding a head with none, and by `marginal_unweigh` where the head
cannot be read. -/
meta partial def closeMarginal (goal : MVarId) : MetaM Unit := do
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  let some (answer, child) := marginalParts? type
    | throwError "fix_marginal: the goal is not a `Marginal` fact{indentExpr type}"
  if let some head := answer.getAppFn.constName? then
    for rule in marginalRules (← getEnv) head do
      let saved ← saveState
      try
        let parts ← goal.apply (← mkConstWithFreshMVarLevels rule)
        for part in parts do
          unless ← part.isAssigned do
            if (marginalParts? (← instantiateMVars (← part.getType)).consumeMData).isSome then
              closeMarginal part
        for part in parts do
          unless ← part.isAssigned do
            throwError "fix_marginal: `{rule}` left a premise{indentExpr (← part.getType)}"
        return
      catch _ =>
        saved.restore
    if let some unfolded ← unfoldAnswer? answer then
      closeMarginal (← goal.replaceTargetDefEq (mkApp2 type.appFn!.appFn! unfolded child))
      return
  let parts ← goal.apply (← mkConstWithFreshMVarLevels ``marginal_unweigh)
  unless parts.isEmpty do
    throwError "fix_marginal: `marginal_unweigh` left a premise{indentExpr type}"

elab "fix_marginal" : tactic =>
  Lean.Elab.Tactic.liftMetaTactic fun goal => do
    closeMarginal goal
    return []

/-! ### The request at the own route -/

/-- A marginal of an answer with its child: what the own route at `fix` asks
after its answer, for its skeleton. -/
@[obligation, trust_claim] structure OwnMarginal {α : Type} {source : Probability.Measure.Space α}
    {context : Ctx} {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
    (resultType : FirstOrder ty) {program : Code context grade ty}
    {encoding : Encoding source environment}
    (answer : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment program encoding) : Type where
  child : Code context grade ty
  marginal : Marginal resultType answer child

request_facts {
  key := ``OwnMarginal
  category := some .obligation }

/-- The marginal `fix_marginal` reads from the answer's construction. -/
@[algorithm, trust_claim] def OwnMarginal.read {α : Type} {source : Probability.Measure.Space α}
    {context : Ctx} {environment : FirstOrderContext context} {grade : Grade} {ty : Ty}
    {resultType : FirstOrder ty} {program : Code context grade ty}
    {encoding : Encoding source environment}
    {answer : Weighted.Answer.Encoded.WeightedSamplerAnswer source environment program encoding} {child : Code context grade ty}
    (marginal : Marginal resultType answer child := by fix_marginal) :
    OwnMarginal resultType answer :=
  ⟨child, marginal⟩

end RePPL.Inference.Weighted.Fix.Marginal

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
