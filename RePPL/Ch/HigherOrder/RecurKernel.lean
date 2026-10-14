import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.HigherOrder.DerivedRead
import RePPL.Ch.Semantics.FirstOrderDecision
import RePPL.Ch.Retry
import Problib.Measure.Kernel.Rejection
import Problib.Measure.Kernel.Composition.Piecewise
import Problib.Measure.Kernel.Composition.Bind.Transport
import Problib.Measure.Space.SumProduct
import Trust.Claim

set_option autoImplicit false

/-!
# A recursion's kernel through its body's kernel operator

A first-order recursion's kernel is its least law read on the first-order
carriers. This module reads the body's positive reading as a kernel operator
built from the body's syntax, and proves that the operator represents the
reading. The kernel is then the supremum of the operator's fuel, unfolds by one
step of the operator, and lies below every kernel one step keeps below itself.

A scope the reading builds comes with first-order evidence for its erased
context (`Built`): the body's own scope, then one first-order binder at a time.
A built scope encodes a raw environment of its erased context as an environment
of the child, holding one law at the recursive binder (`Built.encode`), and its
capture of that environment is the root encoding of the raw environment's
outer part (`Built.capture_encode`). So a call reads the approximant only at
points the root view encodes, and one held law serves every child.

A kernel reading (`KernelRead`) follows the reading's constructors: an
independent child is the view of its own law, a call precomposes the
approximant with the raw capture, bind attaches its source's draw to the input
and runs the body, and a case split reads its independent scrutinee and runs
the branch it selects. `KernelRead.represents` proves the operator represents
the reading. The guarded loop is the rejection loop of its attempt's kernel
(`FirstOrderInterpretation.kernel_loop`).
-/

namespace RePPL.Ch.HigherOrder

open Problib

namespace Recur

variable {context : Ctx} {grade : Grade} {ty : Ty}

/-- Bind on decomposed kernels: draw from the source, keep the input beside
the draw, and run the body on both. -/
@[trust_claim] noncomputable def bindKernel {α β γ : Type} {source : Measure.Space α}
    {middle : Measure.Space β} {target : Measure.Space γ}
    (first : Measure.Kernel.Certified source middle)
    (second : Measure.Kernel.Certified (Measure.Space.product middle source) target) :
    Measure.Kernel.Certified source target :=
  ⟨(first.kernel.attached first.sfinite).comp second.kernel,
    (Measure.Kernel.IsSFinite.attached first.sfinite).comp second.sfinite⟩

/-- At each input, bind runs the body on the source's draws, each kept beside
the input. -/
@[trust_claim] theorem bindKernel_apply {α β γ : Type} {source : Measure.Space α}
    {middle : Measure.Space β} {target : Measure.Space γ}
    (first : Measure.Kernel.Certified source middle)
    (second : Measure.Kernel.Certified (Measure.Space.product middle source) target) (input : α) :
    (bindKernel first second).kernel input =
      (first.kernel input).bind (second.kernel.precomp (fun value => (value, input))
        (Measure.Space.pair_measurable (Measure.MeasurableMap.identity middle)
          (Measure.Kernel.vertical_map_measurable input))) := by
  show ((first.kernel.attached first.sfinite).comp second.kernel) input = _
  rw [Measure.Kernel.comp_apply, Measure.Kernel.attached_apply, Measure.Measure.bind_map]

/-- A case split on decomposed kernels: a measurable selection, then the
branch it selects. -/
@[trust_claim] noncomputable def casesKernel {α β γ δ : Type} {source : Measure.Space α}
    {left : Measure.Space β} {right : Measure.Space γ} {target : Measure.Space δ}
    (first : Measure.Kernel.Certified left target) (second : Measure.Kernel.Certified right target)
    (select : α → β ⊕ γ)
    (measurable : Measure.MeasurableMap source (Measure.Space.sum left right) select) :
    Measure.Kernel.Certified source target :=
  ⟨(Measure.Kernel.copair first.kernel second.kernel).precomp select measurable,
    (Measure.Kernel.IsSFinite.copair first.sfinite second.sfinite).precomp select measurable⟩

/-- The scopes the reading of a body builds, each with first-order evidence for
its erased context: the body's own scope, and one more first-order binder. -/
@[trust_claim] inductive Built : {current : Ctx} → (scope : Scope context grade ty current) →
    Semantics.FirstOrderContext scope.erased → Type where
  | root (evidence : Semantics.FirstOrderContext context) :
      Built (Scope.root context grade ty) evidence
  | cons {current : Ctx} {scope : Scope context grade ty current}
      {evidence : Semantics.FirstOrderContext scope.erased} {bound : Ty}
      (built : Built scope evidence) (out : Semantics.FirstOrder bound) :
      Built (scope.cons bound) (Semantics.FirstOrderContext.cons out evidence)

namespace Built

variable {current : Ctx} {scope : Scope context grade ty current}
  {inner : Semantics.FirstOrderContext scope.erased}

/-- The child environment of a raw environment of the erased context, with
`slot` held at the recursive binder. -/
@[trust_claim] noncomputable def encode (slot : (space (.thunk grade ty)).Carrier) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → Built scope inner →
      QuasiBorel.Hom (QuasiBorel.Space.ofMeasurable Measure.Real.borel inner.space)
        (environment current)
  | _, _, _, .root evidence =>
      QuasiBorel.Space.pair (QuasiBorel.Hom.constant _ _ slot) (ofAtomicEnvironmentHom evidence)
  | _, _, _, .cons built out =>
      QuasiBorel.Hom.comp (QuasiBorel.Space.productMap (ofAtomic out) (built.encode slot))
        (QuasiBorel.Space.productOfMeasurable Measure.Real.borel out.space _)

/-- The raw environment of the recursion's own context inside a raw
environment of the erased context: every binder the body added is dropped. -/
@[trust_claim] def captureRaw : {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → Built scope inner →
      Env Semantics.base scope.erased → Env Semantics.base context
  | _, _, _, .root _ => fun raw => raw
  | _, _, _, .cons built _ => fun raw => built.captureRaw raw.2

@[trust_claim] theorem captureRaw_measurable (evidence : Semantics.FirstOrderContext context) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → (built : Built scope inner) →
      Measure.MeasurableMap inner.space evidence.space built.captureRaw
  | _, _, _, .root _ => Measure.MeasurableMap.identity _
  | _, _, _, .cons built _ =>
      Measure.MeasurableMap.comp (captureRaw_measurable evidence built)
        (Measure.Space.second_measurable _ _)

/-- A built scope captures its encoding at the root encoding of the raw
capture: the held law is the only law at the binder. -/
@[trust_claim] theorem capture_encode (slot : (space (.thunk grade ty)).Carrier)
    (evidence : Semantics.FirstOrderContext context) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → (built : Built scope inner) →
    (raw : Env Semantics.base scope.erased) →
      scope.capture (built.encode slot raw) = (root evidence).encode slot (built.captureRaw raw)
  | _, _, _, .root _, _ => rfl
  | _, _, _, .cons built _, raw => capture_encode slot evidence built raw.2

/-- A built scope's kernel view at a first-order result. -/
@[trust_claim] noncomputable def view (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {result : Ty} (out : Semantics.FirstOrder result) :
    QuasiBorel.SFinite.KernelView (environment current) (space result) inner.space out.space where
  standard := context_standardBorel inner
  encode := built.encode slot
  read := toAtomic out
  read_measurable := toAtomic_measurable out

/-- The root view: every reading represents its approximant through it. -/
@[reducible, trust_claim] noncomputable def rootView
    (evidence : Semantics.FirstOrderContext context) (slot : (space (.thunk grade ty)).Carrier)
    (o : Semantics.FirstOrder ty) :
    QuasiBorel.SFinite.KernelView (Outer context grade ty) (space ty) evidence.space o.space :=
  (root evidence).view slot o

@[trust_claim] theorem view_apply (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {result : Ty} (out : Semantics.FirstOrder result)
    (family : QuasiBorel.SFinite.FamilyHom (environment current) (space result))
    (raw : Env Semantics.base scope.erased) :
    (built.view slot out).apply family raw =
      (family (built.encode slot raw)).val.map (toAtomic out) (toAtomic_measurable out) :=
  rfl

/-- A first-order value read at the encoding is measurable in the raw
environment. -/
@[trust_claim] theorem value_measurable (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {result : Ty} (out : Semantics.FirstOrder result)
    (value : QuasiBorel.Hom (environment current) (space result)) :
    Measure.MeasurableMap inner.space out.space
      (fun raw => toAtomic out (value (built.encode slot raw))) :=
  Measure.MeasurableMap.comp (toAtomic_measurable out)
    (Measure.MeasurableMap.comp value.toMeasurable (built.view slot out).encode_measurable)

/-- Where a case split sends a raw environment: the branch its scrutinee
selects, with the selected value bound before the environment. -/
@[trust_claim] noncomputable def select (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {left right : Ty} (sumOut : Semantics.FirstOrder (.sum left right))
    (scrutinee : QuasiBorel.Hom (environment current) (space (.sum left right)))
    (raw : Env Semantics.base scope.erased) :
    (left.denote Semantics.base × Env Semantics.base scope.erased) ⊕
      (right.denote Semantics.base × Env Semantics.base scope.erased) :=
  Sum.elim (fun value => Sum.inl (value, raw)) (fun value => Sum.inr (value, raw))
    (toAtomic sumOut (scrutinee (built.encode slot raw)))

@[trust_claim] theorem select_measurable (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {left right : Ty} (sumOut : Semantics.FirstOrder (.sum left right))
    (scrutinee : QuasiBorel.Hom (environment current) (space (.sum left right))) :
    Measure.MeasurableMap inner.space
      (Measure.Space.sum (Semantics.FirstOrderContext.cons sumOut.sum_left inner).space
        (Semantics.FirstOrderContext.cons sumOut.sum_right inner).space)
      (built.select slot sumOut scrutinee) :=
  Measure.MeasurableMap.comp
    (Measure.Space.distribute_sum_measurable sumOut.sum_left.space sumOut.sum_right.space
      inner.space)
    (Measure.Space.pair_measurable (built.value_measurable slot sumOut scrutinee)
      (Measure.MeasurableMap.identity _))

/-- The innermost binder of a built scope encodes as the first-order value the
raw environment holds there. -/
@[trust_claim] theorem encode_head (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {bound : Ty} (out : Semantics.FirstOrder bound)
    (interpretable : Interpretable (Phrase.var (Var.head : Var (bound :: current) bound)))
    (value : bound.denote Semantics.base) (raw : Env Semantics.base scope.erased) :
    interpret (Phrase.var Var.head) interpretable ((built.cons out).encode slot (value, raw)) =
      ofAtomic out value :=
  rfl

/-- A case split on the innermost binder selects the branch of the value the
raw environment holds there. -/
@[trust_claim] theorem select_head (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {left right : Ty} (sumOut : Semantics.FirstOrder (.sum left right))
    (interpretable : Interpretable
      (Phrase.var (Var.head : Var (.sum left right :: current) (.sum left right))))
    (value : (Ty.sum left right).denote Semantics.base) (raw : Env Semantics.base scope.erased) :
    (built.cons sumOut).select slot sumOut (interpret (Phrase.var Var.head) interpretable)
        (value, raw) =
      Sum.elim (fun chosen => Sum.inl (chosen, (value, raw)))
        (fun chosen => Sum.inr (chosen, (value, raw))) value := by
  unfold select
  rw [encode_head slot built sumOut interpretable value raw, toAtomic_ofAtomic]

/-- Bind reads as its kernel bind: the source's view, attached to the input,
then the body's view under one more binder. -/
@[trust_claim] theorem view_bind (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {first result : Ty} {firstOut : Semantics.FirstOrder first}
    (out : Semantics.FirstOrder result) (source : Map context grade ty current first)
    (body : Map context grade ty (first :: current) result)
    (family : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (sourceKernel : Measure.Kernel.Certified inner.space firstOut.space)
    (bodyKernel : Measure.Kernel.Certified
      (Semantics.FirstOrderContext.cons firstOut inner).space out.space)
    (sourceEqual : sourceKernel.kernel = (built.view slot firstOut).apply (source.operator family))
    (bodyEqual : bodyKernel.kernel =
      ((built.cons firstOut).view slot out).apply (body.operator family)) :
    (built.view slot out).apply ((Recur.bind source body).operator family) =
      (bindKernel sourceKernel bodyKernel).kernel := by
  apply Measure.Kernel.ext_measurable
  intro raw set measurable
  rw [view_apply]
  refine (Measure.Measure.map_apply _ _ _ measurable).trans ?_
  rw [bind_operator, QuasiBorel.SFinite.bind_val]
  refine (Measure.Measure.bind_apply _ _ (@toAtomic_measurable _ out _ measurable)).trans ?_
  rw [bindKernel_apply]
  refine Eq.trans ?_ (Measure.Measure.bind_apply _ _ measurable).symm
  rw [sourceEqual, view_apply]
  refine Eq.trans ?_ (Measure.lintegral_map _ _ _
    ((bodyKernel.kernel.precomp _ _).measurable measurable)).symm
  rw [bodyEqual]
  congr 1
  funext value
  refine Eq.trans ?_ (Measure.Measure.map_apply
    ((body.operator family) ((built.cons firstOut).encode slot (toAtomic firstOut value, raw))).val
    (toAtomic out) (toAtomic_measurable out) measurable).symm
  exact congrArg (fun point => ((body.operator family) point).val
      (Measure.Set.preimage (toAtomic out) set))
    (congrArg (fun head => (head, built.encode slot raw)) (ofAtomic_toAtomic firstOut value).symm)

/-- A case split reads as its kernel case split: the branch views at the value
its scrutinee selects. -/
@[trust_claim] theorem view_cases (slot : (space (.thunk grade ty)).Carrier)
    (built : Built scope inner) {left right result : Ty}
    (sumOut : Semantics.FirstOrder (.sum left right)) (out : Semantics.FirstOrder result)
    (scrutinee : QuasiBorel.Hom (environment current) (space (.sum left right)))
    (first : Map context grade ty (left :: current) result)
    (second : Map context grade ty (right :: current) result)
    (family : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (firstKernel : Measure.Kernel.Certified
      (Semantics.FirstOrderContext.cons sumOut.sum_left inner).space out.space)
    (secondKernel : Measure.Kernel.Certified
      (Semantics.FirstOrderContext.cons sumOut.sum_right inner).space out.space)
    (firstEqual : firstKernel.kernel =
      ((built.cons sumOut.sum_left).view slot out).apply (first.operator family))
    (secondEqual : secondKernel.kernel =
      ((built.cons sumOut.sum_right).view slot out).apply (second.operator family)) :
    (built.view slot out).apply ((Recur.cases scrutinee first second).operator family) =
      (casesKernel firstKernel secondKernel (built.select slot sumOut scrutinee)
        (built.select_measurable slot sumOut scrutinee)).kernel := by
  apply Measure.Kernel.ext
  intro raw
  rw [view_apply, cases_operator]
  show _ = Measure.Kernel.copair firstKernel.kernel secondKernel.kernel
    (Sum.elim (fun value => Sum.inl (value, raw)) (fun value => Sum.inr (value, raw))
      (toAtomic sumOut (scrutinee (built.encode slot raw))))
  rw [firstEqual, secondEqual]
  cases scrutinee (built.encode slot raw) with
  | inl value =>
      exact congrArg (fun point => ((first.operator family) point).val.map (toAtomic out)
          (toAtomic_measurable out))
        (congrArg (fun head => (head, built.encode slot raw))
          (ofAtomic_toAtomic sumOut.sum_left value).symm)
  | inr value =>
      exact congrArg (fun point => ((second.operator family) point).val.map (toAtomic out)
          (toAtomic_measurable out))
        (congrArg (fun head => (head, built.encode slot raw))
          (ofAtomic_toAtomic sumOut.sum_right value).symm)

end Built

/-- Forcing the recursive binder names it. -/
@[trust_claim] theorem Scope.omits_again {current : Ctx} (scope : Scope context grade ty current) :
    scope.omits (Phrase.force (.var scope.again)) = false := by
  show (Phrase.force <$> (Phrase.var <$> scope.drop scope.again)).isSome = false
  rw [scope.dropAgain]
  rfl

/-- A bind whose body names the recursive binder names it. -/
@[trust_claim] theorem Scope.omits_bind {current : Ctx} (scope : Scope context grade ty current)
    {first result : Ty} {left right : Grade} (source : Phrase current (.code left first))
    (body : Phrase (first :: current) (.code right result))
    (named : (scope.cons first).omits body = false) :
    scope.omits (Phrase.bind source body) = false := by
  unfold Scope.omits at named ⊢
  show (Phrase.bind <$> Finite.renameOption source scope.drop <*>
    Finite.renameOption body (scope.cons first).drop).isSome = false
  cases bodyRenamed : Finite.renameOption body (scope.cons first).drop with
  | none => cases Finite.renameOption source scope.drop <;> rfl
  | some _ =>
      rw [bodyRenamed] at named
      cases named

/-- A phrase of the recursion's context, weakened past the binder, never names
it. -/
@[trust_claim] theorem Scope.omits_weaken {judgment : Judgment} (phrase : Phrase context judgment) :
    (Scope.root context grade ty).omits (phrase.weaken (.thunk grade ty)) = true := by
  unfold Scope.omits Phrase.weaken
  rw [Finite.renameOption_rename phrase (Renaming.weaken (.thunk grade ty))
      (Scope.root context grade ty).drop (fun {_} boundVar => some boundVar) (fun _ => rfl),
    Finite.renameOption_identity, Option.isSome_some]

/-- A kernel reading of a child of a recursive body at a built scope, following
the reading's constructors. An independent child reads its own law, a call
forces the recursive binder, and bind and case split name the binder in a
child they read. -/
@[trust_claim] inductive KernelRead (evidence : Semantics.FirstOrderContext context)
    (o : Semantics.FirstOrder ty) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → Built scope inner →
    {childGrade : Grade} → {result : Ty} → Phrase current (.code childGrade result) →
    Semantics.FirstOrder result → Type where
  | independent {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
      {childGrade : Grade} {result : Ty} {code : Phrase current (.code childGrade result)}
      (out : Semantics.FirstOrder result) (omits : scope.omits code = true)
      (interpretable : Interpretable code) :
      KernelRead evidence o built code out
  | call {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner) :
      KernelRead evidence o built (.force (.var scope.again)) o
  | bind {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
      {first result : Ty} {left right : Grade} {source : Phrase current (.code left first)}
      {body : Phrase (first :: current) (.code right result)}
      {firstOut : Semantics.FirstOrder first} {out : Semantics.FirstOrder result}
      (named : scope.omits (Phrase.bind source body) = false)
      (sourceRead : KernelRead evidence o built source firstOut)
      (bodyRead : KernelRead evidence o (built.cons firstOut) body out) :
      KernelRead evidence o built (.bind source body) out
  | cases {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
      {left right result : Ty} {childGrade : Grade}
      {scrutinee : Phrase current (.val (.sum left right))}
      {first : Phrase (left :: current) (.code childGrade result)}
      {second : Phrase (right :: current) (.code childGrade result)}
      {sumOut : Semantics.FirstOrder (.sum left right)} {out : Semantics.FirstOrder result}
      (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
      (omits : scope.omits scrutinee = true) (interpretable : Interpretable scrutinee)
      (firstRead : KernelRead evidence o (built.cons sumOut.sum_left) first out)
      (secondRead : KernelRead evidence o (built.cons sumOut.sum_right) second out) :
      KernelRead evidence o built (.sumCases scrutinee first second) out

namespace KernelRead

variable {evidence : Semantics.FirstOrderContext context} {o : Semantics.FirstOrder ty}

/-- The kernel operator of a reading, with `slot` held at the binder of every
independent child. -/
@[trust_claim] noncomputable def op (slot : (space (.thunk grade ty)).Carrier) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → {built : Built scope inner} →
    {childGrade : Grade} → {result : Ty} → {code : Phrase current (.code childGrade result)} →
    {out : Semantics.FirstOrder result} → KernelRead evidence o built code out →
      Measure.Kernel.Certified evidence.space o.space →
        Measure.Kernel.Certified inner.space out.space
  | _, _, _, _, _, _, code, out, .independent built _ _ interpretable => fun _ =>
      (built.view slot out).certified
        (QuasiBorel.Hom.comp (Laws.embed _ _) (interpret code interpretable))
  | _, _, _, _, _, _, _, _, .call built => fun approximant =>
      ⟨approximant.kernel.precomp built.captureRaw (built.captureRaw_measurable evidence),
        approximant.sfinite.precomp _ _⟩
  | _, _, _, _, _, _, _, _, .bind _ _ sourceRead bodyRead => fun approximant =>
      bindKernel (sourceRead.op slot approximant) (bodyRead.op slot approximant)
  | _, _, _, _, _, _, _, _,
      .cases (scrutinee := scrutinee) (sumOut := sumOut) built _ _ interpretable firstRead
        secondRead => fun approximant =>
      casesKernel (firstRead.op slot approximant) (secondRead.op slot approximant)
        (built.select slot sumOut (interpret scrutinee interpretable))
        (built.select_measurable slot sumOut (interpret scrutinee interpretable))

variable (slot : (space (.thunk grade ty)).Carrier) {current : Ctx}
  {scope : Scope context grade ty current} {inner : Semantics.FirstOrderContext scope.erased}

@[trust_claim] theorem op_independent_apply (built : Built scope inner) {childGrade : Grade}
    {result : Ty} {code : Phrase current (.code childGrade result)}
    (out : Semantics.FirstOrder result) (omits : scope.omits code = true)
    (interpretable : Interpretable code)
    (approximant : Measure.Kernel.Certified evidence.space o.space)
    (raw : Env Semantics.base scope.erased) :
    ((KernelRead.independent (evidence := evidence) (o := o) built out omits interpretable).op
        slot approximant).kernel raw =
      (Laws.embed childGrade (space result)
        (interpret code interpretable (built.encode slot raw))).val.map
          (toAtomic out) (toAtomic_measurable out) :=
  rfl

@[trust_claim] theorem op_call_apply (built : Built scope inner)
    (approximant : Measure.Kernel.Certified evidence.space o.space)
    (raw : Env Semantics.base scope.erased) :
    ((KernelRead.call (evidence := evidence) (o := o) built).op slot approximant).kernel raw =
      approximant.kernel (built.captureRaw raw) :=
  rfl

@[trust_claim] theorem op_bind (built : Built scope inner) {first result : Ty}
    {left right : Grade} {source : Phrase current (.code left first)}
    {body : Phrase (first :: current) (.code right result)}
    {firstOut : Semantics.FirstOrder first} {out : Semantics.FirstOrder result}
    (named : scope.omits (Phrase.bind source body) = false)
    (sourceRead : KernelRead evidence o built source firstOut)
    (bodyRead : KernelRead evidence o (built.cons firstOut) body out)
    (approximant : Measure.Kernel.Certified evidence.space o.space) :
    (KernelRead.bind built named sourceRead bodyRead).op slot approximant =
      bindKernel (sourceRead.op slot approximant) (bodyRead.op slot approximant) :=
  rfl

@[trust_claim] theorem op_cases_apply (built : Built scope inner) {left right result : Ty}
    {childGrade : Grade} {scrutinee : Phrase current (.val (.sum left right))}
    {first : Phrase (left :: current) (.code childGrade result)}
    {second : Phrase (right :: current) (.code childGrade result)}
    {sumOut : Semantics.FirstOrder (.sum left right)} {out : Semantics.FirstOrder result}
    (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
    (omits : scope.omits scrutinee = true) (interpretable : Interpretable scrutinee)
    (firstRead : KernelRead evidence o (built.cons sumOut.sum_left) first out)
    (secondRead : KernelRead evidence o (built.cons sumOut.sum_right) second out)
    (approximant : Measure.Kernel.Certified evidence.space o.space)
    (raw : Env Semantics.base scope.erased) :
    ((KernelRead.cases (sumOut := sumOut) built named omits interpretable firstRead
        secondRead).op slot approximant).kernel raw =
      Measure.Kernel.copair (firstRead.op slot approximant).kernel
        (secondRead.op slot approximant).kernel
        (built.select slot sumOut (interpret scrutinee interpretable) raw) :=
  rfl

/-- An independent child reads its own meaning. -/
@[trust_claim] theorem reading_independent {childGrade : Grade} {result : Ty}
    {code : Phrase current (.code childGrade result)}
    (omits : scope.omits code = true) (interpretable : Interpretable code) :
    (read scope code).Dom := by
  unfold read child
  rw [if_pos omits]
  exact interpretable

/-- Forcing the recursive binder reads the approximant. -/
@[trust_claim] theorem reading_call (scope : Scope context grade ty current) :
    (read scope (Phrase.force (.var scope.again))).Dom := by
  unfold read child
  rw [if_neg (by simp [scope.omits_again])]
  exact rfl

/-- A bind that names the binder reads where its source and body do. -/
@[trust_claim] theorem reading_bind {first result : Ty} {left right : Grade}
    {source : Phrase current (.code left first)}
    {body : Phrase (first :: current) (.code right result)}
    (named : scope.omits (Phrase.bind source body) = false)
    (sourceReading : (read scope source).Dom) (bodyReading : (read (scope.cons first) body).Dom) :
    (read scope (Phrase.bind source body)).Dom := by
  unfold read child
  rw [if_neg (by simp [named])]
  exact ⟨sourceReading, bodyReading⟩

/-- A case split that names the binder reads where both branches do. -/
@[trust_claim] theorem reading_cases {left right result : Ty} {childGrade : Grade}
    {scrutinee : Phrase current (.val (.sum left right))}
    {first : Phrase (left :: current) (.code childGrade result)}
    {second : Phrase (right :: current) (.code childGrade result)}
    (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
    (omits : scope.omits scrutinee = true) (interpretable : Interpretable scrutinee)
    (firstReading : (read (scope.cons left) first).Dom)
    (secondReading : (read (scope.cons right) second).Dom) :
    (read scope (Phrase.sumCases scrutinee first second)).Dom := by
  unfold read child
  rw [if_neg (by simp [named])]
  exact ⟨omits, interpretable, firstReading, secondReading⟩

@[trust_claim] theorem represents_independent (built : Built scope inner) {childGrade : Grade}
    {result : Ty}
    {code : Phrase current (.code childGrade result)} (out : Semantics.FirstOrder result)
    (omits : scope.omits code = true) (interpretable : Interpretable code) :
    ∃ reading : (read scope code).Dom,
      QuasiBorel.SFinite.Represents (Built.rootView evidence slot o) (built.view slot out)
        ((read scope code).get reading)
        ((KernelRead.independent (evidence := evidence) (o := o) built out omits
          interpretable).op slot) := by
  have reading := reading_independent omits interpretable
  obtain ⟨own, ownEqual⟩ := child_omitted scope code _ _ omits reading
  refine ⟨reading, ⟨fun _ _ _ => Measure.Kernel.le_refl _, fun family => ?_⟩⟩
  rw [ownEqual]
  rfl

@[trust_claim] theorem represents_call (built : Built scope inner) :
    ∃ reading : (read scope (Phrase.force (.var scope.again))).Dom,
      QuasiBorel.SFinite.Represents (Built.rootView evidence slot o) (built.view slot o)
        ((read scope (Phrase.force (.var scope.again))).get reading)
        ((KernelRead.call (evidence := evidence) (o := o) built).op slot) := by
  have reading := reading_call scope
  obtain ⟨opened, openedEqual⟩ := child_opened scope _ _ _ scope.omits_again reading
  refine ⟨reading, ⟨fun _ _ below raw set measurable => below _ set measurable,
    fun family => ?_⟩⟩
  rw [openedEqual]
  apply Measure.Kernel.ext
  intro raw
  exact congrArg (fun law : QuasiBorel.SFinite.Law (space ty) =>
      law.val.map (toAtomic o) (toAtomic_measurable o))
    (congrArg family (Built.capture_encode slot evidence built raw))

@[trust_claim] theorem represents_bind (built : Built scope inner) {first result : Ty}
    {left right : Grade}
    {source : Phrase current (.code left first)}
    {body : Phrase (first :: current) (.code right result)}
    {firstOut : Semantics.FirstOrder first} {out : Semantics.FirstOrder result}
    (named : scope.omits (Phrase.bind source body) = false)
    (sourceRead : KernelRead evidence o built source firstOut)
    (bodyRead : KernelRead evidence o (built.cons firstOut) body out)
    (sourceReading : (read scope source).Dom)
    (sourceRep : QuasiBorel.SFinite.Represents (Built.rootView evidence slot o)
      (built.view slot firstOut)
      ((read scope source).get sourceReading) (sourceRead.op slot))
    (bodyReading : (read (scope.cons first) body).Dom)
    (bodyRep : QuasiBorel.SFinite.Represents (Built.rootView evidence slot o)
      ((built.cons firstOut).view slot out)
      ((read (scope.cons first) body).get bodyReading) (bodyRead.op slot)) :
    ∃ reading : (read scope (Phrase.bind source body)).Dom,
      QuasiBorel.SFinite.Represents (Built.rootView evidence slot o) (built.view slot out)
        ((read scope (Phrase.bind source body)).get reading)
        ((KernelRead.bind built named sourceRead bodyRead).op slot) := by
  have reading := reading_bind named sourceReading bodyReading
  obtain ⟨opened, openedEqual⟩ := child_opened scope _ _ _ named reading
  refine ⟨reading, ⟨fun approximant other below => ?_, fun family => ?_⟩⟩
  · exact Measure.Kernel.le_trans
      (Measure.Kernel.comp_le_comp_left (Measure.Kernel.attached_le_attached _ _
        (sourceRep.monotone approximant other below)) _)
      (Measure.Kernel.comp_le_comp_right _ (bodyRep.monotone approximant other below))
  · rw [openedEqual]
    exact Built.view_bind slot built out _ _ family _ _ (sourceRep.commutes family).symm
      (bodyRep.commutes family).symm

@[trust_claim] theorem represents_cases (built : Built scope inner) {left right result : Ty}
    {childGrade : Grade}
    {scrutinee : Phrase current (.val (.sum left right))}
    {first : Phrase (left :: current) (.code childGrade result)}
    {second : Phrase (right :: current) (.code childGrade result)}
    {sumOut : Semantics.FirstOrder (.sum left right)} {out : Semantics.FirstOrder result}
    (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
    (omits : scope.omits scrutinee = true) (interpretable : Interpretable scrutinee)
    (firstRead : KernelRead evidence o (built.cons sumOut.sum_left) first out)
    (secondRead : KernelRead evidence o (built.cons sumOut.sum_right) second out)
    (firstReading : (read (scope.cons left) first).Dom)
    (firstRep : QuasiBorel.SFinite.Represents (Built.rootView evidence slot o)
      ((built.cons sumOut.sum_left).view slot out)
      ((read (scope.cons left) first).get firstReading) (firstRead.op slot))
    (secondReading : (read (scope.cons right) second).Dom)
    (secondRep : QuasiBorel.SFinite.Represents (Built.rootView evidence slot o)
      ((built.cons sumOut.sum_right).view slot out)
      ((read (scope.cons right) second).get secondReading) (secondRead.op slot)) :
    ∃ reading : (read scope (Phrase.sumCases scrutinee first second)).Dom,
      QuasiBorel.SFinite.Represents (Built.rootView evidence slot o) (built.view slot out)
        ((read scope (Phrase.sumCases scrutinee first second)).get reading)
        ((KernelRead.cases (sumOut := sumOut) built named omits interpretable firstRead
          secondRead).op slot) := by
  have reading := reading_cases named omits interpretable firstReading secondReading
  obtain ⟨opened, openedEqual⟩ := child_opened scope _ _ _ named reading
  refine ⟨reading, ⟨fun approximant other below raw set measurable => ?_, fun family => ?_⟩⟩
  · have pointwise : ∀ selected, Real.ENNReal.le
        (Measure.Kernel.copair (firstRead.op slot approximant).kernel
          (secondRead.op slot approximant).kernel selected set)
        (Measure.Kernel.copair (firstRead.op slot other).kernel
          (secondRead.op slot other).kernel selected set) := by
      intro selected
      cases selected with
      | inl pair => exact firstRep.monotone approximant other below pair set measurable
      | inr pair => exact secondRep.monotone approximant other below pair set measurable
    rw [op_cases_apply, op_cases_apply]
    exact pointwise (built.select slot sumOut (interpret scrutinee interpretable) raw)
  · rw [openedEqual]
    exact Built.view_cases slot built sumOut out _ _ _ family _ _ (firstRep.commutes family).symm
      (secondRep.commutes family).symm

/-- A kernel reading reads its code at its scope, and its operator represents
that reading under the root view and the scope's view. -/
@[trust_claim] theorem represents {built : Built scope inner} {childGrade : Grade} {result : Ty}
    {code : Phrase current (.code childGrade result)} {out : Semantics.FirstOrder result}
    (kernelRead : KernelRead evidence o built code out) :
    ∃ reading : (read scope code).Dom,
      QuasiBorel.SFinite.Represents (Built.rootView evidence slot o) (built.view slot out)
        ((read scope code).get reading)
        (kernelRead.op slot) := by
  induction kernelRead with
  | independent built out omits interpretable =>
      exact represents_independent slot built out omits interpretable
  | call built => exact represents_call slot built
  | bind built named sourceRead bodyRead sourceIH bodyIH =>
      obtain ⟨sourceReading, sourceRep⟩ := sourceIH
      obtain ⟨bodyReading, bodyRep⟩ := bodyIH
      exact represents_bind slot built named sourceRead bodyRead sourceReading sourceRep
        bodyReading bodyRep
  | cases built named omits interpretable firstRead secondRead firstIH secondIH =>
      obtain ⟨firstReading, firstRep⟩ := firstIH
      obtain ⟨secondReading, secondRep⟩ := secondIH
      exact represents_cases slot built named omits interpretable firstRead secondRead
        firstReading firstRep secondReading secondRep

/-- A kernel reading's code has a reading at its scope, with no law held at the
binder. -/
@[trust_claim] theorem reading {built : Built scope inner} {childGrade : Grade} {result : Ty}
    {code : Phrase current (.code childGrade result)} {out : Semantics.FirstOrder result}
    (kernelRead : KernelRead evidence o built code out) : (read scope code).Dom := by
  induction kernelRead with
  | independent _ _ omits interpretable => exact reading_independent omits interpretable
  | call _ => exact reading_call _
  | bind _ named _ _ sourceIH bodyIH => exact reading_bind named sourceIH bodyIH
  | cases _ named omits interpretable _ _ firstIH secondIH =>
      exact reading_cases named omits interpretable firstIH secondIH

end KernelRead

/-! ### The recognizer and its domain -/

namespace Built

variable {current : Ctx} {scope : Scope context grade ty current}
  {inner : Semantics.FirstOrderContext scope.erased}

/-- Each variable of the erased context reads, at the encoding, the value the
raw environment holds there. -/
@[trust_claim] theorem lookup_encode (slot : (space (.thunk grade ty)).Carrier) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → (built : Built scope inner) →
    (raw : Env Semantics.base scope.erased) → {value : Ty} → (boundVar : Var scope.erased value) →
      lookup (scope.insert boundVar) (built.encode slot raw) =
        lookup boundVar (ofAtomicEnvironmentHom inner raw)
  | _, _, _, .root _, _, _, _ => rfl
  | _, _, _, .cons _ _, _, _, .head => rfl
  | _, _, _, .cons built _, raw, _, .tail boundVar => lookup_encode slot built raw.2 boundVar

/-- A child that never names the recursive binder reads, at the encoding, as
the child with the binder dropped reads at the raw environment, at every held
law and every raw environment. -/
@[trust_claim] theorem dropped_interpret_at (built : Built scope inner) {judgment : Judgment}
    {code : Phrase current judgment} {dropped : Phrase scope.erased judgment}
    (found : Finite.renameOption code scope.drop = some dropped)
    (droppedMeaning : Interpretable dropped) (originalMeaning : Interpretable code)
    (slot : (space (.thunk grade ty)).Carrier) (raw : Env Semantics.base scope.erased) :
    interpret code originalMeaning (built.encode slot raw) =
      interpret dropped droppedMeaning (ofAtomicEnvironmentHom inner raw) := by
  have renamed := Finite.rename_of_renameOption code scope.drop scope.insert scope.insertDrop found
  subst renamed
  exact interpret_rename_at dropped droppedMeaning scope.insert originalMeaning _ _
    (lookup_encode slot built raw)

end Built

/-- The syntax of a kernel reading: a child the binder can be dropped from, a
call, a bind, or a case split on a scrutinee the binder can be dropped from. A
shape holds the dropped children but not their meanings. -/
@[trust_claim] inductive Shape (evidence : Semantics.FirstOrderContext context)
    (o : Semantics.FirstOrder ty) :
    {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → Built scope inner →
    {childGrade : Grade} → {result : Ty} → Phrase current (.code childGrade result) →
    Semantics.FirstOrder result → Type where
  | independent {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
      {childGrade : Grade} {result : Ty} {code : Phrase current (.code childGrade result)}
      (out : Semantics.FirstOrder result) {dropped : Phrase scope.erased (.code childGrade result)}
      (found : Finite.renameOption code scope.drop = some dropped) :
      Shape evidence o built code out
  | call {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner) :
      Shape evidence o built (.force (.var scope.again)) o
  | bind {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
      {first result : Ty} {left right : Grade} {source : Phrase current (.code left first)}
      {body : Phrase (first :: current) (.code right result)}
      {firstOut : Semantics.FirstOrder first} {out : Semantics.FirstOrder result}
      (named : scope.omits (Phrase.bind source body) = false)
      (sourceShape : Shape evidence o built source firstOut)
      (bodyShape : Shape evidence o (built.cons firstOut) body out) :
      Shape evidence o built (.bind source body) out
  | cases {current : Ctx} {scope : Scope context grade ty current}
      {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
      {left right result : Ty} {childGrade : Grade}
      {scrutinee : Phrase current (.val (.sum left right))}
      {first : Phrase (left :: current) (.code childGrade result)}
      {second : Phrase (right :: current) (.code childGrade result)}
      {sumOut : Semantics.FirstOrder (.sum left right)} {out : Semantics.FirstOrder result}
      (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
      {erased : Phrase scope.erased (.val (.sum left right))}
      (found : Finite.renameOption scrutinee scope.drop = some erased) (pure : Pure erased)
      (firstShape : Shape evidence o (built.cons sumOut.sum_left) first out)
      (secondShape : Shape evidence o (built.cons sumOut.sum_right) second out) :
      Shape evidence o built (.sumCases scrutinee first second) out

namespace Shape

variable {evidence : Semantics.FirstOrderContext context} {o : Semantics.FirstOrder ty}

/-- The semantic obligations of a shape: every dropped child is interpretable
at every environment. A dropped scrutinee is pure, so it needs none. -/
@[trust_claim] def Domain : {current : Ctx} → {scope : Scope context grade ty current} →
    {inner : Semantics.FirstOrderContext scope.erased} → {built : Built scope inner} →
    {childGrade : Grade} → {result : Ty} → {code : Phrase current (.code childGrade result)} →
    {out : Semantics.FirstOrder result} → Shape evidence o built code out → Prop
  | _, _, _, _, _, _, _, _, .independent (dropped := dropped) _ _ _ => Interpretable dropped
  | _, _, _, _, _, _, _, _, .call _ => True
  | _, _, _, _, _, _, _, _, .bind _ _ sourceShape bodyShape => sourceShape.Domain ∧ bodyShape.Domain
  | _, _, _, _, _, _, _, _, .cases _ _ _ _ firstShape secondShape =>
      firstShape.Domain ∧ secondShape.Domain

/-- The kernel reading of a shape whose domain holds. Each dropped child's
meaning is renamed back into the child's context. -/
@[trust_claim] noncomputable def reconstruct : {current : Ctx} →
    {scope : Scope context grade ty current} → {inner : Semantics.FirstOrderContext scope.erased} →
    {built : Built scope inner} → {childGrade : Grade} → {result : Ty} →
    {code : Phrase current (.code childGrade result)} → {out : Semantics.FirstOrder result} →
    (shape : Shape evidence o built code out) → shape.Domain → KernelRead evidence o built code out
  | _, scope, _, _, _, _, code, _, .independent (dropped := dropped) built out found, domain =>
      .independent built out (congrArg Option.isSome found)
        (Finite.rename_of_renameOption code scope.drop scope.insert scope.insertDrop found ▸
          Interpretable.rename (phrase := dropped) domain scope.insert)
  | _, _, _, _, _, _, _, _, .call built, _ => .call built
  | _, _, _, _, _, _, _, _, .bind built named sourceShape bodyShape, domain =>
      .bind built named (sourceShape.reconstruct (And.left domain))
        (bodyShape.reconstruct (And.right domain))
  | _, scope, _, _, _, _, _, _,
      .cases (scrutinee := scrutinee) (sumOut := sumOut) built named found pure firstShape
        secondShape, domain =>
      .cases (sumOut := sumOut) built named (congrArg Option.isSome found)
        (Finite.rename_of_renameOption scrutinee scope.drop scope.insert scope.insertDrop found ▸
          (Interpretable.of_pure pure).rename scope.insert)
        (firstShape.reconstruct (And.left domain)) (secondShape.reconstruct (And.right domain))

end Shape

section Recognize

variable (evidence : Semantics.FirstOrderContext context) (o : Semantics.FirstOrder ty)

/-- A child the binder can be dropped from is independent. Any other child
takes the shape its constructor gives. -/
@[trust_claim] def childShape? {current : Ctx} {scope : Scope context grade ty current}
    {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
    {childGrade : Grade} {result : Ty} (out : Semantics.FirstOrder result)
    (code : Phrase current (.code childGrade result))
    (opened : Option (Shape evidence o built code out)) : Option (Shape evidence o built code out) :=
  match found : Finite.renameOption code scope.drop with
  | some _ => some (.independent built out found)
  | none => opened

/-- A force is a call when it forces the recursive binder at the recursion's
grade and type. -/
@[trust_claim] def callShape? {current : Ctx} {scope : Scope context grade ty current}
    {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner) :
    {callGrade : Grade} → {callTy : Ty} → (out : Semantics.FirstOrder callTy) →
      (value : Phrase current (.val (.thunk callGrade callTy))) →
        Option (Shape evidence o built (.force value) out)
  | callGrade, callTy, _, .var boundVar =>
      if sameGrade : callGrade = grade then
        if sameTy : callTy = ty then by
          subst sameGrade sameTy
          exact if same : boundVar = scope.again then by subst same; exact some (.call built)
            else none
        else none
      else none
  | _, _, _, _ => none

/-- What the recognizer returns at a phrase: a shape at code, nothing at
values and argument tuples. -/
def RecognizeMotive (current : Ctx) : (judgment : Judgment) → Phrase current judgment → Type
  | .code _ result, code => {scope : Scope context grade ty current} →
      {inner : Semantics.FirstOrderContext scope.erased} → (built : Built scope inner) →
      (out : Semantics.FirstOrder result) → Option (Shape evidence o built code out)
  | .val _, _ => PUnit
  | .args _, _ => PUnit

/-- The open constructors a shape reads: a force, a bind whose intermediate
type is first order, and a case split whose scrutinee drops the binder and is
pure. Every child goes through `childShape?`. -/
noncomputable def recognizeOpen {current : Ctx} {judgment : Judgment}
    (phrase : Phrase current judgment) :
    RecognizeMotive (grade := grade) evidence o current judgment phrase := by
  induction phrase
  case force value _ =>
    intro _ _ built out
    exact callShape? evidence o built out value
  case bind source body sourceIH bodyIH =>
    intro scope _ built out
    exact match Semantics.firstOrder? _ with
      | none => none
      | some firstOut =>
          if named : scope.omits (Phrase.bind source body) = false then
            (childShape? evidence o built firstOut.down source
              (sourceIH built firstOut.down)).bind fun sourceShape =>
            (childShape? evidence o (built.cons firstOut.down) out body
              (bodyIH (built.cons firstOut.down) out)).map fun bodyShape =>
            .bind built named sourceShape bodyShape
          else none
  case sumCases scrutinee first second _ firstIH secondIH =>
    intro scope _ built out
    exact match Semantics.firstOrder? (.sum _ _) with
      | none => none
      | some sumOut =>
          if named : scope.omits (Phrase.sumCases scrutinee first second) = false then
            match found : Finite.renameOption scrutinee scope.drop with
            | some erased =>
                if pure : Pure erased then
                  (childShape? evidence o (built.cons sumOut.down.sum_left) out first
                    (firstIH (built.cons sumOut.down.sum_left) out)).bind fun firstShape =>
                  (childShape? evidence o (built.cons sumOut.down.sum_right) out second
                    (secondIH (built.cons sumOut.down.sum_right) out)).map fun secondShape =>
                  .cases (sumOut := sumOut.down) built named found pure firstShape secondShape
                else none
            | none => none
          else none
  all_goals first
    | exact ⟨⟩
    | exact fun _ _ => none

/-- The recognizer: the shape of a child of a recursive body, if the kernel
reading follows it. A shape is structural evidence. Its domain still has to be
proved. -/
noncomputable def recognize? {current : Ctx} {scope : Scope context grade ty current}
    {inner : Semantics.FirstOrderContext scope.erased} (built : Built scope inner)
    {childGrade : Grade} {result : Ty} (out : Semantics.FirstOrder result)
    (code : Phrase current (.code childGrade result)) : Option (Shape evidence o built code out) :=
  childShape? evidence o built out code (recognizeOpen evidence o code built out)

end Recognize

/-! ### The body's least law at the root -/

variable {evidence : Semantics.FirstOrderContext context} {o : Semantics.FirstOrder ty}
  {body : Phrase (.thunk grade ty :: context) (.code grade ty)}

/-- The least law of a body's reading, read through the root view with `slot`
held at the binder. It needs no interpretation of the recursion and exists at
either grade. -/
@[trust_claim] noncomputable def bodyLeastKernel
    (kernelRead : KernelRead evidence o (Built.root (grade := grade) (ty := ty) evidence) body o)
    (slot : (space (.thunk grade ty)).Carrier) : Measure.Kernel.Certified evidence.space o.space :=
  ((Built.root evidence).view slot o).certified
    (QuasiBorel.SFinite.least ((bodyReading body).get
      ((kernelRead.represents slot).elim fun reading _ => reading)))

/-- The body's least kernel does not read the held law. -/
@[trust_claim] theorem bodyLeastKernel_slot
    (kernelRead : KernelRead evidence o (Built.root (grade := grade) (ty := ty) evidence) body o)
    (slot other : (space (.thunk grade ty)).Carrier) :
    (bodyLeastKernel kernelRead slot).kernel = (bodyLeastKernel kernelRead other).kernel := by
  apply Measure.Kernel.ext
  intro raw
  exact congrArg (fun law : QuasiBorel.SFinite.Law (space ty) =>
      law.val.map (toAtomic o) (toAtomic_measurable o))
    (least_slot _ slot other (ofAtomicEnvironmentHom evidence raw))

/-- One more step of a represented operator's fuel lies above the fuel. -/
@[trust_claim] theorem fuel_le_succ
    (kernelRead : KernelRead evidence o (Built.root (grade := grade) (ty := ty) evidence) body o)
    (slot : (space (.thunk grade ty)).Carrier) :
    (count : Nat) → Measure.Kernel.le (Measure.Kernel.Certified.fuel (kernelRead.op slot) count).kernel
      (Measure.Kernel.Certified.fuel (kernelRead.op slot) (count + 1)).kernel
  | 0 => Measure.Kernel.zero_le _
  | count + 1 => by
      obtain ⟨_, rep⟩ := kernelRead.represents slot
      exact rep.monotone _ _ (fuel_le_succ kernelRead slot count)

/-- The fuel of a represented operator rises with the depth. -/
@[trust_claim] theorem fuel_monotone
    (kernelRead : KernelRead evidence o (Built.root (grade := grade) (ty := ty) evidence) body o)
    (slot : (space (.thunk grade ty)).Carrier) (count : Nat) :
    (extra : Nat) → Measure.Kernel.le (Measure.Kernel.Certified.fuel (kernelRead.op slot) count).kernel
      (Measure.Kernel.Certified.fuel (kernelRead.op slot) (count + extra)).kernel
  | 0 => Measure.Kernel.le_refl _
  | extra + 1 =>
      Measure.Kernel.le_trans (fuel_monotone kernelRead slot count extra)
        (fuel_le_succ kernelRead slot (count + extra))

end Recur

namespace FirstOrderInterpretation

variable {Γ : Ctx} {g : Grade} {τ : Ty} {e : Semantics.FirstOrderContext Γ}
  {o : Semantics.FirstOrder τ} {body : Phrase (.thunk g τ :: Γ) (.code g τ)}

/-- A recursion's kernel is its least law read through the body's root view,
at any law held in the binder's position. -/
@[trust_claim] theorem kernel_recur_view (i : FirstOrderInterpretation e o (.recur body))
    (slot : (space (.thunk g τ)).Carrier) :
    i.kernel = ((Recur.Built.root (grade := g) (ty := τ) e).view slot o).apply
      (QuasiBorel.SFinite.least ((Recur.bodyReading body).get i.interpretable.1)) := by
  apply Measure.Kernel.ext
  intro ρ
  have law : Laws.embed g (space τ) (interpret (.recur body) i.interpretable
      (ofAtomicEnvironmentHom e ρ)) =
      QuasiBorel.SFinite.least ((Recur.bodyReading body).get i.interpretable.1)
        (slot, ofAtomicEnvironmentHom e ρ) :=
    (congrArg (fun family : QuasiBorel.SFinite.FamilyHom (environment Γ) (space τ) =>
      family (ofAtomicEnvironmentHom e ρ)) (interpret_recur_embed body i.interpretable)).trans
      (Recur.least_slot _ _ slot _)
  exact congrArg (fun law : QuasiBorel.SFinite.Law (space τ) =>
    law.val.map (toAtomic o) (toAtomic_measurable o)) law

variable (slot : (space (.thunk g τ)).Carrier)
  (kernelRead : Recur.KernelRead e o (Recur.Built.root (grade := g) (ty := τ) e) body o)

/-- A recursion's kernel is the supremum of its body operator's fuel at every
measurable set. -/
@[trust_claim] theorem kernel_recur_fuel (i : FirstOrderInterpretation e o (.recur body))
    (ρ : Env Semantics.base Γ) {region : Measure.Set (τ.denote Semantics.base)}
    (measurable : o.space.Measurable region) :
    i.kernel ρ region = Real.ENNReal.iSup (fun count =>
      (Measure.Kernel.Certified.fuel (kernelRead.op slot) count).kernel ρ region) := by
  obtain ⟨_, rep⟩ := kernelRead.represents slot
  rw [kernel_recur_view i slot]
  exact rep.least_apply ρ measurable

/-- A recursion's kernel is one step of its body operator applied to itself. -/
@[trust_claim] theorem kernel_recur_unfold (i : FirstOrderInterpretation e o (.recur body)) :
    i.kernel = (kernelRead.op slot ⟨i.kernel, i.kernel_isSFinite⟩).kernel := by
  obtain ⟨_, rep⟩ := kernelRead.represents slot
  exact (kernel_recur_view i slot).trans
    (rep.least_unfold.trans (rep.congr (kernel_recur_view i slot).symm))

/-- A recursion's kernel lies below every kernel that one step of its body
operator keeps below itself. The kernel needs no s-finite decomposition. -/
@[trust_claim] theorem kernel_recur_least_of_step (i : FirstOrderInterpretation e o (.recur body))
    (q : Measure.Kernel e.space o.space)
    (step : ∀ r : Measure.Kernel.Certified e.space o.space, Measure.Kernel.le r.kernel q →
      Measure.Kernel.le (kernelRead.op slot r).kernel q) :
    Measure.Kernel.le i.kernel q := by
  obtain ⟨_, rep⟩ := kernelRead.represents slot
  rw [kernel_recur_view i slot]
  exact rep.least_le_of_step q step

/-- A recursion's kernel lies below every decomposed pre-fixed point of its
body operator. -/
@[trust_claim] theorem kernel_recur_least_of_prefixed
    (i : FirstOrderInterpretation e o (.recur body)) (q : Measure.Kernel.Certified e.space o.space)
    (prefixed : Measure.Kernel.le (kernelRead.op slot q).kernel q.kernel) :
    Measure.Kernel.le i.kernel q.kernel := by
  obtain ⟨_, rep⟩ := kernelRead.represents slot
  rw [kernel_recur_view i slot]
  exact rep.least_le_of_prefixed q prefixed

/-- When a monotone operator on all kernels agrees with the body operator on
decomposed kernels, a recursion's kernel lies below each of its pre-fixed
points. -/
@[trust_claim] theorem kernel_recur_least_of_total (i : FirstOrderInterpretation e o (.recur body))
    (K : Measure.Kernel e.space o.space → Measure.Kernel e.space o.space)
    (monotone : ∀ a b, Measure.Kernel.le a b → Measure.Kernel.le (K a) (K b))
    (agree : ∀ r : Measure.Kernel.Certified e.space o.space,
      (kernelRead.op slot r).kernel = K r.kernel)
    (q : Measure.Kernel e.space o.space) (prefixed : Measure.Kernel.le (K q) q) :
    Measure.Kernel.le i.kernel q := by
  obtain ⟨_, rep⟩ := kernelRead.represents slot
  rw [kernel_recur_view i slot]
  exact rep.least_le_of_total K monotone agree q prefixed

end FirstOrderInterpretation

/-! ### The guarded loop -/

namespace FirstOrderInterpretation

variable {Γ : Ctx} {τ : Ty} {e : Semantics.FirstOrderContext Γ} {o : Semantics.FirstOrder τ}
  {attempt : Code Γ .prob (.sum .unit τ)}

/-- The kernel reading of a guarded loop's body: the attempt, independent of
the loop, then a case split on its outcome that calls on a rejection and
returns an accepted value. -/
@[trust_claim] noncomputable def loopRead
    (a : FirstOrderInterpretation e (.sum .unit o) attempt) :
    Recur.KernelRead e o (Recur.Built.root (grade := .prob) (ty := τ) e)
      (Code.loopBody attempt) o :=
  .bind (Recur.Built.root e) (firstOut := .sum .unit o)
    (Recur.Scope.omits_bind _ _ _ (by rfl))
    (.independent (Recur.Built.root e) (.sum .unit o) (Recur.Scope.omits_weaken attempt)
      (a.interpretable.rename _))
    (.cases ((Recur.Built.root e).cons (.sum .unit o)) (sumOut := .sum .unit o) (by rfl) (by rfl)
      (by exact trivial) (.call _) (.independent _ o (by rfl) (by exact trivial)))

/-- A first-order code, weakened beneath a recursion's binder and read at the
root, is the code's own kernel. -/
@[trust_claim] theorem weaken_kernel {grade codeGrade : Grade} {ty result : Ty}
    {out : Semantics.FirstOrder result} {code : Code Γ codeGrade result}
    (c : FirstOrderInterpretation e out code) (slot : (space (.thunk grade ty)).Carrier) :
    (((Recur.Built.root (grade := grade) (ty := ty) e).view slot out).certified
      (QuasiBorel.Hom.comp (Laws.embed codeGrade (space result))
        (interpret (code.weaken (.thunk grade ty)) (c.interpretable.rename _)))).kernel =
      c.kernel := by
  apply Measure.Kernel.ext
  intro ρ
  exact congrArg (fun law => (Laws.embed codeGrade (space result) law).val.map
      (toAtomic out) (toAtomic_measurable _))
    (interpret_rename_at code c.interpretable (Renaming.weaken _) (c.interpretable.rename _)
      (slot, ofAtomicEnvironmentHom e ρ) (ofAtomicEnvironmentHom e ρ) fun _ => rfl)

/-- One step of the loop body's operator: exit through the attempt's accepted
part, or retry at its rejection mass. -/
@[trust_claim] theorem loopRead_op (a : FirstOrderInterpretation e (.sum .unit o) attempt)
    (slot : (space (.thunk .prob τ)).Carrier) (q : Measure.Kernel.Certified e.space o.space) :
    ((loopRead a).op slot q).kernel =
      Measure.Kernel.add (Measure.Kernel.accepted a.kernel)
        ((Measure.Kernel.retry (Measure.Kernel.rejection a.kernel)
          (Measure.Kernel.rejection_measurable a.kernel)).comp q.kernel) := by
  apply Measure.Kernel.ext
  intro ρ
  show (Recur.bindKernel _ _).kernel ρ = _
  rw [Recur.bindKernel_apply]
  show ((((Recur.Built.root (grade := .prob) (ty := τ) e).view slot (.sum .unit o)).certified
      (QuasiBorel.Hom.comp (Laws.embed .prob (space (.sum .unit τ)))
        (interpret (attempt.weaken (.thunk .prob τ)) (a.interpretable.rename _)))).kernel
      ρ).bind _ = _
  rw [weaken_kernel a]
  calc (a.kernel ρ).bind _ = (a.kernel ρ).bind (Measure.Kernel.copair
        (Measure.Kernel.const _ (q.kernel ρ))
        (Measure.Kernel.deterministic (fun value => value)
          (Measure.MeasurableMap.identity _))) := by
        congr 1
        apply Measure.Kernel.sum_ext
        · intro rejected
          rw [Measure.Kernel.precomp_apply, Measure.Kernel.copair_inl, Measure.Kernel.const_apply]
          refine (Recur.KernelRead.op_cases_apply _ _ _ _ _ _ _ _ _).trans ?_
          erw [Recur.Built.select_head]
          rw [Sum.elim_inl, Measure.Kernel.copair_inl]
          exact Recur.KernelRead.op_call_apply _ _ _ _
        · intro value
          rw [Measure.Kernel.precomp_apply, Measure.Kernel.copair_inr]
          refine (Recur.KernelRead.op_cases_apply _ _ _ _ _ _ _ _ _).trans ?_
          erw [Recur.Built.select_head]
          rw [Sum.elim_inr, Measure.Kernel.copair_inr]
          refine (Recur.KernelRead.op_independent_apply _ _ _ _ _ _ _).trans ?_
          erw [interpret_ret_apply, Recur.Built.encode_head, Laws.embed_unit,
            QuasiBorel.SFinite.pure_val, Measure.Measure.map_dirac, toAtomic_ofAtomic]
          rfl
    _ = _ := by
        rw [Measure.Measure.bind_copair, Measure.Measure.bind_const,
          Measure.Measure.bind_deterministic, Measure.Measure.map_id, Measure.Kernel.add_apply,
          Measure.Kernel.retry_comp_apply]
        exact Measure.Measure.add_comm _ _

/-- A guarded loop's kernel is the rejection loop of its attempt's kernel: it
retries at the attempt's rejection mass and exits through its accepted part.
The bound below the loop kernel uses the loop's own unfolding, and the loop
kernel is never given an s-finite decomposition. -/
@[trust_claim] theorem kernel_loop (i : FirstOrderInterpretation e o (Code.loop attempt))
    (a : FirstOrderInterpretation e (.sum .unit o) attempt) :
    i.kernel = Measure.Kernel.loop
      (Measure.Kernel.retry (Measure.Kernel.rejection a.kernel)
        (Measure.Kernel.rejection_measurable a.kernel))
      (Measure.Kernel.accepted a.kernel) := by
  have le_of_eq : ∀ {left right : Measure.Kernel e.space o.space}, left = right →
      Measure.Kernel.le left right := by
    intro left right equal
    subst equal
    exact Measure.Kernel.le_refl _
  by_cases inhabited : Nonempty (Env Semantics.base Γ)
  · obtain ⟨point⟩ := inhabited
    let slot : (space (.thunk .prob τ)).Carrier :=
      interpret (Code.loop attempt) i.interpretable (ofAtomicEnvironmentHom e point)
    apply Measure.Kernel.le_antisymm
    · exact kernel_recur_least_of_total slot (loopRead a) i
        (fun kernel => Measure.Kernel.add (Measure.Kernel.accepted a.kernel)
          ((Measure.Kernel.retry (Measure.Kernel.rejection a.kernel)
            (Measure.Kernel.rejection_measurable a.kernel)).comp kernel))
        (fun _ _ below => Measure.Kernel.add_le_add (Measure.Kernel.le_refl _)
          (Measure.Kernel.comp_le_comp_right _ below))
        (loopRead_op a slot) _ (le_of_eq (Measure.Kernel.loop_unfold _ _).symm)
    · exact Measure.Kernel.loop_least _ _ _
        (le_of_eq ((kernel_recur_unfold slot (loopRead a) i).trans (loopRead_op a slot _)).symm)
  · apply Measure.Kernel.ext
    intro ρ
    exact absurd ⟨ρ⟩ inhabited

/-- The loop body operator's fuel is the rejection loop's finite prefix. -/
@[trust_claim] theorem loopRead_fuel (a : FirstOrderInterpretation e (.sum .unit o) attempt)
    (slot : (space (.thunk .prob τ)).Carrier) :
    (count : Nat) → (Measure.Kernel.Certified.fuel ((loopRead a).op slot) count).kernel =
      Measure.Kernel.prefixApproximant
        (Measure.Kernel.retry (Measure.Kernel.rejection a.kernel)
          (Measure.Kernel.rejection_measurable a.kernel))
        (Measure.Kernel.accepted a.kernel) count
  | 0 => rfl
  | count + 1 => by
      refine (loopRead_op a slot _).trans (Measure.Kernel.ext fun ρ => ?_)
      rw [loopRead_fuel a slot count, Measure.Kernel.add_apply, Measure.Kernel.retry_comp_apply,
        Measure.Kernel.retry_prefix_succ]

end FirstOrderInterpretation

variable {Γ : Ctx} {τ : Ty} {e : Semantics.FirstOrderContext Γ} {o : Semantics.FirstOrder τ}
  {attempt : Code Γ .prob (.sum .unit τ)}

/-- A guarded loop is interpretable where its attempt is and accepts with
positive mass at every raw environment. The body's unfoldings carry the
rejection loop's finite prefixes, whose supremum is the loop's mass, one. -/
@[trust_claim] theorem Interpretable.loop (a : FirstOrderInterpretation e (.sum .unit o) attempt)
    (accepts : FirstOrderInterpretation.LoopAccepts (o := o) a) :
    Interpretable (Code.loop attempt) := by
  have inhabited : ∀ point : (environment Γ).Carrier, Nonempty (space τ).Carrier := fun point =>
    (Measure.Measure.exists_mem_of_positive _ (accepts (toAtomicEnvironment e point))).elim
      fun value _ => ⟨ofAtomic o value⟩
  let slot : (environment Γ).Carrier → (space (.thunk .prob τ)).Carrier := fun point =>
    QuasiBorel.Probability.unit _ (Classical.choice (inhabited point))
  refine Interpretable.recur (body := Code.loopBody attempt)
    (FirstOrderInterpretation.loopRead (o := o) a).reading slot fun _ point => ?_
  obtain ⟨_, rep⟩ := (FirstOrderInterpretation.loopRead (o := o) a).represents (slot point)
  have encoded : (Recur.Built.root (grade := .prob) (ty := τ) e).encode (slot point)
      (toAtomicEnvironment e point) = (slot point, point) := by
    show (slot point, ofAtomicEnvironmentHom e (toAtomicEnvironment e point)) = _
    rw [ofAtomicEnvironment_toAtomicEnvironment]
  have mass : ∀ count, (QuasiBorel.SFinite.unroll ((Recur.bodyReading (Code.loopBody attempt)).get
      (FirstOrderInterpretation.loopRead (o := o) a).reading) count (slot point, point)).val
        Measure.Set.univ =
      Measure.Kernel.prefixApproximant
        (Measure.Kernel.retry (Measure.Kernel.rejection a.kernel)
          (Measure.Kernel.rejection_measurable a.kernel))
        (Measure.Kernel.accepted a.kernel) count (toAtomicEnvironment e point)
          Measure.Set.univ := by
    intro count
    have viewed := congrArg (fun kernel : Measure.Kernel e.space o.space =>
        kernel (toAtomicEnvironment e point) Measure.Set.univ)
      ((rep.apply_unroll count).trans
        (FirstOrderInterpretation.loopRead_fuel (o := o) a (slot point) count))
    rw [QuasiBorel.SFinite.KernelView.apply_apply _ _ _ o.space.univ,
      Measure.Set.preimage_univ] at viewed
    rw [← encoded]
    exact viewed
  calc _ = Real.ENNReal.iSup (fun count => Measure.Kernel.prefixApproximant
          (Measure.Kernel.retry (Measure.Kernel.rejection a.kernel)
            (Measure.Kernel.rejection_measurable a.kernel))
          (Measure.Kernel.accepted a.kernel) count (toAtomicEnvironment e point)
            Measure.Set.univ) := congrArg Real.ENNReal.iSup (funext mass)
    _ = _ := (Measure.Kernel.loop_eq_iSup_prefixApproximant _ _ _ o.space.univ).symm
    _ = _ := (Measure.Kernel.loop_retry_isProbability _ _ _
          (FirstOrderInterpretation.retry_conservative o a) _
          (accepts (toAtomicEnvironment e point))).univ_eq_one

end RePPL.Ch.HigherOrder
