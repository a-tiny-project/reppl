module

public import RePPL.Ch.Meaning.Fix.Induction
public import RePPL.Ch.Meaning.Safe.Region
public import Probability.QuasiBorel.SFinite.Standard.Iteration
public import Probability.Measure.Kernel.Composition.Piecewise
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.Space.SumProduct
meta import Trust.Claim

/-!
# A first-order `fix`'s kernel through its body's kernel operator

A first-order `fix` reads its body on the invariant that holds every state and
environment. Its kernel is the body operator's least law, read on the
first-order carriers at the initial state. This module reads the body's
positive reading as a kernel operator built from the body's syntax, and proves
that the operator represents the reading. The kernel is then the supremum of
the operator's fuel at the initial state. It unfolds by one step of the
operator, and it lies below every kernel one step keeps below itself.

A scope the reading builds comes with first-order evidence for its erased
context (`Built`): the body's own scope, then one first-order binder at a time.
A built scope erases an environment of the child to a raw environment of the
erased context (`Built.erase`). It renames each erased variable back into the
child's context (`Built.insert`), and a child that never names `again` reads,
renamed back, as its dropped copy reads at the erased environment
(`Built.dropped_safe`).

A kernel reading (`KernelRead`) follows the reading's cases:
- an independent child is the view of its dropped copy's global meaning;
- a call precomposes the approximant with the raw state and outer
  environment;
- bind attaches its source's draw to the input and runs the body;
- a case split reads its dropped scrutinee and runs the branch it selects.

On every region the reading exists, and the operator commutes with it at every
point (`KernelRead.commutes`). A bind's continuation is read on every value
over its region, where its source puts all its mass. At the root, the operator
represents the body's operator on the invariant (`KernelRead.represents`).
A recognized shape reconstructs a kernel reading once its dropped children are
safe everywhere (`Shape.reconstruct`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Probability

end RePPL.Ch.HigherOrder

namespace RePPL.Ch.Meaning.Fix.Kernel

open _root_.Probability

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

/-- An environment's kernel view at a first-order context and result: raw
environments carried to quasi-Borel ones, laws read on the result's carrier. -/
@[trust_claim] noncomputable def envView {context : Syntax.Core.Ctx}
    (evidence : Carrier.Space.FirstOrderContext context) {result : Syntax.Type.Ty}
    (out : Syntax.FirstOrder result) :
    QuasiBorel.SFinite.KernelView (Space.Types.environment context) (Space.Types.space result)
      evidence.space out.space where
  standard := FirstOrder.Values.context_standardBorel evidence
  encode := FirstOrder.Values.ofAtomicEnvironmentHom evidence
  read := Space.Comparison.toAtomic out
  read_measurable := FirstOrder.Values.toAtomic_measurable out

@[trust_claim] theorem envView_apply {context : Syntax.Core.Ctx}
    (evidence : Carrier.Space.FirstOrderContext context) {result : Syntax.Type.Ty}
    (out : Syntax.FirstOrder result)
    (family : QuasiBorel.SFinite.FamilyHom (Space.Types.environment context)
      (Space.Types.space result))
    (raw : Syntax.Core.Env Carrier.Base.base context) :
    (envView evidence out).apply family raw =
      (family (FirstOrder.Values.ofAtomicEnvironmentHom evidence raw)).val.map
        (Space.Comparison.toAtomic out) (FirstOrder.Values.toAtomic_measurable out) :=
  rfl

variable {context : Syntax.Core.Ctx} {state result : Syntax.Type.Ty}

/-- The kernel view of the invariant that holds every state and environment:
a raw state and environment encode as the point they carry to. -/
@[reducible, trust_claim] noncomputable def rootView (stateOut : Syntax.FirstOrder state)
    (evidence : Carrier.Space.FirstOrderContext context) (o : Syntax.FirstOrder result) :
    QuasiBorel.SFinite.KernelView
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result) (Carrier.Space.FirstOrderContext.cons stateOut evidence).space
      o.space where
  standard := FirstOrder.Values.context_standardBorel
    (Carrier.Space.FirstOrderContext.cons stateOut evidence)
  encode := QuasiBorel.Hom.subtypeLift
    (FirstOrder.Values.ofAtomicEnvironmentHom
      (Carrier.Space.FirstOrderContext.cons stateOut evidence))
    _ (fun _ => trivial)
  read := Space.Comparison.toAtomic o
  read_measurable := FirstOrder.Values.toAtomic_measurable o

@[trust_claim] theorem rootView_apply (stateOut : Syntax.FirstOrder state)
    (evidence : Carrier.Space.FirstOrderContext context) (o : Syntax.FirstOrder result)
    (family : QuasiBorel.SFinite.FamilyHom
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result))
    (raw : Syntax.Core.Env Carrier.Base.base (state :: context)) :
    (rootView stateOut evidence o).apply family raw =
      (family ((rootView stateOut evidence o).encode raw)).val.map (Space.Comparison.toAtomic o)
        (FirstOrder.Values.toAtomic_measurable o) :=
  rfl

/-- The scopes the reading of a `fix` body builds, each with first-order
evidence for its erased context: the body's own scope, whose erased context
holds the state and the outer environment, and one more first-order binder. -/
@[trust_claim] inductive Built (stateOut : Syntax.FirstOrder state)
    (evidence : Carrier.Space.FirstOrderContext context) :
    {current : Syntax.Core.Ctx} → (scope : Safe.FixScope state result context current) →
    Carrier.Space.FirstOrderContext scope.erased → Type where
  | root : Built stateOut evidence (Safe.FixScope.root state result context)
      (Carrier.Space.FirstOrderContext.cons stateOut evidence)
  | cons {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} {bound : Syntax.Type.Ty}
      (built : Built stateOut evidence scope inner) (out : Syntax.FirstOrder bound) :
      Built stateOut evidence (scope.cons bound) (Carrier.Space.FirstOrderContext.cons out inner)

namespace Built

variable {stateOut : Syntax.FirstOrder state} {evidence : Carrier.Space.FirstOrderContext context}

/-- The body's own context keeps the state and the outer variables, beneath
`again`. -/
@[trust_claim] def rootInsert :
    Syntax.Binding.Renaming (state :: context)
      (state :: .arrow state (.thunk .sfin result) :: context) :=
  fun {_} boundVar =>
    match boundVar with
    | .head => .head
    | .tail outer => .tail (.tail outer)

/-- Each erased variable, renamed back into the child's context. -/
@[trust_claim] def insert :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      Built stateOut evidence scope inner →
      Syntax.Binding.Renaming scope.erased current
  | _, _, _, .root => rootInsert
  | _, _, _, .cons built _ => Syntax.Binding.Renaming.lift built.insert

/-- Renaming an erased variable back undoes the erasure. -/
@[trust_claim] theorem insert_drop :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      (built : Built stateOut evidence scope inner) →
      ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var current ty)
        (image : Syntax.Core.Var scope.erased ty),
        scope.drop boundVar = some image → built.insert image = boundVar
  | _, _, _, .root, _, .head, _, found => by
      cases found
      rfl
  | _, _, _, .root, _, .tail .head, _, found => by cases found
  | _, _, _, .root, _, .tail (.tail _), _, found => by
      cases found
      rfl
  | _, _, _, .cons _ _, _, .head, _, found => by
      cases found
      rfl
  | _, _, _, .cons (scope := scope) built _, _, .tail boundVar, image, found => by
      change Syntax.Core.Var.tail <$> scope.drop boundVar = some image at found
      revert found
      cases dropped : scope.drop boundVar with
      | none => intro found; cases found
      | some outer =>
          intro found
          cases found
          exact congrArg Syntax.Core.Var.tail (insert_drop built boundVar outer dropped)

/-- A child environment, erased to a raw environment of the erased context:
`again` is dropped, and every other value carried to its first-order carrier. -/
@[trust_claim] noncomputable def erase :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      Built stateOut evidence scope inner →
      (Space.Types.environment current).Carrier →
      Syntax.Core.Env Carrier.Base.base scope.erased
  | _, _, _, .root =>
      fun point =>
        (Space.Comparison.toAtomic stateOut point.1,
          FirstOrder.Values.toAtomicEnvironment evidence point.2.2)
  | _, _, _, .cons built out =>
      fun point => (Space.Comparison.toAtomic out point.1, built.erase point.2)

/-- Each erased variable reads, at the erased environment carried back, what
the child environment holds at the variable renamed back. -/
@[trust_claim] theorem lookup_erase :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      (built : Built stateOut evidence scope inner) →
      (point : (Space.Types.environment current).Carrier) →
      ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var scope.erased ty),
        Space.Types.lookup boundVar
            (FirstOrder.Values.ofAtomicEnvironmentHom inner (built.erase point)) =
          Space.Types.lookup (built.insert boundVar) point
  | _, _, _, .root, point, _, .head => Space.Comparison.ofAtomic_toAtomic stateOut point.1
  | _, _, _, .root, point, _, .tail boundVar => by
      show Space.Types.lookup boundVar
          (FirstOrder.Values.ofAtomicEnvironmentHom evidence
            (FirstOrder.Values.toAtomicEnvironment evidence point.2.2)) =
        Space.Types.lookup boundVar point.2.2
      rw [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment]
  | _, _, _, .cons _ out, point, _, .head => Space.Comparison.ofAtomic_toAtomic out point.1
  | _, _, _, .cons built _, point, _, .tail boundVar => lookup_erase built point.2 boundVar

/-- The raw outer environment inside a raw environment of the erased context:
every binder the body added, and the state, are dropped. -/
@[trust_claim] def outerRaw :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      Built stateOut evidence scope inner →
      Syntax.Core.Env Carrier.Base.base scope.erased →
      Syntax.Core.Env Carrier.Base.base context
  | _, _, _, .root => fun raw => raw.2
  | _, _, _, .cons built _ => fun raw => built.outerRaw raw.2

@[trust_claim] theorem outerRaw_measurable :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      (built : Built stateOut evidence scope inner) →
      Measure.MeasurableMap inner.space evidence.space built.outerRaw
  | _, _, _, .root => Measure.Space.second_measurable _ _
  | _, _, _, .cons built _ =>
      Measure.MeasurableMap.comp (outerRaw_measurable built) (Measure.Space.second_measurable _ _)

/-- The raw outer environment of an erased child environment carries back to
the scope's outer environment. -/
@[trust_claim] theorem outer_erase :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      (built : Built stateOut evidence scope inner) →
      (point : (Space.Types.environment current).Carrier) →
      FirstOrder.Values.ofAtomicEnvironmentHom evidence (built.outerRaw (built.erase point)) =
        scope.outer point
  | _, _, _, .root, point =>
      FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment evidence point.2.2
  | _, _, _, .cons built _, point => outer_erase built point.2

variable {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
  {inner : Carrier.Space.FirstOrderContext scope.erased}

/-- A child that never names `again` is safe on every region when its dropped
copy is safe everywhere, and reads as the copy reads at the erased environment
carried back. -/
@[trust_claim] theorem dropped_safe (built : Built stateOut evidence scope inner)
    {judgment : Syntax.Core.Judgment} {phrase : Syntax.Core.Phrase current judgment}
    {dropped : Syntax.Core.Phrase scope.erased judgment}
    (found : Syntax.Binding.PartialRenaming.renameOption phrase scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ) (region : Safe.Region current) :
    ∃ phraseSafe : Safe phrase region,
      ∀ point,
        Safe.meaningOn phrase region phraseSafe point =
          Safe.Meaning.meaning dropped safe
            (FirstOrder.Values.ofAtomicEnvironmentHom inner (built.erase point.val)) := by
  have renamed := Syntax.Binding.PartialRenaming.rename_of_renameOption phrase scope.drop
    built.insert (insert_drop built) found
  subst renamed
  obtain ⟨phraseSafe, equal⟩ := Safe.Region.rename_safe (targetRegion := region) dropped built.insert
    (fun input => FirstOrder.Values.ofAtomicEnvironmentHom inner (built.erase input))
    (fun input _ boundVar => (lookup_erase built input boundVar).symm)
    (fun _ _ => trivial) safe
  exact ⟨phraseSafe, fun point => (equal point).trans (Safe.Meaning.meaning_apply _ _ _).symm⟩

/-- Where `app again state` reads the approximant, as a raw state and outer
environment: the dropped state's value and the raw outer environment. -/
@[trust_claim] noncomputable def callRaw (built : Built stateOut evidence scope inner)
    (argument : Syntax.Core.Phrase scope.erased (.val state))
    (safe : Safe argument Measure.Set.univ) (raw : Syntax.Core.Env Carrier.Base.base scope.erased) :
    Syntax.Core.Env Carrier.Base.base (state :: context) :=
  (Space.Comparison.toAtomic stateOut
      (Safe.Meaning.meaning argument safe (FirstOrder.Values.ofAtomicEnvironmentHom inner raw)),
    built.outerRaw raw)

@[trust_claim] theorem callRaw_measurable (built : Built stateOut evidence scope inner)
    (argument : Syntax.Core.Phrase scope.erased (.val state))
    (safe : Safe argument Measure.Set.univ) :
    Measure.MeasurableMap inner.space (Carrier.Space.FirstOrderContext.cons stateOut evidence).space
      (built.callRaw argument safe) :=
  Measure.Space.pair_measurable
    (Measure.MeasurableMap.comp (FirstOrder.Values.toAtomic_measurable stateOut)
      (Measure.MeasurableMap.comp (Safe.Meaning.meaning argument safe).toMeasurable
        (FirstOrder.Values.ofAtomicEnvironment_measurable inner)))
    (outerRaw_measurable built)

end Built

/-- Where a case split sends a raw environment: the branch its scrutinee
selects, with the selected value bound before the environment. -/
@[trust_claim] noncomputable def select {erased : Syntax.Core.Ctx}
    (inner : Carrier.Space.FirstOrderContext erased) {left right : Syntax.Type.Ty}
    (sumOut : Syntax.FirstOrder (.sum left right))
    (scrutinee : Syntax.Core.Phrase erased (.val (.sum left right)))
    (safe : Safe scrutinee Measure.Set.univ) (raw : Syntax.Core.Env Carrier.Base.base erased) :
    (left.denote Carrier.Base.base × Syntax.Core.Env Carrier.Base.base erased) ⊕
      (right.denote Carrier.Base.base × Syntax.Core.Env Carrier.Base.base erased) :=
  Sum.elim (fun value => Sum.inl (value, raw)) (fun value => Sum.inr (value, raw))
    (Space.Comparison.toAtomic sumOut
      (Safe.Meaning.meaning scrutinee safe (FirstOrder.Values.ofAtomicEnvironmentHom inner raw)))

@[trust_claim] theorem select_measurable {erased : Syntax.Core.Ctx}
    (inner : Carrier.Space.FirstOrderContext erased) {left right : Syntax.Type.Ty}
    (sumOut : Syntax.FirstOrder (.sum left right))
    (scrutinee : Syntax.Core.Phrase erased (.val (.sum left right)))
    (safe : Safe scrutinee Measure.Set.univ) :
    Measure.MeasurableMap inner.space
      (Measure.Space.sum (Carrier.Space.FirstOrderContext.cons sumOut.sum_left inner).space
        (Carrier.Space.FirstOrderContext.cons sumOut.sum_right inner).space)
      (select inner sumOut scrutinee safe) :=
  Measure.MeasurableMap.comp
    (Measure.Space.distribute_sum_measurable sumOut.sum_left.space sumOut.sum_right.space
      inner.space)
    (Measure.Space.pair_measurable
      (Measure.MeasurableMap.comp (FirstOrder.Values.toAtomic_measurable sumOut)
        (Measure.MeasurableMap.comp (Safe.Meaning.meaning scrutinee safe).toMeasurable
          (FirstOrder.Values.ofAtomicEnvironment_measurable inner)))
      (Measure.MeasurableMap.identity _))

/-- A kernel reading of a child of a `fix` body at a built scope, following
the reading's cases. An independent child and a call's state and a case
split's scrutinee never name `again`, and their copies with `again` dropped
are safe everywhere. A bind and a case split name `again` in a child they
read. -/
@[trust_claim] inductive KernelRead (stateOut : Syntax.FirstOrder state)
    (evidence : Carrier.Space.FirstOrderContext context) (o : Syntax.FirstOrder result) :
    {current : Syntax.Core.Ctx} → {scope : Safe.FixScope state result context current} →
    {inner : Carrier.Space.FirstOrderContext scope.erased} → Built stateOut evidence scope inner →
    {grade : Syntax.Type.Grade} → {ty : Syntax.Type.Ty} → Syntax.Core.Phrase current (.code grade ty) →
    Syntax.FirstOrder ty → Type where
  | independent {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} {code : Syntax.Core.Phrase current (.code grade ty)}
      (out : Syntax.FirstOrder ty) {dropped : Syntax.Core.Phrase scope.erased (.code grade ty)}
      (found : Syntax.Binding.PartialRenaming.renameOption code scope.drop = some dropped)
      (safe : Safe dropped Measure.Set.univ) :
      KernelRead stateOut evidence o built code out
  | call {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {argument : Syntax.Core.Phrase current (.val state)} {dropped : Syntax.Core.Phrase scope.erased (.val state)}
      (found : Syntax.Binding.PartialRenaming.renameOption argument scope.drop = some dropped)
      (safe : Safe dropped Measure.Set.univ) :
      KernelRead stateOut evidence o built (.force (.app (.var scope.again) argument)) o
  | bind {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {first ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade} {source : Syntax.Core.Phrase current (.code left first)}
      {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
      {firstOut : Syntax.FirstOrder first} {out : Syntax.FirstOrder ty}
      (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
      (sourceRead : KernelRead stateOut evidence o built source firstOut)
      (bodyRead : KernelRead stateOut evidence o (built.cons firstOut) body out) :
      KernelRead stateOut evidence o built (.bind source body) out
  | cases {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
      {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
      {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
      {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
      {sumOut : Syntax.FirstOrder (.sum left right)} {out : Syntax.FirstOrder ty}
      (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
      {dropped : Syntax.Core.Phrase scope.erased (.val (.sum left right))}
      (found : Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop = some dropped)
      (safe : Safe dropped Measure.Set.univ)
      (firstRead : KernelRead stateOut evidence o (built.cons sumOut.sum_left) first out)
      (secondRead : KernelRead stateOut evidence o (built.cons sumOut.sum_right) second out) :
      KernelRead stateOut evidence o built (.sumCases scrutinee first second) out

namespace KernelRead

variable {stateOut : Syntax.FirstOrder state} {evidence : Carrier.Space.FirstOrderContext context}
  {o : Syntax.FirstOrder result}

/-- The kernel operator of a reading, on kernels from raw states and outer
environments. -/
@[trust_claim] noncomputable def op :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      {built : Built stateOut evidence scope inner} →
      {grade : Syntax.Type.Grade} →
      {ty : Syntax.Type.Ty} →
      {code : Syntax.Core.Phrase current (.code grade ty)} →
      {out : Syntax.FirstOrder ty} →
      KernelRead stateOut evidence o built code out →
      Measure.Kernel.Certified (Carrier.Space.FirstOrderContext.cons stateOut evidence).space
        o.space →
      Measure.Kernel.Certified inner.space out.space
  | _, _, inner, _, grade, ty, _, out, .independent (dropped := dropped) _ _ _ safe =>
      fun _ =>
        (envView inner out).certified (QuasiBorel.Hom.comp
          (Space.Monad.Laws.embed grade (Space.Types.space ty)) (Safe.Meaning.meaning dropped safe))
  | _, _, _, _, _, _, _, _, .call (dropped := dropped) built _ safe =>
      fun approximant =>
        ⟨approximant.kernel.precomp (built.callRaw dropped safe)
            (built.callRaw_measurable dropped safe),
          approximant.sfinite.precomp _ _⟩
  | _, _, _, _, _, _, _, _, .bind _ _ sourceRead bodyRead =>
      fun approximant => bindKernel (sourceRead.op approximant) (bodyRead.op approximant)
  | _, _, inner, _, _, _, _, _,
      .cases (sumOut := sumOut) (dropped := dropped) _ _ _ safe firstRead secondRead =>
      fun approximant =>
        casesKernel (firstRead.op approximant) (secondRead.op approximant)
          (select inner sumOut dropped safe) (select_measurable inner sumOut dropped safe)

variable {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
  {inner : Carrier.Space.FirstOrderContext scope.erased}

/-- An independent child's kernel is its dropped copy's kernel, at every
approximant. -/
@[trust_claim] theorem op_independent_apply (built : Built stateOut evidence scope inner)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {code : Syntax.Core.Phrase current (.code grade ty)} (out : Syntax.FirstOrder ty)
    {dropped : Syntax.Core.Phrase scope.erased (.code grade ty)}
    (found : Syntax.Binding.PartialRenaming.renameOption code scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ)
    (approximant : Measure.Kernel.Certified
      (Carrier.Space.FirstOrderContext.cons stateOut evidence).space o.space)
    (raw : Syntax.Core.Env Carrier.Base.base scope.erased) :
    ((KernelRead.independent (o := o) built out found safe).op approximant).kernel raw =
      (⟨safe⟩ : Safe.FirstOrder.FirstOrderInterpretation inner out dropped).kernel raw := by
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, FirstOrder.Values.lawMeasure_eq]
  rfl

/-- A call reads the approximant at the raw state and outer environment. -/
@[trust_claim] theorem op_call_apply (built : Built stateOut evidence scope inner)
    {argument : Syntax.Core.Phrase current (.val state)}
    {dropped : Syntax.Core.Phrase scope.erased (.val state)}
    (found : Syntax.Binding.PartialRenaming.renameOption argument scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ)
    (approximant : Measure.Kernel.Certified
      (Carrier.Space.FirstOrderContext.cons stateOut evidence).space o.space)
    (raw : Syntax.Core.Env Carrier.Base.base scope.erased) :
    ((KernelRead.call (o := o) built found safe).op approximant).kernel raw =
      approximant.kernel (built.callRaw dropped safe raw) :=
  rfl

/-- A bind runs its body's kernel on its source's draws, each kept beside the
input. -/
@[trust_claim] theorem op_bind_apply (built : Built stateOut evidence scope inner)
    {first ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    {firstOut : Syntax.FirstOrder first} {out : Syntax.FirstOrder ty}
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    (sourceRead : KernelRead stateOut evidence o built source firstOut)
    (bodyRead : KernelRead stateOut evidence o (built.cons firstOut) body out)
    (approximant : Measure.Kernel.Certified
      (Carrier.Space.FirstOrderContext.cons stateOut evidence).space o.space)
    (raw : Syntax.Core.Env Carrier.Base.base scope.erased) :
    ((KernelRead.bind built named sourceRead bodyRead).op approximant).kernel raw =
      ((sourceRead.op approximant).kernel raw).bind ((bodyRead.op approximant).kernel.precomp
        (fun value => (value, raw))
        (Measure.Space.pair_measurable (Measure.MeasurableMap.identity firstOut.space)
          (Measure.Kernel.vertical_map_measurable raw))) :=
  bindKernel_apply _ _ raw

/-- A case split runs the branch its dropped scrutinee selects, with the
selected value bound before the input. -/
@[trust_claim] theorem op_cases_apply (built : Built stateOut evidence scope inner)
    {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    {sumOut : Syntax.FirstOrder (.sum left right)} {out : Syntax.FirstOrder ty}
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    {dropped : Syntax.Core.Phrase scope.erased (.val (.sum left right))}
    (found : Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ)
    (firstRead : KernelRead stateOut evidence o (built.cons sumOut.sum_left) first out)
    (secondRead : KernelRead stateOut evidence o (built.cons sumOut.sum_right) second out)
    (approximant : Measure.Kernel.Certified
      (Carrier.Space.FirstOrderContext.cons stateOut evidence).space o.space)
    (raw : Syntax.Core.Env Carrier.Base.base scope.erased) :
    ((KernelRead.cases (sumOut := sumOut) built named found safe firstRead secondRead).op
          approximant).kernel
        raw =
      Sum.elim (fun value => (firstRead.op approximant).kernel (value, raw))
        (fun value => (secondRead.op approximant).kernel (value, raw))
        (Space.Comparison.toAtomic sumOut
          (Safe.Meaning.meaning dropped safe
            (FirstOrder.Values.ofAtomicEnvironmentHom inner raw))) := by
  show Measure.Kernel.copair (firstRead.op approximant).kernel (secondRead.op approximant).kernel
      (select inner sumOut dropped safe raw) = _
  unfold select
  cases Space.Comparison.toAtomic sumOut (Safe.Meaning.meaning dropped safe (FirstOrder.Values.ofAtomicEnvironmentHom inner raw)) <;>
    rfl

/-- A reading on a region commutes with a kernel operator: the operator is
monotone, and at every approximant and every point the reading's law, read on
the first-order carrier, is the operator's kernel at the erased point. -/
@[trust_claim] def Commutes (built : Built stateOut evidence scope inner)
    {region : Safe.Region current} {ty : Syntax.Type.Ty} (out : Syntax.FirstOrder ty)
    (reading : QuasiBorel.SFinite.PositiveMap
      (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
      (Space.Types.space result) region.space (Space.Types.space ty))
    (operator : Measure.Kernel.Certified
        (Carrier.Space.FirstOrderContext.cons stateOut evidence).space o.space →
      Measure.Kernel.Certified inner.space out.space) : Prop :=
  (∀ q r : Measure.Kernel.Certified _ _,
      Measure.Kernel.le q.kernel r.kernel →
        Measure.Kernel.le (operator q).kernel (operator r).kernel) ∧
    ∀ family (point : region.space.Carrier),
      (reading.operator family point).val.map (Space.Comparison.toAtomic out)
          (FirstOrder.Values.toAtomic_measurable out) =
        (operator ((rootView stateOut evidence o).certified family)).kernel (built.erase point.val)

/-- The child's reading on a region, as `fix` reads it. -/
abbrev Reads (scope : Safe.FixScope state result context current) {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (code : Syntax.Core.Phrase current (.code grade ty))
    (region : Safe.Region current) : Prop :=
  (Safe.fixChild scope code (Safe.denoteOn code region)
    (Safe.fixRead code scope (Measure.Set.univ : Safe.Invariant state context) region)).Dom

@[trust_claim] theorem commutes_independent (built : Built stateOut evidence scope inner)
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {code : Syntax.Core.Phrase current (.code grade ty)} (out : Syntax.FirstOrder ty)
    {dropped : Syntax.Core.Phrase scope.erased (.code grade ty)}
    (found : Syntax.Binding.PartialRenaming.renameOption code scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ) (region : Safe.Region current) :
    ∃ reads : Reads scope code region,
      Commutes built out
        ((Safe.fixChild scope code (Safe.denoteOn code region)
            (Safe.fixRead code scope Measure.Set.univ region)).get
          reads)
        (KernelRead.independent (o := o) built out found safe).op := by
  obtain ⟨codeSafe, equal⟩ := built.dropped_safe found safe region
  have omitted : scope.omits code = true := congrArg Option.isSome found
  have reads : Reads scope code region := StateLoop.fixChild_own_dom_of scope code omitted codeSafe
  refine ⟨reads, fun _ _ _ => Measure.Kernel.le_refl _, fun family point => ?_⟩
  rw [StateLoop.fixChild_own_get scope code omitted reads]
  exact congrArg
    (fun law =>
      (Space.Monad.Laws.embed grade (Space.Types.space ty) law).val.map
        (Space.Comparison.toAtomic out) (FirstOrder.Values.toAtomic_measurable out))
    ((congrArg (fun reading => reading point)
        (Safe.meaningOn_eq_get code region codeSafe)).symm.trans
      (equal point))

@[trust_claim] theorem commutes_call (built : Built stateOut evidence scope inner)
    {argument : Syntax.Core.Phrase current (.val state)}
    {dropped : Syntax.Core.Phrase scope.erased (.val state)}
    (found : Syntax.Binding.PartialRenaming.renameOption argument scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ) (region : Safe.Region current) :
    ∃ reads : Reads scope (.force (.app (.var scope.again) argument)) region,
      Commutes built o
        ((Safe.fixChild scope (.force (.app (.var scope.again) argument))
            (Safe.denoteOn (.force (.app (.var scope.again) argument)) region)
            (Safe.fixRead (.force (.app (.var scope.again) argument)) scope Measure.Set.univ
              region)).get
          reads)
        (KernelRead.call (o := o) built found safe).op := by
  obtain ⟨argumentSafe, equal⟩ := built.dropped_safe found safe region
  have omitted : scope.omits argument = true := congrArg Option.isSome found
  have opened : (Safe.fixRead (.force (.app (.var scope.again) argument)) scope
      (Measure.Set.univ : Safe.Invariant state context) region).Dom :=
    Safe.fixRead_force rfl (Safe.fixRead_app ⟨rfl, omitted, rfl, argumentSafe, fun _ => trivial⟩)
  have reads : Reads scope (.force (.app (.var scope.again) argument)) region :=
    StateLoop.fixChild_opened_dom_of scope _ (scope.omits_call argument) opened
  refine ⟨reads, fun _ _ below _ set measurable => below _ set measurable, fun family point => ?_⟩
  rw [StateLoop.fixChild_opened_get scope _ (scope.omits_call argument) reads,
    Safe.fixRead_force_get]
  have same :
      (Safe.fixRead (.app (.var scope.again) argument) scope
              (Measure.Set.univ : Safe.Invariant state context) region).get
            (Safe.fixRead_force_child opened) point =
          (rootView stateOut evidence o).encode
            (built.callRaw dropped safe (built.erase point.val)) :=
    Subtype.ext
      ((Induction.fixRead_app_val (Safe.fixRead_force_child opened) argumentSafe point).trans
        (Prod.ext ((equal point).trans (Space.Comparison.ofAtomic_toAtomic stateOut _).symm)
          (built.outer_erase point.val).symm))
  exact congrArg
    (fun target =>
      (family target).val.map (Space.Comparison.toAtomic o)
        (FirstOrder.Values.toAtomic_measurable o))
    same

@[trust_claim] theorem commutes_bind (built : Built stateOut evidence scope inner)
    {first ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    {firstOut : Syntax.FirstOrder first} {out : Syntax.FirstOrder ty}
    (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
    (sourceRead : KernelRead stateOut evidence o built source firstOut)
    (bodyRead : KernelRead stateOut evidence o (built.cons firstOut) body out)
    (sourceCommutes : ∀ region,
      ∃ reads : Reads scope source region,
        Commutes built firstOut
          ((Safe.fixChild scope source (Safe.denoteOn source region)
              (Safe.fixRead source scope Measure.Set.univ region)).get
            reads)
          sourceRead.op)
    (bodyCommutes : ∀ region,
      ∃ reads : Reads (scope.cons first) body region,
        Commutes (built.cons firstOut) out
          ((Safe.fixChild (scope.cons first) body (Safe.denoteOn body region)
              (Safe.fixRead body (scope.cons first) Measure.Set.univ region)).get
            reads)
          bodyRead.op)
    (region : Safe.Region current) :
    ∃ reads : Reads scope (.bind source body) region,
      Commutes built out
        ((Safe.fixChild scope (.bind source body) (Safe.denoteOn (.bind source body) region)
            (Safe.fixRead (.bind source body) scope Measure.Set.univ region)).get
          reads)
        (KernelRead.bind built named sourceRead bodyRead).op := by
  obtain ⟨sourceReads, sourceMonotone, sourceEqual⟩ := sourceCommutes region
  obtain ⟨bodyReads, bodyMonotone, bodyEqual⟩ := bodyCommutes (region.extend first)
  have measurable :
      (QuasiBorel.Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
          (region.bindRegion (region.extend first)) :=
    Safe.measurable_of_forall (set := region.bindRegion (region.extend first)) fun point =>
      point.1.property
  have safe : ∀ family point,
      QuasiBorel.SFinite.safe
        (((Safe.fixChild scope source (Safe.denoteOn source region)
              (Safe.fixRead source scope Measure.Set.univ region)).get
            sourceReads).operator
          family)
        (region.bindRegion (region.extend first)) point := fun _ point =>
          Safe.safe_of_forall _ point fun _ => point.property
  have opened : (Safe.fixRead (.bind source body) scope
      (Measure.Set.univ : Safe.Invariant state context) region).Dom :=
    Safe.fixRead_bind sourceReads (region.extend first) measurable bodyReads safe
  have reads : Reads scope (.bind source body) region :=
    StateLoop.fixChild_opened_dom_of scope _ named opened
  refine ⟨reads, fun q r below => ?_, fun family point => ?_⟩
  · exact Measure.Kernel.le_trans
      (Measure.Kernel.comp_le_comp_left
        (Measure.Kernel.attached_le_attached _ _ (sourceMonotone q r below)) _)
      (Measure.Kernel.comp_le_comp_right _ (bodyMonotone q r below))
  rw [StateLoop.fixChild_opened_get scope _ named reads,
    Induction.fixRead_bind_operator opened (region.extend first) measurable bodyReads safe family,
    QuasiBorel.SFinite.PositiveMap.bindContext_operator, QuasiBorel.SFinite.bindContext_apply]
  show _ = (bindKernel (sourceRead.op ((rootView stateOut evidence o).certified family))
        (bodyRead.op ((rootView stateOut evidence o).certified family))).kernel
      (built.erase point.val)
  rw [bindKernel_apply, ← sourceEqual family point]
  apply Measure.Measure.ext
  intro set setMeasurable
  refine (Measure.Measure.map_apply _ _ _ setMeasurable).trans ?_
  rw [QuasiBorel.SFinite.bind_val]
  refine (Measure.Measure.bind_apply _ _
      (@FirstOrder.Values.toAtomic_measurable _ out _ setMeasurable)).trans
    ?_
  refine Eq.trans ?_ (Measure.Measure.bind_apply _ _ setMeasurable).symm
  refine Eq.trans ?_
    (Measure.lintegral_map _ _ _
      (((bodyRead.op ((rootView stateOut evidence o).certified family)).kernel.precomp _
          _).measurable
        setMeasurable)).symm
  congr 1
  funext value
  have inside := QuasiBorel.SFinite.PositiveMap.extendZero_inside measurable
    (((Safe.fixChild (scope.cons first) body (Safe.denoteOn body (region.extend first))
          (Safe.fixRead body (scope.cons first) Measure.Set.univ (region.extend first))).get
        bodyReads).precomp
      (region.bindMap (region.extend first)))
    family (point, value) point.property
  refine (congrArg
      (fun law : QuasiBorel.SFinite.Law (Space.Types.space ty) =>
        law.val (Measure.Set.preimage (Space.Comparison.toAtomic out) set))
      inside).trans
    ?_
  refine (Measure.Measure.map_apply _ (Space.Comparison.toAtomic out)
      (FirstOrder.Values.toAtomic_measurable out) setMeasurable).symm.trans
    ?_
  exact congrArg (fun law : Measure.Measure out.space => law set)
    (bodyEqual family (region.bindMap (region.extend first) ⟨(point, value), point.property⟩))

@[trust_claim] theorem commutes_cases (built : Built stateOut evidence scope inner)
    {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    {sumOut : Syntax.FirstOrder (.sum left right)} {out : Syntax.FirstOrder ty}
    (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
    {dropped : Syntax.Core.Phrase scope.erased (.val (.sum left right))}
    (found : Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ)
    (firstRead : KernelRead stateOut evidence o (built.cons sumOut.sum_left) first out)
    (secondRead : KernelRead stateOut evidence o (built.cons sumOut.sum_right) second out)
    (firstCommutes : ∀ region,
      ∃ reads : Reads (scope.cons left) first region,
        Commutes (built.cons sumOut.sum_left) out
          ((Safe.fixChild (scope.cons left) first (Safe.denoteOn first region)
              (Safe.fixRead first (scope.cons left) Measure.Set.univ region)).get
            reads)
          firstRead.op)
    (secondCommutes : ∀ region,
      ∃ reads : Reads (scope.cons right) second region,
        Commutes (built.cons sumOut.sum_right) out
          ((Safe.fixChild (scope.cons right) second (Safe.denoteOn second region)
              (Safe.fixRead second (scope.cons right) Measure.Set.univ region)).get
            reads)
          secondRead.op)
    (region : Safe.Region current) :
    ∃ reads : Reads scope (.sumCases scrutinee first second) region,
      Commutes built out
        ((Safe.fixChild scope (.sumCases scrutinee first second)
            (Safe.denoteOn (.sumCases scrutinee first second) region)
            (Safe.fixRead (.sumCases scrutinee first second) scope Measure.Set.univ region)).get
          reads)
        (KernelRead.cases (sumOut := sumOut) built named found safe firstRead secondRead).op := by
  obtain ⟨scrutineeSafe, equal⟩ := built.dropped_safe found safe region
  have omitted : scope.omits scrutinee = true := congrArg Option.isSome found
  obtain ⟨firstReads, firstMonotone, firstEqual⟩ :=
    firstCommutes (region.leftCases (Safe.meaningOn scrutinee region scrutineeSafe))
  obtain ⟨secondReads, secondMonotone, secondEqual⟩ :=
    secondCommutes (region.rightCases (Safe.meaningOn scrutinee region scrutineeSafe))
  have opened : (Safe.fixRead (.sumCases scrutinee first second) scope
      (Measure.Set.univ : Safe.Invariant state context) region).Dom := by
    have intro := Safe.fixRead_sumCases (first := first) (second := second) (scope := scope)
      (invariant := Measure.Set.univ) omitted scrutineeSafe
    rw [← Safe.meaningOn_eq_get scrutinee region scrutineeSafe] at intro
    exact intro firstReads secondReads
  have reads : Reads scope (.sumCases scrutinee first second) region :=
    StateLoop.fixChild_opened_dom_of scope _ named opened
  refine ⟨reads, fun q r below raw set measurable => ?_, fun family point => ?_⟩
  · have pointwise : ∀ selected,
        Real.ENNReal.le
          (Measure.Kernel.copair (firstRead.op q).kernel (secondRead.op q).kernel selected set)
          (Measure.Kernel.copair (firstRead.op r).kernel (secondRead.op r).kernel selected
            set) := by
      intro selected
      cases selected with
      | inl pair => exact firstMonotone q r below pair set measurable
      | inr pair => exact secondMonotone q r below pair set measurable
    exact pointwise (select inner sumOut dropped safe raw)
  rw [StateLoop.fixChild_opened_get scope _ named reads, Safe.fixRead_sumCases_get]
  have selected : select inner sumOut dropped safe (built.erase point.val) =
      Sum.elim (fun value => Sum.inl (value, built.erase point.val))
        (fun value => Sum.inr (value, built.erase point.val))
        (Space.Comparison.toAtomic sumOut (Safe.meaningOn scrutinee region scrutineeSafe point)) :=
    congrArg
      (fun tag =>
        Sum.elim (fun value => Sum.inl (value, built.erase point.val))
          (fun value => Sum.inr (value, built.erase point.val))
          (Space.Comparison.toAtomic sumOut tag))
      (equal point).symm
  show _ = Measure.Kernel.copair
      (firstRead.op ((rootView stateOut evidence o).certified family)).kernel
      (secondRead.op ((rootView stateOut evidence o).certified family)).kernel
      (select inner sumOut dropped safe (built.erase point.val))
  rw [selected]
  cases tagged : Safe.meaningOn scrutinee region scrutineeSafe point with
  | inl value =>
      have member : QuasiBorel.Hom.leftRegion (Safe.meaningOn scrutinee region scrutineeSafe)
          point := by
        show (Safe.meaningOn scrutinee region scrutineeSafe point).isLeft = true
        rw [tagged]
        rfl
      have payload : QuasiBorel.Hom.leftPayload (Safe.meaningOn scrutinee region scrutineeSafe)
            ⟨point, member⟩ = value :=
        Sum.inl.inj ((QuasiBorel.Hom.leftPayload_spec _ ⟨point, member⟩).symm.trans tagged)
      rw [QuasiBorel.SFinite.PositiveMap.cases_inside _ _ _ family point member]
      refine (firstEqual family _).trans ?_
      exact congrArg
        (fun chosen =>
          (firstRead.op ((rootView stateOut evidence o).certified family)).kernel
            (Space.Comparison.toAtomic sumOut.sum_left chosen, built.erase point.val))
        payload
  | inr value =>
      have nonmember : ¬QuasiBorel.Hom.leftRegion
          (Safe.meaningOn scrutinee region scrutineeSafe) point := by
        show ¬(Safe.meaningOn scrutinee region scrutineeSafe point).isLeft = true
        rw [tagged]
        exact Bool.false_ne_true
      have payload : QuasiBorel.Hom.rightPayload (Safe.meaningOn scrutinee region scrutineeSafe)
            ⟨point, nonmember⟩ = value :=
        Sum.inr.inj ((QuasiBorel.Hom.rightPayload_spec _ ⟨point, nonmember⟩).symm.trans tagged)
      rw [QuasiBorel.SFinite.PositiveMap.cases_outside _ _ _ family point nonmember]
      refine (secondEqual family _).trans ?_
      exact congrArg
        (fun chosen =>
          (secondRead.op ((rootView stateOut evidence o).certified family)).kernel
            (Space.Comparison.toAtomic sumOut.sum_right chosen, built.erase point.val))
        payload

/-- A kernel reading's child reads on every region, and its operator commutes
with the reading there. -/
@[trust_claim] theorem commutes {built : Built stateOut evidence scope inner}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {code : Syntax.Core.Phrase current (.code grade ty)} {out : Syntax.FirstOrder ty}
    (kernelRead : KernelRead stateOut evidence o built code out) (region : Safe.Region current) :
    ∃ reads : Reads scope code region,
      Commutes built out
        ((Safe.fixChild scope code (Safe.denoteOn code region)
            (Safe.fixRead code scope Measure.Set.univ region)).get
          reads)
        kernelRead.op := by
  induction kernelRead with
  | independent built out found safe => exact commutes_independent built out found safe region
  | call built found safe => exact commutes_call built found safe region
  | bind built named sourceRead bodyRead sourceIH bodyIH =>
      exact commutes_bind built named sourceRead bodyRead sourceIH bodyIH region
  | cases built named found safe firstRead secondRead firstIH secondIH =>
      exact commutes_cases (sumOut := _) built named found safe firstRead secondRead firstIH
        secondIH region

end KernelRead

/-! ### The recognizer and its domain -/

/-- The syntax of a kernel reading: a child `again` can be dropped from, a call
whose state `again` can be dropped from, a bind, or a case split on a
scrutinee `again` can be dropped from. A shape holds the dropped children but
not their safety. -/
@[trust_claim] inductive Shape (stateOut : Syntax.FirstOrder state)
    (evidence : Carrier.Space.FirstOrderContext context) (o : Syntax.FirstOrder result) :
    {current : Syntax.Core.Ctx} → {scope : Safe.FixScope state result context current} →
    {inner : Carrier.Space.FirstOrderContext scope.erased} → Built stateOut evidence scope inner →
    {grade : Syntax.Type.Grade} → {ty : Syntax.Type.Ty} → Syntax.Core.Phrase current (.code grade ty) →
    Syntax.FirstOrder ty → Type where
  | independent {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} {code : Syntax.Core.Phrase current (.code grade ty)}
      (out : Syntax.FirstOrder ty) {dropped : Syntax.Core.Phrase scope.erased (.code grade ty)}
      (found : Syntax.Binding.PartialRenaming.renameOption code scope.drop = some dropped) :
      Shape stateOut evidence o built code out
  | call {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {argument : Syntax.Core.Phrase current (.val state)} {dropped : Syntax.Core.Phrase scope.erased (.val state)}
      (found : Syntax.Binding.PartialRenaming.renameOption argument scope.drop = some dropped) :
      Shape stateOut evidence o built (.force (.app (.var scope.again) argument)) o
  | bind {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {first ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade} {source : Syntax.Core.Phrase current (.code left first)}
      {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
      {firstOut : Syntax.FirstOrder first} {out : Syntax.FirstOrder ty}
      (named : scope.omits (Syntax.Core.Phrase.bind source body) = false)
      (sourceShape : Shape stateOut evidence o built source firstOut)
      (bodyShape : Shape stateOut evidence o (built.cons firstOut) body out) :
      Shape stateOut evidence o built (.bind source body) out
  | cases {current : Syntax.Core.Ctx} {scope : Safe.FixScope state result context current}
      {inner : Carrier.Space.FirstOrderContext scope.erased} (built : Built stateOut evidence scope inner)
      {left right ty : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
      {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
      {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
      {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
      {sumOut : Syntax.FirstOrder (.sum left right)} {out : Syntax.FirstOrder ty}
      (named : scope.omits (Syntax.Core.Phrase.sumCases scrutinee first second) = false)
      {dropped : Syntax.Core.Phrase scope.erased (.val (.sum left right))}
      (found : Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop = some dropped)
      (firstShape : Shape stateOut evidence o (built.cons sumOut.sum_left) first out)
      (secondShape : Shape stateOut evidence o (built.cons sumOut.sum_right) second out) :
      Shape stateOut evidence o built (.sumCases scrutinee first second) out

namespace Shape

variable {stateOut : Syntax.FirstOrder state} {evidence : Carrier.Space.FirstOrderContext context}
  {o : Syntax.FirstOrder result}

/-- The semantic obligations of a shape: every dropped child, call state and
scrutinee is safe everywhere. -/
@[trust_claim] def Domain :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      {built : Built stateOut evidence scope inner} →
      {grade : Syntax.Type.Grade} →
      {ty : Syntax.Type.Ty} →
      {code : Syntax.Core.Phrase current (.code grade ty)} →
      {out : Syntax.FirstOrder ty} →
      Shape stateOut evidence o built code out →
      Prop
  | _, _, _, _, _, _, _, _, .independent (dropped := dropped) _ _ _ => Safe dropped Measure.Set.univ
  | _, _, _, _, _, _, _, _, .call (dropped := dropped) _ _ => Safe dropped Measure.Set.univ
  | _, _, _, _, _, _, _, _, .bind _ _ sourceShape bodyShape => sourceShape.Domain ∧ bodyShape.Domain
  | _, _, _, _, _, _, _, _, .cases (dropped := dropped) _ _ _ firstShape secondShape =>
      Safe dropped Measure.Set.univ ∧ firstShape.Domain ∧ secondShape.Domain

/-- The kernel reading of a shape whose domain holds. -/
@[trust_claim] noncomputable def reconstruct :
    {current : Syntax.Core.Ctx} →
      {scope : Safe.FixScope state result context current} →
      {inner : Carrier.Space.FirstOrderContext scope.erased} →
      {built : Built stateOut evidence scope inner} →
      {grade : Syntax.Type.Grade} →
      {ty : Syntax.Type.Ty} →
      {code : Syntax.Core.Phrase current (.code grade ty)} →
      {out : Syntax.FirstOrder ty} →
      (shape : Shape stateOut evidence o built code out) →
      shape.Domain →
      KernelRead stateOut evidence o built code out
  | _, _, _, _, _, _, _, _, .independent built out found, domain =>
      .independent built out found domain
  | _, _, _, _, _, _, _, _, .call built found, domain => .call built found domain
  | _, _, _, _, _, _, _, _, .bind built named sourceShape bodyShape, domain =>
      .bind built named (sourceShape.reconstruct domain.1) (bodyShape.reconstruct domain.2)
  | _, _, _, _, _, _, _, _,
      .cases (sumOut := sumOut) built named found firstShape secondShape, domain =>
      .cases (sumOut := sumOut) built named found domain.1 (firstShape.reconstruct domain.2.1)
        (secondShape.reconstruct domain.2.2)

end Shape

/-! ### The body's least law at the root -/

variable {stateOut : Syntax.FirstOrder state} {evidence : Carrier.Space.FirstOrderContext context}
  {o : Syntax.FirstOrder result}
  {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
    (.code .sfin result)}

/-- A kernel reading of a `fix` body reads it on the invariant that holds every
state and environment. -/
@[trust_claim] theorem KernelRead.fixReads
    (kernelRead : KernelRead stateOut evidence o Built.root body o) :
    Law.FixReads body (Measure.Set.univ : Safe.Invariant state context) :=
  (kernelRead.commutes _).elim fun reads _ => reads

/-- The body's kernel operator represents its operator on the invariant that
holds every state and environment, under the root view. -/
@[trust_claim] theorem KernelRead.represents
    (kernelRead : KernelRead stateOut evidence o Built.root body o) :
    QuasiBorel.SFinite.Represents (rootView stateOut evidence o) (rootView stateOut evidence o)
      (Law.fixOperator body Measure.Set.univ kernelRead.fixReads) kernelRead.op := by
  obtain ⟨_, monotone, equal⟩ := kernelRead.commutes
    (Safe.Invariant.body (result := result) (Measure.Set.univ : Safe.Invariant state context))
  refine ⟨monotone, fun family => Measure.Kernel.ext fun raw => ?_⟩
  have erased : (Built.root (stateOut := stateOut) (evidence := evidence) (result := result)).erase
        ((Safe.Invariant.entry (result := result) Measure.Set.univ)
          ((rootView stateOut evidence o).encode raw)).val = raw := by
    show (Space.Comparison.toAtomic stateOut (Space.Comparison.ofAtomic stateOut raw.1),
        FirstOrder.Values.toAtomicEnvironment evidence
          (FirstOrder.Values.ofAtomicEnvironmentHom evidence raw.2)) = raw
    rw [Space.Comparison.toAtomic_ofAtomic,
      FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment]
    rfl
  rw [rootView_apply]
  refine (equal family _).trans ?_
  rw [erased]

/-- The least law of a body's operator, read through the root view: a kernel
from raw states and outer environments. -/
@[trust_claim] noncomputable def KernelRead.leastKernel
    (kernelRead : KernelRead stateOut evidence o Built.root body o) :
    Measure.Kernel.Certified (Carrier.Space.FirstOrderContext.cons stateOut evidence).space
      o.space :=
  (rootView stateOut evidence o).certified
    (QuasiBorel.SFinite.least (Law.fixOperator body Measure.Set.univ kernelRead.fixReads))

/-- The least kernel is one step of the body's kernel operator applied to
itself. -/
@[trust_claim] theorem KernelRead.leastKernel_unfold
    (kernelRead : KernelRead stateOut evidence o Built.root body o) :
    kernelRead.leastKernel.kernel = (kernelRead.op kernelRead.leastKernel).kernel :=
  kernelRead.represents.least_unfold

/-- One more step of a represented operator's fuel lies above the fuel. -/
@[trust_claim] theorem KernelRead.fuel_le_succ
    (kernelRead : KernelRead stateOut evidence o Built.root body o) :
    (count : Nat) →
      Measure.Kernel.le (Measure.Kernel.Certified.fuel kernelRead.op count).kernel
        (Measure.Kernel.Certified.fuel kernelRead.op (count + 1)).kernel
  | 0 => Measure.Kernel.zero_le _
  | count + 1 => kernelRead.represents.monotone _ _ (kernelRead.fuel_le_succ count)

/-- The fuel of a represented operator rises with the depth. -/
@[trust_claim] theorem KernelRead.fuel_monotone
    (kernelRead : KernelRead stateOut evidence o Built.root body o) (count : Nat) :
    (extra : Nat) →
      Measure.Kernel.le (Measure.Kernel.Certified.fuel kernelRead.op count).kernel
        (Measure.Kernel.Certified.fuel kernelRead.op (count + extra)).kernel
  | 0 => Measure.Kernel.le_refl _
  | extra + 1 =>
      Measure.Kernel.le_trans (kernelRead.fuel_monotone count extra)
        (kernelRead.fuel_le_succ (count + extra))

/-- A `fix` whose initial state is safe everywhere and whose body has a kernel
reading is safe everywhere, on the invariant that holds every state and
environment. -/
@[trust_claim] theorem KernelRead.fix_safe
    (kernelRead : KernelRead stateOut evidence o Built.root body o)
    {init : Syntax.Core.Phrase context (.val state)} (initSafe : Safe init Measure.Set.univ) :
    Safe (.fix init body) Measure.Set.univ :=
  Law.fix_safe initSafe Measure.Set.univ (Safe.measurable_of_forall fun _ => trivial)
    (fun _ => trivial) kernelRead.fixReads

/-- Such a `fix` is first order. -/
@[trust_claim] theorem KernelRead.firstOrder
    (kernelRead : KernelRead stateOut evidence o Built.root body o)
    {init : Syntax.Core.Phrase context (.val state)} (initSafe : Safe init Measure.Set.univ) :
    Safe.FirstOrder.FirstOrderInterpretation evidence o (.fix init body) :=
  ⟨kernelRead.fix_safe initSafe⟩

end RePPL.Ch.Meaning.Fix.Kernel

namespace RePPL.Ch.HigherOrder

open _root_.Probability

namespace FirstOrderInterpretation

variable {Γ : Syntax.Core.Ctx} {σ τ : Syntax.Type.Ty} {e : Carrier.Space.FirstOrderContext Γ}
  {o : Syntax.FirstOrder τ} {init : Syntax.Core.Phrase Γ (.val σ)}
  {body : Syntax.Core.Phrase (σ :: .arrow σ (.thunk .sfin τ) :: Γ) (.code .sfin τ)}
  (stateOut : Syntax.FirstOrder σ)

/-- A first-order `fix`'s initial state, safe everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.initSafe
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body)) :
    Meaning.Safe init Measure.Set.univ :=
  Meaning.Safe.fix_init i.safe

/-- The raw state and outer environment a first-order `fix` starts at from a
raw environment. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.initRaw
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) : Syntax.Core.Env Carrier.Base.base (σ :: Γ) :=
  (Meaning.Space.Comparison.toAtomic stateOut
      (Meaning.Safe.Meaning.meaning init i.initSafe
        (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e ρ)),
    ρ)

@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.initRaw_measurable
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body)) :
    Measure.MeasurableMap e.space (Carrier.Space.FirstOrderContext.cons stateOut e).space
      (i.initRaw stateOut) :=
  Measure.Space.pair_measurable
    (Measure.MeasurableMap.comp (Meaning.FirstOrder.Values.toAtomic_measurable stateOut)
      (Measure.MeasurableMap.comp (Meaning.Safe.Meaning.meaning init i.initSafe).toMeasurable
        (Meaning.FirstOrder.Values.ofAtomicEnvironment_measurable e)))
    (Measure.MeasurableMap.identity _)

variable {stateOut}
  (kernelRead : Meaning.Fix.Kernel.KernelRead stateOut e o Meaning.Fix.Kernel.Built.root body o)

/-- A first-order `fix`'s kernel is its body's least kernel at the initial
state. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_view
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body)) :
    i.kernel =
      kernelRead.leastKernel.kernel.precomp (i.initRaw stateOut)
        (i.initRaw_measurable stateOut) := by
  apply Measure.Kernel.ext
  intro ρ
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq, Measure.Kernel.precomp_apply]
  show _ = (Meaning.Fix.Kernel.rootView stateOut e o).apply _ (i.initRaw stateOut ρ)
  rw [Meaning.Fix.Kernel.rootView_apply]
  have start : (Meaning.Fix.Kernel.rootView stateOut e o).encode (i.initRaw stateOut ρ) =
      Meaning.Fix.Law.fixStart i.initSafe (fun _ => trivial)
        (Meaning.Safe.Region.everywhere Γ (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) :=
    Subtype.ext (Prod.ext
      ((Meaning.Space.Comparison.ofAtomic_toAtomic stateOut _).trans
        ((Meaning.Safe.Meaning.meaning_apply _ _ _).trans (congrArg
          (fun reading : QuasiBorel.Hom (Meaning.Safe.Region.space (Measure.Set.univ : Meaning.Safe.Region Γ)) (Meaning.Space.Types.space σ) =>
            reading ⟨Meaning.FirstOrder.Values.ofAtomicEnvironmentHom e ρ, trivial⟩)
          (Meaning.Safe.meaningOn_eq_get init _ i.initSafe))))
      rfl)
  rw [start,
    ← Meaning.Fix.Law.fix_get i.safe Measure.Set.univ i.initSafe (fun _ => trivial)
      kernelRead.fixReads,
    Meaning.Safe.Meaning.meaning_apply]
  rfl

/-- A first-order `fix`'s kernel is the supremum of its body operator's fuel at
the initial state, at every measurable set. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_fuel
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) {region : Measure.Set (τ.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    i.kernel ρ region =
      Real.ENNReal.iSup (fun count =>
        (Measure.Kernel.Certified.fuel kernelRead.op count).kernel (i.initRaw stateOut ρ)
          region) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_view kernelRead i,
    Measure.Kernel.precomp_apply]
  exact kernelRead.represents.least_apply _ measurable

/-- A first-order `fix`'s kernel is one step of its body operator applied to
the body's least kernel, at the initial state. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_unfold
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body)) :
    i.kernel =
      (kernelRead.op kernelRead.leastKernel).kernel.precomp (i.initRaw stateOut)
        (i.initRaw_measurable stateOut) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_view kernelRead i,
    kernelRead.leastKernel_unfold]

/-- A first-order `fix`'s kernel lies, at the initial state, below every
kernel that one step of its body operator keeps below itself. The kernel needs
no s-finite decomposition. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_least_of_step
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body))
    (q : Measure.Kernel (Carrier.Space.FirstOrderContext.cons stateOut e).space o.space)
    (step : ∀ r : Measure.Kernel.Certified _ o.space,
      Measure.Kernel.le r.kernel q → Measure.Kernel.le (kernelRead.op r).kernel q) :
    Measure.Kernel.le i.kernel
      (q.precomp (i.initRaw stateOut) (i.initRaw_measurable stateOut)) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_view kernelRead i]
  intro ρ set measurable
  exact kernelRead.represents.least_le_of_step q step _ set measurable

/-- A first-order `fix`'s kernel lies, at the initial state, below every
decomposed pre-fixed point of its body operator. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_least_of_prefixed
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body))
    (q : Measure.Kernel.Certified (Carrier.Space.FirstOrderContext.cons stateOut e).space o.space)
    (prefixed : Measure.Kernel.le (kernelRead.op q).kernel q.kernel) :
    Measure.Kernel.le i.kernel
      (q.kernel.precomp (i.initRaw stateOut) (i.initRaw_measurable stateOut)) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_view kernelRead i]
  intro ρ set measurable
  exact kernelRead.represents.least_le_of_prefixed q prefixed _ set measurable

/-- When a monotone operator on all kernels agrees with the body operator on
decomposed kernels, a first-order `fix`'s kernel lies, at the initial state,
below each of its pre-fixed points. -/
@[trust_claim] theorem
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_least_of_total
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e o (.fix init body))
    (K : Measure.Kernel (Carrier.Space.FirstOrderContext.cons stateOut e).space o.space →
      Measure.Kernel (Carrier.Space.FirstOrderContext.cons stateOut e).space o.space)
    (monotone : ∀ a b, Measure.Kernel.le a b → Measure.Kernel.le (K a) (K b))
    (agree : ∀ r : Measure.Kernel.Certified _ o.space, (kernelRead.op r).kernel = K r.kernel)
    (q : Measure.Kernel (Carrier.Space.FirstOrderContext.cons stateOut e).space o.space)
    (prefixed : Measure.Kernel.le (K q) q) :
    Measure.Kernel.le i.kernel
      (q.precomp (i.initRaw stateOut) (i.initRaw_measurable stateOut)) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_fix_view kernelRead i]
  intro ρ set measurable
  exact kernelRead.represents.least_le_of_total K monotone agree q prefixed _ set measurable

end FirstOrderInterpretation

end RePPL.Ch.HigherOrder
