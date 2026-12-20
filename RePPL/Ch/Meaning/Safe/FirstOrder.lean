module
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.Build
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.Relation
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Arguments
meta import Trust.Claim

/-!
# First-order kernels of safe programs

A first-order program safe on every environment has a kernel between its
first-order carriers: its global meaning, embedded in the s-finite laws, read
on the carriers (`FirstOrderInterpretation.kernel`). The interpretation
carries only the safety, so its kernel is that reading of its meaning.

A kernel law takes each child's interpretation as a premise rather than
reading it off the parent's: a bind is safe where its continuation is safe on
the source's support, which says nothing of the continuation elsewhere. A pure
value, a real function's argument, or a weight is safe on every region.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.FirstOrder

open Probability

/-- A pure value's global meaning, at the environment a raw environment
carries to, carries back to the value's raw evaluation there. -/
@[trust_claim] theorem toAtomic_meaning_ofAtomic {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (value : Syntax.Core.Phrase context (.val ty)) (pure : Syntax.Core.Pure value)
    (safe : Safe value Measure.Set.univ) (raw : Syntax.Core.Env Carrier.Base.base context) :
    Space.Comparison.toAtomic result
        (Meaning.meaning value safe (FirstOrder.Values.ofAtomicEnvironmentHom environment raw)) =
      value.eval Carrier.Base.base pure raw := by
  refine (FirstOrder.Values.related_iff_toAtomic result _ _).mp ?_
  exact Relation.meaning_related value pure safe
    (FirstOrder.Values.ofAtomicEnvironmentHom environment raw) raw
    ((FirstOrder.Values.environmentsRelated_iff_toAtomicEnvironment environment _ raw).mpr
      (FirstOrder.Values.toAtomicEnvironment_ofAtomicEnvironment environment raw))

/-- A pure value's global meaning at a first-order environment carries back to
the value's raw evaluation at the environment carried back. -/
@[trust_claim] theorem toAtomic_meaning {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (value : Syntax.Core.Phrase context (.val ty)) (pure : Syntax.Core.Pure value)
    (safe : Safe value Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Space.Comparison.toAtomic result (Meaning.meaning value safe input) =
      value.eval Carrier.Base.base pure
        (FirstOrder.Values.toAtomicEnvironment environment input) := by
  have carried := toAtomic_meaning_ofAtomic environment result value pure safe
    (FirstOrder.Values.toAtomicEnvironment environment input)
  rwa [FirstOrder.Values.ofAtomicEnvironment_toAtomicEnvironment] at carried

/-- Evidence that a probabilistic program with concrete first-order inputs and
outputs is semantically well-defined everywhere, so it denotes an ordinary
measure-theoretic kernel (`FirstOrderInterpretation.kernel`) mapping each input
parameter tuple to a distribution or weighted measure over outcomes.

Packages `safe : Safe p Measure.Set.univ` alongside `FirstOrderContext Γ` and
`FirstOrder τ`. Because the structure holds only a proposition, any two
interpretations of the same program are definitionally equal, and
`kernel_property` transfers semantic laws along program equalities without
unfolding either proof. -/
structure FirstOrderInterpretation {Γ : Syntax.Core.Ctx} {g : Syntax.Type.Grade} {τ : Syntax.Type.Ty}
    (e : Carrier.Space.FirstOrderContext Γ) (o : Syntax.FirstOrder τ) (p : Syntax.Core.Code Γ g τ) where
  safe : Safe p Measure.Set.univ

namespace FirstOrderInterpretation

variable {Γ : Syntax.Core.Ctx} {g : Syntax.Type.Grade} {τ : Syntax.Type.Ty}
  {e : Carrier.Space.FirstOrderContext Γ} {o : Syntax.FirstOrder τ} {p : Syntax.Core.Code Γ g τ}

/-- The first premise of a safety that asks for one before the rest. -/
@[trust_claim] theorem witness {first : Prop} {rest : first → Prop} : (∃ held, rest held) → first
  | ⟨held, _⟩ => held

/-- The rest of a safety that asks for one premise before it. -/
@[trust_claim] theorem witnessed {first : Prop} {rest : first → Prop} (safe : ∃ held, rest held) :
    rest (witness safe) :=
  match safe with
  | ⟨_, held⟩ => held

/-- The measure-theoretic kernel denoted by a first-order generative model,
mapping each concrete parameter setting `θ` to the probability distribution
(for `Prob`) or unnormalized weighted measure (for `Measure`) produced by
running the model at `θ`.

Reads `Meaning.meaning p i.safe`, embeds it into s-finite laws, and projects it
onto the standard measurable spaces `e.space` and `o.space` as a
`Measure.Kernel e.space o.space`. -/
@[trust_claim, irreducible] noncomputable def kernel (i : FirstOrderInterpretation e o p) :
    Measure.Kernel e.space o.space :=
  FirstOrder.Values.firstOrderKernel e o
    (QuasiBorel.Hom.comp (Space.Monad.Laws.embed g (Space.Types.space τ))
      (Meaning.meaning p i.safe))

/-- At each raw environment the kernel is the meaning's measure at its grade. -/
@[trust_claim] theorem kernel_apply (i : FirstOrderInterpretation e o p)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      FirstOrder.Values.lawMeasure g o
        (Meaning.meaning p i.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) := by
  rw [kernel, FirstOrder.Values.firstOrderKernel_apply, QuasiBorel.Hom.comp_apply,
    FirstOrder.Values.lawMeasure_embed]

/-- Equal programs have one kernel, whichever interpretations read them: an
interpretation carries only its safety, a proof. -/
@[trust_claim] theorem kernel_congr {q : Syntax.Core.Code Γ g τ}
    (i : FirstOrderInterpretation e o p) (j : FirstOrderInterpretation e o q) (same : p = q) :
    i.kernel = j.kernel := by
  cases same
  rfl

/-- A kernel property transfers along a stated program equality, independently
of the interpretations' safety derivations. -/
@[trust_claim] theorem kernel_property {q : Syntax.Core.Code Γ g τ}
    (i : FirstOrderInterpretation e o p) (j : FirstOrderInterpretation e o q)
    (same : p = q) (property : Measure.Kernel e.space o.space → Prop)
    (holds : property j.kernel) : property i.kernel :=
  (congrArg property (kernel_congr i j same)).mpr holds

/-- A first-order program's kernel is s-finite: it is the kernel view of its
law family, which has one s-finite decomposition. -/
@[trust_claim] noncomputable def kernel_isSFinite (i : FirstOrderInterpretation e o p) :
    Measure.Kernel.IsSFinite i.kernel := by
  rw [kernel]
  exact QuasiBorel.SFinite.KernelView.isSFinite
    { standard := FirstOrder.Values.context_standardBorel e,
      encode := FirstOrder.Values.ofAtomicEnvironmentHom e,
      read := Space.Comparison.toAtomic o,
      read_measurable := FirstOrder.Values.toAtomic_measurable o }
    (QuasiBorel.Hom.comp (Space.Monad.Laws.embed g (Space.Types.space τ))
      (Meaning.meaning p i.safe))

/-- A probability program's kernel is a probability measure at every
environment. -/
@[trust_claim] theorem kernel_isProbability {p : Syntax.Core.Code Γ .prob τ}
    (i : FirstOrderInterpretation e o p) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    Measure.Measure.IsProbability (i.kernel ρ) := by
  rw [kernel_apply]
  exact (QuasiBorel.Probability.StandardBorel.toGiry o.standardBorel
    (QuasiBorel.Probability.map (Space.Comparison.toAtomic o) _)).property

/-- The kernel with its s-finiteness and, at the probability grade, its
normalization. -/
@[trust_claim] noncomputable def graded (i : FirstOrderInterpretation e o p) :
    Carrier.Kernel.GradedKernel e.space o.space g where
  kernel := i.kernel
  sfinite := i.kernel_isSFinite
  probability := fun same input => by
    subst same
    exact i.kernel_isProbability input

/-- Inclusion in the measure grade keeps safety. -/
@[trust_claim] theorem lift {source : Syntax.Core.Code Γ .prob τ}
    (i : FirstOrderInterpretation e o source) : FirstOrderInterpretation e o source.lift :=
  ⟨Safe.lift i.safe⟩

/-- Lifting a probability program to a measure keeps its kernel. -/
@[trust_claim] theorem kernel_lift_apply {result : Syntax.Type.Ty} {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ .prob result} (i : FirstOrderInterpretation e o (.lift source))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = (⟨i.safe.lift_body⟩ : FirstOrderInterpretation e o source).kernel ρ := by
  have read : Meaning.meaning (.lift source) i.safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) =
      QuasiBorel.SFinite.ofProbability
        (Meaning.meaning source i.safe.lift_body (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) :=
    (Meaning.meaning_apply _ _ _).trans
      ((lift_apply source i.safe _).trans (congrArg _ (Meaning.meaning_apply _ _ _).symm))
  rw [kernel_apply, kernel_apply, FirstOrder.Values.lawMeasure_eq, FirstOrder.Values.lawMeasure_eq,
    read]
  rfl

/-- A renamed first-order program is first-order at any carriers of the target
context. -/
@[trust_claim] theorem rename {Δ : Syntax.Core.Ctx} (i : FirstOrderInterpretation e o p)
    (contextMap : Syntax.Binding.Renaming Γ Δ) (target : Carrier.Space.FirstOrderContext Δ) :
    FirstOrderInterpretation target o (p.rename contextMap) :=
  ⟨Safe.rename p contextMap i.safe⟩

/-- A renamed program's kernel is the program's kernel at the environment read
back along the context map. -/
@[trust_claim] theorem kernel_rename_apply {Δ : Syntax.Core.Ctx}
    {target : Carrier.Space.FirstOrderContext Δ} {contextMap : Syntax.Binding.Renaming Γ Δ}
    (i : FirstOrderInterpretation target o (p.rename contextMap))
    (source : FirstOrderInterpretation e o p) (ρ : Syntax.Core.Env Carrier.Base.base Δ) :
    i.kernel ρ = source.kernel (contextMap.eval Carrier.Base.base ρ) := by
  rw [kernel_apply, kernel_apply]
  refine congrArg (FirstOrder.Values.lawMeasure g o) ?_
  refine (congrFun (congrArg QuasiBorel.Hom.toFun (Meaning.rename p source.safe contextMap))
      _).trans
    ?_
  exact congrArg (Meaning.meaning p source.safe)
    (FirstOrder.Values.renameEnvironment_ofAtomicEnvironment e target contextMap ρ)

/-- Renaming reads the original kernel at the renamed environment. -/
@[trust_claim] theorem kernel_rename {Δ : Syntax.Core.Ctx} (source : FirstOrderInterpretation e o p)
    (contextMap : Syntax.Binding.Renaming Γ Δ) (target : Carrier.Space.FirstOrderContext Δ)
    (ρ : Syntax.Core.Env Carrier.Base.base Δ) :
    (source.rename contextMap target).kernel ρ =
      source.kernel (contextMap.eval Carrier.Base.base ρ) :=
  kernel_rename_apply _ source ρ

/-- Substitution of values safe everywhere keeps safety. -/
@[trust_claim] theorem subst {Δ : Syntax.Core.Ctx} (i : FirstOrderInterpretation e o p)
    (target : Carrier.Space.FirstOrderContext Δ)
    (substitution : RePPL.Ch.Syntax.Binding.Substitution Γ Δ)
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Safe (substitution boundVar) Measure.Set.univ) :
    FirstOrderInterpretation target o (p.subst substitution) :=
  ⟨Safe.subst p substitution images i.safe⟩

/-- A call at arguments safe everywhere keeps safety. -/
theorem call {Δ : Syntax.Core.Ctx} (i : FirstOrderInterpretation e o p)
    (target : Carrier.Space.FirstOrderContext Δ)
    (arguments : RePPL.Ch.Syntax.Binding.Assignment Δ Γ)
    (images : AssignmentSafe arguments Measure.Set.univ) :
    FirstOrderInterpretation target o (p.call arguments) :=
  i.subst target arguments.substitution images

/-- A substituted program's kernel is the program's kernel at the environment
its pure images evaluate to. -/
@[trust_claim] theorem kernel_subst_apply {Δ : Syntax.Core.Ctx}
    {target : Carrier.Space.FirstOrderContext Δ}
    {substitution : RePPL.Ch.Syntax.Binding.Substitution Γ Δ}
    (i : FirstOrderInterpretation target o (p.subst substitution))
    (source : FirstOrderInterpretation e o p)
    (pure : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Syntax.Core.Pure (substitution boundVar))
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Safe (substitution boundVar) Measure.Set.univ)
    (ρ : Syntax.Core.Env Carrier.Base.base Δ) :
    i.kernel ρ = source.kernel (substitution.eval Carrier.Base.base pure ρ) := by
  rw [kernel_apply, kernel_apply]
  refine congrArg (FirstOrder.Values.lawMeasure g o)
    (Meaning.subst_at p source.safe substitution images i.safe _ _ fun boundVar => ?_)
  have read : boundVar.get Carrier.Base.base (substitution.eval Carrier.Base.base pure ρ) =
      (substitution boundVar).eval Carrier.Base.base (pure boundVar) ρ := by
    simp only [RePPL.Ch.Syntax.Binding.Substitution.eval, Syntax.Core.Var.get_tabulate]
  rw [FirstOrder.Values.lookup_ofAtomicEnvironment, read,
    ← toAtomic_meaning_ofAtomic target (Carrier.Space.FirstOrderContext.lookup e boundVar)
      (substitution boundVar) (pure boundVar) (images boundVar) ρ,
    Space.Comparison.ofAtomic_toAtomic]

/-- A called program's kernel is the program's kernel at the environment its
pure arguments evaluate to. -/
theorem kernel_call_apply {Δ : Syntax.Core.Ctx} {target : Carrier.Space.FirstOrderContext Δ}
    {arguments : RePPL.Ch.Syntax.Binding.Assignment Δ Γ}
    (i : FirstOrderInterpretation target o (p.call arguments))
    (source : FirstOrderInterpretation e o p)
    (pure : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var Γ ty),
      Syntax.Core.Pure (arguments.get boundVar))
    (images : AssignmentSafe arguments Measure.Set.univ) (ρ : Syntax.Core.Env Carrier.Base.base Δ) :
    i.kernel ρ =
      source.kernel (RePPL.Ch.Syntax.Binding.Substitution.eval Carrier.Base.base
        arguments.substitution pure ρ) :=
  kernel_subst_apply i source pure images ρ

/-- Sequencing two first-order programs is first-order: a bind is safe where
both parts are safe everywhere. -/
@[trust_claim] theorem bind {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    {a : Syntax.FirstOrder first} {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ left first} {body : Syntax.Core.Code (first :: Γ) right result}
    (s : FirstOrderInterpretation e a source)
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body) :
    FirstOrderInterpretation e o (.bind source body) :=
  ⟨Meaning.bind_safe source body s.safe (safe_restrict body (fun _ _ => trivial) k.safe)⟩

/-- A bind's source is safe wherever the bind is. -/
@[trust_claim] theorem source {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    {a : Syntax.FirstOrder first} {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ left first} {body : Syntax.Core.Code (first :: Γ) right result}
    (i : FirstOrderInterpretation e o (.bind source body)) : FirstOrderInterpretation e a source :=
  ⟨witness (bind_safe_witness i.safe)⟩

/-- A bind's kernel is its source's kernel bound through its body's kernel at
the same environment, at any grades of the two parts. -/
@[trust_claim] theorem kernel_bind_apply {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} (a : Syntax.FirstOrder first) {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ left first} {body : Syntax.Core.Code (first :: Γ) right result}
    (i : FirstOrderInterpretation e o (.bind source body))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      ((i.source (a := a)).kernel ρ).bind (k.kernel.precomp (fun value => (value, ρ))
        (Measure.Space.pair_measurable (Measure.MeasurableMap.identity a.space)
          (Measure.MeasurableMap.constant a.space e.space ρ))) := by
  rw [kernel_apply, kernel_apply, FirstOrder.Values.lawMeasure_eq, FirstOrder.Values.lawMeasure_eq,
    Meaning.bind_embed_everywhere source body i.safe (witness (bind_safe_witness i.safe)) k.safe,
    QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind]
  refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
  refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun point => ?_)
  refine Eq.trans ?_ (kernel_apply k (Space.Comparison.toAtomic a point, ρ)).symm
  refine Eq.trans ?_ (FirstOrder.Values.lawMeasure_eq right o _).symm
  exact congrArg
    (fun value =>
      (Space.Monad.Laws.embed right (Space.Types.space result)
          (Meaning.meaning body k.safe
            (value, FirstOrder.Values.ofAtomicEnvironmentHom e ρ))).val.map
        (Space.Comparison.toAtomic o) (FirstOrder.Values.toAtomic_measurable o))
    (Space.Comparison.ofAtomic_toAtomic a point).symm

/-- The bind equation at the interpretation built from its two parts. -/
@[trust_claim] theorem kernel_bind {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    {a : Syntax.FirstOrder first} {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ left first} {body : Syntax.Core.Code (first :: Γ) right result}
    (s : FirstOrderInterpretation e a source)
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    (s.bind k).kernel ρ =
      (s.kernel ρ).bind (k.kernel.precomp (fun value => (value, ρ))
        (Measure.Space.pair_measurable (Measure.MeasurableMap.identity a.space)
          (Measure.MeasurableMap.constant a.space e.space ρ))) :=
  kernel_bind_apply a (s.bind k) k ρ

/-- A return of a pure value is first-order. -/
@[trust_claim] theorem ret {result : Syntax.Type.Ty} {o : Syntax.FirstOrder result}
    {value : Syntax.Core.Phrase Γ (.val result)} (pure : Syntax.Core.Pure value) :
    FirstOrderInterpretation e o (.ret value) :=
  ⟨Safe.ret (Safe.of_pure pure _)⟩

/-- A return's kernel is the point mass at its value, read on the first-order
carrier. -/
@[trust_claim] theorem kernel_ret_apply {result : Syntax.Type.Ty} {o : Syntax.FirstOrder result}
    {value : Syntax.Core.Phrase Γ (.val result)} (i : FirstOrderInterpretation e o (.ret value))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      Measure.Measure.dirac o.space
        (Space.Comparison.toAtomic o
          (Meaning.meaning value i.safe.ret_value
            (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))) := by
  rw [kernel_apply, FirstOrder.Values.lawMeasure_eq,
    Rules.ret_everywhere_of value i.safe i.safe.ret_value, Space.Laws.embed_unit,
    QuasiBorel.SFinite.pure_val, Measure.Measure.map_dirac]

/-- A return's kernel is the point mass at its value's raw evaluation. -/
@[trust_claim] theorem kernel_ret_eval {result : Syntax.Type.Ty} {o : Syntax.FirstOrder result}
    {value : Syntax.Core.Phrase Γ (.val result)} (pure : Syntax.Core.Pure value)
    (i : FirstOrderInterpretation e o (.ret value)) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.Measure.dirac o.space (value.eval Carrier.Base.base pure ρ) :=
  (kernel_ret_apply i ρ).trans (congrArg (Measure.Measure.dirac o.space)
    (toAtomic_meaning_ofAtomic e o value pure i.safe.ret_value ρ))

/-- Binding into the return of a pure value pushes the source's kernel forward
along the value's raw evaluation, with the environment kept beneath it. -/
@[trust_claim] theorem kernel_bind_ret {grade : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (a : Syntax.FirstOrder first) {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ grade first}
    {value : Syntax.Core.Phrase (first :: Γ) (.val result)} (pure : Syntax.Core.Pure value)
    (i : FirstOrderInterpretation e o (.bind source (.ret value)))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o (.ret value))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (measurable : Measure.MeasurableMap a.space o.space
      (fun point => value.eval Carrier.Base.base pure (point, ρ))) :
    i.kernel ρ =
      ((i.source (a := a)).kernel ρ).map (fun point => value.eval Carrier.Base.base pure (point, ρ))
        measurable := by
  rw [kernel_bind_apply a i k ρ]
  refine Eq.trans ?_ (Measure.Measure.bind_deterministic _ _ measurable)
  refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun point => ?_)
  exact kernel_ret_eval pure k (point, ρ)

/-- Binding a source whose kernel is a point mass at one environment runs the
body at that point beside the environment. -/
@[trust_claim] theorem kernel_bind_point {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} (a : Syntax.FirstOrder first) {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ left first} {body : Syntax.Core.Code (first :: Γ) right result}
    (i : FirstOrderInterpretation e o (.bind source body))
    (sourceMeaning : FirstOrderInterpretation e a source)
    (bodyMeaning : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body)
    {ρ : Syntax.Core.Env Carrier.Base.base Γ} {value : first.denote Carrier.Base.base}
    (law : sourceMeaning.kernel ρ = Measure.Measure.dirac a.space value) :
    i.kernel ρ = bodyMeaning.kernel (value, ρ) := by
  refine (kernel_bind_apply a i bodyMeaning ρ).trans ?_
  have point : (i.source (a := a)).kernel ρ = Measure.Measure.dirac a.space value := law
  rw [point]
  refine (Measure.Measure.dirac_bind _ _).trans ?_
  rw [Measure.Kernel.precomp_apply]

/-- Sequencing a returned pure value runs the continuation at that value. -/
@[trust_claim] theorem kernel_ret_bind {right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (a : Syntax.FirstOrder first) {o : Syntax.FirstOrder result}
    {value : Syntax.Core.Phrase Γ (.val first)} {body : Syntax.Core.Code (first :: Γ) right result}
    (pure : Syntax.Core.Pure value) (i : FirstOrderInterpretation e o (.bind (.ret value) body))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = k.kernel (value.eval Carrier.Base.base pure ρ, ρ) :=
  kernel_bind_point a i i.source k (kernel_ret_eval pure _ ρ)

/-- Binding into a return maps the source's kernel through the returned value. -/
@[trust_claim] theorem kernel_map_apply {grade : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    (a : Syntax.FirstOrder first) {o : Syntax.FirstOrder result}
    {source : Syntax.Core.Code Γ grade first}
    {value : Syntax.Core.Phrase (first :: Γ) (.val result)}
    (i : FirstOrderInterpretation e o (.bind source (.ret value)))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o (.ret value))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    {region : Measure.Set (result.denote Carrier.Base.base)}
    (measurable : o.space.Measurable region) :
    i.kernel ρ region =
      Measure.lintegral ((i.source (a := a)).kernel ρ) (fun point =>
        Measure.Measure.dirac o.space
          (Space.Comparison.toAtomic o
            (Meaning.meaning value k.safe.ret_value
              (FirstOrder.Values.ofAtomicEnvironmentHom (Carrier.Space.FirstOrderContext.cons a e)
                (point, ρ))))
          region) := by
  rw [kernel_bind_apply a i k ρ, Measure.Measure.bind_apply _ _ measurable]
  refine congrArg (Measure.lintegral _) (funext fun point => ?_)
  rw [Measure.Kernel.precomp_apply, kernel_ret_apply]

@[trust_claim] theorem ret_unary {argument result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp argument result) {o : Syntax.FirstOrder result}
    {value : Syntax.Core.Val Γ argument} (pure : Syntax.Core.Pure value) :
    FirstOrderInterpretation e o (.ret (.unary op value)) :=
  ret pure

@[trust_claim] theorem kernel_ret_unary_eval {argument result : Syntax.Type.Ty}
    (op : Syntax.Core.UnaryOp argument result) {value : Syntax.Core.Val Γ argument}
    {o : Syntax.FirstOrder result} (pure : Syntax.Core.Pure value)
    (i : FirstOrderInterpretation e o (.ret (.unary op value)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      Measure.Measure.dirac o.space
        (op.eval Carrier.Base.base (value.eval Carrier.Base.base pure ρ)) := by
  simpa only [phrase_eval] using (kernel_ret_eval (value := .unary op value) pure i ρ)

@[trust_claim] theorem kernel_ret_unary_bind {argument first result : Syntax.Type.Ty}
    {right : Syntax.Type.Grade} (op : Syntax.Core.UnaryOp argument first)
    (a : Syntax.FirstOrder first) {o : Syntax.FirstOrder result}
    {value : Syntax.Core.Val Γ argument} {body : Syntax.Core.Code (first :: Γ) right result}
    (pure : Syntax.Core.Pure value)
    (i : FirstOrderInterpretation e o (.bind (.ret (.unary op value)) body))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = k.kernel (op.eval Carrier.Base.base (value.eval Carrier.Base.base pure ρ), ρ) :=
  kernel_bind_point a i i.source k (kernel_ret_unary_eval op pure _ ρ)

@[trust_claim] theorem kernel_ret_nullary_eval {result : Syntax.Type.Ty}
    (op : Syntax.Core.NullaryOp result) {o : Syntax.FirstOrder result}
    (i : FirstOrderInterpretation e o (.ret (.nullary op)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.Measure.dirac o.space (op.eval Carrier.Base.base) := by
  simpa only [phrase_eval] using (kernel_ret_eval (value := .nullary op) rfl i ρ)

@[trust_claim] theorem kernel_exp_apply {value : Syntax.Core.Val Γ (.real .all)}
    (pure : Syntax.Core.Pure value) {o : Syntax.FirstOrder (.real .all)}
    (i : FirstOrderInterpretation e o (.ret (.widen rfl (.exp value))))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      Measure.Measure.dirac o.space
        ⟨Probability.Analysis.exp (value.eval Carrier.Base.base pure ρ).val, True.intro⟩ := by
  have computed : Syntax.Core.Pure (Syntax.Core.Phrase.widen (d := .positive) (e := .all) rfl
    (Syntax.Core.Phrase.exp value)) := by
    change Syntax.Core.Pure value
    exact pure
  simpa only [phrase_eval, Syntax.Core.UnaryOp.eval, Carrier.Base.base] using (kernel_ret_eval
    (value := .widen (d := .positive) (e := .all) rfl (.exp value)) computed i ρ)

@[trust_claim] theorem kernel_pi_apply {o : Syntax.FirstOrder (.real .all)}
    (i : FirstOrderInterpretation e o (.ret (.widen rfl .pi)))
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.Measure.dirac o.space ⟨Probability.Analysis.pi, True.intro⟩ := by
  simpa only [phrase_eval, Syntax.Core.UnaryOp.eval, Syntax.Core.NullaryOp.eval,
    Carrier.Base.base] using (kernel_ret_eval (value := .widen (d := .positive) (e := .all) rfl .pi)
    rfl i ρ)

@[trust_claim] theorem kernel_exp_bind {right : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {value : Syntax.Core.Val Γ (.real .all)}
    {body : Syntax.Core.Code (.real .all :: Γ) right result} {o : Syntax.FirstOrder result}
    (pure : Syntax.Core.Pure value)
    (i : FirstOrderInterpretation e o (.bind (.ret (.widen rfl (.exp value))) body))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons (.real .all) e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      k.kernel
        (⟨Probability.Analysis.exp (value.eval Carrier.Base.base pure ρ).val, True.intro⟩, ρ) :=
  kernel_bind_point (.real .all) i i.source k (kernel_exp_apply pure _ ρ)

@[trust_claim] theorem kernel_pi_bind {right : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Code (.real .all :: Γ) right result} {o : Syntax.FirstOrder result}
    (i : FirstOrderInterpretation e o (.bind (.ret (.widen rfl .pi)) body))
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons (.real .all) e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = k.kernel (⟨Probability.Analysis.pi, True.intro⟩, ρ) :=
  kernel_bind_point (.real .all) i i.source k (kernel_pi_apply _ ρ)

/-- A score of a pure weight is first-order. -/
@[trust_claim] theorem score {weight : Syntax.Core.Phrase Γ (.val (.real .nonneg))}
    (pure : Syntax.Core.Pure weight) :
    FirstOrderInterpretation e Syntax.FirstOrder.unit (.score weight) :=
  ⟨Safe.score (Safe.of_pure pure _)⟩

/-- A score's kernel is the unit point mass weighted by the score's value. -/
@[trust_claim] theorem kernel_score_apply {weight : Syntax.Core.Phrase Γ (.val (.real .nonneg))}
    (i : FirstOrderInterpretation e Syntax.FirstOrder.unit (.score weight))
    (pure : Syntax.Core.Pure weight) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      Measure.Measure.smul (Real.ENNReal.finite (weight.eval Carrier.Base.base pure ρ))
        (Measure.Measure.dirac Syntax.FirstOrder.unit.space ()) := by
  have equal : Meaning.meaning weight i.safe.score_weight
        (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) = weight.eval Carrier.Base.base pure ρ :=
    toAtomic_meaning_ofAtomic e (Syntax.FirstOrder.real .nonneg) weight pure i.safe.score_weight ρ
  rw [kernel_apply, FirstOrder.Values.lawMeasure_eq,
    Rules.score_apply weight i.safe i.safe.score_weight]
  change (Space.Primitive.scoreValue (Meaning.meaning weight i.safe.score_weight
    (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))).val.map _ _ = _
  rw [Space.Primitive.scoreValue_apply, QuasiBorel.SFinite.map_val, QuasiBorel.SFinite.score_val,
    Measure.Measure.map_smul, Measure.Measure.map_dirac, Measure.Measure.map_smul,
    Measure.Measure.map_dirac, equal]
  rfl

theorem require {ty : Syntax.Type.Ty} {o : Syntax.FirstOrder ty}
    (requirement : Syntax.Core.ExecutionRequirement ty) {value : Syntax.Core.Val Γ ty}
    (pure : Syntax.Core.Pure value) :
    FirstOrderInterpretation e o (Syntax.Core.Code.require requirement value) :=
  ⟨Safe.require requirement (Safe.of_pure pure _)⟩

theorem kernel_require_apply {ty : Syntax.Type.Ty} {o : Syntax.FirstOrder ty}
    (requirement : Syntax.Core.ExecutionRequirement ty) {value : Syntax.Core.Val Γ ty}
    (i : FirstOrderInterpretation e o (Syntax.Core.Code.require requirement value))
    (pure : Syntax.Core.Pure value) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.Measure.dirac o.space (value.eval Carrier.Base.base pure ρ) := by
  let returned : FirstOrderInterpretation e o (.ret value) :=
    ⟨Safe.ret i.safe.prim_arguments.argsCons_first⟩
  calc
    i.kernel ρ = returned.kernel ρ := by
      rw [kernel_apply, kernel_apply]
      exact congrArg (FirstOrder.Values.lawMeasure .prob o)
        ((Rules.require_everywhere_of requirement value i.safe i.safe.prim_arguments.argsCons_first
            _).trans
          (Rules.ret_everywhere_of value returned.safe i.safe.prim_arguments.argsCons_first _).symm)
    _ = _ := kernel_ret_eval pure returned ρ

/-- The Uniform primitive is first-order. -/
@[trust_claim] theorem uniform {o : Syntax.FirstOrder (.real .unitInterval)} :
    FirstOrderInterpretation e o Syntax.Core.Uniform :=
  ⟨Safe.prim .uniform Safe.argsNil⟩

/-- The Uniform primitive's kernel is the uniform law on the unit interval. -/
@[trust_claim] theorem kernel_uniform_apply {o : Syntax.FirstOrder (.real .unitInterval)}
    (i : FirstOrderInterpretation e o Syntax.Core.Uniform)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) : i.kernel ρ = Measure.Real.uniform01 := by
  have read : Meaning.meaning Syntax.Core.Uniform i.safe
        (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) =
      Space.Primitive.primitiveValue .uniform
        (Meaning.meaning (Syntax.Core.Phrase.argsNil (context := Γ)) Safe.argsNil
          (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) :=
    Rules.prim_apply .uniform .argsNil i.safe Safe.argsNil _
  rw [kernel_apply, FirstOrder.Values.lawMeasure_eq, read]
  exact Space.Primitive.uniformLaw_toGiry

/-- A program the builder reconstructs with nothing left to supply is first
order at every first-order result type. -/
@[trust_claim] theorem ofBuildable (e : Carrier.Space.FirstOrderContext Γ) (o : Syntax.FirstOrder τ)
    (p : Syntax.Core.Code Γ g τ) (buildable : FirstOrder.Buildable.Buildable p := by rfl) :
    FirstOrderInterpretation e o p :=
  ⟨Safe.build p o buildable⟩

/-- A `vmap`'s tensor is safe wherever the `vmap` is. -/
@[trust_claim] theorem vmap_values_safe {shape : Syntax.Type.Shape}
    {argument result : Syntax.Type.Ty}
    {values : Syntax.Core.Phrase Γ (.val (.tensor shape argument))}
    {body : Syntax.Core.Code (argument :: Γ) g result} {region : Region Γ}
    (safe : Safe (Syntax.Core.Phrase.vmap values body) region) : Safe values region :=
  safe.vmap_values

/-- A `vmap`'s body is safe on the lanes of its tensor. -/
@[trust_claim] theorem vmap_body_safe {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {values : Syntax.Core.Phrase Γ (.val (.tensor shape argument))}
    {body : Syntax.Core.Code (argument :: Γ) g result} {region : Region Γ}
    (safe : Safe (Syntax.Core.Phrase.vmap values body) region) :
    Safe body (region.lanes (meaningOn values region (vmap_values_safe safe))) :=
  safe.vmap_body

/-- Reading one entry of a pure tensor beside its environment is measurable. -/
@[trust_claim] theorem entry_measurable {shape : Syntax.Type.Shape} {argument : Syntax.Type.Ty}
    (a : Syntax.FirstOrder argument) {values : Syntax.Core.Phrase Γ (.val (.tensor shape argument))}
    (pure : Syntax.Core.Pure values) (safe : Safe values Measure.Set.univ)
    (index : Syntax.Type.Shape.Index shape) :
    Measure.MeasurableMap e.space (Carrier.Space.FirstOrderContext.cons a e).space (fun ρ =>
      ((values.eval Carrier.Base.base pure ρ index, ρ) : Syntax.Core.Env Carrier.Base.base
        (argument :: Γ))) := by
  have read : (fun ρ => values.eval Carrier.Base.base pure ρ) =
      fun ρ =>
        Space.Comparison.toAtomic (Syntax.FirstOrder.tensor shape a)
          (Meaning.meaning values safe (FirstOrder.Values.ofAtomicEnvironmentHom e ρ)) :=
    funext fun ρ =>
      (toAtomic_meaning_ofAtomic e (Syntax.FirstOrder.tensor shape a) values pure safe ρ).symm
  have tensorMeasurable : Measure.MeasurableMap e.space (Syntax.FirstOrder.tensor shape a).space
      (fun ρ => values.eval Carrier.Base.base pure ρ) := by
    rw [read]
    exact Measure.MeasurableMap.comp
      (FirstOrder.Values.toAtomic_measurable (Syntax.FirstOrder.tensor shape a))
      (Measure.MeasurableMap.comp (Meaning.meaning values safe).toMeasurable
        (FirstOrder.Values.ofAtomicEnvironment_measurable e))
  intro region measurable
  exact Measure.Space.pair_measurable
    (Measure.MeasurableMap.comp
      (Measure.Space.coordinate_measurable (fun _ : Syntax.Type.Shape.Index shape => a.space) index)
      tensorMeasurable)
    (Measure.MeasurableMap.identity e.space) measurable

/-- A `vmap` of a first-order body over a pure tensor is first-order. -/
@[trust_claim] theorem vmap {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    (a : Syntax.FirstOrder argument) {o : Syntax.FirstOrder result}
    {values : Syntax.Core.Phrase Γ (.val (.tensor shape argument))}
    {body : Syntax.Core.Code (argument :: Γ) g result} (valuesPure : Syntax.Core.Pure values)
    (bodyMeaning : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body) :
    FirstOrderInterpretation e (Syntax.FirstOrder.tensor shape o) (.vmap values body) :=
  ⟨Safe.vmap (Safe.of_pure valuesPure _) (safe_restrict body (fun _ _ => trivial) bodyMeaning.safe)⟩

/-- A `vmap`'s kernel is the product, over the shape, of the body's kernel read
at each entry of the tensor beside the environment. -/
@[trust_claim] theorem kernel_vmap_apply {shape : Syntax.Type.Shape}
    {argument result : Syntax.Type.Ty} (a : Syntax.FirstOrder argument)
    {o : Syntax.FirstOrder result} {values : Syntax.Core.Phrase Γ (.val (.tensor shape argument))}
    {body : Syntax.Core.Code (argument :: Γ) g result}
    (i : FirstOrderInterpretation e (Syntax.FirstOrder.tensor shape o) (.vmap values body))
    (bodyMeaning : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons a e) o body)
    (valuesPure : Syntax.Core.Pure values) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      (Carrier.Kernel.GradedKernel.product shape fun index =>
          bodyMeaning.graded.precomp
            (fun ρ => (values.eval Carrier.Base.base valuesPure ρ index, ρ))
            (entry_measurable (e := e) a valuesPure (vmap_values_safe i.safe) index)).kernel
        ρ := by
  rw [kernel_apply, FirstOrder.Values.lawMeasure_eq,
    Values.vmap_apply values body i.safe (vmap_values_safe i.safe) bodyMeaning.safe,
    Space.Laws.embed_map, QuasiBorel.SFinite.map_val, Measure.Measure.map_comp,
    Space.Laws.embed_product]
  refine FirstOrder.ProductRead.product_entries_read (FirstOrder.Values.toAtomic_measurable o) _ ρ _
    _ _ fun index => ?_
  have entry : Space.Comparison.toAtomic a
        (Meaning.meaning values (vmap_values_safe i.safe)
          (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) index) =
      values.eval Carrier.Base.base valuesPure ρ index :=
    congrFun
      (toAtomic_meaning_ofAtomic e (Syntax.FirstOrder.tensor _ a) values valuesPure
        (vmap_values_safe i.safe) ρ)
      index
  refine (FirstOrder.Values.lawMeasure_eq _ o
      (Space.Tensor.vmapFactor (Meaning.meaning values (vmap_values_safe i.safe))
        (Meaning.meaning body bodyMeaning.safe) index
        (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))).symm.trans
    ?_
  change _ = bodyMeaning.kernel (values.eval Carrier.Base.base valuesPure ρ index, ρ)
  rw [kernel_apply, ← entry]
  change _ = FirstOrder.Values.lawMeasure g o (Meaning.meaning body bodyMeaning.safe
    (Space.Comparison.ofAtomic a (Space.Comparison.toAtomic a (Meaning.meaning values (vmap_values_safe i.safe) (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) index)),
      FirstOrder.Values.ofAtomicEnvironmentHom e ρ))
  rw [Space.Comparison.ofAtomic_toAtomic]
  rfl

/-- A case split on a pure scrutinee, with both branches first-order, is
first-order. -/
@[trust_claim] theorem sumCases {left right : Syntax.Type.Ty} (l : Syntax.FirstOrder left)
    (r : Syntax.FirstOrder right) {scrutinee : Syntax.Core.Phrase Γ (.val (.sum left right))}
    {first : Syntax.Core.Code (left :: Γ) g τ} {second : Syntax.Core.Code (right :: Γ) g τ}
    (pure : Syntax.Core.Pure scrutinee)
    (a : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons l e) o first)
    (b : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons r e) o second) :
    FirstOrderInterpretation e o (.sumCases scrutinee first second) :=
  ⟨Safe.sumCases (Safe.of_pure pure _) (safe_restrict first (fun _ _ => trivial) a.safe)
      (safe_restrict second (fun _ _ => trivial) b.safe)⟩

/-- A case split's kernel is the selected branch's kernel at the case's value
beside the environment. The other branch contributes nothing. -/
@[trust_claim] theorem kernel_sumCases_apply {left right : Syntax.Type.Ty}
    (l : Syntax.FirstOrder left) (r : Syntax.FirstOrder right)
    {scrutinee : Syntax.Core.Phrase Γ (.val (.sum left right))}
    {first : Syntax.Core.Code (left :: Γ) g τ} {second : Syntax.Core.Code (right :: Γ) g τ}
    (i : FirstOrderInterpretation e o (.sumCases scrutinee first second))
    (firstMeaning : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons l e) o first)
    (secondMeaning : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons r e) o second)
    (pure : Syntax.Core.Pure scrutinee) (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      Sum.elim (fun value => firstMeaning.kernel (value, ρ))
        (fun value => secondMeaning.kernel (value, ρ))
        (scrutinee.eval Carrier.Base.base pure ρ) := by
  rw [kernel_apply,
    Meaning.sumCases_everywhere scrutinee first second i.safe i.safe.sumCases_scrutinee
      firstMeaning.safe secondMeaning.safe,
    ← toAtomic_meaning_ofAtomic e (Syntax.FirstOrder.sum l r) scrutinee pure
      i.safe.sumCases_scrutinee ρ,
    Space.Operations.sumCases_apply]
  generalize Meaning.meaning scrutinee i.safe.sumCases_scrutinee (FirstOrder.Values.ofAtomicEnvironmentHom e ρ) = value
  cases value with
  | inl value =>
      show _ = firstMeaning.kernel (Space.Comparison.toAtomic l value, ρ)
      rw [kernel_apply]
      change _ = FirstOrder.Values.lawMeasure g o (Meaning.meaning first firstMeaning.safe
        (Space.Comparison.ofAtomic l (Space.Comparison.toAtomic l value), FirstOrder.Values.ofAtomicEnvironmentHom e ρ))
      rw [Space.Comparison.ofAtomic_toAtomic]
  | inr value =>
      show _ = secondMeaning.kernel (Space.Comparison.toAtomic r value, ρ)
      rw [kernel_apply]
      change _ = FirstOrder.Values.lawMeasure g o (Meaning.meaning second secondMeaning.safe
        (Space.Comparison.ofAtomic r (Space.Comparison.toAtomic r value), FirstOrder.Values.ofAtomicEnvironmentHom e ρ))
      rw [Space.Comparison.ofAtomic_toAtomic]

/-- A superposition is first order when its body is, beside every inhabitant of
the index. -/
@[trust_claim] theorem superpose {index : Syntax.Type.Ty} (countable : Syntax.Core.Key index)
    {body : Syntax.Core.Code (index :: Γ) .sfin τ}
    (k : FirstOrderInterpretation (Carrier.Space.FirstOrderContext.cons countable.firstOrder e) o
      body) : FirstOrderInterpretation e o (.superpose countable body) :=
  ⟨Safe.superpose countable (safe_restrict body (fun _ _ => trivial) k.safe)⟩

/-- A superposition's kernel is the countable sum of the body's kernel at every
inhabitant of the index beside the environment. A natural the enumeration
refuses contributes the zero measure. -/
@[trust_claim] theorem kernel_superpose_apply {index : Syntax.Type.Ty}
    (countable : Syntax.Core.Key index) {body : Syntax.Core.Code (index :: Γ) .sfin τ}
    (i : FirstOrderInterpretation e o (.superpose countable body))
    (bodyMeaning : FirstOrderInterpretation
      (Carrier.Space.FirstOrderContext.cons countable.firstOrder e) o body)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ = Measure.Measure.sum fun position =>
      match (countable.enumeration Carrier.Base.base).decode position with
      | some value => bodyMeaning.kernel (value, ρ)
      | none => Measure.Measure.zero o.space := by
  rw [kernel_apply, Meaning.superpose_everywhere countable body i.safe bodyMeaning.safe]
  show (QuasiBorel.SFinite.map (Space.Comparison.toAtomic o)
        (Space.Countable.superposeValue countable (Meaning.meaning body bodyMeaning.safe)
          (FirstOrder.Values.ofAtomicEnvironmentHom e ρ))).val.map
      (fun value => value) (FirstOrder.Values.read_measurable o) = _
  rw [Space.Countable.superposeValue_apply, QuasiBorel.SFinite.map_sum,
    QuasiBorel.SFinite.Law.sum_val, Measure.Measure.map_sum]
  apply congrArg Measure.Measure.sum
  funext position
  cases (countable.enumeration Carrier.Base.base).decode position with
  | none =>
      dsimp only
      rw [QuasiBorel.SFinite.map_zero, QuasiBorel.SFinite.zero_val, Measure.Measure.map_zero]
  | some value =>
      dsimp only
      rw [kernel_apply]
      rfl

end FirstOrderInterpretation

end RePPL.Ch.Meaning.Safe.FirstOrder
