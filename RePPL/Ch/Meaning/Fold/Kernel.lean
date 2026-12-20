module

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Fold.Rule
public import RePPL.Ch.Surface.Derived.ListLaw
public import RePPL.Ch.Meaning.Fold.SimulateKernel
public import Probability.Measure.Kernel.FoldList
meta import Trust.Claim

@[expose] public section

/-!
# The first-order kernel of a fold everywhere

`foldM_embed` (Safe/Fold.lean) reads a fold safe everywhere as its initial
law bound against `Fold.rest`, the ordered quasi-Borel kernel of its step's
global meaning. A first-order fold also has a kernel on measurable carriers,
and `FirstOrderInterpretation.kernel_foldM` states it there: the initial
program's kernel bound against `Kernel.foldList`, the ordered kernel of the
step's first-order kernel at each element of the evaluated list. The list is a
value of the program, read by its raw evaluation at each environment, so one
statement covers every list.

The proof carries the ordered kernel through `toAtomic` one element at a time,
as `kernel_bind_apply` (Safe/FirstOrder.lean) does for one bind.
-/

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Probability

namespace FirstOrderInterpretation

variable {Γ : Syntax.Core.Ctx} {g : Syntax.Type.Grade} {state element : Syntax.Type.Ty}
  {e : Carrier.Space.FirstOrderContext Γ} {os : Syntax.FirstOrder state}
  {ec : Carrier.Space.FirstOrderContext (element :: state :: Γ)}
  {step : Syntax.Core.Code (element :: state :: Γ) g state}

/-! The step's carriers are read off its context evidence `ec`: `ec.1` is the
element's carrier and `ec.2.2` the environment's. Carrier evidence is a
proposition, so these agree with any other evidence for the same types. -/

/-- A fold step's first-order kernel of the state at one element, with the
environment held fixed. -/
@[trust_claim] noncomputable def
    _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.stepKernelAt
    (stepI : Meaning.Safe.FirstOrder.FirstOrderInterpretation ec os step)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (y : element.denote Carrier.Base.base) :
    Measure.Kernel os.space os.space :=
  stepI.kernel.precomp (fun s => (y, s, ρ))
    (Meaning.Safe.FirstOrder.FirstOrderInterpretation.stepPoint_measurable ec os ρ y)

/-- One step of the ordered kernel, read on the carriers, is the step's
first-order kernel at the carried element and state. -/
private theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.stepKernel_read
    (stepI : Meaning.Safe.FirstOrder.FirstOrderInterpretation ec os step)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) (y : (Meaning.Space.Types.space element).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier) :
    (Meaning.Fold.Rule.Fold.stepKernel step stepI.safe
          (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom ec.2.2 ρ) y point).val.map
        (Meaning.Space.Comparison.toAtomic os) (Meaning.FirstOrder.Values.toAtomic_measurable os) =
      stepI.stepKernelAt ρ (Meaning.Space.Comparison.toAtomic ec.1 y)
        (Meaning.Space.Comparison.toAtomic os point) := by
  show _ = stepI.kernel
      (Meaning.Space.Comparison.toAtomic ec.1 y, Meaning.Space.Comparison.toAtomic os point, ρ)
  rw [stepI.kernel_apply, Meaning.FirstOrder.Values.lawMeasure_eq]
  change _ = (Meaning.Space.Monad.Laws.embed g (Meaning.Space.Types.space state) (Meaning.Safe.Meaning.meaning step stepI.safe
    (Meaning.Space.Comparison.ofAtomic ec.1 (Meaning.Space.Comparison.toAtomic ec.1 y), Meaning.Space.Comparison.ofAtomic os (Meaning.Space.Comparison.toAtomic os point),
      Meaning.FirstOrder.Values.ofAtomicEnvironmentHom ec.2.2 ρ))).val.map (Meaning.Space.Comparison.toAtomic os) (Meaning.FirstOrder.Values.toAtomic_measurable os)
  rw [Meaning.Space.Comparison.ofAtomic_toAtomic, Meaning.Space.Comparison.ofAtomic_toAtomic]
  rfl

/-- The ordered kernel of a host list, read on the carriers, is the ordered
first-order kernel of the carried list. -/
private theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.foldKernel_read
    (stepI : Meaning.Safe.FirstOrder.FirstOrderInterpretation ec os step)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ)
    (values : List (Meaning.Space.Types.space element).Carrier)
    (point : (Meaning.Space.Types.space state).Carrier) :
    (Meaning.FirstOrder.Fold.kernel
          (Meaning.Fold.Rule.Fold.stepKernel step stepI.safe
            (Meaning.FirstOrder.Values.ofAtomicEnvironmentHom ec.2.2 ρ))
          values point).val.map
        (Meaning.Space.Comparison.toAtomic os) (Meaning.FirstOrder.Values.toAtomic_measurable os) =
      Measure.Kernel.foldList (stepI.stepKernelAt ρ)
        (values.map (Meaning.Space.Comparison.toAtomic ec.1))
        (Meaning.Space.Comparison.toAtomic os point) := by
  induction values generalizing point with
  | nil =>
      rw [Meaning.FirstOrder.Fold.kernel_nil_apply, QuasiBorel.SFinite.pure_val,
        Measure.Measure.map_dirac, List.map_nil, Measure.Kernel.foldList_nil,
        Measure.Kernel.deterministic_apply]
  | cons y values induction =>
      rw [Meaning.FirstOrder.Fold.kernel_cons_apply, QuasiBorel.SFinite.bind_val,
        Measure.Measure.map_bind, List.map_cons, Measure.Kernel.foldList_cons,
        Measure.Kernel.comp_apply,
        ← Meaning.Safe.FirstOrder.FirstOrderInterpretation.stepKernel_read stepI ρ y point]
      refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
      refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun other => ?_)
      rw [Measure.Kernel.map_apply, Measure.Kernel.precomp_apply, ← induction other]
      rfl

private theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.cast_mapFields
    {first second images final : (sort : Nat) → Syntax.List.Schema.signature.Ctor sort → Type}
    (sourceEqual : first = second) (targetEqual : images = final)
    (function : ∀ sort ctor, first sort ctor → images sort ctor)
    (other : ∀ sort ctor, second sort ctor → final sort ctor)
    (equal : ∀ sort ctor field,
      cast (congrArg (fun family => family sort ctor) targetEqual) (function sort ctor field) =
        other sort ctor (cast (congrArg (fun family => family sort ctor) sourceEqual) field))
    (tree : Tree Syntax.List.Schema.signature first 0) :
    cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0) targetEqual)
        (Tree.mapFields function tree) =
      Tree.mapFields other
        (cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0) sourceEqual)
          tree) := by
  cases sourceEqual
  cases targetEqual
  have same : function = other := funext fun sort =>
    funext fun ctor => funext fun field => equal sort ctor field
  rw [same]
  rfl

theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode
    (item : Syntax.FirstOrder element)
    (values : (Meaning.Space.Types.space (.list element)).Carrier) :
    Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
        (Meaning.Space.Comparison.toAtomic (.list item) values) =
      (Meaning.FirstOrder.List.decode values).map (Meaning.Space.Comparison.toAtomic item) := by
  have sourceEqual : (fun sort ctor =>
        (Meaning.Space.Types.Fields.fieldSpace (Syntax.List.Declaration.fields element) sort
          ctor.val).Carrier) =
      Syntax.List.Schema.Field (Meaning.Space.Types.space element).Carrier := by
    funext sort ctor
    cases sort with
    | succ sort => rfl
    | zero =>
        cases ctor with
        | mk ctor bound =>
            cases ctor with
            | zero => rfl
            | succ ctor => cases ctor <;> rfl
  have targetEqual : (fun sort ctor =>
        (Syntax.List.Declaration.fields element).fieldDenote Carrier.Base.base sort ctor.val) =
      Syntax.List.Schema.Field (element.denote Carrier.Base.base) := by
    funext sort ctor
    cases sort with
    | succ sort => rfl
    | zero =>
        cases ctor with
        | mk ctor bound =>
            cases ctor with
            | zero => rfl
            | succ ctor => cases ctor <;> rfl
  rw [Surface.Derived.ListLaw.denoteDecode_eq_cast]
  change Syntax.List.Schema.decode
    (cast (congrArg (fun family => Tree Syntax.List.Schema.signature family 0) targetEqual)
      (Tree.mapFields (fun sort (ctor : Syntax.List.Schema.signature.Ctor sort) =>
        (Meaning.Space.Comparison.fieldsComparison (Syntax.FirstOrder.list item).data_fields sort ctor.val).toAtomic.toFun)
        values)) = _
  refine (congrArg Syntax.List.Schema.decode
      (Meaning.Safe.FirstOrder.FirstOrderInterpretation.cast_mapFields sourceEqual targetEqual
        (fun sort (ctor : Syntax.List.Schema.signature.Ctor sort) =>
          (Meaning.Space.Comparison.fieldsComparison (Syntax.FirstOrder.list item).data_fields sort
            ctor.val).toAtomic.toFun)
        (Syntax.List.Map.fieldMap (Meaning.Space.Comparison.toAtomic item)) ?_ values)).trans
    (Syntax.List.Map.decode_map _ _)
  intro sort ctor field
  cases sort with
  | succ sort => exact ctor.elim0
  | zero =>
      cases ctor with
      | mk ctor bound =>
          cases ctor with
          | zero => rfl
          | succ ctor =>
              cases ctor with
              | zero => rfl
              | succ ctor =>
                  change ctor + 2 < 2 at bound
                  omega

/-- A fold's first-order kernel is its initial program's kernel bound against
the ordered kernel of the step at each element of the evaluated list. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_foldM
    {initial : Syntax.Core.Code Γ g state} {ys : Syntax.Core.Val Γ (.list element)}
    (i : Meaning.Safe.FirstOrder.FirstOrderInterpretation e os
      (Syntax.Core.Code.foldM initial step ys))
    (initialI : Meaning.Safe.FirstOrder.FirstOrderInterpretation e os initial)
    (stepI : Meaning.Safe.FirstOrder.FirstOrderInterpretation ec os step)
    (ysPure : Syntax.Core.Pure ys) (ysSafe : Meaning.Safe ys Measure.Set.univ)
    (ρ : Syntax.Core.Env Carrier.Base.base Γ) :
    i.kernel ρ =
      (initialI.kernel ρ).bind (Measure.Kernel.foldList (stepI.stepKernelAt ρ)
        (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
          (ys.eval Carrier.Base.base ysPure ρ))) := by
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq,
    Meaning.Fold.Rule.foldM_embed initial step ys i.safe initialI.safe stepI.safe ysSafe,
    QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind, initialI.kernel_apply,
    Meaning.FirstOrder.Values.lawMeasure_eq]
  refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
  refine congrArg (Measure.Measure.bind _) (Measure.Kernel.ext fun point => ?_)
  rw [Measure.Kernel.map_apply, Measure.Kernel.precomp_apply,
    ← Meaning.Safe.FirstOrder.toAtomic_meaning_ofAtomic e (Syntax.FirstOrder.list ec.1) ys ysPure
      ysSafe ρ]
  rw [Meaning.Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode]
  exact Meaning.Safe.FirstOrder.FirstOrderInterpretation.foldKernel_read stepI ρ _ point

end FirstOrderInterpretation

end RePPL.Ch.HigherOrder
