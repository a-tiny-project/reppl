module

public import RePPL.Ch.Meaning.Safe.Promote
import RePPL.Ch.Meaning.Reading.Pointwise
public import RePPL.Ch.Meaning.Safe.Region
public import RePPL.Ch.Meaning.Retry.Kernel
public import RePPL.Ch.Meaning.Fold.Kernel
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct
public import RePPL.Ch.Meaning.FirstOrder.ProductRead
public import Probability.Measure.AlmostEverywhere.Transport
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Region laws on the first-order carriers

The law of code on a region where it is safe, read on the first-order carriers
at a point of the region. A first-order reading's kernel is that law at any
point holding its input (`kernel_eq_meaningOn`). Each construct's law follows
from its parts': failure reads as the zero measure (`lawMeasure_failOn`), a
bind binds its source's law against any kernel that reads the continuation's
law almost everywhere under it, on the continuation's own region
(`lawMeasure_bindOn`), a case split reads the branch its scrutinee selects,
superposition, memoization and `vmap` read their bodies beside each index, key
or lane, and `foldM` binds its initial law against the ordered kernel over its
decoded rows (`lawMeasure_foldMOn`).

Every regional law here goes through the quasi-Borel monad, glue, countable-sum,
product and fold laws together with the first-order reading boundary in
`FirstOrder.Values` and `FirstOrder.MemoProduct`.
-/

namespace RePPL.Ch.Meaning.Reading.LawOn

open Probability Probability.QuasiBorel

/-! ### Reading laws on the carriers -/

/-- A law family over a first-order type, read as a kernel between the
carriers. -/
@[trust_claim] noncomputable def readKernel {τ σ : Syntax.Type.Ty} (o : Syntax.FirstOrder τ)
    (o' : Syntax.FirstOrder σ)
    (kernel : Hom (Space.Types.space τ) (SFinite.object (Space.Types.space σ))) :
    Measure.Kernel o.space o'.space :=
  ((SFinite.toKernel kernel).map (Space.Comparison.toAtomic o')
      (FirstOrder.Values.toAtomic_measurable o')).precomp
    (Space.Comparison.ofAtomic o) (FirstOrder.Values.ofAtomic_measurable o)

@[trust_claim] theorem readKernel_apply {τ σ : Syntax.Type.Ty} (o : Syntax.FirstOrder τ)
    (o' : Syntax.FirstOrder σ)
    (kernel : Hom (Space.Types.space τ) (SFinite.object (Space.Types.space σ)))
    (value : τ.denote Carrier.Base.base) :
    readKernel o o' kernel value =
      FirstOrder.Values.lawMeasure .sfin o' (kernel (Space.Comparison.ofAtomic o value)) :=
  (FirstOrder.Values.lawMeasure_eq .sfin o' _).symm

/-- A bind read on the carriers is the law's measure bound against any kernel
that reads the continuation's measures almost everywhere under it. -/
@[trust_claim] theorem lawMeasure_bind_reading_ae {τ σ : Syntax.Type.Ty} (o : Syntax.FirstOrder τ)
    (o' : Syntax.FirstOrder σ) (law : (Space.Monad.laws .sfin (Space.Types.space τ)).Carrier)
    (kernel : Hom (Space.Types.space τ) (SFinite.object (Space.Types.space σ)))
    (reading : Measure.Kernel o.space o'.space)
    (each : (FirstOrder.Values.lawMeasure .sfin o law).AE fun value =>
      reading value =
        FirstOrder.Values.lawMeasure .sfin o' (kernel (Space.Comparison.ofAtomic o value))) :
    FirstOrder.Values.lawMeasure .sfin o' (SFinite.bind law kernel) =
      (FirstOrder.Values.lawMeasure .sfin o law).bind reading := by
  rw [Retry.Kernel.lawMeasure_bind_reading o o' law kernel (readKernel o o' kernel)
      (readKernel_apply o o' kernel)]
  exact Pointwise.bind_congr_ae
    (each.mono fun value same => (readKernel_apply o o' kernel value).trans same.symm)

/-- A probability law's measure on the carrier is a probability. -/
@[trust_claim] theorem lawMeasure_prob_isProbability {τ : Syntax.Type.Ty} (o : Syntax.FirstOrder τ)
    (law : (Space.Monad.laws .prob (Space.Types.space τ)).Carrier) :
    Measure.Measure.IsProbability (FirstOrder.Values.lawMeasure .prob o law) :=
  (QuasiBorel.Probability.StandardBorel.toGiry o.standardBorel
    (QuasiBorel.Probability.map (Space.Comparison.toAtomic o) law)).property

/-- The empty context is first-order. -/
@[trust_claim] theorem nilContext : Carrier.Space.FirstOrderContext [] := True.intro

/-- One law as a constant law family over the empty context. -/
@[trust_claim] noncomputable def lawFamily {τ : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (law : (Space.Monad.laws grade (Space.Types.space τ)).Carrier) :
    Hom (Space.Types.environment []) (SFinite.object (Space.Types.space τ)) :=
  Hom.constant (Space.Types.environment []) (SFinite.object (Space.Types.space τ))
    (Space.Monad.Laws.embed grade (Space.Types.space τ) law)

@[trust_claim] theorem lawFamily_read {τ : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (o : Syntax.FirstOrder τ) (law : (Space.Monad.laws grade (Space.Types.space τ)).Carrier)
    (input : Syntax.Core.Env Carrier.Base.base []) :
    FirstOrder.Values.firstOrderKernel nilContext o (lawFamily grade law) input =
      FirstOrder.Values.lawMeasure grade o law := by
  rw [FirstOrder.Values.firstOrderKernel_apply]
  exact FirstOrder.Values.lawMeasure_embed grade o law

/-- One law as a graded kernel out of the one-point space. -/
@[trust_claim] noncomputable def lawGraded {τ : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (o : Syntax.FirstOrder τ) (law : (Space.Monad.laws grade (Space.Types.space τ)).Carrier) :
    Carrier.Kernel.GradedKernel (Measure.Space.discrete Unit) o.space grade where
  kernel := FirstOrder.Values.firstOrderKernel nilContext o (lawFamily grade law)
  sfinite := QuasiBorel.SFinite.KernelView.isSFinite
    { standard := FirstOrder.Values.context_standardBorel nilContext,
      encode := FirstOrder.Values.ofAtomicEnvironmentHom nilContext,
      read := Space.Comparison.toAtomic o,
      read_measurable := FirstOrder.Values.toAtomic_measurable o }
    (lawFamily grade law)
  probability := fun same input => by
    subst same
    rw [lawFamily_read]
    exact lawMeasure_prob_isProbability o law

@[trust_claim] theorem lawGraded_apply {τ : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    (o : Syntax.FirstOrder τ) (law : (Space.Monad.laws grade (Space.Types.space τ)).Carrier)
    (input : Unit) :
    (lawGraded grade o law).kernel input = FirstOrder.Values.lawMeasure grade o law := by
  show FirstOrder.Values.firstOrderKernel nilContext o (lawFamily grade law) input = _
  exact lawFamily_read grade o law input

/-! ### The region semantics on the carriers -/

variable {context : Syntax.Core.Ctx}

/-- A first-order reading's kernel at an input is its code's law on any region
where the code is safe, at a point that holds the input. -/
@[trust_claim] theorem kernel_eq_meaningOn {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    {code : Syntax.Core.Code context grade ty}
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result code)
    {region : Safe.Region context} (safe : Safe code region) (point : region.space.Carrier)
    {γ : Syntax.Core.Env Carrier.Base.base context}
    (located : point.val = FirstOrder.Values.ofAtomicEnvironmentHom environment γ) :
    FirstOrder.Values.lawMeasure grade result (Safe.meaningOn code region safe point) =
      reading.kernel γ := by
  rw [Safe.Meaning.meaningOn_eq_meaning code reading.safe safe point, located,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_apply]

/-- A lift's law on a region is its body's. -/
@[trust_claim] theorem lawMeasure_liftOn {ty : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .prob ty) {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Code.lift body) region) (result : Syntax.FirstOrder ty)
    (point : region.space.Carrier) :
    FirstOrder.Values.lawMeasure .sfin result
        (Safe.meaningOn (Syntax.Core.Code.lift body) region safe point) =
      FirstOrder.Values.lawMeasure .prob result
        (Safe.meaningOn body region safe.lift_body point) := by
  rw [Safe.lift_apply, ← FirstOrder.Values.lawMeasure_embed .prob]
  rfl

/-- A promotion's law on a region is its body's. -/
@[trust_claim] theorem lawMeasure_promoteOn {ty : Syntax.Type.Ty}
    (body : Syntax.Core.Code context .sfin ty) {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Code.promote body) region) (bodySafe : Safe body region)
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier) :
    FirstOrder.Values.lawMeasure .prob result
        (Safe.meaningOn (Syntax.Core.Code.promote body) region safe point) =
      FirstOrder.Values.lawMeasure .sfin result (Safe.meaningOn body region bodySafe point) := by
  rw [← FirstOrder.Values.lawMeasure_embed .prob]
  exact congrArg (FirstOrder.Values.lawMeasure .sfin result)
    (Safe.promoteOn_apply body safe bodySafe point)

/-- A bind's source almost surely enters its continuation's region, read on
the carriers at a point of the bind's region. -/
@[trust_claim] theorem bind_enters {left : Syntax.Type.Grade} {first : Syntax.Type.Ty}
    (source : Syntax.Core.Code context left first) {region : Safe.Region context}
    {continuation : Safe.Region (first :: context)} (sourceSafe : Safe source region)
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (mass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (Safe.meaningOn source region sourceSafe))
        (region.bindRegion continuation) point)
    (a : Syntax.FirstOrder first) (point : region.space.Carrier) :
    (FirstOrder.Values.lawMeasure left a (Safe.meaningOn source region sourceSafe point)).AE
      fun value => continuation (Space.Comparison.ofAtomic a value, point.val) := by
  have sectionMeasurable : a.space.Measurable fun value =>
    continuation (Space.Comparison.ofAtomic a value, point.val) :=
    FirstOrder.Values.ofAtomic_measurable a (SFinite.regionSection_measurable measurable point)
  rw [← FirstOrder.Values.lawMeasure_embed left, FirstOrder.Values.lawMeasure_eq .sfin,
    Measure.Measure.ae_map_iff (Space.Comparison.toAtomic a)
      (FirstOrder.Values.toAtomic_measurable a) sectionMeasurable]
  refine Measure.Measure.AE.mono (mass point) fun value inside => ?_
  show continuation (Space.Comparison.ofAtomic a (Space.Comparison.toAtomic a value), point.val)
  rw [Space.Comparison.ofAtomic_toAtomic]
  exact inside

/-- The continuation of a bind on a region, read as a kernel between the
carriers at a point: the continuation's law where the source's value and the
point lie in the continuation's region, and zero elsewhere. -/
@[trust_claim] noncomputable def bindReading {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (body : Syntax.Core.Code (first :: context) right ty) {region : Safe.Region context}
    {continuation : Safe.Region (first :: context)}
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation) (a : Syntax.FirstOrder first)
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier) :
    Measure.Kernel a.space result.space :=
  readKernel a result
    (Space.curry
      (SFinite.extendZero measurable
        (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space ty))
          (Hom.comp (Safe.meaningOn body continuation bodySafe) (region.bindMap continuation))))
      point)

/-- Failure's law on a region is the zero measure. -/
@[trust_claim] theorem lawMeasure_failOn {ty : Syntax.Type.Ty} {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Code.fail (context := context) (result := ty)) region)
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier) :
    FirstOrder.Values.lawMeasure .sfin result
        (Safe.meaningOn (Syntax.Core.Code.fail (context := context) (result := ty)) region safe
          point) =
      Measure.Measure.zero result.space := by
  rw [Safe.failOn_apply]
  exact FirstOrder.Values.lawMeasure_zero result

/-- Inside the continuation's region, the zero-extended continuation is the
continuation's law. -/
private theorem glued_inside {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (body : Syntax.Core.Code (first :: context) right ty) {region : Safe.Region context}
    {continuation : Safe.Region (first :: context)}
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation) (a : Syntax.FirstOrder first)
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier)
    (value : first.denote Carrier.Base.base)
    (member : continuation (Space.Comparison.ofAtomic a value, point.val)) :
    FirstOrder.Values.lawMeasure .sfin result
        (Space.curry
          (SFinite.extendZero measurable
            (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space ty))
              (Hom.comp (Safe.meaningOn body continuation bodySafe) (region.bindMap continuation))))
          point (Space.Comparison.ofAtomic a value)) =
      FirstOrder.Values.lawMeasure right result
        (Safe.meaningOn body continuation bodySafe ⟨_, member⟩) := by
  rw [Space.curry_apply,
    SFinite.extendZero_inside measurable _ (point, Space.Comparison.ofAtomic a value) member,
    ← FirstOrder.Values.lawMeasure_embed right]
  rfl

@[trust_claim] theorem bindReading_apply {right : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (body : Syntax.Core.Code (first :: context) right ty) {region : Safe.Region context}
    {continuation : Safe.Region (first :: context)}
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation) (a : Syntax.FirstOrder first)
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier)
    (value : first.denote Carrier.Base.base)
    (member : continuation (Space.Comparison.ofAtomic a value, point.val)) :
    bindReading body measurable bodySafe a result point value =
      FirstOrder.Values.lawMeasure right result
        (Safe.meaningOn body continuation bodySafe ⟨_, member⟩) := by
  rw [bindReading, readKernel_apply]
  exact glued_inside body measurable bodySafe a result point value member

/-- On the first-order carriers we can bind the source law to any kernel that
agrees with the continuation's law almost everywhere under the source law. -/
@[trust_claim] theorem lawMeasure_bindOn {left right : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} (source : Syntax.Core.Code context left first)
    (body : Syntax.Core.Code (first :: context) right ty) {region : Safe.Region context}
    {continuation : Safe.Region (first :: context)}
    (safe : Safe (Syntax.Core.Code.bind source body) region) (sourceSafe : Safe source region)
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation)
    (mass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (Safe.meaningOn source region sourceSafe))
        (region.bindRegion continuation) point)
    (a : Syntax.FirstOrder first) (result : Syntax.FirstOrder ty) (point : region.space.Carrier)
    (reading : Measure.Kernel a.space result.space)
    (each : (FirstOrder.Values.lawMeasure left a (Safe.meaningOn source region sourceSafe point)).AE
      fun value =>
        ∀ member : continuation (Space.Comparison.ofAtomic a value, point.val),
          reading value =
            FirstOrder.Values.lawMeasure right result
              (Safe.meaningOn body continuation bodySafe ⟨_, member⟩)) :
    FirstOrder.Values.lawMeasure (Syntax.Type.Grade.join left right) result
        (Safe.meaningOn (Syntax.Core.Code.bind source body) region safe point) =
      (FirstOrder.Values.lawMeasure left a (Safe.meaningOn source region sourceSafe point)).bind
        reading := by
  rw [← FirstOrder.Values.lawMeasure_embed,
    Safe.Meaning.bind_glue source body safe sourceSafe measurable bodySafe mass point,
    SFinite.glue_completion_at _ measurable _ (SFinite.extendZero measurable _)
      (fun value member => SFinite.extendZero_inside measurable _ (point, value) member)
      (mass point),
    SFinite.bindContext_apply]
  refine (lawMeasure_bind_reading_ae a result _ _ reading ?_).trans ?_
  · rw [QuasiBorel.Hom.comp_apply, FirstOrder.Values.lawMeasure_embed]
    refine ((each.and (bind_enters source sourceSafe measurable mass a point)).mono
      fun value both => ?_)
    refine (both.1 both.2).trans ?_
    exact (glued_inside body measurable bodySafe a result point value both.2).symm
  · rw [QuasiBorel.Hom.comp_apply, FirstOrder.Values.lawMeasure_embed]

/-- A case split's law on a region, at a point whose scrutinee holds a left
value, is its left branch's law at that value beside the environment. -/
@[trust_claim] theorem lawMeasure_sumCasesOn_left {grade : Syntax.Type.Grade}
    {left right ty : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Code (left :: context) grade ty)
    (second : Syntax.Core.Code (right :: context) grade ty) {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Code.sumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (Safe.meaningOn scrutinee region scrutineeSafe)))
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier)
    {value : (Space.Types.space left).Carrier}
    (tagged : Safe.meaningOn scrutinee region scrutineeSafe point = .inl value) :
    FirstOrder.Values.lawMeasure grade result
        (Safe.meaningOn (Syntax.Core.Code.sumCases scrutinee first second) region safe point) =
      FirstOrder.Values.lawMeasure grade result
        (Safe.meaningOn first _ firstSafe ⟨(value, point.val), point.property, tagged⟩) :=
  congrArg (FirstOrder.Values.lawMeasure grade result)
    (Safe.Region.sumCasesOn_left scrutinee first second safe scrutineeSafe firstSafe point tagged)

/-- The right-hand counterpart of `lawMeasure_sumCasesOn_left`. -/
@[trust_claim] theorem lawMeasure_sumCasesOn_right {grade : Syntax.Type.Grade}
    {left right ty : Syntax.Type.Ty}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Code (left :: context) grade ty)
    (second : Syntax.Core.Code (right :: context) grade ty) {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Code.sumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (secondSafe : Safe second (region.rightCases (Safe.meaningOn scrutinee region scrutineeSafe)))
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier)
    {value : (Space.Types.space right).Carrier}
    (tagged : Safe.meaningOn scrutinee region scrutineeSafe point = .inr value) :
    FirstOrder.Values.lawMeasure grade result
        (Safe.meaningOn (Syntax.Core.Code.sumCases scrutinee first second) region safe point) =
      FirstOrder.Values.lawMeasure grade result
        (Safe.meaningOn second _ secondSafe ⟨(value, point.val), point.property, tagged⟩) :=
  congrArg (FirstOrder.Values.lawMeasure grade result)
    (Safe.Region.sumCasesOn_right scrutinee first second safe scrutineeSafe secondSafe point tagged)

/-- A superposition's law on a region sums its body's laws at every inhabitant
of the index beside the environment. -/
@[trust_claim] theorem lawMeasure_superposeOn {index ty : Syntax.Type.Ty}
    (countable : Syntax.Core.Key index) (body : Syntax.Core.Code (index :: context) .sfin ty)
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.superpose countable body) region)
    (result : Syntax.FirstOrder ty) (point : region.space.Carrier) :
    FirstOrder.Values.lawMeasure .sfin result
        (Safe.meaningOn (Syntax.Core.Code.superpose countable body) region safe point) =
      Measure.Measure.sum fun position =>
        match (countable.enumeration Carrier.Base.base).decode position with
        | some value =>
            FirstOrder.Values.lawMeasure .sfin result
              (Safe.meaningOn body (region.extend index) safe.superpose_body
                ⟨(Space.Comparison.ofAtomic countable.firstOrder value, point.val), point.property⟩)
        | none => Measure.Measure.zero result.space := by
  rw [Safe.superposeOn_apply, Space.Countable.superposeValue_apply,
    FirstOrder.Values.lawMeasure_sum]
  apply congrArg Measure.Measure.sum
  funext position
  cases (countable.enumeration Carrier.Base.base).decode position with
  | none => exact FirstOrder.Values.lawMeasure_zero result
  | some value => rfl

/-- A memo table's law on a region, at a first-order result, is the product of
its body's laws at the keys beside the environment. -/
@[trust_claim] theorem lawMeasure_memOn {key ty : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (body : Syntax.Core.Code (key :: context) .prob ty)
    {region : Safe.Region context} (safe : Safe (Syntax.Core.Code.mem keyEvidence body) region)
    (result : Syntax.FirstOrder (.arrow key ty)) (point : region.space.Carrier) :
    Measure.Pi.IsProduct
      (FirstOrder.Values.lawMeasure .prob result
        (Safe.meaningOn (Syntax.Core.Code.mem keyEvidence body) region safe point))
      fun value =>
        FirstOrder.Values.lawMeasure .prob result.memo_result
          (Safe.meaningOn body (region.extend key) safe.mem_body
            ⟨(Space.Comparison.ofAtomic keyEvidence.firstOrder value, point.val),
              point.property⟩) := by
  rw [Safe.memOn_apply keyEvidence body safe point]
  exact FirstOrder.MemoProduct.selectedMemValue_isProduct keyEvidence safe.mem_evidence _ result
    point

/-- A `vmap`'s law on a region is the product, over the shape, of any factors
that read its body's law at each lane of the tensor beside the environment. -/
@[trust_claim] theorem lawMeasure_vmapOn {shape : Syntax.Type.Shape} {argument ty : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument)))
    (body : Syntax.Core.Code (argument :: context) grade ty) {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Phrase.vmap values body) region)
    (result : Syntax.FirstOrder (.tensor shape ty)) (point : region.space.Carrier)
    (factors : Syntax.Type.Shape.Index shape →
      Carrier.Kernel.GradedKernel (Measure.Space.discrete Unit) result.tensor_element.space grade)
    (each : ∀ index,
      (factors index).kernel () =
        FirstOrder.Values.lawMeasure grade result.tensor_element
          (Safe.meaningOn body _ (Safe.FirstOrder.FirstOrderInterpretation.vmap_body_safe safe)
            (Safe.Region.laneMap region
              (Safe.meaningOn values region
                (Safe.FirstOrder.FirstOrderInterpretation.vmap_values_safe safe))
              index point))) :
    FirstOrder.Values.lawMeasure grade result
        (Safe.meaningOn (Syntax.Core.Phrase.vmap values body) region safe point) =
      (Carrier.Kernel.GradedKernel.product shape factors).kernel () := by
  rw [Safe.vmapOn_apply]
  exact FirstOrder.Values.lawMeasure_tensor_product result _ point () factors each

/-- One step of a fold on a region, read as a state kernel at a fixed carrier
element and region point. -/
@[trust_claim] noncomputable def foldStepReading {grade : Syntax.Type.Grade}
    {element state : Syntax.Type.Ty}
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    {region : Safe.Region context}
    (stepSafe : Safe step ((region.extend state).extend element))
    (elementType : Syntax.FirstOrder element) (stateType : Syntax.FirstOrder state)
    (point : region.space.Carrier) (item : element.denote Carrier.Base.base) :
    Measure.Kernel stateType.space stateType.space :=
  readKernel stateType stateType
    (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space state))
      (Hom.comp (Safe.meaningOn step _ stepSafe)
        (Hom.comp (region.foldMap state element)
          (Space.pair (Hom.constant _ _ (Space.Comparison.ofAtomic elementType item))
            (Space.pair (Hom.identity _) (Hom.constant _ _ point))))))

@[trust_claim] theorem foldStepReading_apply {grade : Syntax.Type.Grade}
    {element state : Syntax.Type.Ty}
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    {region : Safe.Region context}
    (stepSafe : Safe step ((region.extend state).extend element))
    (elementType : Syntax.FirstOrder element) (stateType : Syntax.FirstOrder state)
    (point : region.space.Carrier) (item : element.denote Carrier.Base.base)
    (current : state.denote Carrier.Base.base) :
    foldStepReading step stepSafe elementType stateType point item current =
      FirstOrder.Values.lawMeasure grade stateType
        (Safe.meaningOn step _ stepSafe
          ⟨(Space.Comparison.ofAtomic elementType item,
              Space.Comparison.ofAtomic stateType current, point.val),
            point.property⟩) := by
  rw [foldStepReading, readKernel_apply, Hom.comp_apply, FirstOrder.Values.lawMeasure_embed]
  rfl

private theorem lawMeasure_foldRest {grade : Syntax.Type.Grade}
    {element state : Syntax.Type.Ty}
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    {region : Safe.Region context}
    (stepSafe : Safe step ((region.extend state).extend element))
    (elementType : Syntax.FirstOrder element) (stateType : Syntax.FirstOrder state)
    (point : region.space.Carrier)
    (stepKernels : element.denote Carrier.Base.base →
      Measure.Kernel stateType.space stateType.space)
    (values : List (Space.Types.space element).Carrier)
    (each : ∀ item ∈ values.map (Space.Comparison.toAtomic elementType), ∀ current,
      stepKernels item current =
        FirstOrder.Values.lawMeasure grade stateType
          (Safe.meaningOn step _ stepSafe
            ⟨(Space.Comparison.ofAtomic elementType item,
                Space.Comparison.ofAtomic stateType current, point.val),
              point.property⟩))
    (current : state.denote Carrier.Base.base) :
    FirstOrder.Values.lawMeasure grade stateType
        (values.foldr
          (fun head tail => Space.Fold.cons grade
            (Hom.comp (Safe.meaningOn step _ stepSafe) (region.foldMap state element))
            (head, (tail, point)))
          (Space.Fold.done grade point)
          (Space.Comparison.ofAtomic stateType current)) =
      Measure.Kernel.foldList stepKernels
        (values.map (Space.Comparison.toAtomic elementType)) current := by
  induction values generalizing current with
  | nil =>
      rw [List.foldr_nil, Space.Fold.done_apply, FirstOrder.Values.lawMeasure_pure,
        Space.Comparison.toAtomic_ofAtomic, List.map_nil, Measure.Kernel.foldList_nil,
        Measure.Kernel.deterministic_apply]
  | cons head tail ih =>
      rw [List.foldr_cons, Space.Fold.cons_apply, ← FirstOrder.Values.lawMeasure_embed grade,
        Space.Laws.embed_bind, List.map_cons, Measure.Kernel.foldList_cons,
        Measure.Kernel.comp_apply]
      refine (Retry.Kernel.lawMeasure_bind_reading stateType stateType _ _
          (Measure.Kernel.foldList stepKernels
            (tail.map (Space.Comparison.toAtomic elementType))) ?_).trans ?_
      · intro next
        rw [Hom.comp_apply, FirstOrder.Values.lawMeasure_embed]
        exact (ih (fun item mem => each item (List.mem_cons_of_mem _ mem)) next).symm
      · have headAt :
            (⟨(head, Space.Comparison.ofAtomic stateType current, point.val), point.property⟩ :
                ((region.extend state).extend element).space.Carrier) =
              ⟨(Space.Comparison.ofAtomic elementType (Space.Comparison.toAtomic elementType head),
                  Space.Comparison.ofAtomic stateType current, point.val),
                point.property⟩ :=
          Subtype.ext (Prod.ext (Space.Comparison.ofAtomic_toAtomic elementType head).symm rfl)
        rw [FirstOrder.Values.lawMeasure_embed,
          each (Space.Comparison.toAtomic elementType head) (List.mem_cons_self ..) current]
        exact congrArg (fun measure => Measure.Measure.bind measure _)
          (congrArg (FirstOrder.Values.lawMeasure grade stateType)
            (congrArg (Safe.meaningOn step _ stepSafe) headAt))

/-- A fold's law on a region binds its initial law against the ordered kernel
over the decoded rows. -/
@[trust_claim] theorem lawMeasure_foldMOn {grade : Syntax.Type.Grade}
    {element state : Syntax.Type.Ty}
    (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (rows : Syntax.Core.Val context (.list element)) {region : Safe.Region context}
    (safe : Safe (Syntax.Core.Code.foldM initial step rows) region)
    (elementType : Syntax.FirstOrder element) (stateType : Syntax.FirstOrder state)
    (point : region.space.Carrier)
    (stepKernels : element.denote Carrier.Base.base →
      Measure.Kernel stateType.space stateType.space)
    (each : ∀ item ∈
        Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
          (Space.Comparison.toAtomic (.list elementType)
            (Safe.meaningOn rows region safe.foldM_rows point)),
      ∀ current,
        stepKernels item current =
          FirstOrder.Values.lawMeasure grade stateType
            (Safe.meaningOn step _ safe.foldM_step
              ⟨(Space.Comparison.ofAtomic elementType item,
                  Space.Comparison.ofAtomic stateType current, point.val),
                point.property⟩)) :
    FirstOrder.Values.lawMeasure grade stateType
        (Safe.meaningOn (Syntax.Core.Code.foldM initial step rows) region safe point) =
      (FirstOrder.Values.lawMeasure grade stateType
          (Safe.meaningOn initial region safe.foldM_initial point)).bind
        (Measure.Kernel.foldList stepKernels
          (Surface.Derived.ListLaw.denoteDecode Carrier.Base.base element
            (Space.Comparison.toAtomic (.list elementType)
              (Safe.meaningOn rows region safe.foldM_rows point)))) := by
  rw [Safe.foldMOn_apply, Space.Fold.foldM_apply, ← FirstOrder.Values.lawMeasure_embed grade,
    Space.Laws.embed_bind]
  have decoded := Safe.FirstOrder.FirstOrderInterpretation.toAtomic_list_decode elementType
    (Safe.meaningOn rows region safe.foldM_rows point)
  rw [decoded] at each ⊢
  refine (Retry.Kernel.lawMeasure_bind_reading stateType stateType _ _
      (Measure.Kernel.foldList stepKernels
        ((FirstOrder.List.decode (Safe.meaningOn rows region safe.foldM_rows point)).map
          (Space.Comparison.toAtomic elementType))) ?_).trans ?_
  · intro current
    rw [Hom.comp_apply, FirstOrder.Values.lawMeasure_embed, Space.Fold.rest_apply]
    exact (lawMeasure_foldRest step safe.foldM_step elementType stateType point stepKernels _
      each current).symm
  · rw [FirstOrder.Values.lawMeasure_embed]

end RePPL.Ch.Meaning.Reading.LawOn
