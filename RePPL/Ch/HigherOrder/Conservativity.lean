import RePPL.Ch.HigherOrder.MemoProduct
import RePPL.Ch.HigherOrder.FirstOrder
import RePPL.Ch.HigherOrder.Laws
import RePPL.Ch.HigherOrder.ProductRead
import RePPL.Ch.HigherOrder.Primitive
import RePPL.Ch.HigherOrder.RecurLaw
import RePPL.Ch.HigherOrder.Tensor
import RePPL.Ch.Semantics.Morphisms
import Problib.QuasiBorel.Measurable.StandardBorel
import Problib.QuasiBorel.Probability.StandardBorel
import Problib.QuasiBorel.SFinite.Probability.Normalize
import Trust.Claim

set_option autoImplicit false

/-!
# Conservativity over the kernel semantics

A first-order program that has a kernel meaning has the same meaning here. Its
code meaning, read as a measure on the kernel semantics' carrier, is its kernel
at every environment.

`lawMeasure` reads a law of a first-order type as that measure, through the
first-order comparison `toAtomic`: a probability law crosses the standard-Borel
isomorphism with `toGiry`, and an s-finite law is read on the carrier its
generated space induces, which is the carrier itself because it is standard
Borel. The theorem is an induction on the kernel derivation, whose intermediate
types are all first order. At `return` it uses agreement with raw evaluation,
at `bind` the measure bind of the pushed-forward law, and at `normalize`
Problib's normalization, which commutes with pushforward. At `vmap` the
independent product of two s-finite laws, read through measurable maps of its
factors, is the product measure of the readings, so the fold over the shape
reads as the kernel's fold. The kernel's
readiness gives every `normalize` its readiness here, so the theorem concludes
interpretability and never assumes it.

At `recur` the kernel reads the body as a positive derivation, and the reading
here reads the same syntax: a child that never names the binder contributes
its own meaning, a force of the binder is a call, and bind and case split
compose their children. The two readings take the same step from agreeing
approximants, so their unfoldings agree at every depth and their least laws
agree. The kernel reads a closed child with the graph one level down, so the
induction is over that inner reading: the loop-free graph reads no recursion,
and the full graph reads its closed children with the loop-free one.
-/

namespace RePPL.Ch.HigherOrder

open Problib

/-- The Dirac law of a point stands for the Dirac measure at its carried value. -/
private theorem lawMeasure_unit (grade : Grade) {ty : Ty} (result : Semantics.FirstOrder ty)
    (point : (space ty).Carrier) :
    lawMeasure grade result (Laws.unit grade (space ty) point) =
      Measure.Measure.dirac result.space (toAtomic result point) := by
  rw [lawMeasure_eq, Laws.embed_unit, QuasiBorel.SFinite.pure_val, Measure.Measure.map_dirac]

/-- An inner reading agrees with the code meaning wherever it reads code. -/
private def InnerConservative (inner : Semantics.Derivation.Inner) : Prop :=
  ∀ {context : Ctx} {grade : Grade} {ty : Ty} (source : Code context grade ty)
    (environment : Semantics.FirstOrderContext context) (result : Semantics.FirstOrder ty)
    (meaning : Semantics.Meaning environment result grade),
    inner.read source environment result meaning →
      ∃ interpretable : Interpretable source, ∀ input,
        lawMeasure grade result (interpret source interpretable input) =
          meaning.kernel (toAtomicEnvironment environment input)

/-- Two environments with the same coordinates are equal. -/
private theorem environment_ext : {context : Ctx} →
    {first second : (HigherOrder.environment context).Carrier} →
    (∀ {ty : Ty} (boundVar : Var context ty), lookup boundVar first = lookup boundVar second) →
      first = second
  | [], _, _, _ => rfl
  | _ :: _, _, _, same =>
      Prod.ext (same .head) (environment_ext fun boundVar => same (.tail boundVar))

private theorem renameEnvironment_weaken {context : Ctx} {bound : Ty}
    (value : (space bound).Carrier) (input : (HigherOrder.environment context).Carrier) :
    renameEnvironment (source := context) (Renaming.weaken bound) (value, input) = input :=
  environment_ext fun boundVar =>
    lookup_assemble (fun boundVar => lookup (Renaming.weaken bound boundVar)) boundVar
      (value, input)

private theorem renameEnvironment_lift {source target : Ctx} {bound : Ty}
    (contextMap : Renaming source target) (value : (space bound).Carrier)
    (input : (HigherOrder.environment target).Carrier) :
    renameEnvironment contextMap.lift (value, input) =
      (value, renameEnvironment contextMap input) :=
  environment_ext fun boundVar =>
    (lookup_assemble (fun boundVar => lookup (contextMap.lift boundVar)) boundVar
      (value, input)).trans
    (renamed_agreement contextMap input (renameEnvironment contextMap input)
      (fun boundVar =>
        (lookup_assemble (fun boundVar => lookup (contextMap boundVar)) boundVar input).symm)
      value boundVar)

/-- An s-finite law's measure is its pushforward along `toAtomic`. -/
private theorem lawMeasure_sfin {ty : Ty} (result : Semantics.FirstOrder ty)
    (law : (laws .sfin (space ty)).Carrier) :
    lawMeasure .sfin result law = law.val.map (toAtomic result) (toAtomic_measurable result) :=
  lawMeasure_eq .sfin result law

section Recursion

variable {context : Ctx} {environment : Semantics.FirstOrderContext context} {grade : Grade}
  {ty : Ty}

/-- A child's environment without the recursive binder, on the kernel's
carrier. -/
private noncomputable def erasedPoint {current : Ctx}
    (scope : Semantics.RecurScope environment grade ty current)
    (point : (HigherOrder.environment current).Carrier) : Env Semantics.base scope.erased :=
  toAtomicEnvironment scope.firstOrder (renameEnvironment scope.insert point)

private theorem erasedPoint_root (slot : (space (.thunk grade ty)).Carrier)
    (input : (HigherOrder.environment context).Carrier) :
    erasedPoint (Semantics.RecurScope.root environment grade ty) (slot, input) =
      toAtomicEnvironment environment input := by
  show toAtomicEnvironment environment
    (renameEnvironment (source := context) (Renaming.weaken (.thunk grade ty)) (slot, input)) = _
  rw [renameEnvironment_weaken]

private theorem erasedPoint_cons {current : Ctx}
    (scope : Semantics.RecurScope environment grade ty current) {first : Ty}
    (firstType : Semantics.FirstOrder first) (value : (space first).Carrier)
    (point : (HigherOrder.environment current).Carrier) :
    erasedPoint (scope.cons firstType) (value, point) =
      (toAtomic firstType value, erasedPoint scope point) := by
  show toAtomicEnvironment (Semantics.FirstOrderContext.cons firstType scope.firstOrder)
    (renameEnvironment (Renaming.lift scope.insert) (value, point)) = _
  rw [renameEnvironment_lift]
  rfl

/-- The reading's scope at a kernel scope: the same erasure, with a projection
to the recursion's own environment. -/
@[implicit_reducible] private noncomputable def readScope {current : Ctx}
    (scope : Semantics.RecurScope environment grade ty current)
    (capture : QuasiBorel.Hom (HigherOrder.environment current) (Recur.Outer context grade ty)) :
    Recur.Scope context grade ty current where
  erased := scope.erased
  drop := scope.drop
  insert := scope.insert
  dropInsert := scope.dropInsert
  insertDrop := scope.insertDrop
  again := scope.again
  dropAgain := scope.dropAgain
  capture := capture

/-- The projection carries a child's environment to the environment the
kernel's call reads. -/
private def CaptureAgree {current : Ctx} (scope : Semantics.RecurScope environment grade ty current)
    (capture : QuasiBorel.Hom (HigherOrder.environment current) (Recur.Outer context grade ty)) :
    Prop :=
  ∀ point, (capture point).2 =
    ofAtomicEnvironmentHom environment (scope.capture (erasedPoint scope point))

private theorem captureAgree_root :
    CaptureAgree (Semantics.RecurScope.root environment grade ty) (QuasiBorel.Hom.identity _) := by
  intro point
  obtain ⟨slot, input⟩ := point
  show input = ofAtomicEnvironmentHom environment
    (erasedPoint (Semantics.RecurScope.root environment grade ty) (slot, input))
  rw [erasedPoint_root, ofAtomicEnvironment_toAtomicEnvironment]

private theorem captureAgree_cons {current : Ctx}
    {scope : Semantics.RecurScope environment grade ty current}
    {capture : QuasiBorel.Hom (HigherOrder.environment current) (Recur.Outer context grade ty)}
    (captured : CaptureAgree scope capture) {first : Ty} (firstType : Semantics.FirstOrder first) :
    CaptureAgree (scope.cons firstType)
      (QuasiBorel.Hom.comp capture (QuasiBorel.Space.second _ _)) := by
  intro point
  obtain ⟨value, rest⟩ := point
  show (capture rest).2 = ofAtomicEnvironmentHom environment
    (scope.capture (erasedPoint (scope.cons firstType) (value, rest)).2)
  rw [erasedPoint_cons]
  exact captured rest

variable (environment) in
/-- A law family on the recursion's environment stands for a kernel: at every
held law and environment, its law is the kernel's measure. -/
private def FuelAgree {result : Semantics.FirstOrder ty}
    (family : QuasiBorel.SFinite.FamilyHom (Recur.Outer context grade ty) (space ty))
    (kernel : Measure.Kernel environment.space result.space) : Prop :=
  ∀ slot input,
    lawMeasure .sfin result (family (slot, ofAtomicEnvironmentHom environment input)) = kernel input

/-- A child's reading exists and takes the kernel expression's step: from a
law family and a kernel that agree, their next laws agree at every point. -/
private def ReadAgree {result : Semantics.FirstOrder ty} {current : Ctx}
    (scope : Semantics.RecurScope environment grade ty current)
    (capture : QuasiBorel.Hom (HigherOrder.environment current) (Recur.Outer context grade ty))
    {childGrade : Grade} {childTy : Ty} (childResult : Semantics.FirstOrder childTy)
    (code : Code current childGrade childTy)
    (expression : Measure.Kernel.CausalPrefixMap environment.space result.space
      scope.firstOrder.space childResult.space) : Prop :=
  ∃ reading : (Recur.read (readScope scope capture) code).Dom,
    ∀ (family : QuasiBorel.SFinite.FamilyHom (Recur.Outer context grade ty) (space ty))
      (kernel : Measure.Kernel.SFiniteKernel environment.space result.space),
      FuelAgree environment family kernel.kernel → ∀ point,
        lawMeasure .sfin childResult
            (((Recur.read (readScope scope capture) code).get reading).operator family point) =
          (expression.operator kernel).kernel (erasedPoint scope point)

private theorem read_dom_omitted {current : Ctx} (scope : Recur.Scope context grade ty current)
    {childGrade : Grade} {childTy : Ty} (code : Code current childGrade childTy)
    (omitted : scope.omits code = true) (interpretable : Interpretable code) :
    (Recur.read scope code).Dom := by
  unfold Recur.read Recur.child
  split
  · exact interpretable
  · simp_all

private theorem read_dom_opened {current : Ctx} (scope : Recur.Scope context grade ty current)
    {childGrade : Grade} {childTy : Ty} (code : Code current childGrade childTy)
    (named : scope.omits code = false) (opened : (recurRead code scope).Dom) :
    (Recur.read scope code).Dom := by
  unfold Recur.read Recur.child
  split
  · simp_all
  · exact opened

/-- Each canonical positive derivation has a reading here that takes its step. -/
private theorem read_agree {result : Semantics.FirstOrder ty} {inner : Semantics.Derivation.Inner}
    (innerAgree : InnerConservative inner) {current : Ctx}
    {scope : Semantics.RecurScope environment grade ty current} {childGrade : Grade}
    {childTy : Ty} {childResult : Semantics.FirstOrder childTy}
    {code : Code current childGrade childTy}
    (body : Semantics.PositiveBody result inner scope childResult code) :
    body.Canonical → ∀ capture, CaptureAgree scope capture →
      ReadAgree scope capture childResult code body.kernelMap := by
  induction body with
  | @independent current childGrade childTy scope childResult code meaning reading =>
      intro _ capture _
      have omitted : (readScope scope capture).omits (code.rename scope.insert) = true := by
        show (Finite.renameOption (code.rename scope.insert) scope.drop).isSome = true
        rw [scope.drop_rename code]
        rfl
      obtain ⟨interpretable, equal⟩ :=
        innerAgree code scope.firstOrder childResult meaning reading
      have dom := read_dom_omitted _ _ omitted (interpretable.rename scope.insert)
      refine ⟨dom, fun family kernel _ point => ?_⟩
      obtain ⟨own, ownEqual⟩ := Recur.child_omitted _ _ _ _ omitted dom
      rw [ownEqual, Recur.leaf_operator, lawMeasure_embed]
      change lawMeasure childGrade childResult (interpret (code.rename scope.insert) own point) = _
      rw [interpret_rename_at code interpretable scope.insert own point
          (renameEnvironment scope.insert point)
          fun boundVar =>
            (lookup_assemble (fun boundVar => lookup (scope.insert boundVar)) boundVar point).symm,
        equal]
      rfl
  | @call current scope =>
      intro _ capture captured
      have named : (readScope scope capture).omits (Phrase.force (Phrase.var scope.again)) =
          false := by
        show (Phrase.force <$> (Phrase.var <$> scope.drop scope.again)).isSome = false
        rw [scope.dropAgain]
        rfl
      have dom := read_dom_opened _ _ named
        (rfl : (⟨_, scope.again⟩ : Σ value, Var current value) = ⟨_, scope.again⟩)
      refine ⟨dom, fun family kernel fuel point => ?_⟩
      obtain ⟨opened, openEqual⟩ := Recur.child_opened _ _ _ _ named dom
      rw [openEqual]
      change lawMeasure .sfin result (family (capture point)) =
        kernel.kernel (scope.capture (erasedPoint scope point))
      rw [show capture point = ((capture point).1,
        ofAtomicEnvironmentHom environment (scope.capture (erasedPoint scope point))) from
          Prod.ext rfl (captured point)]
      exact fuel _ _
  | @bind current first childTy left right scope firstType childResult source continuation
      sourceReading continuationReading sourceInduction continuationInduction =>
      intro canonical capture captured
      obtain ⟨dropped, sourceCanonical, continuationCanonical⟩ := canonical
      have named : (readScope scope capture).omits (Phrase.bind source continuation) = false := by
        show (Finite.renameOption (Phrase.bind source continuation) scope.drop).isSome = false
        rw [dropped]
        rfl
      obtain ⟨sourceDom, sourceEqual⟩ := sourceInduction sourceCanonical capture captured
      obtain ⟨continuationDom, continuationEqual⟩ :=
        continuationInduction continuationCanonical _ (captureAgree_cons captured firstType)
      have dom := read_dom_opened _ _ named ⟨sourceDom, continuationDom⟩
      refine ⟨dom, fun family kernel fuel point => ?_⟩
      obtain ⟨opened, openEqual⟩ := Recur.child_opened _ _ _ _ named dom
      rw [openEqual]
      have kernelBind := Semantics.Meaning.bind_apply (left := .sfin) (right := .sfin)
        (⟨(sourceReading.kernelMap.operator kernel).kernel,
          (sourceReading.kernelMap.operator kernel).sfinite,
          fun impossible => nomatch impossible⟩ :
          Semantics.Meaning scope.firstOrder firstType .sfin)
        (⟨(continuationReading.kernelMap.operator kernel).kernel,
          (continuationReading.kernelMap.operator kernel).sfinite,
          fun impossible => nomatch impossible⟩ :
          Semantics.Meaning (Semantics.FirstOrderContext.cons firstType scope.firstOrder)
            childResult .sfin)
        (erasedPoint scope point)
      refine Eq.trans ?_ kernelBind.symm
      dsimp only
      change lawMeasure .sfin childResult ((Recur.bind
          ((Recur.read (readScope scope capture) source).get sourceDom)
          ((Recur.read (readScope (scope.cons firstType)
            (QuasiBorel.Hom.comp capture (QuasiBorel.Space.second _ _))) continuation).get
              continuationDom)).operator family point) = _
      rw [Recur.bind_operator, ← sourceEqual family kernel fuel point, lawMeasure_sfin,
        lawMeasure_sfin, QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind]
      refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
      congr 1
      apply Measure.Kernel.ext
      intro value
      change (((Recur.read (readScope (scope.cons firstType)
          (QuasiBorel.Hom.comp capture (QuasiBorel.Space.second _ _))) continuation).get
            continuationDom).operator family (value, point)).val.map _ _ =
        (continuationReading.kernelMap.operator kernel).kernel
          (toAtomic firstType value, erasedPoint scope point)
      rw [← erasedPoint_cons scope firstType value point,
        ← continuationEqual family kernel fuel (value, point), lawMeasure_sfin]
  | @sumCases current left right childTy childGrade scope leftType rightType childResult
      scrutinee pure measurable first second firstReading secondReading firstInduction
      secondInduction =>
      intro canonical capture captured
      obtain ⟨dropped, firstCanonical, secondCanonical⟩ := canonical
      have named : (readScope scope capture).omits
          (Phrase.sumCases (scrutinee.rename scope.insert) first second) = false := by
        show (Finite.renameOption (Phrase.sumCases (scrutinee.rename scope.insert) first second)
          scope.drop).isSome = false
        rw [dropped]
        rfl
      have omitted : (readScope scope capture).omits (scrutinee.rename scope.insert) = true := by
        show (Finite.renameOption (scrutinee.rename scope.insert) scope.drop).isSome = true
        rw [scope.drop_rename scrutinee]
        rfl
      have scrutineeInterpretable : Interpretable (scrutinee.rename scope.insert) :=
        (Interpretable.of_pure pure : Interpretable scrutinee).rename scope.insert
      obtain ⟨firstDom, firstEqual⟩ :=
        firstInduction firstCanonical _ (captureAgree_cons captured leftType)
      obtain ⟨secondDom, secondEqual⟩ :=
        secondInduction secondCanonical _ (captureAgree_cons captured rightType)
      have dom := read_dom_opened _ _ named
        ⟨omitted, scrutineeInterpretable, firstDom, secondDom⟩
      refine ⟨dom, fun family kernel fuel point => ?_⟩
      obtain ⟨opened, openEqual⟩ := Recur.child_opened _ _ _ _ named dom
      rw [openEqual]
      change lawMeasure .sfin childResult ((Recur.cases
          (interpret (scrutinee.rename scope.insert) scrutineeInterpretable)
          ((Recur.read (readScope (scope.cons leftType)
            (QuasiBorel.Hom.comp capture (QuasiBorel.Space.second _ _))) first).get firstDom)
          ((Recur.read (readScope (scope.cons rightType)
            (QuasiBorel.Hom.comp capture (QuasiBorel.Space.second _ _))) second).get
              secondDom)).operator family point) =
        Sum.elim (firstReading.kernelMap.operator kernel).kernel
          (secondReading.kernelMap.operator kernel).kernel
          (Sum.elim (fun value => Sum.inl (value, erasedPoint scope point))
            (fun value => Sum.inr (value, erasedPoint scope point))
            (scrutinee.eval Semantics.base pure (erasedPoint scope point)))
      have related : toAtomic (Semantics.FirstOrder.sum leftType rightType)
          (interpret (scrutinee.rename scope.insert) scrutineeInterpretable point) =
            scrutinee.eval Semantics.base pure (erasedPoint scope point) := by
        rw [interpret_rename_at scrutinee (Interpretable.of_pure pure) scope.insert
          scrutineeInterpretable point (renameEnvironment scope.insert point)
          fun boundVar =>
            (lookup_assemble (fun boundVar => lookup (scope.insert boundVar)) boundVar point).symm]
        exact toAtomic_interpret scope.firstOrder _ scrutinee pure _ _
      rw [Recur.cases_operator, ← related]
      generalize interpret (scrutinee.rename scope.insert) scrutineeInterpretable point = value
      cases value with
      | inl value =>
          exact (firstEqual family kernel fuel (value, point)).trans
            (by rw [erasedPoint_cons]; rfl)
      | inr value =>
          exact (secondEqual family kernel fuel (value, point)).trans
            (by rw [erasedPoint_cons]; rfl)

/-- The unfoldings of the reading here stand for the kernel's unfoldings. -/
private theorem fuel_agree {result : Semantics.FirstOrder ty}
    {inner : Semantics.Derivation.Inner} (innerAgree : InnerConservative inner)
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : Semantics.PositiveBody result inner
      (Semantics.RecurScope.root environment grade ty) result body)
    (canonical : reading.Canonical) :
    ∃ bodyDom : (Recur.bodyReading body).Dom, ∀ count,
      FuelAgree environment
        (QuasiBorel.SFinite.unroll ((Recur.bodyReading body).get bodyDom) count)
        (reading.unroll count) := by
  obtain ⟨bodyDom, agree⟩ := read_agree innerAgree reading canonical _ captureAgree_root
  refine ⟨bodyDom, fun count => ?_⟩
  induction count with
  | zero =>
      intro _ _
      rw [lawMeasure_sfin]
      exact Measure.Measure.map_zero (toAtomic result) (toAtomic_measurable result)
  | succ count induction =>
      intro slot input
      have step := agree _ _ induction (slot, ofAtomicEnvironmentHom environment input)
      rw [erasedPoint_root, toAtomicEnvironment_ofAtomicEnvironment] at step
      exact step

/-- So do their least laws, at every held law. -/
private theorem least_agree {result : Semantics.FirstOrder ty}
    {inner : Semantics.Derivation.Inner} (innerAgree : InnerConservative inner)
    {body : Code (.thunk grade ty :: context) grade ty}
    (reading : Semantics.PositiveBody result inner
      (Semantics.RecurScope.root environment grade ty) result body)
    (canonical : reading.Canonical) :
    ∃ bodyDom : (Recur.bodyReading body).Dom, ∀ slot input,
      lawMeasure .sfin result
          (QuasiBorel.SFinite.least ((Recur.bodyReading body).get bodyDom) (slot, input)) =
        reading.leastKernel.kernel (toAtomicEnvironment environment input) := by
  obtain ⟨bodyDom, fuel⟩ := fuel_agree innerAgree reading canonical
  refine ⟨bodyDom, fun slot input => ?_⟩
  apply Measure.Measure.ext
  intro region measurable
  rw [reading.leastKernel_apply_measurable _ measurable, lawMeasure_sfin]
  refine (Measure.Measure.map_apply _ _ _ measurable).trans
    ((QuasiBorel.SFinite.least_apply _ _ (toAtomic_measurable result measurable)).trans ?_)
  congr 1
  funext count
  rw [← fuel count slot (toAtomicEnvironment environment input),
    ofAtomicEnvironment_toAtomicEnvironment, lawMeasure_sfin]
  exact (Measure.Measure.map_apply _ _ _ measurable).symm

/-- Both recursion rules of the graph read the body with a canonical positive
derivation, whose least kernel is the meaning. -/
private theorem recur_reading {inner : Semantics.Derivation.Inner}
    {result : Semantics.FirstOrder ty} {body : Code (.thunk grade ty :: context) grade ty}
    {meaning : Semantics.Meaning environment result grade}
    (derivation : Semantics.Derivation.graphStep inner (Phrase.recur body) environment result
      meaning) :
    ∃ reading : Semantics.PositiveBody result inner
        (Semantics.RecurScope.root environment grade ty) result body,
      reading.Canonical ∧ (grade = .prob → reading.AlmostSure) ∧
        meaning.kernel = reading.leastKernel.kernel := by
  cases grade with
  | prob =>
      rcases derivation with ⟨_, _, inhabited, ready, equal⟩ | ⟨recognized, equal⟩
      · exact ⟨_, Semantics.PositiveBody.recognizeRoot_canonical environment result inner body
          (Classical.choice inhabited), ready, equal⟩
      · exact ⟨_, Semantics.PositiveBody.recognizeRoot_canonical environment result inner body
          (Classical.choice recognized.available), recognized.almostSure, equal⟩
  | sfin =>
      obtain ⟨recognized, equal⟩ := derivation
      exact ⟨_, Semantics.PositiveBody.recognizeRoot_canonical environment result inner body
        (Classical.choice recognized.available), recognized.almostSure, equal⟩

/-- A law for the binder's position at each environment: the empty law, or at
the probability grade a Dirac law at a point the result type has there. -/
private noncomputable def heldLaw : (grade : Grade) →
    (grade = .prob → (HigherOrder.environment context).Carrier →
      Nonempty (space ty).Carrier) →
      (HigherOrder.environment context).Carrier → (space (.thunk grade ty)).Carrier
  | .sfin, _, _ => QuasiBorel.SFinite.zero _
  | .prob, inhabited, input =>
      QuasiBorel.Probability.unit _ (Classical.choice (inhabited rfl input))

end Recursion

/-- What the induction proves at each judgment. Code agrees with every kernel
the semantic graph derives for it, reading closed recursive children with
`inner`. Values and argument tuples carry no kernel. -/
private def Conservative (inner : Semantics.Derivation.Inner) {context : Ctx} :
    {judgment : Judgment} → Phrase context judgment → Prop
  | .code grade ty, source =>
      ∀ (environment : Semantics.FirstOrderContext context) (result : Semantics.FirstOrder ty)
        (meaning : Semantics.Meaning environment result grade),
        Semantics.Derivation.graphStep inner source environment result meaning →
          ∃ interpretable : Interpretable source, ∀ input,
            lawMeasure grade result (interpret source interpretable input) =
              meaning.kernel (toAtomicEnvironment environment input)
  | .val _, _ => True
  | .args _, _ => True

private theorem conservative {inner : Semantics.Derivation.Inner}
    (innerAgree : InnerConservative inner) : {context : Ctx} → {judgment : Judgment} →
    (phrase : Phrase context judgment) → Conservative inner phrase := by
  intro context judgment phrase
  induction phrase with
  | ret value =>
      intro environment result meaning derivation
      obtain ⟨pure, measurable, kernelEqual⟩ := derivation
      refine ⟨(Interpretable.of_pure pure : Interpretable value), fun input => ?_⟩
      show lawMeasure .prob result
        (Laws.unit .prob _ (interpret value (Interpretable.of_pure pure) input)) = _
      rw [lawMeasure_unit, kernelEqual,
        toAtomic_interpret environment result value pure (Interpretable.of_pure pure) input]
      rfl
  | realFn function argument =>
      intro environment result meaning derivation
      obtain ⟨pure, measurable, kernelEqual⟩ := derivation
      refine ⟨(Interpretable.of_pure pure : Interpretable argument), fun input => ?_⟩
      have equal : interpret argument (Interpretable.of_pure pure) input =
          argument.eval Semantics.base pure (toAtomicEnvironment environment input) :=
        toAtomic_interpret environment Semantics.FirstOrder.real argument pure _ input
      show lawMeasure .prob result (Laws.unit .prob _
        (realFunctionValue function (interpret argument (Interpretable.of_pure pure) input))) = _
      rw [lawMeasure_unit, kernelEqual]
      exact congrArg (Measure.Measure.dirac _) (congrArg (Semantics.realFunction function) equal)
  | prim primitive arguments =>
      intro environment result meaning derivation
      cases primitive with
      | uniform =>
          cases arguments
          have kernelEqual : meaning.kernel = (Semantics.Meaning.uniform environment).kernel :=
            derivation
          refine ⟨trivial, fun input => ?_⟩
          rw [lawMeasure_eq, kernelEqual]
          exact uniformLaw_toGiry
      | categorical count nonzero =>
          cases arguments with
          | argsCons weights rest =>
              cases rest
              obtain ⟨pure, measurable, kernelEqual⟩ := derivation
              refine ⟨⟨(Interpretable.of_pure pure : Interpretable weights), trivial⟩,
                fun input => ?_⟩
              rw [lawMeasure_eq, kernelEqual]
              refine (@categoricalValue_toGiry count nonzero
                (interpret weights (Interpretable.of_pure pure) input)).trans ?_
              exact congrArg (Semantics.laneDraw count)
                (toAtomic_interpret environment
                  (Semantics.FirstOrder.tensor [count] Semantics.FirstOrder.nnreal) weights pure
                  (Interpretable.of_pure pure) input)
  | lift source induction =>
      intro environment result meaning derivation
      obtain ⟨sourceMeaning, sourceDerivation, kernelEqual⟩ := derivation
      obtain ⟨interpretable, equal⟩ :=
        induction environment result sourceMeaning sourceDerivation
      refine ⟨interpretable, fun input => ?_⟩
      rw [kernelEqual, ← equal input, lawMeasure_eq, lawMeasure_eq]
      rfl
  | bind source continuation sourceInduction continuationInduction =>
      intro environment result meaning derivation
      obtain ⟨firstType, sourceMeaning, continuationMeaning, sourceDerivation,
        continuationDerivation, kernelEqual⟩ := derivation
      obtain ⟨sourceInterpretable, sourceEqual⟩ :=
        sourceInduction environment firstType sourceMeaning sourceDerivation
      obtain ⟨continuationInterpretable, continuationEqual⟩ :=
        continuationInduction (Semantics.FirstOrderContext.cons firstType environment) result
          continuationMeaning continuationDerivation
      refine ⟨⟨sourceInterpretable, continuationInterpretable⟩, fun input => ?_⟩
      change lawMeasure _ result (Laws.sequence _ _ (interpret source sourceInterpretable)
        (interpret continuation continuationInterpretable) input) = _
      rw [Laws.sequence_apply, kernelEqual, Semantics.Meaning.bind_apply, lawMeasure_eq,
        Laws.embed_bind, QuasiBorel.SFinite.bind_val, Measure.Measure.map_bind,
        Laws.embed_widenLeft, ← sourceEqual input, lawMeasure_eq]
      refine Eq.trans ?_ (Measure.Measure.bind_map _ _ _ _).symm
      congr 1
      apply Measure.Kernel.ext
      intro point
      change (QuasiBorel.Hom.toFun (Laws.embed _ _) (QuasiBorel.Hom.toFun (Laws.widenRight _ _ _)
        (interpret continuation continuationInterpretable (point, input)))).val.map _ _ =
          continuationMeaning.kernel
            (toAtomicEnvironment (Semantics.FirstOrderContext.cons firstType environment)
              (point, input))
      rw [Laws.embed_widenRight, ← lawMeasure_eq]
      exact continuationEqual (point, input)
  | score weight =>
      intro environment result meaning derivation
      obtain ⟨pure, measurable, kernelEqual⟩ := derivation
      refine ⟨(Interpretable.of_pure pure : Interpretable weight), fun input => ?_⟩
      have equal : interpret weight (Interpretable.of_pure pure) input =
          weight.eval Semantics.base pure (toAtomicEnvironment environment input) :=
        toAtomic_interpret environment Semantics.FirstOrder.nnreal weight pure _ input
      rw [kernelEqual, Semantics.Meaning.score_apply, lawMeasure_eq]
      change (scoreValue (interpret weight (Interpretable.of_pure pure) input)).val.map _ _ = _
      rw [scoreValue_apply, QuasiBorel.SFinite.map_val, QuasiBorel.SFinite.score_val,
        Measure.Measure.map_smul,
        Measure.Measure.map_dirac, Measure.Measure.map_smul, Measure.Measure.map_dirac, equal]
      rfl
  | normalize source induction =>
      intro environment result meaning derivation
      obtain ⟨sourceMeaning, sourceDerivation, ready, kernelEqual⟩ := derivation
      obtain ⟨interpretable, equal⟩ :=
        induction environment result sourceMeaning sourceDerivation
      have measureEqual : ∀ input,
          (interpret source interpretable input).val.map (toAtomic result)
              (toAtomic_measurable result) =
            sourceMeaning.kernel (toAtomicEnvironment environment input) :=
        fun input => (lawMeasure_eq .sfin result _).symm.trans (equal input)
      have sourceReady : ∀ input,
          Measure.Measure.IsNormalizable (interpret source interpretable input).val :=
        fun input => normalizable_of_map (toAtomic result) (toAtomic_measurable result) (by
          rw [measureEqual input]
          exact ready (toAtomicEnvironment environment input))
      refine ⟨⟨interpretable, fun _ => sourceReady⟩, fun input => ?_⟩
      rw [kernelEqual, Semantics.Meaning.normalize_apply, lawMeasure_eq]
      change (QuasiBorel.SFinite.normalize (interpret source interpretable) sourceReady
        input).val.val.map _ _ = _
      rw [QuasiBorel.SFinite.normalize_val, ← Measure.Measure.normalize_map]
      exact Measure.Measure.normalize_congr (measureEqual input) _ _
  | sumCases scrutinee first second _ firstInduction secondInduction =>
      intro environment result meaning derivation
      obtain ⟨leftType, rightType, pure, measurable, firstMeaning, secondMeaning,
        firstDerivation, secondDerivation, kernelEqual⟩ := derivation
      obtain ⟨firstInterpretable, firstEqual⟩ :=
        firstInduction (Semantics.FirstOrderContext.cons leftType environment) result
          firstMeaning firstDerivation
      obtain ⟨secondInterpretable, secondEqual⟩ :=
        secondInduction (Semantics.FirstOrderContext.cons rightType environment) result
          secondMeaning secondDerivation
      refine ⟨⟨(Interpretable.of_pure pure : Interpretable scrutinee), firstInterpretable,
        secondInterpretable⟩,
        fun input => ?_⟩
      have related := toAtomic_interpret environment
        (Semantics.FirstOrder.sum leftType rightType) scrutinee pure
        (Interpretable.of_pure pure) input
      rw [kernelEqual, Semantics.Meaning.sumCases_apply, ← related]
      change lawMeasure _ result (sumCases (interpret scrutinee (Interpretable.of_pure pure))
        (interpret first firstInterpretable) (interpret second secondInterpretable) input) = _
      rw [sumCases_apply]
      generalize interpret scrutinee (Interpretable.of_pure pure) input = value
      cases value with
      | inl value => exact firstEqual (value, input)
      | inr value => exact secondEqual (value, input)
  | force _ =>
      intro _ _ _ derivation
      exact (derivation : False).elim
  | vmap values body _ bodyInduction =>
      intro environment result meaning derivation
      obtain ⟨argumentType, pure, _, bodyMeaning, bodyDerivation, kernelEqual⟩ := derivation
      obtain ⟨interpretable, equal⟩ :=
        bodyInduction (Semantics.FirstOrderContext.cons argumentType environment)
          result.tensor_element bodyMeaning bodyDerivation
      refine ⟨⟨(Interpretable.of_pure pure : Interpretable values), interpretable⟩,
        fun input => ?_⟩
      rw [kernelEqual, lawMeasure_eq]
      change (QuasiBorel.Hom.toFun (Laws.embed _ _)
        (QuasiBorel.Hom.toFun (Laws.map _ (ofEntries _ _))
          (QuasiBorel.Hom.toFun (Laws.product _ _
            (vmapFactor (interpret values (Interpretable.of_pure pure))
              (interpret body interpretable))) input))).val.map _ _ = _
      rw [Laws.embed_map, QuasiBorel.SFinite.map_val, Measure.Measure.map_comp, Laws.embed_product]
      refine product_entries_read (toAtomic_measurable result.tensor_element) input _ _ _ _
        fun index => ?_
      have entry := congrFun (toAtomic_interpret environment
        (Semantics.FirstOrder.tensor _ argumentType) values pure (Interpretable.of_pure pure) input)
        index
      refine (lawMeasure_eq _ result.tensor_element
        (interpret body interpretable
          (interpret values (Interpretable.of_pure pure) input index, input))).symm.trans
        ((equal (interpret values (Interpretable.of_pure pure) input index, input)).trans ?_)
      show bodyMeaning.kernel (toAtomic argumentType
          (interpret values (Interpretable.of_pure pure) input index),
          toAtomicEnvironment environment input) = _
      rw [show toAtomic argumentType (interpret values (Interpretable.of_pure pure) input index) =
        _ from entry]
      rfl
  | superpose countable body induction =>
      intro environment result meaning derivation
      obtain ⟨bodyMeaning, bodyDerivation, kernelEqual⟩ := derivation
      obtain ⟨interpretable, equal⟩ :=
        induction (Semantics.FirstOrderContext.cons countable.firstOrder environment) result
          bodyMeaning bodyDerivation
      refine ⟨interpretable, fun input => ?_⟩
      rw [kernelEqual]
      show (QuasiBorel.SFinite.map (toAtomic result)
          (superposeValue countable (interpret body interpretable) input)).val.map
            (fun value => value) (read_measurable result) =
        Semantics.Meaning.superposeKernel environment countable result bodyMeaning.kernel
          (toAtomicEnvironment environment input)
      rw [superposeValue_apply, QuasiBorel.SFinite.map_sum, QuasiBorel.SFinite.Law.sum_val,
        Measure.Measure.map_sum, Semantics.Meaning.superposeKernel_apply]
      apply congrArg Measure.Measure.sum
      funext position
      cases (countable.enumeration Semantics.base).decode position with
      | none =>
          dsimp only
          rw [QuasiBorel.SFinite.map_zero, QuasiBorel.SFinite.zero_val, Measure.Measure.map_zero]
      | some value =>
          refine (equal (ofAtomic countable.firstOrder value, input)).trans ?_
          show bodyMeaning.kernel (toAtomic countable.firstOrder
              (ofAtomic countable.firstOrder value), toAtomicEnvironment environment input) = _
          rw [toAtomic_ofAtomic]
  | mem key body induction =>
      intro environment result meaning derivation
      obtain ⟨bodyMeaning, bodyDerivation, kernelEqual⟩ := derivation
      obtain ⟨interpretable, equal⟩ :=
        induction (Semantics.FirstOrderContext.cons key.countable.firstOrder environment)
          result.memo_result bodyMeaning bodyDerivation
      refine ⟨Interpretable.mem_firstOrder key interpretable result.memo_result, fun input => ?_⟩
      rw [kernelEqual, interpret_mem_firstOrder key body interpretable result.memo_result]
      refine Measure.Pi.IsProduct.ext
        (memValue_isProduct key result.memo_result (interpret body interpretable) input)
        ((Semantics.Meaning.mem_isProduct key bodyMeaning _).congr_laws fun value => ?_)
      refine Eq.trans ?_ (equal (ofAtomic key.countable.firstOrder value, input)).symm
      show _ = bodyMeaning.kernel (toAtomic key.countable.firstOrder
        (ofAtomic key.countable.firstOrder value), toAtomicEnvironment environment input)
      rw [toAtomic_ofAtomic]
  | @recur context grade ty body _ =>
      intro environment result meaning derivation
      obtain ⟨reading, canonical, ready, kernelEqual⟩ := recur_reading derivation
      obtain ⟨bodyDom, least⟩ := least_agree innerAgree reading canonical
      have mass : ∀ slot input,
          Real.ENNReal.iSup (fun count => (QuasiBorel.SFinite.unroll
            ((Recur.bodyReading body).get bodyDom) count (slot, input)).val Measure.Set.univ) =
            reading.leastKernel.kernel (toAtomicEnvironment environment input)
              Measure.Set.univ := by
        intro slot input
        rw [← QuasiBorel.SFinite.least_apply _ _ (space ty).toMeasurable.univ,
          ← least slot input, lawMeasure_sfin]
        refine Eq.trans ?_ (Measure.Measure.map_apply _ _ _ result.space.univ).symm
        rw [Measure.Set.preimage_univ]
      have inhabited : grade = .prob → ∀ input : (HigherOrder.environment context).Carrier,
          Nonempty (space ty).Carrier := by
        intro probability input
        have positive : Real.ENNReal.lt Real.ENNReal.zero
            (reading.leastKernel.kernel (toAtomicEnvironment environment input)
              Measure.Set.univ) := by
          rw [ready probability (toAtomicEnvironment environment input)]
          exact Real.ENNReal.zero_lt_iff_ne_zero.mpr Real.ENNReal.one_ne_zero
        obtain ⟨value, _⟩ := Measure.Measure.exists_mem_of_positive _ positive
        exact ⟨ofAtomic result value⟩
      have interpretable : Interpretable (Phrase.recur body) :=
        Interpretable.recur bodyDom (heldLaw grade inhabited) fun probability input =>
          (mass _ input).trans (ready probability _)
      refine ⟨interpretable, fun input => ?_⟩
      have embedded := congrArg
        (fun family : QuasiBorel.SFinite.FamilyHom (HigherOrder.environment context) (space ty) =>
          lawMeasure .sfin result (family input))
        (interpret_recur_embed body interpretable)
      rw [kernelEqual, ← lawMeasure_embed]
      exact embedded.trans
        (least (Recur.holder grade ty context interpretable.2.1 input) input)
  | _ => trivial

/-- The loop-free graph reads no recursion, so every child it reads agrees. -/
private theorem noLoop_conservative : InnerConservative Semantics.Derivation.noLoop :=
  fun _ _ _ _ reading => (reading : False).elim

/-- The full graph reads closed recursive children with the loop-free graph,
and every child it reads agrees: it is interpretable, and its law stands for the
kernel's measure at the carried environment. -/
@[trust_claim] theorem flat_conservative {context : Ctx} {grade : Grade} {ty : Ty}
    (source : Code context grade ty) (environment : Semantics.FirstOrderContext context)
    (result : Semantics.FirstOrder ty) (meaning : Semantics.Meaning environment result grade)
    (reading : Semantics.Derivation.flat.read source environment result meaning) :
    ∃ interpretable : Interpretable source, ∀ input,
      lawMeasure grade result (interpret source interpretable input) =
        meaning.kernel (toAtomicEnvironment environment input) :=
  conservative noLoop_conservative source environment result meaning reading

/-- Every program agrees with every kernel the semantic graph derives for it:
it is interpretable, and its law stands for the kernel's measure at the carried
environment. -/
@[trust_claim] theorem derivation_conservative {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : Semantics.FirstOrderContext context} {result : Semantics.FirstOrder ty}
    {source : Code context grade ty} {meaning : Semantics.Meaning environment result grade}
    (derivation : Semantics.Derivation source meaning) :
    ∃ interpretable : Interpretable source, ∀ input,
      lawMeasure grade result (interpret source interpretable input) =
        meaning.kernel (toAtomicEnvironment environment input) :=
  conservative flat_conservative source environment result meaning derivation

/-- A first-order program with a kernel meaning has the same meaning here. -/
@[trust_claim] theorem interpret_conservative {context : Ctx} {grade : Grade} {ty : Ty}
    {environment : Semantics.FirstOrderContext context} {result : Semantics.FirstOrder ty}
    {source : Code context grade ty}
    (kernel : Semantics.Interpretation environment result source) :
    ∃ interpretable : Interpretable source, ∀ input,
      lawMeasure grade result (interpret source interpretable input) =
        kernel.meaning.kernel (toAtomicEnvironment environment input) :=
  derivation_conservative kernel.derivation

/-- A first-order probability law read as its Giry law on the kernel carrier. -/
@[trust_claim] noncomputable def toGiryValue {ty : Ty} (result : Semantics.FirstOrder ty) :
    QuasiBorel.Hom (laws .prob (space ty))
      (QuasiBorel.Space.ofMeasurable Measure.Real.borel (Measure.Giry.space result.space)) :=
  QuasiBorel.Hom.comp (QuasiBorel.Probability.StandardBorel.toGiryHom result.standardBorel)
    (QuasiBorel.Probability.map (toAtomic result))

/-- Conservativity as an equation of morphisms against the kernel's QBS value. -/
@[trust_claim] theorem interpret_probabilityValue {context : Ctx} {ty : Ty}
    {environment : Semantics.FirstOrderContext context} {result : Semantics.FirstOrder ty}
    {source : Code context .prob ty}
    (kernel : Semantics.Interpretation environment result source) :
    ∃ interpretable : Interpretable source,
      QuasiBorel.Hom.comp (toGiryValue result) (interpret source interpretable) =
        QuasiBorel.Hom.comp kernel.probabilityValue (toAtomicEnvironmentHom environment) := by
  obtain ⟨interpretable, equal⟩ := interpret_conservative kernel
  refine ⟨interpretable, ?_⟩
  apply QuasiBorel.Hom.ext
  intro input
  apply Subtype.ext
  exact equal input

/-- Conservativity reads the whole law morphism as the old kernel. -/
@[trust_claim] theorem interpret_firstOrderKernel {Γ : Ctx} {g : Grade} {τ : Ty}
    {e : Semantics.FirstOrderContext Γ} {o : Semantics.FirstOrder τ} {p : Code Γ g τ}
    (i : Semantics.Interpretation e o p) :
    ∃ h : Interpretable p,
      firstOrderKernel e o (QuasiBorel.Hom.comp (Laws.embed g (space τ)) (interpret p h)) =
        i.meaning.kernel := by
  obtain ⟨h, equal⟩ := interpret_conservative i
  refine ⟨h, ?_⟩
  apply Measure.Kernel.ext
  intro ρ
  rw [firstOrderKernel_apply, QuasiBorel.Hom.comp_apply, lawMeasure_embed, equal,
    toAtomicEnvironment_ofAtomicEnvironment]

namespace FirstOrderInterpretation

variable {Γ : Ctx} {g : Grade} {τ : Ty} {e : Semantics.FirstOrderContext Γ}
  {o : Semantics.FirstOrder τ} {p : Code Γ g τ}

/-- A program the kernel semantics interprets is interpretable here. -/
@[trust_claim] theorem ofInterpretation (i : Semantics.Interpretation e o p) :
    FirstOrderInterpretation e o p :=
  ⟨(interpret_conservative i).elim fun interpretable _ => interpretable⟩

/-- Its kernel is the kernel semantics' kernel. -/
@[trust_claim] theorem kernel_ofInterpretation (i : Semantics.Interpretation e o p) :
    (ofInterpretation i).kernel = i.meaning.kernel := by
  obtain ⟨_, equal⟩ := interpret_conservative i
  apply Measure.Kernel.ext
  intro ρ
  rw [kernel_apply, equal, toAtomicEnvironment_ofAtomicEnvironment]

/-- A normalizability fact stated at the kernel semantics' kernel holds at the
kernel here, whichever evidence interprets the program: both evidences are one
proof, and the kernels agree. -/
@[trust_claim] theorem kernel_normalizable_of_interpretation (i : Semantics.Interpretation e o p)
    (interpretable : Interpretable p)
    (fact : ∀ ρ, Measure.Measure.IsNormalizable (i.meaning.kernel ρ))
    (ρ : Env Semantics.base Γ) :
    Measure.Measure.IsNormalizable
      ((⟨interpretable⟩ : FirstOrderInterpretation e o p).kernel ρ) := by
  rw [show (⟨interpretable⟩ : FirstOrderInterpretation e o p) = ofInterpretation i from rfl,
    kernel_ofInterpretation]
  exact fact ρ

/-- A recursion's kernel is the least kernel of the kernel semantics' reading
of its body, and each unfolding of the body's reading here, at any held law,
stands for that reading's unfolding. -/
@[trust_claim] theorem kernel_recur_unroll {body : Code (.thunk g τ :: Γ) g τ}
    (i : Semantics.Interpretation e o (Phrase.recur body)) :
    ∃ reading : Semantics.PositiveBody o Semantics.Derivation.flat
        (Semantics.RecurScope.root e g τ) o body,
      (ofInterpretation i).kernel = reading.leastKernel.kernel ∧
        ∀ count slot ρ, lawMeasure .sfin o (QuasiBorel.SFinite.unroll
          ((Recur.bodyReading body).get (ofInterpretation i).interpretable.1) count
            (slot, ofAtomicEnvironmentHom e ρ)) = reading.unroll count ρ := by
  obtain ⟨reading, canonical, _, kernelEqual⟩ := recur_reading i.derivation
  obtain ⟨_, fuel⟩ := fuel_agree flat_conservative reading canonical
  exact ⟨reading, (kernel_ofInterpretation i).trans kernelEqual, fun count => fuel count⟩

/-- Binding a source whose kernel-semantics kernel is a point mass at one
environment runs the body at that point beside the environment. -/
@[trust_claim] theorem kernel_bind_dirac {left right : Grade} {first result : Ty}
    (a : Semantics.FirstOrder first) {o : Semantics.FirstOrder result}
    {source : Code Γ left first} {body : Code (first :: Γ) right result}
    (i : FirstOrderInterpretation e o (.bind source body))
    (sourceInterpretation : Semantics.Interpretation e a source)
    (bodyMeaning : FirstOrderInterpretation (Semantics.FirstOrderContext.cons a e) o body)
    {ρ : Env Semantics.base Γ} {value : first.denote Semantics.base}
    (law : sourceInterpretation.meaning.kernel ρ = Measure.Measure.dirac a.space value) :
    i.kernel ρ = bodyMeaning.kernel (value, ρ) :=
  kernel_bind_point a i (ofInterpretation sourceInterpretation) bodyMeaning
    ((congrArg (fun kernel : Measure.Kernel e.space a.space => kernel ρ)
      (kernel_ofInterpretation sourceInterpretation)).trans law)

end FirstOrderInterpretation

end RePPL.Ch.HigherOrder
