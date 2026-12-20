module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Api
public import RePPL.Inference.Density.Condition.Request
public import RePPL.Inference.Density.Law
public import RePPL.Inference.Density.Combinators
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import Probability.QuasiBorel.SFinite.Product
import RePPL.Ch.Meaning.Safe.Tactic
meta import RePPL.Inference.Core.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Density.Condition.Rules

open Probability Probability.QuasiBorel
open Probability.Measure hiding Space
open Probability.Real (ENNReal NNReal)
open Ch Ch.Syntax.Binding Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.FirstOrder.Values
open Density.Law (densityAt densityCodeAt scalarWeight sectionWeight)

/-- Rank for direct prior-emission conditioning synthesis. -/
def priorEmissionRank : Core.Rules.PolicyRank := { category := .exact, value := 1400 }

/-- Rank for multi-step latent prefix conditioning synthesis. -/
def bindLatentRank : Core.Rules.PolicyRank := { category := .exact, value := 1200 }

/-- Rank for chaining additional observations onto a conditioned model. -/
def extendObservationRank : Core.Rules.PolicyRank := { category := .exact, value := 1250 }

section RenamingHelpers

/-- Swap the two newest variables in a context. -/
def swapTopTwo {first second : Ty} {context : Ctx} :
    Renaming (first :: second :: context) (second :: first :: context) :=
  Renaming.extend
    (Renaming.extend (Renaming.skip second (Renaming.weaken first)) .head) (.tail .head)

/-- Looking up a variable through `swapTopTwo` swaps the top two entries of the
environment. -/
@[trust_claim] theorem lookup_swapTopTwo {first second : Ty} {context : Ctx}
    (a : (space first).Carrier) (b : (space second).Carrier)
    (env : (environment context).Carrier) {ty : Ty}
    (boundVar : Var (first :: second :: context) ty) :
    lookup (swapTopTwo boundVar) ((b, (a, env)) : (environment (second :: first :: context)).Carrier) =
      lookup boundVar ((a, (b, env)) : (environment (first :: second :: context)).Carrier) := by
  cases boundVar with
  | head => rfl
  | tail rest =>
      cases rest with
      | head => rfl
      | tail deeper => rfl

/-- Skip two binders above the head variable while preserving the head variable
and shifting the remaining context past a third binder. -/
def skipTwoAfterHead {head a b skip : Ty} {context : Ctx} :
    Renaming (head :: context) (a :: b :: head :: skip :: context) :=
  Renaming.skip a (Renaming.skip b (Renaming.lift (Renaming.weaken skip)))

@[trust_claim] theorem lookup_skipTwoAfterHead {head a b skip : Ty} {context : Ctx}
    (va : (space a).Carrier) (vb : (space b).Carrier)
    (vh : (space head).Carrier) (vs : (space skip).Carrier)
    (env : (environment context).Carrier) {ty : Ty}
    (boundVar : Var (head :: context) ty) :
    lookup (skipTwoAfterHead (a := a) (b := b) (skip := skip) boundVar)
        ((va, (vb, (vh, (vs, env)))) : (environment (a :: b :: head :: skip :: context)).Carrier) =
      lookup boundVar ((vh, env) : (environment (head :: context)).Carrier) := by
  cases boundVar <;> rfl

/-- Skip one binder above the head variable and weaken the tail past one extra
binder. -/
def skipOneAfterHead {head a skip : Ty} {context : Ctx} :
    Renaming (head :: context) (a :: head :: skip :: context) :=
  Renaming.skip a (Renaming.lift (Renaming.weaken skip))

@[trust_claim] theorem lookup_skipOneAfterHead {head a skip : Ty} {context : Ctx}
    (va : (space a).Carrier) (vh : (space head).Carrier) (vs : (space skip).Carrier)
    (env : (environment context).Carrier) {ty : Ty}
    (boundVar : Var (head :: context) ty) :
    lookup (skipOneAfterHead (a := a) (skip := skip) boundVar)
        ((va, (vh, (vs, env))) : (environment (a :: head :: skip :: context)).Carrier) =
      lookup boundVar ((vh, env) : (environment (head :: context)).Carrier) := by
  cases boundVar <;> rfl

/-- Substitution projecting the first coordinate of a pair at the head of a
context. -/
def firstProjSubst {Z X : Ty} {context : Ctx} :
    Substitution (Z :: context) (.product Z X :: context)
  | _, .head => .projectFirst (.var .head)
  | _, .tail rest => .var (.tail rest)

private theorem firstProjSubst_safe {Z X : Ty} {context : Ctx} :
    ∀ {t : Ty} (v : Var (Z :: context) t),
      Safe (firstProjSubst (Z := Z) (X := X) (context := context) v) Set.univ
  | _, .head => Safe.projectFirst (Safe.var _)
  | _, .tail rest => Safe.var (.tail rest)

end RenamingHelpers

section LawLemmas

/-- Pushing a weighted point along `(z, x)` pairs the point with `x` while
keeping its weight. -/
private theorem costrength_weightedPoint {Z X : Core.Law.QSpace} (w : ENNReal)
    (z : Z.Carrier) (x : X.Carrier) :
    SFinite.costrength Z X (SFinite.weightedPoint Z (w, z), x) =
      SFinite.weightedPoint (Space.product Z X) (w, (z, x)) := by
  apply SFinite.Law.ext
  rw [SFinite.costrength_val, SFinite.weightedPoint_val, SFinite.weightedPoint_val,
    Measure.map_smul, Measure.map_dirac]
  rfl

/-- Pushing a bind along `costrength (·, x)` commutes inside the bind. -/
private theorem costrength_bind_left {U Z X : Core.Law.QSpace}
    (law : SFinite.Law U) (kernel : Hom U (SFinite.object Z)) (x : X.Carrier) :
    SFinite.costrength Z X (SFinite.bind law kernel, x) =
      SFinite.bind law
        (Hom.comp (SFinite.costrength Z X) (Space.pair kernel (Hom.constant U X x))) := by
  rw [SFinite.costrength_apply, SFinite.map_bind]
  apply congrArg (SFinite.bind law)
  apply Hom.ext
  intro u
  exact (SFinite.costrength_apply (kernel u) x).symm

/-- Core Fubini law for prior-emission disintegration with an arbitrary latent
projection: drawing `z ~ prior`, emitting `x ~ weight(x, z) · obsRef`, and
returning `(proj z, x)` satisfies `ConditionsLaw` with the slice
`x ↦ map proj (weight(x, ·) · prior)`. -/
@[trust_claim] theorem conditionsLaw_prior_emission {Z Z' X : Core.Law.QSpace}
    (prior : SFinite.Law Z) (obsRef : SFinite.Law X)
    (weight : Hom (Space.product X Z) SFinite.weightSpace) (proj : Hom Z Z') :
    let jointKernel : Hom (Space.product Z X) (SFinite.object (Space.product Z' X)) :=
      Hom.comp (SFinite.weightedPoint (Space.product Z' X))
        (Space.pair (Hom.comp weight (Space.swap Z X))
          (Space.productMap proj (Hom.identity X)))
    let slice : Hom X (SFinite.object Z') :=
      SFinite.bindContext (Hom.constant X (SFinite.object Z) prior)
        (Hom.comp (SFinite.weightedPoint Z')
          (Space.pair weight (Hom.comp proj (Space.second X Z))))
    ConditionsLaw
      (SFinite.bind prior
        (SFinite.bindContext (Hom.constant Z (SFinite.object X) obsRef) jointKernel))
      obsRef slice := by
  intro jointKernel slice
  unfold ConditionsLaw reverseSemiproductLaw
  rw [SFinite.bind_comm prior obsRef jointKernel]
  apply congrArg (SFinite.bind obsRef)
  apply Hom.ext
  intro x
  rw [SFinite.bindContext_apply]
  change SFinite.bind prior _ = SFinite.costrength Z' X (slice x, x)
  have sliceEq : slice x = SFinite.bind prior
      (Space.curry
        (Hom.comp (SFinite.weightedPoint Z')
          (Space.pair weight (Hom.comp proj (Space.second X Z)))) x) :=
    SFinite.bindContext_apply _ _ x
  rw [sliceEq, costrength_bind_left]
  apply congrArg (SFinite.bind prior)
  apply Hom.ext
  intro z
  exact (costrength_weightedPoint (weight (x, z)) (proj z) x).symm

/-- Core Fubini law for prefixing an independent or hierarchical latent draw `u`
before a conditioned sub-model `rest`. -/
@[trust_claim] theorem conditionsLaw_bind_latent {U Z X : Core.Law.QSpace}
    (first : SFinite.Law U) (obsRef : SFinite.Law X)
    (restSlice : Hom (Space.product X U) (SFinite.object Z)) :
    let jointKernel : Hom (Space.product U X) (SFinite.object (Space.product Z X)) :=
      Hom.comp (SFinite.costrength Z X)
        (Space.pair (Hom.comp restSlice (Space.swap U X)) (Space.second U X))
    let slice : Hom X (SFinite.object Z) :=
      SFinite.bindContext (Hom.constant X (SFinite.object U) first) restSlice
    ConditionsLaw
      (SFinite.bind first
        (SFinite.bindContext (Hom.constant U (SFinite.object X) obsRef) jointKernel))
      obsRef slice := by
  intro jointKernel slice
  unfold ConditionsLaw reverseSemiproductLaw
  rw [SFinite.bind_comm first obsRef jointKernel]
  apply congrArg (SFinite.bind obsRef)
  apply Hom.ext
  intro x
  rw [SFinite.bindContext_apply]
  change SFinite.bind first _ = SFinite.costrength Z X (slice x, x)
  have sliceEq : slice x = SFinite.bind first (Space.curry restSlice x) :=
    SFinite.bindContext_apply _ _ x
  rw [sliceEq, costrength_bind_left]
  apply congrArg (SFinite.bind first)
  apply Hom.ext
  intro u
  rfl

/-- Pushing a weighted point along any QBS morphism pushes its support point
while keeping its weight. -/
private theorem map_weightedPoint {A B : Core.Law.QSpace} (f : Hom A B) (w : ENNReal)
    (a : A.Carrier) :
    SFinite.map f (SFinite.weightedPoint A (w, a)) = SFinite.weightedPoint B (w, f a) := by
  apply SFinite.Law.ext
  rw [SFinite.map_val, SFinite.weightedPoint_val, SFinite.weightedPoint_val,
    Measure.map_smul, Measure.map_dirac]

/-- Core Fubini law for extending a conditioned model on `(Z, X₁)` with a second
observation `X₂` against `obsRef₁ ⊗ obsRef₂`. -/
@[trust_claim] theorem conditionsLaw_extend_observation.{u}
    {Z X₁ X₂ : QuasiBorel.Space.{0, u} SFinite.realSource}
    (obsRef₁ : SFinite.Law X₁) (obsRef₂ : SFinite.Law X₂)
    (baseSlice : Hom X₁ (SFinite.object Z))
    (weight₂ : Hom (Space.product X₂ (Space.product Z X₁)) SFinite.weightSpace)
    (step : Hom (Space.product Z X₁) (SFinite.object (Space.product Z (Space.product X₁ X₂))))
    (stepEq : ∀ z x₁, step (z, x₁) = SFinite.bind obsRef₂
      (Hom.comp (SFinite.weightedPoint (Space.product Z (Space.product X₁ X₂)))
        (Space.pair
          (Hom.comp weight₂
            (Space.pair (Hom.identity X₂) (Hom.constant X₂ (Space.product Z X₁) (z, x₁))))
          (Space.pair (Hom.constant X₂ Z z)
            (Space.pair (Hom.constant X₂ X₁ x₁) (Hom.identity X₂))))))
    (slice : Hom (Space.product X₁ X₂) (SFinite.object Z))
    (sliceEq : ∀ x₁ x₂, slice (x₁, x₂) = SFinite.weight
      (Hom.comp weight₂
        (Space.pair (Hom.constant Z X₂ x₂) (Space.pair (Hom.identity Z) (Hom.constant Z X₁ x₁))))
      (baseSlice x₁)) :
    ConditionsLaw (SFinite.bind (reverseSemiproductLaw obsRef₁ baseSlice) step)
      (SFinite.product X₁ X₂ (obsRef₁, obsRef₂)) slice := by
  unfold ConditionsLaw reverseSemiproductLaw
  rw [SFinite.bind_assoc, SFinite.product_bind]
  apply congrArg (SFinite.bind obsRef₁)
  apply Hom.ext
  intro x₁
  rw [SFinite.bindContext_apply]
  have lhsStep :
      (Hom.comp (SFinite.extend step)
        (Hom.comp (SFinite.costrength Z X₁) (Space.pair baseSlice (Hom.identity X₁)))) x₁ =
        SFinite.bind (SFinite.costrength Z X₁ (baseSlice x₁, x₁)) step := rfl
  rw [lhsStep, SFinite.costrength_apply, SFinite.bind_map]
  let w₁ : Hom (Space.product X₂ Z) SFinite.weightSpace :=
    Hom.comp weight₂
      (Space.pair (Space.first X₂ Z)
        (Space.pair (Space.second X₂ Z) (Hom.constant (Space.product X₂ Z) X₁ x₁)))
  let embedX₁ : Hom X₂ (Space.product X₁ X₂) :=
    Space.pair (Hom.constant X₂ X₁ x₁) (Hom.identity X₂)
  let push : Hom (Space.product Z X₂) (Space.product Z (Space.product X₁ X₂)) :=
    Space.productMap (Hom.identity Z) embedX₁
  have baseComm := congrArg (SFinite.map push)
    (conditionsLaw_prior_emission (baseSlice x₁) obsRef₂ w₁ (Hom.identity Z))
  dsimp only [ConditionsLaw, reverseSemiproductLaw] at baseComm
  rw [SFinite.map_bind, SFinite.map_bind] at baseComm
  have lhsEq :
      SFinite.bind (baseSlice x₁)
          (Hom.comp step (Space.pair (Hom.identity Z) (Hom.constant Z X₁ x₁))) =
        SFinite.bind (baseSlice x₁)
          (Hom.comp (SFinite.extend (Hom.comp (SFinite.unit _) push))
            (SFinite.bindContext (Hom.constant Z (SFinite.object X₂) obsRef₂)
              (Hom.comp (SFinite.weightedPoint (Space.product Z X₂))
                (Space.pair (Hom.comp w₁ (Space.swap Z X₂))
                  (Space.productMap (Hom.identity Z) (Hom.identity X₂)))))) := by
    apply congrArg (SFinite.bind (baseSlice x₁))
    apply Hom.ext
    intro z
    have rhsEval :
        (Hom.comp (SFinite.extend (Hom.comp (SFinite.unit _) push))
          (SFinite.bindContext (Hom.constant Z (SFinite.object X₂) obsRef₂)
            (Hom.comp (SFinite.weightedPoint (Space.product Z X₂))
              (Space.pair (Hom.comp w₁ (Space.swap Z X₂))
                (Space.productMap (Hom.identity Z) (Hom.identity X₂)))))) z =
        SFinite.map push
          (SFinite.bind obsRef₂
            (Space.curry
              (Hom.comp (SFinite.weightedPoint (Space.product Z X₂))
                (Space.pair (Hom.comp w₁ (Space.swap Z X₂))
                  (Space.productMap (Hom.identity Z) (Hom.identity X₂)))) z)) :=
      congrArg (SFinite.map push) (SFinite.bindContext_apply _ _ z)
    rw [rhsEval, SFinite.map_bind]
    refine (stepEq z x₁).trans ?_
    apply congrArg (SFinite.bind obsRef₂)
    apply Hom.ext
    intro x₂
    exact (map_weightedPoint push (weight₂ (x₂, (z, x₁))) (z, x₂)).symm
  have rhsEq :
      SFinite.bind obsRef₂
          (Hom.comp (SFinite.extend (Hom.comp (SFinite.unit _) push))
            (Hom.comp (SFinite.costrength Z X₂)
              (Space.pair
                (SFinite.bindContext (Hom.constant X₂ (SFinite.object Z) (baseSlice x₁))
                  (Hom.comp (SFinite.weightedPoint Z)
                    (Space.pair w₁ (Hom.comp (Hom.identity Z) (Space.second X₂ Z)))))
                (Hom.identity X₂)))) =
        SFinite.bind obsRef₂
          (Space.curry
            (Hom.comp (SFinite.costrength Z (Space.product X₁ X₂))
              (Space.pair slice (Hom.identity (Space.product X₁ X₂)))) x₁) := by
    apply congrArg (SFinite.bind obsRef₂)
    apply Hom.ext
    intro x₂
    have innerSlice :
        SFinite.bindContext (Hom.constant X₂ (SFinite.object Z) (baseSlice x₁))
            (Hom.comp (SFinite.weightedPoint Z)
              (Space.pair w₁ (Hom.comp (Hom.identity Z) (Space.second X₂ Z)))) x₂ =
          slice (x₁, x₂) := by
      rw [SFinite.bindContext_apply, sliceEq x₁ x₂, SFinite.weight_apply]
      apply congrArg (SFinite.bind (baseSlice x₁))
      apply Hom.ext
      intro z
      exact congrArg (SFinite.weightedPoint Z) rfl
    have lhsAt :
        (Hom.comp (SFinite.extend (Hom.comp (SFinite.unit _) push))
          (Hom.comp (SFinite.costrength Z X₂)
            (Space.pair
              (SFinite.bindContext (Hom.constant X₂ (SFinite.object Z) (baseSlice x₁))
                (Hom.comp (SFinite.weightedPoint Z)
                  (Space.pair w₁ (Hom.comp (Hom.identity Z) (Space.second X₂ Z)))))
              (Hom.identity X₂)))) x₂ =
          SFinite.map push (SFinite.costrength Z X₂ (slice (x₁, x₂), x₂)) :=
      congrArg (fun law => SFinite.map push (SFinite.costrength Z X₂ (law, x₂))) innerSlice
    have rhsAt :
        (Space.curry
          (Hom.comp (SFinite.costrength Z (Space.product X₁ X₂))
            (Space.pair slice (Hom.identity (Space.product X₁ X₂)))) x₁) x₂ =
          SFinite.costrength Z (Space.product X₁ X₂) (slice (x₁, x₂), (x₁, x₂)) := rfl
    have mapIdLaw : SFinite.map (Hom.identity Z) (slice (x₁, x₂)) = slice (x₁, x₂) := by
      apply SFinite.Law.ext
      rw [SFinite.map_val]
      exact Measure.map_id _
    rw [lhsAt, rhsAt, SFinite.costrength_natural (Hom.identity Z) embedX₁ (slice (x₁, x₂)) x₂,
      mapIdLaw]
    rfl
  exact lhsEq.trans (baseComm.trans rhsEq)

/-- A joint law with density `density (z, x)` against `latentRef ⊗ obsRef`
satisfies `ConditionsLaw` with slice `x ↦ weight (fun z => density (z, x)) latentRef`. -/
@[trust_claim] theorem conditionsLaw_of_product_density {Z X : Core.Law.QSpace}
    (latentRef : SFinite.Law Z) (obsRef : SFinite.Law X)
    (density : Hom (Space.product Z X) SFinite.weightSpace) :
    let slice : Hom X (SFinite.object Z) :=
      Hom.comp (SFinite.weightValue Z)
        (Space.pair (Space.curry (Hom.comp density (Space.swap X Z)))
          (Hom.constant X (SFinite.object Z) latentRef))
    ConditionsLaw (SFinite.weight density (SFinite.product Z X (latentRef, obsRef))) obsRef slice := by
  intro slice
  let kernel : Hom (Space.product Z X) (SFinite.object (Space.product Z X)) :=
    Hom.comp (SFinite.weightedPoint (Space.product Z X))
      (Space.pair density (Hom.identity (Space.product Z X)))
  unfold ConditionsLaw reverseSemiproductLaw
  rw [SFinite.weight_apply, SFinite.product_bind, SFinite.bind_comm latentRef obsRef kernel]
  apply congrArg (SFinite.bind obsRef)
  apply Hom.ext
  intro x
  rw [SFinite.bindContext_apply]
  change SFinite.bind latentRef _ = SFinite.costrength Z X (slice x, x)
  have sliceEq : slice x = SFinite.bind latentRef
      (Hom.comp (SFinite.weightedPoint Z)
        (Space.pair (Space.curry (Hom.comp density (Space.swap X Z)) x) (Hom.identity Z))) := by
    change SFinite.weightValue Z (_, latentRef) = _
    rw [SFinite.weightValue_apply, SFinite.weight_apply]
  rw [sliceEq, costrength_bind_left]
  apply congrArg (SFinite.bind latentRef)
  apply Hom.ext
  intro z
  exact (costrength_weightedPoint (density (z, x)) z x).symm

/-- Pushing the latent coordinate of a `ConditionsLaw` along any pure map
`proj : Z → Z'` preserves `ConditionsLaw` by pushing the slice along `proj`. -/
@[trust_claim] theorem conditionsLaw_map_latent {Z Z' X : Core.Law.QSpace}
    {joint : SFinite.Law (Space.product Z X)} {obsRef : SFinite.Law X}
    {slice : Hom X (SFinite.object Z)} (cond : ConditionsLaw joint obsRef slice)
    (proj : Hom Z Z') :
    ConditionsLaw
      (SFinite.map (Space.productMap proj (Hom.identity X)) joint)
      obsRef
      (Hom.comp (SFinite.extend (Hom.comp (SFinite.unit Z') proj)) slice) := by
  unfold ConditionsLaw reverseSemiproductLaw at cond ⊢
  rw [cond, SFinite.map_bind]
  apply congrArg (SFinite.bind obsRef)
  apply Hom.ext
  intro x
  exact SFinite.costrength_natural proj (Hom.identity X) (slice x) x

end LawLemmas

section StructuralCombinators

variable {Param : Core.Law.QSpace} {context : Ctx}
  {encode : Hom Param (environment context)} {grade : Grade} {Z X : Ty}

/-- Weakening a conditioning answer beneath an unused binder. -/
@[macro_inline, trust_claim] def weaken (bound : Ty)
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) :
    Core.Law.LawAnswer
      (conditionsAt (Space.productMap (Hom.identity (space bound)) encode) Z X
        fun point : (Space.product (space bound) Param).Carrier => obsRef point.2)
      (joint.weaken bound) where
  exhibit := answer.exhibit.rename (Renaming.lift (Renaming.weaken bound))
  holds := by
    obtain ⟨jointSafe, jointDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
    obtain ⟨sliceSafe, sliceReal⟩ := answer.realization
    let sliceCode : Code (X :: context) .sfin Z := answer.exhibit
    have weakJointSafe : Safe (joint.weaken bound) Set.univ :=
      Safe.rename joint (Renaming.weaken bound) jointSafe
    have weakSliceSafe : Safe (sliceCode.rename (Renaming.lift (Renaming.weaken bound)))
        Set.univ := Safe.rename sliceCode _ sliceSafe
    refine ⟨Hom.comp answer.target (Space.second _ _),
      Hom.comp answer.witness
        (Space.pair (Space.first _ _) (Hom.comp (Space.second _ _) (Space.second _ _))),
      ?_, fun point => answer.satisfaction point.2, weakSliceSafe, ?_⟩
    · refine ⟨weakJointSafe, Hom.ext fun input => ?_⟩
      rw [jointDenotes]
      exact congrArg _ (Safe.Meaning.weaken joint jointSafe weakJointSafe input.1 input.2).symm
    · apply Hom.ext
      intro input
      have ren := Safe.Meaning.rename_at sliceCode sliceSafe
        (Renaming.lift (Renaming.weaken bound)) weakSliceSafe input (input.1, input.2.2)
        fun v => by cases v <;> rfl
      rw [sliceReal]
      change Space.Monad.Laws.embed .sfin (space Z)
          (Safe.Meaning.meaning sliceCode sliceSafe (input.1, input.2.2)) =
        Space.Monad.Laws.embed .sfin (space Z)
          (Safe.Meaning.meaning (sliceCode.rename (Renaming.lift (Renaming.weaken bound)))
            weakSliceSafe input)
      exact congrArg (Space.Monad.Laws.embed .sfin (space Z)) ren.symm

/-- Lifting a probability joint program to the s-finite grade preserves its
conditioning answer unchanged. -/
@[macro_inline, trust_claim] def lift {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context .prob (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint.lift where
  exhibit := answer.exhibit
  holds := by
    obtain ⟨safe, denotes⟩ := (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
    refine ⟨_, answer.witness, Core.Law.lawDenotation joint.lift (Safe.lift safe), fun p => ?_,
      answer.realization⟩
    have liftEq : Safe.Meaning.meaning joint.lift (Safe.lift safe) (encode p) =
        SFinite.ofProbability (Safe.Meaning.meaning joint safe (encode p)) :=
      (Safe.Meaning.meaning_apply _ _ _).trans
        ((Safe.lift_apply joint (Safe.lift safe) ⟨encode p, trivial⟩).trans
          (congrArg _ (Safe.Meaning.meaning_apply _ _ _).symm))
    have sat := answer.satisfaction p
    rw [denotes] at sat
    exact liftEq.trans sat

/-- Transfer a conditioning answer to any safe joint program denoting the same
law at every encoded parameter. -/
@[macro_inline, trust_claim] def ofLawEq {grade' : Grade}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    {other : Code context grade' (.product Z X)}
    (otherSafe : Safe other Set.univ)
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint)
    (sameLaw : ∀ p,
      Space.Monad.Laws.embed grade' (space (.product Z X))
          (Safe.Meaning.meaning other otherSafe (encode p)) =
        answer.target (encode p)) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) other where
  exhibit := answer.exhibit
  holds := ⟨_, answer.witness, Core.Law.lawDenotation other otherSafe,
    fun p => (sameLaw p).trans (answer.satisfaction p), answer.realization⟩

/-- Replace a conditioning answer's slice exhibit by any safe slice program
denoting the same s-finite law at every observation and encoded parameter. -/
@[macro_inline, trust_claim] def ofSliceEq
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint)
    (slice : Code (X :: context) .sfin Z)
    (sliceSafe : Safe slice Set.univ)
    (sameSlice : ∀ p x,
      Safe.Meaning.meaning slice sliceSafe (x, encode p) =
        Exact.Law.sectionLaw answer.witness (encode p) x) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint where
  exhibit := slice
  holds := by
    refine ⟨answer.target, Safe.Meaning.meaning slice sliceSafe, answer.denotation, fun p => ?_,
      sliceSafe, rfl⟩
    have secEq : Exact.Law.sectionLaw (Safe.Meaning.meaning slice sliceSafe) (encode p) =
        Exact.Law.sectionLaw answer.witness (encode p) :=
      Hom.ext fun x => sameSlice p x
    rw [secEq]
    exact answer.satisfaction p

/-- Push the latent coordinate of a conditioning answer through any safe value
`proj : Val (Z :: context) Z'`. -/
@[macro_inline, trust_claim] def mapLatent {Z' : Ty}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (proj : Val (Z :: context) Z') (projSafe : Safe proj Set.univ)
    (answer : Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint) :
    Core.Law.LawAnswer (conditionsAt encode Z' X obsRef)
      (.bind joint
        (.ret (.pair (proj.subst firstProjSubst) (.projectSecond (.var .head))))) where
  exhibit :=
    ch% observation ⊢ do
      let latent ← answer.exhibit
      return proj latent
  holds := by
    obtain ⟨jointSafe, jointDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff joint answer.target).mp answer.denotation
    obtain ⟨sliceSafe, sliceReal⟩ := answer.realization
    let sliceCode : Code (X :: context) .sfin Z := answer.exhibit
    have projSubstSafe : Safe (proj.subst (firstProjSubst (X := X))) Set.univ :=
      Safe.subst proj (firstProjSubst (X := X)) (firstProjSubst_safe (X := X)) projSafe
    have retJointSafe : Safe (.ret (.pair (proj.subst firstProjSubst) (.projectSecond (.var .head))) :
        Code (.product Z X :: context) .prob (.product Z' X)) Set.univ :=
      Safe.ret (Safe.pair projSubstSafe (Safe.projectSecond (Safe.var _)))
    have mappedJointSafe := Safe.Meaning.bind_safe joint _ jointSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retJointSafe)
    have projRenSafe : Safe (proj.rename (Renaming.lift (Renaming.weaken X))) Set.univ :=
      Safe.rename proj _ projSafe
    have retSliceSafe : Safe (.ret (proj.rename (Renaming.lift (Renaming.weaken X))) :
        Code (Z :: X :: context) .prob Z') Set.univ :=
      Safe.ret projRenSafe
    have mappedSliceSafe := Safe.Meaning.bind_safe sliceCode _ sliceSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retSliceSafe)
    refine ⟨_, Safe.Meaning.meaning _ mappedSliceSafe, Core.Law.lawDenotation _ mappedJointSafe,
      fun p => ?_, mappedSliceSafe, rfl⟩
    let projHom : Hom (space Z) (space Z') :=
      Hom.comp (Safe.Meaning.meaning proj projSafe)
        (Space.pair (Hom.identity (space Z))
          (Hom.constant (space Z) (environment context) (encode p)))
    have jointMap :
        Space.Monad.Laws.embed (Grade.join grade .prob) (space (.product Z' X))
            (Safe.Meaning.meaning _ mappedJointSafe (encode p)) =
          SFinite.map (Space.productMap projHom (Hom.identity (space X)))
            (answer.target (encode p)) := by
      rw [Safe.Meaning.bind_embed_everywhere joint _ mappedJointSafe jointSafe retJointSafe (encode p),
        jointDenotes]
      show SFinite.bind _ _ = SFinite.bind _ _
      apply congrArg (SFinite.bind _)
      apply Hom.ext
      intro zx
      change Space.Monad.Laws.embed .prob (space (.product Z' X))
          (Safe.Meaning.meaning (.ret _) retJointSafe (zx, encode p)) =
        SFinite.pure (space (.product Z' X)) (projHom zx.1, zx.2)
      rw [Safe.Rules.ret_everywhere_of _ retJointSafe
          (Safe.pair projSubstSafe (Safe.projectSecond (Safe.var _))) (zx, encode p),
        Space.Laws.embed_unit,
        Safe.Rules.pair_apply _ _ _ projSubstSafe (Safe.projectSecond (Safe.var _)) (zx, encode p),
        Safe.Rules.projectSecond_apply (.var .head : Val (.product Z X :: context) (.product Z X))
          (Safe.projectSecond (Safe.var _)) (Safe.var _) (zx, encode p),
        Safe.Values.var_apply]
      have subEq : Safe.Meaning.meaning (proj.subst firstProjSubst) projSubstSafe (zx, encode p) =
          Safe.Meaning.meaning proj projSafe (zx.1, encode p) :=
        Safe.Meaning.subst_at proj projSafe firstProjSubst firstProjSubst_safe projSubstSafe
          (zx, encode p) (zx.1, encode p) fun v => by
            cases v with
            | head =>
                change Safe.Meaning.meaning
                    (.projectFirst (.var .head : Val (.product Z X :: context) (.product Z X)))
                    (Safe.projectFirst (Safe.var _)) (zx, encode p) = zx.1
                rw [Safe.Rules.projectFirst_apply (.var .head : Val (.product Z X :: context) (.product Z X))
                    (Safe.projectFirst (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
                rfl
            | tail rest =>
                exact Safe.Values.var_apply (context := .product Z X :: context) (.tail rest)
                  (Safe.var _) (zx, encode p)
      rw [subEq]
      rfl
    have sliceMap :
        Exact.Law.sectionLaw (Safe.Meaning.meaning _ mappedSliceSafe) (encode p) =
          Hom.comp (SFinite.extend (Hom.comp (SFinite.unit (space Z')) projHom))
            (Exact.Law.sectionLaw answer.witness (encode p)) := by
      apply Hom.ext
      intro x
      change Safe.Meaning.meaning (.bind sliceCode _) mappedSliceSafe (x, encode p) =
        SFinite.map projHom (Hom.apply answer.witness (x, encode p))
      rw [show Safe.Meaning.meaning (.bind sliceCode _) mappedSliceSafe (x, encode p) =
          Space.Monad.Laws.embed (Grade.join .sfin .prob) (space Z')
            (Safe.Meaning.meaning (.bind sliceCode _) mappedSliceSafe (x, encode p)) from rfl,
        Safe.Meaning.bind_embed_everywhere sliceCode _ mappedSliceSafe sliceSafe retSliceSafe
          (x, encode p),
        sliceReal]
      show SFinite.bind _ _ = SFinite.bind _ _
      apply congrArg (SFinite.bind _)
      apply Hom.ext
      intro z
      change Space.Monad.Laws.embed .prob (space Z')
          (Safe.Meaning.meaning (.ret _) retSliceSafe (z, x, encode p)) =
        SFinite.pure (space Z') (projHom z)
      rw [Safe.Rules.ret_everywhere_of _ retSliceSafe projRenSafe (z, x, encode p),
        Space.Laws.embed_unit]
      have renEq : Safe.Meaning.meaning (proj.rename (Renaming.lift (Renaming.weaken X)))
          projRenSafe (z, x, encode p) = Safe.Meaning.meaning proj projSafe (z, encode p) :=
        Safe.Meaning.rename_at proj projSafe (Renaming.lift (Renaming.weaken X)) projRenSafe
          (z, x, encode p) (z, encode p) fun v => by cases v <;> rfl
      rw [renEq]
      rfl
    change ConditionsLaw
      (Space.Monad.Laws.embed (Grade.join grade .prob) (space (.product Z' X))
        (Safe.Meaning.meaning _ mappedJointSafe (encode p)))
      (obsRef p) _
    rw [jointMap, sliceMap]
    exact conditionsLaw_map_latent (answer.satisfaction p) projHom

end StructuralCombinators

section PriorEmission

variable {Param : Core.Law.QSpace} {context : Ctx}
  {encode : Hom Param (environment context)} {priorGrade emitGrade : Grade} {Z Z' X : Ty}

/-- Synthesized conditioned slice for a prior-emission model with scalar
emission density and safe latent projection `proj`. -/
def priorEmissionRetSlice (prior : Code context priorGrade Z)
    (likelihood : Val (X :: Z :: context) (.real .nonneg))
    (proj : Val (Z :: context) Z') : Code (X :: context) .sfin Z' :=
  match priorGrade, prior with
  | .prob, prior | .sfin, prior =>
      ch% observation ⊢ do
        let latent ← prior
        score (likelihood latent observation)
        return proj latent

/-- Synthesized conditioned slice for `do z ← prior; x ← emission; return (z, x)`
given scalar emission density `likelihood`. -/
def priorEmissionSlice (prior : Code context priorGrade Z)
    (likelihood : Val (X :: Z :: context) (.real .nonneg)) : Code (X :: context) .sfin Z :=
  priorEmissionRetSlice prior likelihood (ch% latent ⊢ latent)

/-- Synthesized conditioned slice for a prior-emission model with code emission
density and safe latent projection `proj`. -/
def priorEmissionCodeRetSlice (prior : Code context priorGrade Z)
    (densityCode : Code (X :: Z :: context) .prob (.real .nonneg))
    (proj : Val (Z :: context) Z') : Code (X :: context) .sfin Z' :=
  match priorGrade, prior with
  | .prob, prior | .sfin, prior =>
      ch% observation ⊢ do
        let latent ← prior
        let weight ← densityCode latent observation
        score weight
        return proj latent

/-- Synthesized conditioned slice for `do z ← prior; x ← emission; return (z, x)`
given code emission density `densityCode`. -/
def priorEmissionCodeSlice (prior : Code context priorGrade Z)
    (densityCode : Code (X :: Z :: context) .prob (.real .nonneg)) : Code (X :: context) .sfin Z :=
  priorEmissionCodeRetSlice prior densityCode (ch% latent ⊢ latent)

private theorem priorEmission_joint_law
    {prior : Code context priorGrade Z} {emission : Code (Z :: context) emitGrade X}
    {proj : Val (Z :: context) Z'}
    (priorSafe : Safe prior Set.univ) (emissionSafe : Safe emission Set.univ)
    (projSafe : Safe proj Set.univ)
    (safe : Safe (.bind prior (.bind emission (.ret (.pair (proj.weaken X) (.var .head)))))
      Set.univ)
    {obsRef : SFinite.Law (space X)}
    {weight : Hom (Space.product (space X) (space Z)) SFinite.weightSpace}
    (gamma : (environment context).Carrier)
    (emitSat : ∀ z : (space Z).Carrier,
      Space.Monad.Laws.embed emitGrade (space X)
          (Safe.Meaning.meaning emission emissionSafe (z, gamma)) =
        SFinite.weight (sectionWeight weight z) obsRef) :
    let priorLaw := Space.Monad.Laws.embed priorGrade (space Z)
      (Safe.Meaning.meaning prior priorSafe gamma)
    let projHom : Hom (space Z) (space Z') :=
      Hom.comp (Safe.Meaning.meaning proj projSafe)
        (Space.pair (Hom.identity (space Z))
          (Hom.constant (space Z) (environment context) gamma))
    let jointKernel : Hom (Space.product (space Z) (space X))
        (SFinite.object (Space.product (space Z') (space X))) :=
      Hom.comp (SFinite.weightedPoint (Space.product (space Z') (space X)))
        (Space.pair (Hom.comp weight (Space.swap (space Z) (space X)))
          (Space.productMap projHom (Hom.identity (space X))))
    Space.Monad.Laws.embed (Grade.join priorGrade (Grade.join emitGrade .prob))
        (space (.product Z' X))
        (Safe.Meaning.meaning
          (.bind prior (.bind emission (.ret (.pair (proj.weaken X) (.var .head))))) safe gamma) =
      SFinite.bind priorLaw
        (SFinite.bindContext (Hom.constant (space Z) (SFinite.object (space X)) obsRef)
          jointKernel) := by
  intro priorLaw projHom jointKernel
  have projWeakSafe : Safe (proj.weaken X) Set.univ := Safe.rename proj (Renaming.weaken X) projSafe
  have retSafe : Safe (.ret (.pair (proj.weaken X) (.var .head)) :
      Code (X :: Z :: context) .prob (.product Z' X)) Set.univ :=
    Safe.ret (Safe.pair projWeakSafe (Safe.var _))
  have innerSafe : Safe (.bind emission (.ret (.pair (proj.weaken X) (.var .head)))) Set.univ :=
    Safe.Meaning.bind_safe emission _ emissionSafe (Safe.safe_restrict _ (fun _ _ => trivial) retSafe)
  rw [Safe.Meaning.bind_embed_everywhere prior _ safe priorSafe innerSafe gamma]
  apply congrArg (SFinite.bind priorLaw)
  apply Hom.ext
  intro z
  rw [SFinite.bindContext_apply]
  change Space.Monad.Laws.embed (Grade.join emitGrade .prob) (space (.product Z' X))
      (Safe.Meaning.meaning (.bind emission (.ret (.pair (proj.weaken X) (.var .head))))
        innerSafe (z, gamma)) = _
  rw [Safe.Meaning.bind_embed_everywhere emission _ innerSafe emissionSafe retSafe (z, gamma),
    emitSat z, SFinite.bind_weight]
  apply congrArg (SFinite.bind obsRef)
  apply Hom.ext
  intro x
  change SFinite.scale (space (.product Z' X))
      (weight (x, z),
        Space.Monad.Laws.embed .prob (space (.product Z' X))
          (Safe.Meaning.meaning (.ret (.pair (proj.weaken X) (.var .head))) retSafe (x, z, gamma))) =
    SFinite.weightedPoint (space (.product Z' X)) (weight (x, z), (projHom z, x))
  rw [Safe.Rules.ret_everywhere_of _ retSafe (Safe.pair projWeakSafe (Safe.var _)) (x, z, gamma),
    Space.Laws.embed_unit,
    Safe.Rules.pair_apply _ _ _ projWeakSafe (Safe.var _) (x, z, gamma),
    Safe.Meaning.weaken proj projSafe projWeakSafe x (z, gamma),
    Safe.Values.var_apply]
  rfl

/-- General prior-emission conditioning synthesis with a scalar emission density
and an arbitrary safe latent projection `proj : Val (Z :: context) Z'`. -/
@[macro_inline, trust_claim] def priorEmissionRet
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {prior : Code context priorGrade Z}
    {emission : Code (Z :: context) emitGrade X}
    (proj : Val (Z :: context) Z') (projSafe : Safe proj Set.univ)
    (priorSafe : Safe prior Set.univ)
    (emissionDensity : Core.Law.LawAnswer
      (densityAt (Space.productMap (Hom.identity (space Z)) encode) X
        fun pair : (Space.product (space Z) Param).Carrier => obsRef pair.2)
      emission) :
    Core.Law.LawAnswer (conditionsAt encode Z' X obsRef)
      (.bind prior (.bind emission (.ret (.pair (proj.weaken X) (.var .head))))) where
  exhibit := priorEmissionRetSlice prior emissionDensity.exhibit.value proj
  holds := by
    obtain ⟨emissionSafe, emissionDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff emission emissionDensity.target).mp emissionDensity.denotation
    let emitScalar : Exact.Law.Continuous.Law.Scalar (X :: Z :: context) := emissionDensity.exhibit
    have projWeakSafe : Safe (proj.weaken X) Set.univ :=
      Safe.rename proj (Renaming.weaken X) projSafe
    have jointRetSafe : Safe (.ret (.pair (proj.weaken X) (.var .head)) :
        Code (X :: Z :: context) .prob (.product Z' X)) Set.univ :=
      Safe.ret (Safe.pair projWeakSafe (Safe.var _))
    have jointInnerSafe := Safe.Meaning.bind_safe emission _ emissionSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointRetSafe)
    have jointSafe := Safe.Meaning.bind_safe prior _ priorSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointInnerSafe)
    have likSwapSafe : Safe (emitScalar.value.rename swapTopTwo) Set.univ :=
      Safe.rename emitScalar.value swapTopTwo emitScalar.safe
    have scoreSafe : Safe (.score (emitScalar.value.rename swapTopTwo)) Set.univ :=
      Safe.score likSwapSafe
    have projSkipSafe : Safe (proj.rename (skipOneAfterHead (a := .unit) (skip := X))) Set.univ :=
      Safe.rename proj _ projSafe
    have sliceRetSafe : Safe (.ret (proj.rename (skipOneAfterHead (a := .unit) (skip := X))) :
        Code (.unit :: Z :: X :: context) .prob Z') Set.univ :=
      Safe.ret projSkipSafe
    have sliceInnerSafe := Safe.Meaning.bind_safe _ _ scoreSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) sliceRetSafe)
    have priorWeakSafe : Safe (prior.weaken X) Set.univ :=
      Safe.rename prior (Renaming.weaken X) priorSafe
    have sliceSafe : Safe (priorEmissionRetSlice prior emitScalar.value proj) Set.univ := by
      cases priorGrade
      · exact Safe.Meaning.bind_safe _ _ priorWeakSafe
          (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe)
      · exact Safe.Meaning.bind_safe _ _ priorWeakSafe
          (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe)
    refine ⟨_, Safe.Meaning.meaning _ sliceSafe, Core.Law.lawDenotation _ jointSafe, fun p => ?_,
      sliceSafe, rfl⟩
    let weightAt : Hom (Space.product (space X) (space Z)) SFinite.weightSpace :=
      Hom.comp emissionDensity.witness
        (Space.pair (Space.first _ _)
          (Space.pair (Space.second _ _)
            (Hom.constant (Space.product (space X) (space Z)) Param p)))
    let projHom : Hom (space Z) (space Z') :=
      Hom.comp (Safe.Meaning.meaning proj projSafe)
        (Space.pair (Hom.identity (space Z))
          (Hom.constant (space Z) (environment context) (encode p)))
    let priorLaw := Space.Monad.Laws.embed priorGrade (space Z)
      (Safe.Meaning.meaning prior priorSafe (encode p))
    have jointEq := priorEmission_joint_law priorSafe emissionSafe projSafe jointSafe
      (obsRef := obsRef p) (weight := weightAt) (encode p) fun z => by
        have sat := emissionDensity.satisfaction (z, p)
        rw [emissionDenotes] at sat
        exact sat
    have sliceEq :
        Exact.Law.sectionLaw
            (Safe.Meaning.meaning (priorEmissionRetSlice prior emitScalar.value proj) sliceSafe)
            (encode p) =
          SFinite.bindContext (Hom.constant (space X) (SFinite.object (space Z)) priorLaw)
            (Hom.comp (SFinite.weightedPoint (space Z'))
              (Space.pair weightAt (Hom.comp projHom (Space.second (space X) (space Z))))) := by
      apply Hom.ext
      intro x
      have evalSlice :
          Safe.Meaning.meaning (priorEmissionRetSlice prior emitScalar.value proj)
              sliceSafe (x, encode p) =
            SFinite.bind priorLaw
              (Hom.comp (Safe.Meaning.meaning
                  (.bind (.score (emitScalar.value.rename swapTopTwo))
                    (.ret (proj.rename (skipOneAfterHead (a := .unit) (skip := X)))))
                  sliceInnerSafe)
                (Space.pair (Hom.identity (space Z))
                  (Hom.constant (space Z) (environment (X :: context)) (x, encode p)))) := by
        cases priorGrade
        · have sEq : Safe.Meaning.meaning (priorEmissionRetSlice prior emitScalar.value proj)
              sliceSafe (x, encode p) =
            Space.Monad.Laws.embed (Grade.join .prob (Grade.join .sfin .prob)) (space Z')
              (Safe.Meaning.meaning
                (.bind (prior.weaken X)
                  (.bind (.score (emitScalar.value.rename swapTopTwo))
                    (.ret (proj.rename (skipOneAfterHead (a := .unit) (skip := X))))))
                (Safe.Meaning.bind_safe _ _ priorWeakSafe
                  (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe))
                (x, encode p)) := rfl
          rw [sEq, Safe.Meaning.bind_embed_everywhere (prior.weaken X) _ _ priorWeakSafe
              sliceInnerSafe (x, encode p),
            Safe.Meaning.weaken prior priorSafe priorWeakSafe x (encode p)]
          rfl
        · have sEq : Safe.Meaning.meaning (priorEmissionRetSlice prior emitScalar.value proj)
              sliceSafe (x, encode p) =
            Space.Monad.Laws.embed (Grade.join .sfin (Grade.join .sfin .prob)) (space Z')
              (Safe.Meaning.meaning
                (.bind (prior.weaken X)
                  (.bind (.score (emitScalar.value.rename swapTopTwo))
                    (.ret (proj.rename (skipOneAfterHead (a := .unit) (skip := X))))))
                (Safe.Meaning.bind_safe _ _ priorWeakSafe
                  (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe))
                (x, encode p)) := rfl
          rw [sEq, Safe.Meaning.bind_embed_everywhere (prior.weaken X) _ _ priorWeakSafe
              sliceInnerSafe (x, encode p),
            Safe.Meaning.weaken prior priorSafe priorWeakSafe x (encode p)]
          rfl
      refine evalSlice.trans ?_
      rw [SFinite.bindContext_apply]
      apply congrArg (SFinite.bind priorLaw)
      apply Hom.ext
      intro z
      change Safe.Meaning.meaning
          (.bind (.score (emitScalar.value.rename swapTopTwo))
            (.ret (proj.rename (skipOneAfterHead (a := .unit) (skip := X)))))
          sliceInnerSafe (z, x, encode p) =
        SFinite.weightedPoint (space Z') (weightAt (x, z), projHom z)
      rw [show Safe.Meaning.meaning _ sliceInnerSafe (z, x, encode p) =
          Space.Monad.Laws.embed (Grade.join .sfin .prob) (space Z')
            (Safe.Meaning.meaning _ sliceInnerSafe (z, x, encode p)) from rfl,
        Safe.Meaning.bind_embed_everywhere _ _ sliceInnerSafe scoreSafe sliceRetSafe (z, x, encode p)]
      have scoreRead : Safe.Meaning.meaning (.score (emitScalar.value.rename swapTopTwo))
          scoreSafe (z, x, encode p) =
          SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
            (SFinite.score (ENNReal.finite
              (Safe.Meaning.meaning (emitScalar.value.rename swapTopTwo) likSwapSafe
                (z, x, encode p)))) :=
        (Safe.Rules.score_apply _ scoreSafe likSwapSafe (z, x, encode p)).trans
          (Space.Primitive.scoreValue_apply _)
      change SFinite.bind (Safe.Meaning.meaning (.score (emitScalar.value.rename swapTopTwo))
          scoreSafe (z, x, encode p)) _ = _
      rw [scoreRead, SFinite.bind_map]
      have constCont :
          Hom.comp
            (Hom.comp (Space.Monad.Laws.embed .prob (space Z'))
              (Hom.comp (Safe.Meaning.meaning _ sliceRetSafe)
                (Space.pair (Hom.identity (space .unit))
                  (Hom.constant (space .unit) (environment (Z :: X :: context)) (z, x, encode p)))))
            (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ()) =
          Hom.constant (Space.terminal SFinite.realSource) (SFinite.object (space Z'))
            (SFinite.pure (space Z') (projHom z)) := by
        apply Hom.ext
        intro _
        change Space.Monad.Laws.embed .prob (space Z')
            (Safe.Meaning.meaning _ sliceRetSafe ((), z, x, encode p)) = _
        rw [Safe.Rules.ret_everywhere_of _ sliceRetSafe projSkipSafe ((), z, x, encode p),
          Space.Laws.embed_unit]
        have projEq := Safe.Meaning.rename_at proj projSafe
          (skipOneAfterHead (a := .unit) (skip := X)) projSkipSafe
          ((), z, x, encode p) (z, encode p)
          (lookup_skipOneAfterHead (a := .unit) () z x (encode p))
        rw [projEq]
        rfl
      rw [constCont, ← SFinite.scale_apply]
      have likEq : ENNReal.finite
          (Safe.Meaning.meaning (emitScalar.value.rename swapTopTwo) likSwapSafe
            (z, x, encode p)) = weightAt (x, z) := by
        have renEq := Safe.Meaning.rename_at emitScalar.value
          emitScalar.safe swapTopTwo likSwapSafe (z, x, encode p) (x, z, encode p)
          (lookup_swapTopTwo x z (encode p))
        exact (congrArg ENNReal.finite renEq).trans (emissionDensity.realization (z, p) x)
      rw [likEq]
      rfl
    change ConditionsLaw
      (Space.Monad.Laws.embed (Grade.join priorGrade (Grade.join emitGrade .prob))
        (space (.product Z' X))
        (Safe.Meaning.meaning _ jointSafe (encode p)))
      (obsRef p) _
    rw [jointEq, sliceEq]
    exact conditionsLaw_prior_emission priorLaw (obsRef p) weightAt projHom

/-- Conditioning synthesis for a generative model
`do z ← prior; x ← emission; return (z, x)` from a scalar density answer for
`emission` against `obsRef`. -/
@[macro_inline, trust_claim] def priorEmission
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {prior : Code context priorGrade Z}
    {emission : Code (Z :: context) emitGrade X}
    (priorSafe : Safe prior Set.univ)
    (emissionDensity : Core.Law.LawAnswer
      (densityAt (Space.productMap (Hom.identity (space Z)) encode) X
        fun pair : (Space.product (space Z) Param).Carrier => obsRef pair.2)
      emission) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef)
      (.bind prior (.bind emission (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  priorEmissionRet (.var .head) (Safe.var _) priorSafe emissionDensity

/-- General prior-emission conditioning synthesis with a code emission density
and an arbitrary safe latent projection `proj : Val (Z :: context) Z'`. -/
@[api rules, algorithm priorEmissionRank, trust_claim] def priorEmissionCodeRet
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {prior : Code context priorGrade Z}
    {emission : Code (Z :: context) emitGrade X}
    (proj : Val (Z :: context) Z') (projSafe : Safe proj Set.univ := by assumption)
    (priorSafe : Safe prior Set.univ := by assumption)
    (emissionDensity : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space Z)) encode) X
        fun pair : (Space.product (space Z) Param).Carrier => obsRef pair.2)
      emission) :
    Core.Law.LawAnswer (conditionsAt encode Z' X obsRef)
      (.bind prior (.bind emission (.ret (.pair (proj.weaken X) (.var .head))))) where
  exhibit := priorEmissionCodeRetSlice prior emissionDensity.exhibit proj
  holds := by
    obtain ⟨emissionSafe, emissionDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff emission emissionDensity.target).mp emissionDensity.denotation
    obtain ⟨codeSafe, codeRealized⟩ := emissionDensity.realization
    let emitCode : Code (X :: Z :: context) .prob (.real .nonneg) := emissionDensity.exhibit
    have projWeakSafe : Safe (proj.weaken X) Set.univ :=
      Safe.rename proj (Renaming.weaken X) projSafe
    have jointRetSafe : Safe (.ret (.pair (proj.weaken X) (.var .head)) :
        Code (X :: Z :: context) .prob (.product Z' X)) Set.univ :=
      Safe.ret (Safe.pair projWeakSafe (Safe.var _))
    have jointInnerSafe := Safe.Meaning.bind_safe emission _ emissionSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointRetSafe)
    have jointSafe := Safe.Meaning.bind_safe prior _ priorSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointInnerSafe)
    have codeSwapSafe : Safe (emitCode.rename swapTopTwo) Set.univ :=
      Safe.rename emitCode swapTopTwo codeSafe
    have scoreSafe : Safe (.score (.var .head) :
        Code (.real .nonneg :: Z :: X :: context) .sfin .unit) Set.univ :=
      Safe.score (Safe.var _)
    have projSkipSafe : Safe (proj.rename (skipTwoAfterHead (a := .unit) (b := .real .nonneg) (skip := X)))
        Set.univ := Safe.rename proj _ projSafe
    have sliceRetSafe : Safe (.ret (proj.rename (skipTwoAfterHead (a := .unit) (b := .real .nonneg) (skip := X))) :
        Code (.unit :: .real .nonneg :: Z :: X :: context) .prob Z') Set.univ :=
      Safe.ret projSkipSafe
    have scoreRetSafe := Safe.Meaning.bind_safe _ _ scoreSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) sliceRetSafe)
    have sliceInnerSafe := Safe.Meaning.bind_safe _ _ codeSwapSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) scoreRetSafe)
    have priorWeakSafe : Safe (prior.weaken X) Set.univ :=
      Safe.rename prior (Renaming.weaken X) priorSafe
    have sliceSafe : Safe (priorEmissionCodeRetSlice prior emitCode proj) Set.univ := by
      cases priorGrade
      · exact Safe.Meaning.bind_safe _ _ priorWeakSafe
          (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe)
      · exact Safe.Meaning.bind_safe _ _ priorWeakSafe
          (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe)
    refine ⟨_, Safe.Meaning.meaning _ sliceSafe, Core.Law.lawDenotation _ jointSafe, fun p => ?_,
      sliceSafe, rfl⟩
    let weightAt : Hom (Space.product (space X) (space Z)) SFinite.weightSpace :=
      Hom.comp emissionDensity.witness
        (Space.pair (Space.first _ _)
          (Space.pair (Space.second _ _)
            (Hom.constant (Space.product (space X) (space Z)) Param p)))
    let projHom : Hom (space Z) (space Z') :=
      Hom.comp (Safe.Meaning.meaning proj projSafe)
        (Space.pair (Hom.identity (space Z))
          (Hom.constant (space Z) (environment context) (encode p)))
    let priorLaw := Space.Monad.Laws.embed priorGrade (space Z)
      (Safe.Meaning.meaning prior priorSafe (encode p))
    have jointEq := priorEmission_joint_law priorSafe emissionSafe projSafe jointSafe
      (obsRef := obsRef p) (weight := weightAt) (encode p) fun z => by
        have sat := emissionDensity.satisfaction (z, p)
        rw [emissionDenotes] at sat
        exact sat
    have sliceEq :
        Exact.Law.sectionLaw
            (Safe.Meaning.meaning (priorEmissionCodeRetSlice prior emitCode proj) sliceSafe)
            (encode p) =
          SFinite.bindContext (Hom.constant (space X) (SFinite.object (space Z)) priorLaw)
            (Hom.comp (SFinite.weightedPoint (space Z'))
              (Space.pair weightAt (Hom.comp projHom (Space.second (space X) (space Z))))) := by
      apply Hom.ext
      intro x
      have evalSlice :
          Safe.Meaning.meaning (priorEmissionCodeRetSlice prior emitCode proj)
              sliceSafe (x, encode p) =
            SFinite.bind priorLaw
              (Hom.comp (Safe.Meaning.meaning
                  (.bind (emitCode.rename swapTopTwo)
                    (.bind (.score (.var .head))
                      (.ret (proj.rename (skipTwoAfterHead (a := .unit) (b := .real .nonneg)
                        (skip := X))))))
                  sliceInnerSafe)
                (Space.pair (Hom.identity (space Z))
                  (Hom.constant (space Z) (environment (X :: context)) (x, encode p)))) := by
        cases priorGrade
        · have sEq : Safe.Meaning.meaning (priorEmissionCodeRetSlice prior emitCode proj)
              sliceSafe (x, encode p) =
            Space.Monad.Laws.embed (Grade.join .prob (Grade.join .prob (Grade.join .sfin .prob)))
              (space Z')
              (Safe.Meaning.meaning
                (.bind (prior.weaken X)
                  (.bind (emitCode.rename swapTopTwo)
                    (.bind (.score (.var .head))
                      (.ret (proj.rename (skipTwoAfterHead (a := .unit) (b := .real .nonneg)
                        (skip := X)))))))
                (Safe.Meaning.bind_safe _ _ priorWeakSafe
                  (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe))
                (x, encode p)) := rfl
          rw [sEq, Safe.Meaning.bind_embed_everywhere (prior.weaken X) _ _ priorWeakSafe
              sliceInnerSafe (x, encode p),
            Safe.Meaning.weaken prior priorSafe priorWeakSafe x (encode p)]
          rfl
        · have sEq : Safe.Meaning.meaning (priorEmissionCodeRetSlice prior emitCode proj)
              sliceSafe (x, encode p) =
            Space.Monad.Laws.embed (Grade.join .sfin (Grade.join .prob (Grade.join .sfin .prob)))
              (space Z')
              (Safe.Meaning.meaning
                (.bind (prior.weaken X)
                  (.bind (emitCode.rename swapTopTwo)
                    (.bind (.score (.var .head))
                      (.ret (proj.rename (skipTwoAfterHead (a := .unit) (b := .real .nonneg)
                        (skip := X)))))))
                (Safe.Meaning.bind_safe _ _ priorWeakSafe
                  (Safe.safe_restrict _ (fun _ _ => trivial) sliceInnerSafe))
                (x, encode p)) := rfl
          rw [sEq, Safe.Meaning.bind_embed_everywhere (prior.weaken X) _ _ priorWeakSafe
              sliceInnerSafe (x, encode p),
            Safe.Meaning.weaken prior priorSafe priorWeakSafe x (encode p)]
          rfl
      refine evalSlice.trans ?_
      rw [SFinite.bindContext_apply]
      apply congrArg (SFinite.bind priorLaw)
      apply Hom.ext
      intro z
      obtain ⟨w, wLaw, wEq⟩ := codeRealized (z, p) x
      change Space.Monad.Laws.embed (Grade.join .prob (Grade.join .sfin .prob)) (space Z')
          (Safe.Meaning.meaning _ sliceInnerSafe (z, x, encode p)) =
        SFinite.weightedPoint (space Z') (weightAt (x, z), projHom z)
      rw [Safe.Meaning.bind_embed_everywhere _ _ sliceInnerSafe codeSwapSafe scoreRetSafe
          (z, x, encode p)]
      have codeSwapEq : Safe.Meaning.meaning (emitCode.rename swapTopTwo)
          codeSwapSafe (z, x, encode p) = Space.Monad.Laws.unit .prob (space (.real .nonneg)) w :=
        (Safe.Meaning.rename_at emitCode codeSafe swapTopTwo codeSwapSafe
          (z, x, encode p) (x, z, encode p) (lookup_swapTopTwo x z (encode p))).trans wLaw
      rw [codeSwapEq, Space.Laws.embed_unit, SFinite.pure_bind]
      change Space.Monad.Laws.embed (Grade.join .sfin .prob) (space Z')
          (Safe.Meaning.meaning _ scoreRetSafe (w, z, x, encode p)) = _
      rw [Safe.Meaning.bind_embed_everywhere _ _ scoreRetSafe scoreSafe sliceRetSafe
          (w, z, x, encode p)]
      have scoreRead : Safe.Meaning.meaning (.score (.var .head)) scoreSafe (w, z, x, encode p) =
          SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
            (SFinite.score (ENNReal.finite w)) := by
        rw [Safe.Rules.score_apply _ scoreSafe (Safe.var _) (w, z, x, encode p),
          Safe.Values.var_apply]
        exact Space.Primitive.scoreValue_apply _
      change SFinite.bind (Safe.Meaning.meaning (.score (.var .head)) scoreSafe (w, z, x, encode p)) _ = _
      rw [scoreRead, SFinite.bind_map]
      have constCont :
          Hom.comp
            (Hom.comp (Space.Monad.Laws.embed .prob (space Z'))
              (Hom.comp (Safe.Meaning.meaning _ sliceRetSafe)
                (Space.pair (Hom.identity (space .unit))
                  (Hom.constant (space .unit) (environment (.real .nonneg :: Z :: X :: context))
                    (w, z, x, encode p)))))
            (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ()) =
          Hom.constant (Space.terminal SFinite.realSource) (SFinite.object (space Z'))
            (SFinite.pure (space Z') (projHom z)) := by
        apply Hom.ext
        intro _
        change Space.Monad.Laws.embed .prob (space Z')
            (Safe.Meaning.meaning _ sliceRetSafe ((), w, z, x, encode p)) = _
        rw [Safe.Rules.ret_everywhere_of _ sliceRetSafe projSkipSafe ((), w, z, x, encode p),
          Space.Laws.embed_unit]
        have projEq := Safe.Meaning.rename_at proj projSafe
          (skipTwoAfterHead (a := .unit) (b := .real .nonneg) (skip := X)) projSkipSafe
          ((), w, z, x, encode p) (z, encode p)
          (lookup_skipTwoAfterHead (a := .unit) (b := .real .nonneg) () w z x (encode p))
        rw [projEq]
        rfl
      rw [constCont, ← SFinite.scale_apply, wEq]
      rfl
    change ConditionsLaw
      (Space.Monad.Laws.embed (Grade.join priorGrade (Grade.join emitGrade .prob))
        (space (.product Z' X))
        (Safe.Meaning.meaning _ jointSafe (encode p)))
      (obsRef p) _
    rw [jointEq, sliceEq]
    exact conditionsLaw_prior_emission priorLaw (obsRef p) weightAt projHom

/-- Conditioning synthesis rule for `do z ← prior; x ← emission; return (z, x)`
from a code density answer for `emission` against `obsRef`. -/
@[api rules, algorithm priorEmissionRank, trust_claim] def priorEmissionCode
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {prior : Code context priorGrade Z}
    {emission : Code (Z :: context) emitGrade X}
    (priorSafe : Safe prior Set.univ := by assumption)
    (emissionDensity : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space Z)) encode) X
        fun pair : (Space.product (space Z) Param).Carrier => obsRef pair.2)
      emission) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef)
      (.bind prior (.bind emission (.ret (.pair (.var (.tail .head)) (.var .head))))) :=
  priorEmissionCodeRet (.var .head) (Safe.var _) priorSafe emissionDensity

end PriorEmission

section MultiStepLatent

variable {Param : Core.Law.QSpace} {context : Ctx}
  {encode : Hom Param (environment context)} {firstGrade restGrade : Grade} {U Z X : Ty}

/-- Synthesized conditioned slice for a latent prefix `do u ← first; rest`:
draws `u` from `first` and runs the conditioned slice of `rest`. -/
def bindLatentSlice (first : Code context firstGrade U)
    (restSlice : Code (X :: U :: context) .sfin Z) : Code (X :: context) .sfin Z :=
  match firstGrade, first with
  | .prob, first | .sfin, first =>
      ch% observation ⊢ do
        let latent ← first
        restSlice latent observation

/-- Multi-step latent prefix conditioning rule: if `rest` has a conditioning
answer for every prefix draw `u`, then `do u ← first; rest` is conditioned by
drawing `u ← first` and running `rest`'s conditioned slice. Handles hierarchical
latent chains and nuisance latent variables uniformly. -/
@[api rules, algorithm bindLatentRank, trust_claim] def bindLatent
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {first : Code context firstGrade U}
    {rest : Code (U :: context) restGrade (.product Z X)}
    (firstSafe : Safe first Set.univ := by assumption)
    (restAnswer : Core.Law.LawAnswer
      (conditionsAt (Space.productMap (Hom.identity (space U)) encode) Z X
        fun pair : (Space.product (space U) Param).Carrier => obsRef pair.2)
      rest) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) (.bind first rest) where
  exhibit := bindLatentSlice first restAnswer.exhibit
  holds := by
    obtain ⟨restSafe, restDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff rest restAnswer.target).mp restAnswer.denotation
    obtain ⟨restSliceSafe, restSliceReal⟩ := restAnswer.realization
    let restSlice : Code (X :: U :: context) .sfin Z := restAnswer.exhibit
    have jointSafe := Safe.Meaning.bind_safe first rest firstSafe
      (Safe.safe_restrict rest (fun _ _ => trivial) restSafe)
    have firstWeakSafe : Safe (first.weaken X) Set.univ :=
      Safe.rename first (Renaming.weaken X) firstSafe
    have restSliceSwapSafe : Safe (restSlice.rename swapTopTwo) Set.univ :=
      Safe.rename restSlice swapTopTwo restSliceSafe
    have sliceSafe : Safe (bindLatentSlice first restSlice) Set.univ := by
      cases firstGrade
      · exact Safe.Meaning.bind_safe _ _ firstWeakSafe
          (Safe.safe_restrict _ (fun _ _ => trivial) restSliceSwapSafe)
      · exact Safe.Meaning.bind_safe _ _ firstWeakSafe
          (Safe.safe_restrict _ (fun _ _ => trivial) restSliceSwapSafe)
    refine ⟨_, Safe.Meaning.meaning _ sliceSafe, Core.Law.lawDenotation _ jointSafe, fun p => ?_,
      sliceSafe, rfl⟩
    let firstLaw := Space.Monad.Laws.embed firstGrade (space U)
      (Safe.Meaning.meaning first firstSafe (encode p))
    let restSliceAt : Hom (Space.product (space X) (space U)) (SFinite.object (space Z)) :=
      Hom.comp restAnswer.witness
        (Space.pair (Space.first _ _)
          (Space.pair (Space.second _ _)
            (Hom.constant (Space.product (space X) (space U)) (environment context) (encode p))))
    let jointKernel : Hom (Space.product (space U) (space X)) (SFinite.object (space (.product Z X))) :=
      Hom.comp (SFinite.costrength (space Z) (space X))
        (Space.pair (Hom.comp restSliceAt (Space.swap (space U) (space X)))
          (Space.second (space U) (space X)))
    have jointEq :
        Space.Monad.Laws.embed (Grade.join firstGrade restGrade) (space (.product Z X))
            (Safe.Meaning.meaning (.bind first rest) jointSafe (encode p)) =
          SFinite.bind firstLaw
            (SFinite.bindContext (Hom.constant (space U) (SFinite.object (space X)) (obsRef p))
              jointKernel) := by
      rw [Safe.Meaning.bind_embed_everywhere first rest jointSafe firstSafe restSafe (encode p)]
      apply congrArg (SFinite.bind firstLaw)
      apply Hom.ext
      intro u
      have sat := restAnswer.satisfaction (u, p)
      rw [restDenotes] at sat
      rw [SFinite.bindContext_apply]
      exact sat
    have sliceEq :
        Exact.Law.sectionLaw (Safe.Meaning.meaning (bindLatentSlice first restSlice) sliceSafe)
            (encode p) =
          SFinite.bindContext (Hom.constant (space X) (SFinite.object (space U)) firstLaw)
            restSliceAt := by
      apply Hom.ext
      intro x
      have evalSlice :
          Safe.Meaning.meaning (bindLatentSlice first restSlice) sliceSafe (x, encode p) =
            SFinite.bind firstLaw
              (Hom.comp (Safe.Meaning.meaning (restSlice.rename swapTopTwo) restSliceSwapSafe)
                (Space.pair (Hom.identity (space U))
                  (Hom.constant (space U) (environment (X :: context)) (x, encode p)))) := by
        cases firstGrade <;>
          refine (Safe.Meaning.bind_embed_everywhere (first.weaken X) (restSlice.rename swapTopTwo)
            sliceSafe firstWeakSafe restSliceSwapSafe (x, encode p)).trans ?_ <;>
          rw [Safe.Meaning.weaken first firstSafe firstWeakSafe x (encode p)] <;> rfl
      refine evalSlice.trans ?_
      rw [SFinite.bindContext_apply]
      apply congrArg (SFinite.bind firstLaw)
      apply Hom.ext
      intro u
      have renEq := Safe.Meaning.rename_at restSlice restSliceSafe swapTopTwo
        restSliceSwapSafe (u, x, encode p) (x, u, encode p) (lookup_swapTopTwo x u (encode p))
      change Safe.Meaning.meaning (restSlice.rename swapTopTwo) restSliceSwapSafe
          (u, x, encode p) = Hom.apply restAnswer.witness (x, u, encode p)
      rw [renEq, restSliceReal]
      rfl
    change ConditionsLaw
      (Space.Monad.Laws.embed (Grade.join firstGrade restGrade) (space (.product Z X))
        (Safe.Meaning.meaning (.bind first rest) jointSafe (encode p)))
      (obsRef p) _
    rw [jointEq, sliceEq]
    exact conditionsLaw_bind_latent firstLaw (obsRef p) restSliceAt

end MultiStepLatent

section MultipleObservations

variable {Param : Core.Law.QSpace} {context : Ctx}
  {encode : Hom Param (environment context)} {baseGrade emitGrade : Grade} {Z X₁ X₂ : Ty}

/-- Substitution placing `(x₂, (z, x₁), ctx)` for `extendObservation` from
context `Z :: X₁ :: (X₁ × X₂) :: context`. -/
def extendObsSubst {Z X₁ X₂ : Ty} {context : Ctx} :
    Substitution (X₂ :: .product Z X₁ :: context) (Z :: X₁ :: .product X₁ X₂ :: context) :=
  let observed : Val (Z :: X₁ :: .product X₁ X₂ :: context) X₂ :=
    ch% pair, first, latent ⊢ pair.2
  let input : Val (Z :: X₁ :: .product X₁ X₂ :: context) (.product Z X₁) :=
    ch% pair, first, latent ⊢ (latent, first)
  Assignment.substitution (.cons observed (.cons input
    (.base (Substitution.ofRenaming (Renaming.skip _ (Renaming.skip _ (Renaming.weaken _)))))))

private theorem extendObsSubst_safe {Z X₁ X₂ : Ty} {context : Ctx} :
    ∀ {t : Ty} (v : Var (X₂ :: .product Z X₁ :: context) t),
      Safe (extendObsSubst (Z := Z) (X₁ := X₁) (X₂ := X₂) (context := context) v) Set.univ := by
  intro t v
  cases v with
  | head => exact Safe.projectSecond (Safe.var _)
  | tail rest =>
      cases rest with
      | head => exact Safe.pair (Safe.var _) (Safe.var _)
      | tail deeper => exact Safe.var _

/-- Synthesized conditioned slice for extending a conditioned model on `(Z, X₁)`
with an additional observation `X₂` having scalar density `likelihood₂`. -/
def extendObservationSlice (baseSlice : Code (X₁ :: context) .sfin Z)
    (likelihood₂ : Val (X₂ :: .product Z X₁ :: context) (.real .nonneg)) :
    Code (.product X₁ X₂ :: context) .sfin Z :=
  ch% observations ⊢ do
    let first ← pure observations.1
    let latent ← baseSlice first
    score (likelihood₂ (latent, first) observations.2)
    return latent

/-- Synthesized conditioned slice for extending a conditioned model on `(Z, X₁)`
with an additional observation `X₂` having code density `densityCode₂`. -/
def extendObservationCodeSlice (baseSlice : Code (X₁ :: context) .sfin Z)
    (densityCode₂ : Code (X₂ :: .product Z X₁ :: context) .prob (.real .nonneg)) :
    Code (.product X₁ X₂ :: context) .sfin Z :=
  ch% observations ⊢ do
    let first ← pure observations.1
    let latent ← baseSlice first
    let weight ← densityCode₂ (latent, first) observations.2
    score weight
    return latent

private theorem extendObservation_joint_law
    {baseJoint : Code context baseGrade (.product Z X₁)}
    {emit₂ : Code (.product Z X₁ :: context) emitGrade X₂}
    (baseSafe : Safe baseJoint Set.univ) (emitSafe : Safe emit₂ Set.univ)
    (retSafe : Safe (.ret (.pair (.projectFirst (.var (.tail .head)))
      (.pair (.projectSecond (.var (.tail .head))) (.var .head))) :
      Code (X₂ :: .product Z X₁ :: context) .prob (.product Z (.product X₁ X₂))) Set.univ)
    (innerSafe : Safe (.bind emit₂ (.ret (.pair (.projectFirst (.var (.tail .head)))
      (.pair (.projectSecond (.var (.tail .head))) (.var .head))))) Set.univ)
    (safe : Safe (.bind baseJoint (.bind emit₂
      (.ret (.pair (.projectFirst (.var (.tail .head)))
        (.pair (.projectSecond (.var (.tail .head))) (.var .head)))))) Set.univ)
    {obsRef₂ : SFinite.Law (space X₂)}
    {weight₂ : Hom (Space.product (space X₂) (space (.product Z X₁))) SFinite.weightSpace}
    (gamma : (environment context).Carrier)
    (emitSat : ∀ zx₁ : (space (.product Z X₁)).Carrier,
      Space.Monad.Laws.embed emitGrade (space X₂)
          (Safe.Meaning.meaning emit₂ emitSafe (zx₁, gamma)) =
        SFinite.weight (sectionWeight weight₂ zx₁) obsRef₂) :
    let baseLaw := Space.Monad.Laws.embed baseGrade (space (.product Z X₁))
      (Safe.Meaning.meaning baseJoint baseSafe gamma)
    let step : Hom (Space.product (space Z) (space X₁))
        (SFinite.object (space (.product Z (.product X₁ X₂)))) :=
      Hom.comp (Space.Monad.Laws.embed (Grade.join emitGrade .prob) (space (.product Z (.product X₁ X₂))))
        (Hom.comp (Safe.Meaning.meaning _ innerSafe)
          (Space.pair (Hom.identity (space (.product Z X₁)))
            (Hom.constant (space (.product Z X₁)) (environment context) gamma)))
    Space.Monad.Laws.embed (Grade.join baseGrade (Grade.join emitGrade .prob))
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning (.bind baseJoint (.bind emit₂
          (.ret (.pair (.projectFirst (.var (.tail .head)))
            (.pair (.projectSecond (.var (.tail .head))) (.var .head)))))) safe gamma) =
      SFinite.bind baseLaw step ∧
    ∀ z x₁, step (z, x₁) = SFinite.bind obsRef₂
      (Hom.comp (SFinite.weightedPoint (space (.product Z (.product X₁ X₂))))
        (Space.pair
          (Hom.comp weight₂
            (Space.pair (Hom.identity (space X₂))
              (Hom.constant (space X₂) (space (.product Z X₁)) (z, x₁))))
          (Space.pair (Hom.constant (space X₂) (space Z) z)
            (Space.pair (Hom.constant (space X₂) (space X₁) x₁) (Hom.identity (space X₂)))))) := by
  intro baseLaw step
  refine ⟨Safe.Meaning.bind_embed_everywhere baseJoint _ safe baseSafe innerSafe gamma, fun z x₁ => ?_⟩
  change Space.Monad.Laws.embed (Grade.join emitGrade .prob) (space (.product Z (.product X₁ X₂)))
      (Safe.Meaning.meaning _ innerSafe ((z, x₁), gamma)) = _
  rw [Safe.Meaning.bind_embed_everywhere emit₂ _ innerSafe emitSafe retSafe ((z, x₁), gamma),
    emitSat (z, x₁), SFinite.bind_weight]
  apply congrArg (SFinite.bind obsRef₂)
  apply Hom.ext
  intro x₂
  let v1 : Val (X₂ :: .product Z X₁ :: context) Z := .projectFirst (.var (.tail .head))
  let v2 : Val (X₂ :: .product Z X₁ :: context) X₁ := .projectSecond (.var (.tail .head))
  let v3 : Val (X₂ :: .product Z X₁ :: context) X₂ := .var .head
  have s1 : Safe v1 Set.univ := Safe.projectFirst (Safe.var _)
  have s2 : Safe v2 Set.univ := Safe.projectSecond (Safe.var _)
  have s3 : Safe v3 Set.univ := Safe.var _
  change SFinite.scale (space (.product Z (.product X₁ X₂)))
      (weight₂ (x₂, (z, x₁)),
        Space.Monad.Laws.embed .prob (space (.product Z (.product X₁ X₂)))
          (Safe.Meaning.meaning (.ret (.pair v1 (.pair v2 v3))) retSafe (x₂, (z, x₁), gamma))) = _
  rw [Safe.Rules.ret_everywhere_of (.pair v1 (.pair v2 v3)) retSafe (Safe.pair s1 (Safe.pair s2 s3))
      (x₂, (z, x₁), gamma),
    Space.Laws.embed_unit,
    Safe.Rules.pair_apply v1 (.pair v2 v3) (Safe.pair s1 (Safe.pair s2 s3)) s1 (Safe.pair s2 s3)
      (x₂, (z, x₁), gamma),
    Safe.Rules.projectFirst_apply (.var (.tail .head)) s1 (Safe.var _) (x₂, (z, x₁), gamma),
    Safe.Rules.pair_apply v2 v3 (Safe.pair s2 s3) s2 s3 (x₂, (z, x₁), gamma),
    Safe.Rules.projectSecond_apply (.var (.tail .head)) s2 (Safe.var _) (x₂, (z, x₁), gamma),
    Safe.Values.var_apply, Safe.Values.var_apply]
  rfl

/-- Extend a conditioning answer with an additional observation `emit₂` having
a scalar density against `obsRef₂`, yielding a conditioning answer against the
product reference `obsRef₁ ⊗ obsRef₂`. -/
@[macro_inline, trust_claim] def extendObservation
    {obsRef₁ : Param.Carrier → SFinite.Law (space X₁)}
    {obsRef₂ : Param.Carrier → SFinite.Law (space X₂)}
    {baseJoint : Code context baseGrade (.product Z X₁)}
    {emit₂ : Code (.product Z X₁ :: context) emitGrade X₂}
    (baseAnswer : Core.Law.LawAnswer (conditionsAt encode Z X₁ obsRef₁) baseJoint)
    (emit₂Density : Core.Law.LawAnswer
      (densityAt (Space.productMap (Hom.identity (space (.product Z X₁))) encode) X₂
        fun pair : (Space.product (space (.product Z X₁)) Param).Carrier => obsRef₂ pair.2)
      emit₂) :
    Core.Law.LawAnswer
      (conditionsAt encode Z (.product X₁ X₂)
        fun p => SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p))
      (.bind baseJoint (.bind emit₂
        (.ret (.pair (.projectFirst (.var (.tail .head)))
          (.pair (.projectSecond (.var (.tail .head))) (.var .head)))))) where
  exhibit := extendObservationSlice baseAnswer.exhibit emit₂Density.exhibit.value
  holds := by
    obtain ⟨baseSafe, baseDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff baseJoint baseAnswer.target).mp baseAnswer.denotation
    obtain ⟨baseSliceSafe, baseSliceReal⟩ := baseAnswer.realization
    obtain ⟨emitSafe, emitDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff emit₂ emit₂Density.target).mp emit₂Density.denotation
    let baseSlice : Code (X₁ :: context) .sfin Z := baseAnswer.exhibit
    let emitScalar : Exact.Law.Continuous.Law.Scalar (X₂ :: .product Z X₁ :: context) :=
      emit₂Density.exhibit
    have jointRetSafe : Safe (.ret (.pair (.projectFirst (.var (.tail .head)))
        (.pair (.projectSecond (.var (.tail .head))) (.var .head))) :
        Code (X₂ :: .product Z X₁ :: context) .prob (.product Z (.product X₁ X₂))) Set.univ :=
      Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
        (Safe.pair (Safe.projectSecond (Safe.var _)) (Safe.var _)))
    have jointInnerSafe := Safe.Meaning.bind_safe emit₂ _ emitSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointRetSafe)
    have jointSafe := Safe.Meaning.bind_safe baseJoint _ baseSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointInnerSafe)
    have proj1Safe : Safe (.ret (.projectFirst (.var .head)) :
        Code (.product X₁ X₂ :: context) .prob X₁) Set.univ :=
      Safe.ret (Safe.projectFirst (Safe.var _))
    have baseRenSafe : Safe (baseSlice.rename (Renaming.lift (Renaming.weaken (.product X₁ X₂))))
        Set.univ := Safe.rename baseSlice _ baseSliceSafe
    have likSubstSafe : Safe (emitScalar.value.subst extendObsSubst) Set.univ :=
      Safe.subst emitScalar.value extendObsSubst extendObsSubst_safe emitScalar.safe
    have scoreSafe : Safe (.score (emitScalar.value.subst extendObsSubst)) Set.univ :=
      Safe.score likSubstSafe
    have retZSafe : Safe (.ret (.var (.tail .head)) :
        Code (.unit :: Z :: X₁ :: .product X₁ X₂ :: context) .prob Z) Set.univ :=
      Safe.ret (Safe.var _)
    have scoreRetSafe := Safe.Meaning.bind_safe _ _ scoreSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retZSafe)
    have midSafe := Safe.Meaning.bind_safe _ _ baseRenSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) scoreRetSafe)
    have sliceSafe := Safe.Meaning.bind_safe _ _ proj1Safe
      (Safe.safe_restrict _ (fun _ _ => trivial) midSafe)
    refine ⟨_, Safe.Meaning.meaning _ sliceSafe, Core.Law.lawDenotation _ jointSafe, fun p => ?_,
      sliceSafe, rfl⟩
    let weight₂At : Hom (Space.product (space X₂) (space (.product Z X₁))) SFinite.weightSpace :=
      Hom.comp emit₂Density.witness
        (Space.pair (Space.first _ _)
          (Space.pair (Space.second _ _)
            (Hom.constant (Space.product (space X₂) (space (.product Z X₁))) Param p)))
    obtain ⟨jointEq, stepEq⟩ := extendObservation_joint_law baseSafe emitSafe jointRetSafe
      jointInnerSafe jointSafe
      (obsRef₂ := obsRef₂ p) (weight₂ := weight₂At) (encode p) fun zx₁ => by
        have sat := emit₂Density.satisfaction (zx₁, p)
        rw [emitDenotes] at sat
        exact sat
    have baseSat := baseAnswer.satisfaction p
    rw [baseDenotes] at baseSat
    change ConditionsLaw
      (Space.Monad.Laws.embed baseGrade (space (.product Z X₁))
        (Safe.Meaning.meaning baseJoint baseSafe (encode p)))
      (obsRef₁ p) (Exact.Law.sectionLaw baseAnswer.witness (encode p)) at baseSat
    change ConditionsLaw
      (Space.Monad.Laws.embed (Grade.join baseGrade (Grade.join emitGrade .prob))
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ jointSafe (encode p)))
      (SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p)) _
    rw [jointEq, baseSat]
    refine conditionsLaw_extend_observation (obsRef₁ p) (obsRef₂ p)
      (Exact.Law.sectionLaw baseAnswer.witness (encode p)) weight₂At _ stepEq _ fun x₁ x₂ => ?_
    change Space.Monad.Laws.embed (Grade.join .prob (Grade.join .sfin (Grade.join .sfin .prob)))
        (space Z)
        (Safe.Meaning.meaning
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (baseSlice.rename (Renaming.lift (Renaming.weaken (.product X₁ X₂))))
              (.bind (.score (emitScalar.value.subst extendObsSubst))
                (.ret (.var (.tail .head))))))
          sliceSafe ((x₁, x₂), encode p)) = _
    rw [Safe.Meaning.bind_embed_everywhere _ _ sliceSafe proj1Safe midSafe ((x₁, x₂), encode p),
      Safe.Rules.ret_everywhere_of _ proj1Safe (Safe.projectFirst (Safe.var _)) ((x₁, x₂), encode p),
      Safe.Rules.projectFirst_apply (.var .head : Val (.product X₁ X₂ :: context) (.product X₁ X₂))
        (Safe.projectFirst (Safe.var _)) (Safe.var _) ((x₁, x₂), encode p),
      Safe.Values.var_apply, Space.Laws.embed_unit, SFinite.pure_bind]
    change Safe.Meaning.meaning _ midSafe (x₁, (x₁, x₂), encode p) = _
    rw [show Safe.Meaning.meaning _ midSafe (x₁, (x₁, x₂), encode p) =
        Space.Monad.Laws.embed (Grade.join .sfin .sfin) (space Z)
          (Safe.Meaning.meaning _ midSafe (x₁, (x₁, x₂), encode p)) from rfl,
      Density.Combinators.condition_law baseRenSafe likSubstSafe midSafe (x₁, (x₁, x₂), encode p)]
    have baseEq : Space.Monad.Laws.embed .sfin (space Z)
        (Safe.Meaning.meaning (baseSlice.rename (Renaming.lift (Renaming.weaken (.product X₁ X₂))))
          baseRenSafe (x₁, (x₁, x₂), encode p)) = Hom.apply baseAnswer.witness (x₁, encode p) := by
      have renEq := Safe.Meaning.rename_at baseSlice baseSliceSafe
        (Renaming.lift (Renaming.weaken (.product X₁ X₂))) baseRenSafe
        (x₁, (x₁, x₂), encode p) (x₁, encode p) fun v => by cases v <;> rfl
      change Safe.Meaning.meaning _ baseRenSafe (x₁, (x₁, x₂), encode p) = _
      rw [renEq, baseSliceReal]
      rfl
    rw [baseEq]
    apply congrArg (fun w => SFinite.weight w (Hom.apply baseAnswer.witness (x₁, encode p)))
    apply Hom.ext
    intro z
    have subEq : Safe.Meaning.meaning (emitScalar.value.subst extendObsSubst)
        likSubstSafe (z, x₁, (x₁, x₂), encode p) =
        emitScalar.eval (x₂, (z, x₁), encode p) :=
      Safe.Meaning.subst_at emitScalar.value emitScalar.safe
        extendObsSubst extendObsSubst_safe likSubstSafe
        (z, x₁, (x₁, x₂), encode p) (x₂, (z, x₁), encode p) fun v => by
          cases v with
          | head =>
              change Safe.Meaning.meaning
                  (.projectSecond (.var (.tail (.tail .head)) :
                    Val (Z :: X₁ :: .product X₁ X₂ :: context) (.product X₁ X₂)))
                  (Safe.projectSecond (Safe.var _)) (z, x₁, (x₁, x₂), encode p) = x₂
              rw [Safe.Rules.projectSecond_apply
                  (.var (.tail (.tail .head)) :
                    Val (Z :: X₁ :: .product X₁ X₂ :: context) (.product X₁ X₂))
                  (Safe.projectSecond (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
              rfl
          | tail rest =>
              cases rest with
              | head =>
                  change Safe.Meaning.meaning
                      (.pair (.var .head : Val (Z :: X₁ :: .product X₁ X₂ :: context) Z)
                        (.var (.tail .head) : Val (Z :: X₁ :: .product X₁ X₂ :: context) X₁))
                      (Safe.pair (Safe.var _) (Safe.var _)) (z, x₁, (x₁, x₂), encode p) = (z, x₁)
                  rw [Safe.Rules.pair_apply
                      (.var .head : Val (Z :: X₁ :: .product X₁ X₂ :: context) Z)
                      (.var (.tail .head) : Val (Z :: X₁ :: .product X₁ X₂ :: context) X₁)
                      _ (Safe.var _) (Safe.var _),
                    Safe.Values.var_apply, Safe.Values.var_apply]
                  rfl
              | tail deeper =>
                  exact Safe.Values.var_apply
                    (context := Z :: X₁ :: .product X₁ X₂ :: context)
                    (.tail (.tail (.tail deeper))) (Safe.var _) (z, x₁, (x₁, x₂), encode p)
    exact (congrArg ENNReal.finite subEq).trans (emit₂Density.realization ((z, x₁), p) x₂)

/-- Extend a conditioning answer with an additional observation `emit₂` having
a code density against `obsRef₂`, yielding a conditioning answer against the
product reference `obsRef₁ ⊗ obsRef₂`. -/
@[api rules, algorithm extendObservationRank, trust_claim] def extendObservationCode
    {obsRef₁ : Param.Carrier → SFinite.Law (space X₁)}
    {obsRef₂ : Param.Carrier → SFinite.Law (space X₂)}
    {baseJoint : Code context baseGrade (.product Z X₁)}
    {emit₂ : Code (.product Z X₁ :: context) emitGrade X₂}
    (baseAnswer : Core.Law.LawAnswer (conditionsAt encode Z X₁ obsRef₁) baseJoint)
    (emit₂Density : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space (.product Z X₁))) encode) X₂
        fun pair : (Space.product (space (.product Z X₁)) Param).Carrier => obsRef₂ pair.2)
      emit₂) :
    Core.Law.LawAnswer
      (conditionsAt encode Z (.product X₁ X₂)
        fun p => SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p))
      (.bind baseJoint (.bind emit₂
        (.ret (.pair (.projectFirst (.var (.tail .head)))
          (.pair (.projectSecond (.var (.tail .head))) (.var .head)))))) where
  exhibit := extendObservationCodeSlice baseAnswer.exhibit emit₂Density.exhibit
  holds := by
    obtain ⟨baseSafe, baseDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff baseJoint baseAnswer.target).mp baseAnswer.denotation
    obtain ⟨baseSliceSafe, baseSliceReal⟩ := baseAnswer.realization
    obtain ⟨emitSafe, emitDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff emit₂ emit₂Density.target).mp emit₂Density.denotation
    obtain ⟨codeSafe, codeRealized⟩ := emit₂Density.realization
    let baseSlice : Code (X₁ :: context) .sfin Z := baseAnswer.exhibit
    let emitCode : Code (X₂ :: .product Z X₁ :: context) .prob (.real .nonneg) :=
      emit₂Density.exhibit
    have jointRetSafe : Safe (.ret (.pair (.projectFirst (.var (.tail .head)))
        (.pair (.projectSecond (.var (.tail .head))) (.var .head))) :
        Code (X₂ :: .product Z X₁ :: context) .prob (.product Z (.product X₁ X₂))) Set.univ :=
      Safe.ret (Safe.pair (Safe.projectFirst (Safe.var _))
        (Safe.pair (Safe.projectSecond (Safe.var _)) (Safe.var _)))
    have jointInnerSafe := Safe.Meaning.bind_safe emit₂ _ emitSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointRetSafe)
    have jointSafe := Safe.Meaning.bind_safe baseJoint _ baseSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) jointInnerSafe)
    have proj1Safe : Safe (.ret (.projectFirst (.var .head)) :
        Code (.product X₁ X₂ :: context) .prob X₁) Set.univ :=
      Safe.ret (Safe.projectFirst (Safe.var _))
    have baseRenSafe : Safe (baseSlice.rename (Renaming.lift (Renaming.weaken (.product X₁ X₂))))
        Set.univ := Safe.rename baseSlice _ baseSliceSafe
    have codeSubstSafe : Safe (emitCode.subst extendObsSubst) Set.univ :=
      Safe.subst emitCode extendObsSubst extendObsSubst_safe codeSafe
    have scoreSafe : Safe (.score (.var .head) :
        Code (.real .nonneg :: Z :: X₁ :: .product X₁ X₂ :: context) .sfin .unit) Set.univ :=
      Safe.score (Safe.var _)
    have retZSafe : Safe (.ret (.var (.tail (.tail .head))) :
        Code (.unit :: .real .nonneg :: Z :: X₁ :: .product X₁ X₂ :: context) .prob Z) Set.univ :=
      Safe.ret (Safe.var _)
    have scoreRetSafe := Safe.Meaning.bind_safe _ _ scoreSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) retZSafe)
    have bindCodeSafe := Safe.Meaning.bind_safe _ _ codeSubstSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) scoreRetSafe)
    have midSafe := Safe.Meaning.bind_safe _ _ baseRenSafe
      (Safe.safe_restrict _ (fun _ _ => trivial) bindCodeSafe)
    have sliceSafe := Safe.Meaning.bind_safe _ _ proj1Safe
      (Safe.safe_restrict _ (fun _ _ => trivial) midSafe)
    refine ⟨_, Safe.Meaning.meaning _ sliceSafe, Core.Law.lawDenotation _ jointSafe, fun p => ?_,
      sliceSafe, rfl⟩
    let weight₂At : Hom (Space.product (space X₂) (space (.product Z X₁))) SFinite.weightSpace :=
      Hom.comp emit₂Density.witness
        (Space.pair (Space.first _ _)
          (Space.pair (Space.second _ _)
            (Hom.constant (Space.product (space X₂) (space (.product Z X₁))) Param p)))
    obtain ⟨jointEq, stepEq⟩ := extendObservation_joint_law baseSafe emitSafe jointRetSafe
      jointInnerSafe jointSafe
      (obsRef₂ := obsRef₂ p) (weight₂ := weight₂At) (encode p) fun zx₁ => by
        have sat := emit₂Density.satisfaction (zx₁, p)
        rw [emitDenotes] at sat
        exact sat
    have baseSat := baseAnswer.satisfaction p
    rw [baseDenotes] at baseSat
    change ConditionsLaw
      (Space.Monad.Laws.embed baseGrade (space (.product Z X₁))
        (Safe.Meaning.meaning baseJoint baseSafe (encode p)))
      (obsRef₁ p) (Exact.Law.sectionLaw baseAnswer.witness (encode p)) at baseSat
    change ConditionsLaw
      (Space.Monad.Laws.embed (Grade.join baseGrade (Grade.join emitGrade .prob))
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ jointSafe (encode p)))
      (SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p)) _
    rw [jointEq, baseSat]
    refine conditionsLaw_extend_observation (obsRef₁ p) (obsRef₂ p)
      (Exact.Law.sectionLaw baseAnswer.witness (encode p)) weight₂At _ stepEq _ fun x₁ x₂ => ?_
    rw [SFinite.weight_apply]
    change Space.Monad.Laws.embed
        (Grade.join .prob (Grade.join .sfin (Grade.join .prob (Grade.join .sfin .prob))))
        (space Z)
        (Safe.Meaning.meaning
          (.bind (.ret (.projectFirst (.var .head)))
            (.bind (baseSlice.rename (Renaming.lift (Renaming.weaken (.product X₁ X₂))))
              (.bind (emitCode.subst extendObsSubst)
                (.bind (.score (.var .head))
                  (.ret (.var (.tail (.tail .head))))))))
          sliceSafe ((x₁, x₂), encode p)) = _
    rw [Safe.Meaning.bind_embed_everywhere _ _ sliceSafe proj1Safe midSafe ((x₁, x₂), encode p),
      Safe.Rules.ret_everywhere_of _ proj1Safe (Safe.projectFirst (Safe.var _)) ((x₁, x₂), encode p),
      Safe.Rules.projectFirst_apply (.var .head : Val (.product X₁ X₂ :: context) (.product X₁ X₂))
        (Safe.projectFirst (Safe.var _)) (Safe.var _) ((x₁, x₂), encode p),
      Safe.Values.var_apply, Space.Laws.embed_unit, SFinite.pure_bind]
    change Space.Monad.Laws.embed (Grade.join .sfin (Grade.join .prob (Grade.join .sfin .prob)))
        (space Z)
        (Safe.Meaning.meaning _ midSafe (x₁, (x₁, x₂), encode p)) = _
    rw [Safe.Meaning.bind_embed_everywhere _ _ midSafe baseRenSafe bindCodeSafe
        (x₁, (x₁, x₂), encode p)]
    have baseEq : Space.Monad.Laws.embed .sfin (space Z)
        (Safe.Meaning.meaning (baseSlice.rename (Renaming.lift (Renaming.weaken (.product X₁ X₂))))
          baseRenSafe (x₁, (x₁, x₂), encode p)) = Hom.apply baseAnswer.witness (x₁, encode p) := by
      have renEq := Safe.Meaning.rename_at baseSlice baseSliceSafe
        (Renaming.lift (Renaming.weaken (.product X₁ X₂))) baseRenSafe
        (x₁, (x₁, x₂), encode p) (x₁, encode p) fun v => by cases v <;> rfl
      change Safe.Meaning.meaning _ baseRenSafe (x₁, (x₁, x₂), encode p) = _
      rw [renEq, baseSliceReal]
      rfl
    rw [baseEq]
    apply congrArg (SFinite.bind (Hom.apply baseAnswer.witness (x₁, encode p)))
    apply Hom.ext
    intro z
    obtain ⟨w, wLaw, wEq⟩ := codeRealized ((z, x₁), p) x₂
    change Safe.Meaning.meaning _ bindCodeSafe (z, x₁, (x₁, x₂), encode p) =
      SFinite.weightedPoint (space Z) (weight₂At (x₂, (z, x₁)), z)
    rw [show Safe.Meaning.meaning _ bindCodeSafe (z, x₁, (x₁, x₂), encode p) =
        Space.Monad.Laws.embed (Grade.join .prob (Grade.join .sfin .prob)) (space Z)
          (Safe.Meaning.meaning _ bindCodeSafe (z, x₁, (x₁, x₂), encode p)) from rfl,
      Safe.Meaning.bind_embed_everywhere _ _ bindCodeSafe codeSubstSafe scoreRetSafe
        (z, x₁, (x₁, x₂), encode p)]
    have codeSubEq : Safe.Meaning.meaning (emitCode.subst extendObsSubst)
        codeSubstSafe (z, x₁, (x₁, x₂), encode p) =
        Space.Monad.Laws.unit .prob (space (.real .nonneg)) w :=
      (Safe.Meaning.subst_at emitCode codeSafe extendObsSubst extendObsSubst_safe
        codeSubstSafe (z, x₁, (x₁, x₂), encode p) (x₂, (z, x₁), encode p) fun v => by
          cases v with
          | head =>
              change Safe.Meaning.meaning
                  (.projectSecond (.var (.tail (.tail .head)) :
                    Val (Z :: X₁ :: .product X₁ X₂ :: context) (.product X₁ X₂)))
                  (Safe.projectSecond (Safe.var _)) (z, x₁, (x₁, x₂), encode p) = x₂
              rw [Safe.Rules.projectSecond_apply
                  (.var (.tail (.tail .head)) :
                    Val (Z :: X₁ :: .product X₁ X₂ :: context) (.product X₁ X₂))
                  (Safe.projectSecond (Safe.var _)) (Safe.var _), Safe.Values.var_apply]
              rfl
          | tail rest =>
              cases rest with
              | head =>
                  change Safe.Meaning.meaning
                      (.pair (.var .head : Val (Z :: X₁ :: .product X₁ X₂ :: context) Z)
                        (.var (.tail .head) : Val (Z :: X₁ :: .product X₁ X₂ :: context) X₁))
                      (Safe.pair (Safe.var _) (Safe.var _)) (z, x₁, (x₁, x₂), encode p) = (z, x₁)
                  rw [Safe.Rules.pair_apply
                      (.var .head : Val (Z :: X₁ :: .product X₁ X₂ :: context) Z)
                      (.var (.tail .head) : Val (Z :: X₁ :: .product X₁ X₂ :: context) X₁)
                      _ (Safe.var _) (Safe.var _),
                    Safe.Values.var_apply, Safe.Values.var_apply]
                  rfl
              | tail deeper =>
                  exact Safe.Values.var_apply
                    (context := Z :: X₁ :: .product X₁ X₂ :: context)
                    (.tail (.tail (.tail deeper))) (Safe.var _) (z, x₁, (x₁, x₂), encode p)).trans wLaw
    rw [codeSubEq, Space.Laws.embed_unit, SFinite.pure_bind]
    change Safe.Meaning.meaning _ scoreRetSafe (w, z, x₁, (x₁, x₂), encode p) = _
    rw [show Safe.Meaning.meaning _ scoreRetSafe (w, z, x₁, (x₁, x₂), encode p) =
        Space.Monad.Laws.embed (Grade.join .sfin .prob) (space Z)
          (Safe.Meaning.meaning _ scoreRetSafe (w, z, x₁, (x₁, x₂), encode p)) from rfl,
      Safe.Meaning.bind_embed_everywhere _ _ scoreRetSafe scoreSafe retZSafe
        (w, z, x₁, (x₁, x₂), encode p)]
    have scoreRead : Safe.Meaning.meaning (.score (.var .head)) scoreSafe
        (w, z, x₁, (x₁, x₂), encode p) =
        SFinite.map (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ())
          (SFinite.score (ENNReal.finite w)) := by
      rw [Safe.Rules.score_apply _ scoreSafe (Safe.var _) (w, z, x₁, (x₁, x₂), encode p),
        Safe.Values.var_apply]
      exact Space.Primitive.scoreValue_apply _
    change SFinite.bind (Safe.Meaning.meaning (.score (.var .head)) scoreSafe
        (w, z, x₁, (x₁, x₂), encode p)) _ = _
    rw [scoreRead, SFinite.bind_map]
    have constCont :
        Hom.comp
          (Hom.comp (Space.Monad.Laws.embed .prob (space Z))
            (Hom.comp (Safe.Meaning.meaning _ retZSafe)
              (Space.pair (Hom.identity (space .unit))
                (Hom.constant (space .unit)
                  (environment (.real .nonneg :: Z :: X₁ :: .product X₁ X₂ :: context))
                  (w, z, x₁, (x₁, x₂), encode p)))))
          (Hom.constant (Space.terminal SFinite.realSource) (space .unit) ()) =
        Hom.constant (Space.terminal SFinite.realSource) (SFinite.object (space Z))
          (SFinite.pure (space Z) z) := by
      apply Hom.ext
      intro _
      change Space.Monad.Laws.embed .prob (space Z)
          (Safe.Meaning.meaning _ retZSafe ((), w, z, x₁, (x₁, x₂), encode p)) = _
      rw [Safe.Rules.ret_everywhere_of _ retZSafe (Safe.var _) ((), w, z, x₁, (x₁, x₂), encode p),
        Space.Laws.embed_unit, Safe.Values.var_apply]
      rfl
    rw [constCont, ← SFinite.scale_apply, wEq]
    rfl

private theorem flat_two_emissions_law_eq
    {priorGrade emit₁Grade emit₂Grade : Grade}
    {prior : Code context priorGrade Z}
    {emit₁ : Code (Z :: context) emit₁Grade X₁}
    {emit₂ : Code (X₁ :: Z :: context) emit₂Grade X₂}
    (priorSafe : Safe prior Set.univ)
    (emit₁Safe : Safe emit₁ Set.univ)
    (emit₂Safe : Safe emit₂ Set.univ)
    (flatSafe : Safe (.bind prior (.bind emit₁ (.bind emit₂
      (.ret (.pair (.var (.tail (.tail .head)))
        (.pair (.var (.tail .head)) (.var .head))))))) Set.univ)
    (assocSafe : Safe (.bind prior
      (.bind (.bind emit₁ (.bind emit₂ (.ret (.pair (.var (.tail .head)) (.var .head)))))
        (.ret (.pair (.var (.tail .head)) (.var .head))))) Set.univ)
    (gamma : (environment context).Carrier) :
    Space.Monad.Laws.embed (Grade.join priorGrade (Grade.join emit₁Grade (Grade.join emit₂Grade .prob)))
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ flatSafe gamma) =
      Space.Monad.Laws.embed
        (Grade.join priorGrade (Grade.join (Grade.join emit₁Grade (Grade.join emit₂Grade .prob)) .prob))
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ assocSafe gamma) := by
  have retFlatSafe : Safe (.ret (.pair (.var (.tail (.tail .head)))
      (.pair (.var (.tail .head)) (.var .head))) :
      Code (X₂ :: X₁ :: Z :: context) .prob (.product Z (.product X₁ X₂))) Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.pair (Safe.var _) (Safe.var _)))
  have inner2Safe := Safe.Meaning.bind_safe emit₂ _ emit₂Safe
    (Safe.safe_restrict _ (fun _ _ => trivial) retFlatSafe)
  have inner1Safe := Safe.Meaning.bind_safe emit₁ _ emit₁Safe
    (Safe.safe_restrict _ (fun _ _ => trivial) inner2Safe)
  have retPairSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
      Code (X₂ :: X₁ :: Z :: context) .prob (.product X₁ X₂)) Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have retOuterSafe : Safe (.ret (.pair (.var (.tail .head)) (.var .head)) :
      Code (.product X₁ X₂ :: Z :: context) .prob (.product Z (.product X₁ X₂))) Set.univ :=
    Safe.ret (Safe.pair (Safe.var _) (Safe.var _))
  have emit2PairSafe := Safe.Meaning.bind_safe emit₂ _ emit₂Safe
    (Safe.safe_restrict _ (fun _ _ => trivial) retPairSafe)
  have jointEmitSafe := Safe.Meaning.bind_safe emit₁ _ emit₁Safe
    (Safe.safe_restrict _ (fun _ _ => trivial) emit2PairSafe)
  have outerInnerSafe := Safe.Meaning.bind_safe _ _ jointEmitSafe
    (Safe.safe_restrict _ (fun _ _ => trivial) retOuterSafe)
  rw [Safe.Meaning.bind_embed_everywhere prior _ flatSafe priorSafe inner1Safe gamma,
    Safe.Meaning.bind_embed_everywhere prior _ assocSafe priorSafe outerInnerSafe gamma]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro z
  change Space.Monad.Laws.embed (Grade.join emit₁Grade (Grade.join emit₂Grade .prob))
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ inner1Safe (z, gamma)) =
      Space.Monad.Laws.embed
        (Grade.join (Grade.join emit₁Grade (Grade.join emit₂Grade .prob)) .prob)
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ outerInnerSafe (z, gamma))
  rw [Safe.Meaning.bind_embed_everywhere emit₁ _ inner1Safe emit₁Safe inner2Safe (z, gamma),
    Safe.Meaning.bind_embed_everywhere _ _ outerInnerSafe jointEmitSafe retOuterSafe (z, gamma),
    Safe.Meaning.bind_embed_everywhere emit₁ _ jointEmitSafe emit₁Safe emit2PairSafe (z, gamma),
    SFinite.bind_assoc]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro x₁
  change Space.Monad.Laws.embed (Grade.join emit₂Grade .prob)
        (space (.product Z (.product X₁ X₂)))
        (Safe.Meaning.meaning _ inner2Safe (x₁, z, gamma)) =
      SFinite.bind
        (Space.Monad.Laws.embed (Grade.join emit₂Grade .prob) (space (.product X₁ X₂))
          (Safe.Meaning.meaning _ emit2PairSafe (x₁, z, gamma))) _
  rw [Safe.Meaning.bind_embed_everywhere emit₂ _ inner2Safe emit₂Safe retFlatSafe (x₁, z, gamma),
    Safe.Meaning.bind_embed_everywhere emit₂ _ emit2PairSafe emit₂Safe retPairSafe (x₁, z, gamma),
    SFinite.bind_assoc]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro x₂
  change Space.Monad.Laws.embed .prob (space (.product Z (.product X₁ X₂)))
      (Safe.Meaning.meaning _ retFlatSafe (x₂, x₁, z, gamma)) =
    SFinite.bind
      (Space.Monad.Laws.embed .prob (space (.product X₁ X₂))
        (Safe.Meaning.meaning _ retPairSafe (x₂, x₁, z, gamma))) _
  rw [Safe.Rules.ret_everywhere_of _ retFlatSafe
      (Safe.pair (Safe.var _) (Safe.pair (Safe.var _) (Safe.var _))) (x₂, x₁, z, gamma),
    Safe.Rules.ret_everywhere_of _ retPairSafe
      (Safe.pair (Safe.var _) (Safe.var _)) (x₂, x₁, z, gamma),
    Space.Laws.embed_unit, Space.Laws.embed_unit, SFinite.pure_bind]
  change SFinite.pure _ _ = Space.Monad.Laws.embed .prob (space (.product Z (.product X₁ X₂)))
      (Safe.Meaning.meaning _ retOuterSafe (_, z, gamma))
  rw [Safe.Rules.ret_everywhere_of _ retOuterSafe
      (Safe.pair (Safe.var _) (Safe.var _)) (_, z, gamma),
    Space.Laws.embed_unit,
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.pair (Safe.var _) (Safe.var _)),
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Rules.pair_apply _ _ _ (Safe.var _) (Safe.var _)]
  dsimp only [Hom.identity]
  simp only [Safe.Values.var_apply]
  rfl

/-- Code-density rule for flat two-observation generative models
`do z ← prior; x₁ ← emit₁; x₂ ← emit₂; return (z, (x₁, x₂))`. -/
@[api rules, algorithm priorEmissionRank, trust_claim] noncomputable def priorTwoEmissionsCode
    {priorGrade emit₁Grade emit₂Grade : Grade}
    {obsRef₁ : Param.Carrier → SFinite.Law (space X₁)}
    {obsRef₂ : Param.Carrier → SFinite.Law (space X₂)}
    {prior : Code context priorGrade Z}
    {emit₁ : Code (Z :: context) emit₁Grade X₁}
    {emit₂ : Code (X₁ :: Z :: context) emit₂Grade X₂}
    (priorSafe : Safe prior Set.univ := by assumption)
    (emit₁Density : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space Z)) encode) X₁
        fun pair : (Space.product (space Z) Param).Carrier => obsRef₁ pair.2)
      emit₁)
    (emit₂Density : Core.Law.LawAnswer
      (densityCodeAt
        (Space.productMap (Hom.identity (space X₁))
          (Space.productMap (Hom.identity (space Z)) encode)) X₂
        fun pair : (Space.product (space X₁) (Space.product (space Z) Param)).Carrier =>
          obsRef₂ pair.2.2)
      emit₂) :
    Core.Law.LawAnswer
      (conditionsAt encode Z (.product X₁ X₂)
        fun p => SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p))
      (.bind prior (.bind emit₁ (.bind emit₂
        (.ret (.pair (.var (.tail (.tail .head)))
          (.pair (.var (.tail .head)) (.var .head))))))) :=
  let jointEmit : Code (Z :: context) (Grade.join emit₁Grade (Grade.join emit₂Grade .prob))
      (.product X₁ X₂) :=
    .bind emit₁ (.bind emit₂ (.ret (.pair (.var (.tail .head)) (.var .head))))
  let jointEmitDensity : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space Z)) encode) (.product X₁ X₂)
        fun pair : (Space.product (space Z) Param).Carrier =>
          SFinite.product (space X₁) (space X₂) (obsRef₁ pair.2, obsRef₂ pair.2))
      jointEmit :=
    Density.Combinators.jointCodeAt emit₁Density emit₂Density
  let assocAnswer := priorEmissionCode (X := .product X₁ X₂)
    (obsRef := fun p => SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p))
    priorSafe jointEmitDensity
  { exhibit := assocAnswer.exhibit
    holds := by
      obtain ⟨emit₁Safe, _⟩ :=
        (Core.Law.sem_churchLaw_iff emit₁ emit₁Density.target).mp emit₁Density.denotation
      obtain ⟨emit₂Safe, _⟩ :=
        (Core.Law.sem_churchLaw_iff emit₂ emit₂Density.target).mp emit₂Density.denotation
      obtain ⟨assocSafe, assocDenotes⟩ :=
        (Core.Law.sem_churchLaw_iff _ assocAnswer.target).mp assocAnswer.denotation
      have retFlatSafe : Safe (.ret (.pair (.var (.tail (.tail .head)))
          (.pair (.var (.tail .head)) (.var .head))) :
          Code (X₂ :: X₁ :: Z :: context) .prob (.product Z (.product X₁ X₂))) Set.univ :=
        Safe.ret (Safe.pair (Safe.var _) (Safe.pair (Safe.var _) (Safe.var _)))
      have inner2Safe := Safe.Meaning.bind_safe emit₂ _ emit₂Safe
        (Safe.safe_restrict _ (fun _ _ => trivial) retFlatSafe)
      have inner1Safe := Safe.Meaning.bind_safe emit₁ _ emit₁Safe
        (Safe.safe_restrict _ (fun _ _ => trivial) inner2Safe)
      have flatSafe := Safe.Meaning.bind_safe prior _ priorSafe
        (Safe.safe_restrict _ (fun _ _ => trivial) inner1Safe)
      refine ⟨_, assocAnswer.witness, Core.Law.lawDenotation _ flatSafe, fun p => ?_,
        assocAnswer.realization⟩
      have eqLaw := flat_two_emissions_law_eq priorSafe emit₁Safe emit₂Safe flatSafe assocSafe
        (encode p)
      have sat := assocAnswer.satisfaction p
      rw [assocDenotes] at sat
      exact eqLaw.trans sat }

/-- Scalar-density version of `priorTwoEmissionsCode`. -/
@[macro_inline, trust_claim] noncomputable def priorTwoEmissions
    {priorGrade emit₁Grade emit₂Grade : Grade}
    {obsRef₁ : Param.Carrier → SFinite.Law (space X₁)}
    {obsRef₂ : Param.Carrier → SFinite.Law (space X₂)}
    {prior : Code context priorGrade Z}
    {emit₁ : Code (Z :: context) emit₁Grade X₁}
    {emit₂ : Code (X₁ :: Z :: context) emit₂Grade X₂}
    (priorSafe : Safe prior Set.univ)
    (emit₁Density : Core.Law.LawAnswer
      (densityAt (Space.productMap (Hom.identity (space Z)) encode) X₁
        fun pair : (Space.product (space Z) Param).Carrier => obsRef₁ pair.2)
      emit₁)
    (emit₂Density : Core.Law.LawAnswer
      (densityAt
        (Space.productMap (Hom.identity (space X₁))
          (Space.productMap (Hom.identity (space Z)) encode)) X₂
        fun pair : (Space.product (space X₁) (Space.product (space Z) Param)).Carrier =>
          obsRef₂ pair.2.2)
      emit₂) :
    Core.Law.LawAnswer
      (conditionsAt encode Z (.product X₁ X₂)
        fun p => SFinite.product (space X₁) (space X₂) (obsRef₁ p, obsRef₂ p))
      (.bind prior (.bind emit₁ (.bind emit₂
        (.ret (.pair (.var (.tail (.tail .head)))
          (.pair (.var (.tail .head)) (.var .head))))))) :=
  priorTwoEmissionsCode priorSafe (Density.Law.scalarToCode emit₁Density)
    (Density.Law.scalarToCode emit₂Density)

end MultipleObservations

section ExplicitPairing

variable {Param : Core.Law.QSpace} {context : Ctx}
  {encode : Hom Param (environment context)} {grade : Grade} {Z X : Ty}

/-- Explicit pairing rule for standalone `score`-authored models (such as
record linkage) paired with their generative joint program via a QBS
`ConditionsLaw` proof. -/
@[macro_inline, trust_claim] def pair
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (slice : Code (X :: context) .sfin Z)
    (jointSafe : Safe joint Set.univ)
    (sliceSafe : Safe slice Set.univ)
    (holds : ∀ p,
      ConditionsLaw
        (Space.Monad.Laws.embed grade (space (.product Z X))
          (Safe.Meaning.meaning joint jointSafe (encode p)))
        (obsRef p)
        (Exact.Law.sectionLaw (Safe.Meaning.meaning slice sliceSafe) (encode p))) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint where
  exhibit := slice
  holds := ⟨_, Safe.Meaning.meaning slice sliceSafe, Core.Law.lawDenotation joint jointSafe,
    holds, sliceSafe, rfl⟩

/-- Explicit pairing rule for first-order standalone `score`-authored models
paired with their generative joint via a first-order `ConditionsKernel` proof. -/
@[macro_inline, trust_claim] def pairFirstOrder {α : Type} {source : Measure.Space α}
    {env : Ch.Carrier.Space.FirstOrderContext context}
    (zType : Syntax.FirstOrder Z) (xType : Syntax.FirstOrder X)
    {encodeRaw : α → Env base context}
    (measurable : MeasurableMap source env.space encodeRaw)
    {obsRef : Kernel source xType.space} (obsRefFinite : ∀ a, Measure.SFinite (obsRef a))
    {joint : Code context grade (.product Z X)}
    (slice : Code (X :: context) .sfin Z)
    (jointInterp : Safe.FirstOrder.FirstOrderInterpretation env (.product zType xType) joint)
    (sliceInterp : Safe.FirstOrder.FirstOrderInterpretation
      (Ch.Carrier.Space.FirstOrderContext.cons xType env) zType slice)
    (kernelCond : ConditionsKernel
      (jointInterp.kernel.precomp encodeRaw measurable)
      obsRef
      (sliceInterp.kernel.precomp
        (fun pair : α × X.denote base => (pair.2, encodeRaw pair.1))
        (Measure.Space.pair_measurable (Measure.Space.second_measurable source xType.space)
          (MeasurableMap.comp measurable (Measure.Space.first_measurable source xType.space))))
      (sliceInterp.kernel_isSFinite.precomp _ _)) :
    Core.Law.LawAnswer
      (conditionsAt (Exact.Encoded.lawEncoding measurable) Z X
        (Density.Kernel.lawReference xType obsRef obsRefFinite))
      joint :=
  pair slice jointInterp.safe sliceInterp.safe fun a => by
    apply lawMeasure_injective .sfin (.product zType xType)
    rw [lawMeasure_embed]
    have jointK : lawMeasure grade (.product zType xType)
        (Safe.Meaning.meaning joint jointInterp.safe (Exact.Encoded.lawEncoding measurable a)) =
        (jointInterp.kernel.precomp encodeRaw measurable) a :=
      (Safe.FirstOrder.FirstOrderInterpretation.kernel_apply jointInterp (encodeRaw a)).symm
    rw [jointK, kernelCond a]
    exact (lawMeasure_reverseSemiproductLaw zType xType (obsRef a) (obsRefFinite a)
      (Exact.Law.sectionLaw (Safe.Meaning.meaning slice sliceInterp.safe)
        (Exact.Encoded.lawEncoding measurable a))
      _ _ fun xRaw => by
        rw [Kernel.precomp_apply, Kernel.precomp_apply,
          Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, ← lawMeasure_embed]
        rfl).symm

/-- Automatic pairing of any joint program and standalone `score`-authored
slice model whenever `joint` has a density against `latentRef ⊗ obsRef` and
`slice` has an equal density against `latentRef` (through any density delivery). -/
@[macro_inline, trust_claim] def ofJointDensityWith
    {jointDelivery : Core.Request.Interface
      (Hom (Space.product (space (.product Z X)) Param) SFinite.weightSpace)}
    {sliceDelivery : Core.Request.Interface
      (Hom (Space.product (space Z) (Space.product (space X) Param)) SFinite.weightSpace)}
    {latentRef : Param.Carrier → SFinite.Law (space Z)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (slice : Code (X :: context) .sfin Z)
    (sliceSafe : Safe slice Set.univ)
    (jointDensity : Core.Law.LawAnswer
      (Density.Law.densityWith (context := context) (result := .product Z X)
        jointDelivery encode
        fun p => SFinite.product (space Z) (space X) (latentRef p, obsRef p))
      joint)
    (sliceDensity : Core.Law.LawAnswer
      (Density.Law.densityWith (context := X :: context) (result := Z)
        sliceDelivery (Space.productMap (Hom.identity (space X)) encode)
        fun pair : (Space.product (space X) Param).Carrier => latentRef pair.2)
      slice)
    (sameDensity : ∀ p z x,
      Hom.apply jointDensity.witness ((z, x), p) = Hom.apply sliceDensity.witness (z, (x, p))) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint where
  exhibit := slice
  holds := by
    obtain ⟨jointSafe, jointDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff joint jointDensity.target).mp jointDensity.denotation
    obtain ⟨_, sliceDenotes⟩ :=
      (Core.Law.sem_churchLaw_iff slice sliceDensity.target).mp sliceDensity.denotation
    refine ⟨_, Safe.Meaning.meaning slice sliceSafe, Core.Law.lawDenotation joint jointSafe,
      fun p => ?_, sliceSafe, rfl⟩
    have jSat := jointDensity.satisfaction p
    rw [jointDenotes] at jSat
    change Space.Monad.Laws.embed grade (space (.product Z X))
        (Safe.Meaning.meaning joint jointSafe (encode p)) = _ at jSat
    have sliceSecEq : Exact.Law.sectionLaw (Safe.Meaning.meaning slice sliceSafe) (encode p) =
        Hom.comp (SFinite.weightValue (space Z))
          (Space.pair
            (Space.curry
              (Hom.comp (sectionWeight jointDensity.witness p) (Space.swap (space X) (space Z))))
            (Hom.constant (space X) (SFinite.object (space Z)) (latentRef p))) := by
      apply Hom.ext
      intro x
      have sSat := sliceDensity.satisfaction (x, p)
      rw [sliceDenotes] at sSat
      change Safe.Meaning.meaning slice sliceSafe (x, encode p) = _ at sSat
      refine sSat.trans ?_
      change SFinite.weight _ (latentRef p) = SFinite.weightValue (space Z) (_, latentRef p)
      rw [SFinite.weightValue_apply]
      apply congrArg (fun w => SFinite.weight w (latentRef p))
      apply Hom.ext
      intro z
      exact (sameDensity p z x).symm
    unfold ConditionsLaw
    change Space.Monad.Laws.embed grade (space (.product Z X))
        (Safe.Meaning.meaning joint jointSafe (encode p)) = _
    rw [jSat, sliceSecEq]
    exact conditionsLaw_of_product_density (latentRef p) (obsRef p)
      (sectionWeight jointDensity.witness p)

/-- Pair a joint program with a standalone `score`-authored slice from matching
scalar densities against `latentRef ⊗ obsRef` and `latentRef`. -/
@[macro_inline, trust_claim] def ofJointDensity
    {latentRef : Param.Carrier → SFinite.Law (space Z)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (slice : Code (X :: context) .sfin Z)
    (sliceSafe : Safe slice Set.univ)
    (jointDensity : Core.Law.LawAnswer
      (densityAt encode (.product Z X)
        fun p => SFinite.product (space Z) (space X) (latentRef p, obsRef p))
      joint)
    (sliceDensity : Core.Law.LawAnswer
      (densityAt (Space.productMap (Hom.identity (space X)) encode) Z
        fun pair : (Space.product (space X) Param).Carrier => latentRef pair.2)
      slice)
    (sameDensity : ∀ p z x,
      jointDensity.exhibit.eval ((z, x), encode p) = sliceDensity.exhibit.eval (z, (x, encode p))) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint :=
  ofJointDensityWith slice sliceSafe jointDensity sliceDensity fun p z x => by
    rw [← jointDensity.realization p (z, x), ← sliceDensity.realization (x, p) z,
      sameDensity p z x]
    rfl

/-- Pair a joint program with a standalone `score`-authored slice from matching
code densities against `latentRef ⊗ obsRef` and `latentRef`. -/
@[macro_inline, trust_claim] def ofJointDensityCode
    {latentRef : Param.Carrier → SFinite.Law (space Z)}
    {obsRef : Param.Carrier → SFinite.Law (space X)}
    {joint : Code context grade (.product Z X)}
    (slice : Code (X :: context) .sfin Z)
    (sliceSafe : Safe slice Set.univ)
    (jointDensity : Core.Law.LawAnswer
      (densityCodeAt encode (.product Z X)
        fun p => SFinite.product (space Z) (space X) (latentRef p, obsRef p))
      joint)
    (sliceDensity : Core.Law.LawAnswer
      (densityCodeAt (Space.productMap (Hom.identity (space X)) encode) Z
        fun pair : (Space.product (space X) Param).Carrier => latentRef pair.2)
      slice)
    (sameDensity : ∀ p z x,
      Hom.apply jointDensity.witness ((z, x), p) = Hom.apply sliceDensity.witness (z, (x, p))) :
    Core.Law.LawAnswer (conditionsAt encode Z X obsRef) joint :=
  ofJointDensityWith slice sliceSafe jointDensity sliceDensity sameDensity

end ExplicitPairing

end RePPL.Inference.Density.Condition.Rules
