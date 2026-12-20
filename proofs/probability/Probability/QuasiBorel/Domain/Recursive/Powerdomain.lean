module

public import Probability.QuasiBorel.Domain.Recursive.Operator
public import Probability.QuasiBorel.Domain.Powerdomain.Lift
public import Probability.QuasiBorel.Domain.Powerdomain.Laws

/-!
# Recursive operators into the statistical powerdomain

The statistical powerdomain `T` as recursive-operator combinators over the real
source: `powerdomain F` is `T F`, and `arrowT F G` is the function space
`F ⇒ T G`, with `F` applied to the swapped input. A partial map acts through
`ofLift`, the strong monad morphism `lift → T`, by Kleisli extension of `T`.
Both actions are defined everywhere. Each combinator takes its coherence from
its arguments.

Four recursive types are solved by `solve_predomain`: lazy lists
`D ≅ 1 + A × T D`, trees `D ≅ 1 + T D × T D` with random children, resumptions
`D ≅ A ⇒ T D`, and the reflexive `D ≅ D ⇒ T D`.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
open Probability.Measure.Real (borel Carrier)
open Probability.QuasiBorel.SFinite (realSource)

universe v w x y z u' v' w'

set_option hygiene false in
set_option quotPrecheck false in
/-- The nullary product, the unit predomain at carrier universe `v`. -/
local notation "unit" =>
  Predomain.pi (fun index : PEmpty.{v + 1} => PEmpty.elim (C := Predomain.{0, v} _) index)

namespace Operator

/-! ### The actions on partial maps -/

section Actions

variable {X X' X'' Y Y' Y'' : Predomain.{0, v} realSource}

/-- `T` on a partial map: `T.kleisli (ofLift ∘ h)`, which sends failure to zero.
It is defined everywhere. -/
private noncomputable def powerdomainAction (morphism : Hom X (lift Y)) :
    Hom (Predomain.powerdomain X) (Predomain.powerdomain Y) :=
  Powerdomain.kleisli (Hom.comp (Powerdomain.ofLift Y) morphism)

private theorem powerdomainAction_up (X : Predomain.{0, v} realSource) :
    powerdomainAction (up X) = Hom.identity (Predomain.powerdomain X) := by
  change Powerdomain.kleisli (Hom.comp (Powerdomain.ofLift X) (up X)) = _
  rw [Powerdomain.ofLift_comp_up, Powerdomain.kleisli_pure]

/-- On a total map, the action is `T`'s functor action. -/
private theorem powerdomainAction_up_comp (morphism : Hom X Y) :
    powerdomainAction (Hom.comp (up Y) morphism) = Powerdomain.map morphism := by
  change Powerdomain.kleisli (Hom.comp (Powerdomain.ofLift Y) (Hom.comp (up Y) morphism)) =
    Powerdomain.kleisli (Hom.comp (Powerdomain.pure Y) morphism)
  rw [← Hom.comp_assoc, Powerdomain.ofLift_comp_up]

private theorem powerdomainAction_comp (first : Hom X (lift Y)) (second : Hom Y (lift Y')) :
    Hom.comp (powerdomainAction second) (powerdomainAction first) =
      powerdomainAction (Hom.comp (Predomain.kleisli second) first) := by
  change Hom.comp (Powerdomain.kleisli (Hom.comp (Powerdomain.ofLift Y') second))
      (Powerdomain.kleisli (Hom.comp (Powerdomain.ofLift Y) first)) =
    Powerdomain.kleisli (Hom.comp (Powerdomain.ofLift Y') (Hom.comp (Predomain.kleisli second) first))
  rw [Powerdomain.kleisli_comp, ← Hom.comp_assoc (Powerdomain.ofLift Y'),
    Powerdomain.ofLift_kleisli, Hom.comp_assoc]

/-- The action is strict: it sends `T`'s zero to zero. -/
private theorem powerdomainAction_strict (morphism : Hom X (lift Y)) :
    powerdomainAction morphism (Powerdomain.pointed X).bottom = (Powerdomain.pointed Y).bottom :=
  Powerdomain.zero_bind _

private theorem powerdomainAction_continuous :
    (homOrder X (lift Y)).Continuous
      (homOrder (Predomain.powerdomain X) (Predomain.powerdomain Y)) powerdomainAction :=
  (Powerdomain.kleisli_continuous X Y).comp
    ((totalCategory realSource).comp_continuous_right (Powerdomain.ofLift Y))

/-- The function space into `T` on partial maps:
`h ↦ T.kleisli (ofLift ∘ after) ∘ extend h ∘ before`, where `extend h` is the
strict extension into `T`, pointed by zero. It is defined everywhere. -/
private noncomputable def arrowTAction (before : Hom X' (lift X)) (after : Hom Y (lift Y')) :
    Hom (exponential X (Predomain.powerdomain Y)) (exponential X' (Predomain.powerdomain Y')) :=
  curry (Hom.comp (powerdomainAction after)
    (Hom.comp (extendMap X (Predomain.powerdomain Y) (Powerdomain.pointed Y))
      (pair (first (exponential X (Predomain.powerdomain Y)) X')
        (Hom.comp before (second (exponential X (Predomain.powerdomain Y)) X')))))

private theorem arrowTAction_apply (before : Hom X' (lift X)) (after : Hom Y (lift Y'))
    (morphism : Hom X (Predomain.powerdomain Y)) :
    arrowTAction before after morphism = Hom.comp (powerdomainAction after)
      (Hom.comp (extend (Powerdomain.pointed Y) morphism) before) :=
  Hom.ext (fun _ => rfl)

private theorem arrowTAction_identity (X Y : Predomain.{0, v} realSource) :
    arrowTAction (up X) (up Y) = Hom.identity (exponential X (Predomain.powerdomain Y)) :=
  Hom.ext (fun (morphism : Hom X (Predomain.powerdomain Y)) => by
    rw [arrowTAction_apply, powerdomainAction_up]
    exact Hom.ext (fun _ => rfl))

private theorem arrowTAction_comp (before₁ : Hom X'' (lift X')) (before₂ : Hom X' (lift X))
    (after₁ : Hom Y (lift Y')) (after₂ : Hom Y' (lift Y'')) :
    Hom.comp (arrowTAction before₁ after₂) (arrowTAction before₂ after₁) =
      arrowTAction (Hom.comp (Predomain.kleisli before₂) before₁)
        (Hom.comp (Predomain.kleisli after₂) after₁) :=
  Hom.ext (fun (morphism : Hom X (Predomain.powerdomain Y)) => by
    have inner := extend_comp_strict (liftPointed X) (Powerdomain.pointed Y) before₂
      (extend (Powerdomain.pointed Y) morphism) rfl
    have outer := extend_comp_strict (Powerdomain.pointed Y) (Powerdomain.pointed Y')
      (Hom.comp (extend (Powerdomain.pointed Y) morphism) before₂) (powerdomainAction after₁)
      (powerdomainAction_strict after₁)
    refine Hom.ext (fun point => ?_)
    change powerdomainAction after₂ (extend (Powerdomain.pointed Y')
        (Hom.comp (powerdomainAction after₁)
          (Hom.comp (extend (Powerdomain.pointed Y) morphism) before₂)) (before₁ point)) =
      powerdomainAction (Hom.comp (Predomain.kleisli after₂) after₁)
        (extend (Powerdomain.pointed Y) morphism (Predomain.kleisli before₂ (before₁ point)))
    rw [← powerdomainAction_comp]
    exact congrArg (powerdomainAction after₂)
      ((congrArg (fun map => map.val.toFun (before₁ point)) outer).symm.trans
        (congrArg (powerdomainAction after₁)
          (congrArg (fun map => map.val.toFun (before₁ point)) inner).symm)))

/-- `arrowTAction` is jointly continuous in its two maps: it is the curried form
of one morphism. -/
private theorem arrowTAction_continuous :
    ((homOrder X' (lift X)).product (homOrder Y (lift Y'))).Continuous
      (homOrder (exponential X (Predomain.powerdomain Y))
        (exponential X' (Predomain.powerdomain Y')))
      (fun maps => arrowTAction maps.1 maps.2) := by
  let joint : Hom (Predomain.product (exponential X' (lift X)) (exponential Y (lift Y')))
      (exponential (exponential X (Predomain.powerdomain Y))
        (exponential X' (Predomain.powerdomain Y'))) :=
    curry (curry (Hom.comp (Powerdomain.bind Y Y')
      (pair (Hom.comp (extendMap X (Predomain.powerdomain Y) (Powerdomain.pointed Y))
          (pair (Hom.comp (second _ _) (first _ _))
            (Hom.comp (evaluate X' (lift X))
              (pair (Hom.comp (first _ _) (Hom.comp (first _ _) (first _ _))) (second _ _)))))
        (Hom.comp (curry (Hom.comp (Powerdomain.ofLift Y') (evaluate Y (lift Y'))))
          (Hom.comp (second _ _) (Hom.comp (first _ _) (first _ _)))))))
  have same : (fun maps : Hom X' (lift X) × Hom Y (lift Y') => arrowTAction maps.1 maps.2) =
      fun maps => (joint.val.toFun maps : Hom (exponential X (Predomain.powerdomain Y))
        (exponential X' (Predomain.powerdomain Y'))) :=
    funext (fun _ => Hom.ext (fun _ => Hom.ext (fun _ => rfl)))
  rw [same]
  exact joint.property

end Actions

/-! ### The combinators -/

variable {PObj : Type x} {P : Expansion.{x, y, z} PObj} {Obj : Type u'}
  {E : Expansion.{u', v', w'} Obj}

/-- `T F`. A partial map `h` acts by `T.kleisli (ofLift ∘ h)`, defined
everywhere; the coherence is `T`'s action on the argument's. -/
noncomputable def powerdomain (F : RecursiveOperator P E (expansion.{0, v} borel)) :
    RecursiveOperator P E (expansion.{0, v} borel) where
  total :=
    { obj := fun object => Predomain.powerdomain (F.total.obj object)
      map := fun morphism => Powerdomain.map (F.total.map morphism)
      map_identity := fun object =>
        (congrArg Powerdomain.map (F.total.map_identity object)).trans Powerdomain.map_identity
      map_comp := fun after before =>
        (congrArg Powerdomain.map (F.total.map_comp after before)).trans
          (Powerdomain.map_comp (F.total.map before) (F.total.map after)) }
  expanded :=
    { obj := fun object => Predomain.powerdomain (F.expanded.obj object)
      map := fun morphism => Hom.comp (up _) (powerdomainAction (F.expanded.map morphism))
      map_identity := fun object =>
        (congrArg (fun map => Hom.comp (up _) (powerdomainAction map))
          (F.expanded.map_identity object)).trans
          ((congrArg (Hom.comp (up _)) (powerdomainAction_up (F.expanded.obj object))).trans
            (Hom.identity_right _))
      map_comp := fun after before =>
        (congrArg (fun map => Hom.comp (up _) (powerdomainAction map))
          (F.expanded.map_comp after before)).trans
          ((congrArg (Hom.comp (up _))
            (powerdomainAction_comp (F.expanded.map before) (F.expanded.map after)).symm).trans
            (Hom.ext (fun _ => rfl))) }
  locallyContinuous := fun domain codomain =>
    ((totalCategory realSource).comp_continuous_right (up _)).comp
      (powerdomainAction_continuous.comp (F.locallyContinuous domain codomain))
  coherence := fun object =>
    { hom := Powerdomain.map (F.coherence object).hom
      inv := Powerdomain.map (F.coherence object).inv
      inv_hom := (Powerdomain.map_comp _ _).symm.trans
        ((congrArg Powerdomain.map (F.coherence object).inv_hom).trans Powerdomain.map_identity)
      hom_inv := (Powerdomain.map_comp _ _).symm.trans
        ((congrArg Powerdomain.map (F.coherence object).hom_inv).trans Powerdomain.map_identity) }
  coherence_natural := fun {domain codomain} morphism => by
    let forth : Hom (F.expanded.obj codomain) (F.total.obj codomain) := (F.coherence codomain).hom
    let back : Hom (F.total.obj codomain) (F.expanded.obj codomain) := (F.coherence codomain).inv
    let start : Hom (F.expanded.obj domain) (F.total.obj domain) := (F.coherence domain).hom
    let action : Hom (F.total.obj domain) (F.total.obj codomain) := F.total.map morphism
    have mapped : powerdomainAction (F.expanded.map ((P.product E).mixed.embed morphism)) =
        Powerdomain.map (Hom.comp back (Hom.comp action start)) :=
      (congrArg powerdomainAction (F.map_embed morphism)).trans (powerdomainAction_up_comp _)
    have cancel : Hom.comp forth back = Hom.identity _ := (F.coherence codomain).hom_inv
    have collapse : Hom.comp (Powerdomain.map forth)
        (Powerdomain.map (Hom.comp back (Hom.comp action start))) =
        Hom.comp (Powerdomain.map action) (Powerdomain.map start) := by
      rw [← Powerdomain.map_comp, ← Powerdomain.map_comp, ← Hom.comp_assoc, cancel,
        Hom.identity_left]
    refine Hom.ext (fun point => ?_)
    change up _ (Powerdomain.map forth
        (powerdomainAction (F.expanded.map ((P.product E).mixed.embed morphism)) point)) =
      up _ (Powerdomain.map action (Powerdomain.map start point))
    rw [mapped]
    exact congrArg (up _) (congrArg (fun map => map.val.toFun point) collapse)

/-- The function space `F ⇒ T G`, with `F` applied to the swapped input. Partial
maps act by `h ↦ T.kleisli (ofLift ∘ g) ∘ extend h ∘ f`, where `extend h` is the
strict extension into `T`, pointed by zero; it is defined everywhere. The
coherence precomposes with the inverse of `F`'s and postcomposes with `T`'s
action on `G`'s. -/
noncomputable def arrowT (F G : RecursiveOperator P E (expansion.{0, v} borel)) :
    RecursiveOperator P E (expansion.{0, v} borel) where
  total :=
    { obj := fun object =>
        exponential (F.total.obj (object.2, object.1)) (Predomain.powerdomain (G.total.obj object))
      map := fun {domain codomain} morphism => arrowTAction
        (Hom.comp (up _) (F.total.map (source := (codomain.2, codomain.1))
          (target := (domain.2, domain.1)) (morphism.2, morphism.1)))
        (Hom.comp (up _) (G.total.map morphism))
      map_identity := fun object =>
        (congr (congrArg (fun before after => arrowTAction (Hom.comp (up _) before) (Hom.comp (up _) after)) (F.total.map_identity (object.2, object.1))) (G.total.map_identity object)).trans
          (arrowTAction_identity (F.total.obj (object.2, object.1)) (G.total.obj object))
      map_comp := fun {first second third} after before =>
        (congr (congrArg (fun before after => arrowTAction (Hom.comp (up _) before) (Hom.comp (up _) after)) (F.total.map_comp (first := (third.2, third.1)) (second := (second.2, second.1))
            (third := (first.2, first.1)) (before.2, before.1) (after.2, after.1))) (G.total.map_comp after before)).trans
          ((congr (congrArg arrowTAction ((expansion borel).embed_comp _ _)) ((expansion borel).embed_comp _ _)).trans (arrowTAction_comp _ _ _ _).symm) }
  expanded :=
    { obj := fun object =>
        exponential (F.expanded.obj (object.2, object.1)) (Predomain.powerdomain (G.expanded.obj object))
      map := fun {domain codomain} morphism => Hom.comp (up _) (arrowTAction
        (F.expanded.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
          (morphism.2, morphism.1))
        (G.expanded.map morphism))
      map_identity := fun object =>
        (congr (congrArg (fun before after => Hom.comp (up _) (arrowTAction before after)) (F.expanded.map_identity (object.2, object.1))) (G.expanded.map_identity object)).trans
          ((congrArg (Hom.comp (up _))
            (arrowTAction_identity (F.expanded.obj (object.2, object.1)) (G.expanded.obj object))).trans
            (Hom.identity_right _))
      map_comp := fun {first second third} after before =>
        (congr (congrArg (fun before after => Hom.comp (up _) (arrowTAction before after)) (F.expanded.map_comp (first := (third.2, third.1)) (second := (second.2, second.1))
            (third := (first.2, first.1)) (before.2, before.1) (after.2, after.1))) (G.expanded.map_comp after before)).trans
          ((congrArg (Hom.comp (up _)) (arrowTAction_comp _ _ _ _).symm).trans
            (Hom.ext (fun _ => rfl))) }
  locallyContinuous := fun domain codomain => by
    have swapped : ((P.product E).mixed.expanded.order domain codomain).Continuous
        ((P.product E).mixed.expanded.order (codomain.2, codomain.1) (domain.2, domain.1))
        (fun morphism => ((morphism.2, morphism.1) :
          (P.product E).mixed.expanded.Hom (codomain.2, codomain.1) (domain.2, domain.1))) :=
      ⟨fun below => ⟨below.2, below.1⟩, fun _ _ => rfl⟩
    have maps := ((F.locallyContinuous (codomain.2, codomain.1) (domain.2, domain.1)).comp
      swapped).pair (G.locallyContinuous domain codomain)
    have acted := (arrowTAction_continuous (X := F.expanded.obj (domain.2, domain.1))
      (X' := F.expanded.obj (codomain.2, codomain.1)) (Y := G.expanded.obj domain)
      (Y' := G.expanded.obj codomain)).comp maps
    exact ((totalCategory realSource).comp_continuous_right (up _)).comp acted
  coherence := fun object =>
    { hom := arrowTAction (Hom.comp (up _) (F.coherence (object.2, object.1)).inv)
        (Hom.comp (up _) (G.coherence object).hom)
      inv := arrowTAction (Hom.comp (up _) (F.coherence (object.2, object.1)).hom)
        (Hom.comp (up _) (G.coherence object).inv)
      inv_hom := (arrowTAction_comp _ _ _ _).trans ((congr (congrArg arrowTAction (((expansion borel).embed_comp _ _).symm.trans
          ((congrArg (expansion borel).embed (F.coherence (object.2, object.1)).inv_hom).trans
            ((expansion borel).embed_identity _)))) (((expansion borel).embed_comp _ _).symm.trans
          ((congrArg (expansion borel).embed (G.coherence object).inv_hom).trans
            ((expansion borel).embed_identity _)))).trans (arrowTAction_identity _ _))
      hom_inv := (arrowTAction_comp _ _ _ _).trans ((congr (congrArg arrowTAction (((expansion borel).embed_comp _ _).symm.trans
          ((congrArg (expansion borel).embed (F.coherence (object.2, object.1)).hom_inv).trans
            ((expansion borel).embed_identity _)))) (((expansion borel).embed_comp _ _).symm.trans
          ((congrArg (expansion borel).embed (G.coherence object).hom_inv).trans
            ((expansion borel).embed_identity _)))).trans (arrowTAction_identity _ _)) }
  coherence_natural := fun {domain codomain} morphism => by
    refine (congr (congrArg (fun before after => Hom.comp (up _) (Hom.comp
        (arrowTAction (Hom.comp (up _) (F.coherence (codomain.2, codomain.1)).inv)
          (Hom.comp (up _) (G.coherence codomain).hom))
        (arrowTAction before after))) (F.map_embed (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
        (morphism.2, morphism.1))) (G.map_embed morphism)).trans ?_
    show _ = Hom.comp (up _) (Hom.comp
      (arrowTAction (Hom.comp (up _) (F.total.map (source := (codomain.2, codomain.1))
          (target := (domain.2, domain.1)) (morphism.2, morphism.1)))
        (Hom.comp (up _) (G.total.map morphism)))
      (arrowTAction (Hom.comp (up _) (F.coherence (domain.2, domain.1)).inv)
        (Hom.comp (up _) (G.coherence domain).hom)))
    refine (congrArg (Hom.comp (up _)) (arrowTAction_comp _ _ _ _)).trans
      (Eq.trans ?_ (congrArg (Hom.comp (up _)) (arrowTAction_comp _ _ _ _)).symm)
    refine congrArg (Hom.comp (up _)) (congr (congrArg arrowTAction (Hom.ext (fun point => ?_))) (Hom.ext (fun point => ?_)))
    · exact congrArg (fun value => (up (F.expanded.obj (domain.2, domain.1))).val.toFun
        ((F.coherence (domain.2, domain.1)).inv.val.toFun
          ((F.total.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
            (morphism.2, morphism.1)).val.toFun value)))
        (congrArg (fun map => map.val.toFun point) (F.coherence (codomain.2, codomain.1)).hom_inv)
    · exact congrArg (fun value => (up (G.total.obj codomain)).val.toFun value)
        (congrArg (fun map => map.val.toFun
          ((G.total.map morphism).val.toFun ((G.coherence domain).hom.val.toFun point)))
          (G.coherence codomain).hom_inv)

theorem powerdomain_totalAction (F : RecursiveOperator P E (expansion.{0, v} borel)) :
    TotalAction (powerdomain F) := by
  intro _ _ _
  exact ⟨_, rfl⟩

theorem arrowT_totalAction (F G : RecursiveOperator P E (expansion.{0, v} borel)) :
    TotalAction (arrowT F G) := by
  intro _ _ _
  exact ⟨_, rfl⟩

/-- §5.2's ambient computation object `H⁻ ⇒ T(V × H⁺)`: the type of a thunk and
of a producer's result. -/
noncomputable def computation
    (V : RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel)) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel) :=
  arrowT (positive 0) (product V (positive 0))

theorem computation_obj
    (V : RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel))
    {object : (PObj × (Fin 1 → Predomain.{0, v} realSource)) ×
      (PObj × (Fin 1 → Predomain.{0, v} realSource))} :
    (computation V).expanded.obj object =
      exponential (object.1.2 0)
        (Predomain.powerdomain (Predomain.product (V.expanded.obj object) (object.2.2 0))) := by
  show exponential ((positive (0 : Fin 1)).expanded.obj (object.2, object.1))
      (Predomain.powerdomain ((product V (positive (0 : Fin 1))).expanded.obj object)) = _
  rw [product_obj, positive_obj, positive_obj]

theorem computation_totalAction
    (V : RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (expansion.{0, v} borel)) :
    TotalAction (computation V) :=
  arrowT_totalAction _ _

end Operator

/-! ### Lazy lists with random tails -/

/-- `D ↦ 1 + A × T D`: a list is empty, or a head with a random tail. -/
noncomputable def lazyList :
    RecursiveOperator (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)) :=
  RecursiveOperator.pi (fun _ => Operator.sigma (fun tag : ULift.{v} Bool => cond tag.down
    (Operator.product (Operator.parameter 0) (Operator.powerdomain (Operator.positive 0)))
    (Operator.constant unit)))

/-- `lazyList` at parameters `(p⁻, p⁺)` and arguments `(negative, positive)` is
`1 + p⁺ × T positive`. -/
theorem lazyList_applied
    (parameter : (Fin 1 → Predomain.{0, v} realSource) × (Fin 1 → Predomain.{0, v} realSource))
    (negative positive : Fin 1 → Predomain.{0, v} realSource) :
    lazyList.applied parameter negative positive = fun _ =>
      Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
        (Predomain.product (parameter.2 0) (Predomain.powerdomain (positive 0))) unit) := by
  funext _
  refine (Operator.sigma_obj _).trans (congrArg Predomain.sigma (funext (fun tag => ?_)))
  obtain ⟨_ | _⟩ := tag
  · exact Operator.constant_obj _
  · show (Operator.product (Operator.parameter (0 : Fin 1))
        (Operator.powerdomain (Operator.positive (0 : Fin 1)))).expanded.obj _ = _
    rw [Operator.product_obj]
    show Predomain.product _ (Predomain.powerdomain ((Operator.positive (0 : Fin 1)).expanded.obj _)) = _
    rw [Operator.parameter_obj, Operator.positive_obj]
    rfl

/-- Lazy lists with random tails exist: a solution of `lazyList`, natural,
locally continuous and minimal, which restricts to total maps. At every parameter
`(p⁻, p⁺)` its total `roll`, composed with the coherence, is a total isomorphism
`1 + p⁺ × T D ≅ D` for `D := solution (p⁻, p⁺)`. -/
theorem lazyList_solution :
    ∃ (solution : MixedVariance (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded
        (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded)
      (roll : ∀ parameter, (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded.Iso
        (lazyList.applied parameter (solution.obj (parameter.2, parameter.1))
          (solution.obj parameter))
        (solution.obj parameter)),
      lazyList.Solution solution roll ∧ lazyList.TotalSolution solution roll ∧
      ∀ parameter : (Fin 1 → Predomain.{0, v} realSource) × (Fin 1 → Predomain.{0, v} realSource),
        Nonempty ((totalCategory realSource).Iso
          (Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
            (Predomain.product (parameter.2 0) (Predomain.powerdomain (solution.obj parameter 0)))
            unit))
          (solution.obj parameter 0)) := by
  haveI : Nonempty Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  obtain ⟨solution, roll, solved, total⟩ := solve_predomain borel (Fin 1) _ lazyList
  refine ⟨solution, roll, solved, total, fun parameter => ?_⟩
  obtain ⟨applied⟩ := total.appliedIso parameter
  rw [lazyList_applied] at applied
  exact ⟨⟨applied.hom 0, applied.inv 0, congrFun applied.inv_hom 0, congrFun applied.hom_inv 0⟩⟩

/-! ### Trees with random children -/

/-- `D ↦ 1 + T D × T D`: a leaf, or a node with two random children. It reads no
parameter. -/
noncomputable def randomTree {PObj : Type x} (P : Expansion.{x, y, z} PObj) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)) :=
  RecursiveOperator.pi (fun _ => Operator.sigma (fun tag : ULift.{v} Bool => cond tag.down
    (Operator.product (Operator.powerdomain (Operator.positive 0))
      (Operator.powerdomain (Operator.positive 0)))
    (Operator.constant unit)))

/-- `randomTree` at any parameter and arguments `(negative, positive)` is
`1 + T positive × T positive`. -/
theorem randomTree_applied {PObj : Type x} (P : Expansion.{x, y, z} PObj)
    (parameter : PObj × PObj) (negative positive : Fin 1 → Predomain.{0, v} realSource) :
    (randomTree P).applied parameter negative positive = fun _ =>
      Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
        (Predomain.product (Predomain.powerdomain (positive 0))
          (Predomain.powerdomain (positive 0))) unit) := by
  funext _
  refine (Operator.sigma_obj _).trans (congrArg Predomain.sigma (funext (fun tag => ?_)))
  obtain ⟨_ | _⟩ := tag
  · exact Operator.constant_obj _
  · show (Operator.product (Operator.powerdomain (Operator.positive (0 : Fin 1)))
        (Operator.powerdomain (Operator.positive (0 : Fin 1)))).expanded.obj _ = _
    rw [Operator.product_obj]
    show Predomain.product (Predomain.powerdomain ((Operator.positive (0 : Fin 1)).expanded.obj _))
      (Predomain.powerdomain ((Operator.positive (0 : Fin 1)).expanded.obj _)) = _
    rw [Operator.positive_obj]
    rfl

/-- Trees with random children exist: a solution of `randomTree`, natural,
locally continuous and minimal, which restricts to total maps. At every parameter
its total `roll`, composed with the coherence, is a total isomorphism
`1 + T D × T D ≅ D` for `D` the solution there. -/
theorem randomTree_solution {PObj : Type x} (P : Expansion.{x, y, z} PObj) :
    ∃ (solution : MixedVariance P.expanded
        (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded)
      (roll : ∀ parameter, (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded.Iso
        ((randomTree P).applied parameter (solution.obj (parameter.2, parameter.1))
          (solution.obj parameter))
        (solution.obj parameter)),
      (randomTree P).Solution solution roll ∧ (randomTree P).TotalSolution solution roll ∧
      ∀ parameter : PObj × PObj,
        Nonempty ((totalCategory realSource).Iso
          (Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
            (Predomain.product (Predomain.powerdomain (solution.obj parameter 0))
              (Predomain.powerdomain (solution.obj parameter 0)))
            unit))
          (solution.obj parameter 0)) := by
  haveI : Nonempty Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  obtain ⟨solution, roll, solved, total⟩ := solve_predomain borel (Fin 1) P (randomTree P)
  refine ⟨solution, roll, solved, total, fun parameter => ?_⟩
  obtain ⟨applied⟩ := total.appliedIso parameter
  rw [randomTree_applied] at applied
  exact ⟨⟨applied.hom 0, applied.inv 0, congrFun applied.inv_hom 0, congrFun applied.hom_inv 0⟩⟩

/-! ### Resumptions -/

/-- `D ↦ A ⇒ T D`: given an input, a random computation of the next state. After
the swap, `parameter 0` reads the negative parameter, so `A` is contravariant. -/
noncomputable def resumption :
    RecursiveOperator (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)) :=
  RecursiveOperator.pi (fun _ => Operator.arrowT (Operator.parameter 0) (Operator.positive 0))

/-- `resumption` at parameters `(p⁻, p⁺)` and arguments `(negative, positive)` is
`p⁻ ⇒ T positive`. -/
theorem resumption_applied
    (parameter : (Fin 1 → Predomain.{0, v} realSource) × (Fin 1 → Predomain.{0, v} realSource))
    (negative positive : Fin 1 → Predomain.{0, v} realSource) :
    resumption.applied parameter negative positive = fun _ =>
      exponential (parameter.1 0) (Predomain.powerdomain (positive 0)) :=
  funext (fun _ => congr (congrArg exponential (Operator.parameter_obj (0 : Fin 1)))
    (congrArg Predomain.powerdomain (Operator.positive_obj (0 : Fin 1))))

/-- Resumptions exist: a solution of `resumption`, natural, locally continuous
and minimal, which restricts to total maps. At every parameter `(p⁻, p⁺)` its
total `roll`, composed with the coherence, is a total isomorphism
`p⁻ ⇒ T D ≅ D` for `D := solution (p⁻, p⁺)`. -/
theorem resumption_solution :
    ∃ (solution : MixedVariance (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded
        (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded)
      (roll : ∀ parameter, (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded.Iso
        (resumption.applied parameter (solution.obj (parameter.2, parameter.1))
          (solution.obj parameter))
        (solution.obj parameter)),
      resumption.Solution solution roll ∧ resumption.TotalSolution solution roll ∧
      ∀ parameter : (Fin 1 → Predomain.{0, v} realSource) × (Fin 1 → Predomain.{0, v} realSource),
        Nonempty ((totalCategory realSource).Iso
          (exponential (parameter.1 0) (Predomain.powerdomain (solution.obj parameter 0)))
          (solution.obj parameter 0)) := by
  haveI : Nonempty Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  obtain ⟨solution, roll, solved, total⟩ := solve_predomain borel (Fin 1) _ resumption
  refine ⟨solution, roll, solved, total, fun parameter => ?_⟩
  obtain ⟨applied⟩ := total.appliedIso parameter
  rw [resumption_applied] at applied
  exact ⟨⟨applied.hom 0, applied.inv 0, congrFun applied.inv_hom 0, congrFun applied.hom_inv 0⟩⟩

/-! ### The reflexive domain -/

/-- `D ↦ D ⇒ T D`, the call-by-value function space of a probabilistic language
on its own values. It reads no parameter. -/
noncomputable def reflexive {PObj : Type x} (P : Expansion.{x, y, z} PObj) :
    RecursiveOperator P (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel))
      (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)) :=
  RecursiveOperator.pi (fun _ => Operator.arrowT (Operator.positive 0) (Operator.positive 0))

/-- `reflexive` at any parameter and arguments `(negative, positive)` is
`negative ⇒ T positive`. -/
theorem reflexive_applied {PObj : Type x} (P : Expansion.{x, y, z} PObj)
    (parameter : PObj × PObj) (negative positive : Fin 1 → Predomain.{0, v} realSource) :
    (reflexive P).applied parameter negative positive = fun _ =>
      exponential (negative 0) (Predomain.powerdomain (positive 0)) :=
  funext (fun _ => congr (congrArg exponential (Operator.positive_obj (0 : Fin 1)))
    (congrArg Predomain.powerdomain (Operator.positive_obj (0 : Fin 1))))

/-- A reflexive predomain exists: a solution of `reflexive`, natural, locally
continuous and minimal, which restricts to total maps. At every parameter `p`,
its total `roll` at `(p, p)`, composed with the coherence, is a total
isomorphism `D ⇒ T D ≅ D` for `D` the solution at `(p, p)`. -/
theorem reflexive_solution {PObj : Type x} (P : Expansion.{x, y, z} PObj) :
    ∃ (solution : MixedVariance P.expanded
        (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded)
      (roll : ∀ parameter, (Expansion.pi (fun _ : Fin 1 => expansion.{0, v} borel)).expanded.Iso
        ((reflexive P).applied parameter (solution.obj (parameter.2, parameter.1))
          (solution.obj parameter))
        (solution.obj parameter)),
      (reflexive P).Solution solution roll ∧ (reflexive P).TotalSolution solution roll ∧
      ∀ parameter : PObj,
        Nonempty ((totalCategory realSource).Iso
          (exponential (solution.obj (parameter, parameter) 0)
            (Predomain.powerdomain (solution.obj (parameter, parameter) 0)))
          (solution.obj (parameter, parameter) 0)) := by
  haveI : Nonempty Carrier := ⟨Probability.Real.Construction.Dedekind.zero⟩
  obtain ⟨solution, roll, solved, total⟩ := solve_predomain borel (Fin 1) P (reflexive P)
  refine ⟨solution, roll, solved, total, fun parameter => ?_⟩
  obtain ⟨applied⟩ := total.appliedIso (parameter, parameter)
  rw [reflexive_applied] at applied
  exact ⟨⟨applied.hom 0, applied.inv 0, congrFun applied.inv_hom 0, congrFun applied.hom_inv 0⟩⟩

end

end Probability.QuasiBorel.Domain.Predomain
