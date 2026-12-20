module

public import Probability.QuasiBorel.Domain.Recursive
public import Probability.QuasiBorel.Domain.List

/-!
# Recursive operators on predomains, by combinators

Recursive operators into one sort of predomains, with partial maps, built from
constants, projections and the type constructors whose action on partial maps is
represented by a morphism into `lift`: products, sums over any index type,
lists, the call-by-value function space `X ⇒ lift Y`, and the pure function
space and the product over any index type for arguments whose actions are
defined everywhere. The actions of `constant`, `arrow` and `pureArrow` are
defined everywhere, and `product`, `sigma`, `pi` and `list` keep that property
when their components have it (`TotalAction`). The arguments may come from any
expansion. Each combinator takes its coherence isomorphism from its arguments,
so it accepts operators whose expanded and total objects differ.

The function space is contravariant in its domain, so `arrow F G` applies `F` to
the swapped input `((p⁺, Pos), (p⁻, N))`: parameters change polarity with the
arguments. On partial maps it acts by `h ↦ kleisli g ∘ kleisli h ∘ f`, which is
everywhere defined. `product`, `sigma`, `list` and the projections pass on the
failure of their arguments' partial maps. Pure function spaces do not admit the
unrestricted partial pre/postcomposition construction. `pureArrow` supplies it
when both component actions factor through `up`. The Lawvere refutation
excludes a retraction of `D ⇒ B` into `D` when `B` has a fixed-point-free
endomorphism (`no_pure_negative_type`).

The lift-only lazy list `D ≅ 1 + A × lift D` is `lazyLift`, solved by
`solve_predomain`. Its negative half is unused, and the isomorphism with the
written type holds at every parameter.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain

universe u v w x y z u' v' w'

variable {Ω : Type u} {source : Probability.Measure.Space Ω}

set_option hygiene false in
set_option quotPrecheck false in
/-- The nullary product, the unit predomain at carrier universe `v`. -/
local notation "unit" =>
  Predomain.pi (fun index : PEmpty.{v + 1} => PEmpty.elim (C := Predomain.{u, v} _) index)

namespace Operator

/-! ### The function-space action -/

section Arrow

variable {X X' X'' Y Y' Y'' : Predomain.{u, v} (Source.ofMeasurable source)}

/-- The call-by-value function-space action on partial maps: precompose with
`before` and postcompose with `after`, both by Kleisli extension. It is
defined everywhere. -/
private noncomputable def arrowAction (before : Hom X' (lift X)) (after : Hom Y (lift Y')) :
    Hom (exponential X (lift Y)) (exponential X' (lift Y')) :=
  curry (Hom.comp (extendMap Y (lift Y') (liftPointed Y'))
    (pair (Hom.constant _ (exponential Y (lift Y')) after)
      (Hom.comp (extendMap X (lift Y) (liftPointed Y))
        (pair (first (exponential X (lift Y)) X')
          (Hom.comp before (second (exponential X (lift Y)) X'))))))

private theorem arrowAction_identity (X : Predomain.{u, v} (Source.ofMeasurable source))
    (Y : Predomain.{u, v} (Source.ofMeasurable source)) :
    arrowAction (up X) (up Y) = Hom.identity (exponential X (lift Y)) :=
  Hom.ext (fun (morphism : Hom X (lift Y)) => Hom.ext (fun point => by
    change kleisli (up Y) (morphism point) = morphism point
    rw [kleisli_up]
    rfl))

private theorem arrowAction_comp (before₁ : Hom X'' (lift X')) (before₂ : Hom X' (lift X))
    (after₁ : Hom Y (lift Y')) (after₂ : Hom Y' (lift Y'')) :
    Hom.comp (arrowAction before₁ after₂) (arrowAction before₂ after₁) =
      arrowAction (Hom.comp (kleisli before₂) before₁) (Hom.comp (kleisli after₂) after₁) :=
  Hom.ext (fun (morphism : Hom X (lift Y)) => Hom.ext (fun point => by
    change kleisli after₂ (kleisli (Hom.comp (kleisli after₁) (Hom.comp (kleisli morphism) before₂))
        (before₁ point)) =
      kleisli (Hom.comp (kleisli after₂) after₁) (kleisli morphism (kleisli before₂ (before₁ point)))
    generalize before₁ point = lifted
    cases lifted with
    | inl => rfl
    | inr value =>
        change kleisli after₂ (kleisli after₁ (kleisli morphism (before₂ value))) =
          kleisli (Hom.comp (kleisli after₂) after₁) (kleisli morphism (before₂ value))
        generalize kleisli morphism (before₂ value) = lifted
        cases lifted <;> rfl))

/-- `arrowAction` is jointly continuous in its two maps: it is the curried
form of one morphism. -/
private theorem arrowAction_continuous :
    ((homOrder X' (lift X)).product (homOrder Y (lift Y'))).Continuous
      (homOrder (exponential X (lift Y)) (exponential X' (lift Y')))
      (fun maps => arrowAction maps.1 maps.2) := by
  let joint : Hom (Predomain.product (exponential X' (lift X)) (exponential Y (lift Y')))
      (exponential (exponential X (lift Y)) (exponential X' (lift Y'))) :=
    curry (curry (Hom.comp (extendMap Y (lift Y') (liftPointed Y'))
      (pair (Hom.comp (second _ _) (Hom.comp (first _ _) (first _ _)))
        (Hom.comp (extendMap X (lift Y) (liftPointed Y))
          (pair (Hom.comp (second _ _) (first _ _))
            (Hom.comp (evaluate X' (lift X))
              (pair (Hom.comp (first _ _) (Hom.comp (first _ _) (first _ _)))
                (second _ _))))))))
  have same : (fun maps : Hom X' (lift X) × Hom Y (lift Y') => arrowAction maps.1 maps.2) =
      fun maps => (joint.val.toFun maps : Hom (exponential X (lift Y)) (exponential X' (lift Y'))) :=
    funext (fun _ => Hom.ext (fun _ => Hom.ext (fun _ => rfl)))
  rw [same]
  exact joint.property

/-- The pure function-space action on total maps: precompose with `before` and
postcompose with `after`. -/
private noncomputable def pureAction (before : Hom X' X) (after : Hom Y Y') :
    Hom (exponential X Y) (exponential X' Y') :=
  curry (Hom.comp after (Hom.comp (evaluate X Y)
    (pair (first (exponential X Y) X') (Hom.comp before (second (exponential X Y) X')))))

private theorem pureAction_identity (X : Predomain.{u, v} (Source.ofMeasurable source))
    (Y : Predomain.{u, v} (Source.ofMeasurable source)) :
    pureAction (Hom.identity X) (Hom.identity Y) = Hom.identity (exponential X Y) :=
  Hom.ext (fun (_ : Hom X Y) => Hom.ext (fun _ => rfl))

private theorem pureAction_comp (before₁ : Hom X'' X') (before₂ : Hom X' X)
    (after₁ : Hom Y Y') (after₂ : Hom Y' Y'') :
    Hom.comp (pureAction before₁ after₂) (pureAction before₂ after₁) =
      pureAction (Hom.comp before₂ before₁) (Hom.comp after₂ after₁) :=
  Hom.ext (fun (_ : Hom X Y) => Hom.ext (fun _ => rfl))

/-- `pureAction` is jointly continuous in its two maps: it is the curried form
of one morphism. -/
private theorem pureAction_continuous :
    ((homOrder X' X).product (homOrder Y Y')).Continuous
      (homOrder (exponential X Y) (exponential X' Y'))
      (fun maps => pureAction maps.1 maps.2) := by
  let joint : Hom (Predomain.product (exponential X' X) (exponential Y Y'))
      (exponential (exponential X Y) (exponential X' Y')) :=
    curry (curry (Hom.comp (evaluate Y Y')
      (pair (Hom.comp (second _ _) (Hom.comp (first _ _) (first _ _)))
        (Hom.comp (evaluate X Y)
          (pair (Hom.comp (second _ _) (first _ _))
            (Hom.comp (evaluate X' X)
              (pair (Hom.comp (first _ _) (Hom.comp (first _ _) (first _ _)))
                (second _ _))))))))
  have same : (fun maps : Hom X' X × Hom Y Y' => pureAction maps.1 maps.2) =
      fun maps => (joint.val.toFun maps : Hom (exponential X Y) (exponential X' Y')) :=
    funext (fun _ => Hom.ext (fun _ => Hom.ext (fun _ => rfl)))
  rw [same]
  exact joint.property

end Arrow

/-! ### The combinators -/

variable {PObj : Type x} {P : Expansion.{x, y, z} PObj} {Obj : Type u'}
  {E : Expansion.{u', v', w'} Obj}

/-- The constant operator at `A`, acting by identities. -/
noncomputable def constant (A : Predomain.{u, v} (Source.ofMeasurable source)) :
    RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun _ => A
      map := fun _ => Hom.identity A
      map_identity := fun _ => rfl
      map_comp := fun _ _ => (Hom.identity_left _).symm }
  expanded :=
    { obj := fun _ => A
      map := fun _ => up A
      map_identity := fun _ => rfl
      map_comp := fun _ _ => (kleisli_comp_up (up A)).symm }
  locallyContinuous := fun _ _ => CPO.Continuous.constant _ _ _
  coherence := fun _ =>
    { hom := Hom.identity A
      inv := Hom.identity A
      inv_hom := Hom.identity_left _
      hom_inv := Hom.identity_left _ }
  coherence_natural := fun _ => Hom.ext (fun _ => rfl)

/-- The projection to the positive argument at the sort `index`. -/
noncomputable def positive {I : Type w} (index : I) :
    RecursiveOperator P (Expansion.pi (fun _ : I => expansion.{u, v} source))
      (expansion.{u, v} source) where
  total :=
    { obj := fun object => object.2.2 index
      map := fun morphism => morphism.2.2 index
      map_identity := fun _ => rfl
      map_comp := fun _ _ => rfl }
  expanded :=
    { obj := fun object => object.2.2 index
      map := fun morphism => morphism.2.2 index
      map_identity := fun _ => rfl
      map_comp := fun _ _ => rfl }
  locallyContinuous := fun _ _ => ⟨fun below => below.2.2 index, fun _ _ => rfl⟩
  coherence := fun object =>
    { hom := Hom.identity (object.2.2 index)
      inv := Hom.identity (object.2.2 index)
      inv_hom := Hom.identity_left _
      hom_inv := Hom.identity_left _ }
  coherence_natural := fun _ => Hom.ext (fun _ => rfl)

/-- The projection to the positive parameter at the sort `index`. After the
swap of `arrow`'s domain it reads the negative parameter. -/
noncomputable def parameter {J : Type w} (index : J) :
    RecursiveOperator (Expansion.pi (fun _ : J => expansion.{u, v} source)) E
      (expansion.{u, v} source) where
  total :=
    { obj := fun object => object.2.1 index
      map := fun morphism => morphism.2.1 index
      map_identity := fun _ => rfl
      map_comp := fun _ _ => rfl }
  expanded :=
    { obj := fun object => object.2.1 index
      map := fun morphism => morphism.2.1 index
      map_identity := fun _ => rfl
      map_comp := fun _ _ => rfl }
  locallyContinuous := fun _ _ => ⟨fun below => below.2.1 index, fun _ _ => rfl⟩
  coherence := fun object =>
    { hom := Hom.identity (object.2.1 index)
      inv := Hom.identity (object.2.1 index)
      inv_hom := Hom.identity_left _
      hom_inv := Hom.identity_left _ }
  coherence_natural := fun _ => Hom.ext (fun _ => rfl)

/-- The product `F × G`. A partial map acts by `liftPair` of the two partial
actions, defined where both are; the coherence is the product of the
arguments'. -/
noncomputable def product (F G : RecursiveOperator P E (expansion.{u, v} source)) :
    RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun object => Predomain.product (F.total.obj object) (G.total.obj object)
      map := fun morphism => pair (Hom.comp (F.total.map morphism) (first _ _))
        (Hom.comp (G.total.map morphism) (second _ _))
      map_identity := fun object => Hom.ext (fun point => Prod.ext
        (congrArg (fun morphism => morphism.val.toFun point.1) (F.total.map_identity object))
        (congrArg (fun morphism => morphism.val.toFun point.2) (G.total.map_identity object)))
      map_comp := fun after before => Hom.ext (fun point => Prod.ext
        (congrArg (fun morphism => morphism.val.toFun point.1) (F.total.map_comp after before))
        (congrArg (fun morphism => morphism.val.toFun point.2) (G.total.map_comp after before))) }
  expanded :=
    { obj := fun object => Predomain.product (F.expanded.obj object) (G.expanded.obj object)
      map := fun morphism => Hom.comp (liftPair _ _)
        (pair (Hom.comp (F.expanded.map morphism) (first _ _))
          (Hom.comp (G.expanded.map morphism) (second _ _)))
      map_identity := fun object => by
        rw [F.expanded.map_identity, G.expanded.map_identity]
        exact Hom.ext (fun point => liftPair_up _ _ point.1 point.2)
      map_comp := fun after before => Hom.ext (fun point => by
        change liftPair _ _
            ((F.expanded.map ((P.product E).mixed.expanded.comp after before)).val.toFun point.1,
              (G.expanded.map ((P.product E).mixed.expanded.comp after before)).val.toFun point.2) =
          kleisli _ (liftPair _ _ ((F.expanded.map before).val.toFun point.1,
            (G.expanded.map before).val.toFun point.2))
        rw [F.expanded.map_comp, G.expanded.map_comp]
        exact congrArg (fun map => map.val.toFun ((F.expanded.map before).val.toFun point.1,
            (G.expanded.map before).val.toFun point.2))
          (liftPair_kleisli (F.expanded.map after) (G.expanded.map after))) }
  locallyContinuous := fun domain codomain =>
    { monotone := fun below point => (liftPair _ _).property.monotone
        ⟨(F.locallyContinuous domain codomain).monotone below point.1,
          (G.locallyContinuous domain codomain).monotone below point.2⟩
      preserves := fun chain increasing => Hom.ext (fun point => by
        change liftPair _ _
            ((F.expanded.map (((P.product E).mixed.expanded.order domain codomain).sup chain
              increasing)).val.toFun point.1,
            (G.expanded.map (((P.product E).mixed.expanded.order domain codomain).sup chain
              increasing)).val.toFun point.2) = _
        rw [(F.locallyContinuous domain codomain).preserves chain increasing,
          (G.locallyContinuous domain codomain).preserves chain increasing]
        exact (liftPair _ _).property.preserves
          (fun stage => ((F.expanded.map (chain stage)).val.toFun point.1,
            (G.expanded.map (chain stage)).val.toFun point.2))
          (fun first second below =>
            ⟨(F.locallyContinuous domain codomain).monotone (increasing first second below) point.1,
              (G.locallyContinuous domain codomain).monotone (increasing first second below)
                point.2⟩)) }
  coherence := fun object =>
    { hom := pair (Hom.comp (F.coherence object).hom (first _ _))
        (Hom.comp (G.coherence object).hom (second _ _))
      inv := pair (Hom.comp (F.coherence object).inv (first _ _))
        (Hom.comp (G.coherence object).inv (second _ _))
      inv_hom := Hom.ext (fun point => Prod.ext
        (congrArg (fun map => map.val.toFun point.1) (F.coherence object).inv_hom)
        (congrArg (fun map => map.val.toFun point.2) (G.coherence object).inv_hom))
      hom_inv := Hom.ext (fun point => Prod.ext
        (congrArg (fun map => map.val.toFun point.1) (F.coherence object).hom_inv)
        (congrArg (fun map => map.val.toFun point.2) (G.coherence object).hom_inv)) }
  coherence_natural := fun {domain codomain} morphism => Hom.ext (fun point => by
    have left : (F.expanded.map ((P.product E).mixed.embed morphism)).val.toFun point.1 =
        up _ ((F.coherence codomain).inv.val.toFun
          ((F.total.map morphism).val.toFun ((F.coherence domain).hom.val.toFun point.1))) :=
      congrArg (fun map => map.val.toFun point.1) (F.map_embed morphism)
    have right : (G.expanded.map ((P.product E).mixed.embed morphism)).val.toFun point.2 =
        up _ ((G.coherence codomain).inv.val.toFun
          ((G.total.map morphism).val.toFun ((G.coherence domain).hom.val.toFun point.2))) :=
      congrArg (fun map => map.val.toFun point.2) (G.map_embed morphism)
    change kleisli (Hom.comp (up _) (pair (Hom.comp (F.coherence codomain).hom (first _ _))
        (Hom.comp (G.coherence codomain).hom (second _ _))))
      (liftPair _ _ ((F.expanded.map ((P.product E).mixed.embed morphism)).val.toFun point.1,
        (G.expanded.map ((P.product E).mixed.embed morphism)).val.toFun point.2)) = _
    refine (congrArg (fun value => kleisli (Hom.comp (up _)
        (pair (Hom.comp (F.coherence codomain).hom (first _ _))
          (Hom.comp (G.coherence codomain).hom (second _ _)))) (liftPair _ _ value))
      (congr (congrArg Prod.mk left) right)).trans ?_
    refine (congrArg (kleisli _) (liftPair_up _ _ _ _)).trans ?_
    exact congrArg (up _) (Prod.ext
      (congrArg (fun map => map.val.toFun
        ((F.total.map morphism).val.toFun ((F.coherence domain).hom.val.toFun point.1)))
        (F.coherence codomain).hom_inv)
      (congrArg (fun map => map.val.toFun
        ((G.total.map morphism).val.toFun ((G.coherence domain).hom.val.toFun point.2)))
        (G.coherence codomain).hom_inv)))

/-- The sum `Σ k, F k` over any index type at the carrier universe. A partial
map acts on each summand and keeps its tag; the coherence is the sum of the
arguments'. -/
noncomputable def sigma {ι : Type v} (F : ι → RecursiveOperator P E (expansion.{u, v} source)) :
    RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun object => Predomain.sigma (fun index => (F index).total.obj object)
      map := fun morphism => sigmaMap (fun index => (F index).total.map morphism)
      map_identity := fun object => Hom.ext (fun point => congrArg (Sigma.mk point.1)
        (congrArg (fun map => map.val.toFun point.2) ((F point.1).total.map_identity object)))
      map_comp := fun after before => Hom.ext (fun point => congrArg (Sigma.mk point.1)
        (congrArg (fun map => map.val.toFun point.2) ((F point.1).total.map_comp after before))) }
  expanded :=
    { obj := fun object => Predomain.sigma (fun index => (F index).expanded.obj object)
      map := fun {_ target} morphism => sigmaCopair (fun index =>
        Hom.comp (liftMap (sigmaMk (fun index => (F index).expanded.obj target) index))
          ((F index).expanded.map morphism))
      map_identity := fun object => Hom.ext (fun point => by
        obtain ⟨index, value⟩ := point
        change liftMap (sigmaMk (fun index => (F index).expanded.obj object) index)
          (((F index).expanded.map ((P.product E).mixed.expanded.identity object)).val.toFun
            value) = _
        rw [(F index).expanded.map_identity]
        rfl)
      map_comp := fun {_ second third} after before => Hom.ext (fun point => by
        obtain ⟨index, value⟩ := point
        change liftMap (sigmaMk (fun index => (F index).expanded.obj third) index)
            (((F index).expanded.map ((P.product E).mixed.expanded.comp after before)).val.toFun
              value) =
          kleisli _ (liftMap (sigmaMk (fun index => (F index).expanded.obj second) index)
            (((F index).expanded.map before).val.toFun value))
        rw [(F index).expanded.map_comp]
        change liftMap _ (kleisli ((F index).expanded.map after)
          (((F index).expanded.map before).val.toFun value)) = _
        generalize ((F index).expanded.map before).val.toFun value = lifted
        cases lifted <;> rfl) }
  locallyContinuous := fun domain codomain =>
    { monotone := fun below point =>
        (liftMap (sigmaMk (fun index => (F index).expanded.obj codomain) point.1)).property.monotone
          (((F point.1).locallyContinuous domain codomain).monotone below point.2)
      preserves := fun chain increasing => Hom.ext (fun point => by
        obtain ⟨index, value⟩ := point
        change liftMap (sigmaMk (fun index => (F index).expanded.obj codomain) index)
          (((F index).expanded.map (((P.product E).mixed.expanded.order domain codomain).sup chain
            increasing)).val.toFun value) = _
        rw [((F index).locallyContinuous domain codomain).preserves chain increasing]
        exact (liftMap (sigmaMk (fun index => (F index).expanded.obj codomain) index)).property.preserves
          (fun stage => ((F index).expanded.map (chain stage)).val.toFun value)
          (fun first second below => ((F index).locallyContinuous domain codomain).monotone
            (increasing first second below) value)) }
  coherence := fun object =>
    { hom := sigmaMap (fun index => ((F index).coherence object).hom)
      inv := sigmaMap (fun index => ((F index).coherence object).inv)
      inv_hom := Hom.ext (fun point => congrArg (Sigma.mk point.1)
        (congrArg (fun map => map.val.toFun point.2) ((F point.1).coherence object).inv_hom))
      hom_inv := Hom.ext (fun point => congrArg (Sigma.mk point.1)
        (congrArg (fun map => map.val.toFun point.2) ((F point.1).coherence object).hom_inv)) }
  coherence_natural := fun {domain codomain} morphism => Hom.ext (fun point => by
    obtain ⟨index, value⟩ := point
    have mapped : ((F index).expanded.map ((P.product E).mixed.embed morphism)).val.toFun value =
        up _ (((F index).coherence codomain).inv.val.toFun
          (((F index).total.map morphism).val.toFun
            (((F index).coherence domain).hom.val.toFun value))) :=
      congrArg (fun map => map.val.toFun value) ((F index).map_embed morphism)
    change kleisli (Hom.comp (up _) (sigmaMap (fun index => ((F index).coherence codomain).hom)))
      (liftMap (sigmaMk (fun index => (F index).expanded.obj codomain) index)
        (((F index).expanded.map ((P.product E).mixed.embed morphism)).val.toFun value)) = _
    refine (congrArg (fun value => kleisli (Hom.comp (up _)
        (sigmaMap (fun index => ((F index).coherence codomain).hom)))
      (liftMap (sigmaMk (fun index => (F index).expanded.obj codomain) index) value)) mapped).trans ?_
    exact congrArg
      (fun value => (up (Predomain.sigma (fun index => (F index).total.obj codomain))).val.toFun
        ⟨index, value⟩)
      (congrArg (fun map => map.val.toFun (((F index).total.map morphism).val.toFun
        (((F index).coherence domain).hom.val.toFun value))) ((F index).coherence codomain).hom_inv))

/-- The call-by-value function space `F ⇒ lift G`, with `F` applied to the
swapped input. Partial maps act by `h ↦ kleisli g ∘ kleisli h ∘ f`, defined
everywhere; the coherence precomposes with the inverse of `F`'s and postcomposes
with `G`'s. -/
noncomputable def arrow (F G : RecursiveOperator P E (expansion.{u, v} source)) :
    RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun object =>
        exponential (F.total.obj (object.2, object.1)) (lift (G.total.obj object))
      map := fun {domain codomain} morphism => arrowAction
        (Hom.comp (up _) (F.total.map (source := (codomain.2, codomain.1))
          (target := (domain.2, domain.1)) (morphism.2, morphism.1)))
        (Hom.comp (up _) (G.total.map morphism))
      map_identity := fun object =>
        (congr (congrArg (fun before after => arrowAction (Hom.comp (up _) before) (Hom.comp (up _) after)) (F.total.map_identity (object.2, object.1))) (G.total.map_identity object)).trans
          (arrowAction_identity (F.total.obj (object.2, object.1)) (G.total.obj object))
      map_comp := fun {first second third} after before =>
        (congr (congrArg (fun before after => arrowAction (Hom.comp (up _) before) (Hom.comp (up _) after)) (F.total.map_comp (first := (third.2, third.1)) (second := (second.2, second.1))
            (third := (first.2, first.1)) (before.2, before.1) (after.2, after.1))) (G.total.map_comp after before)).trans
          ((congr (congrArg arrowAction ((expansion source).embed_comp _ _)) ((expansion source).embed_comp _ _)).trans (arrowAction_comp _ _ _ _).symm) }
  expanded :=
    { obj := fun object =>
        exponential (F.expanded.obj (object.2, object.1)) (lift (G.expanded.obj object))
      map := fun {domain codomain} morphism => Hom.comp (up _) (arrowAction
        (F.expanded.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
          (morphism.2, morphism.1))
        (G.expanded.map morphism))
      map_identity := fun object =>
        (congr (congrArg (fun before after => Hom.comp (up _) (arrowAction before after)) (F.expanded.map_identity (object.2, object.1))) (G.expanded.map_identity object)).trans
          ((congrArg (Hom.comp (up _))
            (arrowAction_identity (F.expanded.obj (object.2, object.1)) (G.expanded.obj object))).trans
            (Hom.identity_right _))
      map_comp := fun {first second third} after before =>
        (congr (congrArg (fun before after => Hom.comp (up _) (arrowAction before after)) (F.expanded.map_comp (first := (third.2, third.1)) (second := (second.2, second.1))
            (third := (first.2, first.1)) (before.2, before.1) (after.2, after.1))) (G.expanded.map_comp after before)).trans
          ((congrArg (Hom.comp (up _)) (arrowAction_comp _ _ _ _).symm).trans
            (Hom.ext (fun _ => rfl))) }
  locallyContinuous := fun domain codomain => by
    have swapped : ((P.product E).mixed.expanded.order domain codomain).Continuous
        ((P.product E).mixed.expanded.order (codomain.2, codomain.1) (domain.2, domain.1))
        (fun morphism => ((morphism.2, morphism.1) :
          (P.product E).mixed.expanded.Hom (codomain.2, codomain.1) (domain.2, domain.1))) :=
      ⟨fun below => ⟨below.2, below.1⟩, fun _ _ => rfl⟩
    have maps := ((F.locallyContinuous (codomain.2, codomain.1) (domain.2, domain.1)).comp
      swapped).pair (G.locallyContinuous domain codomain)
    have acted := (arrowAction_continuous (X := F.expanded.obj (domain.2, domain.1))
      (X' := F.expanded.obj (codomain.2, codomain.1)) (Y := G.expanded.obj domain)
      (Y' := G.expanded.obj codomain)).comp maps
    exact ((totalCategory (Source.ofMeasurable source)).comp_continuous_right (up _)).comp acted
  coherence := fun object =>
    { hom := arrowAction (Hom.comp (up _) (F.coherence (object.2, object.1)).inv)
        (Hom.comp (up _) (G.coherence object).hom)
      inv := arrowAction (Hom.comp (up _) (F.coherence (object.2, object.1)).hom)
        (Hom.comp (up _) (G.coherence object).inv)
      inv_hom := (arrowAction_comp _ _ _ _).trans ((congr (congrArg arrowAction (((expansion source).embed_comp _ _).symm.trans
          ((congrArg (expansion source).embed (F.coherence (object.2, object.1)).inv_hom).trans
            ((expansion source).embed_identity _)))) (((expansion source).embed_comp _ _).symm.trans
          ((congrArg (expansion source).embed (G.coherence object).inv_hom).trans
            ((expansion source).embed_identity _)))).trans (arrowAction_identity _ _))
      hom_inv := (arrowAction_comp _ _ _ _).trans ((congr (congrArg arrowAction (((expansion source).embed_comp _ _).symm.trans
          ((congrArg (expansion source).embed (F.coherence (object.2, object.1)).hom_inv).trans
            ((expansion source).embed_identity _)))) (((expansion source).embed_comp _ _).symm.trans
          ((congrArg (expansion source).embed (G.coherence object).hom_inv).trans
            ((expansion source).embed_identity _)))).trans (arrowAction_identity _ _)) }
  coherence_natural := fun {domain codomain} morphism => by
    refine (congr (congrArg (fun before after => Hom.comp (up _) (Hom.comp
        (arrowAction (Hom.comp (up _) (F.coherence (codomain.2, codomain.1)).inv)
          (Hom.comp (up _) (G.coherence codomain).hom))
        (arrowAction before after))) (F.map_embed (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
        (morphism.2, morphism.1))) (G.map_embed morphism)).trans ?_
    show _ = Hom.comp (up _) (Hom.comp
      (arrowAction (Hom.comp (up _) (F.total.map (source := (codomain.2, codomain.1))
          (target := (domain.2, domain.1)) (morphism.2, morphism.1)))
        (Hom.comp (up _) (G.total.map morphism)))
      (arrowAction (Hom.comp (up _) (F.coherence (domain.2, domain.1)).inv)
        (Hom.comp (up _) (G.coherence domain).hom)))
    refine (congrArg (Hom.comp (up _)) (arrowAction_comp _ _ _ _)).trans
      (Eq.trans ?_ (congrArg (Hom.comp (up _)) (arrowAction_comp _ _ _ _)).symm)
    refine congrArg (Hom.comp (up _)) (congr (congrArg arrowAction (Hom.ext (fun point => ?_))) (Hom.ext (fun point => ?_)))
    · exact congrArg (fun value => (up (F.expanded.obj (domain.2, domain.1))).val.toFun
        ((F.coherence (domain.2, domain.1)).inv.val.toFun
          ((F.total.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
            (morphism.2, morphism.1)).val.toFun value)))
        (congrArg (fun map => map.val.toFun point) (F.coherence (codomain.2, codomain.1)).hom_inv)
    · exact congrArg (fun value => (up (G.total.obj codomain)).val.toFun value)
        (congrArg (fun map => map.val.toFun
          ((G.total.map morphism).val.toFun ((G.coherence domain).hom.val.toFun point)))
          (G.coherence codomain).hom_inv)

/-! ### Operators whose action is defined everywhere -/

/-- `F`'s action on every partial map is defined everywhere: it factors through
`up` as an actual map. It is a sufficient uniform contract for `pureArrow` and
`pi`, not a necessary condition for every function space or product. -/
@[expose] def TotalAction (F : RecursiveOperator P E (expansion.{u, v} source)) : Prop :=
  ∀ {domain codomain : (PObj × Obj) × (PObj × Obj)}
    (morphism : (P.product E).mixed.expanded.Hom domain codomain),
    ∃ action : Hom (F.expanded.obj domain) (F.expanded.obj codomain),
      F.expanded.map morphism = Hom.comp (up _) action

/-- The factor through `up` of an action defined everywhere. -/
private noncomputable def actionFactor (F : RecursiveOperator P E (expansion.{u, v} source))
    (total : TotalAction F) {domain codomain : (PObj × Obj) × (PObj × Obj)}
    (morphism : (P.product E).mixed.expanded.Hom domain codomain) :
    Hom (F.expanded.obj domain) (F.expanded.obj codomain) :=
  Classical.choose (total morphism)

private theorem actionFactor_spec (F : RecursiveOperator P E (expansion.{u, v} source))
    (total : TotalAction F) {domain codomain : (PObj × Obj) × (PObj × Obj)}
    (morphism : (P.product E).mixed.expanded.Hom domain codomain) :
    F.expanded.map morphism = Hom.comp (up _) (actionFactor F total morphism) :=
  Classical.choose_spec (total morphism)

private theorem actionFactor_identity (F : RecursiveOperator P E (expansion.{u, v} source))
    (total : TotalAction F) (object : (PObj × Obj) × (PObj × Obj)) :
    actionFactor F total ((P.product E).mixed.expanded.identity object) = Hom.identity _ :=
  Hom.ext (fun point => Sum.inr.inj (congrArg (fun map : Hom _ (lift _) => map.val.toFun point)
    ((actionFactor_spec F total _).symm.trans
      ((F.expanded.map_identity object).trans (Hom.identity_right (up _)).symm))))

private theorem actionFactor_comp (F : RecursiveOperator P E (expansion.{u, v} source))
    (total : TotalAction F) {first second third : (PObj × Obj) × (PObj × Obj)}
    (after : (P.product E).mixed.expanded.Hom second third)
    (before : (P.product E).mixed.expanded.Hom first second) :
    actionFactor F total ((P.product E).mixed.expanded.comp after before) =
      Hom.comp (actionFactor F total after) (actionFactor F total before) := by
  have lifted : Hom.comp (up _) (actionFactor F total ((P.product E).mixed.expanded.comp after before)) =
      Hom.comp (up _) (Hom.comp (actionFactor F total after) (actionFactor F total before)) := by
    rw [← actionFactor_spec, F.expanded.map_comp, actionFactor_spec F total after,
      actionFactor_spec F total before]
    exact Hom.ext (fun _ => rfl)
  exact Hom.ext (fun point => Sum.inr.inj (congrArg (fun map : Hom _ (lift _) => map.val.toFun point) lifted))

private theorem actionFactor_embed (F : RecursiveOperator P E (expansion.{u, v} source))
    (total : TotalAction F) {domain codomain : (PObj × Obj) × (PObj × Obj)}
    (morphism : (P.product E).mixed.total.Hom domain codomain) :
    actionFactor F total ((P.product E).mixed.embed morphism) =
      Hom.comp (F.coherence codomain).inv (Hom.comp (F.total.map morphism) (F.coherence domain).hom) :=
  Hom.ext (fun point => Sum.inr.inj (congrArg (fun map : Hom _ (lift _) => map.val.toFun point)
    ((actionFactor_spec F total _).symm.trans (F.map_embed morphism))))

/-- The factor is continuous in the morphism: `up` reflects the order and
preserves suprema. -/
private theorem actionFactor_continuous (F : RecursiveOperator P E (expansion.{u, v} source))
    (total : TotalAction F) (domain codomain : (PObj × Obj) × (PObj × Obj)) :
    ((P.product E).mixed.expanded.order domain codomain).Continuous
      (homOrder (F.expanded.obj domain) (F.expanded.obj codomain))
      (fun morphism => actionFactor F total morphism) where
  monotone := fun {left right} below point => by
    have lifted := (F.locallyContinuous domain codomain).monotone below point
    rw [actionFactor_spec F total left, actionFactor_spec F total right] at lifted
    exact lifted
  preserves := fun chain increasing => by
    have lifted : ∀ stage, F.expanded.map (chain stage) =
        Hom.comp (up _) (actionFactor F total (chain stage)) :=
      fun stage => actionFactor_spec F total (chain stage)
    have upChain : (homOrder (F.expanded.obj domain) (lift (F.expanded.obj codomain))).Chain
        (fun stage => Hom.comp (up _) (actionFactor F total (chain stage))) := by
      intro first second below
      show (homOrder _ _).le (Hom.comp (up _) (actionFactor F total (chain first)))
        (Hom.comp (up _) (actionFactor F total (chain second)))
      rw [← lifted first, ← lifted second]
      exact (F.locallyContinuous domain codomain).monotone (increasing first second below)
    have factorChain : (homOrder (F.expanded.obj domain) (F.expanded.obj codomain)).Chain
        (fun stage => actionFactor F total (chain stage)) := by
      intro first second below point
      have below' := (F.locallyContinuous domain codomain).monotone (increasing first second below) point
      rw [lifted first, lifted second] at below'
      exact below'
    have same : Hom.comp (up _)
        (actionFactor F total (((P.product E).mixed.expanded.order domain codomain).sup chain increasing)) =
        Hom.comp (up _) ((homOrder (F.expanded.obj domain) (F.expanded.obj codomain)).sup
          (fun stage => actionFactor F total (chain stage)) factorChain) := by
      rw [← actionFactor_spec, (F.locallyContinuous domain codomain).preserves chain increasing]
      exact (CPO.sup_congr _ _ upChain (funext lifted)).trans
        (((totalCategory (Source.ofMeasurable source)).comp_continuous_right (up _)).preserves _ _).symm
    exact Hom.ext (fun point => Sum.inr.inj (congrArg (fun map : Hom _ (lift _) => map.val.toFun point) same))

/-- The pure function space `F ⇒ G`, with `F` applied to the swapped input.
Partial maps act by `h ↦ g ∘ h ∘ f`, for the factors through `up` of `G`'s
action and of `F`'s action on the reversed morphism. The two `TotalAction`
premises are sufficient uniform contracts, not necessary conditions: `1 ⇒ G`,
for one, can act partially. The coherence precomposes with the inverse of `F`'s
and postcomposes with `G`'s. -/
noncomputable def pureArrow (F G : RecursiveOperator P E (expansion.{u, v} source))
    (totalF : TotalAction F) (totalG : TotalAction G) :
    RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun object => exponential (F.total.obj (object.2, object.1)) (G.total.obj object)
      map := fun {domain codomain} morphism => pureAction
        (F.total.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
          (morphism.2, morphism.1))
        (G.total.map morphism)
      map_identity := fun object =>
        (congr (congrArg pureAction (F.total.map_identity (object.2, object.1)))
          (G.total.map_identity object)).trans
          (pureAction_identity (F.total.obj (object.2, object.1)) (G.total.obj object))
      map_comp := fun {first second third} after before =>
        (congr (congrArg pureAction (F.total.map_comp (first := (third.2, third.1))
            (second := (second.2, second.1)) (third := (first.2, first.1)) (before.2, before.1)
            (after.2, after.1))) (G.total.map_comp after before)).trans (pureAction_comp _ _ _ _).symm }
  expanded :=
    { obj := fun object => exponential (F.expanded.obj (object.2, object.1)) (G.expanded.obj object)
      map := fun {domain codomain} morphism => Hom.comp (up _) (pureAction
        (actionFactor F totalF (domain := (codomain.2, codomain.1)) (codomain := (domain.2, domain.1))
          (morphism.2, morphism.1))
        (actionFactor G totalG morphism))
      map_identity := fun object =>
        (congr (congrArg (fun before after => Hom.comp (up _) (pureAction before after))
          (actionFactor_identity F totalF (object.2, object.1))) (actionFactor_identity G totalG object)).trans
          ((congrArg (Hom.comp (up _))
            (pureAction_identity (F.expanded.obj (object.2, object.1)) (G.expanded.obj object))).trans
            (Hom.identity_right _))
      map_comp := fun {first second third} after before =>
        (congr (congrArg (fun before after => Hom.comp (up _) (pureAction before after))
          (actionFactor_comp F totalF (first := (third.2, third.1)) (second := (second.2, second.1))
            (third := (first.2, first.1)) (before.2, before.1) (after.2, after.1)))
          (actionFactor_comp G totalG after before)).trans
          ((congrArg (Hom.comp (up _)) (pureAction_comp _ _ _ _).symm).trans (Hom.ext (fun _ => rfl))) }
  locallyContinuous := fun domain codomain => by
    have swapped : ((P.product E).mixed.expanded.order domain codomain).Continuous
        ((P.product E).mixed.expanded.order (codomain.2, codomain.1) (domain.2, domain.1))
        (fun morphism => ((morphism.2, morphism.1) :
          (P.product E).mixed.expanded.Hom (codomain.2, codomain.1) (domain.2, domain.1))) :=
      ⟨fun below => ⟨below.2, below.1⟩, fun _ _ => rfl⟩
    have maps := ((actionFactor_continuous F totalF (codomain.2, codomain.1) (domain.2, domain.1)).comp
      swapped).pair (actionFactor_continuous G totalG domain codomain)
    have acted := (pureAction_continuous (X := F.expanded.obj (domain.2, domain.1))
      (X' := F.expanded.obj (codomain.2, codomain.1)) (Y := G.expanded.obj domain)
      (Y' := G.expanded.obj codomain)).comp maps
    exact ((totalCategory (Source.ofMeasurable source)).comp_continuous_right (up _)).comp acted
  coherence := fun object =>
    { hom := pureAction (F.coherence (object.2, object.1)).inv (G.coherence object).hom
      inv := pureAction (F.coherence (object.2, object.1)).hom (G.coherence object).inv
      inv_hom := (pureAction_comp _ _ _ _).trans
        ((congr (congrArg pureAction (F.coherence (object.2, object.1)).inv_hom)
          (G.coherence object).inv_hom).trans (pureAction_identity _ _))
      hom_inv := (pureAction_comp _ _ _ _).trans
        ((congr (congrArg pureAction (F.coherence (object.2, object.1)).hom_inv)
          (G.coherence object).hom_inv).trans (pureAction_identity _ _)) }
  coherence_natural := fun {domain codomain} morphism => Hom.ext (fun function => by
    apply congrArg Sum.inr
    apply Hom.ext
    intro point
    change (G.coherence codomain).hom.val.toFun
        ((actionFactor G totalG ((P.product E).mixed.embed morphism)).val.toFun
          (function.val.toFun
            ((actionFactor F totalF ((P.product E).mixed.embed (source := (codomain.2, codomain.1))
              (target := (domain.2, domain.1)) (morphism.2, morphism.1))).val.toFun
              ((F.coherence (codomain.2, codomain.1)).inv.val.toFun point)))) =
      (G.total.map morphism).val.toFun ((G.coherence domain).hom.val.toFun (function.val.toFun
        ((F.coherence (domain.2, domain.1)).inv.val.toFun
          ((F.total.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
            (morphism.2, morphism.1)).val.toFun point))))
    rw [actionFactor_embed G totalG morphism, actionFactor_embed F totalF (domain := (codomain.2, codomain.1))
      (codomain := (domain.2, domain.1)) (morphism.2, morphism.1)]
    have returned : ∀ value, (F.coherence (codomain.2, codomain.1)).hom.val.toFun
        ((F.coherence (codomain.2, codomain.1)).inv.val.toFun value) = value :=
      fun value => congrArg (fun map => map.val.toFun value) (F.coherence (codomain.2, codomain.1)).hom_inv
    have kept : ∀ value, (G.coherence codomain).hom.val.toFun
        ((G.coherence codomain).inv.val.toFun value) = value :=
      fun value => congrArg (fun map => map.val.toFun value) (G.coherence codomain).hom_inv
    change (G.coherence codomain).hom.val.toFun ((G.coherence codomain).inv.val.toFun
        ((G.total.map morphism).val.toFun ((G.coherence domain).hom.val.toFun (function.val.toFun
          ((F.coherence (domain.2, domain.1)).inv.val.toFun
            ((F.total.map (source := (codomain.2, codomain.1)) (target := (domain.2, domain.1))
              (morphism.2, morphism.1)).val.toFun ((F.coherence (codomain.2, codomain.1)).hom.val.toFun
                ((F.coherence (codomain.2, codomain.1)).inv.val.toFun point)))))))) = _
    rw [returned, kept])

/-- The product of one predomain per index, over any index type, of operators
whose actions are defined everywhere, acting coordinatewise. Unlike
`RecursiveOperator.pi`, which assembles a family-valued operator from its
sorts, it returns one product. -/
noncomputable def pi {ι : Type v} (F : ι → RecursiveOperator P E (expansion.{u, v} source))
    (total : ∀ index, TotalAction (F index)) : RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun object => Predomain.pi (fun index => (F index).total.obj object)
      map := fun morphism => tuple (fun index => Hom.comp ((F index).total.map morphism) (project _ index))
      map_identity := fun object => Hom.ext (fun point => funext (fun index =>
        congrArg (fun map => map.val.toFun (point index)) ((F index).total.map_identity object)))
      map_comp := fun after before => Hom.ext (fun point => funext (fun index =>
        congrArg (fun map => map.val.toFun (point index)) ((F index).total.map_comp after before))) }
  expanded :=
    { obj := fun object => Predomain.pi (fun index => (F index).expanded.obj object)
      map := fun morphism => Hom.comp (up _)
        (tuple (fun index => Hom.comp (actionFactor (F index) (total index) morphism) (project _ index)))
      map_identity := fun object => by
        simp only [actionFactor_identity]
        exact Hom.ext (fun _ => rfl)
      map_comp := fun after before => by
        simp only [actionFactor_comp]
        exact Hom.ext (fun _ => rfl) }
  locallyContinuous := fun domain codomain => by
    have tupled : ((P.product E).mixed.expanded.order domain codomain).Continuous
        (homOrder (Predomain.pi (fun index => (F index).expanded.obj domain))
          (Predomain.pi (fun index => (F index).expanded.obj codomain)))
        (fun morphism => tuple (fun index =>
          Hom.comp (actionFactor (F index) (total index) morphism) (project _ index))) :=
      { monotone := fun below point index =>
          (actionFactor_continuous (F index) (total index) domain codomain).monotone below (point index)
        preserves := fun chain increasing => Hom.ext (fun point => funext (fun index => by
          change (actionFactor (F index) (total index)
            (((P.product E).mixed.expanded.order domain codomain).sup chain increasing)).val.toFun
              (point index) = _
          rw [(actionFactor_continuous (F index) (total index) domain codomain).preserves chain increasing]
          rfl)) }
    exact ((totalCategory (Source.ofMeasurable source)).comp_continuous_right (up _)).comp tupled
  coherence := fun object =>
    { hom := tuple (fun index => Hom.comp ((F index).coherence object).hom (project _ index))
      inv := tuple (fun index => Hom.comp ((F index).coherence object).inv (project _ index))
      inv_hom := Hom.ext (fun point => funext (fun index =>
        congrArg (fun map => map.val.toFun (point index)) ((F index).coherence object).inv_hom))
      hom_inv := Hom.ext (fun point => funext (fun index =>
        congrArg (fun map => map.val.toFun (point index)) ((F index).coherence object).hom_inv)) }
  coherence_natural := fun {domain codomain} morphism => Hom.ext (fun point => by
    apply congrArg Sum.inr
    funext index
    change ((F index).coherence codomain).hom.val.toFun
        ((actionFactor (F index) (total index) ((P.product E).mixed.embed morphism)).val.toFun (point index)) =
      ((F index).total.map morphism).val.toFun (((F index).coherence domain).hom.val.toFun (point index))
    rw [actionFactor_embed]
    exact congrArg (fun map => map.val.toFun
        (((F index).total.map morphism).val.toFun (((F index).coherence domain).hom.val.toFun (point index))))
      ((F index).coherence codomain).hom_inv)

/-- Lists of `F`. Total maps act by `listMap`, and a partial map acts by
`listTraverse` with `F`'s action, failing if any entry fails. The coherence is
`listMap` of `F`'s coherence and its inverse. -/
noncomputable def list (F : RecursiveOperator P E (expansion.{u, v} source)) :
    RecursiveOperator P E (expansion.{u, v} source) where
  total :=
    { obj := fun object => Predomain.list (F.total.obj object)
      map := fun morphism => listMap (F.total.map morphism)
      map_identity := fun object => by
        rw [F.total.map_identity]
        exact listMap_identity _
      map_comp := fun after before => by
        rw [F.total.map_comp]
        exact listMap_comp _ _ }
  expanded :=
    { obj := fun object => Predomain.list (F.expanded.obj object)
      map := fun morphism => Hom.comp (listTraverse _ _)
        (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _)) (F.expanded.map morphism)))
      map_identity := fun object =>
        (congrArg (fun function => Hom.comp (listTraverse _ _)
            (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _)) function)))
          ((F.expanded.map_identity object).trans (Hom.identity_right (up _)).symm)).trans
          ((listTraverse_up (Hom.identity _)).trans (by
            rw [listMap_identity]
            exact Hom.identity_right _))
      map_comp := fun after before => by
        show Hom.comp (listTraverse _ _) (pair (Hom.identity _)
            (Hom.constant _ (exponential _ (lift _)) (F.expanded.map (_ : (P.product E).mixed.expanded.Hom _ _)))) = _
        rw [F.expanded.map_comp]
        exact (listTraverse_kleisli _ _).symm }
  locallyContinuous := fun domain codomain => by
    let joint : Hom (exponential (F.expanded.obj domain) (lift (F.expanded.obj codomain)))
        (exponential (Predomain.list (F.expanded.obj domain)) (lift (Predomain.list (F.expanded.obj codomain)))) :=
      curry (Hom.comp (listTraverse _ _) (swap _ _))
    have same : (fun function : Hom (F.expanded.obj domain) (lift (F.expanded.obj codomain)) =>
        Hom.comp (listTraverse _ _) (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _)) function))) =
        fun function => (joint.val.toFun function :
          Hom (Predomain.list (F.expanded.obj domain)) (lift (Predomain.list (F.expanded.obj codomain)))) :=
      funext (fun _ => Hom.ext (fun _ => rfl))
    have traversed : (homOrder (F.expanded.obj domain) (lift (F.expanded.obj codomain))).Continuous
        (homOrder (Predomain.list (F.expanded.obj domain)) (lift (Predomain.list (F.expanded.obj codomain))))
        (fun function => Hom.comp (listTraverse _ _)
          (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _)) function))) := by
      rw [same]
      exact joint.property
    exact traversed.comp (F.locallyContinuous domain codomain)
  coherence := fun object =>
    { hom := listMap (F.coherence object).hom
      inv := listMap (F.coherence object).inv
      inv_hom := (listMap_comp _ _).symm.trans
        ((congrArg listMap (F.coherence object).inv_hom).trans (listMap_identity _))
      hom_inv := (listMap_comp _ _).symm.trans
        ((congrArg listMap (F.coherence object).hom_inv).trans (listMap_identity _)) }
  coherence_natural := fun {domain codomain} morphism => by
    calc _ = Hom.comp (kleisli (Hom.comp (up _) (listMap (F.coherence codomain).hom)))
          (Hom.comp (listTraverse _ _) (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _))
            (Hom.comp (up _) (Hom.comp (F.coherence codomain).inv
              (Hom.comp (F.total.map morphism) (F.coherence domain).hom)))))) :=
          congrArg (fun function => Hom.comp (kleisli (Hom.comp (up _) (listMap (F.coherence codomain).hom)))
            (Hom.comp (listTraverse _ _)
              (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _)) function))))
            (F.map_embed morphism)
      _ = Hom.comp (kleisli (Hom.comp (up _) (listMap (F.coherence codomain).hom)))
          (Hom.comp (up _) (listMap (Hom.comp (F.coherence codomain).inv
            (Hom.comp (F.total.map morphism) (F.coherence domain).hom)))) := by
          rw [listTraverse_up]
      _ = _ := by
        have cancelled : Hom.comp (F.coherence codomain).hom (Hom.comp (F.coherence codomain).inv
            (Hom.comp (F.total.map morphism) (F.coherence domain).hom)) =
            Hom.comp (F.total.map morphism) (F.coherence domain).hom :=
          Hom.ext (fun value => congrArg (fun map => map.val.toFun ((F.total.map morphism).val.toFun
            ((F.coherence domain).hom.val.toFun value))) (F.coherence codomain).hom_inv)
        have mapped := (listMap_comp (F.coherence codomain).hom (Hom.comp (F.coherence codomain).inv
            (Hom.comp (F.total.map morphism) (F.coherence domain).hom))).symm.trans
          ((congrArg listMap cancelled).trans (listMap_comp (F.total.map morphism) (F.coherence domain).hom))
        exact Hom.ext (fun values => congrArg Sum.inr
          (congrArg (fun map : Hom _ _ => map.val.toFun values) mapped))

theorem constant_totalAction (A : Predomain.{u, v} (Source.ofMeasurable source)) :
    TotalAction (constant A : RecursiveOperator P E (expansion.{u, v} source)) := by
  intro _ _ _
  exact ⟨Hom.identity A, (Hom.identity_right (up A)).symm⟩

theorem product_totalAction {F G : RecursiveOperator P E (expansion.{u, v} source)}
    (totalF : TotalAction F) (totalG : TotalAction G) : TotalAction (product F G) := by
  intro domain codomain morphism
  refine ⟨pair (Hom.comp (actionFactor F totalF morphism) (first _ _))
    (Hom.comp (actionFactor G totalG morphism) (second _ _)), Hom.ext (fun point => ?_)⟩
  change liftPair _ _ ((F.expanded.map morphism).val.toFun point.1, (G.expanded.map morphism).val.toFun point.2) =
    up _ ((actionFactor F totalF morphism).val.toFun point.1, (actionFactor G totalG morphism).val.toFun point.2)
  rw [actionFactor_spec F totalF morphism, actionFactor_spec G totalG morphism]
  exact liftPair_up _ _ _ _

theorem sigma_totalAction {ι : Type v} {F : ι → RecursiveOperator P E (expansion.{u, v} source)}
    (total : ∀ index, TotalAction (F index)) : TotalAction (sigma F) := by
  intro domain codomain morphism
  refine ⟨sigmaMap (fun index => actionFactor (F index) (total index) morphism), Hom.ext (fun point => ?_)⟩
  obtain ⟨index, value⟩ := point
  change liftMap (sigmaMk (fun index => (F index).expanded.obj codomain) index)
      (((F index).expanded.map morphism).val.toFun value) =
    up (Predomain.sigma (fun index => (F index).expanded.obj codomain))
      ⟨index, (actionFactor (F index) (total index) morphism).val.toFun value⟩
  rw [actionFactor_spec (F index) (total index) morphism]
  rfl

theorem arrow_totalAction (F G : RecursiveOperator P E (expansion.{u, v} source)) :
    TotalAction (arrow F G) := by
  intro _ _ _
  exact ⟨_, rfl⟩

theorem pureArrow_totalAction (F G : RecursiveOperator P E (expansion.{u, v} source))
    (totalF : TotalAction F) (totalG : TotalAction G) :
    TotalAction (pureArrow F G totalF totalG) := by
  intro _ _ _
  exact ⟨_, rfl⟩

theorem pi_totalAction {ι : Type v} (F : ι → RecursiveOperator P E (expansion.{u, v} source))
    (total : ∀ index, TotalAction (F index)) : TotalAction (pi F total) := by
  intro _ _ _
  exact ⟨_, rfl⟩

theorem list_totalAction {F : RecursiveOperator P E (expansion.{u, v} source)}
    (total : TotalAction F) : TotalAction (list F) := by
  intro domain codomain morphism
  refine ⟨listMap (actionFactor F total morphism), ?_⟩
  show Hom.comp (listTraverse _ _)
      (pair (Hom.identity _) (Hom.constant _ (exponential _ (lift _)) (F.expanded.map morphism))) = _
  rw [actionFactor_spec F total morphism]
  exact listTraverse_up _

/-! ### Objects

The expanded object of each combinator that operators in other modules are
built from. -/

variable {object : (PObj × Obj) × (PObj × Obj)}

theorem constant_obj (A : Predomain.{u, v} (Source.ofMeasurable source)) :
    (constant A : RecursiveOperator P E (expansion.{u, v} source)).expanded.obj object = A := by
  rfl

theorem positive_obj {I : Type w} (index : I)
    {object : (PObj × (I → Predomain.{u, v} (Source.ofMeasurable source))) ×
      (PObj × (I → Predomain.{u, v} (Source.ofMeasurable source)))} :
    (positive index : RecursiveOperator P (Expansion.pi (fun _ : I => expansion.{u, v} source))
      (expansion.{u, v} source)).expanded.obj object = object.2.2 index := by
  rfl

theorem parameter_obj {J : Type w} (index : J)
    {object : ((J → Predomain.{u, v} (Source.ofMeasurable source)) × Obj) ×
      ((J → Predomain.{u, v} (Source.ofMeasurable source)) × Obj)} :
    (parameter index : RecursiveOperator (Expansion.pi (fun _ : J => expansion.{u, v} source)) E
      (expansion.{u, v} source)).expanded.obj object = object.2.1 index := by
  rfl

theorem product_obj (F G : RecursiveOperator P E (expansion.{u, v} source)) :
    (product F G).expanded.obj object =
      Predomain.product (F.expanded.obj object) (G.expanded.obj object) := by
  rfl

theorem sigma_obj {ι : Type v} (F : ι → RecursiveOperator P E (expansion.{u, v} source)) :
    (sigma F).expanded.obj object = Predomain.sigma (fun index => (F index).expanded.obj object) := by
  rfl

theorem arrow_obj (F G : RecursiveOperator P E (expansion.{u, v} source)) :
    (arrow F G).expanded.obj object =
      exponential (F.expanded.obj (object.2, object.1)) (lift (G.expanded.obj object)) := by
  rfl

theorem pureArrow_obj (F G : RecursiveOperator P E (expansion.{u, v} source))
    (totalF : TotalAction F) (totalG : TotalAction G) :
    (pureArrow F G totalF totalG).expanded.obj object =
      exponential (F.expanded.obj (object.2, object.1)) (G.expanded.obj object) := by
  rfl

theorem pi_obj {ι : Type v} (F : ι → RecursiveOperator P E (expansion.{u, v} source))
    (total : ∀ index, TotalAction (F index)) :
    (pi F total).expanded.obj object = Predomain.pi (fun index => (F index).expanded.obj object) := by
  rfl

theorem list_obj (F : RecursiveOperator P E (expansion.{u, v} source)) :
    (list F).expanded.obj object = Predomain.list (F.expanded.obj object) := by
  rfl

end Operator

/-! ### Lazy lists with partial tails -/

/-- The lift-only lazy list operator on one sort with one parameter sort,
`D ↦ 1 + A × (1 ⇒ lift D)`: a list is empty, or a head with a tail computed on
demand, which may fail. Its negative parameter and argument are unused. -/
noncomputable def lazyLift (source : Probability.Measure.Space Ω) :
    RecursiveOperator (Expansion.pi (fun _ : Fin 1 => expansion.{u, v} source))
      (Expansion.pi (fun _ : Fin 1 => expansion.{u, v} source))
      (Expansion.pi (fun _ : Fin 1 => expansion.{u, v} source)) :=
  RecursiveOperator.pi (fun _ => Operator.sigma (fun tag : ULift.{v} Bool => cond tag.down
    (Operator.product (Operator.parameter 0)
      (Operator.arrow (Operator.constant unit) (Operator.positive 0)))
    (Operator.constant unit)))

/-- `lazyLift` at parameters `(p⁻, p⁺)` and arguments `(negative, positive)` is
`1 + p⁺ × (1 ⇒ lift positive)`. -/
theorem lazyLift_applied (source : Probability.Measure.Space Ω)
    (parameter : (Fin 1 → Predomain.{u, v} (Source.ofMeasurable source)) ×
      (Fin 1 → Predomain.{u, v} (Source.ofMeasurable source)))
    (negative positive : Fin 1 → Predomain.{u, v} (Source.ofMeasurable source)) :
    (lazyLift source).applied parameter negative positive = fun _ =>
      Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
        (Predomain.product (parameter.2 0) (exponential unit (lift (positive 0)))) unit) :=
  funext (fun _ => congrArg Predomain.sigma (funext (fun tag => by
    obtain ⟨_ | _⟩ := tag <;> rfl)))

/-- Over an inhabited measurable source, lift-only lazy lists exist: a solution
of `lazyLift`, natural, locally continuous and minimal, which restricts to
total maps. At every parameter `(p⁻, p⁺)` its total `roll`, composed with the
coherence and read through the evaluation `(1 ⇒ X) ≅ X`, is a total
isomorphism `1 + p⁺ × lift D ≅ D` for `D := solution (p⁻, p⁺)`. -/
theorem lazyLift_solution [Nonempty Ω] (source : Probability.Measure.Space Ω) :
    ∃ (solution : MixedVariance (Expansion.pi (fun _ : Fin 1 => expansion.{u, v} source)).expanded
        (Expansion.pi (fun _ : Fin 1 => expansion.{u, v} source)).expanded)
      (roll : ∀ parameter, (Expansion.pi (fun _ : Fin 1 => expansion.{u, v} source)).expanded.Iso
        ((lazyLift source).applied parameter (solution.obj (parameter.2, parameter.1))
          (solution.obj parameter))
        (solution.obj parameter)),
      (lazyLift source).Solution solution roll ∧ (lazyLift source).TotalSolution solution roll ∧
      ∀ parameter : (Fin 1 → Predomain.{u, v} (Source.ofMeasurable source)) ×
          (Fin 1 → Predomain.{u, v} (Source.ofMeasurable source)),
        Nonempty ((totalCategory (Source.ofMeasurable source)).Iso
          (Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
            (Predomain.product (parameter.2 0) (lift (solution.obj parameter 0))) unit))
          (solution.obj parameter 0)) := by
  obtain ⟨solution, roll, solved, total⟩ := solve_predomain source (Fin 1) _ (lazyLift source)
  refine ⟨solution, roll, solved, total, fun parameter => ?_⟩
  obtain ⟨applied⟩ := total.appliedIso parameter
  rw [lazyLift_applied] at applied
  let D := solution.obj parameter 0
  let rollHom : Hom (Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
      (Predomain.product (parameter.2 0) (exponential unit (lift D))) unit)) D :=
    applied.hom 0
  let unrollHom : Hom D (Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down
      (Predomain.product (parameter.2 0) (exponential unit (lift D))) unit)) :=
    applied.inv 0
  have unroll_roll : ∀ point, unrollHom (rollHom point) = point :=
    fun point => congrArg (fun morphism => (morphism 0).val.toFun point) applied.inv_hom
  have roll_unroll : ∀ point, rollHom (unrollHom point) = point :=
    fun point => congrArg (fun morphism => (morphism 0).val.toFun point) applied.hom_inv
  let forward : ∀ tag : ULift.{v} Bool,
      Hom (cond tag.down (Predomain.product (parameter.2 0) (lift D)) unit)
        (cond tag.down (Predomain.product (parameter.2 0) (exponential unit (lift D))) unit) := by
    intro tag
    obtain ⟨_ | _⟩ := tag
    · exact Hom.identity _
    · exact pair (first _ _) (Hom.comp (exponentialUnit (lift D)).inv (second _ _))
  let backward : ∀ tag : ULift.{v} Bool,
      Hom (cond tag.down (Predomain.product (parameter.2 0) (exponential unit (lift D))) unit)
        (cond tag.down (Predomain.product (parameter.2 0) (lift D)) unit) := by
    intro tag
    obtain ⟨_ | _⟩ := tag
    · exact Hom.identity _
    · exact pair (first _ _) (Hom.comp (exponentialUnit (lift D)).hom (second _ _))
  have forth : ∀ point, sigmaMap forward (sigmaMap backward point) = point := by
    intro point
    obtain ⟨⟨_ | _⟩, value⟩ := point
    · rfl
    · exact congrArg (Sigma.mk _) (Prod.ext rfl
        (congrArg (fun morphism => morphism.val.toFun value.2) (exponentialUnit (lift D)).inv_hom))
  have back : ∀ point, sigmaMap backward (sigmaMap forward point) = point := by
    intro point
    obtain ⟨⟨_ | _⟩, value⟩ := point
    · rfl
    · exact congrArg (Sigma.mk _) (Prod.ext rfl
        (congrArg (fun morphism => morphism.val.toFun value.2) (exponentialUnit (lift D)).hom_inv))
  exact ⟨{ hom := Hom.comp rollHom (sigmaMap forward)
           inv := Hom.comp (sigmaMap backward) unrollHom
           inv_hom := Hom.ext (fun point => by
             change sigmaMap backward (unrollHom (rollHom (sigmaMap forward point))) = point
             rw [unroll_roll, back])
           hom_inv := Hom.ext (fun point => by
             change rollHom (sigmaMap forward (sigmaMap backward (unrollHom point))) = point
             rw [forth, roll_unroll]) }⟩

end

end Probability.QuasiBorel.Domain.Predomain
