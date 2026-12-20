module

public import Probability.Domain.Solve

/-!
# Recursive domain equations with mixed variance

An expansion (Vákár, Kammar and Staton, §5.2) is an identity-on-objects,
faithful, order-reflecting, locally continuous functor `J` from a category of
total maps into an expanded category. It is bilimit-compact when the expanded
category is, and when the mediating map between two bilimits is total whenever
its components along the chains are total and commute with both the
embeddings and the projections. Opposites, binary products and products of
families of bilimit-compact expansions are bilimit-compact (Levy).

A recursive operator with parameters from an expansion `P` is a mixed-variance
functor on total maps of `P × E` with a locally continuous extension to
expanded maps, naturally isomorphic to it on total maps. Its solution is a
mixed-variance functor `D` on parameters with
`roll : F(p⁻, D(p⁺, p⁻), p⁺, D(p⁻, p⁺)) ≅ D(p⁻, p⁺)`, natural, locally
continuous and minimal, which restricts to total maps. The proof solves the
symmetrized covariant functor on `Eᵒᵖ × E` with `solve` and reads the
solution from its second component.
-/

set_option autoImplicit false

namespace Probability.Domain

public section

universe u v w x y z u' v' w' t

/-- An identity-on-objects, faithful, order-reflecting, locally continuous
functor `J` from total maps to an expanded category (VKS §5.2). -/
structure Expansion (Obj : Type u) where
  total : OrderCategory.{u, v} Obj
  expanded : OrderCategory.{u, w} Obj
  embed : ∀ {source target : Obj}, total.Hom source target → expanded.Hom source target
  embed_identity : ∀ object, embed (total.identity object) = expanded.identity object
  embed_comp : ∀ {first second third : Obj} (after : total.Hom second third)
    (before : total.Hom first second),
    embed (total.comp after before) = expanded.comp (embed after) (embed before)
  embed_le_iff : ∀ {source target : Obj} (left right : total.Hom source target),
    expanded.le (embed left) (embed right) ↔ total.le left right
  embed_continuous : ∀ source target,
    (total.order source target).Continuous (expanded.order source target)
      (fun morphism => embed morphism)

namespace Expansion

variable {Obj : Type u}

/-- `J` is injective on each hom-set. -/
theorem embed_injective (E : Expansion.{u, v, w} Obj) {source target : Obj}
    {left right : E.total.Hom source target} (same : E.embed left = E.embed right) :
    left = right :=
  E.total.le_antisymm ((E.embed_le_iff left right).mp (same ▸ E.expanded.le_refl _))
    ((E.embed_le_iff right left).mp (same ▸ E.expanded.le_refl _))

@[expose] def opposite (E : Expansion.{u, v, w} Obj) : Expansion.{u, v, w} Obj where
  total := E.total.opposite
  expanded := E.expanded.opposite
  embed := fun morphism => E.embed morphism
  embed_identity := E.embed_identity
  embed_comp := fun after before => E.embed_comp before after
  embed_le_iff := fun left right => E.embed_le_iff left right
  embed_continuous := fun source target => E.embed_continuous target source

@[expose] def product {Obj' : Type x} (E : Expansion.{u, v, w} Obj)
    (E' : Expansion.{x, y, z} Obj') : Expansion.{max u x, max v y, max w z} (Obj × Obj') where
  total := E.total.product E'.total
  expanded := E.expanded.product E'.expanded
  embed := fun morphism => (E.embed morphism.1, E'.embed morphism.2)
  embed_identity := fun object =>
    Prod.ext (E.embed_identity object.1) (E'.embed_identity object.2)
  embed_comp := fun after before =>
    Prod.ext (E.embed_comp after.1 before.1) (E'.embed_comp after.2 before.2)
  embed_le_iff := fun left right =>
    ⟨fun below => ⟨(E.embed_le_iff left.1 right.1).mp below.1,
        (E'.embed_le_iff left.2 right.2).mp below.2⟩,
      fun below => ⟨(E.embed_le_iff left.1 right.1).mpr below.1,
        (E'.embed_le_iff left.2 right.2).mpr below.2⟩⟩
  embed_continuous := fun source target =>
    ⟨fun below => ⟨(E.embed_continuous source.1 target.1).monotone below.1,
        (E'.embed_continuous source.2 target.2).monotone below.2⟩,
      fun _ _ => Prod.ext ((E.embed_continuous source.1 target.1).preserves _ _)
        ((E'.embed_continuous source.2 target.2).preserves _ _)⟩

@[expose] def pi {I : Type x} {Objs : I → Type u} (E : ∀ index, Expansion.{u, v, w} (Objs index)) :
    Expansion.{max x u, max x v, max x w} (∀ index, Objs index) where
  total := OrderCategory.pi (fun index => (E index).total)
  expanded := OrderCategory.pi (fun index => (E index).expanded)
  embed := fun morphism index => (E index).embed (morphism index)
  embed_identity := fun object =>
    funext (fun index => (E index).embed_identity (object index))
  embed_comp := fun after before =>
    funext (fun index => (E index).embed_comp (after index) (before index))
  embed_le_iff := fun left right =>
    ⟨fun below index => ((E index).embed_le_iff (left index) (right index)).mp (below index),
      fun below index => ((E index).embed_le_iff (left index) (right index)).mpr (below index)⟩
  embed_continuous := fun source target =>
    ⟨fun below index => ((E index).embed_continuous (source index) (target index)).monotone
        (below index),
      fun _ _ => funext (fun index =>
        ((E index).embed_continuous (source index) (target index)).preserves _ _)⟩

/-- The expansion of `Kᵒᵖ × K`, the domain of a mixed-variance operator. -/
abbrev mixed (E : Expansion.{u, v, w} Obj) := E.opposite.product E

end Expansion

/-- A bilimit-compact expansion (VKS §5.2): the expanded category is
bilimit-compact, and the mediating map between two bilimits along total
components is total. -/
structure BilimitCompactExpansion (Obj : Type u) extends Expansion.{u, v, w} Obj where
  compact : expanded.BilimitCompact
  mediating_total : ∀ (first second : expanded.Chain) (firstCocone : expanded.Cocone first)
    (secondCocone : expanded.Cocone second), firstCocone.IsBilimit → secondCocone.IsBilimit →
    ∀ (components : ∀ index, total.Hom (first.obj index) (second.obj index)),
      (∀ index, expanded.comp (embed (components (index + 1))) (first.step index).embed =
        expanded.comp (second.step index).embed (embed (components index))) →
      (∀ index, expanded.comp (embed (components index)) (first.step index).project =
        expanded.comp (second.step index).project (embed (components (index + 1)))) →
      ∀ increasing : (expanded.order firstCocone.apex secondCocone.apex).Chain (fun index =>
          expanded.comp (secondCocone.leg index).embed
            (expanded.comp (embed (components index)) (firstCocone.leg index).project)),
        ∃ mediating : total.Hom firstCocone.apex secondCocone.apex,
          embed mediating = (expanded.order firstCocone.apex secondCocone.apex).sup _ increasing

namespace BilimitCompactExpansion

variable {Obj : Type u}

/-- Bilimit-compact expansions are closed under opposites (Levy 2004): a
mediating map of the opposite category is a mediating map of `K` in the other
direction, with the two squares exchanged. -/
@[expose] def opposite (E : BilimitCompactExpansion.{u, v, w} Obj) :
    BilimitCompactExpansion.{u, v, w} Obj where
  toExpansion := E.toExpansion.opposite
  compact := E.compact.opposite
  mediating_total := by
    intro first second firstCocone secondCocone firstBilimit secondBilimit components
      embedSquare projectSquare increasing
    obtain ⟨mediating, equal⟩ := E.mediating_total second.ofOpposite first.ofOpposite
      secondCocone.ofOpposite firstCocone.ofOpposite
      (OrderCategory.Cocone.ofOpposite_isBilimit secondBilimit)
      (OrderCategory.Cocone.ofOpposite_isBilimit firstBilimit) components
      (fun index => (projectSquare index).symm) (fun index => (embedSquare index).symm)
      (fun earlier later below => by
        have transport : ∀ {source target : Obj} {left left' right right' :
            E.expanded.Hom source target}, left = left' → right = right' →
            E.expanded.le left right → E.expanded.le left' right' :=
          fun leftEqual rightEqual below => leftEqual ▸ rightEqual ▸ below
        exact transport
          (E.expanded.comp_assoc (firstCocone.leg earlier).project
            (E.embed (components earlier)) (secondCocone.leg earlier).embed)
          (E.expanded.comp_assoc (firstCocone.leg later).project
            (E.embed (components later)) (secondCocone.leg later).embed)
          (increasing earlier later below))
    refine ⟨mediating, equal.trans ?_⟩
    change (E.expanded.order secondCocone.apex firstCocone.apex).sup _ _ =
      (E.expanded.order secondCocone.apex firstCocone.apex).sup _ _
    congr 1
    funext index
    exact (E.expanded.comp_assoc _ _ _).symm

/-- Bilimit-compact expansions are closed under binary products. -/
@[expose] def product {Obj' : Type x} (E : BilimitCompactExpansion.{u, v, w} Obj)
    (E' : BilimitCompactExpansion.{x, y, z} Obj') :
    BilimitCompactExpansion (Obj × Obj') where
  toExpansion := E.toExpansion.product E'.toExpansion
  compact := E.compact.product E'.compact
  mediating_total := by
    intro first second firstCocone secondCocone firstBilimit secondBilimit components
      embedSquare projectSquare increasing
    obtain ⟨left, leftEqual⟩ := E.mediating_total first.first second.first firstCocone.first
      secondCocone.first (OrderCategory.Cocone.first_isBilimit firstBilimit)
      (OrderCategory.Cocone.first_isBilimit secondBilimit) (fun index => (components index).1)
      (fun index => congrArg Prod.fst (embedSquare index))
      (fun index => congrArg Prod.fst (projectSquare index))
      (fun _ _ below => (increasing _ _ below).1)
    obtain ⟨right, rightEqual⟩ := E'.mediating_total first.second second.second
      firstCocone.second secondCocone.second (OrderCategory.Cocone.second_isBilimit firstBilimit)
      (OrderCategory.Cocone.second_isBilimit secondBilimit) (fun index => (components index).2)
      (fun index => congrArg Prod.snd (embedSquare index))
      (fun index => congrArg Prod.snd (projectSquare index))
      (fun _ _ below => (increasing _ _ below).2)
    exact ⟨(left, right), Prod.ext leftEqual rightEqual⟩

/-- Bilimit-compact expansions are closed under products of families, so an
operator on `I`-indexed families (mutual recursion) is one case. -/
@[expose] def pi {I : Type x} {Objs : I → Type u}
    (E : ∀ index, BilimitCompactExpansion.{u, v, w} (Objs index)) :
    BilimitCompactExpansion (∀ index, Objs index) where
  toExpansion := Expansion.pi (fun index => (E index).toExpansion)
  compact := OrderCategory.BilimitCompact.pi (fun index => (E index).compact)
  mediating_total := by
    intro first second firstCocone secondCocone firstBilimit secondBilimit components
      embedSquare projectSquare increasing
    have each := fun index => (E index).mediating_total (first.component index)
      (second.component index) (firstCocone.component index) (secondCocone.component index)
      (OrderCategory.Cocone.component_isBilimit firstBilimit index)
      (OrderCategory.Cocone.component_isBilimit secondBilimit index)
      (fun stage => components stage index)
      (fun stage => congrFun (embedSquare stage) index)
      (fun stage => congrFun (projectSquare stage) index)
      (fun _ _ below => increasing _ _ below index)
    exact ⟨fun index => Classical.choose (each index),
      funext (fun index => Classical.choose_spec (each index))⟩

end BilimitCompactExpansion


namespace BilimitCompactExpansion

variable {Obj : Type u}

/-- The mediating map between two bilimits is total when the stagewise maps are
total and commute with the embeddings and projections. -/
theorem sup_total (E : BilimitCompactExpansion.{u, v, w} Obj) {first second : E.expanded.Chain}
    {firstCocone : E.expanded.Cocone first} {secondCocone : E.expanded.Cocone second}
    (firstBilimit : firstCocone.IsBilimit) (secondBilimit : secondCocone.IsBilimit)
    (components : ∀ index, E.expanded.Hom (first.obj index) (second.obj index))
    (total : ∀ index, ∃ morphism, E.embed morphism = components index)
    (embedSquare : ∀ index,
      E.expanded.comp (components (index + 1)) (first.step index).embed =
        E.expanded.comp (second.step index).embed (components index))
    (projectSquare : ∀ index,
      E.expanded.comp (components index) (first.step index).project =
        E.expanded.comp (second.step index).project (components (index + 1)))
    (increasing : (E.expanded.order firstCocone.apex secondCocone.apex).Chain (fun index =>
      E.expanded.comp (secondCocone.leg index).embed
        (E.expanded.comp (components index) (firstCocone.leg index).project))) :
    ∃ mediating : E.total.Hom firstCocone.apex secondCocone.apex,
      E.embed mediating = (E.expanded.order firstCocone.apex secondCocone.apex).sup _ increasing := by
  have totalsEmbed : ∀ index, E.embed (Classical.choose (total index)) = components index :=
    fun index => Classical.choose_spec (total index)
  obtain ⟨mediating, equal⟩ := E.mediating_total first second firstCocone secondCocone
    firstBilimit secondBilimit (fun index => Classical.choose (total index))
    (fun index => by rw [totalsEmbed, totalsEmbed]; exact embedSquare index)
    (fun index => by rw [totalsEmbed, totalsEmbed]; exact projectSquare index)
    (fun earlier later below => by
      simp only [totalsEmbed]
      exact increasing earlier later below)
  refine ⟨mediating, equal.trans ?_⟩
  congr 1
  funext index
  rw [totalsEmbed]

/-- The comparison between two bilimits of one chain is total. -/
theorem mediate_total (E : BilimitCompactExpansion.{u, v, w} Obj) {chain : E.expanded.Chain}
    {first second : E.expanded.Cocone chain} (firstBilimit : first.IsBilimit)
    (secondBilimit : second.IsBilimit) :
    ∃ mediating : E.total.Hom first.apex second.apex,
      E.embed mediating =
        first.mediate (fun index => (second.leg index).embed) second.embed_compatible := by
  have increasing : (E.expanded.order first.apex second.apex).Chain (fun index =>
      E.expanded.comp (second.leg index).embed
        (E.expanded.comp (E.expanded.identity _) (first.leg index).project)) := by
    have stages := first.mediating_chain (fun index => (second.leg index).embed)
      second.embed_compatible
    simp only [E.expanded.identity_left]
    exact stages
  obtain ⟨mediating, equal⟩ := E.sup_total firstBilimit secondBilimit
    (fun index => E.expanded.identity (chain.obj index))
    (fun index => ⟨_, E.embed_identity _⟩)
    (fun index => by rw [E.expanded.identity_left, E.expanded.identity_right])
    (fun index => by rw [E.expanded.identity_left, E.expanded.identity_right]) increasing
  refine ⟨mediating, equal.trans ?_⟩
  unfold OrderCategory.Cocone.mediate
  congr 1
  funext index
  exact congrArg _ (E.expanded.identity_left _)

end BilimitCompactExpansion

/-! ### Recursive operators -/

/-- A mixed-variance recursive operator with parameters from `P` (Pro's
`RecursiveOperator`), from arguments in `E` to values in `E'`: a total functor,
a locally continuous extension to the expanded category, and a natural
isomorphism between the extension restricted to total maps and the total
functor. An operator to solve has `E' := E`; one with another target is a
component of such an operator, and mutual recursion over `I` takes
`E' := Expansion.pi`. -/
structure RecursiveOperator {PObj : Type x} {Obj : Type u} {Obj' : Type u'}
    (P : Expansion.{x, y, z} PObj) (E : Expansion.{u, v, w} Obj)
    (E' : Expansion.{u', v', w'} Obj') where
  total : OrderFunctor (P.product E).mixed.total E'.total
  expanded : OrderFunctor (P.product E).mixed.expanded E'.expanded
  locallyContinuous : expanded.LocallyContinuous
  coherence : ∀ object, E'.total.Iso (expanded.obj object) (total.obj object)
  coherence_natural : ∀ {source target} (morphism : (P.product E).mixed.total.Hom source target),
    E'.expanded.comp (E'.embed (coherence target).hom)
        (expanded.map ((P.product E).mixed.embed morphism)) =
      E'.expanded.comp (E'.embed (total.map morphism)) (E'.embed (coherence source).hom)

namespace RecursiveOperator

variable {PObj : Type x} {Obj : Type u} {P : Expansion.{x, y, z} PObj}
  {E : Expansion.{u, v, w} Obj} {Obj' : Type u'} {E' : Expansion.{u', v', w'} Obj'}

/-- The extension at parameters `(p⁻, p⁺)` and arguments `(negative, positive)`. -/
abbrev applied (F : RecursiveOperator P E E') (parameter : PObj × PObj) (negative positive : Obj) :
    Obj' :=
  F.expanded.obj ((parameter.1, negative), (parameter.2, positive))

/-- Its action: contravariant in `negative`, covariant in `positive`. -/
abbrev mapApplied (F : RecursiveOperator P E E') {first second : PObj × PObj}
    {negativeFirst negativeSecond positiveFirst positiveSecond : Obj}
    (parameters : P.mixed.expanded.Hom first second)
    (negative : E.expanded.Hom negativeSecond negativeFirst)
    (positive : E.expanded.Hom positiveFirst positiveSecond) :
    E'.expanded.Hom (F.applied first negativeFirst positiveFirst)
      (F.applied second negativeSecond positiveSecond) :=
  F.expanded.map (source := ((first.1, negativeFirst), (first.2, positiveFirst)))
    (target := ((second.1, negativeSecond), (second.2, positiveSecond)))
    ((parameters.1, negative), (parameters.2, positive))

theorem mapApplied_identity (F : RecursiveOperator P E E') (parameter : PObj × PObj)
    (negative positive : Obj) :
    F.mapApplied (P.mixed.expanded.identity parameter) (E.expanded.identity negative)
        (E.expanded.identity positive) =
      E'.expanded.identity (F.applied parameter negative positive) :=
  F.expanded.map_identity ((parameter.1, negative), (parameter.2, positive))

theorem mapApplied_comp (F : RecursiveOperator P E E') {first second third : PObj × PObj}
    {negative negative' negative'' positive positive' positive'' : Obj}
    (parametersAfter : P.mixed.expanded.Hom second third)
    (negativeAfter : E.expanded.Hom negative'' negative')
    (positiveAfter : E.expanded.Hom positive' positive'')
    (parametersBefore : P.mixed.expanded.Hom first second)
    (negativeBefore : E.expanded.Hom negative' negative)
    (positiveBefore : E.expanded.Hom positive positive') :
    E'.expanded.comp (F.mapApplied parametersAfter negativeAfter positiveAfter)
        (F.mapApplied parametersBefore negativeBefore positiveBefore) =
      F.mapApplied (P.mixed.expanded.comp parametersAfter parametersBefore)
        (E.expanded.comp negativeBefore negativeAfter)
        (E.expanded.comp positiveAfter positiveBefore) :=
  (F.expanded.map_comp (first := ((first.1, negative), (first.2, positive)))
    (second := ((second.1, negative'), (second.2, positive')))
    (third := ((third.1, negative''), (third.2, positive'')))
    ((parametersAfter.1, negativeAfter), (parametersAfter.2, positiveAfter))
    ((parametersBefore.1, negativeBefore), (parametersBefore.2, positiveBefore))).symm

/-- On a total map the extension acts by the total action conjugated by
`coherence`. -/
theorem map_embed (F : RecursiveOperator P E E') {source target : (PObj × Obj) × (PObj × Obj)}
    (morphism : (P.product E).mixed.total.Hom source target) :
    F.expanded.map ((P.product E).mixed.embed morphism) =
      E'.embed (E'.total.comp (F.coherence target).inv
        (E'.total.comp (F.total.map morphism) (F.coherence source).hom)) := by
  rw [E'.embed_comp, E'.embed_comp, ← F.coherence_natural, ← E'.expanded.comp_assoc,
    ← E'.embed_comp, (F.coherence target).inv_hom, E'.embed_identity, E'.expanded.identity_left]

/-- On total arguments the extension acts by total maps, through `coherence`. -/
theorem mapApplied_embed (F : RecursiveOperator P E E') {first second : PObj × PObj}
    {negative negative' positive positive' : Obj} (parameters : P.mixed.total.Hom first second)
    (negativeMap : E.total.Hom negative' negative) (positiveMap : E.total.Hom positive positive') :
    ∃ total : E'.total.Hom (F.applied first negative positive)
        (F.applied second negative' positive'),
      E'.embed total =
        F.mapApplied (P.mixed.embed parameters) (E.embed negativeMap) (E.embed positiveMap) :=
  ⟨_, (F.map_embed (source := ((first.1, negative), (first.2, positive)))
    (target := ((second.1, negative'), (second.2, positive')))
    ((parameters.1, negativeMap), (parameters.2, positiveMap))).symm⟩

/-- The operator to a family of targets, whose component at `k` is `F k`:
objects, maps, local continuity and coherence are componentwise. A family
operator is the product of its sorts. -/
@[expose] def pi {K : Type t} {Objs : K → Type u'} {E' : ∀ k, Expansion.{u', v', w'} (Objs k)}
    (F : ∀ k, RecursiveOperator P E (E' k)) : RecursiveOperator P E (Expansion.pi E') where
  total :=
    { obj := fun object k => (F k).total.obj object
      map := fun morphism k => (F k).total.map morphism
      map_identity := fun object => funext (fun k => (F k).total.map_identity object)
      map_comp := fun after before => funext (fun k => (F k).total.map_comp after before) }
  expanded :=
    { obj := fun object k => (F k).expanded.obj object
      map := fun morphism k => (F k).expanded.map morphism
      map_identity := fun object => funext (fun k => (F k).expanded.map_identity object)
      map_comp := fun after before => funext (fun k => (F k).expanded.map_comp after before) }
  locallyContinuous := fun source target =>
    ⟨fun below k => ((F k).locallyContinuous source target).monotone below,
      fun _ _ => funext (fun k => ((F k).locallyContinuous source target).preserves _ _)⟩
  coherence := fun object =>
    { hom := fun k => ((F k).coherence object).hom
      inv := fun k => ((F k).coherence object).inv
      inv_hom := funext (fun k => ((F k).coherence object).inv_hom)
      hom_inv := funext (fun k => ((F k).coherence object).hom_inv) }
  coherence_natural := fun morphism => funext (fun k => (F k).coherence_natural morphism)

/-- A parameterized solution: `solution (p⁻, p⁺)` with
`roll : F(p⁻, solution (p⁺, p⁻), p⁺, solution (p⁻, p⁺)) ≅ solution (p⁻, p⁺)`,
natural in the parameters, locally continuous, and minimal (Pitts). On a
diagonal parameter `(a, a)` it is `roll : F(a, D, a, D) ≅ D` with `id` the
least fixed point of `f ↦ roll ∘ F(f, f) ∘ unroll`. -/
@[expose] def Solution (F : RecursiveOperator P E E) (solution : MixedVariance P.expanded E.expanded)
    (roll : ∀ parameter : PObj × PObj, E.expanded.Iso
      (F.applied parameter (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
      (solution.obj parameter)) : Prop :=
  solution.LocallyContinuous ∧
  (∀ {first second : PObj × PObj} (parameters : P.mixed.expanded.Hom first second),
    E.expanded.comp (roll second).hom
        (F.mapApplied parameters
          (solution.map (source := (second.2, second.1)) (target := (first.2, first.1))
            (parameters.2, parameters.1))
          (solution.map parameters)) =
      E.expanded.comp (solution.map parameters) (roll first).hom) ∧
  ∀ (parameter : PObj × PObj)
    (negative : E.expanded.Hom (solution.obj (parameter.2, parameter.1))
      (solution.obj (parameter.2, parameter.1)))
    (positive : E.expanded.Hom (solution.obj parameter) (solution.obj parameter)),
    E.expanded.comp (roll (parameter.2, parameter.1)).hom
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
          positive negative) (roll (parameter.2, parameter.1)).inv) = negative →
    E.expanded.comp (roll parameter).hom
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity parameter) negative positive)
          (roll parameter).inv) = positive →
    E.expanded.le (E.expanded.identity _) negative ∧ E.expanded.le (E.expanded.identity _) positive

/-- The solution restricts to total maps: total parameter maps act by total
maps, and `roll`, read through the coherence isomorphism, is a total
isomorphism `F.total(p⁻, D(p⁺, p⁻), p⁺, D(p⁻, p⁺)) ≅ D(p⁻, p⁺)`. -/
@[expose] def TotalSolution (F : RecursiveOperator P E E)
    (solution : MixedVariance P.expanded E.expanded)
    (roll : ∀ parameter : PObj × PObj, E.expanded.Iso
      (F.applied parameter (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
      (solution.obj parameter)) : Prop :=
  (∀ {first second : PObj × PObj} (parameters : P.mixed.total.Hom first second),
    ∃ action : E.total.Hom (solution.obj first) (solution.obj second),
      E.embed action = solution.map (P.mixed.embed parameters)) ∧
  ∀ parameter : PObj × PObj,
    ∃ rollTotal : E.total.Iso
        (F.total.obj ((parameter.1, solution.obj (parameter.2, parameter.1)),
          (parameter.2, solution.obj parameter)))
        (solution.obj parameter),
      E.embed rollTotal.hom = E.expanded.comp (roll parameter).hom
        (E.embed (F.coherence ((parameter.1, solution.obj (parameter.2, parameter.1)),
          (parameter.2, solution.obj parameter))).inv)

/-- A total solution's roll from the operator's expanded object: the total roll
composed with the coherence isomorphism, `F(p⁻, D(p⁺, p⁻), p⁺, D(p⁻, p⁺)) ≅
D(p⁻, p⁺)` as a total isomorphism. -/
theorem TotalSolution.appliedIso {F : RecursiveOperator P E E}
    {solution : MixedVariance P.expanded E.expanded}
    {roll : ∀ parameter : PObj × PObj, E.expanded.Iso
      (F.applied parameter (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
      (solution.obj parameter)}
    (total : F.TotalSolution solution roll) (parameter : PObj × PObj) :
    Nonempty (E.total.Iso
      (F.applied parameter (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
      (solution.obj parameter)) := by
  obtain ⟨rollTotal, -⟩ := total.2 parameter
  let coherence := F.coherence ((parameter.1, solution.obj (parameter.2, parameter.1)),
    (parameter.2, solution.obj parameter))
  exact ⟨{ hom := E.total.comp rollTotal.hom coherence.hom
           inv := E.total.comp coherence.inv rollTotal.inv
           inv_hom := by
             rw [E.total.comp_assoc, ← E.total.comp_assoc rollTotal.inv, rollTotal.inv_hom,
               E.total.identity_left, coherence.inv_hom]
           hom_inv := by
             rw [E.total.comp_assoc, ← E.total.comp_assoc coherence.hom, coherence.hom_inv,
               E.total.identity_left, rollTotal.hom_inv] }⟩

end RecursiveOperator


/-! ### The symmetrized operator -/

namespace RecursiveOperator

variable {PObj : Type x} {Obj : Type u} {P : Expansion.{x, y, z} PObj}
  {E : Expansion.{u, v, w} Obj}

/-- The arguments of the negative component of `symmetric` at
`((p⁻, p⁺), (X⁻, X⁺))`: `((p⁺, X⁺), (p⁻, X⁻))`. -/
abbrev negativeArguments (object : (PObj × PObj) × (Obj × Obj)) : (PObj × Obj) × (PObj × Obj) :=
  ((object.1.2, object.2.2), (object.1.1, object.2.1))

/-- The arguments of the positive component: `((p⁻, X⁻), (p⁺, X⁺))`. -/
abbrev positiveArguments (object : (PObj × PObj) × (Obj × Obj)) : (PObj × Obj) × (PObj × Obj) :=
  ((object.1.1, object.2.1), (object.1.2, object.2.2))

/-- The covariant functor on `Eᵒᵖ × E` whose minimal invariants solve `F`:
`(X⁻, X⁺) ↦ (F(p⁺, X⁺, p⁻, X⁻), F(p⁻, X⁻, p⁺, X⁺))`. -/
@[expose, reducible] def symmetric (F : RecursiveOperator P E E) :
    OrderFunctor ((P.expanded.opposite.product P.expanded).product
      (E.expanded.opposite.product E.expanded)) (E.expanded.opposite.product E.expanded) where
  obj := fun object =>
    (F.expanded.obj (negativeArguments object), F.expanded.obj (positiveArguments object))
  map := fun {source target} morphism =>
    (F.expanded.map (source := negativeArguments target) (target := negativeArguments source)
        ((morphism.1.2, morphism.2.2), (morphism.1.1, morphism.2.1)),
      F.expanded.map (source := positiveArguments source) (target := positiveArguments target)
        ((morphism.1.1, morphism.2.1), (morphism.1.2, morphism.2.2)))
  map_identity := fun object =>
    Prod.ext (F.expanded.map_identity (negativeArguments object))
      (F.expanded.map_identity (positiveArguments object))
  map_comp := fun {first second third} after before =>
    Prod.ext
      (F.expanded.map_comp (first := negativeArguments third) (second := negativeArguments second)
        (third := negativeArguments first)
        ((before.1.2, before.2.2), (before.1.1, before.2.1))
        ((after.1.2, after.2.2), (after.1.1, after.2.1)))
      (F.expanded.map_comp (first := positiveArguments first) (second := positiveArguments second)
        (third := positiveArguments third)
        ((after.1.1, after.2.1), (after.1.2, after.2.2))
        ((before.1.1, before.2.1), (before.1.2, before.2.2)))

theorem symmetric_locallyContinuous (F : RecursiveOperator P E E) :
    F.symmetric.LocallyContinuous := fun source target =>
  { monotone := fun below =>
      ⟨F.locallyContinuous.monotone (source := negativeArguments target)
          (target := negativeArguments source) ⟨⟨below.1.2, below.2.2⟩, ⟨below.1.1, below.2.1⟩⟩,
        F.locallyContinuous.monotone (source := positiveArguments source)
          (target := positiveArguments target) ⟨⟨below.1.1, below.2.1⟩, ⟨below.1.2, below.2.2⟩⟩⟩
    preserves := fun morphisms morphismsChain =>
      Prod.ext
        ((F.locallyContinuous (negativeArguments target) (negativeArguments source)).preserves
          (fun index => (((morphisms index).1.2, (morphisms index).2.2),
            ((morphisms index).1.1, (morphisms index).2.1)))
          (fun _ _ below => ⟨⟨(morphismsChain _ _ below).1.2, (morphismsChain _ _ below).2.2⟩,
            ⟨(morphismsChain _ _ below).1.1, (morphismsChain _ _ below).2.1⟩⟩))
        ((F.locallyContinuous (positiveArguments source) (positiveArguments target)).preserves
          (fun index => (((morphisms index).1.1, (morphisms index).2.1),
            ((morphisms index).1.2, (morphisms index).2.2)))
          (fun _ _ below => ⟨⟨(morphismsChain _ _ below).1.1, (morphismsChain _ _ below).2.1⟩,
            ⟨(morphismsChain _ _ below).1.2, (morphismsChain _ _ below).2.2⟩⟩)) }

/-- The swap of an algebra of `symmetric` at `p` is an algebra at the swapped
parameter. -/
@[expose] def swapIso (F : RecursiveOperator P E E) {parameter : PObj × PObj}
    {object : Obj × Obj}
    (roll : (E.expanded.opposite.product E.expanded).Iso (F.symmetric.obj (parameter, object))
      object) :
    (E.expanded.opposite.product E.expanded).Iso
      (F.symmetric.obj ((parameter.2, parameter.1), (object.2, object.1))) (object.2, object.1) where
  hom := E.expanded.swap roll.inv
  inv := E.expanded.swap roll.hom
  inv_hom := Prod.ext (congrArg Prod.snd roll.inv_hom) (congrArg Prod.fst roll.inv_hom)
  hom_inv := Prod.ext (congrArg Prod.snd roll.hom_inv) (congrArg Prod.fst roll.hom_inv)

/-- `step` commutes with the swap. -/
private theorem step_swap (F : RecursiveOperator P E E) {first second : PObj × PObj}
    {source target : Obj × Obj}
    (sourceRoll : (E.expanded.opposite.product E.expanded).Iso
      (F.symmetric.obj (first, source)) source)
    (targetRoll : (E.expanded.opposite.product E.expanded).Iso
      (F.symmetric.obj (second, target)) target)
    (parameter : (P.expanded.opposite.product P.expanded).Hom first second)
    (morphism : (E.expanded.opposite.product E.expanded).Hom source target) :
    Transfer.step (F.swapIso targetRoll) (F.swapIso sourceRoll) (P.expanded.swap parameter)
        (E.expanded.swap morphism) =
      E.expanded.swap (Transfer.step sourceRoll targetRoll parameter morphism) :=
  Prod.ext (E.expanded.comp_assoc _ _ _) (E.expanded.comp_assoc _ _ _).symm

/-- The swap of a minimal invariant is a minimal invariant. -/
theorem swapIso_minimal (F : RecursiveOperator P E E) {parameter : PObj × PObj}
    {object : Obj × Obj}
    {roll : (E.expanded.opposite.product E.expanded).Iso (F.symmetric.obj (parameter, object))
      object}
    (minimal : MinimalInvariant F.symmetric parameter object roll) :
    MinimalInvariant F.symmetric (parameter.2, parameter.1) (object.2, object.1)
      (F.swapIso roll) := by
  intro endo fixed
  have swapped : E.expanded.swap (Transfer.step roll roll
      ((P.expanded.opposite.product P.expanded).identity parameter) (E.expanded.swap endo)) =
      endo :=
    (F.step_swap roll roll _ _).symm.trans fixed
  have below := minimal (E.expanded.swap endo) (congrArg E.expanded.swap swapped)
  exact ⟨below.2, below.1⟩

end RecursiveOperator


namespace RecursiveOperator

variable {PObj : Type x} {Obj : Type u} {P : Expansion.{x, y, z} PObj}
  {E : Expansion.{u, v, w} Obj}

/-- `symmetric` acts by total maps on total parameters and total arguments. -/
theorem symmetric_map_total (F : RecursiveOperator P E E) {first second : PObj × PObj}
    {source target : Obj × Obj}
    {parameters : (P.expanded.opposite.product P.expanded).Hom first second}
    (parametersTotal : ∃ total : P.mixed.total.Hom first second, P.mixed.embed total = parameters)
    {morphism : (E.expanded.opposite.product E.expanded).Hom source target}
    (morphismTotal : ∃ total : E.mixed.total.Hom source target, E.mixed.embed total = morphism) :
    ∃ total : E.mixed.total.Hom (F.symmetric.obj (first, source))
        (F.symmetric.obj (second, target)),
      E.mixed.embed total = F.symmetric.map (source := (first, source)) (target := (second, target))
        (parameters, morphism) := by
  obtain ⟨parametersTotal, rfl⟩ := parametersTotal
  obtain ⟨morphismTotal, rfl⟩ := morphismTotal
  obtain ⟨negativeTotal, negativeEqual⟩ := F.mapApplied_embed (first := (second.2, second.1))
    (second := (first.2, first.1)) (parametersTotal.2, parametersTotal.1) morphismTotal.2
    morphismTotal.1
  obtain ⟨positiveTotal, positiveEqual⟩ :=
    F.mapApplied_embed parametersTotal morphismTotal.1 morphismTotal.2
  exact ⟨(negativeTotal, positiveTotal), Prod.ext negativeEqual positiveEqual⟩

end RecursiveOperator

namespace BilimitCompactExpansion

variable {PObj : Type x} {Obj : Type u} {P : Expansion.{x, y, z} PObj}

/-- `Eᵒᵖ × E` is bilimit-compact. -/
@[expose] def mixedCompact (E : BilimitCompactExpansion.{u, v, w} Obj) :
    (E.expanded.opposite.product E.expanded).BilimitCompact :=
  (E.opposite.product E).compact

/-- The minimal invariants of `F.symmetric`: a functor on parameters into
`Eᵒᵖ × E`. -/
@[expose] noncomputable def pairSolve (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) :
    OrderFunctor (P.expanded.opposite.product P.expanded) (E.expanded.opposite.product E.expanded) :=
  E.mixedCompact.solve F.symmetric_locallyContinuous

/-- `roll : F.symmetric(p, S p) ≅ S p`. -/
@[expose] noncomputable def pairRoll (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.expanded.opposite.product E.expanded).Iso
      (F.symmetric.obj (parameter, (E.pairSolve F).obj parameter)) ((E.pairSolve F).obj parameter) :=
  E.mixedCompact.solveRoll F.symmetric_locallyContinuous parameter

theorem pairRoll_minimal (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    MinimalInvariant F.symmetric parameter ((E.pairSolve F).obj parameter) (E.pairRoll F parameter) :=
  E.mixedCompact.solve_minimalInvariant F.symmetric_locallyContinuous parameter

/-- Transfers commute with the swap. -/
private theorem transfer_swap (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) {first second : PObj × PObj}
    {source target : Obj × Obj}
    (sourceRoll : (E.expanded.opposite.product E.expanded).Iso
      (F.symmetric.obj (first, source)) source)
    (targetRoll : (E.expanded.opposite.product E.expanded).Iso
      (F.symmetric.obj (second, target)) target)
    (parameter : (P.expanded.opposite.product P.expanded).Hom first second)
    (minimal : MinimalInvariant F.symmetric (second.2, second.1) (target.2, target.1)
      (F.swapIso targetRoll)) :
    E.expanded.swap (Transfer.transfer E.mixedCompact.zero_isEPZero F.symmetric_locallyContinuous
        sourceRoll targetRoll parameter) =
      Transfer.transfer E.mixedCompact.zero_isEPZero F.symmetric_locallyContinuous
        (F.swapIso targetRoll) (F.swapIso sourceRoll) (P.expanded.swap parameter) :=
  Transfer.eq_transfer _ _ _ _ minimal _ _ (by rw [F.step_swap, Transfer.step_transfer])

/-- The comparison `S p̄ → swap (S p)` of two minimal invariants at `p̄`. -/
@[expose] noncomputable def toSwapped (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.expanded.opposite.product E.expanded).Hom ((E.pairSolve F).obj (parameter.2, parameter.1))
      (((E.pairSolve F).obj parameter).2, ((E.pairSolve F).obj parameter).1) :=
  Transfer.transfer E.mixedCompact.zero_isEPZero F.symmetric_locallyContinuous
    (E.pairRoll F (parameter.2, parameter.1)) (F.swapIso (E.pairRoll F parameter))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1))

/-- Its inverse, `swap (S p) → S p̄`. -/
@[expose] noncomputable def ofSwapped (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.expanded.opposite.product E.expanded).Hom
      (((E.pairSolve F).obj parameter).2, ((E.pairSolve F).obj parameter).1)
      ((E.pairSolve F).obj (parameter.2, parameter.1)) :=
  Transfer.transfer E.mixedCompact.zero_isEPZero F.symmetric_locallyContinuous
    (F.swapIso (E.pairRoll F parameter)) (E.pairRoll F (parameter.2, parameter.1))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1))

theorem ofSwapped_toSwapped (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.expanded.opposite.product E.expanded).comp (E.ofSwapped F parameter)
        (E.toSwapped F parameter) =
      (E.expanded.opposite.product E.expanded).identity _ := by
  unfold ofSwapped toSwapped
  rw [Transfer.transfer_comp _ _ _ _ _ (E.pairRoll_minimal F _),
    (P.expanded.opposite.product P.expanded).identity_left,
    Transfer.transfer_identity _ _ _ (E.pairRoll_minimal F _)]

theorem toSwapped_ofSwapped (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.expanded.opposite.product E.expanded).comp (E.toSwapped F parameter)
        (E.ofSwapped F parameter) =
      (E.expanded.opposite.product E.expanded).identity _ := by
  unfold ofSwapped toSwapped
  rw [Transfer.transfer_comp _ _ _ _ _ (F.swapIso_minimal (E.pairRoll_minimal F parameter)),
    (P.expanded.opposite.product P.expanded).identity_left,
    Transfer.transfer_identity _ _ _ (F.swapIso_minimal (E.pairRoll_minimal F parameter))]

private theorem toSwapped_swap (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    E.toSwapped F (parameter.2, parameter.1) = E.expanded.swap (E.toSwapped F parameter) := by
  unfold toSwapped
  exact (E.transfer_swap F (E.pairRoll F (parameter.2, parameter.1)) (F.swapIso (E.pairRoll F parameter))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1))
    (E.pairRoll_minimal F parameter)).symm

private theorem ofSwapped_swap (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    E.ofSwapped F (parameter.2, parameter.1) = E.expanded.swap (E.ofSwapped F parameter) := by
  unfold ofSwapped
  exact (E.transfer_swap F (F.swapIso (E.pairRoll F parameter)) (E.pairRoll F (parameter.2, parameter.1))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1))
    (F.swapIso_minimal (E.pairRoll_minimal F (parameter.2, parameter.1)))).symm

/-- The solution of a recursive operator: the second component of the minimal
invariant of `F.symmetric`. -/
@[expose, reducible] noncomputable def solve (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) : MixedVariance P.expanded E.expanded where
  obj := fun parameter => ((E.pairSolve F).obj parameter).2
  map := fun parameters => ((E.pairSolve F).map parameters).2
  map_identity := fun parameter => congrArg Prod.snd ((E.pairSolve F).map_identity parameter)
  map_comp := fun after before => congrArg Prod.snd ((E.pairSolve F).map_comp after before)

/-- `roll : F(p⁻, D(p⁺, p⁻), p⁺, D(p⁻, p⁺)) ≅ D(p⁻, p⁺)`, through the comparison of
`D(p⁺, p⁻)` with the first component of the minimal invariant. -/
@[expose] noncomputable def solveRoll (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    E.expanded.Iso (F.applied parameter ((E.solve F).obj (parameter.2, parameter.1))
      ((E.solve F).obj parameter)) ((E.solve F).obj parameter) where
  hom := E.expanded.comp (E.expanded.second (E.pairRoll F parameter).hom)
    (F.mapApplied (P.mixed.expanded.identity parameter) (E.expanded.second (E.ofSwapped F parameter))
      (E.expanded.identity ((E.solve F).obj parameter)))
  inv := E.expanded.comp
    (F.mapApplied (P.mixed.expanded.identity parameter) (E.expanded.second (E.toSwapped F parameter))
      (E.expanded.identity ((E.solve F).obj parameter)))
    (E.expanded.second (E.pairRoll F parameter).inv)
  inv_hom := by
    have cancel : E.expanded.comp (E.expanded.second (E.ofSwapped F parameter))
        (E.expanded.second (E.toSwapped F parameter)) = E.expanded.identity _ :=
      congrArg Prod.snd (E.ofSwapped_toSwapped F parameter)
    have rollCancel : E.expanded.comp (E.expanded.second (E.pairRoll F parameter).inv)
        (E.expanded.second (E.pairRoll F parameter).hom) = E.expanded.identity _ :=
      congrArg Prod.snd (E.pairRoll F parameter).inv_hom
    rw [E.expanded.comp_assoc,
      ← E.expanded.comp_assoc (E.expanded.second (E.pairRoll F parameter).inv),
      rollCancel, E.expanded.identity_left, F.mapApplied_comp, cancel,
      P.mixed.expanded.identity_left, E.expanded.identity_left, F.mapApplied_identity]
  hom_inv := by
    have cancel : E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.second (E.ofSwapped F parameter)) = E.expanded.identity _ :=
      congrArg Prod.snd (E.toSwapped_ofSwapped F parameter)
    have rollCancel : E.expanded.comp (E.expanded.second (E.pairRoll F parameter).hom)
        (E.expanded.second (E.pairRoll F parameter).inv) = E.expanded.identity _ :=
      congrArg Prod.snd (E.pairRoll F parameter).hom_inv
    rw [E.expanded.comp_assoc,
      ← E.expanded.comp_assoc _ _ (E.expanded.second (E.pairRoll F parameter).inv),
      F.mapApplied_comp, cancel, P.mixed.expanded.identity_left, E.expanded.identity_left,
      F.mapApplied_identity, E.expanded.identity_left, rollCancel]

end BilimitCompactExpansion


namespace BilimitCompactExpansion

variable {PObj : Type x} {Obj : Type u} {P : Expansion.{x, y, z} PObj}

theorem solveRoll_hom (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.solveRoll F parameter).hom = E.expanded.comp (E.expanded.second (E.pairRoll F parameter).hom)
      (F.mapApplied (P.mixed.expanded.identity parameter)
        (E.expanded.second (E.ofSwapped F parameter))
        (E.expanded.identity ((E.solve F).obj parameter))) := rfl

theorem solveRoll_inv (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    (E.solveRoll F parameter).inv = E.expanded.comp
      (F.mapApplied (P.mixed.expanded.identity parameter)
        (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.identity ((E.solve F).obj parameter)))
      (E.expanded.second (E.pairRoll F parameter).inv) := rfl

/-- `roll` is natural in the parameters. -/
theorem solveRoll_natural (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) {first second : PObj × PObj}
    (parameters : P.mixed.expanded.Hom first second) :
    E.expanded.comp (E.solveRoll F second).hom
        (F.mapApplied parameters
          ((E.solve F).map (source := (second.2, second.1)) (target := (first.2, first.1))
            (parameters.2, parameters.1))
          ((E.solve F).map parameters)) =
      E.expanded.comp ((E.solve F).map parameters) (E.solveRoll F first).hom := by
  have key : E.expanded.comp
      ((E.solve F).map (source := (second.2, second.1)) (target := (first.2, first.1))
        (parameters.2, parameters.1))
      (E.expanded.second (E.ofSwapped F second)) =
      E.expanded.comp (E.expanded.second (E.ofSwapped F first))
        (E.expanded.first ((E.pairSolve F).map parameters)) := by
    have left := Transfer.transfer_comp E.mixedCompact.zero_isEPZero
      F.symmetric_locallyContinuous (F.swapIso (E.pairRoll F second))
      (E.pairRoll F (second.2, second.1)) (E.pairRoll F (first.2, first.1))
      (F.swapIso_minimal (E.pairRoll_minimal F second)) (P.expanded.swap parameters)
      ((P.expanded.opposite.product P.expanded).identity (second.2, second.1))
    have right := Transfer.transfer_comp E.mixedCompact.zero_isEPZero
      F.symmetric_locallyContinuous (F.swapIso (E.pairRoll F second))
      (F.swapIso (E.pairRoll F first)) (E.pairRoll F (first.2, first.1))
      (F.swapIso_minimal (E.pairRoll_minimal F second))
      ((P.expanded.opposite.product P.expanded).identity (first.2, first.1))
      (P.expanded.swap parameters)
    rw [(P.expanded.opposite.product P.expanded).identity_right] at left
    rw [(P.expanded.opposite.product P.expanded).identity_left,
      ← E.transfer_swap F (E.pairRoll F first) (E.pairRoll F second) parameters
        (F.swapIso_minimal (E.pairRoll_minimal F second))] at right
    exact congrArg Prod.snd (left.trans right.symm)
  have rollNatural : E.expanded.comp (E.expanded.second (E.pairRoll F second).hom)
      (F.mapApplied parameters (E.expanded.first ((E.pairSolve F).map parameters))
        ((E.solve F).map parameters)) =
      E.expanded.comp ((E.solve F).map parameters)
        (E.expanded.second (E.pairRoll F first).hom) :=
    congrArg Prod.snd (E.mixedCompact.solveRoll_natural F.symmetric_locallyContinuous parameters)
  rw [solveRoll_hom, solveRoll_hom, E.expanded.comp_assoc, F.mapApplied_comp,
    ← E.expanded.comp_assoc ((E.solve F).map parameters), ← rollNatural, E.expanded.comp_assoc,
    F.mapApplied_comp, key, P.mixed.expanded.identity_left, P.mixed.expanded.identity_right,
    E.expanded.identity_left, E.expanded.identity_right]

/-- Conjugation by `roll` through the minimal invariant of `F.symmetric`. -/
private theorem solveRoll_conj (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj)
    (negative : E.expanded.Hom ((E.solve F).obj (parameter.2, parameter.1))
      ((E.solve F).obj (parameter.2, parameter.1)))
    (positive : E.expanded.Hom ((E.solve F).obj parameter) ((E.solve F).obj parameter)) :
    E.expanded.comp (E.solveRoll F parameter).hom
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity parameter) negative positive)
          (E.solveRoll F parameter).inv) =
      E.expanded.comp (E.expanded.second (E.pairRoll F parameter).hom)
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity parameter)
            (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
              (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter))))
            positive)
          (E.expanded.second (E.pairRoll F parameter).inv)) := by
  have split : F.mapApplied (P.mixed.expanded.identity parameter)
      (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter)))) positive =
      E.expanded.comp (F.mapApplied (P.mixed.expanded.identity parameter)
          (E.expanded.second (E.ofSwapped F parameter))
          (E.expanded.identity ((E.solve F).obj parameter)))
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity parameter) negative positive)
          (F.mapApplied (P.mixed.expanded.identity parameter)
            (E.expanded.second (E.toSwapped F parameter))
            (E.expanded.identity ((E.solve F).obj parameter)))) := by
    rw [F.mapApplied_comp, F.mapApplied_comp, P.mixed.expanded.identity_left,
      P.mixed.expanded.identity_left, E.expanded.identity_left, E.expanded.identity_right,
      E.expanded.comp_assoc]
  rw [split, solveRoll_hom, solveRoll_inv]
  simp only [E.expanded.comp_assoc]

/-- The second component of `transfer_natural` for `toSwapped`. -/
theorem toSwapped_natural (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    E.expanded.comp (E.expanded.first (E.pairRoll F parameter).inv)
        (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
          (E.expanded.first (E.toSwapped F parameter))
          (E.expanded.second (E.toSwapped F parameter))) =
      E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).hom) :=
  congrArg Prod.snd (Transfer.transfer_natural E.mixedCompact.zero_isEPZero
    F.symmetric_locallyContinuous (E.pairRoll F (parameter.2, parameter.1))
    (F.swapIso (E.pairRoll F parameter))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1)))

/-- The second component of `transfer_natural` for `ofSwapped`, unrolled. -/
theorem ofSwapped_natural (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    E.expanded.comp
        (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
          (E.expanded.first (E.ofSwapped F parameter))
          (E.expanded.second (E.ofSwapped F parameter)))
        (E.expanded.first (E.pairRoll F parameter).hom) =
      E.expanded.comp (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv)
        (E.expanded.second (E.ofSwapped F parameter)) := by
  have natural : E.expanded.comp (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).hom)
      (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
        (E.expanded.first (E.ofSwapped F parameter))
        (E.expanded.second (E.ofSwapped F parameter))) =
      E.expanded.comp (E.expanded.second (E.ofSwapped F parameter))
        (E.expanded.first (E.pairRoll F parameter).inv) :=
    congrArg Prod.snd (Transfer.transfer_natural E.mixedCompact.zero_isEPZero
      F.symmetric_locallyContinuous (F.swapIso (E.pairRoll F parameter))
      (E.pairRoll F (parameter.2, parameter.1))
      ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1)))
  have unroll : E.expanded.comp (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv)
      (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).hom) = E.expanded.identity _ :=
    congrArg Prod.snd (E.pairRoll F (parameter.2, parameter.1)).inv_hom
  have reroll : E.expanded.comp (E.expanded.first (E.pairRoll F parameter).inv)
      (E.expanded.first (E.pairRoll F parameter).hom) = E.expanded.identity _ :=
    congrArg Prod.fst (E.pairRoll F parameter).hom_inv
  calc _ = E.expanded.comp (E.expanded.comp (E.expanded.comp
          (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv)
          (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).hom))
        (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
          (E.expanded.first (E.ofSwapped F parameter))
          (E.expanded.second (E.ofSwapped F parameter))))
        (E.expanded.first (E.pairRoll F parameter).hom) := by
        rw [unroll, E.expanded.identity_left]
    _ = E.expanded.comp (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv)
        (E.expanded.comp (E.expanded.comp (E.expanded.second (E.ofSwapped F parameter))
          (E.expanded.first (E.pairRoll F parameter).inv))
          (E.expanded.first (E.pairRoll F parameter).hom)) := by
        rw [E.expanded.comp_assoc (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv),
          natural, E.expanded.comp_assoc]
    _ = _ := by rw [E.expanded.comp_assoc (E.expanded.second (E.ofSwapped F parameter)), reroll,
        E.expanded.identity_right]

/-- Conjugation by the second component of `roll` at `p̄`, carried to the first
component of `roll` at `p` by the comparisons. -/
private theorem swapped_conj (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj)
    (left : E.expanded.Hom ((E.pairSolve F).obj (parameter.2, parameter.1)).1
      ((E.pairSolve F).obj (parameter.2, parameter.1)).1)
    (right : E.expanded.Hom ((E.solve F).obj (parameter.2, parameter.1))
      ((E.solve F).obj (parameter.2, parameter.1))) :
    E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.comp (E.expanded.comp
          (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).hom)
          (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
              left right)
            (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv)))
          (E.expanded.second (E.ofSwapped F parameter))) =
      E.expanded.comp (E.expanded.first (E.pairRoll F parameter).inv)
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
            (E.expanded.comp (E.expanded.first (E.ofSwapped F parameter))
              (E.expanded.comp left (E.expanded.first (E.toSwapped F parameter))))
            (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
              (E.expanded.comp right (E.expanded.second (E.ofSwapped F parameter)))))
          (E.expanded.first (E.pairRoll F parameter).hom)) := by
  have split : F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
      (E.expanded.comp (E.expanded.first (E.ofSwapped F parameter))
        (E.expanded.comp left (E.expanded.first (E.toSwapped F parameter))))
      (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.comp right (E.expanded.second (E.ofSwapped F parameter)))) =
      E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
          (E.expanded.first (E.toSwapped F parameter))
          (E.expanded.second (E.toSwapped F parameter)))
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
            left right)
          (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
            (E.expanded.first (E.ofSwapped F parameter))
            (E.expanded.second (E.ofSwapped F parameter)))) := by
    rw [F.mapApplied_comp, F.mapApplied_comp, P.mixed.expanded.identity_left,
      P.mixed.expanded.identity_left,
      E.expanded.comp_assoc (E.expanded.first (E.ofSwapped F parameter)) left]
  calc _ = E.expanded.comp (E.expanded.comp (E.expanded.comp
          (E.expanded.second (E.toSwapped F parameter))
          (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).hom))
          (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1)) left right))
        (E.expanded.comp (E.expanded.second (E.pairRoll F (parameter.2, parameter.1)).inv)
          (E.expanded.second (E.ofSwapped F parameter))) := by
        simp only [E.expanded.comp_assoc]
    _ = E.expanded.comp (E.expanded.comp (E.expanded.comp
          (E.expanded.first (E.pairRoll F parameter).inv)
          (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
            (E.expanded.first (E.toSwapped F parameter))
            (E.expanded.second (E.toSwapped F parameter))))
          (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1)) left right))
        (E.expanded.comp
          (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
            (E.expanded.first (E.ofSwapped F parameter))
            (E.expanded.second (E.ofSwapped F parameter)))
          (E.expanded.first (E.pairRoll F parameter).hom)) := by
        rw [E.toSwapped_natural, E.ofSwapped_natural]
    _ = _ := by rw [split]; simp only [E.expanded.comp_assoc]

/-- The minimal invariant (Pitts): the identities lie below every pair of fixed
points. -/
theorem solveRoll_minimal (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj)
    (negative : E.expanded.Hom ((E.solve F).obj (parameter.2, parameter.1))
      ((E.solve F).obj (parameter.2, parameter.1)))
    (positive : E.expanded.Hom ((E.solve F).obj parameter) ((E.solve F).obj parameter))
    (negativeFixed : E.expanded.comp (E.solveRoll F (parameter.2, parameter.1)).hom
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
          positive negative) (E.solveRoll F (parameter.2, parameter.1)).inv) = negative)
    (positiveFixed : E.expanded.comp (E.solveRoll F parameter).hom
        (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity parameter) negative positive)
          (E.solveRoll F parameter).inv) = positive) :
    E.expanded.le (E.expanded.identity _) negative ∧
      E.expanded.le (E.expanded.identity _) positive := by
  rw [E.solveRoll_conj F] at positiveFixed negativeFixed
  have forwardSwap : E.expanded.second (E.toSwapped F (parameter.2, parameter.1)) =
      E.expanded.first (E.toSwapped F parameter) :=
    congrArg E.expanded.second (E.toSwapped_swap F parameter)
  have backwardSwap : E.expanded.second (E.ofSwapped F (parameter.2, parameter.1)) =
      E.expanded.first (E.ofSwapped F parameter) :=
    congrArg E.expanded.second (E.ofSwapped_swap F parameter)
  rw [forwardSwap, backwardSwap] at negativeFixed
  have forwardCancel : E.expanded.comp (E.expanded.first (E.ofSwapped F parameter))
      (E.expanded.first (E.toSwapped F parameter)) = E.expanded.identity _ :=
    congrArg Prod.fst (E.toSwapped_ofSwapped F parameter)
  have backwardCancel : E.expanded.comp (E.expanded.second (E.ofSwapped F parameter))
      (E.expanded.second (E.toSwapped F parameter)) = E.expanded.identity _ :=
    congrArg Prod.snd (E.ofSwapped_toSwapped F parameter)
  have positiveCancel : E.expanded.comp (E.expanded.first (E.ofSwapped F parameter))
      (E.expanded.comp (E.expanded.comp (E.expanded.first (E.toSwapped F parameter))
        (E.expanded.comp positive (E.expanded.first (E.ofSwapped F parameter))))
        (E.expanded.first (E.toSwapped F parameter))) = positive := by
    rw [E.expanded.comp_assoc (E.expanded.first (E.toSwapped F parameter)),
      ← E.expanded.comp_assoc (E.expanded.first (E.ofSwapped F parameter)), forwardCancel,
      E.expanded.identity_left, E.expanded.comp_assoc positive, forwardCancel,
      E.expanded.identity_right]
  have fixed : (E.expanded.opposite.product E.expanded).comp (E.pairRoll F parameter).hom
      ((E.expanded.opposite.product E.expanded).comp
        (F.symmetric.map (source := (parameter, (E.pairSolve F).obj parameter))
          (target := (parameter, (E.pairSolve F).obj parameter))
          ((P.expanded.opposite.product P.expanded).identity parameter,
            ((E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
                (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter))),
              positive) : (E.expanded.opposite.product E.expanded).Hom
                ((E.pairSolve F).obj parameter) ((E.pairSolve F).obj parameter))))
        (E.pairRoll F parameter).inv) =
      (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter))), positive) := by
    refine Prod.ext ?_ positiveFixed
    calc E.expanded.comp (E.expanded.comp (E.expanded.first (E.pairRoll F parameter).inv)
          (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1)) positive
            (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
              (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter))))))
          (E.expanded.first (E.pairRoll F parameter).hom)
        = E.expanded.comp (E.expanded.first (E.pairRoll F parameter).inv)
          (E.expanded.comp (F.mapApplied (P.mixed.expanded.identity (parameter.2, parameter.1))
              (E.expanded.comp (E.expanded.first (E.ofSwapped F parameter))
                (E.expanded.comp (E.expanded.comp (E.expanded.first (E.toSwapped F parameter))
                  (E.expanded.comp positive (E.expanded.first (E.ofSwapped F parameter))))
                  (E.expanded.first (E.toSwapped F parameter))))
              (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
                (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter)))))
            (E.expanded.first (E.pairRoll F parameter).hom)) := by
          rw [E.expanded.comp_assoc (E.expanded.first (E.pairRoll F parameter).inv),
            positiveCancel]
      _ = _ := (E.swapped_conj F parameter _ _).symm
      _ = E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
          (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter))) := by
          rw [negativeFixed]
  have below := E.pairRoll_minimal F parameter _ fixed
  refine ⟨?_, below.2⟩
  have identityBelow : E.expanded.le (E.expanded.identity ((E.pairSolve F).obj parameter).1)
      (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter)))) := below.1
  have negativeCancel : E.expanded.comp (E.expanded.second (E.ofSwapped F parameter))
      (E.expanded.comp (E.expanded.comp (E.expanded.second (E.toSwapped F parameter))
        (E.expanded.comp negative (E.expanded.second (E.ofSwapped F parameter))))
        (E.expanded.second (E.toSwapped F parameter))) = negative := by
    rw [E.expanded.comp_assoc (E.expanded.second (E.toSwapped F parameter)),
      ← E.expanded.comp_assoc (E.expanded.second (E.ofSwapped F parameter)), backwardCancel,
      E.expanded.identity_left, E.expanded.comp_assoc negative, backwardCancel,
      E.expanded.identity_right]
  have mono := E.expanded.comp_mono (E.expanded.le_refl (E.expanded.second (E.ofSwapped F parameter)))
    (E.expanded.comp_mono identityBelow (E.expanded.le_refl (E.expanded.second (E.toSwapped F parameter))))
  rw [E.expanded.identity_left, backwardCancel, negativeCancel] at mono
  exact mono

/-- The solution is locally continuous, natural and minimal. -/
theorem solve_solution (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) : F.Solution (E.solve F) (E.solveRoll F) :=
  ⟨fun source target =>
    { monotone := fun below =>
        ((E.mixedCompact.solve_locallyContinuous F.symmetric_locallyContinuous).monotone below).2
      preserves := fun morphisms morphismsChain => congrArg Prod.snd
        ((E.mixedCompact.solve_locallyContinuous F.symmetric_locallyContinuous source
          target).preserves morphisms morphismsChain) },
    fun parameters => E.solveRoll_natural F parameters,
    fun parameter negative positive negativeFixed positiveFixed =>
      E.solveRoll_minimal F parameter negative positive negativeFixed positiveFixed⟩

end BilimitCompactExpansion


namespace BilimitCompactExpansion

variable {PObj : Type x} {Obj : Type u} {P : Expansion.{x, y, z} PObj}

/-- The Smyth–Plotkin chain of `F.symmetric` at a parameter. -/
noncomputable abbrev pairChain (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :=
  Solve.chain E.mixedCompact F.symmetric_locallyContinuous parameter

/-- Its bilimit. -/
noncomputable abbrev pairCocone (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :=
  Solve.cocone E.mixedCompact F.symmetric_locallyContinuous parameter

/-- Total parameter maps act on the minimal invariants by total maps. -/
private theorem pairMap_total (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) {first second : PObj × PObj}
    (parameters : P.mixed.total.Hom first second) :
    ∃ total : (E.opposite.product E).total.Hom ((E.pairSolve F).obj first)
        ((E.pairSolve F).obj second),
      (E.opposite.product E).embed total = (E.pairSolve F).map (P.mixed.embed parameters) := by
  obtain ⟨increasing, equal⟩ := Solve.transfer_eq_stageMap E.mixedCompact
    F.symmetric_locallyContinuous (P.mixed.embed parameters)
  have stagesTotal : ∀ index, ∃ total, (E.opposite.product E).embed total =
      Solve.stageMap E.mixedCompact F.symmetric (P.mixed.embed parameters) index := by
    intro index
    induction index with
    | zero => exact ⟨_, (E.opposite.product E).embed_identity _⟩
    | succ index previous => exact F.symmetric_map_total ⟨parameters, rfl⟩ previous
  obtain ⟨total, totalEqual⟩ := (E.opposite.product E).sup_total
    (E.mixedCompact.bilimit_isBilimit (E.pairChain F first))
    (E.mixedCompact.bilimit_isBilimit (E.pairChain F second))
    (Solve.stageMap E.mixedCompact F.symmetric (P.mixed.embed parameters)) stagesTotal
    (Solve.stageMap_embed E.mixedCompact F.symmetric_locallyContinuous _)
    (Solve.stageMap_project E.mixedCompact F.symmetric_locallyContinuous _) increasing
  exact ⟨total, totalEqual.trans equal.symm⟩

/-- `roll` of the minimal invariant is total. -/
theorem pairRoll_hom_total (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    ∃ total, (E.opposite.product E).embed total = (E.pairRoll F parameter).hom :=
  (E.opposite.product E).mediate_total
    (first := Solve.imageCocone E.mixedCompact F.symmetric_locallyContinuous parameter)
    (second := (E.pairCocone F parameter).shift)
    (OrderCategory.Cocone.map_isBilimit (Solve.slice F.symmetric parameter)
      (Solve.slice_locallyContinuous F.symmetric_locallyContinuous parameter)
      (E.mixedCompact.bilimit_isBilimit _))
    (OrderCategory.Cocone.shift_isBilimit (E.mixedCompact.bilimit_isBilimit _))

theorem pairRoll_inv_total (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    ∃ total, (E.opposite.product E).embed total = (E.pairRoll F parameter).inv :=
  (E.opposite.product E).mediate_total
    (first := (E.pairCocone F parameter).shift)
    (second := Solve.imageCocone E.mixedCompact F.symmetric_locallyContinuous parameter)
    (OrderCategory.Cocone.shift_isBilimit (E.mixedCompact.bilimit_isBilimit _))
    (OrderCategory.Cocone.map_isBilimit (Solve.slice F.symmetric parameter)
      (Solve.slice_locallyContinuous F.symmetric_locallyContinuous parameter)
      (E.mixedCompact.bilimit_isBilimit _))

/-- The stage maps of `ofSwapped`, from the swapped chain at `p` to the chain
at `p̄`. -/
private noncomputable def ofSwappedStage (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    ∀ index, (E.expanded.opposite.product E.expanded).Hom
      ((E.pairChain F parameter).swap.obj index)
      ((E.pairChain F (parameter.2, parameter.1)).obj index)
  | 0 => (E.expanded.opposite.product E.expanded).identity E.mixedCompact.zero
  | index + 1 => F.symmetric.map
      (source := ((parameter.2, parameter.1), (E.pairChain F parameter).swap.obj index))
      (target := ((parameter.2, parameter.1), (E.pairChain F (parameter.2, parameter.1)).obj index))
      ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1),
        ofSwappedStage E F parameter index)

/-- The stage maps of `toSwapped`. -/
private noncomputable def toSwappedStage (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    ∀ index, (E.expanded.opposite.product E.expanded).Hom
      ((E.pairChain F (parameter.2, parameter.1)).obj index)
      ((E.pairChain F parameter).swap.obj index)
  | 0 => (E.expanded.opposite.product E.expanded).identity E.mixedCompact.zero
  | index + 1 => F.symmetric.map
      (source := ((parameter.2, parameter.1), (E.pairChain F (parameter.2, parameter.1)).obj index))
      (target := ((parameter.2, parameter.1), (E.pairChain F parameter).swap.obj index))
      ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1),
        toSwappedStage E F parameter index)

private theorem ofSwappedStage_embed (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) (index : Nat) :
    (E.expanded.opposite.product E.expanded).comp (E.ofSwappedStage F parameter (index + 1))
        ((E.pairChain F parameter).swap.step index).embed =
      (E.expanded.opposite.product E.expanded).comp
        ((E.pairChain F (parameter.2, parameter.1)).step index).embed
        (E.ofSwappedStage F parameter index) := by
  induction index with
  | zero => exact (E.mixedCompact.zero_isEPZero.1 _).2 _ _
  | succ index previous =>
      exact Transfer.map_square F.symmetric
        ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1)) _ _ _ _
        previous

private theorem ofSwappedStage_project (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) (index : Nat) :
    (E.expanded.opposite.product E.expanded).comp (E.ofSwappedStage F parameter index)
        ((E.pairChain F parameter).swap.step index).project =
      (E.expanded.opposite.product E.expanded).comp
        ((E.pairChain F (parameter.2, parameter.1)).step index).project
        (E.ofSwappedStage F parameter (index + 1)) := by
  induction index with
  | zero => exact (E.mixedCompact.zero_isEPZero.2.1 _).2 _ _
  | succ index previous =>
      exact Transfer.map_square F.symmetric
        ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1)) _ _ _ _
        previous

private theorem toSwappedStage_embed (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) (index : Nat) :
    (E.expanded.opposite.product E.expanded).comp (E.toSwappedStage F parameter (index + 1))
        ((E.pairChain F (parameter.2, parameter.1)).step index).embed =
      (E.expanded.opposite.product E.expanded).comp
        ((E.pairChain F parameter).swap.step index).embed
        (E.toSwappedStage F parameter index) := by
  induction index with
  | zero => exact (E.mixedCompact.zero_isEPZero.1 _).2 _ _
  | succ index previous =>
      exact Transfer.map_square F.symmetric
        ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1)) _ _ _ _
        previous

private theorem toSwappedStage_project (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) (index : Nat) :
    (E.expanded.opposite.product E.expanded).comp (E.toSwappedStage F parameter index)
        ((E.pairChain F (parameter.2, parameter.1)).step index).project =
      (E.expanded.opposite.product E.expanded).comp
        ((E.pairChain F parameter).swap.step index).project
        (E.toSwappedStage F parameter (index + 1)) := by
  induction index with
  | zero => exact (E.mixedCompact.zero_isEPZero.2.1 _).2 _ _
  | succ index previous =>
      exact Transfer.map_square F.symmetric
        ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1)) _ _ _ _
        previous

theorem ofSwapped_total (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    ∃ total, (E.opposite.product E).embed total = E.ofSwapped F parameter := by
  have stagesTotal : ∀ index, ∃ total, (E.opposite.product E).embed total =
      E.ofSwappedStage F parameter index := by
    intro index
    induction index with
    | zero => exact ⟨_, (E.opposite.product E).embed_identity _⟩
    | succ index previous =>
        exact F.symmetric_map_total ⟨_, P.mixed.embed_identity _⟩ previous
  obtain ⟨increasing, equal⟩ := Transfer.transfer_eq_sup E.mixedCompact.zero_isEPZero
    F.symmetric_locallyContinuous (F.swapIso (E.pairRoll F parameter))
    (E.pairRoll F (parameter.2, parameter.1))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1))
    (fun index => (E.expanded.opposite.product E.expanded).comp
      ((E.pairCocone F (parameter.2, parameter.1)).leg index).embed
      ((E.expanded.opposite.product E.expanded).comp (E.ofSwappedStage F parameter index)
        ((E.pairCocone F parameter).swap.leg index).project))
    (E.mixedCompact.zero_isEPZero.eq_bottom _ _)
    (fun index => by
      have unroll : (E.expanded.opposite.product E.expanded).comp
          (F.symmetric.map
            (source := ((parameter.2, parameter.1),
              (((E.pairSolve F).obj parameter).2, ((E.pairSolve F).obj parameter).1)))
            (target := ((parameter.2, parameter.1), (E.pairChain F parameter).swap.obj index))
            ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1),
              ((E.pairCocone F parameter).swap.leg index).project))
          (F.swapIso (E.pairRoll F parameter)).inv =
          ((E.pairCocone F parameter).swap.leg (index + 1)).project :=
        congrArg E.expanded.swap
          (Solve.roll_embed E.mixedCompact F.symmetric_locallyContinuous parameter index)
      have embedRoll : (E.expanded.opposite.product E.expanded).comp
          (E.pairRoll F (parameter.2, parameter.1)).hom
          (F.symmetric.map
            (source := ((parameter.2, parameter.1), (E.pairChain F (parameter.2, parameter.1)).obj index))
            (target := ((parameter.2, parameter.1), (E.pairSolve F).obj (parameter.2, parameter.1)))
            ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1),
              ((E.pairCocone F (parameter.2, parameter.1)).leg index).embed)) =
          ((E.pairCocone F (parameter.2, parameter.1)).leg (index + 1)).embed :=
        Solve.roll_embed E.mixedCompact F.symmetric_locallyContinuous _ index
      refine (Eq.trans (Transfer.step_comp _ _ _ _ _ _) ?_).symm
      rw [embedRoll, unroll]
      rfl)
  obtain ⟨total, totalEqual⟩ := (E.opposite.product E).sup_total
    (OrderCategory.Cocone.swap_isBilimit (E.mixedCompact.bilimit_isBilimit _))
    (E.mixedCompact.bilimit_isBilimit (E.pairChain F (parameter.2, parameter.1)))
    (E.ofSwappedStage F parameter) stagesTotal (E.ofSwappedStage_embed F parameter)
    (E.ofSwappedStage_project F parameter) increasing
  exact ⟨total, totalEqual.trans equal.symm⟩

theorem toSwapped_total (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) (parameter : PObj × PObj) :
    ∃ total, (E.opposite.product E).embed total = E.toSwapped F parameter := by
  have stagesTotal : ∀ index, ∃ total, (E.opposite.product E).embed total =
      E.toSwappedStage F parameter index := by
    intro index
    induction index with
    | zero => exact ⟨_, (E.opposite.product E).embed_identity _⟩
    | succ index previous =>
        exact F.symmetric_map_total ⟨_, P.mixed.embed_identity _⟩ previous
  obtain ⟨increasing, equal⟩ := Transfer.transfer_eq_sup E.mixedCompact.zero_isEPZero
    F.symmetric_locallyContinuous (E.pairRoll F (parameter.2, parameter.1))
    (F.swapIso (E.pairRoll F parameter))
    ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1))
    (fun index => (E.expanded.opposite.product E.expanded).comp
      ((E.pairCocone F parameter).swap.leg index).embed
      ((E.expanded.opposite.product E.expanded).comp (E.toSwappedStage F parameter index)
        ((E.pairCocone F (parameter.2, parameter.1)).leg index).project))
    (E.mixedCompact.zero_isEPZero.eq_bottom _ _)
    (fun index => by
      have reroll : (E.expanded.opposite.product E.expanded).comp
          (F.swapIso (E.pairRoll F parameter)).hom
          (F.symmetric.map
            (source := ((parameter.2, parameter.1), (E.pairChain F parameter).swap.obj index))
            (target := ((parameter.2, parameter.1),
              (((E.pairSolve F).obj parameter).2, ((E.pairSolve F).obj parameter).1)))
            ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1),
              ((E.pairCocone F parameter).swap.leg index).embed)) =
          ((E.pairCocone F parameter).swap.leg (index + 1)).embed :=
        congrArg E.expanded.swap
          (Solve.project_unroll E.mixedCompact F.symmetric_locallyContinuous parameter index)
      have projectRoll : (E.expanded.opposite.product E.expanded).comp
          (F.symmetric.map
            (source := ((parameter.2, parameter.1), (E.pairSolve F).obj (parameter.2, parameter.1)))
            (target := ((parameter.2, parameter.1), (E.pairChain F (parameter.2, parameter.1)).obj index))
            ((P.expanded.opposite.product P.expanded).identity (parameter.2, parameter.1),
              ((E.pairCocone F (parameter.2, parameter.1)).leg index).project))
          (E.pairRoll F (parameter.2, parameter.1)).inv =
          ((E.pairCocone F (parameter.2, parameter.1)).leg (index + 1)).project :=
        Solve.project_unroll E.mixedCompact F.symmetric_locallyContinuous _ index
      refine (Eq.trans (Transfer.step_comp _ _ _ _ _ _) ?_).symm
      rw [reroll, projectRoll]
      rfl)
  obtain ⟨total, totalEqual⟩ := (E.opposite.product E).sup_total
    (E.mixedCompact.bilimit_isBilimit (E.pairChain F (parameter.2, parameter.1)))
    (OrderCategory.Cocone.swap_isBilimit (E.mixedCompact.bilimit_isBilimit _))
    (E.toSwappedStage F parameter) stagesTotal (E.toSwappedStage_embed F parameter)
    (E.toSwappedStage_project F parameter) increasing
  exact ⟨total, totalEqual.trans equal.symm⟩

/-- The solution restricts to total maps. -/
theorem solve_total (E : BilimitCompactExpansion.{u, v, w} Obj)
    (F : RecursiveOperator P E.toExpansion E.toExpansion) : F.TotalSolution (E.solve F) (E.solveRoll F) := by
  refine ⟨fun parameters => ?_, fun parameter => ?_⟩
  · obtain ⟨total, equal⟩ := E.pairMap_total F parameters
    exact ⟨total.2, congrArg Prod.snd equal⟩
  · obtain ⟨rollHom, rollHomEqual⟩ := E.pairRoll_hom_total F parameter
    obtain ⟨rollInv, rollInvEqual⟩ := E.pairRoll_inv_total F parameter
    obtain ⟨back, backEqual⟩ := E.ofSwapped_total F parameter
    obtain ⟨forth, forthEqual⟩ := E.toSwapped_total F parameter
    obtain ⟨unrollMap, unrollEqual⟩ := F.mapApplied_embed (P.mixed.total.identity parameter)
      back.2 (E.total.identity ((E.solve F).obj parameter))
    obtain ⟨rollMap, rollEqual⟩ := F.mapApplied_embed (P.mixed.total.identity parameter)
      forth.2 (E.total.identity ((E.solve F).obj parameter))
    have backSecond : E.embed back.2 = E.expanded.second (E.ofSwapped F parameter) :=
      congrArg Prod.snd backEqual
    have forthSecond : E.embed forth.2 = E.expanded.second (E.toSwapped F parameter) :=
      congrArg Prod.snd forthEqual
    have homSecond : E.embed rollHom.2 = E.expanded.second (E.pairRoll F parameter).hom :=
      congrArg Prod.snd rollHomEqual
    have invSecond : E.embed rollInv.2 = E.expanded.second (E.pairRoll F parameter).inv :=
      congrArg Prod.snd rollInvEqual
    rw [P.mixed.embed_identity, E.embed_identity, backSecond] at unrollEqual
    rw [P.mixed.embed_identity, E.embed_identity, forthSecond] at rollEqual
    have homEmbed : E.embed (E.total.comp rollHom.2 (E.total.comp unrollMap
        (F.coherence ((parameter.1, (E.solve F).obj (parameter.2, parameter.1)),
          (parameter.2, (E.solve F).obj parameter))).inv)) =
        E.expanded.comp (E.solveRoll F parameter).hom
          (E.embed (F.coherence ((parameter.1, (E.solve F).obj (parameter.2, parameter.1)),
            (parameter.2, (E.solve F).obj parameter))).inv) := by
      rw [E.embed_comp, E.embed_comp, homSecond, unrollEqual, solveRoll_hom,
        E.expanded.comp_assoc]
    have invEmbed : E.embed (E.total.comp
        (F.coherence ((parameter.1, (E.solve F).obj (parameter.2, parameter.1)),
          (parameter.2, (E.solve F).obj parameter))).hom (E.total.comp rollMap rollInv.2)) =
        E.expanded.comp (E.embed (F.coherence ((parameter.1,
          (E.solve F).obj (parameter.2, parameter.1)), (parameter.2, (E.solve F).obj parameter))).hom)
          (E.solveRoll F parameter).inv := by
      rw [E.embed_comp, E.embed_comp, rollEqual, invSecond, solveRoll_inv]
    refine ⟨{ hom := E.total.comp rollHom.2 (E.total.comp unrollMap
                (F.coherence ((parameter.1, (E.solve F).obj (parameter.2, parameter.1)),
                  (parameter.2, (E.solve F).obj parameter))).inv)
              inv := E.total.comp
                (F.coherence ((parameter.1, (E.solve F).obj (parameter.2, parameter.1)),
                  (parameter.2, (E.solve F).obj parameter))).hom (E.total.comp rollMap rollInv.2)
              inv_hom := ?_
              hom_inv := ?_ }, homEmbed⟩
    · apply E.embed_injective
      rw [E.embed_comp, homEmbed, invEmbed, E.expanded.comp_assoc,
        ← E.expanded.comp_assoc (E.solveRoll F parameter).inv, (E.solveRoll F parameter).inv_hom,
        E.expanded.identity_left, ← E.embed_comp, (F.coherence _).hom_inv]
    · apply E.embed_injective
      rw [E.embed_comp, homEmbed, invEmbed, E.expanded.comp_assoc,
        ← E.expanded.comp_assoc (E.embed (F.coherence _).inv), ← E.embed_comp,
        (F.coherence _).inv_hom, E.embed_identity, E.expanded.identity_left,
        (E.solveRoll F parameter).hom_inv, E.embed_identity]

end BilimitCompactExpansion

/-- Pro's `solve_recursive_operator`, for any bilimit-compact expansion and any
parameter expansion: a solution functor and `roll`, with naturality, local
continuity, the minimal invariant, and restriction to total maps. -/
theorem solve_recursive_operator {PObj : Type x} {Obj : Type u} (P : Expansion.{x, y, z} PObj)
    (E : BilimitCompactExpansion.{u, v, w} Obj) (F : RecursiveOperator P E.toExpansion E.toExpansion) :
    ∃ (solution : MixedVariance P.expanded E.expanded)
      (roll : ∀ parameter : PObj × PObj, E.expanded.Iso
        (F.applied parameter (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
        (solution.obj parameter)),
      F.Solution solution roll ∧ F.TotalSolution solution roll :=
  ⟨E.solve F, E.solveRoll F, E.solve_solution F, E.solve_total F⟩

end

end Probability.Domain
