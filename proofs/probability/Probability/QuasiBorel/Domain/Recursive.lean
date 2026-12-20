module

public import Probability.QuasiBorel.Domain.Free
public import Probability.QuasiBorel.Domain.Partial
public import Probability.QuasiBorel.Domain.Sum

/-!
# Recursive domain equations of predomains

Over an inhabited measurable source, families of predomains over any type `I`
of sorts, with partial maps, are a bilimit-compact expansion, the product of `I`
copies of partial maps. So every
recursive operator on `I`-indexed predomain families, with parameters from any
expansion, has a solution `D : PObj × PObj → (I → Predomain)` with a natural
`roll`, local continuity and the minimal invariant, which restricts to total
maps. Mutual recursion over the sorts is one operator on families. Over an
empty source, an operator on even a single sort can have no total solution
(`solve_predomain_needs_inhabitant`), so the source is inhabited.
-/

set_option autoImplicit false

namespace Probability.QuasiBorel.Domain.Predomain

public section

open Probability.Domain
universe u v w x y z

variable {Ω : Type u}

section Inhabited

variable [Nonempty Ω]

/-- `I`-indexed families of predomains with partial maps, over an inhabited
measurable source. -/
@[expose] noncomputable def families (source : Probability.Measure.Space Ω) (I : Type w) :
    BilimitCompactExpansion (I → Predomain.{u, v} (Source.ofMeasurable source)) :=
  BilimitCompactExpansion.pi (fun _ : I => compactExpansion source)

theorem families_toExpansion (source : Probability.Measure.Space Ω) (I : Type w) :
    (families.{u, v} source I).toExpansion = Expansion.pi (fun _ : I => expansion source) := rfl

/-- Over an inhabited measurable source, every recursive operator on `I`-indexed
predomain families has a canonical solution, natural, locally continuous and
minimal, which restricts to total maps. -/
theorem solve_predomain (source : Probability.Measure.Space Ω) (I : Type w) {PObj : Type x}
    (P : Expansion.{x, y, z} PObj)
    (F : RecursiveOperator P (families.{u, v} source I).toExpansion
      (families.{u, v} source I).toExpansion) :
    ∃ (solution : MixedVariance P.expanded (families source I).expanded)
      (roll : ∀ parameter : PObj × PObj, (families source I).expanded.Iso
        (F.applied parameter (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
        (solution.obj parameter)),
      F.Solution solution roll ∧ F.TotalSolution solution roll :=
  solve_recursive_operator P (families source I) F

end Inhabited

/-! ### Over an empty source -/

/-- Over an empty source, a mixed-variance operator on `I`-indexed predomain
families whose output at each sort is empty and accepts the empty random
element exactly when its negative argument rejects it: `initial` where the
negative argument accepts, the accepting empty predomain where it rejects. It
ignores its positive argument and parameters, and acts on partial maps by the
nowhere defined map. -/
@[expose] noncomputable def complement (source : Probability.Measure.Space Ω) (empty : ¬ Nonempty Ω)
    (I : Type w) {PObj : Type x} (P : Expansion.{x, y, z} PObj) :
    RecursiveOperator P (Expansion.pi (fun _ : I => expansion.{u, v} source))
      (Expansion.pi (fun _ : I => expansion.{u, v} source)) := by
  classical
  let accepting : Predomain.{u, v} (Source.ofMeasurable source) :=
    discrete (Space.unrestricted (Source.ofMeasurable source) PEmpty.{v + 1})
  let accepts : Predomain.{u, v} (Source.ofMeasurable source) → Prop :=
    fun D => D.space.Random (fun seed => (empty ⟨seed⟩).elim)
  let output : Predomain.{u, v} (Source.ofMeasurable source) →
      Predomain.{u, v} (Source.ofMeasurable source) :=
    fun D => if accepts D then initial (Source.ofMeasurable source) else accepting
  have void : ∀ D, (output D).space.Carrier → False := by
    intro D point
    by_cases accepted : accepts D
    · rw [show output D = initial _ from ite_eq_left accepted] at point
      exact point.elim
    · rw [show output D = accepting from ite_eq_right accepted] at point
      exact point.elim
  have collapse : ∀ {X : Type v} (left right : Ω → X), left = right :=
    fun _ _ => funext (fun seed => (empty ⟨seed⟩).elim)
  have transport : ∀ {D E : Predomain.{u, v} (Source.ofMeasurable source)} (_ : Hom D E)
      (plot : Ω → D.space.Carrier) (target : Ω → E.space.Carrier),
      D.space.Random plot → E.space.Random target := by
    intro D E morphism plot target accepted
    rw [← collapse (fun seed => morphism (plot seed)) target]
    exact morphism.val.map_random accepted
  have output_accepts : ∀ D, accepts (output D) ↔ ¬ accepts D := by
    intro D
    by_cases accepted : accepts D
    · rw [show output D = initial _ from ite_eq_left accepted]
      exact ⟨False.elim, fun rejected => (rejected accepted).elim⟩
    · rw [show output D = accepting from ite_eq_right accepted]
      exact ⟨fun _ => accepted, fun _ => True.intro⟩
  have unique : ∀ {D E : Predomain.{u, v} (Source.ofMeasurable source)}
      (_ : D.space.Carrier → False) (left right : Hom D E), left = right :=
    fun absurd _ _ => Hom.ext (fun point => (absurd point).elim)
  let between : ∀ {D E : Predomain.{u, v} (Source.ofMeasurable source)},
      (accepts (output D) → accepts (output E)) → Hom (output D) (output E) :=
    fun {D} {_} carry => ⟨⟨fun point => (void D point).elim, fun {plot} accepted =>
        transport (Hom.identity _) _ _ (carry (transport (Hom.identity _) plot _ accepted))⟩,
      ⟨fun {lower} _ => (void D lower).elim, fun chain _ => (void D (chain 0)).elim⟩⟩
  let objects := fun (object : ((PObj × (I → Predomain.{u, v} (Source.ofMeasurable source))) ×
      (PObj × (I → Predomain.{u, v} (Source.ofMeasurable source))))) (index : I) =>
    output (object.1.2 index)
  exact
    { total :=
        { obj := objects
          map := fun {source target} morphism index =>
            between (D := source.1.2 index) (E := target.1.2 index) (fun accepted =>
              (output_accepts _).mpr (fun negative => (output_accepts _).mp accepted
                (transport (morphism.1.2 index) _ _ negative)))
          map_identity := fun object => funext (fun index => unique (void _) _ _)
          map_comp := fun _ _ => funext (fun index => unique (void _) _ _) }
      expanded :=
        { obj := objects
          map := fun _ index => Hom.constant _ (lift _) (Sum.inl ())
          map_identity := fun object => funext (fun index => unique (void _) _ _)
          map_comp := fun _ _ => funext (fun index => unique (void _) _ _) }
      locallyContinuous := fun _ _ => CPO.Continuous.constant _ _ _
      coherence := fun object =>
        { hom := fun index => Hom.identity _
          inv := fun index => Hom.identity _
          inv_hom := funext (fun index => unique (void _) _ _)
          hom_inv := funext (fun index => unique (void _) _ _) }
      coherence_natural := fun _ => funext (fun index => unique (void _) _ _) }

/-- Over an empty source, an operator on even a single sort can have no total
solution. With `I` a singleton this is `families` at one sort, so `families` and
`solve_predomain` need an inhabited source. With some parameter `a` and some
sort `i`, a total `roll` at `(a, a)` would make `solution (a, a) i` accept the
empty random element exactly when it rejects it. The sort and the parameter are
needed: without either, `TotalSolution` is vacuous. -/
theorem solve_predomain_needs_inhabitant (source : Probability.Measure.Space Ω)
    (empty : ¬ Nonempty Ω) (I : Type w) [Nonempty I] {PObj : Type x} [Nonempty PObj]
    (P : Expansion.{x, y, z} PObj) :
    ¬ ∃ (solution : MixedVariance P.expanded
          (Expansion.pi (fun _ : I => expansion.{u, v} source)).expanded)
        (roll : ∀ parameter : PObj × PObj,
          (Expansion.pi (fun _ : I => expansion.{u, v} source)).expanded.Iso
            ((complement source empty I P).applied parameter
              (solution.obj (parameter.2, parameter.1)) (solution.obj parameter))
            (solution.obj parameter)),
      (complement source empty I P).TotalSolution solution roll := by
  classical
  rintro ⟨solution, roll, -, rollTotal⟩
  obtain ⟨parameter⟩ := ‹Nonempty PObj›
  obtain ⟨index⟩ := ‹Nonempty I›
  obtain ⟨iso, -⟩ := rollTotal (parameter, parameter)
  have collapse : ∀ {X : Type v} (left right : Ω → X), left = right :=
    fun _ _ => funext (fun seed => (empty ⟨seed⟩).elim)
  have transport : ∀ {D E : Predomain.{u, v} (Source.ofMeasurable source)} (_ : Hom D E)
      (plot : Ω → D.space.Carrier) (target : Ω → E.space.Carrier),
      D.space.Random plot → E.space.Random target := by
    intro D E morphism plot target accepted
    rw [← collapse (fun seed => morphism (plot seed)) target]
    exact morphism.val.map_random accepted
  let D := solution.obj (parameter, parameter) index
  let accepting : Predomain.{u, v} (Source.ofMeasurable source) :=
    discrete (Space.unrestricted (Source.ofMeasurable source) PEmpty.{v + 1})
  have forward := transport
    (D := if D.space.Random (fun seed => (empty ⟨seed⟩).elim) then
      initial (Source.ofMeasurable source) else accepting) (E := D)
    (iso.hom index) (fun seed => (empty ⟨seed⟩).elim) (fun seed => (empty ⟨seed⟩).elim)
  have backward := transport (D := D)
    (E := if D.space.Random (fun seed => (empty ⟨seed⟩).elim) then
      initial (Source.ofMeasurable source) else accepting)
    (iso.inv index) (fun seed => (empty ⟨seed⟩).elim) (fun seed => (empty ⟨seed⟩).elim)
  by_cases accepted : D.space.Random (fun seed => (empty ⟨seed⟩).elim)
  · have rejected := backward accepted
    rw [ite_eq_left accepted] at rejected
    exact rejected
  · rw [ite_eq_right accepted] at forward
    exact accepted (forward True.intro)

/-! ### `1 + (ℕ ⇒ X)` does not preserve the colimit of its initial sequence -/

section Branching

set_option hygiene false in
set_option quotPrecheck false in
/-- The nullary product, the unit predomain at carrier universe `v`. -/
local notation "unit" =>
  Predomain.pi (fun index : PEmpty.{v + 1} => PEmpty.elim (C := Predomain.{u, v} _) index)

set_option hygiene false in
set_option quotPrecheck false in
/-- The natural numbers at carrier universe `v`, a sum of points: ordered by
equality, whose random elements are the tag plots generated by `SigmaRandom`. -/
local notation "ℕ" => Predomain.sigma (fun _ : ULift.{v} Nat => unit)

/-- The total functor `X ↦ 1 + (ℕ ⇒ X)`: a leaf, or a node with a child for
every natural number. -/
noncomputable def branching (source : Source Ω) :
    OrderFunctor (totalCategory.{u, v} source) (totalCategory.{u, v} source) where
  obj := fun X => Predomain.sigma (fun tag : ULift.{v} Bool => cond tag.down (exponential ℕ X) unit)
  map := fun {X Y} morphism => sigmaMap (fun tag => Bool.rec
    (motive := fun bit => Hom (cond bit (exponential ℕ X) unit) (cond bit (exponential ℕ Y) unit))
    (Hom.identity _) (curry (Hom.comp morphism (evaluate ℕ X))) tag.down)
  map_identity := fun X => Hom.ext (fun point => by
    obtain ⟨⟨_ | _⟩, _⟩ := point
    · rfl
    · exact congrArg (Sigma.mk _) (Hom.ext (D := ℕ) (E := X) (fun _ => rfl)))
  map_comp := fun {_ _ third} _ _ => Hom.ext (fun point => by
    obtain ⟨⟨_ | _⟩, _⟩ := point
    · rfl
    · exact congrArg (Sigma.mk _) (Hom.ext (D := ℕ) (E := third) (fun _ => rfl)))

namespace Branching

/-- Trees with leaves and nodes with a child for every natural number. -/
private inductive Tree : Type v
  | leaf : Tree
  | node : (ULift.{v} Nat → Tree) → Tree

/-- `Bounded n tree`: `tree` has height less than `n`, where a leaf has height
`0`. -/
private def Tree.Bounded : Nat → Tree → Prop
  | 0, _ => False
  | _ + 1, .leaf => True
  | depth + 1, .node children => ∀ index, Tree.Bounded depth (children index)

private theorem Tree.Bounded.succ : ∀ {depth : Nat} {tree : Tree.{v}}, tree.Bounded depth →
    tree.Bounded (depth + 1)
  | 0, _, bounded => bounded.elim
  | _ + 1, .leaf, _ => True.intro
  | _ + 1, .node _, bounded => fun index => Tree.Bounded.succ (bounded index)

/-- The tree of height `height` that repeats the same child at every index. -/
private def tower : Nat → Tree.{v}
  | 0 => .leaf
  | height + 1 => .node (fun _ => tower height)

private theorem tower_bounded : ∀ height, (tower.{v} height).Bounded (height + 1)
  | 0 => True.intro
  | height + 1 => fun _ => tower_bounded height

private theorem tower_unbounded : ∀ height, ¬ (tower.{v} height).Bounded height
  | 0 => fun bounded => bounded
  | height + 1 => fun bounded => tower_unbounded height (bounded ⟨0⟩)

variable (source : Source Ω)
  (start : Hom (initial source) ((branching.{u, v} source).obj (initial source)))

/-- The stages `F^n 0` of the initial sequence. -/
private noncomputable abbrev stage : Nat → Predomain.{u, v} source :=
  (OrderCategory.initialSequence (branching source) (initial source) start).obj

/-- The tree a stage point denotes. -/
private noncomputable def treeOf : (depth : Nat) → (stage source start depth).space.Carrier → Tree.{v}
  | 0, point => PEmpty.elim point
  | depth + 1, point => Bool.rec
      (motive := fun bit =>
        (cond bit (exponential ℕ (stage source start depth)) unit).space.Carrier → Tree.{v})
      (fun _ => .leaf)
      (fun children => .node (fun index =>
        treeOf depth (children.val.toFun ⟨index, fun empty => empty.elim⟩)))
      point.1.down point.2

private theorem treeOf_bounded (depth : Nat) (point : (stage source start depth).space.Carrier) :
    (treeOf source start depth point).Bounded depth := by
  induction depth with
  | zero => exact PEmpty.elim point
  | succ depth previous =>
      obtain ⟨⟨_ | _⟩, _⟩ := point
      · exact True.intro
      · exact fun _ => previous _

private theorem treeOf_surjective (depth : Nat) (tree : Tree.{v}) (bounded : tree.Bounded depth) :
    ∃ point, treeOf source start depth point = tree := by
  induction depth generalizing tree with
  | zero => exact bounded.elim
  | succ depth previous =>
      cases tree with
      | leaf => exact ⟨⟨⟨false⟩, fun empty => empty.elim⟩, rfl⟩
      | node children =>
          have chosen := fun index => previous (children index) (bounded index)
          exact ⟨⟨⟨true⟩, sigmaCopair (fun index =>
              Hom.constant unit (stage source start depth) (Classical.choose (chosen index)))⟩,
            congrArg Tree.node (funext (fun index => Classical.choose_spec (chosen index)))⟩

private theorem treeOf_injective (depth : Nat) (left right : (stage source start depth).space.Carrier)
    (same : treeOf source start depth left = treeOf source start depth right) : left = right := by
  induction depth with
  | zero => exact PEmpty.elim left
  | succ depth previous =>
      obtain ⟨⟨_ | _⟩, leftValue⟩ := left <;> obtain ⟨⟨_ | _⟩, rightValue⟩ := right
      · exact congrArg (Sigma.mk _) (funext (fun empty => empty.elim))
      · cases same
      · cases same
      · have children := Tree.node.inj same
        refine congrArg (Sigma.mk _) (Hom.ext (fun point => ?_))
        obtain ⟨index, empty⟩ := point
        have : empty = fun empty => empty.elim := funext (fun empty => empty.elim)
        subst this
        exact previous _ _ (congrFun children index)

private theorem treeOf_step (depth : Nat) (point : (stage source start depth).space.Carrier) :
    treeOf source start (depth + 1)
        ((OrderCategory.initialSequence (branching source) (initial source) start).step depth point) =
      treeOf source start depth point := by
  induction depth with
  | zero => exact PEmpty.elim point
  | succ depth previous =>
      obtain ⟨⟨_ | _⟩, value⟩ := point
      · rfl
      · exact congrArg Tree.node (funext (fun _ => previous _))

/-- The stages are ordered by equality. -/
private theorem stage_discrete (depth : Nat) (left right : (stage source start depth).space.Carrier)
    (below : (stage source start depth).order.le left right) : left = right := by
  induction depth with
  | zero => exact PEmpty.elim left
  | succ depth previous =>
      obtain ⟨tag, leftValue⟩ := left
      obtain ⟨tag', rightValue⟩ := right
      obtain ⟨same, below⟩ := below
      cases same
      obtain ⟨_ | _⟩ := tag
      · exact congrArg (Sigma.mk _) (funext (fun empty => empty.elim))
      · exact congrArg (Sigma.mk _) (Hom.ext (fun point => previous _ _ (below point)))

/-- The union of the stages: trees of bounded height, ordered by equality, with
the random elements generated by the stages' random elements. -/
private noncomputable def apex : Predomain.{u, v} source where
  space :=
    { Carrier := {tree : Tree.{v} // ∃ depth, tree.Bounded depth}
      Random := RandomClosure source (CPO.discrete _) (fun family =>
        ∃ (depth : Nat) (plot : Ω → (stage source start depth).space.Carrier),
          (stage source start depth).space.Random plot ∧
            family = fun seed => ⟨treeOf source start depth (plot seed), depth,
              treeOf_bounded source start depth (plot seed)⟩)
      constant := fun point => by
        obtain ⟨tree, depth, bounded⟩ := point
        obtain ⟨preimage, rfl⟩ := treeOf_surjective source start depth tree bounded
        exact RandomClosure.generator
          ⟨depth, fun _ => preimage, (stage source start depth).space.constant preimage, rfl⟩
      reparam := fun measurable accepted => RandomClosure.reparam measurable accepted
      piecewise := fun partition accepted => RandomClosure.piecewise partition accepted }
  order := CPO.discrete _
  random_sup := fun _ increasing accepted => RandomClosure.sup increasing accepted

/-- The inclusion of a stage. -/
private noncomputable def leg (depth : Nat) : Hom (stage source start depth) (apex source start) :=
  ⟨⟨fun point => ⟨treeOf source start depth point, depth, treeOf_bounded source start depth point⟩,
      fun {plot} accepted => RandomClosure.generator ⟨depth, plot, accepted, rfl⟩⟩,
    { monotone := fun {left right} below => by
        obtain rfl := stage_discrete source start depth left right below
        rfl
      preserves := fun chain increasing => by
        rw [← stage_discrete source start depth _ _
          ((stage source start depth).order.below_sup chain increasing 0)]
        rfl }⟩

private noncomputable def cocone :
    (OrderCategory.initialSequence (branching.{u, v} source) (initial source) start).Cocone where
  apex := apex source start
  leg := leg source start
  compatible := fun depth => Hom.ext (fun point => Subtype.ext (treeOf_step source start depth point))

private theorem isColimit : (cocone source start).IsColimit := by
  intro other
  have iterate : ∀ depth extra (point : (stage source start depth).space.Carrier),
      ∃ later : (stage source start (depth + extra)).space.Carrier,
        treeOf source start (depth + extra) later = treeOf source start depth point ∧
          other.leg (depth + extra) later = other.leg depth point := by
    intro depth extra
    induction extra with
    | zero => exact fun point => ⟨point, rfl, rfl⟩
    | succ extra previous =>
        intro point
        obtain ⟨later, tree, value⟩ := previous point
        exact ⟨(OrderCategory.initialSequence (branching source) (initial source) start).step
            (depth + extra) later,
          (treeOf_step source start (depth + extra) later).trans tree,
          (congrArg (fun map => map.val.toFun later) (other.compatible (depth + extra))).trans value⟩
  have agree : ∀ depth depth' (left : (stage source start depth).space.Carrier)
      (right : (stage source start depth').space.Carrier),
      treeOf source start depth left = treeOf source start depth' right →
        other.leg depth left = other.leg depth' right := by
    intro depth depth' left right same
    rcases Nat.le_total depth depth' with below | above
    · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le below
      obtain ⟨later, tree, value⟩ := iterate depth extra left
      rw [← value, treeOf_injective source start (depth + extra) later right (tree.trans same)]
    · obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le above
      obtain ⟨later, tree, value⟩ := iterate depth' extra right
      rw [← value, treeOf_injective source start (depth' + extra) left later (same.trans tree.symm)]
  have represented : ∀ point : (apex source start).space.Carrier,
      ∃ depth, ∃ preimage : (stage source start depth).space.Carrier,
        treeOf source start depth preimage = point.1 := fun point =>
    ⟨_, treeOf_surjective source start _ point.1 (Classical.choose_spec point.2)⟩
  let mediate : (apex source start).space.Carrier → other.apex.space.Carrier := fun point =>
    other.leg (Classical.choose (represented point))
      (Classical.choose (Classical.choose_spec (represented point)))
  have mediate_leg : ∀ depth point, mediate (leg source start depth point) = other.leg depth point :=
    fun depth point => agree _ _ _ _
      (Classical.choose_spec (Classical.choose_spec (represented (leg source start depth point))))
  refine ⟨⟨⟨mediate, fun {plot} accepted => ?_⟩, CPO.continuous_from_discrete _ mediate⟩,
    fun depth => Hom.ext (fun point => mediate_leg depth point),
    fun another restricts => Hom.ext (fun point => ?_)⟩
  · refine RandomClosure.lift other.apex (CPO.continuous_from_discrete _ mediate) ?_ accepted
    rintro _ ⟨depth, plot, plotRandom, rfl⟩
    exact (congrArg other.apex.space.Random
      (funext (fun seed => mediate_leg depth (plot seed)))).mpr ((other.leg depth).val.map_random plotRandom)
  · obtain ⟨tree, depth, bounded⟩ := point
    obtain ⟨preimage, rfl⟩ := treeOf_surjective source start depth tree bounded
    exact (congrArg (fun map => map.val.toFun preimage) (restricts depth)).trans
      (mediate_leg depth preimage).symm

end Branching

/-- `X ↦ 1 + (ℕ ⇒ X)` does not preserve the colimit of its initial sequence
(Pro §3.1). The colimit of `0 → F 0 → F² 0 → …` exists over every source: the
trees of bounded height, ordered by equality, with random elements generated
by the stages'. The image cocone is not a colimit: a colimit would make the
comparison `F U → U` invertible, but the node whose `n`-th child has height `n`
is a point of `F U` in the image of no stage. This is a failure of
`ω`-colimit preservation, a property distinct from local continuity, which is
not stated here. -/
theorem branching_not_omega_cocontinuous (source : Source Ω)
    (start : Hom (initial source) ((branching.{u, v} source).obj (initial source))) :
    ∃ cocone : (OrderCategory.initialSequence (branching.{u, v} source) (initial source) start).Cocone,
      cocone.IsColimit ∧ ¬ (cocone.map (branching source)).IsColimit := by
  refine ⟨Branching.cocone source start, Branching.isColimit source start, fun imageColimit => ?_⟩
  obtain ⟨comparison, comparison_leg, -⟩ := imageColimit
    ⟨Branching.apex source start, fun depth => Branching.leg source start (depth + 1),
      fun depth => (Branching.cocone source start).compatible (depth + 1)⟩
  obtain ⟨back, back_leg, -⟩ := Branching.isColimit source start
    ⟨(branching source).obj (Branching.apex source start), fun depth => match depth with
        | 0 => Hom.comp ((branching source).map (Branching.leg source start 0)) start
        | depth + 1 => (branching source).map (Branching.leg source start depth),
      fun depth => match depth with
        | 0 => rfl
        | depth + 1 => ((branching source).map_comp _ _).symm.trans
            (congrArg (branching source).map ((Branching.cocone source start).compatible depth))⟩
  obtain ⟨_, -, unique⟩ := imageColimit ((Branching.cocone source start).map (branching source))
  have roundTrip : Hom.comp back comparison = Hom.identity _ :=
    (unique _ (fun depth => ((totalCategory source).comp_assoc _ _ _).trans
      ((congrArg (Hom.comp back) (comparison_leg depth)).trans (back_leg (depth + 1))))).trans
      (unique _ (fun depth => (totalCategory source).identity_left _)).symm
  let children : Hom ℕ (Branching.apex source start) := sigmaCopair (fun index =>
    Hom.constant _ (Branching.apex source start)
      ⟨Branching.tower index.down, index.down + 1, Branching.tower_bounded index.down⟩)
  let unbounded : ((branching source).obj (Branching.apex source start)).space.Carrier :=
    ⟨⟨true⟩, children⟩
  obtain ⟨depth, bounded⟩ := (comparison unbounded).2
  obtain ⟨point, image⟩ := Branching.treeOf_surjective source start (depth + 1)
    (comparison unbounded).1 bounded.succ
  have returned : (branching source).map (Branching.leg source start depth) point = unbounded :=
    (congrArg (fun map => map.val.toFun point) (back_leg (depth + 1))).symm.trans
      ((congrArg back (Subtype.ext image)).trans
        (congrArg (fun map => map.val.toFun unbounded) roundTrip))
  obtain ⟨⟨_ | _⟩, value⟩ := point
  · exact Bool.false_ne_true (congrArg (fun point => point.1.down) returned)
  · have values := eq_of_heq (Sigma.mk.inj returned).2
    have reached : Branching.treeOf source start depth (value.val.toFun ⟨⟨depth⟩, fun empty => empty.elim⟩) =
        Branching.tower depth :=
      congrArg (fun map => (map.val.toFun ⟨⟨depth⟩, fun empty => empty.elim⟩).1) values
    exact Branching.tower_unbounded depth
      (reached ▸ Branching.treeOf_bounded source start depth _)

end Branching

end

end Probability.QuasiBorel.Domain.Predomain
