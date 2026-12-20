module

public import Probability.QuasiBorel.Measurable.Tree
public import Probability.QuasiBorel.Measurable.Induced
meta import Trust.Claim

set_option autoImplicit false

namespace Probability.Tree

@[expose] public section

variable {sorts : Type} {signature : Signature.{0, 0} sorts}
  {Field : (sort : sorts) → signature.Ctor sort → Type}

def depth {sort : sorts} : Tree signature Field sort → Nat :=
  fold (Result := fun _ => Nat) fun _ layer => 1 + (List.ofFn layer.2.2).foldr max 0

@[trust_claim] theorem depth_positive {sort : sorts} (tree : Tree signature Field sort) :
    0 < depth tree := by
  cases tree
  change 0 < 1 + _
  omega

@[trust_claim] theorem depth_branching {sort : sorts} (tree : Tree signature Field sort) :
    depth (branching tree) = depth tree := by
  induction tree with
  | node ctor field children induction =>
      change 1 + (List.ofFn fun index => depth (branching (children index))).foldr max 0 =
        1 + (List.ofFn fun index => depth (children index)).foldr max 0
      rw [funext induction]

private theorem le_max_ofFn : ∀ {length : Nat} (entries : Fin length → Nat) (index : Fin length),
    entries index ≤ (List.ofFn entries).foldr max 0
  | 0, _, index => index.elim0
  | length + 1, entries, index => by
      rw [List.ofFn_succ, List.foldr_cons]
      refine Fin.cases ?_ (fun index => ?_) index
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_max_ofFn (fun index => entries index.succ) index)
          (Nat.le_max_right _ _)

@[trust_claim] theorem depth_child_lt {sort : sorts} (ctor : signature.Ctor sort)
    (field : Field sort ctor)
    (children : (index : Fin (signature.arity sort ctor)) →
      Tree signature Field (signature.childSort sort ctor index))
    (index : Fin (signature.arity sort ctor)) :
    depth (children index) < depth (node ctor field children) := by
  have below := le_max_ofFn (fun index => depth (children index)) index
  change depth (children index) < 1 + (List.ofFn fun index => depth (children index)).foldr max 0
  omega

@[trust_claim] theorem depth_measurable
    (fields : ∀ sort ctor, Measure.Space (Field sort ctor)) (sort : sorts) :
    Measure.MeasurableMap (Measure.Space.tree fields sort) (Measure.Space.discrete Nat) depth := by
  have equal : (depth : Tree signature Field sort → Nat) = fun tree => depth (branching tree) :=
    funext fun tree => (depth_branching tree).symm
  rw [equal]
  intro region _
  exact Measure.TreeSpace.branching_measurable fields sort
    (set := fun form => region (depth form)) trivial

end

end Probability.Tree

namespace Probability.QuasiBorel

public section

variable {sorts Ω : Type} {source : Measure.Space Ω} {signature : Signature.{0, 0} sorts}

@[trust_claim] theorem TreeRandom.measurable_induced
    {fields : ∀ sort, signature.Ctor sort → Space.{0, 0} (Source.ofMeasurable source)} {sort : sorts}
    {random : Ω → (Space.tree fields sort).Carrier}
    (accepted : TreeRandom fields sort random) :
    Measure.MeasurableMap source
      (Measure.Space.tree (fun sort ctor => (fields sort ctor).toMeasurable) sort) random := by
  induction accepted with
  | node ctor field children induction =>
      exact Measure.MeasurableMap.comp
        (Measure.TreeSpace.roll_measurable (fun sort ctor => (fields sort ctor).toMeasurable) _)
        (Measure.MeasurableMap.comp (Measure.MeasurableMap.sigma_mk
          (fun constructor => Measure.Space.product (fields _ constructor).toMeasurable
            (Measure.Space.pi fun index => Measure.Space.tree
              (fun sort ctor => (fields sort ctor).toMeasurable)
              (signature.childSort _ constructor index))) ctor)
          (Measure.Space.pair_measurable (Space.random_measurable field)
            (Measure.Space.pi_measurable induction)))
  | reparam measurable _ induction => exact Measure.MeasurableMap.comp induction measurable
  | piecewise measurable _ induction => exact Measure.MeasurableMap.countable_piecewise measurable induction

@[trust_claim] theorem Space.tree_depth_measurable
    (fields : ∀ sort, signature.Ctor sort → Space.{0, 0} (Source.ofMeasurable source)) (sort : sorts) :
    Measure.MeasurableMap (Space.tree fields sort).toMeasurable (Measure.Space.discrete Nat)
      Tree.depth := by
  apply Space.measurableMap_iff_random.mpr
  intro random accepted
  exact Measure.MeasurableMap.comp (Tree.depth_measurable _ sort) accepted.measurable_induced

end

end Probability.QuasiBorel
