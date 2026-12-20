module

public import Init.Data.List.FinRange
public import Probability.Algebra.Sum
public import Probability.FiniteEnumeration
public import RePPL.Ch.Syntax.Core
meta import Trust.Claim

@[expose] public section

/-! Finite index sets of tensor shapes.

`Shape.Index` is a nested product of `Fin` extents, so it is finite, its
equality is decidable, and a predicate over it is decidable. Three
interpretations need the same three facts about it, and each builds a product
over the same index set in a different effect: `Option` for finite values,
`Option` of a finite measure for the finite output graph, `Table` for finite
producers, and `List` for enumerating the inhabitants of a tensor type. One
`product` fold serves all four, and `product_map` transports a result from one
effect to another through any operation that respects `pure` and `bind`.

Every recursion here is structural in a shape or an extent, so the work is
bounded by the shape literal and a closed program reduces by `rfl`.
-/

set_option autoImplicit false

namespace RePPL.Ch

namespace Shape

/-! ### Deciding over an index -/

/-- Decide a predicate at every index of a shape. Each case rebuilds the
decision rather than transporting it, so a closed instance still reduces in the
kernel. -/
def _root_.RePPL.Ch.Syntax.Type.Shape.decideForall :
    {shape : Syntax.Type.Shape} →
      (motive : Syntax.Type.Shape.Index shape → Prop) →
      [∀ index, Decidable (motive index)] →
      Decidable (∀ index, motive index)
  | [], _, decidable =>
      match decidable () with
      | isTrue holds => isTrue fun _ => holds
      | isFalse refutes => isFalse fun holds => refutes (holds ())
  | _ :: rest, motive, decidable =>
      match @Probability.FiniteEnumeration.decideForallFin _
          (fun coordinate => ∀ index : Syntax.Type.Shape.Index rest, motive (coordinate, index))
          (fun coordinate =>
            @decideForall rest (fun index => motive (coordinate, index))
              fun index => decidable (coordinate, index)) with
      | isTrue holds => isTrue fun index => holds index.1 index.2
      | isFalse refutes =>
          isFalse fun holds => refutes fun coordinate index => holds (coordinate, index)

instance _root_.RePPL.Ch.Syntax.Type.Shape.instDecidableEqIndex (shape : Syntax.Type.Shape) :
    DecidableEq (Syntax.Type.Shape.Index shape) :=
  Syntax.Type.Shape.decideEq shape

/-- A tensor carrier over a decidable element type has decidable equality,
because equality at every index decides it. -/
instance _root_.RePPL.Ch.Syntax.Type.Shape.instDecidableEqTensor {α : Type} [DecidableEq α]
    (shape : Syntax.Type.Shape) : DecidableEq (Syntax.Type.Shape.Index shape → α) :=
  fun left right =>
    match Syntax.Type.Shape.decideForall (shape := shape) (fun index => left index = right index) with
    | isTrue holds => isTrue (funext holds)
    | isFalse refutes => isFalse fun equal => refutes fun index => congrFun equal index

/-- Index and tensor values that `Ty.denote` spells compare by the same
decisions; instance search does not unfold `Ty.denote`. -/
instance _root_.RePPL.Ch.Syntax.Type.Ty.indexDecidableEq {base : Syntax.Core.Base}
    {shape : Syntax.Type.Shape} : DecidableEq ((Syntax.Type.Ty.index shape).denote base) :=
  inferInstanceAs (DecidableEq (Syntax.Type.Shape.Index shape))

instance _root_.RePPL.Ch.Syntax.Type.Ty.tensorDecidableEq {base : Syntax.Core.Base}
    {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty} [DecidableEq (element.denote base)] :
    DecidableEq ((Syntax.Type.Ty.tensor shape element).denote base) :=
  inferInstanceAs (DecidableEq (Syntax.Type.Shape.Index shape → element.denote base))

/-! ### Enumerating the index set -/

/-- The enumeration is complete. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.mem_enumerate :
    (shape : Syntax.Type.Shape) →
      (index : Syntax.Type.Shape.Index shape) →
      index ∈ Syntax.Type.Shape.enumerate shape
  | [], _ => List.Mem.head _
  | _ :: rest, index => by
      refine List.mem_flatMap.mpr ⟨index.1, List.mem_finRange index.1, ?_⟩
      exact List.mem_map.mpr ⟨index.2, mem_enumerate rest index.2, rfl⟩

/-- The number of tensor coordinates is the product of its dimensions.
The proof is structural in the shape, without enumerating its coordinates. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.length_enumerate :
    (shape : Syntax.Type.Shape) → (Syntax.Type.Shape.enumerate shape).length = shape.foldr Nat.mul 1
  | [] => rfl
  | extent :: rest => by
      have flat : ∀ coordinates : List (Fin extent),
          (coordinates.flatMap fun coordinate =>
              (Syntax.Type.Shape.enumerate rest).map fun index => (coordinate, index)).length =
            coordinates.length * (Syntax.Type.Shape.enumerate rest).length := by
        intro coordinates
        induction coordinates with
        | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul]
        | cons coordinate coordinates ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih,
              Nat.add_mul, Nat.one_mul]
            exact Nat.add_comm _ _
      rw [Syntax.Type.Shape.enumerate, flat, List.length_finRange, length_enumerate rest]
      rfl

/-- Positive dimensions give a nonempty coordinate set. This uses the product
law rather than asking the kernel to materialize a fixed enumeration. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.enumerate_positive
    (shape : Syntax.Type.Shape) (positive : ∀ extent ∈ shape, 0 < extent) :
    0 < (Syntax.Type.Shape.enumerate shape).length := by
  rw [Syntax.Type.Shape.length_enumerate]
  induction shape with
  | nil => exact Nat.zero_lt_one
  | cons extent rest ih =>
      exact Nat.mul_pos (positive extent (List.Mem.head rest))
        (ih fun dimension member => positive dimension (List.Mem.tail extent member))

/-- A shape's enumeration names each index once. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Shape.enumerate_nodup :
    (shape : Syntax.Type.Shape) → (Syntax.Type.Shape.enumerate shape).Nodup
  | [] => List.pairwise_singleton _ _
  | extent :: rest => by
      refine List.pairwise_flatMap.mpr ⟨fun _ _ => ?_, ?_⟩
      · exact List.pairwise_map.mpr
          ((enumerate_nodup rest).imp fun different same => different (congrArg Prod.snd same))
      · refine (Probability.Relation.List.finRange_nodup extent).imp fun different => ?_
        intro first firstMember second secondMember same
        obtain ⟨_, _, firstEqual⟩ := List.mem_map.mp firstMember
        obtain ⟨_, _, secondEqual⟩ := List.mem_map.mp secondMember
        rw [← firstEqual, ← secondEqual] at same
        exact different (congrArg Prod.fst same)

/-- A fold whose step and unit are an additive law record's addition and zero is
the record's sum over the enumeration. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.fold_eq_listSum {α : Type}
    {shape : Syntax.Type.Shape} (laws : Probability.Algebra.AdditiveCommutativeMonoidLaws α)
    (tensor : Syntax.Type.Shape.Index shape → α) :
    Syntax.Type.Shape.fold laws.add laws.zero tensor =
      laws.listSum ((Syntax.Type.Shape.enumerate shape).map tensor) :=
  (laws.listSum_map_eq_foldr (Syntax.Type.Shape.enumerate shape) tensor).symm

/-! ### One product fold, four effects -/

/-- Build an extent-indexed product in an effect with `pure` and `bind`. -/
def _root_.RePPL.Ch.Syntax.Type.Shape.finProduct {effect : Type → Type} {α : Type}
    (pure : {β : Type} → β → effect β)
    (bind : {β γ : Type} → effect β → (β → effect γ) → effect γ) :
    (extent : Nat) → (Fin extent → effect α) → effect (Fin extent → α)
  | 0, _ => pure (fun coordinate => coordinate.elim0)
  | _ + 1, family =>
      bind (family 0) fun head =>
        bind (finProduct pure bind _ fun coordinate => family coordinate.succ) fun tail =>
          pure (Probability.Fin.cons (values := fun _ => α) head tail)

/-- Build a shape-indexed product in an effect with `pure` and `bind`. -/
def _root_.RePPL.Ch.Syntax.Type.Shape.product {effect : Type → Type} {α : Type}
    (pure : {β : Type} → β → effect β)
    (bind : {β γ : Type} → effect β → (β → effect γ) → effect γ) :
    (shape : Syntax.Type.Shape) →
      (Syntax.Type.Shape.Index shape → effect α) →
      effect (Syntax.Type.Shape.Index shape → α)
  | [], family => bind (family ()) fun value => pure fun _ => value
  | extent :: rest, family =>
      bind
        (Syntax.Type.Shape.finProduct pure bind extent fun coordinate =>
          product pure bind rest fun index => family (coordinate, index))
        fun table => pure fun index => table index.1 index.2

/-- An operation that respects `pure` and `bind` carries the extent product
from one effect to the other. -/
theorem _root_.RePPL.Ch.Syntax.Type.Shape.finProduct_map {effect other : Type → Type} {α : Type}
    {pure : {β : Type} → β → effect β} {bind : {β γ : Type} → effect β → (β → effect γ) → effect γ}
    {otherPure : {β : Type} → β → other β}
    {otherBind : {β γ : Type} → other β → (β → other γ) → other γ}
    (transport : {β : Type} → effect β → other β)
    (respectsPure : ∀ {β : Type} (value : β), transport (pure value) = otherPure value)
    (respectsBind : ∀ {β γ : Type} (source : effect β) (body : β → effect γ),
      transport (bind source body) = otherBind (transport source) fun value =>
        transport (body value)) :
    (extent : Nat) →
      (family : Fin extent → effect α) →
      transport (Syntax.Type.Shape.finProduct pure bind extent family) =
        Syntax.Type.Shape.finProduct otherPure otherBind extent fun coordinate =>
          transport (family coordinate)
  | 0, _ => respectsPure _
  | extent + 1, family => by
      simp only [Syntax.Type.Shape.finProduct, respectsBind]
      refine congrArg (otherBind (transport (family 0))) (funext fun head => ?_)
      rw [finProduct_map transport respectsPure respectsBind extent fun coordinate =>
        family coordinate.succ]
      exact congrArg (otherBind _) (funext fun tail => respectsPure _)

/-- An operation that respects `pure` and `bind` carries the shape product from
one effect to the other. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.product_map {effect other : Type → Type}
    {α : Type} {pure : {β : Type} → β → effect β}
    {bind : {β γ : Type} → effect β → (β → effect γ) → effect γ}
    {otherPure : {β : Type} → β → other β}
    {otherBind : {β γ : Type} → other β → (β → other γ) → other γ}
    (transport : {β : Type} → effect β → other β)
    (respectsPure : ∀ {β : Type} (value : β), transport (pure value) = otherPure value)
    (respectsBind : ∀ {β γ : Type} (source : effect β) (body : β → effect γ),
      transport (bind source body) = otherBind (transport source) fun value =>
        transport (body value)) :
    (shape : Syntax.Type.Shape) →
      (family : Syntax.Type.Shape.Index shape → effect α) →
      transport (Syntax.Type.Shape.product pure bind shape family) =
        Syntax.Type.Shape.product otherPure otherBind shape fun index => transport (family index)
  | [], family => by
      simp only [Syntax.Type.Shape.product, respectsBind]
      exact congrArg (otherBind _) (funext fun value => respectsPure _)
  | extent :: rest, family => by
      simp only [Syntax.Type.Shape.product, respectsBind]
      rw [Syntax.Type.Shape.finProduct_map transport respectsPure respectsBind extent
          fun coordinate =>
            Syntax.Type.Shape.product pure bind rest fun index => family (coordinate, index)]
      have inner : (fun coordinate =>
            transport
              (Syntax.Type.Shape.product pure bind rest fun index => family (coordinate, index))) =
          fun coordinate =>
            Syntax.Type.Shape.product otherPure otherBind rest fun index =>
              transport (family (coordinate, index)) := funext fun coordinate =>
        product_map transport respectsPure respectsBind rest fun index => family (coordinate, index)
      rw [inner]
      exact congrArg (otherBind _) (funext fun table => respectsPure _)

/-! ### The `Option` product -/

/-- An extent product in `Option` is defined exactly when every coordinate is. -/
theorem _root_.RePPL.Ch.Syntax.Type.Shape.finProduct_some {α : Type} :
    (extent : Nat) →
      (family : Fin extent → Option α) →
      (values : Fin extent → α) →
      (∀ coordinate, family coordinate = some (values coordinate)) →
      Syntax.Type.Shape.finProduct (fun value => some value) Option.bind extent family = some values
  | 0, _, values, _ => congrArg some (funext fun coordinate => coordinate.elim0)
  | extent + 1, family, values, defined => by
      simp only [Syntax.Type.Shape.finProduct, defined 0, Option.bind_some,
        finProduct_some extent (fun coordinate => family coordinate.succ)
          (fun coordinate => values coordinate.succ)
          fun coordinate => defined coordinate.succ]
      refine congrArg some (funext fun coordinate => ?_)
      cases coordinate using Fin.cases <;> rfl

/-- A shape product in `Option` is defined exactly when every index is. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.product_some {α : Type} :
    (shape : Syntax.Type.Shape) →
      (family : Syntax.Type.Shape.Index shape → Option α) →
      (values : Syntax.Type.Shape.Index shape → α) →
      (∀ index, family index = some (values index)) →
      Syntax.Type.Shape.product (fun value => some value) Option.bind shape family = some values
  | [], family, values, defined => by
      simp only [Syntax.Type.Shape.product, defined (), Option.bind_some]
      exact congrArg some (funext fun index => rfl)
  | extent :: rest, family, values, defined => by
      simp only [Syntax.Type.Shape.product, Syntax.Type.Shape.finProduct_some extent
        (fun coordinate => Syntax.Type.Shape.product (fun value => some value) Option.bind rest
          fun index => family (coordinate, index))
        (fun coordinate index => values (coordinate, index))
        (fun coordinate => product_some rest (fun index => family (coordinate, index))
          (fun index => values (coordinate, index)) fun index => defined (coordinate, index)),
        Option.bind_some]
      exact congrArg some (funext fun index => rfl)

/-- An extent product in `Option` that is defined reads back at every
coordinate. -/
theorem _root_.RePPL.Ch.Syntax.Type.Shape.finProduct_eq_some {α : Type} :
    (extent : Nat) →
      {family : Fin extent → Option α} →
      {values : Fin extent → α} →
      Syntax.Type.Shape.finProduct (fun value => some value) Option.bind extent family =
        some values →
      ∀ coordinate, family coordinate = some (values coordinate)
  | 0, _, _, _, coordinate => coordinate.elim0
  | extent + 1, family, values, equal, coordinate => by
      simp only [Syntax.Type.Shape.finProduct] at equal
      cases head : family 0 with
      | none => rw [head] at equal; simp at equal
      | some headValue =>
          rw [head] at equal
          simp only [Option.bind_some] at equal
          cases tail : Syntax.Type.Shape.finProduct (fun value => some value) Option.bind extent
              fun coordinate => family coordinate.succ with
          | none => rw [tail] at equal; simp at equal
          | some tailValues =>
              rw [tail] at equal
              simp only [Option.bind_some, Option.some.injEq] at equal
              subst equal
              cases coordinate using Fin.cases with
              | zero => exact head
              | succ inner => exact finProduct_eq_some extent tail inner

/-- A shape product in `Option` that is defined reads back at every index. -/
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Type.Shape.product_eq_some {α : Type} :
    (shape : Syntax.Type.Shape) →
      {family : Syntax.Type.Shape.Index shape → Option α} →
      {values : Syntax.Type.Shape.Index shape → α} →
      Syntax.Type.Shape.product (fun value => some value) Option.bind shape family = some values →
      ∀ index, family index = some (values index)
  | [], family, values, equal, index => by
      simp only [Syntax.Type.Shape.product] at equal
      cases only : family () with
      | none => rw [only] at equal; simp at equal
      | some value =>
          rw [only] at equal
          simp only [Option.bind_some, Option.some.injEq] at equal
          subst equal
          exact only
  | extent :: rest, family, values, equal, index => by
      simp only [Syntax.Type.Shape.product] at equal
      cases outer : Syntax.Type.Shape.finProduct (fun value => some value) Option.bind extent
          fun coordinate => Syntax.Type.Shape.product (fun value => some value) Option.bind rest
            fun inner => family (coordinate, inner) with
      | none => rw [outer] at equal; simp at equal
      | some table =>
          rw [outer] at equal
          simp only [Option.bind_some, Option.some.injEq] at equal
          subst equal
          exact product_eq_some rest (Syntax.Type.Shape.finProduct_eq_some extent outer index.1)
            index.2

end Shape

end RePPL.Ch
