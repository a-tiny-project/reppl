module

public import RePPL.Ch.Carrier.Space
public import RePPL.Ch.Carrier.Stock.Real
public import Probability.Measure.Real.Arithmetic
public import Probability.Measure.Space.SumProduct
meta import Trust.Claim

@[expose] public section

/-! The carriers a reverse-mode gradient is stated over.

A tangent or a cotangent at a primal value lives in the fiber over that value.
The fiber is indexed by the primal's type and by the value itself: a real leaf
carries one real, a product carries its components' fibers, a tensor carries
one fiber per lane, and a sum carries the fiber of the side the value took.
Every other type carries `Unit`.

The leaves follow the forward dual through `Domain.dualPrimal`. A real leaf
whose tangent lane has a primal domain carries one point of the whole line, and
the unit interval, which has none, carries nothing. The real fiber over a
nonnegative value is an ambient carrier. It does not say that every direction
stays in the domain, and a boundary point is excluded, where it is, by the
parameter's encoding and domain.

A `Unit` fiber says that this interface differentiates nothing there. It is
not a claim that the type has no tangent: a list of reals has one, and this
fragment does not carry it. `Fiber.Whole` names the types whose fiber omits
nothing. It gives no Euclidean chart, no admissible neighbourhood and no
inhabited domain. A statement about a gradient asks for those separately.

Tangent and cotangent share the carrier, because every leaf is a real line.
`pairing` is the bilinear form between them. The fiber has no norm here. A
derivative in the full sense is taken on a parameter's flattened coordinates.
That the pairing on the shape equals the coordinate pairing there is an
obligation of the parameter's encoding, and nothing here proves it.

Church has no dependent type, so a fiber is encoded in `fiberTy ty`, which
does not depend on the value. A code over a sum carries its own tag, and
`Fiber.At` says the tags are the value's. The fiber at a value is exactly the
codes at that value. No operation is defined on codes: a code's zero and its
sum need the value's tags.

The fiber's measurable space is the one its encoding induces. Encoding,
decoding, addition, scaling and the pairing are measurable at a fixed primal
value. For a first-order type, `Fiber.At` defines a measurable subset of the
product of the primal and code spaces. A covector that varies with the
parameter can be represented there once its encoded family is proved
measurable and supported on that set. Neither fact about a varying family is
proved here.
-/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Interface

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base RePPL.Ch.Syntax RePPL.Ch.Carrier.Space

/-! ### Lanes -/

/-- The fiber at a real leaf, by the primal domain `Domain.dualPrimal` gives
its tangent lane: one point of the whole line when there is one, and `Unit`
when there is none. -/
def Lane : Option Domain → Type
  | some _ => (Ty.real .all).denote base
  | none => Unit

@[trust_claim] noncomputable def Lane.zero : (lane : Option Domain) → Lane lane
  | some _ => Carrier.Stock.Real.realLift Dedekind.zero
  | none => ()

@[trust_claim] noncomputable def Lane.add :
    {lane : Option Domain} → Lane lane → Lane lane → Lane lane
  | some _, left, right => Carrier.Stock.Real.realLift (Dedekind.add left.val right.val)
  | none, _, _ => ()

@[trust_claim] noncomputable def Lane.scale :
    {lane : Option Domain} → base.real → Lane lane → Lane lane
  | some _, factor, fiber => Carrier.Stock.Real.realLift (Dedekind.mul factor fiber.val)
  | none, _, _ => ()

@[trust_claim] noncomputable def Lane.neg : {lane : Option Domain} → Lane lane → Lane lane
  | some _, fiber => Carrier.Stock.Real.realLift (Dedekind.neg fiber.val)
  | none, _ => ()

@[trust_claim] noncomputable def Lane.pairing :
    {lane : Option Domain} → Lane lane → Lane lane → base.real
  | some _, cotangent, tangent => Dedekind.mul cotangent.val tangent.val
  | none, _, _ => Dedekind.zero

@[trust_claim] theorem Lane.add_comm :
    {lane : Option Domain} → (left right : Lane lane) → Lane.add left right = Lane.add right left
  | some _, left, right =>
      congrArg Carrier.Stock.Real.realLift (Dedekind.add_comm left.val right.val)
  | none, _, _ => rfl

@[trust_claim] theorem Lane.add_assoc :
    {lane : Option Domain} →
      (left middle right : Lane lane) →
      Lane.add (Lane.add left middle) right = Lane.add left (Lane.add middle right)
  | some _, left, middle, right =>
      congrArg Carrier.Stock.Real.realLift (Dedekind.add_assoc left.val middle.val right.val)
  | none, _, _, _ => rfl

@[trust_claim] theorem Lane.add_zero :
    {lane : Option Domain} → (fiber : Lane lane) → Lane.add fiber (Lane.zero lane) = fiber
  | some _, fiber => congrArg Carrier.Stock.Real.realLift (Dedekind.add_zero fiber.val)
  | none, _ => rfl

@[trust_claim] theorem Lane.add_neg :
    {lane : Option Domain} → (fiber : Lane lane) → Lane.add fiber (Lane.neg fiber) = Lane.zero lane
  | some _, fiber => congrArg Carrier.Stock.Real.realLift (Dedekind.add_neg fiber.val)
  | none, _ => rfl

@[trust_claim] theorem Lane.scale_add :
    {lane : Option Domain} →
      (factor : base.real) →
      (left right : Lane lane) →
      Lane.scale factor (Lane.add left right) =
        Lane.add (Lane.scale factor left) (Lane.scale factor right)
  | some _, factor, left, right =>
      congrArg Carrier.Stock.Real.realLift (Dedekind.mul_add factor left.val right.val)
  | none, _, _, _ => rfl

@[trust_claim] theorem Lane.add_scale :
    {lane : Option Domain} →
      (first second : base.real) →
      (fiber : Lane lane) →
      Lane.scale (Dedekind.add first second) fiber =
        Lane.add (Lane.scale first fiber) (Lane.scale second fiber)
  | some _, first, second, fiber =>
      congrArg Carrier.Stock.Real.realLift (Dedekind.add_mul first second fiber.val)
  | none, _, _, _ => rfl

@[trust_claim] theorem Lane.scale_scale :
    {lane : Option Domain} →
      (first second : base.real) →
      (fiber : Lane lane) →
      Lane.scale first (Lane.scale second fiber) = Lane.scale (Dedekind.mul first second) fiber
  | some _, first, second, fiber =>
      congrArg Carrier.Stock.Real.realLift (Dedekind.mul_assoc first second fiber.val).symm
  | none, _, _, _ => rfl

@[trust_claim] theorem Lane.one_scale :
    {lane : Option Domain} → (fiber : Lane lane) → Lane.scale Dedekind.one fiber = fiber
  | some _, fiber => congrArg Carrier.Stock.Real.realLift (Dedekind.one_mul fiber.val)
  | none, _ => rfl

@[trust_claim] theorem Lane.zero_scale :
    {lane : Option Domain} → (fiber : Lane lane) → Lane.scale Dedekind.zero fiber = Lane.zero lane
  | some _, fiber => congrArg Carrier.Stock.Real.realLift (Dedekind.zero_mul fiber.val)
  | none, _ => rfl

@[trust_claim] theorem Lane.scale_zero :
    (lane : Option Domain) →
      (factor : base.real) →
      Lane.scale factor (Lane.zero lane) = Lane.zero lane
  | some _, factor => congrArg Carrier.Stock.Real.realLift (Dedekind.mul_zero factor)
  | none, _ => rfl

@[trust_claim] theorem Lane.pairing_comm :
    {lane : Option Domain} →
      (cotangent tangent : Lane lane) →
      Lane.pairing cotangent tangent = Lane.pairing tangent cotangent
  | some _, cotangent, tangent => Dedekind.mul_comm cotangent.val tangent.val
  | none, _, _ => rfl

@[trust_claim] theorem Lane.pairing_add_left :
    {lane : Option Domain} →
      (left right tangent : Lane lane) →
      Lane.pairing (Lane.add left right) tangent =
        Dedekind.add (Lane.pairing left tangent) (Lane.pairing right tangent)
  | some _, left, right, tangent => Dedekind.add_mul left.val right.val tangent.val
  | none, _, _, _ => (Dedekind.add_zero Dedekind.zero).symm

@[trust_claim] theorem Lane.pairing_scale_left :
    {lane : Option Domain} →
      (factor : base.real) →
      (cotangent tangent : Lane lane) →
      Lane.pairing (Lane.scale factor cotangent) tangent =
        Dedekind.mul factor (Lane.pairing cotangent tangent)
  | some _, factor, cotangent, tangent => Dedekind.mul_assoc factor cotangent.val tangent.val
  | none, factor, _, _ => (Dedekind.mul_zero factor).symm

@[trust_claim] theorem Lane.pairing_zero_left :
    (lane : Option Domain) →
      (tangent : Lane lane) →
      Lane.pairing (Lane.zero lane) tangent = Dedekind.zero
  | some _, tangent => Dedekind.zero_mul tangent.val
  | none, _ => rfl

@[trust_claim] theorem Lane.pairing_ext :
    {lane : Option Domain} →
      (left right : Lane lane) →
      (∀ tangent : Lane lane, Lane.pairing left tangent = Lane.pairing right tangent) →
      left = right
  | some _, left, right, same =>
      Subtype.ext ((Dedekind.mul_one left.val).symm.trans
        ((same (Carrier.Stock.Real.realLift Dedekind.one)).trans (Dedekind.mul_one right.val)))
  | none, _, _, _ => rfl

/-- The Church type of a lane: the whole line, or `Unit`. -/
@[reducible] def laneTy : Option Domain → Ty
  | some _ => .real .all
  | none => .unit

@[trust_claim] theorem laneTy_firstOrder : (lane : Option Domain) → FirstOrder (laneTy lane)
  | some _ => .real .all
  | none => .unit

@[trust_claim] def Lane.encode : {lane : Option Domain} → Lane lane → (laneTy lane).denote base
  | some _, fiber => fiber
  | none, _ => ()

@[trust_claim] def Lane.decode : {lane : Option Domain} → (laneTy lane).denote base → Lane lane
  | some _, code => code
  | none, _ => ()

@[trust_claim] theorem Lane.decode_encode :
    {lane : Option Domain} → (fiber : Lane lane) → Lane.decode (Lane.encode fiber) = fiber
  | some _, _ | none, _ => rfl

@[trust_claim] theorem Lane.encode_decode :
    {lane : Option Domain} →
      (code : (laneTy lane).denote base) →
      Lane.encode (Lane.decode (lane := lane) code) = code
  | some _, _ | none, _ => rfl

/-! ### Fibers -/

/-- The directions at a primal value: one real per real leaf, in the value's
own shape. A sum has the fiber of the side `value` took. A type this interface
does not differentiate has `Unit`. -/
def Fiber : (ty : Ty) → ty.denote base → Type
  | .real domain, _ => Lane domain.dualPrimal
  | .product left right, value => Fiber left value.1 × Fiber right value.2
  | .sum left _, .inl value => Fiber left value
  | .sum _ right, .inr value => Fiber right value
  | .tensor _ element, value => ∀ index, Fiber element (value index)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .thunk _ _, _ | .data _ _ _, _ => Unit

/-- A fiber read as a direction of motion of the primal. -/
abbrev Tangent (ty : Ty) (value : ty.denote base) : Type := Fiber ty value

/-- A fiber read as a linear form on directions, through `pairing`. -/
abbrev Cotangent (ty : Ty) (value : ty.denote base) : Type := Fiber ty value

/-- The zero direction. -/
@[trust_claim] noncomputable def Fiber.zero : (ty : Ty) → (value : ty.denote base) → Fiber ty value
  | .real domain, _ => Lane.zero domain.dualPrimal
  | .product left right, value => (Fiber.zero left value.1, Fiber.zero right value.2)
  | .sum left _, .inl value => Fiber.zero left value
  | .sum _ right, .inr value => Fiber.zero right value
  | .tensor _ element, value => fun index => Fiber.zero element (value index)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .thunk _ _, _ | .data _ _ _, _ => ()

/-- Add two directions at one value, leaf by leaf. -/
@[trust_claim] noncomputable def Fiber.add :
    {ty : Ty} → {value : ty.denote base} → Fiber ty value → Fiber ty value → Fiber ty value
  | .real _, _, left, right => Lane.add left right
  | .product _ _, _, left, right => (Fiber.add left.1 right.1, Fiber.add left.2 right.2)
  | .sum component _, .inl value, left, right =>
      Fiber.add (ty := component) (value := value) left right
  | .sum _ component, .inr value, left, right =>
      Fiber.add (ty := component) (value := value) left right
  | .tensor _ _, _, left, right => fun index => Fiber.add (left index) (right index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => ()

/-- Scale a direction by a real, leaf by leaf. -/
@[trust_claim] noncomputable def Fiber.scale :
    {ty : Ty} → {value : ty.denote base} → base.real → Fiber ty value → Fiber ty value
  | .real _, _, factor, fiber => Lane.scale factor fiber
  | .product _ _, _, factor, fiber => (Fiber.scale factor fiber.1, Fiber.scale factor fiber.2)
  | .sum component _, .inl value, factor, fiber =>
      Fiber.scale (ty := component) (value := value) factor fiber
  | .sum _ component, .inr value, factor, fiber =>
      Fiber.scale (ty := component) (value := value) factor fiber
  | .tensor _ _, _, factor, fiber => fun index => Fiber.scale factor (fiber index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => ()

/-- The opposite direction. -/
@[trust_claim] noncomputable def Fiber.neg :
    {ty : Ty} → {value : ty.denote base} → Fiber ty value → Fiber ty value
  | .real _, _, fiber => Lane.neg fiber
  | .product _ _, _, fiber => (Fiber.neg fiber.1, Fiber.neg fiber.2)
  | .sum component _, .inl value, fiber | .sum _ component, .inr value, fiber =>
      Fiber.neg (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => fun index => Fiber.neg (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => ()

/-- The value of a cotangent on a tangent: the sum, over the real leaves, of
the products of their entries. -/
@[trust_claim] noncomputable def pairing :
    {ty : Ty} → {value : ty.denote base} → Cotangent ty value → Tangent ty value → base.real
  | .real _, _, cotangent, tangent => Lane.pairing cotangent tangent
  | .product _ _, _, cotangent, tangent =>
      Dedekind.add (pairing cotangent.1 tangent.1) (pairing cotangent.2 tangent.2)
  | .sum component _, .inl value, cotangent, tangent =>
      pairing (ty := component) (value := value) cotangent tangent
  | .sum _ component, .inr value, cotangent, tangent =>
      pairing (ty := component) (value := value) cotangent tangent
  | .tensor _ _, _, cotangent, tangent =>
      Shape.fold Dedekind.add Dedekind.zero fun index => pairing (cotangent index) (tangent index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ =>
      Dedekind.zero

/-- The fiber of a tensor that is `fiber` on one lane and zero on the others:
the write that a read of that lane transposes to. -/
@[trust_claim] noncomputable def Fiber.single {shape : Shape} {element : Ty}
    {value : (Ty.tensor shape element).denote base} (index : Shape.Index shape)
    (fiber : Fiber element (value index)) : Fiber (.tensor shape element) value :=
  fun lane =>
    match Shape.decideEq shape index lane with
    | isTrue same => same ▸ fiber
    | isFalse _ => Fiber.zero element (value lane)

/-! ### Sums over lanes -/

export RePPL.Ch.Carrier.Space (congrBoth)

private theorem add_exchange (first second third fourth : base.real) :
    Dedekind.add (Dedekind.add first second) (Dedekind.add third fourth) =
      Dedekind.add (Dedekind.add first third) (Dedekind.add second fourth) :=
  (Dedekind.add_assoc first second (Dedekind.add third fourth)).trans
    ((congrArg (Dedekind.add first) (Dedekind.add_left_comm second third fourth)).trans
      (Dedekind.add_assoc first third (Dedekind.add second fourth)).symm)

private theorem fold_congr {shape : Shape} {left right : Shape.Index shape → base.real}
    (same : ∀ index, left index = right index) :
    Shape.fold Dedekind.add Dedekind.zero left = Shape.fold Dedekind.add Dedekind.zero right :=
  congrArg (Shape.fold Dedekind.add Dedekind.zero) (funext same)

private theorem foldr_add {ι : Type} (left right : ι → base.real) :
    (entries : List ι) →
      entries.foldr
          (fun index total => Dedekind.add (Dedekind.add (left index) (right index)) total)
          Dedekind.zero =
        Dedekind.add
          (entries.foldr (fun index total => Dedekind.add (left index) total) Dedekind.zero)
          (entries.foldr (fun index total => Dedekind.add (right index) total) Dedekind.zero)
  | [] => (Dedekind.add_zero Dedekind.zero).symm
  | index :: rest =>
      (congrArg (Dedekind.add (Dedekind.add (left index) (right index)))
          (foldr_add left right rest)).trans
        (add_exchange _ _ _ _)

private theorem fold_add {shape : Shape} (left right : Shape.Index shape → base.real) :
    Shape.fold Dedekind.add Dedekind.zero (fun index => Dedekind.add (left index) (right index)) =
      Dedekind.add (Shape.fold Dedekind.add Dedekind.zero left)
        (Shape.fold Dedekind.add Dedekind.zero right) :=
  foldr_add left right (Shape.enumerate shape)

private theorem foldr_scale {ι : Type} (factor : base.real) (entry : ι → base.real) :
    (entries : List ι) →
      entries.foldr (fun index total => Dedekind.add (Dedekind.mul factor (entry index)) total)
          Dedekind.zero =
        Dedekind.mul factor
          (entries.foldr (fun index total => Dedekind.add (entry index) total) Dedekind.zero)
  | [] => (Dedekind.mul_zero factor).symm
  | index :: rest =>
      (congrArg (Dedekind.add (Dedekind.mul factor (entry index)))
          (foldr_scale factor entry rest)).trans
        (Dedekind.mul_add factor _ _).symm

private theorem fold_scale {shape : Shape} (factor : base.real)
    (entry : Shape.Index shape → base.real) :
    Shape.fold Dedekind.add Dedekind.zero (fun index => Dedekind.mul factor (entry index)) =
      Dedekind.mul factor (Shape.fold Dedekind.add Dedekind.zero entry) :=
  foldr_scale factor entry (Shape.enumerate shape)

private theorem foldr_zero {ι : Type} :
    (entries : List ι) →
      entries.foldr (fun _ total => Dedekind.add Dedekind.zero total) Dedekind.zero =
        (Dedekind.zero : base.real)
  | [] => rfl
  | _ :: rest =>
      (congrArg (Dedekind.add Dedekind.zero) (foldr_zero rest)).trans
        (Dedekind.add_zero Dedekind.zero)

private theorem fold_zero (shape : Shape) :
    Shape.fold Dedekind.add Dedekind.zero (fun _ : Shape.Index shape => Dedekind.zero) =
      (Dedekind.zero : base.real) :=
  foldr_zero (Shape.enumerate shape)

/-- A sum whose entries vanish off one index is that index's entry, once the
index occurs exactly once. -/
private theorem foldr_single {ι : Type} (entry : ι → base.real) (index : ι)
    (off : ∀ other, other ≠ index → entry other = Dedekind.zero) :
    (entries : List ι) →
      entries.Nodup →
      (index ∈ entries →
          entries.foldr (fun lane total => Dedekind.add (entry lane) total) Dedekind.zero =
            entry index) ∧
        (index ∉ entries →
          entries.foldr (fun lane total => Dedekind.add (entry lane) total) Dedekind.zero =
            Dedekind.zero)
  | [], _ => ⟨fun member => (nomatch member), fun _ => rfl⟩
  | lane :: rest, distinct => by
      have split := List.nodup_cons.mp distinct
      have tail := foldr_single entry index off rest split.2
      refine ⟨fun member => ?_, fun absent => ?_⟩
      · show Dedekind.add (entry lane) _ = entry index
        by_cases same : lane = index
        · subst same
          rw [tail.2 split.1]
          exact Dedekind.add_zero _
        · have inRest : index ∈ rest := by
            cases List.mem_cons.mp member with
            | inl head => exact absurd head.symm same
            | inr later => exact later
          rw [off lane same, tail.1 inRest]
          exact Dedekind.zero_add _
      · show Dedekind.add (entry lane) _ = Dedekind.zero
        have other : lane ≠ index := fun same => absent (List.mem_cons.mpr (Or.inl same.symm))
        have later : index ∉ rest := fun inRest => absent (List.mem_cons_of_mem _ inRest)
        rw [off lane other, tail.2 later]
        exact Dedekind.add_zero _

private theorem fold_single {shape : Shape} (entry : Shape.Index shape → base.real)
    (index : Shape.Index shape) (off : ∀ other, other ≠ index → entry other = Dedekind.zero) :
    Shape.fold Dedekind.add Dedekind.zero entry = entry index :=
  (foldr_single entry index off (Shape.enumerate shape) (Syntax.Shape.enumerate_nodup shape)).1
    (Shape.mem_enumerate shape index)

/-! ### The fiber is a real vector space -/

@[trust_claim] theorem Fiber.add_comm :
    {ty : Ty} →
      {value : ty.denote base} →
      (left right : Fiber ty value) →
      Fiber.add left right = Fiber.add right left
  | .real domain, _, left, right => Lane.add_comm (lane := domain.dualPrimal) left right
  | .product _ _, _, left, right =>
      congrBoth Prod.mk (Fiber.add_comm left.1 right.1) (Fiber.add_comm left.2 right.2)
  | .sum component _, .inl value, left, right =>
      Fiber.add_comm (ty := component) (value := value) left right
  | .sum _ component, .inr value, left, right =>
      Fiber.add_comm (ty := component) (value := value) left right
  | .tensor _ _, _, left, right => funext fun index => Fiber.add_comm (left index) (right index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => rfl

@[trust_claim] theorem Fiber.add_assoc :
    {ty : Ty} →
      {value : ty.denote base} →
      (left middle right : Fiber ty value) →
      Fiber.add (Fiber.add left middle) right = Fiber.add left (Fiber.add middle right)
  | .real domain, _, left, middle, right =>
      Lane.add_assoc (lane := domain.dualPrimal) left middle right
  | .product _ _, _, left, middle, right =>
      congrBoth Prod.mk (Fiber.add_assoc left.1 middle.1 right.1)
        (Fiber.add_assoc left.2 middle.2 right.2)
  | .sum component _, .inl value, left, middle, right =>
      Fiber.add_assoc (ty := component) (value := value) left middle right
  | .sum _ component, .inr value, left, middle, right =>
      Fiber.add_assoc (ty := component) (value := value) left middle right
  | .tensor _ _, _, left, middle, right =>
      funext fun index => Fiber.add_assoc (left index) (middle index) (right index)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => rfl

@[trust_claim] theorem Fiber.add_zero :
    {ty : Ty} →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.add fiber (Fiber.zero ty value) = fiber
  | .real domain, _, fiber => Lane.add_zero (lane := domain.dualPrimal) fiber
  | .product _ _, _, fiber => congrBoth Prod.mk (Fiber.add_zero fiber.1) (Fiber.add_zero fiber.2)
  | .sum component _, .inl value, fiber | .sum _ component, .inr value, fiber =>
      Fiber.add_zero (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => funext fun index => Fiber.add_zero (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

/-- A direction and its opposite cancel. -/
@[trust_claim] theorem Fiber.add_neg :
    {ty : Ty} →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.add fiber (Fiber.neg fiber) = Fiber.zero ty value
  | .real domain, _, fiber => Lane.add_neg (lane := domain.dualPrimal) fiber
  | .product _ _, _, fiber => congrBoth Prod.mk (Fiber.add_neg fiber.1) (Fiber.add_neg fiber.2)
  | .sum component _, .inl value, fiber | .sum _ component, .inr value, fiber =>
      Fiber.add_neg (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => funext fun index => Fiber.add_neg (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

/-- Scaling distributes over a sum of directions. -/
@[trust_claim] theorem Fiber.scale_add :
    {ty : Ty} →
      {value : ty.denote base} →
      (factor : base.real) →
      (left right : Fiber ty value) →
      Fiber.scale factor (Fiber.add left right) =
        Fiber.add (Fiber.scale factor left) (Fiber.scale factor right)
  | .real domain, _, factor, left, right =>
      Lane.scale_add (lane := domain.dualPrimal) factor left right
  | .product _ _, _, factor, left, right =>
      congrBoth Prod.mk (Fiber.scale_add factor left.1 right.1)
        (Fiber.scale_add factor left.2 right.2)
  | .sum component _, .inl value, factor, left, right =>
      Fiber.scale_add (ty := component) (value := value) factor left right
  | .sum _ component, .inr value, factor, left, right =>
      Fiber.scale_add (ty := component) (value := value) factor left right
  | .tensor _ _, _, factor, left, right =>
      funext fun index => Fiber.scale_add factor (left index) (right index)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => rfl

/-- Scaling distributes over a sum of factors. -/
@[trust_claim] theorem Fiber.add_scale :
    {ty : Ty} →
      {value : ty.denote base} →
      (first second : base.real) →
      (fiber : Fiber ty value) →
      Fiber.scale (Dedekind.add first second) fiber =
        Fiber.add (Fiber.scale first fiber) (Fiber.scale second fiber)
  | .real domain, _, first, second, fiber =>
      Lane.add_scale (lane := domain.dualPrimal) first second fiber
  | .product _ _, _, first, second, fiber =>
      congrBoth Prod.mk (Fiber.add_scale first second fiber.1)
        (Fiber.add_scale first second fiber.2)
  | .sum component _, .inl value, first, second, fiber =>
      Fiber.add_scale (ty := component) (value := value) first second fiber
  | .sum _ component, .inr value, first, second, fiber =>
      Fiber.add_scale (ty := component) (value := value) first second fiber
  | .tensor _ _, _, first, second, fiber =>
      funext fun index => Fiber.add_scale first second (fiber index)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => rfl

/-- Two scalings compose to the scaling by the product. -/
@[trust_claim] theorem Fiber.scale_scale :
    {ty : Ty} →
      {value : ty.denote base} →
      (first second : base.real) →
      (fiber : Fiber ty value) →
      Fiber.scale first (Fiber.scale second fiber) = Fiber.scale (Dedekind.mul first second) fiber
  | .real domain, _, first, second, fiber =>
      Lane.scale_scale (lane := domain.dualPrimal) first second fiber
  | .product _ _, _, first, second, fiber =>
      congrBoth Prod.mk (Fiber.scale_scale first second fiber.1)
        (Fiber.scale_scale first second fiber.2)
  | .sum component _, .inl value, first, second, fiber =>
      Fiber.scale_scale (ty := component) (value := value) first second fiber
  | .sum _ component, .inr value, first, second, fiber =>
      Fiber.scale_scale (ty := component) (value := value) first second fiber
  | .tensor _ _, _, first, second, fiber =>
      funext fun index => Fiber.scale_scale first second (fiber index)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => rfl

@[trust_claim] theorem Fiber.one_scale :
    {ty : Ty} →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.scale Dedekind.one fiber = fiber
  | .real domain, _, fiber => Lane.one_scale (lane := domain.dualPrimal) fiber
  | .product _ _, _, fiber => congrBoth Prod.mk (Fiber.one_scale fiber.1) (Fiber.one_scale fiber.2)
  | .sum component _, .inl value, fiber | .sum _ component, .inr value, fiber =>
      Fiber.one_scale (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => funext fun index => Fiber.one_scale (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

/-- Scaling by zero gives the zero direction. -/
@[trust_claim] theorem Fiber.zero_scale :
    {ty : Ty} →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.scale Dedekind.zero fiber = Fiber.zero ty value
  | .real domain, _, fiber => Lane.zero_scale (lane := domain.dualPrimal) fiber
  | .product _ _, _, fiber =>
      congrBoth Prod.mk (Fiber.zero_scale fiber.1) (Fiber.zero_scale fiber.2)
  | .sum component _, .inl value, fiber | .sum _ component, .inr value, fiber =>
      Fiber.zero_scale (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => funext fun index => Fiber.zero_scale (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

/-- Scaling the zero direction gives it back. -/
@[trust_claim] theorem Fiber.scale_zero :
    (ty : Ty) →
      (value : ty.denote base) →
      (factor : base.real) →
      Fiber.scale factor (Fiber.zero ty value) = Fiber.zero ty value
  | .real domain, _, factor => Lane.scale_zero domain.dualPrimal factor
  | .product left right, value, factor =>
      congrBoth Prod.mk (Fiber.scale_zero left value.1 factor)
        (Fiber.scale_zero right value.2 factor)
  | .sum component _, .inl value, factor | .sum _ component, .inr value, factor =>
      Fiber.scale_zero component value factor
  | .tensor _ element, value, factor =>
      funext fun index => Fiber.scale_zero element (value index) factor
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

/-! ### The pairing is bilinear, symmetric and separating -/

@[trust_claim] theorem pairing_comm :
    {ty : Ty} →
      {value : ty.denote base} →
      (cotangent : Cotangent ty value) →
      (tangent : Tangent ty value) →
      pairing cotangent tangent = pairing tangent cotangent
  | .real domain, _, cotangent, tangent =>
      Lane.pairing_comm (lane := domain.dualPrimal) cotangent tangent
  | .product _ _, _, cotangent, tangent =>
      congrBoth Dedekind.add (pairing_comm cotangent.1 tangent.1)
        (pairing_comm cotangent.2 tangent.2)
  | .sum component _, .inl value, cotangent, tangent =>
      pairing_comm (ty := component) (value := value) cotangent tangent
  | .sum _ component, .inr value, cotangent, tangent =>
      pairing_comm (ty := component) (value := value) cotangent tangent
  | .tensor _ _, _, cotangent, tangent =>
      fold_congr fun index => pairing_comm (cotangent index) (tangent index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => rfl

@[trust_claim] theorem pairing_add_left :
    {ty : Ty} →
      {value : ty.denote base} →
      (left right : Cotangent ty value) →
      (tangent : Tangent ty value) →
      pairing (Fiber.add left right) tangent =
        Dedekind.add (pairing left tangent) (pairing right tangent)
  | .real domain, _, left, right, tangent =>
      Lane.pairing_add_left (lane := domain.dualPrimal) left right tangent
  | .product _ _, _, left, right, tangent =>
      (congrBoth Dedekind.add (pairing_add_left left.1 right.1 tangent.1)
          (pairing_add_left left.2 right.2 tangent.2)).trans
        (add_exchange _ _ _ _)
  | .sum component _, .inl value, left, right, tangent =>
      pairing_add_left (ty := component) (value := value) left right tangent
  | .sum _ component, .inr value, left, right, tangent =>
      pairing_add_left (ty := component) (value := value) left right tangent
  | .tensor _ _, _, left, right, tangent =>
      (fold_congr fun index => pairing_add_left (left index) (right index) (tangent index)).trans
        (fold_add _ _)
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => (Dedekind.add_zero Dedekind.zero).symm

@[trust_claim] theorem pairing_add_right {ty : Ty} {value : ty.denote base}
    (cotangent : Cotangent ty value) (left right : Tangent ty value) :
    pairing cotangent (Fiber.add left right) =
      Dedekind.add (pairing cotangent left) (pairing cotangent right) :=
  (pairing_comm cotangent (Fiber.add left right)).trans
    ((pairing_add_left left right cotangent).trans
      (congrBoth Dedekind.add (pairing_comm left cotangent) (pairing_comm right cotangent)))

@[trust_claim] theorem pairing_scale_left :
    {ty : Ty} →
      {value : ty.denote base} →
      (factor : base.real) →
      (cotangent : Cotangent ty value) →
      (tangent : Tangent ty value) →
      pairing (Fiber.scale factor cotangent) tangent =
        Dedekind.mul factor (pairing cotangent tangent)
  | .real domain, _, factor, cotangent, tangent =>
      Lane.pairing_scale_left (lane := domain.dualPrimal) factor cotangent tangent
  | .product _ _, _, factor, cotangent, tangent =>
      (congrBoth Dedekind.add (pairing_scale_left factor cotangent.1 tangent.1)
          (pairing_scale_left factor cotangent.2 tangent.2)).trans
        (Dedekind.mul_add factor _ _).symm
  | .sum component _, .inl value, factor, cotangent, tangent =>
      pairing_scale_left (ty := component) (value := value) factor cotangent tangent
  | .sum _ component, .inr value, factor, cotangent, tangent =>
      pairing_scale_left (ty := component) (value := value) factor cotangent tangent
  | .tensor _ _, _, factor, cotangent, tangent =>
      (fold_congr fun index => pairing_scale_left factor (cotangent index) (tangent index)).trans
        (fold_scale factor _)
  | .unit, _, factor, _, _ | .bool, _, factor, _, _ | .atom, _, factor, _, _
  | .nat, _, factor, _, _ | .index _, _, factor, _, _
  | .arrow _ _, _, factor, _, _ | .thunk _ _, _, factor, _, _ | .data _ _ _, _, factor, _, _ =>
      (Dedekind.mul_zero factor).symm

@[trust_claim] theorem pairing_scale_right {ty : Ty} {value : ty.denote base} (factor : base.real)
    (cotangent : Cotangent ty value) (tangent : Tangent ty value) :
    pairing cotangent (Fiber.scale factor tangent) =
      Dedekind.mul factor (pairing cotangent tangent) :=
  (pairing_comm cotangent (Fiber.scale factor tangent)).trans
    ((pairing_scale_left factor tangent cotangent).trans
      (congrArg (Dedekind.mul factor) (pairing_comm tangent cotangent)))

@[trust_claim] theorem pairing_zero_left :
    (ty : Ty) →
      (value : ty.denote base) →
      (tangent : Tangent ty value) →
      pairing (Fiber.zero ty value) tangent = Dedekind.zero
  | .real domain, _, tangent => Lane.pairing_zero_left domain.dualPrimal tangent
  | .product left right, value, tangent =>
      (congrBoth Dedekind.add (pairing_zero_left left value.1 tangent.1)
          (pairing_zero_left right value.2 tangent.2)).trans
        (Dedekind.add_zero Dedekind.zero)
  | .sum component _, .inl value, tangent | .sum _ component, .inr value, tangent =>
      pairing_zero_left component value tangent
  | .tensor shape element, value, tangent =>
      (fold_congr fun index => pairing_zero_left element (value index) (tangent index)).trans
        (fold_zero shape)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

@[trust_claim] theorem pairing_zero_right {ty : Ty} {value : ty.denote base}
    (cotangent : Cotangent ty value) : pairing cotangent (Fiber.zero ty value) = Dedekind.zero :=
  (pairing_comm cotangent (Fiber.zero ty value)).trans (pairing_zero_left ty value cotangent)

@[trust_claim] theorem Fiber.single_self {shape : Shape} {element : Ty}
    {value : (Ty.tensor shape element).denote base} (index : Shape.Index shape)
    (fiber : Fiber element (value index)) : Fiber.single index fiber index = fiber := by
  unfold Fiber.single
  split
  · rfl
  · next other _ => exact absurd rfl other

@[trust_claim] theorem Fiber.single_other {shape : Shape} {element : Ty}
    {value : (Ty.tensor shape element).denote base} {index lane : Shape.Index shape}
    (other : index ≠ lane) (fiber : Fiber element (value index)) :
    Fiber.single index fiber lane = Fiber.zero element (value lane) := by
  unfold Fiber.single
  split
  · next same _ => exact absurd same other
  · rfl

/-- Pairing with a one-lane tangent reads that lane of the cotangent. -/
@[trust_claim] theorem pairing_single_right {shape : Shape} {element : Ty}
    {value : (Ty.tensor shape element).denote base} (index : Shape.Index shape)
    (cotangent : Cotangent (.tensor shape element) value)
    (tangent : Tangent element (value index)) :
    pairing cotangent (Fiber.single index tangent) = pairing (cotangent index) tangent := by
  show Shape.fold Dedekind.add Dedekind.zero
      (fun lane => pairing (cotangent lane) (Fiber.single index tangent lane)) = _
  rw [fold_single (fun lane => pairing (cotangent lane) (Fiber.single index tangent lane)) index
      (fun lane other => by
        show pairing (cotangent lane) (Fiber.single index tangent lane) = Dedekind.zero
        rw [Fiber.single_other (Ne.symm other)]
        exact pairing_zero_right _)]
  rw [Fiber.single_self]

/-- Pairing a one-lane cotangent reads that lane of the tangent. -/
@[trust_claim] theorem pairing_single_left {shape : Shape} {element : Ty}
    {value : (Ty.tensor shape element).denote base} (index : Shape.Index shape)
    (cotangent : Cotangent element (value index))
    (tangent : Tangent (.tensor shape element) value) :
    pairing (Fiber.single index cotangent) tangent = pairing cotangent (tangent index) :=
  (pairing_comm (Fiber.single index cotangent) tangent).trans
    ((pairing_single_right index tangent cotangent).trans (pairing_comm (tangent index) cotangent))

/-- Two cotangents with the same value on every tangent are equal, so a
covector is determined by the linear form it gives. -/
@[trust_claim] theorem pairing_ext :
    {ty : Ty} →
      {value : ty.denote base} →
      (left right : Cotangent ty value) →
      (∀ tangent : Tangent ty value, pairing left tangent = pairing right tangent) →
      left = right
  | .real domain, _, left, right, same =>
      Lane.pairing_ext (lane := domain.dualPrimal) left right same
  | .product first second, value, left, right, same => by
      have firstEqual : left.1 = right.1 := pairing_ext left.1 right.1 fun tangent => by
        have equal := same (tangent, Fiber.zero second value.2)
        change Dedekind.add (pairing left.1 tangent) (pairing left.2 (Fiber.zero second value.2)) =
          Dedekind.add (pairing right.1 tangent) (pairing right.2 (Fiber.zero second value.2))
          at equal
        rw [pairing_zero_right, pairing_zero_right, Dedekind.add_zero, Dedekind.add_zero] at equal
        exact equal
      have secondEqual : left.2 = right.2 := pairing_ext left.2 right.2 fun tangent => by
        have equal := same (Fiber.zero first value.1, tangent)
        change Dedekind.add (pairing left.1 (Fiber.zero first value.1)) (pairing left.2 tangent) =
          Dedekind.add (pairing right.1 (Fiber.zero first value.1)) (pairing right.2 tangent)
          at equal
        rw [pairing_zero_right, pairing_zero_right, Dedekind.zero_add, Dedekind.zero_add] at equal
        exact equal
      exact Prod.ext firstEqual secondEqual
  | .sum component _, .inl value, left, right, same =>
      pairing_ext (ty := component) (value := value) left right same
  | .sum _ component, .inr value, left, right, same =>
      pairing_ext (ty := component) (value := value) left right same
  | .tensor _ _, _, left, right, same =>
      funext fun index => pairing_ext (left index) (right index) fun tangent => by
        have equal := same (Fiber.single index tangent)
        rw [pairing_single_right, pairing_single_right] at equal
        exact equal
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => rfl

/-! ### The types a fiber covers -/

/-- Types whose fiber omits nothing: every leaf is a real or discrete, under
products, sums and tensors only. A list, a function, a table, a thunk and the
unit interval are not whole, because their fiber is `Unit` while the type may
hold reals. It says nothing about a domain, a chart or a neighbourhood. -/
inductive Fiber.Whole : Ty → Prop where
  | unit : Fiber.Whole .unit
  | bool : Fiber.Whole .bool
  | atom : Fiber.Whole .atom
  | nat : Fiber.Whole .nat
  | index (shape : Shape) : Fiber.Whole (.index shape)
  | real {domain : Domain} (lane : domain.dualPrimal.isSome = true := by decide) :
      Fiber.Whole (.real domain)
  | product {left right : Ty} : Fiber.Whole left → Fiber.Whole right →
      Fiber.Whole (.product left right)
  | sum {left right : Ty} : Fiber.Whole left → Fiber.Whole right → Fiber.Whole (.sum left right)
  | tensor (shape : Shape) {element : Ty} : Fiber.Whole element →
      Fiber.Whole (.tensor shape element)

/-- A whole type has a first-order carrier. -/
@[trust_claim] theorem Fiber.Whole.firstOrder : {ty : Ty} → Fiber.Whole ty → FirstOrder ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .atom => .atom
  | _, .nat => .nat
  | _, .index shape => .index shape
  | _, .real _ => .real _
  | _, .product left right => .product left.firstOrder right.firstOrder
  | _, .sum left right => .sum left.firstOrder right.firstOrder
  | _, .tensor shape element => .tensor shape element.firstOrder

/-- Types with no sum in a position that carries a fiber. Over such a type the
fiber does not depend on the value. A list, a function and a thunk carry `Unit`
whatever they hold, so they are sum-free. -/
inductive SumFree : Ty → Prop where
  | unit : SumFree .unit
  | bool : SumFree .bool
  | atom : SumFree .atom
  | nat : SumFree .nat
  | real (domain : Domain) : SumFree (.real domain)
  | index (shape : Shape) : SumFree (.index shape)
  | product {left right : Ty} : SumFree left → SumFree right → SumFree (.product left right)
  | tensor (shape : Shape) {element : Ty} : SumFree element → SumFree (.tensor shape element)
  | arrow (argument result : Ty) : SumFree (.arrow argument result)
  | data (children : Children) (fields : Fields children) (sort : Nat) :
      SumFree (.data children fields sort)
  | thunk (grade : Grade) (result : Ty) : SumFree (.thunk grade result)

/-- Types built from the reals by products and tensors: the shapes a gradient's
parameter takes. -/
inductive Reals : Ty → Prop where
  | real : Reals (.real .all)
  | product {left right : Ty} : Reals left → Reals right → Reals (.product left right)
  | tensor (shape : Shape) {element : Ty} : Reals element → Reals (.tensor shape element)

@[trust_claim] theorem Reals.whole : {ty : Ty} → Reals ty → Fiber.Whole ty
  | _, .real => .real
  | _, .product left right => .product left.whole right.whole
  | _, .tensor shape element => .tensor shape element.whole

@[trust_claim] theorem Reals.sumFree : {ty : Ty} → Reals ty → SumFree ty
  | _, .real => .real .all
  | _, .product left right => .product left.sumFree right.sumFree
  | _, .tensor shape element => .tensor shape element.sumFree

/-! ### The Church encoding -/

/-- The Church type of a fiber: a real per real leaf, the same products, sums
and tensors, and `Unit` where nothing is differentiated. It does not depend on
the value, so a sum's code carries a tag of its own. -/
@[reducible] def fiberTy : Ty → Ty
  | .real domain => laneTy domain.dualPrimal
  | .product left right => .product (fiberTy left) (fiberTy right)
  | .sum left right => .sum (fiberTy left) (fiberTy right)
  | .tensor shape element => .tensor shape (fiberTy element)
  | .unit | .bool | .atom | .nat | .index _ | .arrow _ _ | .thunk _ _ | .data _ _ _ => .unit

/-- A fiber's Church type is first order, for every type. -/
@[trust_claim] theorem fiberTy_firstOrder : (ty : Ty) → FirstOrder (fiberTy ty)
  | .real domain => laneTy_firstOrder domain.dualPrimal
  | .product left right => .product (fiberTy_firstOrder left) (fiberTy_firstOrder right)
  | .sum left right => .sum (fiberTy_firstOrder left) (fiberTy_firstOrder right)
  | .tensor shape element => .tensor shape (fiberTy_firstOrder element)
  | .unit | .bool | .atom | .nat | .index _ | .arrow _ _ | .thunk _ _ | .data _ _ _ => .unit

/-- A parameter built from reals is its own fiber type, so a covector has the
parameter's own type. -/
@[trust_claim] theorem fiberTy_of_reals : {ty : Ty} → Reals ty → fiberTy ty = ty
  | _, .real => rfl
  | _, .product left right => congrBoth Ty.product (fiberTy_of_reals left) (fiberTy_of_reals right)
  | _, .tensor shape element => congrArg (Ty.tensor shape) (fiberTy_of_reals element)

/-- A fiber as a Church value, with each sum tagged as the primal is. -/
@[trust_claim] def Fiber.encode :
    {ty : Ty} → {value : ty.denote base} → Fiber ty value → (fiberTy ty).denote base
  | .real _, _, fiber => Lane.encode fiber
  | .product _ _, _, fiber => (Fiber.encode fiber.1, Fiber.encode fiber.2)
  | .sum component _, .inl value, fiber =>
      Sum.inl (Fiber.encode (ty := component) (value := value) fiber)
  | .sum _ component, .inr value, fiber =>
      Sum.inr (Fiber.encode (ty := component) (value := value) fiber)
  | .tensor _ _, _, fiber => fun index => Fiber.encode (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => ()

/-- A code sits at `value`: every tag it carries is the tag `value` has
there. -/
def Fiber.At : (ty : Ty) → ty.denote base → (fiberTy ty).denote base → Prop
  | .product left right, value, code => Fiber.At left value.1 code.1 ∧ Fiber.At right value.2 code.2
  | .sum left _, .inl value, .inl code => Fiber.At left value code
  | .sum _ right, .inr value, .inr code => Fiber.At right value code
  | .sum _ _, .inl _, .inr _ | .sum _ _, .inr _, .inl _ => False
  | .tensor _ element, value, code => ∀ index, Fiber.At element (value index) (code index)
  | .real _, _, _
  | .unit, _, _ | .bool, _, _ | .atom, _, _
  | .nat, _, _ | .index _, _, _ | .arrow _ _, _, _
  | .thunk _ _, _, _ | .data _ _ _, _, _ => True

/-- Read a code at `value` back as a fiber. -/
@[trust_claim] def Fiber.decode :
    {ty : Ty} →
      {value : ty.denote base} →
      (code : (fiberTy ty).denote base) →
      Fiber.At ty value code →
      Fiber ty value
  | .real _, _, code, _ => Lane.decode code
  | .product _ _, _, code, agrees => (Fiber.decode code.1 agrees.1, Fiber.decode code.2 agrees.2)
  | .sum component _, .inl value, .inl code, agrees =>
      Fiber.decode (ty := component) (value := value) code agrees
  | .sum _ component, .inr value, .inr code, agrees =>
      Fiber.decode (ty := component) (value := value) code agrees
  | .sum _ _, .inl _, .inr _, agrees | .sum _ _, .inr _, .inl _, agrees => False.elim agrees
  | .tensor _ _, _, code, agrees => fun index => Fiber.decode (code index) (agrees index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => ()

/-- An encoded fiber sits at its own value. -/
@[trust_claim] theorem Fiber.encode_at :
    {ty : Ty} →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.At ty value (Fiber.encode fiber)
  | .product _ _, _, fiber => ⟨Fiber.encode_at fiber.1, Fiber.encode_at fiber.2⟩
  | .sum component _, .inl value, fiber | .sum _ component, .inr value, fiber =>
      Fiber.encode_at (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => fun index => Fiber.encode_at (fiber index)
  | .real _, _, _
  | .unit, _, _ | .bool, _, _ | .atom, _, _
  | .nat, _, _ | .index _, _, _ | .arrow _ _, _, _
  | .thunk _ _, _, _ | .data _ _ _, _, _ => True.intro

/-- Decoding an encoded fiber gives it back. -/
@[trust_claim] theorem Fiber.decode_encode :
    {ty : Ty} →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.decode (Fiber.encode fiber) (Fiber.encode_at fiber) = fiber
  | .real _, _, fiber => Lane.decode_encode fiber
  | .product _ _, _, fiber =>
      congrBoth Prod.mk (Fiber.decode_encode fiber.1) (Fiber.decode_encode fiber.2)
  | .sum component _, .inl value, fiber =>
      Fiber.decode_encode (ty := component) (value := value) fiber
  | .sum _ component, .inr value, fiber =>
      Fiber.decode_encode (ty := component) (value := value) fiber
  | .tensor _ _, _, fiber => funext fun index => Fiber.decode_encode (fiber index)
  | .unit, _, _ | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => rfl

/-- Encoding a decoded code gives it back, so the fiber at a value is exactly
the codes at that value. -/
@[trust_claim] theorem Fiber.encode_decode :
    {ty : Ty} →
      {value : ty.denote base} →
      (code : (fiberTy ty).denote base) →
      (agrees : Fiber.At ty value code) →
      Fiber.encode (Fiber.decode code agrees) = code
  | .real _, _, code, _ => Lane.encode_decode code
  | .product _ _, _, code, agrees =>
      congrBoth Prod.mk (Fiber.encode_decode code.1 agrees.1) (Fiber.encode_decode code.2 agrees.2)
  | .sum component _, .inl value, .inl code, agrees =>
      congrArg Sum.inl (Fiber.encode_decode (ty := component) (value := value) code agrees)
  | .sum _ component, .inr value, .inr code, agrees =>
      congrArg Sum.inr (Fiber.encode_decode (ty := component) (value := value) code agrees)
  | .sum _ _, .inl _, .inr _, agrees | .sum _ _, .inr _, .inl _, agrees => False.elim agrees
  | .tensor _ _, _, code, agrees =>
      funext fun index => Fiber.encode_decode (code index) (agrees index)
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => rfl

/-- Two fibers with one code are equal. -/
@[trust_claim] theorem Fiber.encode_injective {ty : Ty} {value : ty.denote base}
    {left right : Fiber ty value} (equal : Fiber.encode left = Fiber.encode right) :
    left = right := by
  have step : ∀ (code : (fiberTy ty).denote base) (agrees : Fiber.At ty value code),
      code = Fiber.encode right → Fiber.decode code agrees = right := by
    intro code agrees same
    subst same
    exact Fiber.decode_encode right
  exact (Fiber.decode_encode left).symm.trans (step _ (Fiber.encode_at left) equal)

/-- Over a sum-free type every code sits at every value. -/
@[trust_claim] theorem Fiber.at_of_sumFree :
    {ty : Ty} →
      SumFree ty →
      (value : ty.denote base) →
      (code : (fiberTy ty).denote base) →
      Fiber.At ty value code
  | _, .product left right, value, code =>
      ⟨Fiber.at_of_sumFree left value.1 code.1, Fiber.at_of_sumFree right value.2 code.2⟩
  | _, .tensor _ element, value, code =>
      fun index => Fiber.at_of_sumFree element (value index) (code index)
  | _, .unit, _, _ | _, .bool, _, _ | _, .atom, _, _ | _, .nat, _, _ | _, .real _, _, _
  | _, .index _, _, _
  | _, .arrow _ _, _, _ | _, .thunk _ _, _, _ | _, .data _ _ _, _, _ => True.intro

/-- Over a sum-free type a code is a fiber at any value. With `encode` it is
the equivalence between the fiber and its Church type there. -/
@[trust_claim] def Fiber.ofCode {ty : Ty} (free : SumFree ty) {value : ty.denote base}
    (code : (fiberTy ty).denote base) : Fiber ty value :=
  Fiber.decode code (Fiber.at_of_sumFree free value code)

@[trust_claim] theorem Fiber.encode_ofCode {ty : Ty} (free : SumFree ty) {value : ty.denote base}
    (code : (fiberTy ty).denote base) :
    Fiber.encode (Fiber.ofCode free (value := value) code) = code :=
  Fiber.encode_decode code _

@[trust_claim] theorem Fiber.ofCode_encode {ty : Ty} (free : SumFree ty) {value : ty.denote base}
    (fiber : Fiber ty value) : Fiber.ofCode free (Fiber.encode fiber) = fiber :=
  Fiber.decode_encode fiber

/-! ### Moving a fiber between values of a sum-free type -/

/-- A sum carries a fiber that depends on its tag, so it is not sum-free. -/
@[trust_claim] theorem SumFree.not_sum {left right : Ty} : ¬ SumFree (.sum left right) := by
  intro free
  cases free

theorem SumFree.left {left right : Ty} (free : SumFree (.product left right)) : SumFree left := by
  cases free with
  | product first _ => exact first

theorem SumFree.right {left right : Ty} (free : SumFree (.product left right)) : SumFree right := by
  cases free with
  | product _ second => exact second

theorem SumFree.element {shape : Shape} {element : Ty} (free : SumFree (.tensor shape element)) :
    SumFree element := by
  cases free with
  | tensor _ lanes => exact lanes

/-- Carry a fiber from one value of a sum-free type to another. The fiber there
does not depend on the value, so every real leaf keeps its entry. -/
@[trust_claim] def Fiber.transport :
    {ty : Ty} →
      SumFree ty →
      {value : ty.denote base} →
      (other : ty.denote base) →
      Fiber ty value →
      Fiber ty other
  | .real _, _, _, _, fiber => fiber
  | .product _ _, free, _, other, fiber =>
      (Fiber.transport free.left other.1 fiber.1, Fiber.transport free.right other.2 fiber.2)
  | .tensor _ _, free, _, other, fiber =>
      fun index => Fiber.transport free.element (other index) (fiber index)
  | .sum _ _, free, _, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .atom, _, _, _, _ | .nat, _, _, _, _
  | .index _, _, _, _, _ | .arrow _ _, _, _, _, _
  | .thunk _ _, _, _, _, _ | .data _ _ _, _, _, _, _ => ()

/-- Carrying a fiber to its own value leaves it unchanged. -/
@[trust_claim] theorem Fiber.transport_self :
    {ty : Ty} →
      (free : SumFree ty) →
      {value : ty.denote base} →
      (fiber : Fiber ty value) →
      Fiber.transport free value fiber = fiber
  | .real _, _, _, _ => rfl
  | .product _ _, free, _, fiber =>
      congrBoth Prod.mk (Fiber.transport_self free.left fiber.1)
        (Fiber.transport_self free.right fiber.2)
  | .tensor _ _, free, _, fiber =>
      funext fun index => Fiber.transport_self free.element (fiber index)
  | .sum _ _, free, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => rfl

/-- Carrying a fiber through a middle value is carrying it directly. -/
@[trust_claim] theorem Fiber.transport_transport :
    {ty : Ty} →
      (free : SumFree ty) →
      {value : ty.denote base} →
      (middle other : ty.denote base) →
      (fiber : Fiber ty value) →
      Fiber.transport free other (Fiber.transport free middle fiber) =
        Fiber.transport free other fiber
  | .real _, _, _, _, _, _ => rfl
  | .product _ _, free, _, middle, other, fiber =>
      congrBoth Prod.mk (Fiber.transport_transport free.left middle.1 other.1 fiber.1)
        (Fiber.transport_transport free.right middle.2 other.2 fiber.2)
  | .tensor _ _, free, _, middle, other, fiber =>
      funext fun index =>
        Fiber.transport_transport free.element (middle index) (other index) (fiber index)
  | .sum _ _, free, _, _, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .atom, _, _, _, _, _ | .nat, _, _, _, _, _
  | .index _, _, _, _, _, _ | .arrow _ _, _, _, _, _, _
  | .thunk _ _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _ => rfl

/-- Carrying a fiber there and back gives it back. -/
@[trust_claim] theorem Fiber.transport_inverse {ty : Ty} (free : SumFree ty)
    {value : ty.denote base} (other : ty.denote base) (fiber : Fiber ty value) :
    Fiber.transport free value (Fiber.transport free other fiber) = fiber :=
  (Fiber.transport_transport free other value fiber).trans (Fiber.transport_self free fiber)

@[trust_claim] theorem Fiber.transport_add :
    {ty : Ty} →
      (free : SumFree ty) →
      {value : ty.denote base} →
      (other : ty.denote base) →
      (left right : Fiber ty value) →
      Fiber.transport free other (Fiber.add left right) =
        Fiber.add (Fiber.transport free other left) (Fiber.transport free other right)
  | .real _, _, _, _, _, _ => rfl
  | .product _ _, free, _, other, left, right =>
      congrBoth Prod.mk (Fiber.transport_add free.left other.1 left.1 right.1)
        (Fiber.transport_add free.right other.2 left.2 right.2)
  | .tensor _ _, free, _, other, left, right =>
      funext fun index => Fiber.transport_add free.element (other index) (left index) (right index)
  | .sum _ _, free, _, _, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .atom, _, _, _, _, _ | .nat, _, _, _, _, _
  | .index _, _, _, _, _, _ | .arrow _ _, _, _, _, _, _
  | .thunk _ _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _ => rfl

@[trust_claim] theorem Fiber.transport_scale :
    {ty : Ty} →
      (free : SumFree ty) →
      {value : ty.denote base} →
      (other : ty.denote base) →
      (factor : base.real) →
      (fiber : Fiber ty value) →
      Fiber.transport free other (Fiber.scale factor fiber) =
        Fiber.scale factor (Fiber.transport free other fiber)
  | .real _, _, _, _, _, _ => rfl
  | .product _ _, free, _, other, factor, fiber =>
      congrBoth Prod.mk (Fiber.transport_scale free.left other.1 factor fiber.1)
        (Fiber.transport_scale free.right other.2 factor fiber.2)
  | .tensor _ _, free, _, other, factor, fiber =>
      funext fun index => Fiber.transport_scale free.element (other index) factor (fiber index)
  | .sum _ _, free, _, _, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .atom, _, _, _, _, _ | .nat, _, _, _, _, _
  | .index _, _, _, _, _, _ | .arrow _ _, _, _, _, _, _
  | .thunk _ _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _ => rfl

@[trust_claim] theorem Fiber.transport_zero :
    {ty : Ty} →
      (free : SumFree ty) →
      (value other : ty.denote base) →
      Fiber.transport free other (Fiber.zero ty value) = Fiber.zero ty other
  | .real _, _, _, _ => rfl
  | .product _ _, free, value, other =>
      congrBoth Prod.mk (Fiber.transport_zero free.left value.1 other.1)
        (Fiber.transport_zero free.right value.2 other.2)
  | .tensor _ _, free, value, other =>
      funext fun index => Fiber.transport_zero free.element (value index) (other index)
  | .sum _ _, free, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _ | .bool, _, _, _ | .atom, _, _, _ | .nat, _, _, _
  | .index _, _, _, _ | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => rfl

/-- Carrying both sides of a pairing to one value keeps the pairing. -/
@[trust_claim] theorem pairing_transport :
    {ty : Ty} →
      (free : SumFree ty) →
      {value : ty.denote base} →
      (other : ty.denote base) →
      (cotangent tangent : Fiber ty value) →
      pairing (Fiber.transport free other cotangent) (Fiber.transport free other tangent) =
        pairing cotangent tangent
  | .real _, _, _, _, _, _ => rfl
  | .product _ _, free, _, other, cotangent, tangent =>
      congrBoth Dedekind.add (pairing_transport free.left other.1 cotangent.1 tangent.1)
        (pairing_transport free.right other.2 cotangent.2 tangent.2)
  | .tensor _ _, free, _, other, cotangent, tangent =>
      fold_congr fun index =>
        pairing_transport free.element (other index) (cotangent index) (tangent index)
  | .sum _ _, free, _, _, _, _ => (SumFree.not_sum free).elim
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .atom, _, _, _, _, _ | .nat, _, _, _, _, _
  | .index _, _, _, _, _, _ | .arrow _ _, _, _, _, _, _
  | .thunk _ _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _ => rfl

/-- Carrying a cotangent forward pairs as carrying the tangent back: the
transpose of a transport is the transport the other way. -/
@[trust_claim] theorem pairing_transport_cross {ty : Ty} (free : SumFree ty)
    {value other : ty.denote base} (cotangent : Fiber ty value) (tangent : Fiber ty other) :
    pairing (Fiber.transport free other cotangent) tangent =
      pairing cotangent (Fiber.transport free value tangent) := by
  have back : Fiber.transport free other (Fiber.transport free value tangent) = tangent :=
    Fiber.transport_inverse free value tangent
  calc
    pairing (Fiber.transport free other cotangent) tangent =
      pairing (Fiber.transport free other cotangent)
        (Fiber.transport free other (Fiber.transport free value tangent)) := by rw [back]
    _ = pairing cotangent (Fiber.transport free value tangent) :=
      pairing_transport free other cotangent _

/-! ### The measurable interpretation -/

@[trust_claim] noncomputable def Lane.space (lane : Option Domain) : Space (Lane lane) :=
  Space.comap Lane.encode (laneTy_firstOrder lane).space

@[trust_claim] theorem Lane.space_some (domain : Domain) :
    Lane.space (some domain) = realSpace .all :=
  Space.ext fun region =>
    (Space.comap_measurable_iff _ _ region).trans ⟨fun found => by
        obtain ⟨target, measurable, equal⟩ := found
        subst equal
        exact measurable, fun measurable => ⟨region, measurable, rfl⟩⟩

@[trust_claim] theorem Lane.add_measurable :
    (lane : Option Domain) →
      MeasurableMap (Space.product (Lane.space lane) (Lane.space lane)) (Lane.space lane)
        (fun pair => Lane.add pair.1 pair.2)
  | some domain => by
      rw [Lane.space_some]
      exact subtype_measurable (measurable_add
        (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.first_measurable _ _))
        (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.second_measurable _ _)))
  | none => MeasurableMap.constant _ _ ()

@[trust_claim] theorem Lane.scale_measurable :
    (lane : Option Domain) →
      MeasurableMap (Space.product borel (Lane.space lane)) (Lane.space lane)
        (fun pair => Lane.scale pair.1 pair.2)
  | some domain => by
      rw [Lane.space_some]
      exact subtype_measurable (measurable_mul (Space.first_measurable _ _)
        (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.second_measurable _ _)))
  | none => MeasurableMap.constant _ _ ()

@[trust_claim] theorem Lane.pairing_measurable :
    (lane : Option Domain) →
      MeasurableMap (Space.product (Lane.space lane) (Lane.space lane)) borel
        (fun pair => Lane.pairing pair.1 pair.2)
  | some domain => by
      rw [Lane.space_some]
      exact measurable_mul
        (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.first_measurable _ _))
        (MeasurableMap.comp (Space.comap_map Subtype.val borel) (Space.second_measurable _ _))
  | none => MeasurableMap.constant _ _ Dedekind.zero

/-- The fiber's measurable space: the one its encoding induces from the Church
type's space. -/
@[trust_claim] noncomputable def Fiber.space (ty : Ty) (value : ty.denote base) :
    Space (Fiber ty value) :=
  Space.comap Fiber.encode (fiberTy_firstOrder ty).space

/-- Encoding is measurable. -/
@[trust_claim] theorem Fiber.encode_measurable (ty : Ty) (value : ty.denote base) :
    MeasurableMap (Fiber.space ty value) (fiberTy_firstOrder ty).space Fiber.encode :=
  Space.comap_map _ _

/-- A map into a fiber is measurable when its code is. -/
@[trust_claim] theorem Fiber.measurable_of_encode {α : Type} {source : Space α} {ty : Ty}
    {value : ty.denote base} {function : α → Fiber ty value}
    (measurable : MeasurableMap source (fiberTy_firstOrder ty).space fun input =>
      Fiber.encode (function input)) : MeasurableMap source (Fiber.space ty value) function := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, equal⟩ :=
    (Space.comap_measurable_iff _ _ region).mp regionMeasurable
  subst equal
  exact measurable targetMeasurable

/-- Over a real leaf the fiber's space is the line's own space. -/
@[trust_claim] theorem Fiber.space_real (value : (Ty.real .all).denote base) :
    Fiber.space (.real .all) value = realSpace .all :=
  Lane.space_some .all

/-- Decoding is measurable on the codes at a fixed value. -/
@[trust_claim] theorem Fiber.decode_measurable (ty : Ty) (value : ty.denote base) :
    MeasurableMap (Space.comap Subtype.val (fiberTy_firstOrder ty).space) (Fiber.space ty value)
      (fun code : { code // Fiber.At ty value code } => Fiber.decode code.val code.property) := by
  apply Fiber.measurable_of_encode
  have same : (fun code : { code // Fiber.At ty value code } =>
        Fiber.encode (Fiber.decode code.val code.property)) = Subtype.val := funext fun code =>
    Fiber.encode_decode code.val code.property
  show MeasurableMap _ _ (fun code : { code // Fiber.At ty value code } =>
    Fiber.encode (Fiber.decode code.val code.property))
  rw [same]
  exact Space.comap_map _ _

private theorem first_fiber (left right : Ty) (value : (Ty.product left right).denote base) :
    MeasurableMap (Fiber.space (.product left right) value) (Fiber.space left value.1)
      (fun fiber => fiber.1) :=
  Fiber.measurable_of_encode (MeasurableMap.comp
    (Space.first_measurable (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space)
    (Fiber.encode_measurable (.product left right) value))

private theorem second_fiber (left right : Ty) (value : (Ty.product left right).denote base) :
    MeasurableMap (Fiber.space (.product left right) value) (Fiber.space right value.2)
      (fun fiber => fiber.2) :=
  Fiber.measurable_of_encode (MeasurableMap.comp
    (Space.second_measurable (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space)
    (Fiber.encode_measurable (.product left right) value))

private theorem lane_fiber (shape : Shape) (element : Ty)
    (value : (Ty.tensor shape element).denote base) (index : Shape.Index shape) :
    MeasurableMap (Fiber.space (.tensor shape element) value) (Fiber.space element (value index))
      (fun fiber => fiber index) :=
  Fiber.measurable_of_encode (MeasurableMap.comp
    (Space.coordinate_measurable (fun _ : Shape.Index shape => (fiberTy_firstOrder element).space)
      index)
    (Fiber.encode_measurable (.tensor shape element) value))

/-- The fiber over a left value, read as the left component's fiber. -/
private theorem from_left (left right : Ty) (value : left.denote base) :
    MeasurableMap (Fiber.space (.sum left right) (Sum.inl value)) (Fiber.space left value)
      (fun fiber => fiber) :=
  Fiber.measurable_of_encode (ty := left) (value := value) fun {target} targetMeasurable =>
    (Space.comap_measurable_iff _ _ _).mpr ⟨Sum.elim target (fun _ => False),
      (Space.sum_measurable_iff (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space
          _).mpr
        ⟨targetMeasurable, (fiberTy_firstOrder right).space.empty⟩,
      rfl⟩

private theorem to_left (left right : Ty) (value : left.denote base) :
    MeasurableMap (Fiber.space left value) (Fiber.space (.sum left right) (Sum.inl value))
      (fun fiber => fiber) :=
  Fiber.measurable_of_encode (ty := .sum left right) (value := Sum.inl value)
    (MeasurableMap.comp
      (MeasurableMap.inl (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space)
      (Fiber.encode_measurable left value))

private theorem from_right (left right : Ty) (value : right.denote base) :
    MeasurableMap (Fiber.space (.sum left right) (Sum.inr value)) (Fiber.space right value)
      (fun fiber => fiber) :=
  Fiber.measurable_of_encode (ty := right) (value := value) fun {target} targetMeasurable =>
    (Space.comap_measurable_iff _ _ _).mpr ⟨Sum.elim (fun _ => False) target,
      (Space.sum_measurable_iff (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space
          _).mpr
        ⟨(fiberTy_firstOrder left).space.empty, targetMeasurable⟩,
      rfl⟩

private theorem to_right (left right : Ty) (value : right.denote base) :
    MeasurableMap (Fiber.space right value) (Fiber.space (.sum left right) (Sum.inr value))
      (fun fiber => fiber) :=
  Fiber.measurable_of_encode (ty := .sum left right) (value := Sum.inr value)
    (MeasurableMap.comp
      (MeasurableMap.inr (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space)
      (Fiber.encode_measurable right value))

/-- Addition of directions at a fixed value is measurable. -/
@[trust_claim] theorem Fiber.add_measurable :
    (ty : Ty) →
      (value : ty.denote base) →
      MeasurableMap (Space.product (Fiber.space ty value) (Fiber.space ty value))
        (Fiber.space ty value) (fun pair => Fiber.add pair.1 pair.2)
  | .real domain, _ => Lane.add_measurable domain.dualPrimal
  | .product left right, value =>
      Fiber.measurable_of_encode
        (by
          exact (Space.pair_measurable (left := (fiberTy_firstOrder left).space)
            (right := (fiberTy_firstOrder right).space)
            (MeasurableMap.comp (Fiber.encode_measurable left value.1)
              (MeasurableMap.comp (Fiber.add_measurable left value.1)
                (Space.product_map (first_fiber left right value) (first_fiber left right value))))
            (MeasurableMap.comp (Fiber.encode_measurable right value.2)
              (MeasurableMap.comp (Fiber.add_measurable right value.2)
                (Space.product_map (second_fiber left right value)
                  (second_fiber left right value))))))
  | .sum left right, .inl value =>
      MeasurableMap.comp (to_left left right value)
        (MeasurableMap.comp (Fiber.add_measurable left value)
          (Space.product_map (from_left left right value) (from_left left right value)))
  | .sum left right, .inr value =>
      MeasurableMap.comp (to_right left right value)
        (MeasurableMap.comp (Fiber.add_measurable right value)
          (Space.product_map (from_right left right value) (from_right left right value)))
  | .tensor shape element, value =>
      Fiber.measurable_of_encode
        (by
          exact (Space.pi_measurable
            (spaces := fun _ : Shape.Index shape => (fiberTy_firstOrder element).space) fun index =>
              MeasurableMap.comp (Fiber.encode_measurable element (value index))
                (MeasurableMap.comp (Fiber.add_measurable element (value index))
                  (Space.product_map (lane_fiber shape element value index)
                    (lane_fiber shape element value index)))))
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .thunk _ _, _ | .data _ _ _, _ =>
      Fiber.measurable_of_encode (by exact (MeasurableMap.constant _ _ ()))

/-- Scaling at a fixed value is measurable in the factor and the direction
together. -/
@[trust_claim] theorem Fiber.scale_measurable :
    (ty : Ty) →
      (value : ty.denote base) →
      MeasurableMap (Space.product borel (Fiber.space ty value)) (Fiber.space ty value)
        (fun pair => Fiber.scale pair.1 pair.2)
  | .real domain, _ => Lane.scale_measurable domain.dualPrimal
  | .product left right, value =>
      Fiber.measurable_of_encode
        (by
          exact (Space.pair_measurable (left := (fiberTy_firstOrder left).space)
            (right := (fiberTy_firstOrder right).space)
            (MeasurableMap.comp (Fiber.encode_measurable left value.1)
              (MeasurableMap.comp (Fiber.scale_measurable left value.1)
                (Space.product_map (MeasurableMap.identity borel) (first_fiber left right value))))
            (MeasurableMap.comp (Fiber.encode_measurable right value.2)
              (MeasurableMap.comp (Fiber.scale_measurable right value.2)
                (Space.product_map (MeasurableMap.identity borel)
                  (second_fiber left right value))))))
  | .sum left right, .inl value =>
      MeasurableMap.comp (to_left left right value)
        (MeasurableMap.comp (Fiber.scale_measurable left value)
          (Space.product_map (MeasurableMap.identity borel) (from_left left right value)))
  | .sum left right, .inr value =>
      MeasurableMap.comp (to_right left right value)
        (MeasurableMap.comp (Fiber.scale_measurable right value)
          (Space.product_map (MeasurableMap.identity borel) (from_right left right value)))
  | .tensor shape element, value =>
      Fiber.measurable_of_encode
        (by
          exact (Space.pi_measurable
            (spaces := fun _ : Shape.Index shape => (fiberTy_firstOrder element).space) fun index =>
              MeasurableMap.comp (Fiber.encode_measurable element (value index))
                (MeasurableMap.comp (Fiber.scale_measurable element (value index))
                  (Space.product_map (MeasurableMap.identity borel)
                    (lane_fiber shape element value index)))))
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .thunk _ _, _ | .data _ _ _, _ =>
      Fiber.measurable_of_encode (by exact (MeasurableMap.constant _ _ ()))

private theorem foldr_measurable {α ι : Type} {source : Space α} (entry : ι → α → base.real)
    (measurable : ∀ index, MeasurableMap source borel (entry index)) :
    (entries : List ι) → MeasurableMap source borel fun input =>
      entries.foldr (fun index total => Dedekind.add (entry index input) total) Dedekind.zero
  | [] => MeasurableMap.constant _ _ Dedekind.zero
  | index :: rest => measurable_add (measurable index) (foldr_measurable entry measurable rest)

/-- The pairing at a fixed value is measurable in the cotangent and the tangent
together. -/
@[trust_claim] theorem pairing_measurable :
    (ty : Ty) →
      (value : ty.denote base) →
      MeasurableMap (Space.product (Fiber.space ty value) (Fiber.space ty value)) borel
        (fun pair => pairing pair.1 pair.2)
  | .real domain, _ => Lane.pairing_measurable domain.dualPrimal
  | .product left right, value =>
      measurable_add
        (MeasurableMap.comp (pairing_measurable left value.1)
          (Space.product_map (first_fiber left right value) (first_fiber left right value)))
        (MeasurableMap.comp (pairing_measurable right value.2)
          (Space.product_map (second_fiber left right value) (second_fiber left right value)))
  | .sum left right, .inl value =>
      MeasurableMap.comp (pairing_measurable left value)
        (Space.product_map (from_left left right value) (from_left left right value))
  | .sum left right, .inr value =>
      MeasurableMap.comp (pairing_measurable right value)
        (Space.product_map (from_right left right value) (from_right left right value))
  | .tensor shape element, value =>
      foldr_measurable
        (fun index (pair : Fiber (.tensor shape element) value ×
          Fiber (.tensor shape element) value) =>
            pairing (pair.1 index) (pair.2 index))
        (fun index =>
          MeasurableMap.comp (pairing_measurable element (value index))
            (Space.product_map (lane_fiber shape element value index)
              (lane_fiber shape element value index)))
        (Shape.enumerate shape)
  | .unit, _ | .bool, _ | .atom, _ | .nat, _ | .index _, _ | .arrow _ _, _
  | .thunk _ _, _ | .data _ _ _, _ => MeasurableMap.constant _ _ Dedekind.zero

/-! ### The codes at a value form a measurable set -/

private theorem measurable_of_iff {α : Type} {space : Space α} {known region : Set α}
    (measurable : space.Measurable known) (same : ∀ point, region point ↔ known point) :
    space.Measurable region := by
  have equal : region = known := funext fun point => propext (same point)
  rw [equal]
  exact measurable

/-- The pairs of two sums that took the same side and lie in that side's set. -/
private def diagonal {α β γ δ : Type} (left : Set (α × γ)) (right : Set (β × δ)) :
    Set ((α ⊕ β) × (γ ⊕ δ)) :=
  fun pair =>
    match pair.1, pair.2 with
    | .inl first, .inl second => left (first, second)
    | .inr first, .inr second => right (first, second)
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False

private theorem diagonal_measurable {α β γ δ : Type} {first : Space α} {second : Space β}
    {third : Space γ} {fourth : Space δ} {left : Set (α × γ)} {right : Set (β × δ)}
    (leftMeasurable : (Space.product first third).Measurable left)
    (rightMeasurable : (Space.product second fourth).Measurable right) :
    (Space.product (Space.sum first second) (Space.sum third fourth)).Measurable
      (diagonal left right) := by
  have leftInner : (Space.sum (Space.product third first) (Space.product fourth first)).Measurable
      (Sum.elim (fun pair : γ × α => left (pair.2, pair.1)) (fun _ => False)) :=
    (Space.sum_measurable_iff _ _ _).mpr
      ⟨Space.swap_measurable third first leftMeasurable, (Space.product fourth first).empty⟩
  have leftHalf : (Space.product first (Space.sum third fourth)).Measurable
      (fun pair : α × (γ ⊕ δ) =>
        Sum.elim (fun code => left (pair.1, code)) (fun _ => False) pair.2) :=
    measurable_of_iff
      (MeasurableMap.comp (Space.distribute_sum_measurable third fourth first)
        (Space.swap_measurable first (Space.sum third fourth)) leftInner)
      fun pair => by rcases pair with ⟨_, _ | _⟩ <;> exact Iff.rfl
  have rightInner :
      (Space.sum (Space.product third second) (Space.product fourth second)).Measurable
          (Sum.elim (fun _ => False) (fun pair : δ × β => right (pair.2, pair.1))) :=
    (Space.sum_measurable_iff _ _ _).mpr
      ⟨(Space.product third second).empty, Space.swap_measurable fourth second rightMeasurable⟩
  have rightHalf : (Space.product second (Space.sum third fourth)).Measurable
      (fun pair : β × (γ ⊕ δ) =>
        Sum.elim (fun _ => False) (fun code => right (pair.1, code)) pair.2) :=
    measurable_of_iff
      (MeasurableMap.comp (Space.distribute_sum_measurable third fourth second)
        (Space.swap_measurable second (Space.sum third fourth)) rightInner)
      fun pair => by rcases pair with ⟨_, _ | _⟩ <;> exact Iff.rfl
  have total :
      (Space.sum (Space.product first (Space.sum third fourth))
            (Space.product second (Space.sum third fourth))).Measurable
          (Sum.elim
            (fun pair : α × (γ ⊕ δ) =>
              Sum.elim (fun code => left (pair.1, code)) (fun _ => False) pair.2)
            (fun pair : β × (γ ⊕ δ) =>
              Sum.elim (fun _ => False) (fun code => right (pair.1, code)) pair.2)) :=
    (Space.sum_measurable_iff _ _ _).mpr ⟨leftHalf, rightHalf⟩
  exact measurable_of_iff
    (Space.distribute_sum_measurable first second (Space.sum third fourth) total)
    fun pair => by rcases pair with ⟨_ | _, _ | _⟩ <;> exact Iff.rfl

private theorem forall_mem_measurable {α ι : Type} (space : Space α) (regions : ι → Set α)
    (measurable : ∀ index, space.Measurable (regions index)) :
    (entries : List ι) → space.Measurable fun point =>
      ∀ index, index ∈ entries → regions index point
  | [] =>
      measurable_of_iff space.univ fun _ => ⟨fun _ => True.intro, fun _ _ member => nomatch member⟩
  | index :: rest =>
      measurable_of_iff
        (space.inter (measurable index) (forall_mem_measurable space regions measurable rest))
        fun _ => List.forall_mem_cons

/-- For a first-order type, the pairs of a value and a code at it form a
measurable subset of the product of the primal and code spaces. A varying
covector can be represented there once its encoded family is proved measurable
and supported on this set. -/
@[trust_claim] theorem Fiber.at_measurable :
    (ty : Ty) →
      (evidence : FirstOrder ty) →
      (Space.product evidence.space (fiberTy_firstOrder ty).space).Measurable
        (fun pair => Fiber.At ty pair.1 pair.2)
  | .product left right, evidence =>
      (Space.product evidence.space (fiberTy_firstOrder (.product left right)).space).inter
        (Space.product_map
          (Space.first_measurable evidence.product_left.space evidence.product_right.space)
          (Space.first_measurable (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space)
          (Fiber.at_measurable left evidence.product_left))
        (Space.product_map
          (Space.second_measurable evidence.product_left.space evidence.product_right.space)
          (Space.second_measurable (fiberTy_firstOrder left).space (fiberTy_firstOrder right).space)
          (Fiber.at_measurable right evidence.product_right))
  | .sum left right, evidence =>
      measurable_of_iff
        (diagonal_measurable (Fiber.at_measurable left evidence.sum_left)
          (Fiber.at_measurable right evidence.sum_right))
        fun pair => by rcases pair with ⟨_ | _, _ | _⟩ <;> exact Iff.rfl
  | .tensor shape element, evidence =>
      measurable_of_iff
        (forall_mem_measurable _
          (fun index (pair : (Ty.tensor shape element).denote base ×
            (fiberTy (.tensor shape element)).denote base) =>
              Fiber.At element (pair.1 index) (pair.2 index))
          (fun index =>
            Space.product_map
              (Space.coordinate_measurable
                (fun _ : Shape.Index shape => evidence.tensor_element.space) index)
              (Space.coordinate_measurable
                (fun _ : Shape.Index shape => (fiberTy_firstOrder element).space) index)
              (Fiber.at_measurable element evidence.tensor_element))
          (Shape.enumerate shape))
        fun _ =>
          ⟨fun every index _ => every index,
            fun every index => every index (Shape.mem_enumerate shape index)⟩
  | .real _, _ | .unit, _ | .bool, _
  | .atom, _ | .nat, _
  | .index _, _ | .arrow _ _, _ | .thunk _ _, _ | .data _ _ _, _ => Space.univ _

/-! ### What a gradient request delivers -/

/-- The three relations a gradient request can name. Each is a different
statement about one program shape, `Program`. Reverse/Request.lean states
`exact` as `exactCovector` and `unbiased` as `unbiasedCovector`.
`almostEverywhere` has no request yet. -/
inductive Delivery where
  /-- The delivered pair is a point mass at the objective's value and
  gradient. -/
  | exact
  /-- The covector's mean is the gradient of the objective's mean. -/
  | unbiased
  /-- The covector is the gradient outside a null set of parameters. -/
  | almostEverywhere
  deriving DecidableEq, Repr

/-- What a delivered gradient program returns: the primal estimate and one
covector in the parameter's fiber type. -/
abbrev covectorResult (carrier : Ty) : Ty := .product (.real .all) (fiberTy carrier)

/-- A gradient program's result is first order, for every parameter type. -/
@[trust_claim] theorem covectorResult_firstOrder (carrier : Ty) :
    FirstOrder (covectorResult carrier) :=
  .product (.real .all) (fiberTy_firstOrder carrier)

/-- The one program shape every delivery has: it takes the parameter and
returns the primal estimate with a covector. -/
abbrev Program (carrier : Ty) : Type := Code [carrier] .prob (covectorResult carrier)

end RePPL.Inference.ADEV.Reverse.Interface
