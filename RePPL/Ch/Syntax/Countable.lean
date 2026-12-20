module

public import RePPL.Ch.Syntax.Core
public import Probability.Countable.Bijection
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-! # Enumerating a countable Church carrier

`Key` is syntactic evidence that a reified type has countably many
inhabitants. A superposition sums its body over those inhabitants, and every
countable sum a measure-theoretic foundation offers is indexed by `Nat`. This
module turns the syntactic evidence into the missing index map: a partial
enumeration whose accepted naturals stand in bijection with the carrier.

The bijection is the whole content. A map that merely covered the carrier would
let a sum count an inhabitant twice, and a map that merely injected into it
would let a sum drop one. Both round trips are carried in the structure, so
every combinator below discharges them at its own constructor and no consumer
repeats the argument.
-/

namespace RePPL.Ch.Syntax.Countable

/-- A partial enumeration of a carrier by the naturals. `decode` accepts some
naturals and refuses the rest, `encode` names the natural each inhabitant is
accepted at, and the two round trips make `decode` a bijection from the
accepted naturals onto the whole carrier. -/
structure Enumeration (carrier : Type) where
  /-- The inhabitant a natural stands for, where it stands for one. -/
  decode : Nat → Option carrier
  /-- The natural an inhabitant is decoded from. -/
  encode : carrier → Nat
  /-- Every inhabitant is decoded from its own code. -/
  decode_encode : ∀ value, decode (encode value) = some value
  /-- No inhabitant is decoded from two naturals. -/
  encode_decode : ∀ index value, decode index = some value → encode value = index

/-- The round trip rules out collisions between distinct keys. -/
theorem Enumeration.encode_injective {carrier : Type} (enumeration : Enumeration carrier) :
    ∀ left right, enumeration.encode left = enumeration.encode right → left = right := by
  intro left right equal
  have decoded := congrArg enumeration.decode equal
  simpa only [enumeration.decode_encode, Option.some.injEq] using decoded

namespace Enumeration

/-- Transport an enumeration along a two-sided inverse pair. Every carrier
below that is not a product, a sum, or `Nat` itself reaches its enumeration
this way. -/
@[trust_claim] def transport {source target : Type} (forward : source → target)
    (inverse : target → source) (leftInverse : ∀ value, inverse (forward value) = value)
    (rightInverse : ∀ value, forward (inverse value) = value) (enumeration : Enumeration source) :
    Enumeration target where
  decode := fun index => (enumeration.decode index).map forward
  encode := fun value => enumeration.encode (inverse value)
  decode_encode := by
    intro value
    rw [enumeration.decode_encode (inverse value)]
    exact congrArg some (rightInverse value)
  encode_decode := by
    intro index value decoded
    cases inner : enumeration.decode index with
    | none => rw [inner] at decoded; simp at decoded
    | some source =>
        rw [inner] at decoded
        have carried : forward source = value := Option.some.inj decoded
        rw [← carried, leftInverse source]
        exact enumeration.encode_decode index source inner

/-- An injection into the naturals determines a partial enumeration. Decoding
chooses the unique preimage where it exists, and refuses unused indices. -/
@[trust_claim] noncomputable def ofInjection {carrier : Type} (code : carrier → Nat)
    (injective : Function.Injective code) : Enumeration carrier := by
  classical
  exact {
    decode := fun index => if represented : ∃ value, code value = index then
      some (Classical.choose represented) else none
    encode := code
    decode_encode := by
      intro value
      have represented : ∃ other, code other = code value := ⟨value, rfl⟩
      rw [dite_eq_left represented]
      exact congrArg some (injective (Classical.choose_spec represented))
    encode_decode := by
      intro index value decoded
      split at decoded
      · rename_i represented
        exact Option.some.inj decoded ▸ Classical.choose_spec represented
      · contradiction
  }

/-- A finite list has an injective natural code: zero for the empty list,
and a successor Cantor pair for each head and remaining list. -/
def listCode {carrier : Type} (code : carrier → Nat) : List carrier → Nat
  | [] => 0
  | head :: tail => Probability.Countable.Pair.encode (code head, listCode code tail) + 1

@[trust_claim] theorem listCode_injective {carrier : Type} {code : carrier → Nat}
    (injective : Function.Injective code) : Function.Injective (listCode code) := by
  intro first
  induction first with
  | nil => intro second equal; cases second <;> simp [listCode] at *
  | cons head tail induction =>
      intro second equal
      cases second with
      | nil => simp [listCode] at equal
      | cons other rest =>
          have pair := Probability.Countable.Pair.encode_injective (Nat.succ.inj equal)
          have sameHead := injective (congrArg Prod.fst pair)
          have sameTail := induction (congrArg Prod.snd pair)
          rw [sameHead, sameTail]

/-- Finite lists of enumerated values remain countable. -/
@[trust_claim] noncomputable def list {carrier : Type} (element : Enumeration carrier) :
    Enumeration (List carrier) :=
  ofInjection (listCode element.encode)
    (listCode_injective (fun _ _ same => element.encode_injective _ _ same))

/-- Strings enumerate by their finite lists of Unicode scalar values. -/
@[trust_claim] noncomputable def string : Enumeration String :=
  ofInjection (fun value => listCode Char.toNat value.toList) fun _ _ equal =>
    String.toList_injective (listCode_injective (fun _ _ same => Char.toNat_inj.mp same) equal)

/-- The one-inhabitant carrier is accepted at zero alone. -/
@[trust_claim] def unit : Enumeration Unit where
  decode | 0 => some ()
         | _ + 1 => none
  encode := fun _ => 0
  decode_encode := fun _ => rfl
  encode_decode := by
    intro index _ decoded
    cases index with
    | zero => rfl
    | succ _ => simp at decoded

/-- The two-inhabitant carrier is accepted at zero and one. -/
@[trust_claim] def bool : Enumeration Bool where
  decode | 0 => some false
         | 1 => some true
         | _ + 2 => none
  encode | false => 0
         | true => 1
  decode_encode := fun value => by cases value <;> rfl
  encode_decode := by
    intro index value decoded
    match index, decoded with
    | 0, decoded => rw [← Option.some.inj decoded]
    | 1, decoded => rw [← Option.some.inj decoded]

/-- The naturals enumerate themselves. -/
@[trust_claim] def nat : Enumeration Nat where
  decode := fun index => some index
  encode := fun value => value
  decode_encode := fun _ => rfl
  encode_decode := fun _ _ decoded => (Option.some.inj decoded).symm

/-- A bounded extent is accepted at the naturals below it. -/
@[trust_claim] def fin (extent : Nat) : Enumeration (Fin extent) where
  decode := fun index => if bounded : index < extent then some ⟨index, bounded⟩ else none
  encode := fun value => value.val
  decode_encode := fun value => by simp
  encode_decode := by
    intro index value decoded
    by_cases bounded : index < extent
    · rw [dite_eq_left bounded] at decoded
      exact congrArg Fin.val (Option.some.inj decoded).symm
    · rw [dite_eq_right bounded] at decoded
      simp at decoded

/-- A pair is accepted at the Cantor code of its components' codes. -/
@[trust_claim] def product {left right : Type} (first : Enumeration left)
    (second : Enumeration right) : Enumeration (left × right) where
  decode := fun index =>
    (first.decode (Probability.Countable.Pair.decode index).1).bind fun leftValue =>
      (second.decode (Probability.Countable.Pair.decode index).2).map fun rightValue =>
        (leftValue, rightValue)
  encode := fun value =>
    Probability.Countable.Pair.encode (first.encode value.1, second.encode value.2)
  decode_encode := by
    intro value
    rw [Probability.Countable.Pair.decode_encode (first.encode value.1, second.encode value.2)]
    rw [first.decode_encode value.1, Option.bind_some, second.decode_encode value.2,
      Option.map_some]
  encode_decode := by
    intro index value decoded
    cases firstDecoded : first.decode (Probability.Countable.Pair.decode index).1 with
    | none => rw [firstDecoded] at decoded; simp at decoded
    | some leftValue =>
        cases secondDecoded : second.decode (Probability.Countable.Pair.decode index).2 with
        | none =>
            rw [firstDecoded, Option.bind_some, secondDecoded] at decoded
            simp at decoded
        | some rightValue =>
            rw [firstDecoded, Option.bind_some, secondDecoded, Option.map_some] at decoded
            rw [← Option.some.inj decoded, first.encode_decode _ leftValue firstDecoded,
              second.encode_decode _ rightValue secondDecoded]
            exact Probability.Countable.Pair.encode_decode index

/-- A sum splits the naturals by parity: the left summand takes the even
naturals and the right summand the odd ones. -/
@[trust_claim] def sum {left right : Type} (first : Enumeration left) (second : Enumeration right) :
    Enumeration (Sum left right) where
  decode := fun index =>
    if index % 2 = 0 then (first.decode (index / 2)).map Sum.inl
    else (second.decode (index / 2)).map Sum.inr
  encode | .inl leftValue => 2 * first.encode leftValue
         | .inr rightValue => 2 * second.encode rightValue + 1
  decode_encode := by
    intro value
    cases value with
    | inl leftValue =>
        have even : 2 * first.encode leftValue % 2 = 0 := by omega
        have halved : 2 * first.encode leftValue / 2 = first.encode leftValue := by omega
        rw [ite_eq_left even, halved, first.decode_encode leftValue, Option.map_some]
    | inr rightValue =>
        have odd : ¬(2 * second.encode rightValue + 1) % 2 = 0 := by omega
        have halved : (2 * second.encode rightValue + 1) / 2 = second.encode rightValue := by omega
        rw [ite_eq_right odd, halved, second.decode_encode rightValue, Option.map_some]
  encode_decode := by
    intro index value decoded
    by_cases even : index % 2 = 0
    · rw [ite_eq_left even] at decoded
      cases inner : first.decode (index / 2) with
      | none => rw [inner] at decoded; simp at decoded
      | some leftValue =>
          rw [inner, Option.map_some] at decoded
          rw [← Option.some.inj decoded]
          show 2 * first.encode leftValue = index
          rw [first.encode_decode (index / 2) leftValue inner]
          omega
    · rw [ite_eq_right even] at decoded
      cases inner : second.decode (index / 2) with
      | none => rw [inner] at decoded; simp at decoded
      | some rightValue =>
          rw [inner, Option.map_some] at decoded
          rw [← Option.some.inj decoded]
          show 2 * second.encode rightValue + 1 = index
          rw [second.encode_decode (index / 2) rightValue inner]
          omega

/-- A table over a bounded extent is a nested pair, one factor per
coordinate. -/
@[trust_claim] def finPower {carrier : Type} (element : Enumeration carrier) :
    (extent : Nat) → Enumeration (Fin extent → carrier)
  | 0 =>
      transport (fun _ coordinate => coordinate.elim0) (fun _ => ()) (fun _ => rfl)
        (fun table => funext fun coordinate => coordinate.elim0) unit
  | extent + 1 =>
      transport (fun pair => Probability.Fin.cons pair.1 pair.2)
        (fun table => (table 0, fun coordinate => table coordinate.succ))
        (fun pair => by simp) (fun table => funext fun coordinate => by
          induction coordinate using Fin.cases with
          | zero => simp
          | succ position => simp) (element.product (finPower element extent))

/-- A table over a shape's index is a table of tables, one per leading
coordinate. -/
@[trust_claim] def shapePower {carrier : Type} (element : Enumeration carrier) :
    (shape : Type.Shape) → Enumeration (Type.Shape.Index shape → carrier)
  | [] =>
      transport (fun value _ => value) (fun table => table ()) (fun _ => rfl) (fun _ => rfl) element
  | _ :: rest =>
      transport (fun table index => table index.1 index.2)
        (fun table coordinate index => table (coordinate, index)) (fun _ => rfl) (fun _ => rfl)
        (finPower (shapePower element rest) _)

/-- A shape's index set is a nested pair of bounded extents. -/
@[trust_claim] def shapeIndex : (shape : Type.Shape) → Enumeration (Type.Shape.Index shape)
  | [] => unit
  | extent :: rest => (fin extent).product (shapeIndex rest)

end Enumeration

mutual
/-- The enumeration syntactic countability evidence names. It follows the
evidence and not the type, so the superposition rule that reads it is pinned by
the program text alone. A tree is enumerated through its code, from its
constructors' positions and its fields' codes. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Syntax.Core.Key.enumeration (base : Core.Base) :
    {ty : Type.Ty} → Core.Key ty → Enumeration (ty.denote base)
  | _, .unit => Enumeration.unit
  | _, .bool => Enumeration.bool
  | _, .nat => Enumeration.nat
  | _, .index shape => Enumeration.shapeIndex shape
  | _, .product left right =>
      (RePPL.Ch.Syntax.Core.Key.enumeration base left).product
        (RePPL.Ch.Syntax.Core.Key.enumeration base right)
  | _, .sum left right =>
      (RePPL.Ch.Syntax.Core.Key.enumeration base left).sum
        (RePPL.Ch.Syntax.Core.Key.enumeration base right)
  | _, .tensor shape element =>
      Enumeration.shapePower (RePPL.Ch.Syntax.Core.Key.enumeration base element) shape
  | _, @Core.Key.data children _ _ evidence =>
      Enumeration.ofInjection
        (Probability.Tree.code (Type.Children.fibreCode children)
          fun sort (ctor : (Type.Children.signature children).Ctor sort) =>
            (RePPL.Ch.Syntax.Core.KeyFields.enumeration base evidence sort ctor.val).encode)
        (Probability.Tree.code_injective (Type.Children.fibreCode children)
          fun sort ctor _ _ same =>
            (RePPL.Ch.Syntax.Core.KeyFields.enumeration base evidence sort
                ctor.val).encode_injective
              _ _ same)
/-- The enumeration of a countable declaration's field, by sort and constructor
position. A position past the end has the unit's. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Syntax.Core.KeyFields.enumeration
    (base : Core.Base) :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      Core.KeyFields fields →
      (sort ctor : Nat) →
      Enumeration (fields.fieldDenote base sort ctor)
  | _, _, .nil, _, _ => Enumeration.unit
  | _, _, .cons head _, 0, ctor => RePPL.Ch.Syntax.Core.KeyFieldList.enumeration base head ctor
  | _, _, .cons _ tail, sort + 1, ctor =>
      RePPL.Ch.Syntax.Core.KeyFields.enumeration base tail sort ctor
/-- The enumeration of a countable constructor's field, by position. -/
@[trust_claim] noncomputable def _root_.RePPL.Ch.Syntax.Core.KeyFieldList.enumeration
    (base : Core.Base) :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      Core.KeyFieldList fields →
      (ctor : Nat) →
      Enumeration (fields.fieldDenote base ctor)
  | _, _, .nil, _ => Enumeration.unit
  | _, _, .cons head _, 0 => RePPL.Ch.Syntax.Core.Key.enumeration base head
  | _, _, .cons _ tail, ctor + 1 => RePPL.Ch.Syntax.Core.KeyFieldList.enumeration base tail ctor
end

mutual
/-- Countable key carriers have total pure values. -/
theorem _root_.RePPL.Ch.Syntax.Core.Key.total : {ty : Type.Ty} → Core.Key ty → ty.total = true
  | _, .unit | _, .bool | _, .nat | _, .index _ => rfl
  | _, .product left right | _, .sum left right =>
      Bool.and_eq_true_iff.mpr ⟨left.total, right.total⟩
  | _, .tensor _ element => element.total
  | _, .data _ evidence => evidence.total
/-- A countable declaration's fields are total. -/
theorem _root_.RePPL.Ch.Syntax.Core.KeyFields.total :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      Core.KeyFields fields →
      fields.total = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => Bool.and_eq_true_iff.mpr ⟨head.total, tail.total⟩
/-- Countable constructors' fields are total. -/
theorem _root_.RePPL.Ch.Syntax.Core.KeyFieldList.total :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      Core.KeyFieldList fields →
      fields.total = true
  | _, _, .nil => rfl
  | _, _, .cons head tail => Bool.and_eq_true_iff.mpr ⟨head.total, tail.total⟩
end

mutual
/-- Reflect the existing key grammar without expanding its supported carriers. -/
def _root_.RePPL.Ch.Syntax.Core.Key.infer : (ty : Type.Ty) → Option (Core.Key ty)
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .index shape => some (.index shape)
  | .product left right =>
      do
        return .product (← RePPL.Ch.Syntax.Core.Key.infer left) (← RePPL.Ch.Syntax.Core.Key.infer right)
  | .sum left right =>
      do
        return .sum (← RePPL.Ch.Syntax.Core.Key.infer left) (← RePPL.Ch.Syntax.Core.Key.infer right)
  | .tensor shape element => (RePPL.Ch.Syntax.Core.Key.infer element).map (.tensor shape)
  | .data _ fields sort => (RePPL.Ch.Syntax.Core.KeyFields.infer fields).map (.data sort)
  | .atom | .real _
  | .arrow _ _ | .thunk _ _ => none
/-- Reflect the key grammar at every field of a declaration. -/
def _root_.RePPL.Ch.Syntax.Core.KeyFields.infer :
    {children : Type.Children} → (fields : Type.Fields children) → Option (Core.KeyFields fields)
  | _, .nil => some .nil
  | _, .cons head tail =>
      match RePPL.Ch.Syntax.Core.KeyFieldList.infer head, RePPL.Ch.Syntax.Core.KeyFields.infer tail with
      | some first, some second => some (.cons first second)
      | _, _ => none
/-- Reflect the key grammar at every constructor's field. -/
def _root_.RePPL.Ch.Syntax.Core.KeyFieldList.infer :
    {ctors : List (List Nat)} → (fields : Type.FieldList ctors) → Option (Core.KeyFieldList fields)
  | _, .nil => some .nil
  | _, .cons field tail =>
      match RePPL.Ch.Syntax.Core.Key.infer field, RePPL.Ch.Syntax.Core.KeyFieldList.infer tail with
      | some first, some second => some (.cons first second)
      | _, _ => none
end

mutual
@[trust_claim] theorem _root_.RePPL.Ch.Syntax.Core.Key.infer_eq :
    {ty : Type.Ty} → (key : Core.Key ty) → Core.Key.infer ty = some key
  | _, .unit | _, .bool | _, .nat | _, .index _ => rfl
  | _, .product left right => by
      simp [Core.Key.infer, RePPL.Ch.Syntax.Core.Key.infer_eq left,
        RePPL.Ch.Syntax.Core.Key.infer_eq right]
  | _, .sum left right => by
      simp [Core.Key.infer, RePPL.Ch.Syntax.Core.Key.infer_eq left,
        RePPL.Ch.Syntax.Core.Key.infer_eq right]
  | _, .tensor _ element => by simp [Core.Key.infer, RePPL.Ch.Syntax.Core.Key.infer_eq element]
  | _, .data sort evidence => by
      show (Core.KeyFields.infer _).map (Core.Key.data sort) = _
      rw [RePPL.Ch.Syntax.Core.KeyFields.infer_eq evidence]
      rfl
theorem _root_.RePPL.Ch.Syntax.Core.KeyFields.infer_eq :
    {children : Type.Children} →
      {fields : Type.Fields children} →
      (evidence : Core.KeyFields fields) →
      Core.KeyFields.infer fields = some evidence
  | _, _, .nil => rfl
  | _, _, @Core.KeyFields.cons ctors rest head tail first second => by
      show (match Core.KeyFieldList.infer head, Core.KeyFields.infer tail with
        | some (first : Core.KeyFieldList head), some (second : Core.KeyFields tail) =>
            some (Core.KeyFields.cons first second)
        | _, _ => none) = _
      rw [RePPL.Ch.Syntax.Core.KeyFieldList.infer_eq first,
        RePPL.Ch.Syntax.Core.KeyFields.infer_eq second]
theorem _root_.RePPL.Ch.Syntax.Core.KeyFieldList.infer_eq :
    {ctors : List (List Nat)} →
      {fields : Type.FieldList ctors} →
      (evidence : Core.KeyFieldList fields) →
      Core.KeyFieldList.infer fields = some evidence
  | _, _, .nil => rfl
  | _, _, @Core.KeyFieldList.cons children rest field tail first second => by
      show (match Core.Key.infer field, Core.KeyFieldList.infer tail with
        | some (first : Core.Key field), some (second : Core.KeyFieldList tail) =>
            some (Core.KeyFieldList.cons (children := children) first second)
        | _, _ => none) = _
      rw [RePPL.Ch.Syntax.Core.Key.infer_eq first,
        RePPL.Ch.Syntax.Core.KeyFieldList.infer_eq second]
end

end RePPL.Ch.Syntax.Countable
