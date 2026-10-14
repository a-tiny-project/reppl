import RePPL.Ch.Syntax
import Problib.Countable.Bijection
import Trust.Claim

set_option autoImplicit false

/-! # Enumerating a countable Church carrier

`Countable` is syntactic evidence that a reified type has countably many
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

namespace RePPL.Ch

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
    (inverse : target → source)
    (leftInverse : ∀ value, inverse (forward value) = value)
    (rightInverse : ∀ value, forward (inverse value) = value)
    (enumeration : Enumeration source) : Enumeration target where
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
  | head :: tail => Problib.Countable.Pair.encode (code head, listCode code tail) + 1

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
          have pair := Problib.Countable.Pair.encode_injective (Nat.succ.inj equal)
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
  decode
    | 0 => some ()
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
  decode
    | 0 => some false
    | 1 => some true
    | _ + 2 => none
  encode
    | false => 0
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
  decode := fun index =>
    if bounded : index < extent then some ⟨index, bounded⟩ else none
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
    (first.decode (Problib.Countable.Pair.decode index).1).bind fun leftValue =>
      (second.decode (Problib.Countable.Pair.decode index).2).map fun rightValue =>
        (leftValue, rightValue)
  encode := fun value =>
    Problib.Countable.Pair.encode (first.encode value.1, second.encode value.2)
  decode_encode := by
    intro value
    rw [Problib.Countable.Pair.decode_encode
      (first.encode value.1, second.encode value.2)]
    rw [first.decode_encode value.1, Option.bind_some,
      second.decode_encode value.2, Option.map_some]
  encode_decode := by
    intro index value decoded
    cases firstDecoded : first.decode (Problib.Countable.Pair.decode index).1 with
    | none => rw [firstDecoded] at decoded; simp at decoded
    | some leftValue =>
        cases secondDecoded : second.decode (Problib.Countable.Pair.decode index).2 with
        | none =>
            rw [firstDecoded, Option.bind_some, secondDecoded] at decoded
            simp at decoded
        | some rightValue =>
            rw [firstDecoded, Option.bind_some, secondDecoded, Option.map_some] at decoded
            rw [← Option.some.inj decoded,
              first.encode_decode _ leftValue firstDecoded,
              second.encode_decode _ rightValue secondDecoded]
            exact Problib.Countable.Pair.encode_decode index

/-- A sum splits the naturals by parity: the left summand takes the even
naturals and the right summand the odd ones. -/
@[trust_claim] def sum {left right : Type} (first : Enumeration left)
    (second : Enumeration right) : Enumeration (Sum left right) where
  decode := fun index =>
    if index % 2 = 0 then (first.decode (index / 2)).map Sum.inl
    else (second.decode (index / 2)).map Sum.inr
  encode
    | .inl leftValue => 2 * first.encode leftValue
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
        have halved :
            (2 * second.encode rightValue + 1) / 2 = second.encode rightValue := by omega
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
      transport (fun _ coordinate => coordinate.elim0) (fun _ => ())
        (fun _ => rfl) (fun table => funext fun coordinate => coordinate.elim0) unit
  | extent + 1 =>
      transport (fun pair => Fin.cases pair.1 pair.2)
        (fun table => (table 0, fun coordinate => table coordinate.succ))
        (fun pair => by simp)
        (fun table => funext fun coordinate => by
          induction coordinate using Fin.cases with
          | zero => simp
          | succ position => simp)
        (element.product (finPower element extent))

/-- A table over a shape's index is a table of tables, one per leading
coordinate. -/
@[trust_claim] def shapePower {carrier : Type} (element : Enumeration carrier) :
    (shape : Shape) → Enumeration (Shape.Index shape → carrier)
  | [] =>
      transport (fun value _ => value) (fun table => table ())
        (fun _ => rfl) (fun _ => rfl) element
  | _ :: rest =>
      transport (fun table index => table index.1 index.2)
        (fun table coordinate index => table (coordinate, index))
        (fun _ => rfl) (fun _ => rfl)
        (finPower (shapePower element rest) _)

/-- A shape's index set is a nested pair of bounded extents. -/
@[trust_claim] def shapeIndex : (shape : Shape) → Enumeration (Shape.Index shape)
  | [] => unit
  | extent :: rest => (fin extent).product (shapeIndex rest)

end Enumeration

/-- The enumeration syntactic countability evidence names. It follows the
evidence and not the type, so the superposition rule that reads it is pinned by
the program text alone. -/
@[trust_claim] def Countable.enumeration (base : Base) :
    {ty : Ty} → Countable ty → Enumeration (ty.denote base)
  | _, .unit => Enumeration.unit
  | _, .bool => Enumeration.bool
  | _, .nat => Enumeration.nat
  | _, .index shape => Enumeration.shapeIndex shape
  | _, .product left right =>
      (Countable.enumeration base left).product (Countable.enumeration base right)
  | _, .sum left right =>
      (Countable.enumeration base left).sum (Countable.enumeration base right)
  | _, .tensor shape element =>
      Enumeration.shapePower (Countable.enumeration base element) shape

/-- Countable key carriers have total pure values. -/
theorem Countable.total : {ty : Ty} → Countable ty → ty.total = true
  | _, .unit | _, .bool | _, .nat | _, .index _ => rfl
  | _, .product left right | _, .sum left right =>
      Bool.and_eq_true_iff.mpr ⟨left.total, right.total⟩
  | _, .tensor _ element => element.total

/-- The current countable grammar supplies precisely the memo key grammar. -/
def Countable.key : {ty : Ty} → Countable ty → Key ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .index shape => .index shape
  | _, .product left right => .product left.key right.key
  | _, .sum left right => .sum left.key right.key
  | _, .tensor shape element => .tensor shape element.key

/-- Reflect the existing key grammar without expanding its supported carriers. -/
def Key.infer : (ty : Ty) → Option (Key ty)
  | .unit => some .unit
  | .bool => some .bool
  | .nat => some .nat
  | .index shape => some (.index shape)
  | .product left right => do return .product (← infer left) (← infer right)
  | .sum left right => do return .sum (← infer left) (← infer right)
  | .tensor shape element => (infer element).map (.tensor shape)
  | _ => none

@[trust_claim] theorem Key.infer_eq : {ty : Ty} → (key : Key ty) → infer ty = some key
  | _, .unit | _, .bool | _, .nat | _, .index _ => rfl
  | _, .product left right => by simp [infer, infer_eq left, infer_eq right]
  | _, .sum left right => by simp [infer, infer_eq left, infer_eq right]
  | _, .tensor _ element => by simp [infer, infer_eq element]

end RePPL.Ch
