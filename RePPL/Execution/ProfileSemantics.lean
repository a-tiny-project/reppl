module

public import RePPL.Choir.Binary64.Word
public import RePPL.Execution.Storage
public import RePPL.Ch.Syntax.Shape
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.ProfileSemantics

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Choir.Binary64

def _root_.RePPL.Execution.Storage.WideWeight.meaning (weight : Storage.WideWeight) : Polar.Value :=
  Word.scaledMeaning weight.significandBits weight.exponentBits

def _root_.RePPL.Execution.Storage.WideWeight.exponent (weight : Storage.WideWeight) : Int :=
  Word.signed weight.exponentBits

def _root_.RePPL.Execution.Storage.WideWeight.exponentInRange (weight : Storage.WideWeight) :
    Prop :=
  -4611686018427387904 < weight.exponent ∧ weight.exponent < 4611686018427387904

def _root_.RePPL.Execution.Storage.WideWeight.canonical (weight : Storage.WideWeight) : Prop :=
  ∃ significand : Rat,
    Word.meaning weight.significandBits = .finite significand ∧
      (significand = 0 ∨ (1 ≤ significand.abs ∧ significand.abs < 2))

def _root_.RePPL.Execution.Storage.WideWeight.inDomain (weight : Storage.WideWeight)
    (domain : Domain) : Prop :=
  ∃ value : Rat, weight.meaning = .finite value ∧ domain.HoldsRat value = true

inductive RealWords where
  | scalar (bits : UInt64)
  | pair (words : Storage.WideWeight)
  deriving DecidableEq, Repr

def RealWords.meaning : RealWords → Polar.Value
  | .scalar bits => Word.meaning bits
  | .pair words => words.meaning

@[reducible] def ProfileValue (profile : Identity.ProfileKey) : Ty → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => UInt64
  | .real _ => RealWords
  | .index shape => Shape.Index shape
  | .product left right => ProfileValue profile left × ProfileValue profile right
  | .sum left right => ProfileValue profile left ⊕ ProfileValue profile right
  | .tensor shape element => Shape.Index shape → ProfileValue profile element
  | .atom | .arrow _ _ | .thunk _ _ | .data _ _ _ => Empty

abbrev ProfileEnv (profile : Identity.ProfileKey) (context : Ctx) :=
  {ty : Ty} → Var context ty → ProfileValue profile ty

inductive RepresentationSite where
  | stored
  | boundary
  deriving DecidableEq, Repr

def pairLayout (profile : Identity.ProfileKey) (site : RepresentationSite) (domain : Domain) :
    Bool :=
  site == .stored && profile.weightMode == .wide && (domain == .nonneg || domain == .positive)

def fieldWidth (profile : Identity.ProfileKey) (site : RepresentationSite) : Ty → Nat
  | .unit => 0
  | .bool | .nat => 1
  | .real domain => if pairLayout profile site domain then 2 else 1
  | .index shape => shape.length
  | .product left right => fieldWidth profile site left + fieldWidth profile site right
  | .sum left right => 1 + fieldWidth profile site left + fieldWidth profile site right
  | .tensor shape element => shape.foldr Nat.mul 1 * fieldWidth profile site element
  | .atom | .arrow _ _ | .thunk _ _ | .data _ _ _ => 0

def tensorPosition : (shape : Shape) → Shape.Index shape → Nat
  | [], _ => 0
  | _ :: rest, index => index.1.val * rest.foldr Nat.mul 1 + tensorPosition rest index.2

def IndexWordsRep : (shape : Shape) → List UInt64 → Shape.Index shape → Prop
  | [], words, _ => words = []
  | _ :: rest, words, index =>
      ∃ head tail, words = head :: tail ∧ head.toNat = index.1.val ∧ IndexWordsRep rest tail index.2

def NativeFieldRep (profile : Identity.ProfileKey) (site : RepresentationSite) :
    (ty : Ty) → List UInt64 → ProfileValue profile ty → Prop
  | .unit, words, _ => words = []
  | .bool, words, value => words = [if value = true then 1 else 0]
  | .nat, words, value => words = [value]
  | .real domain, words, .scalar bits => pairLayout profile site domain = false ∧ words = [bits]
  | .real domain, words, .pair value =>
      pairLayout profile site domain = true ∧ words = [value.significandBits, value.exponentBits]
  | .index shape, words, value => IndexWordsRep shape words value
  | .product left right, words, value =>
      ∃ first second,
        words = first ++ second ∧
          NativeFieldRep profile site left first value.1 ∧
          NativeFieldRep profile site right second value.2
  | .sum left right, words, .inl value =>
      ∃ active inactive,
        words = (0 :: active) ++ inactive ∧
          NativeFieldRep profile site left active value ∧
          inactive.length = fieldWidth profile site right
  | .sum left right, words, .inr value =>
      ∃ inactive active,
        words = (1 :: inactive) ++ active ∧
          inactive.length = fieldWidth profile site left ∧
          NativeFieldRep profile site right active value
  | .tensor shape element, words, value =>
      words.length = shape.foldr Nat.mul 1 * fieldWidth profile site element ∧
        ∀ index,
          NativeFieldRep profile site element
            ((words.drop (tensorPosition shape index * fieldWidth profile site element)).take
              (fieldWidth profile site element))
            (value index)
  | .atom, _, value | .arrow _ _, _, value | .thunk _ _, _, value | .data _ _ _, _, value =>
      nomatch value

def InactiveZero (profile : Identity.ProfileKey) :
    (ty : Ty) → List UInt64 → ProfileValue profile ty → Prop
  | .product left right, words, value =>
      InactiveZero profile left (words.take (fieldWidth profile .boundary left)) value.1 ∧
        InactiveZero profile right (words.drop (fieldWidth profile .boundary left)) value.2
  | .sum left _right, words, .inl value =>
      InactiveZero profile left ((words.drop 1).take (fieldWidth profile .boundary left)) value ∧
        ∀ word ∈ words.drop (1 + fieldWidth profile .boundary left), word = 0
  | .sum left right, words, .inr value =>
      (∀ word ∈ (words.drop 1).take (fieldWidth profile .boundary left), word = 0) ∧
        InactiveZero profile right (words.drop (1 + fieldWidth profile .boundary left)) value
  | .tensor shape element, words, value =>
      ∀ index,
        InactiveZero profile element
          ((words.drop (tensorPosition shape index * fieldWidth profile .boundary element)).take
            (fieldWidth profile .boundary element))
          (value index)
  | _, _, _ => True

def BoundaryRep (profile : Identity.ProfileKey) (ty : Ty) (words : List UInt64)
    (value : ProfileValue profile ty) : Prop :=
  NativeFieldRep profile .boundary ty words value ∧ InactiveZero profile ty words value

def StoredRowRep (profile : Identity.ProfileKey) {ty : Ty} (row : Storage.StoredRow ty)
    (outcome : ProfileValue profile ty) (weight : Polar.Value) (ordinal : Nat) : Prop :=
  profile.weightMode = .wide ∧
    NativeFieldRep profile .stored ty row.outcomeWords.toList outcome ∧
    row.weight.meaning = weight ∧
    row.traversalOrdinal = ordinal

theorem IndexWordsRep.length :
    (shape : Shape) →
      (words : List UInt64) →
      (index : Shape.Index shape) →
      IndexWordsRep shape words index →
      words.length = shape.length
  | [], words, _, represented => congrArg List.length represented
  | _ :: rest, words, index, represented => by
      obtain ⟨head, tail, rfl, _, related⟩ := represented
      exact congrArg Nat.succ (IndexWordsRep.length rest tail index.2 related)

@[trust_claim] theorem NativeFieldRep.length (profile : Identity.ProfileKey)
    (site : RepresentationSite) :
    (ty : Ty) →
      (words : List UInt64) →
      (value : ProfileValue profile ty) →
      NativeFieldRep profile site ty words value →
      words.length = fieldWidth profile site ty
  | .unit, words, _, represented => congrArg List.length represented
  | .bool, words, value, represented => by
      change words = [if value = true then 1 else 0] at represented
      rw [represented]
      rfl
  | .nat, words, value, represented => by
      change words = [value] at represented
      rw [represented]
      rfl
  | .real domain, words, .scalar bits, represented => by
      obtain ⟨layout, rfl⟩ := represented
      simp only [fieldWidth, layout, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
  | .real domain, words, .pair value, represented => by
      obtain ⟨layout, rfl⟩ := represented
      simp only [fieldWidth, layout, ↓reduceIte, List.length_cons, List.length_nil]
  | .index shape, words, value, represented => IndexWordsRep.length shape words value represented
  | .product left right, words, value, represented => by
      obtain ⟨first, second, rfl, firstRep, secondRep⟩ := represented
      rw [List.length_append, NativeFieldRep.length profile site left first value.1 firstRep,
        NativeFieldRep.length profile site right second value.2 secondRep]
      rfl
  | .sum left right, words, .inl value, represented => by
      obtain ⟨active, inactive, rfl, activeRep, inactiveLength⟩ := represented
      simp only [List.length_append, List.length_cons,
        NativeFieldRep.length profile site left active value activeRep, inactiveLength, fieldWidth]
      omega
  | .sum left right, words, .inr value, represented => by
      obtain ⟨inactive, active, rfl, inactiveLength, activeRep⟩ := represented
      simp only [List.length_append, List.length_cons, inactiveLength,
        NativeFieldRep.length profile site right active value activeRep, fieldWidth]
      omega
  | .tensor _ _, _, _, represented => represented.1
  | .atom, _, value, _ | .arrow _ _, _, value, _ | .thunk _ _, _, value, _ | .data _ _ _, _, value, _ =>
      nomatch value

theorem BoundaryRep.length {profile : Identity.ProfileKey} {ty : Ty} {words : List UInt64}
    {value : ProfileValue profile ty} (represented : BoundaryRep profile ty words value) :
    words.length = fieldWidth profile .boundary ty :=
  NativeFieldRep.length profile .boundary ty words value represented.1

@[trust_claim] theorem StoredRowRep.ordinal {profile : Identity.ProfileKey} {ty : Ty}
    {row : Storage.StoredRow ty} {outcome : ProfileValue profile ty} {weight : Polar.Value}
    {ordinal : Nat} (represented : StoredRowRep profile row outcome weight ordinal) :
    row.traversalOrdinal = ordinal :=
  represented.2.2.2

theorem pairLayout_scalarPrecision_invariant (profile : Identity.ProfileKey)
    (precision : Identity.ScalarPrecision) (site : RepresentationSite) (domain : Domain) :
    pairLayout { profile with scalarPrecision := precision } site domain =
      pairLayout profile site domain :=
  rfl

theorem pairLayout_f32_wide (profile : Identity.ProfileKey)
    (_precision : profile.scalarPrecision = .f32) (wide : profile.weightMode = .wide)
    {domain : Domain} (weighted : domain = .nonneg ∨ domain = .positive) :
    pairLayout profile .stored domain = true := by
  unfold pairLayout
  rcases weighted with rfl | rfl <;> simp [wide]

theorem fieldWidth_f32_wide_weight (profile : Identity.ProfileKey)
    (precision : profile.scalarPrecision = .f32) (wide : profile.weightMode = .wide)
    {domain : Domain} (weighted : domain = .nonneg ∨ domain = .positive) :
    fieldWidth profile .stored (.real domain) = 2 := by
  simp only [fieldWidth, pairLayout_f32_wide profile precision wide weighted, ↓reduceIte]

end RePPL.Execution.ProfileSemantics
