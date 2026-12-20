module

public import RePPL.Execution.Observation
public import Probability.Countable.Coding
public import Probability.Countable.Bijection

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Probability.Status

open RePPL.Execution.Observation Probability.Countable

def optionCode {α : Type} (code : α → Nat) : Option α → Nat
  | none => 0
  | some value => code value + 1

theorem optionCode_injective {α : Type} {code : α → Nat} (injective : Function.Injective code) :
    Function.Injective (optionCode code) := by
  intro left right equal
  cases left <;> cases right <;> simp only [optionCode] at equal
  · rfl
  · exact False.elim (Nat.noConfusion equal)
  · exact False.elim (Nat.noConfusion equal)
  · exact congrArg some (injective (Nat.succ.inj equal))

private theorem map_injective {α β : Type} {f : α → β} (injective : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro left
  induction left with
  | nil => intro right equal; cases right <;> simp_all
  | cons head tail ih =>
      intro right equal
      cases right with
      | nil => cases equal
      | cons other rest =>
          have both := List.cons.inj equal
          rw [injective both.1, ih both.2]

def stringCode (value : String) : Nat := Pair.encodeList (value.toList.map Char.toNat)

theorem stringCode_injective : Function.Injective stringCode := by
  intro left right equal
  apply String.toList_injective
  exact map_injective (fun _ _ equal => Char.toNat_inj.mp equal) (Pair.encodeList_injective equal)

def phaseCode : Phase → Nat
  | .compilation => 0
  | .validation => 1
  | .execution => 2
  | .observation => 3

theorem phaseCode_injective : Function.Injective phaseCode := by
  intro left right equal
  cases left <;> cases right <;> simp_all [phaseCode]

def classificationCode : Classification → Nat
  | .unclassified => 0
  | .sourceFailure => 1
  | .budgetExhaustion => 2
  | .arenaMissing => 3
  | .validationRefusal => 4
  | .executionRefusal => 5
  | .observationRefusal => 6

theorem classificationCode_injective : Function.Injective classificationCode := by
  intro left right equal
  cases left <;> cases right <;> simp_all [classificationCode]

def provenanceCode (value : Provenance) : Nat :=
  Pair.encodeList [stringCode value.module, optionCode id value.sourceSite,
    optionCode Pair.encodeList value.path, optionCode id value.event]

theorem provenanceCode_injective : Function.Injective provenanceCode := by
  intro left right equal
  have fields := Pair.encodeList_injective equal
  simp only [List.cons.injEq, and_true] at fields
  have hm := stringCode_injective fields.1
  have hs := optionCode_injective (fun _ _ equal => equal) fields.2.1
  have hp := optionCode_injective Pair.encodeList_injective fields.2.2.1
  have he := optionCode_injective (fun _ _ equal => equal) fields.2.2.2
  cases left
  cases right
  cases hm
  cases hs
  cases hp
  cases he
  rfl

def statusCode (value : Status) : Nat :=
  Pair.encodeList [phaseCode value.phase, optionCode UInt32.toNat value.code,
    optionCode UInt64.toNat value.tag, optionCode stringCode value.reason,
    optionCode provenanceCode value.first, classificationCode value.classification]

theorem statusCode_injective : Function.Injective statusCode := by
  intro left right equal
  have fields := Pair.encodeList_injective equal
  simp only [List.cons.injEq, and_true] at fields
  have hp := phaseCode_injective fields.1
  have hc := optionCode_injective (fun _ _ equal => UInt32.toNat_inj.mp equal) fields.2.1
  have ht := optionCode_injective (fun _ _ equal => UInt64.toNat_inj.mp equal) fields.2.2.1
  have hr := optionCode_injective stringCode_injective fields.2.2.2.1
  have hf := optionCode_injective provenanceCode_injective fields.2.2.2.2.1
  have hk := classificationCode_injective fields.2.2.2.2.2
  cases left
  cases right
  cases hp
  cases hc
  cases ht
  cases hr
  cases hf
  cases hk
  rfl

noncomputable def statusAt (index : Nat) : Option Status := decodeOf statusCode index

theorem statusAt_code (status : Status) : statusAt (statusCode status) = some status :=
  decodeOf_code statusCode_injective status

theorem code_statusAt {index : Nat} {status : Status} (decoded : statusAt index = some status) :
    statusCode status = index :=
  code_of_decodeOf decoded

theorem statusAt_zero : statusAt 0 = none := by
  apply decodeOf_eq_none.mpr
  intro status equal
  change Pair.encode _ + 1 = 0 at equal
  omega

end RePPL.Execution.Probability.Status
