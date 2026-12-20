module

public import RePPL.Execution.Error.QuotientBounds
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Error.DrawThresholds

open RePPL.Ch RePPL.Ch.Carrier.Domain RePPL.Ch.Syntax.Type RePPL.Choir.Binary64
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind

def ProfileLessLaw (left right : ProfileSemantics.RealWords) (choice : Bool) : Prop :=
  ∃ a b : Rat, left.meaning = .finite a ∧ right.meaning = .finite b ∧ choice = decide (a < b)

theorem ProfileLessLaw.correct {left right : ProfileSemantics.RealWords} {choice : Bool} {a b : Rat}
    (law : ProfileLessLaw left right choice) (leftRead : left.meaning = .finite a)
    (rightRead : right.meaning = .finite b) :
    choice = true ↔ lt (selection.ofRat a) (selection.ofRat b) := by
  obtain ⟨first, second, firstRead, secondRead, decision⟩ := law
  have firstSame := Polar.Value.finite.inj (firstRead.symm.trans leftRead)
  have secondSame := Polar.Value.finite.inj (secondRead.symm.trans rightRead)
  subst first
  subst second
  rw [decision, decide_eq_true_eq]
  exact (ofRat_lt_iff _ _).symm

@[trust_claim] theorem ProfileLessLaw.exact {left right : ProfileSemantics.RealWords}
    {choice : Bool} {x y : DomainReal} (law : ProfileLessLaw left right choice)
    (leftRelated : ValueRelations.ScalarError 0 left x)
    (rightRelated : ValueRelations.ScalarError 0 right y) : choice = true ↔ lt x y := by
  obtain ⟨a, leftRead, rfl⟩ := leftRelated.zero
  obtain ⟨b, rightRead, rfl⟩ := rightRelated.zero
  exact law.correct leftRead rightRead

@[trust_claim] theorem ProfileLessLaw.margin_true {left right : ProfileSemantics.RealWords}
    {choice : Bool} {first second : Rat} {x y : DomainReal} (law : ProfileLessLaw left right choice)
    (leftRelated : ValueRelations.ScalarError first left x)
    (rightRelated : ValueRelations.ScalarError second right y)
    (margin : lt (add x (selection.ofRat first)) (sub y (selection.ofRat second))) :
    choice = true := by
  obtain ⟨a, leftRead, leftClose⟩ := leftRelated
  obtain ⟨b, rightRead, rightClose⟩ := rightRelated
  exact (law.correct leftRead rightRead).mpr (leftClose.separated_less rightClose margin)

@[trust_claim] theorem ProfileLessLaw.margin_false {left right : ProfileSemantics.RealWords}
    {choice : Bool} {first second : Rat} {x y : DomainReal} (law : ProfileLessLaw left right choice)
    (leftRelated : ValueRelations.ScalarError first left x)
    (rightRelated : ValueRelations.ScalarError second right y)
    (margin : le (add y (selection.ofRat second)) (sub x (selection.ofRat first))) :
    choice = false := by
  obtain ⟨a, leftRead, leftClose⟩ := leftRelated
  obtain ⟨b, rightRead, rightClose⟩ := rightRelated
  have impossible := leftClose.separated_not_less rightClose margin
  cases choice with
  | false => rfl
  | true => exact False.elim (impossible ((law.correct leftRead rightRead).mp rfl))

theorem ProfileLessLaw.tie {left right : ProfileSemantics.RealWords} {choice : Bool}
    {value : DomainReal} (law : ProfileLessLaw left right choice)
    (leftRelated : ValueRelations.ScalarError 0 left value)
    (rightRelated : ValueRelations.ScalarError 0 right value) : choice = false := by
  cases choice with
  | false => rfl
  | true => exact False.elim (lt_irrefl value ((law.exact leftRelated rightRelated).mp rfl))

def ProfileZeroLaw (input : ProfileSemantics.RealWords) (choice : Bool) : Prop :=
  ∃ value : Rat, input.meaning = .finite value ∧ choice = decide (value = 0)

@[trust_claim] theorem ProfileZeroLaw.exact {input : ProfileSemantics.RealWords} {choice : Bool}
    {ideal : DomainReal} (law : ProfileZeroLaw input choice)
    (related : ValueRelations.ScalarError 0 input ideal) : choice = true ↔ ideal = zero := by
  obtain ⟨value, read, rfl⟩ := related.zero
  obtain ⟨decoded, represented, decision⟩ := law
  have same := Polar.Value.finite.inj (read.symm.trans represented)
  subst decoded
  rw [decision, decide_eq_true_eq, ← ofRat_zero]
  exact ⟨congrArg selection.ofRat, fun same => ofRat_injective same⟩

@[trust_claim] theorem ProfileZeroLaw.positive_margin {input : ProfileSemantics.RealWords}
    {choice : Bool} {ideal : DomainReal} {error floor : Rat} (law : ProfileZeroLaw input choice)
    (related : ValueRelations.ScalarError error input ideal)
    (floorBelow : le (selection.ofRat floor) ideal) (margin : error < floor) : choice = false := by
  obtain ⟨value, read, close⟩ := related
  have positive : lt zero (selection.ofRat (floor - error)) := by
    rw [← ofRat_zero]
    exact (ofRat_lt_iff _ _).mpr (by grind)
  have shifted := add_le_add floorBelow (le_refl (neg (selection.ofRat error)))
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← ofRat_sub] at shifted
  have actualPositive := lt_of_lt_of_le positive (le_trans shifted close.lower)
  obtain ⟨decoded, represented, decision⟩ := law
  have same := Polar.Value.finite.inj (read.symm.trans represented)
  subst decoded
  have notZero : value ≠ 0 := by
    intro equal
    rw [equal, ofRat_zero] at actualPositive
    exact lt_irrefl zero actualPositive
  rw [decision]
  exact decide_eq_false notZero

inductive DrawBranch where
  | empty
  | nonemptyZero
  | positive
  deriving DecidableEq, Repr

def drawBranch (count : Nat) (zeroTotal : Bool) : DrawBranch :=
  if count = 0 then .empty
  else if zeroTotal then .nonemptyZero
  else .positive

@[trust_claim] theorem fallback_branch_transport {profileCount idealCount : Nat}
    {profileZero idealZero : Bool} (count : profileCount = idealCount)
    (zeroTotal : profileZero = idealZero) :
    drawBranch profileCount profileZero = drawBranch idealCount idealZero := by
  rw [count, zeroTotal]

theorem fallback_value_transport {profile : Identity.ProfileKey} {ty : Ty}
    {profileChoice idealChoice : Bool} {yesAccuracy noAccuracy : ValueRelations.Accuracy ty}
    {yes no : ProfileSemantics.ProfileValue profile ty}
    {yesIdeal noIdeal : ty.denote Carrier.Base.base} (sameBranch : profileChoice = idealChoice)
    (yesRelated : ValueRelations.ValueRel profile yesAccuracy yes yesIdeal)
    (noRelated : ValueRelations.ValueRel profile noAccuracy no noIdeal) :
    ValueRelations.ValueRel profile (if idealChoice then yesAccuracy else noAccuracy)
      (if profileChoice then yes else no) (if idealChoice then yesIdeal else noIdeal) := by
  rw [sameBranch]
  exact ValueRelations.ValueRel.select idealChoice yesRelated noRelated

@[trust_claim] theorem ProfileZeroLaw.iff_ratio_zero {input : ProfileSemantics.RealWords}
    {choice : Bool} {ideal : DomainReal} {lo hi : Rat} (law : ProfileZeroLaw input choice)
    (related : ValueRelations.ScalarRatioError lo hi input ideal) :
    choice = true ↔ ideal = zero := by
  obtain ⟨value, read, close⟩ := related
  obtain ⟨decoded, represented, decision⟩ := law
  have same := Polar.Value.finite.inj (read.symm.trans represented)
  subst decoded
  rw [decision, decide_eq_true_eq]
  constructor
  · intro valueZero
    rw [valueZero, ofRat_zero] at close
    exact close.zero_iff.mp rfl
  · intro idealZero
    have actualZero := close.zero_iff.mpr idealZero
    rw [← ofRat_zero] at actualZero
    exact ofRat_injective actualZero

/-- Floor-free positive-total test under `RatioClose`: `0 < ideal` guarantees `choice = false`
at every scale without any evidence floor premise. -/
@[trust_claim] theorem ProfileZeroLaw.of_ratio_positive {input : ProfileSemantics.RealWords}
    {choice : Bool} {ideal : DomainReal} {lo hi : Rat} (law : ProfileZeroLaw input choice)
    (related : ValueRelations.ScalarRatioError lo hi input ideal) (positive : lt zero ideal) :
    choice = false := by
  cases choice with
  | false => rfl
  | true => exact False.elim (nonzero_of_positive positive ((law.iff_ratio_zero related).mp rfl))

@[trust_claim] theorem ProfileZeroLaw.iff_log_zero {input : ProfileSemantics.RealWords}
    {choice : Bool} {ideal : DomainReal} {radius : Rat} (law : ProfileZeroLaw input choice)
    (related : ValueRelations.ScalarLogError radius input ideal) :
    choice = true ↔ ideal = zero := by
  obtain ⟨value, read, close⟩ := related
  obtain ⟨decoded, represented, decision⟩ := law
  have same := Polar.Value.finite.inj (read.symm.trans represented)
  subst decoded
  rw [decision, decide_eq_true_eq]
  constructor
  · intro valueZero
    rw [valueZero, ofRat_zero] at close
    exact close.zero_iff.mp rfl
  · intro idealZero
    have actualZero := close.zero_iff.mpr idealZero
    rw [← ofRat_zero] at actualZero
    exact ofRat_injective actualZero

/-- Floor-free positive-total test under `LogClose`. -/
@[trust_claim] theorem ProfileZeroLaw.of_log_positive {input : ProfileSemantics.RealWords}
    {choice : Bool} {ideal : DomainReal} {radius : Rat} (law : ProfileZeroLaw input choice)
    (related : ValueRelations.ScalarLogError radius input ideal) (positive : lt zero ideal) :
    choice = false := by
  cases choice with
  | false => rfl
  | true => exact False.elim (nonzero_of_positive positive ((law.iff_log_zero related).mp rfl))

end RePPL.Execution.Error.DrawThresholds
