module

public import RePPL.Execution.RawTrace

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution

instance UniformUse.wordStepDecidable : (s t : Word.WordState) → (word : BitVec 64) →
    Decidable (Word.WordStep s word t)
  | ⟨sa, sb, sc, sd⟩, ⟨ta, tb, tc, td⟩, .ofFin word =>
  if result : BitVec.ofFin word = (sa + sd).rotateLeft 23 + sa then
    if a : ta = sa ^^^ (sd ^^^ sb) then
      if b : tb = sb ^^^ (sc ^^^ sa) then
        if c : tc = (sc ^^^ sa) ^^^ (sb <<< 17) then
          if d : td = (sd ^^^ sb).rotateLeft 45 then .isTrue ⟨result, a, b, c, d⟩
          else .isFalse fun step => d step.nextD
        else .isFalse fun step => c step.nextC
      else .isFalse fun step => b step.nextB
    else .isFalse fun step => a step.nextA
  else .isFalse fun step => result step.result

structure UniformUse {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner} (trace : RawTrace.Trace key) where
  borrowBegin : Fin trace.events.size
  request : Fin trace.events.size
  primitive : Fin trace.events.size
  returned : Fin trace.events.size
  deriving DecidableEq

namespace UniformUse

variable {owner : Identity.ArtifactInstance} {key : Identity.RunKey owner}
  {trace : RawTrace.Trace key}

def primitive? (use : UniformUse trace) : Option (Primitive.PrimitiveEvent key) :=
  trace.events[use.primitive].primitive

def returnedBits? (use : UniformUse trace) : Option UInt64 :=
  trace.events[use.returned].fields.returnedBits

def NoBorrowEnd (use : UniformUse trace) : Prop :=
  ∀ entry ∈ trace.events.toList.zipIdx,
    ¬ (use.borrowBegin.val < entry.2 ∧ entry.2 < use.returned.val ∧
      entry.1.kind = .chainBorrowEnd ∧ entry.1.fields.chainBorrow = some use.borrowBegin.val)

def Links (use : UniformUse trace) (word : Primitive.PrimitiveEvent key) : Prop :=
  let borrow := trace.events[use.borrowBegin]
  let request := trace.events[use.request]
  let read := trace.events[use.primitive]
  let returned := trace.events[use.returned]
  borrow.kind = .chainBorrowBegin ∧
    request.kind = .primitiveRequest ∧
    read.kind = .primitiveRead ∧
    returned.kind = .primitiveReturn ∧
    use.borrowBegin.val < use.request.val ∧
    use.request.val < use.primitive.val ∧
    use.primitive.val < use.returned.val ∧
    request.fields.chainBorrow = some use.borrowBegin.val ∧
    read.fields.chainBorrow = some use.borrowBegin.val ∧
    returned.fields.chainBorrow = some use.borrowBegin.val ∧
    read.fields.request = some use.request.val ∧
    returned.fields.request = some use.request.val ∧
    returned.fields.primitiveOrdinal = some word.ordinal ∧
    request.origin = returned.origin ∧
    request.fields.adapter = some .uniform ∧
    returned.fields.adapter = some .uniform ∧
    request.fields.stage = read.fields.stage ∧
    read.fields.stage = returned.fields.stage ∧
    request.fields.activation = read.fields.activation ∧
    read.fields.activation = returned.fields.activation ∧
    borrow.primitive = none ∧
    request.primitive = none ∧
    returned.primitive = none ∧
    word.cursorAfter = word.cursorBefore + 1 ∧
    Word.WordStep word.before word.word word.after ∧
    (trace.events.toList.countP fun event =>
        event.primitive.any fun candidate => candidate.ordinal == word.ordinal) = 1 ∧
    (trace.events.toList.countP fun event =>
        event.primitive.isSome && event.fields.request == some use.request.val) = 1 ∧
    use.NoBorrowEnd

def Parts (use : UniformUse trace) (word : Option (Primitive.PrimitiveEvent key))
    (bits : Option UInt64) : Prop :=
  word.elim False fun primitive => bits.elim False fun _ => use.Links primitive

def WellFormed (use : UniformUse trace) : Prop := use.Parts use.primitive? use.returnedBits?

instance noBorrowEndDecidable (use : UniformUse trace) : Decidable use.NoBorrowEnd := by
  unfold NoBorrowEnd
  infer_instance

instance linksDecidable (use : UniformUse trace) (word : Primitive.PrimitiveEvent key) :
    Decidable (use.Links word) := by
  unfold Links
  dsimp only
  infer_instance

def partsDecidable (use : UniformUse trace) :
    (word : Option (Primitive.PrimitiveEvent key)) →
      (bits : Option UInt64) →
      Decidable (use.Parts word bits)
  | none, _ => .isFalse id
  | some _, none => .isFalse id
  | some word, some _ => linksDecidable use word

instance wellFormedDecidable (use : UniformUse trace) : Decidable use.WellFormed :=
  partsDecidable use use.primitive? use.returnedBits?

def check (use : UniformUse trace) : Bool := decide use.WellFormed

theorem check_iff (use : UniformUse trace) : use.check = true ↔ use.WellFormed := by
  simp only [check, decide_eq_true_eq]

theorem check_false_iff (use : UniformUse trace) : use.check = false ↔ ¬ use.WellFormed := by
  constructor
  · intro absent formed
    have present := (check_iff use).mpr formed
    rw [absent] at present
    contradiction
  · intro missing
    cases observed : use.check with
    | false => rfl
    | true => exact False.elim (missing ((check_iff use).mp observed))

def checked? (use : UniformUse trace) :
    Option {candidate : UniformUse trace // candidate.WellFormed} :=
  if valid : use.WellFormed then some ⟨use, valid⟩ else none

def ofIndices? (trace : RawTrace.Trace key) (borrowBegin request primitive returned : Nat) :
    Option {use : UniformUse trace // use.WellFormed} :=
  if a : borrowBegin < trace.events.size then
    if b : request < trace.events.size then
      if c : primitive < trace.events.size then
        if d : returned < trace.events.size then
          checked? ⟨⟨borrowBegin, a⟩, ⟨request, b⟩, ⟨primitive, c⟩, ⟨returned, d⟩⟩
        else none
      else none
    else none
  else none

@[simp] theorem checked_isSome (use : UniformUse trace) : (use.checked?).isSome = use.check := by
  by_cases valid : use.WellFormed <;> simp [checked?, check, valid]

theorem checked_available (use : UniformUse trace) :
    (use.checked?).isSome = true ↔ use.WellFormed := by
  simp [checked?]

theorem checked_unavailable (use : UniformUse trace) :
    (use.checked?).isSome = false ↔ ¬ use.WellFormed := by
  constructor
  · intro absent formed
    have present := (checked_available use).mpr formed
    rw [absent] at present
    contradiction
  · intro missing
    cases observed : (use.checked?).isSome with
    | false => rfl
    | true => exact False.elim (missing ((checked_available use).mp observed))

theorem wellFormed_primitive_available (use : UniformUse trace) (valid : use.WellFormed) :
    use.primitive?.isSome = true := by
  cases observed : use.primitive? with
  | none => simp [WellFormed, Parts, observed] at valid
  | some word => simp

theorem wellFormed_return_available (use : UniformUse trace) (valid : use.WellFormed) :
    use.returnedBits?.isSome = true := by
  cases observed : use.returnedBits? with
  | none =>
      cases primitive : use.primitive? <;> simp [WellFormed, Parts, observed, primitive] at valid
  | some bits => simp

end UniformUse

end RePPL.Execution
