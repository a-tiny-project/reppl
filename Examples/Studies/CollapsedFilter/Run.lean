module

public import RePPL.Inference.SMC.Statistic.Genealogy
public import RePPL.Ch.Syntax.Binding.Call
public import Examples.Studies.CollapsedFilter.Statistic

@[expose] public section

set_option autoImplicit false

/-! # W2's run over any row

The count-carrying step at a row that `read` turns into an observation. At row
`.real`, with `read` the row itself, one compiled module takes item lists of any
length. At row `.index [n]`, with `read` an entry of the observations, it is
`Statistic.lean`'s terms with a next slot beside the counts. `cap` stays fixed in
the module, since the carrier is a tensor of `cap + 1` slots.

The terms follow `Statistic.lean`'s branch for branch. Only the comparison
differs: a slot number there, the next slot here.
-/

namespace Examples.Studies.CollapsedFilter.Run

open RePPL

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Measurable.Evidence RePPL.Ch.Syntax RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Measurable.Substitution RePPL.Inference.SMC.Statistic RePPL.Inference.SMC.Statistic.Genealogy
open RePPL.Distributions
open Probability Probability.Measure

variable {context : Ctx} {row : Ty} {cap : Nat}

/-- The statistic and the next slot. `next` stands in for comparing slot numbers,
since a tensor of `cap + 1` numbers at each comparison outgrows the runtime's
literal lanes. -/
abbrev State (cap : Nat) : Ty := .product (Statistic.Counts cap) (.index [cap + 1])

/-- A choice above the row and the state. -/
abbrev Site (cap : Nat) (row : Ty) (context : Ctx) : Ctx :=
  .index [cap + 1] :: row :: State cap :: context

/-- The state's first-order type. -/
theorem stateType (cap : Nat) : FirstOrder (State cap) :=
  FirstOrder.product (Statistic.countsType cap) (FirstOrder.index [cap + 1])

section Reads

/-- The open tables at a site. -/
def opened : Val (Site cap row context) .nat := ch% state, row, choice ⊢ state.1.1

/-- The next slot at a site. -/
def nextSlot : Val (Site cap row context) (.index [cap + 1]) := ch% state, row, choice ⊢ state.2

/-- Whether the choice is the next slot. -/
def choseNext : Val (Site cap row context) .bool := ch% state, row, choice ⊢ choice == nextSlot

/-- Whether the choice is below the next slot, so an open table. -/
def belowNext : Val (Site cap row context) .bool :=
  ch% state, row, choice ⊢ match choice - nextSlot with
    | outside failed => true
    | inside slot => false

/-- The choice's table. -/
def chosenTable : Val (Site cap row context) Statistic.Table :=
  ch% state, row, choice ⊢ state.1.2[choice]

end Reads

/-- One slot's unnormalized seat mass: `c - d` at an open table, `θ + K d` at the
next, at `θ = 1` and `d = 1/2`, and nothing past it. -/
def massValue : Val (Site cap row context) (.real .nonneg) :=
  ch% toNNReal (if belowNext then toReal chosenTable.1 - (1/2 : ℝ)
    else if choseNext then 1 + (1/2 : ℝ) * toReal opened else 0)

/-- The statistic's draw of a slot. -/
def proposeCode : Code (row :: State cap :: context) .prob (.index [cap + 1]) :=
  Categorical.Code.code (cap + 1) (ch% ⟨(choice : Fin [cap + 1]) ↦ massValue⟩)

section Variances

variable (priorVariance likelihoodVariance : Val context (.real .positive))
  (read : Val (row :: context) (.real .all))

/-- The row's observation at a site. -/
def observedSite : Assignment (Site cap row context) (row :: context) :=
  Assignment.cons (ch% state, row, choice ⊢ row : Val (Site cap row context) row)
    (.base (Substitution.ofRenaming (Renaming.shift [_, _, _])))

/-- The arguments of the predictive at a choice. -/
def predictiveSite :
    Assignment (Site cap row context)
      [(.real .all), (.real .all), .nat, (.real .positive), (.real .positive)] :=
  Assignment.cons (read.call observedSite)
    (Assignment.cons (ch% chosenTable.2)
      (Assignment.cons (ch% chosenTable.1)
        (Assignment.cons (likelihoodVariance.rename (Renaming.shift [_, _, _]))
          (Assignment.cons (priorVariance.rename (Renaming.shift [_, _, _])) .nil))))

/-- The Normal predictive at a choice's slot. -/
def weightTerm : Val (Site cap row context) (.real .nonneg) :=
  ch% toNNReal (Normal.Statistic.predictiveCode.call (predictiveSite priorVariance likelihoodVariance read))

/-- The arguments of the growth at a slot of the update. -/
def growSite :
    Assignment (.index [cap + 1] :: Site cap row context) [(.real .all), (.real .all), .nat] :=
  Assignment.cons ((read.call observedSite).weaken _)
    (Assignment.cons
      (ch% state, row, choice, slot ⊢ state.1.2[slot].2 : Val
        (.index [cap + 1] :: Site cap row context) (.real .all))
      (Assignment.cons
        (ch% state, row, choice, slot ⊢ state.1.2[slot].1 : Val
          (.index [cap + 1] :: Site cap row context) .nat)
        .nil))

/-- The state after a choice: the slot grows, and a slot at or past the next one
opens a table while one remains. -/
def updateValue : Val (Site cap row context) (State cap) :=
  ch% state, row, choice ⊢
    ((if belowNext then opened else if opened < cap then opened + 1 else opened,
      ⟨(slot : Fin [cap + 1]) ↦ if slot == choice
        then Normal.Statistic.growCode.call (growSite read) else state.1.2[slot]⟩),
      if belowNext then nextSlot else match nextSlot + 1 with
        | outside failed => nextSlot
        | inside advanced => advanced)

/-- A choice fits unless it is the slot past the capacity. -/
def fitsValue : Val (Site cap row context) .bool :=
  let last : Fin (cap + 1) := ⟨cap, Nat.lt_succ_self cap⟩
  ch% state, row, choice ⊢ if choice == last then false else true

/-- The table count this choice attempts, read before `fits`: one more than the
open tables at or past the next slot. -/
def attemptedValue : Val (Site cap row context) (.real .all) :=
  ch% toReal (if belowNext then opened else opened + 1 : ℕ)

/-- The state before the first row. -/
def startState : Val context (State cap) :=
  let first : Fin (cap + 1) := ⟨0, Nat.succ_pos cap⟩
  ch% (Statistic.startValue, first)

/-- W2's lanes: the report is the attempted table count, combined by maximum. -/
def lanes (count cap : Nat) :
    Lanes count context row (State cap) (.index [cap + 1]) (.real .all) where
  start := startState
  propose := proposeCode
  weight := weightTerm priorVariance likelihoodVariance read
  update := updateValue read
  fits := fitsValue
  contribution := attemptedValue
  unit := ch% 0
  combine := ch% previous, current ⊢ if current < previous then previous else current
  across := ch% values ⊢ maximum values

/-- What a stored row keeps per lane: its seat, the seat's count and sum before
joining, and the seat's predictive. -/
abbrev Mark (cap : Nat) : Ty :=
  .product (.index [cap + 1]) (.product Statistic.Table (.real .nonneg))

/-- A lane's mark at a site. -/
def probe : Val (Site cap row context) (Mark cap) :=
  ch% state, row, choice ⊢ (choice, (chosenTable, weightTerm priorVariance likelihoodVariance read))

/-- A history cell before it is written. -/
def blankMark : Val context (Mark cap) :=
  let first : Fin (cap + 1) := ⟨0, Nat.succ_pos cap⟩
  ch% (first, ((0, 0), 0))

/-- W2's recording at a history. -/
def recording {capacity : Nat} (access : History.Access capacity context row) :
    Recording capacity context row (State cap) (.index [cap + 1]) (Mark cap) where
  access := access
  probe := probe priorVariance likelihoodVariance read
  blank := blankMark

end Variances

/-- The history of a row that is an observation's position. -/
def itemAccess (n : Nat) : History.Access n context (.index [n]) :=
  ⟨Statistic.cursorValue, ch% item ⊢ item⟩

/-- The mark's first-order type. -/
theorem markType (cap : Nat) : FirstOrder (Mark cap) :=
  FirstOrder.product (FirstOrder.index [cap + 1])
    (FirstOrder.product (FirstOrder.product FirstOrder.nat (FirstOrder.real .all))
      (FirstOrder.real .nonneg))

section Reading

variable {priorVariance likelihoodVariance : Val context (.real .positive)}
  {read : Val (row :: context) (.real .all)} (priorP : Pure priorVariance)
  (likelihoodP : Pure likelihoodVariance) (readP : Pure read)
  (environment : FirstOrderContext context) (rowType : FirstOrder row)

theorem massValues_pure :
    Pure (.tabulate massValue : Val (row :: State cap :: context)
      (.tensor [cap + 1] (.real .nonneg))) :=
  rfl

include environment rowType in
theorem observedSite_pure :
    ∀ {ty : Ty} (boundVar : Var (row :: context) ty),
      Pure ((observedSite (cap := cap) (row := row)).get boundVar) :=
  Assignment.forall_cons (motive := fun _ _ value => Pure value)
    (by exact rowType.total) fun boundVar => by exact (environment.lookup boundVar).total

include environment rowType readP in
theorem observed_pure : Pure (read.call (observedSite (cap := cap))) :=
  call_pure readP _ (observedSite_pure environment rowType)

include priorP likelihoodP readP environment rowType in
theorem predictiveSite_pure :
    ∀ {ty : Ty}
      (boundVar : Var [(.real .all), (.real .all), .nat, (.real .positive), (.real .positive)] ty),
      Pure ((predictiveSite (cap := cap) priorVariance likelihoodVariance read).get boundVar) :=
  Assignment.forall_cons (motive := fun _ _ value => Pure value)
    (by exact observed_pure readP environment rowType)
    (Assignment.forall_cons (motive := fun _ _ value => Pure value)
      (by exact rfl)
      (Assignment.forall_cons (motive := fun _ _ value => Pure value)
        (by exact rfl)
        (Assignment.forall_cons (motive := fun _ _ value => Pure value)
          (by exact (Phrase.admitted_rename _ _).trans likelihoodP)
          (Assignment.forall_cons (motive := fun _ _ value => Pure value)
            (by exact (Phrase.admitted_rename _ _).trans priorP)
            fun boundVar => by cases boundVar))))

include priorP likelihoodP readP environment rowType in
theorem weightTerm_pure : Pure (weightTerm (cap := cap) priorVariance likelihoodVariance read) := by
  have inner : Pure (Normal.Statistic.predictiveCode.call
    (predictiveSite (cap := cap) priorVariance likelihoodVariance read)) :=
    call_pure rfl _ (predictiveSite_pure priorP likelihoodP readP environment rowType)
  simpa [Core.Pure, weightTerm, Phrase.admitted] using inner

include readP environment rowType in
theorem growSite_pure :
    ∀ {ty : Ty} (boundVar : Var [(.real .all), (.real .all), .nat] ty),
      Pure ((growSite (cap := cap) read).get boundVar) :=
  Assignment.forall_cons (motive := fun _ _ value => Pure value)
    (by
      exact (Phrase.admitted_rename _ _).trans
        (observed_pure (cap := cap) readP environment rowType))
    (Assignment.forall_cons (motive := fun _ _ value => Pure value)
      (by exact rfl)
      (Assignment.forall_cons (motive := fun _ _ value => Pure value)
        (by exact rfl) fun boundVar => by cases boundVar))

include readP environment rowType in
theorem updateValue_pure : Pure (updateValue (cap := cap) read) := by
  have growP : Pure (Normal.Statistic.growCode.call (growSite (cap := cap) read)) :=
    call_pure rfl _ (growSite_pure readP environment rowType)
  simp [Core.Pure, updateValue, Phrase.admitted, Phrase.admitted_rename, Phrase.weaken, Ty.total,
    growP, belowNext, opened, nextSlot]

include priorP likelihoodP readP in
/-- The lanes' reading. -/
theorem reading (count : Nat) :
    (lanes (count := count) (cap := cap) priorVariance likelihoodVariance read).Reading environment
      rowType (stateType cap) (FirstOrder.index [cap + 1]) (FirstOrder.real .all) where
  proposeI := Categorical.Call.callInterpretation (cap + 1)
    ⟨massValues_pure, valueMeasurable _ _ _ _⟩
  startP := rfl
  weightP := weightTerm_pure priorP likelihoodP readP environment rowType
  updateP := updateValue_pure readP environment rowType
  fitsP := rfl
  contributionP := rfl
  unitP := rfl
  combineP := rfl
  acrossP := rfl

include priorP likelihoodP readP environment rowType in
/-- The recording's reading. -/
theorem recordingReading {capacity : Nat} (access : History.Access capacity context row)
    (slotP : Pure access.slot) :
    (recording (cap := cap) priorVariance likelihoodVariance read access).Reading where
  slotP := slotP
  probeP := by
    have weightP : (weightTerm (cap := cap) priorVariance likelihoodVariance read).admitted =
        true := weightTerm_pure priorP likelihoodP readP environment rowType
    simp [Core.Pure, recording, probe, Phrase.admitted, chosenTable, Ty.total, weightP]
  blankP := rfl

end Reading

end Examples.Studies.CollapsedFilter.Run
