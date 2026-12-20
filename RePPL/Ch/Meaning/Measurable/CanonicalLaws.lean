module

public import RePPL.Ch.Meaning.Measurable.Canonical
public import RePPL.Ch.Meaning.Safe.Meaning
public import RePPL.Ch.Meaning.Safe.TacticAttr
public meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Measurable.CanonicalLaws

open Probability

private theorem bind_pure {α β : Type} {value : β} (option : Option α) (wrap : α → β)
    (found : (option >>= fun entry => pure (wrap entry)) = some value) :
    ∃ entry, wrap entry = value := by
  cases option with
  | none => cases found
  | some entry => exact ⟨entry, Option.some.inj found⟩

private theorem nullaryPart_safe (children : List Nat) (field : Syntax.Type.Ty)
    (candidate : Option (Syntax.Core.Val [] field)) (child : Nat → Syntax.Type.Ty)
    {value : Syntax.Core.Val [] (Syntax.Type.Ty.part child children field)}
    (found : RePPL.Ch.Meaning.Measurable.Canonical.nullaryPart? children field candidate child =
      some value) : Safe value Measure.Set.univ := by
  cases children with
  | cons => cases found
  | nil =>
      change (RePPL.Ch.Meaning.Measurable.Canonical.fieldCanonical? candidate).map
        RePPL.Ch.Meaning.Measurable.Canonical.value = some value at found
      cases picked : RePPL.Ch.Meaning.Measurable.Canonical.fieldCanonical? candidate with
      | none => rw [picked] at found; cases found
      | some canonical =>
          rw [picked] at found
          cases found
          exact Safe.of_pure canonical.pure _

private theorem listStep_safe {children : List Nat} {ctors : List (List Nat)}
    (field : Syntax.Type.Ty) (tail : Syntax.Type.FieldList ctors)
    (picked : Unit → Option (Syntax.Core.Val [] field))
    (rest : Unit →
      (child : Nat → Syntax.Type.Ty) →
      Option (Syntax.Core.Val [] (Syntax.Type.Ty.sumOf (tail.parts child))))
    (restSafe : ∀ child {value}, rest () child = some value → Safe value Measure.Set.univ)
    (child : Nat → Syntax.Type.Ty)
    {value : Syntax.Core.Val []
      (Syntax.Type.Ty.sumOf
        ((Syntax.Type.FieldList.cons (children := children) field tail).parts child))}
    (found : RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra.listCons field tail picked rest
        child = some value) : Safe value Measure.Set.univ := by
  cases tail with
  | nil => exact nullaryPart_safe children field (picked ()) child found
  | cons next tail =>
      change (match RePPL.Ch.Meaning.Measurable.Canonical.nullaryPart? children field (picked ()) child with
        | some value => some (.inl value)
        | none => (rest () child).map .inr) = some value at found
      cases first : RePPL.Ch.Meaning.Measurable.Canonical.nullaryPart? children field (picked ()) child with
      | some inner =>
          rw [first] at found
          cases found
          exact Safe.inl (nullaryPart_safe children field (picked ()) child first)
      | none =>
          rw [first] at found
          cases nextPicked : rest () child with
          | none => rw [nextPicked] at found; cases found
          | some inner =>
              rw [nextPicked] at found
              cases found
              exact Safe.inr (restSafe child nextPicked)

private def safeAlgebra :
    Syntax.Type.Fold.TyFold.Algebra
      (fun ty =>
        ∀ {value : Syntax.Core.Val [] ty},
          Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra
                ty = some value → Safe value Measure.Set.univ)
      (fun fields =>
        ∀ (child : Nat → Syntax.Type.Ty) (sort : Nat)
          {value : Syntax.Core.Val [] (fields.layerOver child sort)},
          Syntax.Type.Fold.TyFold.Lazy.walkFields
                RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra fields child sort =
              some value → Safe value Measure.Set.univ)
      (fun fields =>
        ∀ (child : Nat → Syntax.Type.Ty)
          {value : Syntax.Core.Val [] (Syntax.Type.Ty.sumOf (fields.parts child))},
          Syntax.Type.Fold.TyFold.Lazy.walkList
                RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra fields child = some value →
            Safe value Measure.Set.univ) where
  unit := by intro value found; cases found; exact Safe.unit
  bool := by intro value found; cases found; exact Safe.bool _
  atom := by intro value found; cases found; exact Safe.atom _
  nat := by intro value found; cases found; exact Safe.nat _
  thunk := by intro grade result _ value found; cases found
  index := fun shape => by
    intro value found
    change (RePPL.Ch.Meaning.Measurable.Canonical.zeroIndex? shape).map (Syntax.Core.Val.literal (.index shape)) = some _ at found
    revert found
    cases RePPL.Ch.Meaning.Measurable.Canonical.zeroIndex? shape <;> intro found <;> cases found
    exact Safe.literal _ _
  product := fun left right leftSafe rightSafe => by
    intro value found
    change (do
      let first ← Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra left
      let second ← Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra right
      return Syntax.Core.Val.pair first second) = some _ at found
    cases pickedLeft : Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra left <;>
      cases pickedRight : Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra right <;>
      simp only [pickedLeft, pickedRight] at found
    all_goals cases found
    exact Safe.pair (leftSafe pickedLeft) (rightSafe pickedRight)
  sum := fun left right leftSafe rightSafe => by
    intro value found
    change (match Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra left with
      | some value => some (Syntax.Core.Val.inl value)
      | none => (Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra right).map Syntax.Core.Val.inr) = some _ at found
    cases pickedLeft : Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra left with
    | some inner =>
        rw [pickedLeft] at found
        cases found
        exact Safe.inl (leftSafe pickedLeft)
    | none =>
        rw [pickedLeft] at found
        cases pickedRight : Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra right with
        | some inner =>
            rw [pickedRight] at found
            cases found
            exact Safe.inr (rightSafe pickedRight)
        | none => rw [pickedRight] at found; cases found
  tensor := fun shape element elementSafe => by
    intro value found
    change (match Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra element with
      | some value => some (Syntax.Core.Val.tabulate (value.weaken (.index shape)))
      | none => do
          let kind ← RePPL.Ch.Meaning.Measurable.Canonical.literalType? element
          let entries ← RePPL.Ch.Meaning.Measurable.Canonical.emptyEntries? (element := kind.Carrier) shape
          return Syntax.Core.Val.literal (.tensor shape kind) entries) = some _ at found
    cases picked : Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra element with
    | some inner =>
        rw [picked] at found
        cases found
        exact Safe.tabulateOn
          (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename inner _ (elementSafe picked)))
    | none =>
        rw [picked] at found
        cases kindPicked : RePPL.Ch.Meaning.Measurable.Canonical.literalType? element with
        | none => rw [kindPicked] at found; cases found
        | some kind =>
            rw [kindPicked] at found
            change (RePPL.Ch.Meaning.Measurable.Canonical.emptyEntries? (element := kind.Carrier) shape >>=
              fun entries => pure (Syntax.Core.Val.literal (.tensor shape kind) entries)) = some _ at found
            obtain ⟨entries, rfl⟩ := bind_pure
              (RePPL.Ch.Meaning.Measurable.Canonical.emptyEntries? (element := kind.Carrier) shape)
              (fun entries => (.literal (.tensor shape kind) entries : Syntax.Core.Val [] (.tensor shape element))) found
            exact Safe.literal _ _
  arrow := fun argument target _ targetSafe => by
    intro value found
    change (Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra target).map
      (fun value => Syntax.Core.Val.lam (value.weaken argument)) = some _ at found
    cases picked : Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra target with
    | none => rw [picked] at found; cases found
    | some inner =>
        rw [picked] at found
        cases found
        exact Safe.lamOn
          (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename inner _ (targetSafe picked)))
  data := fun children fields sort fieldsSafe => by
    intro value found
    change (Syntax.Type.Fold.TyFold.Lazy.walkFields RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra fields
      (.data children fields) sort).map Syntax.Core.Val.roll = some _ at found
    cases picked : Syntax.Type.Fold.TyFold.Lazy.walkFields RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra fields
        (.data children fields) sort with
    | none => rw [picked] at found; cases found
    | some layer =>
        rw [picked] at found
        cases found
        exact Safe.roll (fieldsSafe (.data children fields) sort picked)
  real := fun domain => by
    intro value found
    change (if domain.literal then some (Syntax.Core.Val.rat (context := []) domain domain.witness) else none) = some _ at found
    split at found
    · cases found
      exact Safe.literal _ _
    · cases found
  fieldsNil := by intro child sort value found; cases found
  fieldsCons := fun _ _ headSafe tailSafe child sort => by
    cases sort with
    | zero => exact headSafe child
    | succ sort => exact tailSafe child sort
  listNil := by intro child value found; cases found
  listCons := fun field tail _ restSafe child =>
    listStep_safe field tail
      (fun _ =>
        Syntax.Type.Fold.TyFold.Lazy.walk RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra
          field)
      (fun _ =>
        Syntax.Type.Fold.TyFold.Lazy.walkList RePPL.Ch.Meaning.Measurable.Canonical.candidateAlgebra
          tail)
      (fun child {_} found => restSafe child found) child

@[trust_claim] theorem candidate?_safe (ty : Syntax.Type.Ty) {value : Syntax.Core.Val [] ty}
    (found : RePPL.Ch.Meaning.Measurable.Canonical.candidate? ty = some value) :
    Safe value Measure.Set.univ := by
  unfold RePPL.Ch.Meaning.Measurable.Canonical.candidate? at found
  exact Syntax.Type.Fold.TyFold.walk safeAlgebra ty found

@[trust_claim] theorem synthesize?_safe {ty : Syntax.Type.Ty}
    {canonical : RePPL.Ch.Meaning.Measurable.Canonical ty}
    (found : RePPL.Ch.Meaning.Measurable.Canonical.synthesize? ty = some canonical) :
    Safe canonical.value Measure.Set.univ := by
  unfold RePPL.Ch.Meaning.Measurable.Canonical.synthesize? at found
  revert found
  cases picked : RePPL.Ch.Meaning.Measurable.Canonical.candidate? ty with
  | none => intro found; cases found
  | some value =>
      intro found
      change (if pure : Syntax.Core.Pure value then some ⟨value, pure⟩ else none) = some canonical at found
      split at found
      · cases found
        exact candidate?_safe ty picked
      · cases found

/-- A canonical value is safe beneath any context. -/
@[safe_rule] theorem inContext_safe {ty : Syntax.Type.Ty} (canonical : Canonical ty)
    (context : Syntax.Core.Ctx) : Meaning.Safe (canonical.inContext context) Measure.Set.univ :=
  Meaning.Safe.rename _ _ (Meaning.Safe.of_pure canonical.pure _)

end RePPL.Ch.Meaning.Measurable.CanonicalLaws
