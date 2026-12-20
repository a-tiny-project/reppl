module

public import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Execution.Word

structure WordState where
  a : BitVec 64
  b : BitVec 64
  c : BitVec 64
  d : BitVec 64
  deriving DecidableEq, Repr

def WordState.zero : WordState := ⟨0, 0, 0, 0⟩

structure WordStep (before : WordState) (word : BitVec 64) (after : WordState) : Prop where
  result : word = (before.a + before.d).rotateLeft 23 + before.a
  nextA : after.a = before.a ^^^ (before.d ^^^ before.b)
  nextB : after.b = before.b ^^^ (before.c ^^^ before.a)
  nextC : after.c = (before.c ^^^ before.a) ^^^ (before.b <<< 17)
  nextD : after.d = (before.d ^^^ before.b).rotateLeft 45

theorem WordStep.deterministic {s t u : WordState} {word other : BitVec 64}
    (first : WordStep s word t) (second : WordStep s other u) : word = other ∧ t = u := by
  constructor
  · exact first.result.trans second.result.symm
  · rcases t with ⟨a, b, c, d⟩
    rcases u with ⟨a', b', c', d'⟩
    have ha : a = a' := first.nextA.trans second.nextA.symm
    have hb : b = b' := first.nextB.trans second.nextB.symm
    have hc : c = c' := first.nextC.trans second.nextC.symm
    have hd : d = d' := first.nextD.trans second.nextD.symm
    cases ha
    cases hb
    cases hc
    cases hd
    rfl

private theorem rotate45_zero {x : BitVec 64} (rotated : x.rotateLeft 45 = 0) : x = 0 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases small : i < 19
  · have observation := congrArg (fun y : BitVec 64 => y.getLsbD (i + 45)) rotated
    have lower : ¬ i + 45 < 45 := by omega
    have upper : i + 45 < 64 := by omega
    simpa [BitVec.getLsbD_rotateLeft, lower, upper, hi] using observation
  · have observation := congrArg (fun y : BitVec 64 => y.getLsbD (i - 19)) rotated
    have lower : i - 19 < 45 := by omega
    have index : 19 + (i - 19) = i := by omega
    simpa [BitVec.getLsbD_rotateLeft, lower, index, hi] using observation

theorem WordStep.nonzero {s t : WordState} {word : BitVec 64} (step : WordStep s word t)
    (nonzero : s ≠ .zero) : t ≠ .zero := by
  intro stopped
  apply nonzero
  have ha : s.a ^^^ (s.d ^^^ s.b) = 0 := step.nextA.symm.trans (congrArg WordState.a stopped)
  have hb : s.b ^^^ (s.c ^^^ s.a) = 0 := step.nextB.symm.trans (congrArg WordState.b stopped)
  have hc : (s.c ^^^ s.a) ^^^ (s.b <<< 17) = 0 :=
    step.nextC.symm.trans (congrArg WordState.c stopped)
  have hd : (s.d ^^^ s.b).rotateLeft 45 = 0 := step.nextD.symm.trans (congrArg WordState.d stopped)
  have db : s.d = s.b := BitVec.xor_eq_zero_iff.mp (rotate45_zero hd)
  have a0 : s.a = 0 := by simpa [db] using ha
  have bc : s.b = s.c := BitVec.xor_eq_zero_iff.mp (by simpa [a0] using hb)
  have cs : s.c = s.b <<< 17 := BitVec.xor_eq_zero_iff.mp (by simpa [a0] using hc)
  have bs : s.b = s.b <<< 17 := bc.trans cs
  have bs34 : s.b = s.b <<< 34 :=
    calc
      s.b = s.b <<< 17 := bs
      _ = (s.b <<< 17) <<< 17 := congrArg (fun x : BitVec 64 => x <<< 17) bs
      _ = s.b <<< 34 := (BitVec.shiftLeft_add s.b 17 17).symm
  have bs68 : s.b = s.b <<< 68 :=
    calc
      s.b = s.b <<< 34 := bs34
      _ = (s.b <<< 34) <<< 34 := congrArg (fun x : BitVec 64 => x <<< 34) bs34
      _ = s.b <<< 68 := (BitVec.shiftLeft_add s.b 34 34).symm
  have b0 : s.b = 0 := bs68.trans (BitVec.shiftLeft_eq_zero (by decide))
  have c0 : s.c = 0 := bc.symm.trans b0
  have d0 : s.d = 0 := db.trans b0
  rcases s with ⟨a, b, c, d⟩
  change a = 0 at a0
  change b = 0 at b0
  change c = 0 at c0
  change d = 0 at d0
  cases a0
  cases b0
  cases c0
  cases d0
  rfl

inductive WordPrefix : WordState → List (BitVec 64) → WordState → Prop where
  | nil {s : WordState} : WordPrefix s [] s
  | cons {s t u : WordState} {word : BitVec 64} {words : List (BitVec 64)} :
      WordStep s word t → WordPrefix t words u → WordPrefix s (word :: words) u

theorem WordPrefix.append {s t u : WordState} {xs ys : List (BitVec 64)} (first : WordPrefix s xs t)
    (second : WordPrefix t ys u) : WordPrefix s (xs ++ ys) u := by
  induction first with
  | nil => exact second
  | cons step rest ih => exact .cons step (ih second)

theorem WordPrefix.nonzero {s t : WordState} {words : List (BitVec 64)}
    (walked : WordPrefix s words t) (nonzero : s ≠ .zero) : t ≠ .zero := by
  induction walked with
  | nil => exact nonzero
  | cons step rest ih => exact ih (step.nonzero nonzero)

theorem WordPrefix.deterministic {s t u : WordState} {words : List (BitVec 64)}
    (first : WordPrefix s words t) (second : WordPrefix s words u) : t = u := by
  induction first generalizing u with
  | nil => cases second; rfl
  | cons step rest ih =>
      cases second with
      | cons other tail =>
          have same := (step.deterministic other).2
          cases same
          exact ih tail

theorem WordPrefix.words_unique {s t u : WordState} {xs ys : List (BitVec 64)}
    (first : WordPrefix s xs t) (second : WordPrefix s ys u) (sameLength : xs.length = ys.length) :
    xs = ys ∧ t = u := by
  induction first generalizing ys u with
  | nil =>
      have empty : ys = [] := List.length_eq_zero_iff.mp sameLength.symm
      subst ys
      cases second
      exact ⟨rfl, rfl⟩
  | cons step rest ih =>
      cases second with
      | nil => simp at sameLength
      | cons other tail =>
          obtain ⟨sameWord, sameState⟩ := step.deterministic other
          cases sameWord
          cases sameState
          obtain ⟨sameWords, sameFinal⟩ := ih tail (Nat.succ.inj sameLength)
          exact ⟨by simp [sameWords], sameFinal⟩

def uniformCount (word : BitVec 64) : Nat := word.toNat / 2 ^ 11

theorem uniformCount_lt (word : BitVec 64) : uniformCount word < 2 ^ 53 := by
  have bounded := word.isLt
  unfold uniformCount
  omega

def wordCursorAfter (cursor : Nat) (words : List (BitVec 64)) : Nat := cursor + words.length

theorem wordCursorAfter_nil (cursor : Nat) : wordCursorAfter cursor [] = cursor := by
  rfl

theorem wordCursorAfter_cons (cursor : Nat) (word : BitVec 64) (words : List (BitVec 64)) :
    wordCursorAfter cursor (word :: words) = wordCursorAfter (cursor + 1) words := by
  simp [wordCursorAfter, Nat.add_assoc, Nat.add_comm]

theorem wordCursorAfter_append (cursor : Nat) (xs ys : List (BitVec 64)) :
    wordCursorAfter cursor (xs ++ ys) = wordCursorAfter (wordCursorAfter cursor xs) ys := by
  simp [wordCursorAfter, Nat.add_assoc]

end RePPL.Execution.Word

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
