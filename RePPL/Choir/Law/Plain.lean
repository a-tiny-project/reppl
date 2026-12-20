module
import RePPL.Ch.Syntax.Type.WalkSimp

public import RePPL.Choir.Law.Loop
meta import Trust.Claim

@[expose] public section

/-! # Plain code has its meaning as its law

A plain phrase is a lowerable one that holds no promote and no `fail` at the
code positions the lowering reads through: a bind's two sides, a case's
branches, a map's body, a fold's initial code and step, and a lift's body. So
it holds no state loop. Lowering marks a lift as not lowered, so code that
returns through `lift (ret …)` between binds is lowerable but not lowered. A
plain code is safe everywhere and its module law under exact loops is its
meaning (`ExactLaw.plain`), by the composition rules of `ExactLaw`, with lowered
leaves.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Loop

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning

/-- Whether a phrase holds no promote and no `fail` at a code position the
lowering reads through. -/
def Unlooped : {context : Ctx} → {judgment : Judgment} → Phrase context judgment → Bool
  | _, _, .bind source body => Unlooped source && Unlooped body
  | _, _, .sumCases _ first second => Unlooped first && Unlooped second
  | _, _, .vmap _ body => Unlooped body
  | _, _, .foldM initial step _ => Unlooped initial && Unlooped step
  | _, _, .lift code => Unlooped code
  | _, _, .promote _ => false
  | _, _, .fail => false
  | _, _, _ => true

/-- The lowerable phrases with no loop, promote or `fail`. -/
def Plain {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) : Bool :=
  Lower.Fragment.Lowerable phrase && Unlooped phrase

set_option linter.unnecessarySimpa false in
theorem plain_exact : (size : Nat) →
    ∀ {context : Ctx} {grade : Grade} {ty : Ty} (code : Code context grade ty),
      code.size ≤ size → Lower.Fragment.Lowerable code = true → Unlooped code = true →
        Safe code Probability.Measure.Set.univ ∧ ExactLaw code
  | 0, _, _, _, code, small, _, _ => by cases code <;> simp [Phrase.size] at small
  | size + 1, _, _, _, code, small, lowerable, unlooped => by
      have leaf (lowered : code.lowered = true) :
          Safe code Probability.Measure.Set.univ ∧ ExactLaw code :=
        ⟨Iterate.safe_of_lowered code lowered, ExactLaw.lowered lowered⟩
      cases code with
      | bind source body =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Unlooped, Bool.and_eq_true] at unlooped
          simp only [Phrase.size] at small
          obtain ⟨sourceSafe, sourceExact⟩ :=
            plain_exact size source (by omega) lowerable.1 unlooped.1
          obtain ⟨bodySafe, bodyExact⟩ := plain_exact size body (by omega) lowerable.2 unlooped.2
          exact ⟨Safe.bind sourceSafe bodySafe,
            ExactLaw.bind sourceExact bodyExact sourceSafe bodySafe⟩
      | sumCases scrutinee first second =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Unlooped, Bool.and_eq_true] at unlooped
          simp only [Phrase.size] at small
          obtain ⟨firstSafe, firstExact⟩ :=
            plain_exact size first (by omega) lowerable.2.1 unlooped.1
          obtain ⟨secondSafe, secondExact⟩ :=
            plain_exact size second (by omega) lowerable.2.2 unlooped.2
          exact ⟨Safe.sumCases (Iterate.safe_of_lowered scrutinee lowerable.1)
              (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
              (Safe.safe_restrict second (fun _ _ => trivial) secondSafe),
            ExactLaw.sumCases lowerable.1 firstExact secondExact firstSafe secondSafe⟩
      | vmap values body =>
          simp only [phrase_walk, Bool.and_eq_true] at lowerable
          simp only [Unlooped] at unlooped
          simp only [Phrase.size] at small
          obtain ⟨bodySafe, bodyExact⟩ := plain_exact size body (by omega) lowerable.2 unlooped
          exact ⟨Safe.vmap (Iterate.safe_of_lowered values lowerable.1)
              (Safe.safe_restrict body (fun _ _ => trivial) bodySafe),
            ExactLaw.vmap lowerable.1 bodyExact bodySafe⟩
      | foldM initial step rows =>
          obtain ⟨elementTotal, stateTotal, initialLowerable, stepLowerable, rowsLowered⟩ :=
            Lower.Fragment.lowerable_foldM lowerable
          simp only [Unlooped, Bool.and_eq_true] at unlooped
          simp only [Phrase.size] at small
          obtain ⟨initialSafe, initialExact⟩ :=
            plain_exact size initial (by omega) initialLowerable unlooped.1
          obtain ⟨stepSafe, stepExact⟩ := plain_exact size step (by omega) stepLowerable unlooped.2
          exact ⟨Safe.foldM initialSafe (Safe.safe_restrict step (fun _ _ => trivial) stepSafe)
              (Iterate.safe_of_lowered rows rowsLowered),
            ExactLaw.foldM ⟨elementTotal, stateTotal⟩ rowsLowered initialExact stepExact
              initialSafe stepSafe⟩
      | lift code =>
          simp only [Phrase.size] at small
          obtain ⟨codeSafe, codeExact⟩ := plain_exact size code (by omega)
            (by simpa only [phrase_walk] using lowerable) (by simpa only [Unlooped] using unlooped)
          exact ⟨Safe.lift codeSafe, ExactLaw.lift codeExact⟩
      | promote _ => simp [Unlooped] at unlooped
      | fail => simp [Unlooped] at unlooped
      | _ => exact leaf (by simpa [phrase_walk] using lowerable)

/-- A plain code is safe everywhere, and its module law under exact loops is
its meaning. -/
@[trust_claim] theorem ExactLaw.plain {context : Ctx} {grade : Grade} {ty : Ty}
    {code : Code context grade ty} (plain : Plain code = true) :
    Safe code Probability.Measure.Set.univ ∧ ExactLaw code := by
  simp only [Plain, Bool.and_eq_true] at plain
  exact plain_exact _ code (Nat.le_refl _) plain.1 plain.2

end RePPL.Choir.Law.Loop
