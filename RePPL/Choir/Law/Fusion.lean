module

public import RePPL.Choir.Lower.Fusion
public import RePPL.Choir.Lower.Fragment
public import RePPL.Choir.Law
public import RePPL.Ch.Meaning.Space.Laws
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Equations

@[expose] public section

/-! # Lawful fusions

A fused bind lowers to one operation on its returned value. The operation has
the bind's law when its law reads the value's slot through one kernel, and the
body, read at a value bound at its binder, is that kernel at the value
(`Fused.Lawful`). The body lowers as well, so a bind it closes lowers.

A fusion is lawful where every reading it answers with is (`Fusion.Lawful`), and
registered fusions are lawful where every member is (`Fusions.Lawful`). The
lowering's soundness takes the registered fusions with that certificate
(`Law.lawful_fused`). A selection's certificate is built from its members' as the
selection is (`Fusions.Lawful.empty`, `Fusions.Lawful.singleton`,
`Fusions.Lawful.append`).
-/

set_option autoImplicit false

namespace RePPL.Choir

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Law
open Probability

/-- A fused operation has the law of the bind it lowers. -/
structure Lower.Fusion.Fused.Lawful {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    (body : Phrase (bound :: context) (.code grade result)) (fused : Fused result) : Prop where
  lowered : body.lowered = true
  kernel : ∃ kernel : QuasiBorel.Hom (space bound) (laws .sfin (space result)),
    (∀ (slots : Slots) (next level : Nat),
      opLaw .sfin slots next (fused.op level) =
        (read slots level bound).map fun value => QuasiBorel.Hom.comp kernel value) ∧
    ∀ (safe : Safe body Probability.Measure.Set.univ)
      (point : (environment (bound :: context)).Carrier),
      Laws.embed grade (space result) (meaning body safe point) = kernel point.1

/-- A fusion whose every reading is lawful. -/
def Lower.Fusion.Lawful (fusion : Fusion) : Prop :=
  ∀ {context : Ctx} {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)} {fused : Fused result},
    fusion.fused? body = some fused → Lower.Fusion.Fused.Lawful body fused

/-- Registered fusions whose every member is lawful. -/
class Lower.Fusion.Fusions.Lawful [Fusions] : Prop where
  lawful : ∀ fusion ∈ Lower.Fusion.Fusions.list, fusion.Lawful

theorem Lower.Fusion.Fusions.Lawful.empty : @Fusions.Lawful Lower.Fusion.Fusions.empty := by
  refine @Fusions.Lawful.mk Lower.Fusion.Fusions.empty ?_
  intro fusion registered
  cases registered

theorem Lower.Fusion.Fusions.Lawful.singleton {fusion : Fusion} (lawful : fusion.Lawful) :
    @Fusions.Lawful (Lower.Fusion.Fusions.singleton fusion) := by
  refine @Fusions.Lawful.mk (Lower.Fusion.Fusions.singleton fusion) ?_
  intro candidate registered
  obtain rfl := List.mem_singleton.mp registered
  exact lawful

theorem Lower.Fusion.Fusions.Lawful.append {left right : Fusions}
    (leftLawful : @Fusions.Lawful left) (rightLawful : @Fusions.Lawful right) :
    @Fusions.Lawful (Lower.Fusion.Fusions.append left right) := by
  refine @Fusions.Lawful.mk (Lower.Fusion.Fusions.append left right) ?_
  intro fusion registered
  rcases List.mem_append.mp registered with registered | registered
  · exact @Fusions.Lawful.lawful left leftLawful fusion registered
  · exact @Fusions.Lawful.lawful right rightLawful fusion registered

/-- Where the registered fusions read a body, their operation is lawful. -/
theorem Lower.Fusion.Fusions.lawful_of_fused [Fusions] [Lower.Fusion.Fusions.Lawful] {context : Ctx}
    {bound : Ty} {grade : Grade} {result : Ty}
    {body : Phrase (bound :: context) (.code grade result)} {fused : Fused result}
    (found : Lower.Fusion.Fusions.fused? body = some fused) :
    Lower.Fusion.Fused.Lawful body fused := by
  obtain ⟨fusion, member, hit⟩ := List.exists_of_findSome?_eq_some found
  exact Lower.Fusion.Fusions.Lawful.lawful fusion member hit

end RePPL.Choir
