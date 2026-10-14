import RePPL.Choir.Law.Region
import Trust.Claim

/-! The law of a lowered program in one argument.

`lowerWithinAt` lowers a program in one argument as `lowerWithin` lowers a
closed one, and its module's entry takes the argument as its block argument.
`Module.lawAt` reads that entry as a law over the argument, and the entry is a
code region at level one with no slots before it, so `regionLaw_lawful` gives
it the law the program's lowering delivers (`lawAt_moduleAt`). Each closed
theorem then holds at the argument by the same proof: the module has the
program's law at the budget (`lowerWithinAt_law`), its meaning when no loop is
left (`lowerWithinAt_meaning`) or when a forward fold follows a lowered phrase
(`lowerWithinAt_fold_meaning`), the source law of the program when only its
inlining lowers (`lowerWithinAt_prepare_law`), and its meaning when only its
rewriting lowers (`lowerWithinAt_region_meaning`). `lowerWithinAt_covered`
says these routes cover every module `lowerWithinAt` produces.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib

/-- An open code's operations, run from no slots with the argument at level one
and ending in the Dirac law of the level the lowering hands back, have the law
the code delivers. -/
theorem lawAt_moduleAt {budget : Nat} {argument result : Ty} {code : [argument] ⊢ Prob result}
    {meaning : QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))}
    (lawful : CodeLawful budget code meaning) (lowerable : Lowerable code = true) :
    Module.lawAt argument result (moduleAt budget code) = some meaning := by
  show regionLaw .sfin [] 1
      (.mk (some argument) (emit budget code [1] 2).2.1 (emit budget code [1] 2).1)
      argument result = _
  rw [regionLaw_lawful (slots := []) (next := 1) (start := 2) (scope := [])
    (placed := QuasiBorel.Space.terminate _) lawful lowerable rfl
    (fun _ member => nomatch member) rfl]
  exact congrArg some (QuasiBorel.Hom.ext fun _ => rfl)

/-- A program in one argument has a module at an attempt budget, with the
program's law at that budget at each argument. -/
@[trust_claim] theorem lowerWithinAt_law {budget : Nat} {argument result : Ty}
    {code : [argument] ⊢ Prob result}
    {law : QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))}
    (within : WithinLaw budget code law) :
    lowerWithinAt budget code = some (moduleAt budget code) ∧
      Module.lawAt argument result (moduleAt budget code) = some law :=
  ⟨lowerWithinAt_moduleAt budget code within.lowerable,
    lawAt_moduleAt within.codeLawful within.lowerable⟩

/-- A lowered program in one argument has, at every budget, its meaning read
as an s-finite law. Lowered code holds no loop, so no mass is lost. -/
@[trust_claim] theorem lowerWithinAt_meaning (budget : Nat) {argument result : Ty}
    (code : [argument] ⊢ Prob result) (lowered : code.lowered = true)
    (interpretable : Interpretable code) :
    lowerWithinAt budget code = some (moduleAt budget code) ∧
      Module.lawAt argument result (moduleAt budget code) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (interpret code interpretable)) :=
  lowerWithinAt_law (.leaf lowered interpretable)

/-- A program in one argument that binds a lowered phrase into a forward fold
has, at every budget, its meaning read as an s-finite law. The fold's law takes
no attempt budget: a fold over a finite list is total. -/
@[trust_claim] theorem lowerWithinAt_fold_meaning (budget : Nat) {argument first result : Ty}
    {source : [argument] ⊢ Prob first} {value : Val [first, argument] (.thunk .prob result)}
    (lowered : source.lowered = true) (lowerable : Lowerable (Phrase.force value) = true)
    (interpretable : Interpretable (Phrase.bind source (Phrase.force value))) :
    lowerWithinAt budget (Phrase.bind source (Phrase.force value)) =
        some (moduleAt budget (Phrase.bind source (Phrase.force value))) ∧
      Module.lawAt argument result (moduleAt budget (Phrase.bind source (Phrase.force value))) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (interpret (Phrase.bind source (Phrase.force value)) interpretable)) := by
  have within : WithinLaw budget (Phrase.bind source (Phrase.force value)) _ :=
    .bind (.leaf lowered interpretable.1) (.iterate lowerable interpretable.2)
  rw [embed_interpret_bind source _ interpretable] at within
  exact lowerWithinAt_law within

/-- A program in one argument that the lowering refuses and `prepare` inlines
lowers to the module of its inlining, whose law is the program's source law. -/
@[trust_claim] theorem lowerWithinAt_inline_law {budget : Nat} {argument result : Ty}
    {code : Code [argument] .prob result}
    {law : QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))}
    (sourceLaw : Thunk.SourceLaw budget code law) (refused : Lowerable code = false)
    (lowerable : Lowerable (Thunk.prepare code) = true) :
    lowerWithinAt budget code = some (moduleAt budget (Thunk.prepare code)) ∧
      Module.lawAt argument result (moduleAt budget (Thunk.prepare code)) = some law := by
  rcases Thunk.prepare_cases code with same | ⟨_, inlined⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · refine ⟨lowerWithinAt_prepare budget code lowerable, ?_⟩
    rw [inlined] at lowerable ⊢
    exact (lowerWithinAt_law (Thunk.withinLaw_inline_id sourceLaw lowerable)).2

/-- Every program in one argument that `prepare` inlines, and that the lowering
refuses as written, has a source law at every budget, and lowers to a module
with that law. -/
@[trust_claim] theorem lowerWithinAt_prepare_law (budget : Nat) {argument result : Ty}
    {code : Code [argument] .prob result} (refused : Lowerable code = false)
    (lowerable : Lowerable (Thunk.prepare code) = true) :
    ∃ law, Thunk.SourceLaw budget code law ∧
      lowerWithinAt budget code = some (moduleAt budget (Thunk.prepare code)) ∧
      Module.lawAt argument result (moduleAt budget (Thunk.prepare code)) = some law := by
  rcases Thunk.prepare_cases code with same | ⟨inlinable, _⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · obtain ⟨law, sourceLaw⟩ :=
      Thunk.sourceLaw_of_inlinable budget code.size code (Nat.le_refl _) inlinable
    exact ⟨law, sourceLaw, lowerWithinAt_inline_law sourceLaw refused lowerable⟩

/-- A program in one argument with no loop that `prepare` inlines lowers to a
module whose law is the program's meaning. -/
@[trust_claim] theorem lowerWithinAt_inline_meaning {budget : Nat} {argument result : Ty}
    {code : Code [argument] .prob result} (plainCode : Thunk.plain code true = true)
    (interpretable : Interpretable code) (refused : Lowerable code = false)
    (lowerable : Lowerable (Thunk.prepare code) = true) :
    lowerWithinAt budget code = some (moduleAt budget (Thunk.prepare code)) ∧
      Module.lawAt argument result (moduleAt budget (Thunk.prepare code)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (interpret code interpretable)) :=
  lowerWithinAt_inline_law (.leaf plainCode interpretable) refused lowerable

/-- A program in one argument that the lowering refuses with its thunks copied,
whose regions `rewrite` replaces, and whose rewriting the lowering accepts once
prepared, lowers to that rewriting's module, and the module's law is the
program's meaning. -/
@[trust_claim] theorem lowerWithinAt_region_meaning (budget : Nat) {argument result : Ty}
    {code rewritten : Code [argument] .prob result} (found : Region.rewrite code = some rewritten)
    (interpretable : Interpretable code) (refused : Lowerable (Thunk.prepare code) = false)
    (lowerable : Lowerable (Thunk.prepare rewritten) = true) :
    lowerWithinAt budget code = some (moduleAt budget (Thunk.prepare rewritten)) ∧
      Module.lawAt argument result (moduleAt budget (Thunk.prepare rewritten)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result))
          (interpret code interpretable)) := by
  have prepared : Region.prepareRegions code = Thunk.prepare rewritten := by
    simp only [Region.prepareRegions, refused, found, Bool.false_eq_true, ite_false]
  refine ⟨by simp only [lowerWithinAt_prepared, prepared, lowerable, ite_true], ?_⟩
  have plainCode := Region.plain_rewrite found
  rw [← Region.interpret_rewrite found interpretable]
  by_cases accepted : Lowerable rewritten = true
  · rw [Thunk.prepare_of_lowerable accepted]
    exact (lowerWithinAt_meaning budget rewritten
      (Thunk.lowered_of_lowerable_plain rewritten true accepted plainCode) _).2
  · exact (lowerWithinAt_inline_meaning plainCode _ (Bool.eq_false_iff.mpr accepted)
      lowerable).2

/-- Every program in one argument the lowering accepts lowers by one of two
routes: its code with thunks copied, or, only where that is refused, its
rewriting with thunks copied. So `lowerWithinAt_law`, `lowerWithinAt_prepare_law`
and `lowerWithinAt_region_meaning` cover every module it produces. -/
@[trust_claim] theorem lowerWithinAt_covered (budget : Nat) {argument result : Ty}
    {code : Code [argument] .prob result} {module : Module}
    (lowered : lowerWithinAt budget code = some module) :
    (Lowerable (Thunk.prepare code) = true ∧ module = moduleAt budget (Thunk.prepare code)) ∨
      ∃ rewritten, Region.rewrite code = some rewritten ∧
        Lowerable (Thunk.prepare code) = false ∧ Lowerable (Thunk.prepare rewritten) = true ∧
          module = moduleAt budget (Thunk.prepare rewritten) := by
  rw [lowerWithinAt_prepared] at lowered
  split at lowered
  · next lowerable =>
      obtain rfl := (Option.some.inj lowered).symm
      rcases Region.prepareRegions_cases code with
        prepared | ⟨refused, rewritten, found, prepared⟩
      · rw [prepared] at lowerable ⊢
        exact Or.inl ⟨lowerable, rfl⟩
      · rw [prepared] at lowerable ⊢
        exact Or.inr ⟨rewritten, found, refused, lowerable, rfl⟩
  · cases lowered

end RePPL.Choir.Law
