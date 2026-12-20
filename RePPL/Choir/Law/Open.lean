module

public import RePPL.Choir.Law.Region
public import RePPL.Choir.Law.Thunk
meta import Trust.Claim

@[expose] public section

/-! The law of a lowered program in one argument.

`lowerWithinAt` lowers a program in one argument as `lowerWithin` lowers a
closed one, and its module's entry takes the argument as its block argument.
`Module.lawAt` reads that entry as a law over the argument, and the entry is a
code region at level one with no slots before it, so `regionLaw_lawful` gives
it the law the program's lowering delivers (`lawAt_moduleAt`). Each closed
theorem then holds at the argument by the same proof: the module has the
program's law at the budget (`lowerWithinAt_law`), its Safe meaning when it is
lowered (`lowerWithinAt_meaning`) or when it folds lowered parts
(`lowerWithinAt_foldM_meaning`), the source law of the program when only its
inlining lowers (`lowerWithinAt_prepare_law`), and its meaning when only its
rewriting lowers (`lowerWithinAt_region_meaning`). `lowerWithinAt_covered`
says these routes cover every module `lowerWithinAt` produces.
-/

set_option autoImplicit false

namespace RePPL.Choir.Law.Open

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open Probability

/-- An open code's operations, run from no slots with the argument at level one
and ending in the Dirac law of the level the lowering hands back, have the law
the code delivers. -/
theorem lawAt_moduleAt [Lower.Fusion.Fusions] {budget : Dialect.Loops} {argument result : Ty}
    {code : [argument] ⊢ Prob result}
    {meaning : QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))}
    (lawful : Sound.CodeLawful budget code meaning)
    (lowerable : Lower.Fragment.Lowerable code = true) :
    Dialect.Module.lawAt argument result (Lower.moduleAt budget code) = some meaning := by
  show regionLaw .sfin [] 1
      (.mk (some argument) (Lower.emitUnchecked budget code [1] 2).2.1
        (Lower.emitUnchecked budget code [1] 2).1)
      argument result = _
  rw [Sound.regionLaw_lawful (slots := []) (next := 1) (start := 2) (scope := [])
      (placed := QuasiBorel.Space.terminate _) lawful lowerable rfl (fun _ member => nomatch member)
      rfl]
  exact congrArg some (QuasiBorel.Hom.ext fun _ => rfl)

/-- A program in one argument has a module at an attempt budget, with the
program's law at that budget at each argument. -/
@[trust_claim] theorem lowerWithinAt_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {budget : Dialect.Loops} {argument result : Ty} {code : [argument] ⊢ Prob result}
    {law : QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))}
    (within : Loop.WithinLaw budget code law) :
    Lower.lowerWithinAt budget code = some (Lower.moduleAt budget code) ∧
      Dialect.Module.lawAt argument result (Lower.moduleAt budget code) = some law :=
  ⟨Lower.Wellformed.lowerWithinAt_moduleAt budget code within.lowerable,
    lawAt_moduleAt within.codeLawful within.lowerable⟩

/-- A lowered program in one argument has, at every budget, its meaning read
as an s-finite law. Lowered code holds no loop, so no mass is lost.

`code` has one free variable of type `argument`. The `lowered` premise is
the syntactic check for the direct lowering fragment, and `safe` justifies
the source's probability meaning for every argument. `Fusions` selects
recognized source patterns, while `Fusions.Lawful` supplies their
law-preservation proofs.

The conclusion establishes successful lowering to `moduleAt` and identifies
its independent law at each argument with the source law. `Laws.embed`
regards that probability law as an s-finite law without changing its mass.
The loop budget may be finite or exact. This is a result about the
mathematical module semantics, not its native execution. -/
@[trust_claim] theorem lowerWithinAt_meaning [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    (budget : Dialect.Loops) {argument result : Ty} (code : [argument] ⊢ Prob result)
    (lowered : code.lowered = true) (safe : Safe code Probability.Measure.Set.univ) :
    Lower.lowerWithinAt budget code = some (Lower.moduleAt budget code) ∧
      Dialect.Module.lawAt argument result (Lower.moduleAt budget code) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) :=
  lowerWithinAt_law (.leaf lowered safe)

/-- A program in one argument that folds a lowered step over a lowered list
from a lowered initial code has, at every budget, its meaning read as an
s-finite law. The fold's law takes no attempt budget: a fold over a finite list
is total. -/
@[trust_claim] theorem lowerWithinAt_foldM_meaning [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] (budget : Dialect.Loops) {argument element state : Ty}
    {initial : [argument] ⊢ Prob state} {step : Code (element :: state :: [argument]) .prob state}
    {rows : Val [argument] (.list element)}
    (total : element.total = true ∧ state.total = true) (initialLowered : initial.lowered = true)
    (stepLowered : step.lowered = true) (rowsLowered : rows.lowered = true)
    (safe : Safe (Phrase.foldM initial step rows) Probability.Measure.Set.univ) :
    Lower.lowerWithinAt budget (Phrase.foldM initial step rows) =
        some (Lower.moduleAt budget (Phrase.foldM initial step rows)) ∧
      Dialect.Module.lawAt argument state (Lower.moduleAt budget (Phrase.foldM initial step rows)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space state))
          (meaning (Phrase.foldM initial step rows) safe)) := by
  have initialSafe := Iterate.safe_of_lowered initial initialLowered
  have stepSafe := Iterate.safe_of_lowered step stepLowered
  have rowsSafe := Iterate.safe_of_lowered rows rowsLowered
  have within : Loop.WithinLaw budget (Phrase.foldM initial step rows) _ :=
    .foldM total rowsLowered rowsSafe (.leaf initialLowered initialSafe)
      (.leaf stepLowered stepSafe)
  rw [Iterate.foldMLaw_meaning initial step rows safe initialSafe stepSafe rowsSafe] at within
  exact lowerWithinAt_law within

/-- A program in one argument that the lowering refuses and `prepare` inlines
lowers to the module of its inlining, whose law is the program's source law. -/
@[trust_claim] theorem lowerWithinAt_inline_law [Lower.Fusion.Fusions] [Lower.Fusion.Fusions.Lawful]
    {budget : Dialect.Loops} {argument result : Ty} {code : Code [argument] .prob result}
    {law : QuasiBorel.Hom (environment [argument]) (laws .sfin (space result))}
    (sourceLaw : Thunk.SourceLaw budget code law) (refused : Lower.Fragment.Lowerable code = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    Lower.lowerWithinAt budget code = some (Lower.moduleAt budget (Lower.Thunk.prepare code)) ∧
      Dialect.Module.lawAt argument result (Lower.moduleAt budget (Lower.Thunk.prepare code)) =
        some law := by
  rcases Lower.Thunk.prepare_cases code with same | ⟨inlinable, inlined⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · refine ⟨Lower.Wellformed.lowerWithinAt_prepare budget code lowerable, ?_⟩
    rw [inlined] at lowerable ⊢
    exact (lowerWithinAt_law (Thunk.withinLaw_inline_id sourceLaw inlinable lowerable)).2

/-- Every program in one argument that `prepare` inlines, and that the lowering
refuses as written, has a source law at every budget, and lowers to a module
with that law. -/
@[trust_claim] theorem lowerWithinAt_prepare_law [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] (budget : Dialect.Loops) {argument result : Ty}
    {code : Code [argument] .prob result} (refused : Lower.Fragment.Lowerable code = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    ∃ law,
      Thunk.SourceLaw budget code law ∧
        Lower.lowerWithinAt budget code = some (Lower.moduleAt budget (Lower.Thunk.prepare code)) ∧
        Dialect.Module.lawAt argument result (Lower.moduleAt budget (Lower.Thunk.prepare code)) =
          some law := by
  rcases Lower.Thunk.prepare_cases code with same | ⟨inlinable, _⟩
  · rw [same, refused] at lowerable
    exact absurd lowerable Bool.false_ne_true
  · obtain ⟨law, sourceLaw⟩ :=
      Thunk.sourceLaw_of_inlinable budget code.size code (Nat.le_refl _) inlinable
    exact ⟨law, sourceLaw, lowerWithinAt_inline_law sourceLaw refused lowerable⟩

/-- A program in one argument with no loop that `prepare` inlines lowers to a
module whose law is the program's meaning.

`plainCode` restricts the source to the fragment accepted by the
thunk-inlining analysis, which excludes state loops and normalization.
`safe` supplies a probability meaning at every argument. `refused` states that direct lowering does not accept the
original program. `lowerable` states that the result of `prepare`, which
inlines known suspended computations, does pass the lowering check. The
registered `Fusions` must carry law-preservation proofs.

The conclusion proves successful lowering of the original program to the
prepared module and equality of that module's independent law with the
source's meaning at each argument. `Laws.embed` regards the probability law
as an s-finite law. The arbitrary loop budget adds no truncation to this
fragment, and the theorem makes no assertion about native arithmetic. -/
@[trust_claim] theorem lowerWithinAt_inline_meaning [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] {budget : Dialect.Loops} {argument result : Ty}
    {code : Code [argument] .prob result} (plainCode : Lower.Thunk.plain code true = true)
    (safe : Safe code Probability.Measure.Set.univ)
    (refused : Lower.Fragment.Lowerable code = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true) :
    Lower.lowerWithinAt budget code = some (Lower.moduleAt budget (Lower.Thunk.prepare code)) ∧
      Dialect.Module.lawAt argument result (Lower.moduleAt budget (Lower.Thunk.prepare code)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) :=
  lowerWithinAt_inline_law
    (.leaf (Lower.Thunk.flat_of_plain _ Lower.Thunk.Known.none true plainCode) safe) refused
    lowerable

/-- A program in one argument that the lowering refuses with its thunks copied,
whose regions `rewrite` replaces, and whose rewriting the lowering accepts once
prepared, lowers to that rewriting's module, and the module's law is the
program's meaning.

`found` requires successful rewriting of supported scored and normalized
regions. `refused` selects this route by requiring that thunk preparation of
the original code fails the lowering fragment check. `lowerable` requires
that preparation of the rewritten code passes it. `safe` justifies the
original probability program's meaning at every value of its one free
argument. `Fusions.Lawful` requires any registered replacement of a source
pattern by a dialect operation to preserve its law.

The conclusion establishes successful lowering to the prepared rewritten
module and equality of its independent law with the original source meaning.
`Laws.embed` views the source probability law as an s-finite law. The
statement applies at every supplied loop budget and does not claim native
compiler or numerical correctness. -/
@[trust_claim] theorem lowerWithinAt_region_meaning [Lower.Fusion.Fusions]
    [Lower.Fusion.Fusions.Lawful] (budget : Dialect.Loops) {argument result : Ty}
    {code rewritten : Code [argument] .prob result}
    (found : Dialect.Region.rewrite code = some rewritten)
    (safe : Safe code Probability.Measure.Set.univ)
    (refused : Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = false)
    (lowerable : Lower.Fragment.Lowerable (Lower.Thunk.prepare rewritten) = true) :
    Lower.lowerWithinAt budget code = some (Lower.moduleAt budget (Lower.Thunk.prepare rewritten)) ∧
      Dialect.Module.lawAt argument result (Lower.moduleAt budget (Lower.Thunk.prepare rewritten)) =
        some (QuasiBorel.Hom.comp (Laws.embed .prob (space result)) (meaning code safe)) := by
  have rewrittenFound : Dialect.Region.rewriteResult code = .ok rewritten := by
    unfold Dialect.Region.rewrite at found
    cases ran : Dialect.Region.rewriteResult code with
    | error reason => simp [ran, Except.toOption] at found
    | ok actual =>
        simp only [ran, Except.toOption, Option.some.injEq] at found
        subst actual
        rfl
  have prepared : Dialect.Region.prepareRegions code = .ok (Lower.Thunk.prepare rewritten) := by
    simp only [Dialect.Region.prepareRegions, refused, rewrittenFound, Bool.false_eq_true,
      ite_false]
    rfl
  refine ⟨by
      simp only [Lower.Wellformed.lowerWithinAt_prepared, prepared, Except.toOption,
        Option.bind_some, lowerable, ite_true],
    ?_⟩
  have composed := Dialect.Region.composed_rewrite found
  have rewrittenSafe := Dialect.Region.rewrite_safe found _ safe
  have equal : meaning rewritten rewrittenSafe = meaning code safe := (meaning_eq_comp _ _).trans
    ((congrArg (fun reading => QuasiBorel.Hom.comp reading (Region.everywhere _))
        (Dialect.Region.meaningOn_rewrite found _ safe rewrittenSafe)).trans
      (meaning_eq_comp _ _).symm)
  rw [← equal]
  have sourceLaw := Thunk.sourceLaw_of_composed budget composed rewrittenSafe
  by_cases accepted : Lower.Fragment.Lowerable rewritten = true
  · rw [Lower.Thunk.prepare_of_lowerable accepted]
    exact (lowerWithinAt_law (sourceLaw.within accepted)).2
  · exact (lowerWithinAt_inline_law sourceLaw (Bool.eq_false_iff.mpr accepted) lowerable).2

/-- Every program in one argument the lowering accepts lowers by one of two
routes: its code with thunks copied, or, only where that is refused, its
rewriting with thunks copied. So `lowerWithinAt_law`, `lowerWithinAt_prepare_law`
and `lowerWithinAt_region_meaning` cover every module it produces. -/
@[trust_claim] theorem lowerWithinAt_covered [Lower.Fusion.Fusions] (budget : Dialect.Loops)
    {argument result : Ty} {code : Code [argument] .prob result} {module : Dialect.Module}
    (lowered : Lower.lowerWithinAt budget code = some module) :
    (Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = true ∧
        module = Lower.moduleAt budget (Lower.Thunk.prepare code)) ∨
      ∃ rewritten,
        Dialect.Region.rewrite code = some rewritten ∧
          Lower.Fragment.Lowerable (Lower.Thunk.prepare code) = false ∧
          Lower.Fragment.Lowerable (Lower.Thunk.prepare rewritten) = true ∧
          module = Lower.moduleAt budget (Lower.Thunk.prepare rewritten) := by
  rw [Lower.Wellformed.lowerWithinAt_prepared] at lowered
  cases prepared : Dialect.Region.prepareRegions code with
  | error reason =>
      simp only [prepared, Except.toOption, Option.bind_none] at lowered; cases lowered
  | ok preparedCode =>
      simp only [prepared, Except.toOption, Option.bind_some] at lowered
      split at lowered
      · next lowerable =>
          obtain rfl := (Option.some.inj lowered).symm
          rcases Dialect.Region.prepareRegions_cases code preparedCode prepared with
            ⟨direct, rfl⟩ | ⟨refused, rewritten, found, rfl⟩
          · exact Or.inl ⟨direct, rfl⟩
          · exact Or.inr ⟨rewritten, found, refused, lowerable, rfl⟩
      · cases lowered

end RePPL.Choir.Law.Open
