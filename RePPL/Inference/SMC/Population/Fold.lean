module

public import RePPL.Inference.SMC.Population.Step
public import RePPL.Inference.Weighted.Law
public import RePPL.Ch.Meaning.Fold.Rule

@[expose] public section

set_option autoImplicit false

/-! # A population through a loop

A loop `foldM initial step rows` runs a kernel of the state once per row. A
population for `initial`, and a population step for `step` read as a kernel
of the state at every row beside the encoded environments, answer the loop
(`foldAt`): the program runs the population and then the step at each row.
The squares of the rows paste along the list (`Commutes.foldM_valid`), with
the empirical readout as the family at every prefix, so the loop's types and
the row's type are unrestricted.

A step for another kernel answers the loop when that kernel, at each row,
carries the law the loop has reached before the row to the law it has reached
after it (`carriedAt`, `reached`). The step's square names no law and the
carrying names no population (`Commutes.foldM_carried`). The loop's own step
carries by definition (`reached_snoc`); so does the step followed by a kernel
that keeps the law reached after the row (`refreshedAt`), which is
rejuvenation inside the loop. A kernel that keeps the step's law from every
start keeps every law the loop reaches after a row, since that law is the
law before the row followed by the step (`keeps_reached`, `absorbedAt`): the
premise names no prefix of the rows.
-/

namespace RePPL.Inference.SMC.Population.Fold

open Probability Probability.QuasiBorel
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Square Ch.Meaning.Square.Carries
open Ch.Meaning.Space.Laws (swap swap_agreement)
open Ch.Meaning.Fold.Rule (foldM_embed)
open Ch.Meaning.Fold.Rule.Fold (foldM_safe stepKernel)
open MCMC.Invariant.Law (sectionLaw)
open SMC.Population.Law (laneEmpirical weightedPopulationAt sat_weightedPopulationAt_empirical)
open SMC.Population.Step (StepAnswer)
open Weighted.Law (extendEncoding)

variable {context : Ctx} {row state : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {count between : Nat} [NeZero count] [NeZero between]
  {grade : Grade}

/-- Exchanging the two newest variables twice is the phrase. -/
theorem rename_swap_swap {first second : Ty} {judgment : Judgment}
    (phrase : Phrase (second :: first :: context) judgment) :
    (phrase.rename swap).rename swap = phrase := by
  have same : (Renaming.comp swap swap :
      Renaming (second :: first :: context) (second :: first :: context)) =
      (Renaming.id : Renaming (second :: first :: context) (second :: first :: context)) := by
    funext ty boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar <;> rfl
  rw [Phrase.rename_comp, same, Phrase.rename_id]

/-- A population for a loop's start, and a population step for its step as a
kernel of the state at every row, answer the loop: the population, then the
step at each row. -/
@[macro_inline] def foldAt {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    (rowsSafe : Safe rows Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode state count) initial)
    (stepper : StepAnswer (extendEncoding row encode) count count (step.rename swap)) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode state count) (Code.foldM initial step rows) where
  exhibit := Code.foldM population.exhibit (stepper.exhibit.rename swap) rows
  holds := by
    obtain ⟨initialSafe, initialReading⟩ := population.denotation
    obtain ⟨populationSafe, populationReading⟩ := population.realization
    have proper := (sat_weightedPopulationAt_empirical _ _ _ _ _).mp population.satisfaction
    rw [populationReading, initialReading] at proper
    obtain ⟨_, _, ⟨swappedSafe, rfl⟩, square, ⟨stepperSafe, rfl⟩⟩ := stepper.holds
    have stepSafe : Safe step Measure.Set.univ := by
      have twice : Safe ((step.rename swap).rename swap) Measure.Set.univ :=
        Safe.renameOn (step.rename swap) swap (fun _ => trivial) swappedSafe
      rwa [rename_swap_swap] at twice
    have loopSafe : Safe (stepper.exhibit.rename swap) Measure.Set.univ :=
      Safe.renameOn stepper.exhibit swap (fun _ => trivial) stepperSafe
    have safe := foldM_safe initialSafe stepSafe rowsSafe
    have programSafe := foldM_safe populationSafe loopSafe rowsSafe
    refine ⟨_, _, Core.Law.lawDenotation _ safe, ?_, ⟨programSafe, rfl⟩⟩
    apply (sat_weightedPopulationAt_empirical _ _ _ _ _).mpr
    intro x
    have each : ∀ value draws, True →
        Commutes (laneEmpirical count state) (stepKernel step stepSafe (encode x) value)
          (stepKernel (stepper.exhibit.rename swap) loopSafe (encode x) value)
          (laneEmpirical count state) draws := fun value draws _ => by
      have source : sectionLaw (Hom.comp (Laws.embed grade _) (meaning (step.rename swap) swappedSafe))
          (extendEncoding row encode (value, x)) = stepKernel step stepSafe (encode x) value :=
        Hom.ext fun current => congrArg (Laws.embed grade (space state))
          (rename_at step stepSafe swap swappedSafe (current, value, encode x)
            (value, current, encode x) (swap_agreement current value (encode x)))
      have target : sectionLaw (Hom.comp (Laws.embed .prob _) (meaning stepper.exhibit stepperSafe))
          (extendEncoding row encode (value, x)) =
          stepKernel (stepper.exhibit.rename swap) loopSafe (encode x) value :=
        Hom.ext fun lanes => congrArg (Laws.embed .prob _)
          (rename_at stepper.exhibit stepperSafe swap loopSafe (value, lanes, encode x)
            (lanes, value, encode x) (swap_agreement value lanes (encode x))).symm
      exact source ▸ target ▸ square (value, x) draws
    have folded := Commutes.foldM_valid (fun _ => True) each
      (fun _ _ _ _ _ _ agree => congrArg _ (Hom.ext fun point => agree point trivial))
    change SFinite.bind
        (Laws.embed .prob _ (meaning (Code.foldM population.exhibit (stepper.exhibit.rename swap) rows)
          programSafe (encode x)))
        (laneEmpirical count state) =
      Laws.embed grade (space state) (meaning (Code.foldM initial step rows) safe (encode x))
    have start : SFinite.bind
        (Laws.embed .prob _ (meaning population.exhibit populationSafe (encode x)))
        (laneEmpirical count state) =
      Laws.embed grade (space state) (meaning initial initialSafe (encode x)) := proper x
    rw [foldM_embed initial step rows safe initialSafe stepSafe rowsSafe (encode x),
      foldM_embed population.exhibit (stepper.exhibit.rename swap) rows programSafe populationSafe
        loopSafe rowsSafe (encode x),
      ← start, SFinite.bind_assoc, SFinite.bind_assoc]
    exact congrArg (SFinite.bind _) (Hom.ext fun draws => (folded _ draws trivial).symm)

/-- The law a loop has reached after some of its rows: its start, then its
step at each of them. -/
noncomputable def reached {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (input : (environment context).Carrier) (visited : List (space row).Carrier) :
    SFinite.Law (space state) :=
  SFinite.bind (Laws.embed grade (space state) (meaning initial initialSafe input))
    (Ch.Meaning.Fold.Rule.Fold.rest step stepSafe input visited)

/-- The loop's step at a row carries the law reached before the row to the
law reached after it. -/
theorem reached_snoc {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (input : (environment context).Carrier) (visited : List (space row).Carrier)
    (value : (space row).Carrier) :
    Carries (reached initialSafe stepSafe input visited) (stepKernel step stepSafe input value)
      (reached initialSafe stepSafe input (visited ++ [value])) := by
  unfold Carries reached Ch.Meaning.Fold.Rule.Fold.rest
  rw [kernel_snoc]
  exact SFinite.bind_assoc _ _ _

/-- A kernel that keeps a step's law from every start keeps the law a loop
has reached after a row. -/
theorem keeps_reached {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (input : (environment context).Carrier) (visited : List (space row).Carrier)
    (value : (space row).Carrier) {move : Hom (space state) (SFinite.object (space state))}
    (keeps : ∀ law : SFinite.Law (space state),
      Invariant (SFinite.bind law (stepKernel step stepSafe input value)) move) :
    Invariant (reached initialSafe stepSafe input (visited ++ [value])) move := by
  have snoc := reached_snoc initialSafe stepSafe input visited value
  unfold Carries at snoc
  rw [← snoc]
  exact keeps _

/-- A loop's step with its binders exchanged, read as a kernel of the state
at a row beside an encoded environment, is the step's kernel at that row. -/
theorem sectionLaw_swap {step : Code (row :: state :: context) grade state}
    (stepSafe : Safe step Measure.Set.univ) (swappedSafe : Safe (step.rename swap) Measure.Set.univ)
    (value : (space row).Carrier) (x : X.Carrier) :
    sectionLaw (Hom.comp (Laws.embed grade _) (meaning (step.rename swap) swappedSafe))
        (extendEncoding row encode (value, x)) =
      stepKernel step stepSafe (encode x) value :=
  Hom.ext fun current => congrArg (Laws.embed grade (space state))
    (rename_at step stepSafe swap swappedSafe (current, value, encode x)
      (value, current, encode x) (swap_agreement current value (encode x)))

/-- A population for a loop's start, and a population step for a kernel of
the state at every row, answer the loop when the kernel at each row carries
the law the loop has reached before the row to the law it has reached after
it. -/
@[macro_inline] def carriedAt {moveGrade : Grade} {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    {move : Code (state :: row :: context) moveGrade state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) (moveSafe : Safe move Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode state count) initial)
    (mover : StepAnswer (extendEncoding row encode) count count move)
    (carries : ∀ x visited value remaining,
      Ch.Meaning.FirstOrder.List.decode (meaning rows rowsSafe (encode x)) =
        visited ++ value :: remaining →
      Carries (reached initialSafe stepSafe (encode x) visited)
        (sectionLaw (Hom.comp (Laws.embed moveGrade _) (meaning move moveSafe))
          (extendEncoding row encode (value, x)))
        (reached initialSafe stepSafe (encode x) (visited ++ [value]))) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode state count) (Code.foldM initial step rows) where
  exhibit := Code.foldM population.exhibit (mover.exhibit.rename swap) rows
  holds := by
    obtain ⟨_, initialReading⟩ := population.denotation
    obtain ⟨populationSafe, populationReading⟩ := population.realization
    have proper := (sat_weightedPopulationAt_empirical _ _ _ _ _).mp population.satisfaction
    rw [populationReading, initialReading] at proper
    obtain ⟨_, _, ⟨_, rfl⟩, square, ⟨moverSafe, rfl⟩⟩ := mover.holds
    have loopSafe : Safe (mover.exhibit.rename swap) Measure.Set.univ :=
      Safe.renameOn mover.exhibit swap (fun _ => trivial) moverSafe
    have safe := foldM_safe initialSafe stepSafe rowsSafe
    have programSafe := foldM_safe populationSafe loopSafe rowsSafe
    refine ⟨_, _, Core.Law.lawDenotation _ safe, ?_, ⟨programSafe, rfl⟩⟩
    apply (sat_weightedPopulationAt_empirical _ _ _ _ _).mpr
    intro x
    have each : ∀ value draws,
        Commutes (laneEmpirical count state)
          (sectionLaw (Hom.comp (Laws.embed moveGrade _) (meaning move moveSafe))
            (extendEncoding row encode (value, x)))
          (stepKernel (mover.exhibit.rename swap) loopSafe (encode x) value)
          (laneEmpirical count state) draws := fun value draws => by
      have target : sectionLaw (Hom.comp (Laws.embed .prob _) (meaning mover.exhibit moverSafe))
          (extendEncoding row encode (value, x)) =
          stepKernel (mover.exhibit.rename swap) loopSafe (encode x) value :=
        Hom.ext fun lanes => congrArg (Laws.embed .prob _)
          (rename_at mover.exhibit moverSafe swap loopSafe (value, lanes, encode x)
            (lanes, value, encode x) (swap_agreement value lanes (encode x))).symm
      exact target ▸ square (value, x) draws
    change SFinite.bind
        (Laws.embed .prob _ (meaning (Code.foldM population.exhibit (mover.exhibit.rename swap) rows)
          programSafe (encode x)))
        (laneEmpirical count state) =
      Laws.embed grade (space state) (meaning (Code.foldM initial step rows) safe (encode x))
    have start : SFinite.bind
        (Laws.embed .prob _ (meaning population.exhibit populationSafe (encode x)))
        (laneEmpirical count state) =
      reached initialSafe stepSafe (encode x) [] :=
      (proper x).trans (SFinite.bind_unit _).symm
    rw [foldM_embed initial step rows safe initialSafe stepSafe rowsSafe (encode x),
      foldM_embed population.exhibit (mover.exhibit.rename swap) rows programSafe populationSafe
        loopSafe rowsSafe (encode x)]
    exact Commutes.foldM_carried (reached initialSafe stepSafe (encode x)) _ _ start each
      (carries x)

/-- A population for a loop's start, a step for the loop's step and a step
for a kernel of the new state at every row answer the loop when that kernel
keeps the law the loop has reached after the row: at each row the program
steps, then refreshes. -/
@[macro_inline] def refreshedAt {other : Grade} {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    {refresh : Code (state :: row :: context) other state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) (refreshSafe : Safe refresh Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode state count) initial)
    (stepper : StepAnswer (extendEncoding row encode) count between (step.rename swap))
    (refresher : StepAnswer (extendEncoding row encode) between count refresh)
    (keeps : ∀ x visited value remaining,
      Ch.Meaning.FirstOrder.List.decode (meaning rows rowsSafe (encode x)) =
        visited ++ value :: remaining →
      Invariant (reached initialSafe stepSafe (encode x) (visited ++ [value]))
        (sectionLaw (Hom.comp (Laws.embed other _) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode state count) (Code.foldM initial step rows) :=
  carriedAt initialSafe stepSafe rowsSafe
    (Safe.bind (Safe.renameOn step swap (fun _ => trivial) stepSafe)
      (Safe.rename refresh (Renaming.lift (Renaming.weaken state)) refreshSafe))
    population (Step.andThen stepper refresher)
    fun x visited value remaining path => by
      rw [Step.sectionLaw_bind (Safe.renameOn step swap (fun _ => trivial) stepSafe) refreshSafe,
        sectionLaw_swap stepSafe]
      exact Carries.seq (reached_snoc initialSafe stepSafe (encode x) visited value)
        (keeps x visited value remaining path)

/-- `refreshedAt` when the refreshing kernel keeps the step's law from every
start: the step absorbs it, at each row and whatever the loop has reached. -/
@[macro_inline] def absorbedAt {other : Grade} {initial : Code context grade state}
    {step : Code (row :: state :: context) grade state} {rows : Val context (.list row)}
    {refresh : Code (state :: row :: context) other state}
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (rowsSafe : Safe rows Measure.Set.univ) (refreshSafe : Safe refresh Measure.Set.univ)
    (population : Core.Law.LawAnswer
      (weightedPopulationAt encode state count) initial)
    (stepper : StepAnswer (extendEncoding row encode) count between (step.rename swap))
    (refresher : StepAnswer (extendEncoding row encode) between count refresh)
    (absorbs : ∀ x value (law : SFinite.Law (space state)),
      Invariant (SFinite.bind law (stepKernel step stepSafe (encode x) value))
        (sectionLaw (Hom.comp (Laws.embed other _) (meaning refresh refreshSafe))
          (extendEncoding row encode (value, x)))) :
    Core.Law.LawAnswer
      (weightedPopulationAt encode state count) (Code.foldM initial step rows) :=
  refreshedAt initialSafe stepSafe rowsSafe refreshSafe population stepper refresher
    fun x visited value _ _ =>
      keeps_reached initialSafe stepSafe (encode x) visited value (absorbs x value)

end RePPL.Inference.SMC.Population.Fold
