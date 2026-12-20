module

public import RePPL.Inference.SMC.Population.Conditional.Resample
public import RePPL.Inference.SMC.Population.Pinned.Move

@[expose] public section

set_option autoImplicit false

/-!
# The conditional resampling move as a program

`moveProgram` takes a marked population. It draws a new mark uniformly, draws
the parents, writes the old mark over the new mark's parent, gathers, and
returns the gathered population at the new mark.

Its law is the average over the new marks of the laws reached there
(`moves`), and it keeps the marked value (`retains`): the new mark's parent is
the old mark, and gathering copies the parent's value. So resampling is a
conditional step for every target (`conditional_step`), and a conditional
population followed by the move is a conditional population for the same
target (`resampleAt`).

The program is assembled by substitution, as `Pinned.Move.moveProgram` is.
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Conditional.Resample.Move

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Images
  (pairRead pairRead_safe pairRead_lookup push_lookup ofRenaming_lookup)
open Ch.Meaning.Safe.Substitution (images_push)
open Forms.Population
open Population.Marked (markedTy mark reference)
open Population.Overwrite (overwriteValue overwrite_safe overwriteAt overwrite_at
  overwriteAt_apply)
open Population.Resample (gather_safe gatherAt gatherAt_apply ancestors_safe resample_safe)
open Pinned.Move (beneath)
open MCMC.Invariant.Law (sectionLaw)
open MCMC.Invariant.Bind (ret_law)

variable {context : Ctx} {result : Ty} (count : Nat) [NeZero count]

/-- The overwrite's context read beneath the parents, the new mark, the old
mark and the population: the new mark, the old mark, the parents. -/
def writeRead :
    Substitution (.index [count] :: .index [count] :: .tensor [count] (.index [count]) :: context)
      (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
        populationTy count result :: context) :=
  Substitution.push
    (Substitution.push (Substitution.push (Substitution.ofRenaming beneath) (.var .head))
      (.var (.tail (.tail .head))))
    (.var (.tail .head))

omit [NeZero count] in
theorem writeRead_safe :
    ∀ {ty : Ty} (boundVar : Var (.index [count] :: .index [count] ::
        .tensor [count] (.index [count]) :: context) ty),
      Safe (writeRead (context := context) (result := result) count boundVar) Measure.Set.univ :=
  images_push (Safe.var _)
    (images_push (Safe.var _) (images_push (Safe.var _) (Safe.Images.ofRenaming beneath)))

/-- The parents with the old mark written at the new mark. -/
def rewrittenValue :
    Val (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
      populationTy count result :: context) (.tensor [count] (.index [count])) :=
  (overwriteValue (context := context) (entry := .index [count]) count).subst (writeRead count)

omit [NeZero count] in
theorem rewritten_safe :
    Safe (rewrittenValue (context := context) (result := result) count) Measure.Set.univ :=
  Safe.subst (overwriteValue count) (writeRead count)
    (fun boundVar => writeRead_safe count boundVar) (overwrite_safe count)

omit [NeZero count] in
theorem rewritten_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (old fresh : Shape.Index [count])
    (parents : (space (.tensor [count] (.index [count]))).Carrier) :
    meaning (rewrittenValue count) (rewritten_safe count)
        ((parents, fresh, old, draws, input) :
          (environment (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
            populationTy count result :: context)).Carrier) =
      overwriteAt (entry := .index [count]) count fresh (old, parents) :=
  (subst_at (overwriteValue count) (overwrite_safe count) (writeRead count)
    (fun boundVar => writeRead_safe count boundVar) (rewritten_safe count) _
    ((fresh, old, parents, input) :
      (environment (.index [count] :: .index [count] :: .tensor [count] (.index [count]) ::
        context)).Carrier)
    (push_lookup (Safe.var _)
      (images_push (Safe.var _) (images_push (Safe.var _) (Safe.Images.ofRenaming beneath)))
      _ _ _
      (push_lookup (Safe.var _) (images_push (Safe.var _) (Safe.Images.ofRenaming beneath))
        _ _ _
        (push_lookup (Safe.var _) (Safe.Images.ofRenaming beneath) _ _ _
          (fun boundVar => ofRenaming_lookup beneath _ boundVar) (Safe.Values.var_apply _ _ _))
        (Safe.Values.var_apply _ _ _))
      (Safe.Values.var_apply _ _ _))).trans
    (overwrite_at count input parents old fresh)

/-- The gather's context read beneath the move's binders: the rewritten
parents, then the population. -/
def gatherRead :
    Substitution (.tensor [count] (.index [count]) :: populationTy count result :: context)
      (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
        populationTy count result :: context) :=
  Substitution.push
    (Substitution.push (Substitution.ofRenaming beneath) (.var (.tail (.tail (.tail .head)))))
    (rewrittenValue count)

omit [NeZero count] in
theorem gatherRead_safe :
    ∀ {ty : Ty} (boundVar : Var (.tensor [count] (.index [count]) ::
        populationTy count result :: context) ty),
      Safe (gatherRead (context := context) (result := result) count boundVar) Measure.Set.univ :=
  images_push (rewritten_safe count) (images_push (Safe.var _) (Safe.Images.ofRenaming beneath))

/-- The population gathered from the rewritten parents. -/
def gathered :
    Val (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
      populationTy count result :: context) (populationTy count result) :=
  (gatherValue (context := context) (ty := result) count).subst (gatherRead count)

omit [NeZero count] in
theorem gathered_safe :
    Safe (gathered (context := context) (result := result) count) Measure.Set.univ :=
  Safe.subst (gatherValue count) (gatherRead count)
    (fun boundVar => gatherRead_safe count boundVar) (gather_safe count)

omit [NeZero count] in
theorem gathered_meaning (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (old fresh : Shape.Index [count])
    (parents : (space (.tensor [count] (.index [count]))).Carrier) :
    meaning (gathered count) (gathered_safe count)
        ((parents, fresh, old, draws, input) :
          (environment (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
            populationTy count result :: context)).Carrier) =
      gatherAt count input draws
        (overwriteAt (entry := .index [count]) count fresh (old, parents)) :=
  subst_at (gatherValue count) (gather_safe count) (gatherRead count)
    (fun boundVar => gatherRead_safe count boundVar) (gathered_safe count) _
    ((overwriteAt (entry := .index [count]) count fresh (old, parents), draws, input) :
      (environment (.tensor [count] (.index [count]) :: populationTy count result ::
        context)).Carrier)
    (push_lookup (rewritten_safe count)
      (images_push (Safe.var _) (Safe.Images.ofRenaming beneath)) _ _ _
      (push_lookup (Safe.var _) (Safe.Images.ofRenaming beneath) _ _ _
        (fun boundVar => ofRenaming_lookup beneath _ boundVar) (Safe.Values.var_apply _ _ _))
      (rewritten_meaning count input draws old fresh parents))

/-- The parents' context read beneath the new mark and the old mark. -/
def ancestorsRead :
    Renaming (populationTy count result :: context)
      (.index [count] :: .index [count] :: populationTy count result :: context) :=
  Renaming.extend (fun boundVar => .tail (.tail (.tail boundVar))) (.tail (.tail .head))

/-- Draw the parents, write the old mark at the new mark, gather. The context
is the new mark, the old mark, then the population. -/
def placing :
    Code (.index [count] :: .index [count] :: populationTy count result :: context) .prob
      (markedTy count result) :=
  let draws := (ancestorsProgram count).rename (ancestorsRead count)
  ch% mark ⊢ do
    let ancestors ← draws
    return (gathered count, mark)

theorem placing_safe :
    Safe (placing (context := context) (result := result) count) Measure.Set.univ :=
  Safe.bind (Safe.rename (ancestorsProgram count) (ancestorsRead count) (ancestors_safe count))
    (Safe.ret (Safe.pair (gathered_safe count) (Safe.var _)))

theorem placing_law (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (old fresh : Shape.Index [count]) :
    Laws.embed .prob (space (markedTy count result))
        (meaning (placing count) (placing_safe count)
          ((fresh, old, draws, input) :
            (environment (.index [count] :: .index [count] :: populationTy count result ::
              context)).Carrier)) =
      SFinite.map (placed count input draws fresh old) (ancestorsLaw count input draws) := by
  have run := rename_at (ancestorsProgram count) (ancestors_safe count)
    (ancestorsRead (context := context) (result := result) count)
    (Safe.rename (ancestorsProgram count) (ancestorsRead count) (ancestors_safe count))
    ((fresh, old, draws, input) :
      (environment (.index [count] :: .index [count] :: populationTy count result ::
        context)).Carrier)
    (draws, input) (fun boundVar => by cases boundVar <;> rfl)
  refine (bind_embed_everywhere _ _ (placing_safe count)
    (Safe.rename (ancestorsProgram count) (ancestorsRead count) (ancestors_safe count))
    (Safe.ret (Safe.pair (gathered_safe count) (Safe.var _))) (fresh, old, draws, input)).trans ?_
  show _ = SFinite.bind (ancestorsLaw count input draws)
    (Hom.comp (SFinite.unit _) (placed count input draws fresh old))
  refine SFinite.bind_congr (congrArg (Laws.embed .prob _) run) fun parents => ?_
  show Laws.embed .prob (space (markedTy count result))
      (meaning (.ret (.pair (gathered count) (.var (.tail .head)))) _
        ((parents, fresh, old, draws, input) :
          (environment (.tensor [count] (.index [count]) :: .index [count] :: .index [count] ::
            populationTy count result :: context)).Carrier)) =
    SFinite.pure (space (markedTy count result)) (placed count input draws fresh old parents)
  refine (ret_law (Safe.pair (gathered_safe count) (Safe.var _)) _ _).trans
    (congrArg (SFinite.pure _) ?_)
  erw [Safe.Rules.pair_apply _ _ _ (gathered_safe count) (Safe.var _), gathered_meaning,
    Safe.Values.var_apply]
  rfl

/-- The move with the old mark and the population as two variables. -/
def unpacked :
    Code (.index [count] :: populationTy count result :: context) .prob (markedTy count result) :=
  ch% previousMark ⊢ do
    let mark ← uniformLane (context := context) (ty := result) count
    placing count

theorem unpacked_safe :
    Safe (unpacked (context := context) (result := result) count) Measure.Set.univ :=
  Safe.bind (Safe.rename (uniformLane count) (Renaming.weaken (.index [count]))
    (Pick.uniform_safe count)) (placing_safe count)

/-- The law reached at each new mark, from one old mark of one population. -/
noncomputable def freshKernel (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (old : Shape.Index [count]) :
    Hom (space (.index [count])) (SFinite.object (space (markedTy count result))) :=
  sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (placing count) (placing_safe count)))
    ((old, draws, input) :
      (environment (.index [count] :: populationTy count result :: context)).Carrier)

theorem unpacked_law (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (old : Shape.Index [count]) :
    Laws.embed .prob (space (markedTy count result))
        (meaning (unpacked count) (unpacked_safe count)
          ((old, draws, input) :
            (environment (.index [count] :: populationTy count result :: context)).Carrier)) =
      SFinite.bind (SFinite.ofProbability (Empty.uniformLaw count))
        (freshKernel count input draws old) := by
  refine (bind_embed_everywhere _ _ (unpacked_safe count)
    (Safe.rename (uniformLane count) (Renaming.weaken (.index [count])) (Pick.uniform_safe count))
    (placing_safe count) (old, draws, input)).trans ?_
  refine SFinite.bind_congr ?_ fun fresh => rfl
  exact congrArg (Laws.embed .prob _)
    ((rename_at (uniformLane count) (Pick.uniform_safe count)
      (Renaming.weaken (.index [count])) _
      ((old, draws, input) :
        (environment (.index [count] :: populationTy count result :: context)).Carrier)
      (draws, input) (fun boundVar => by cases boundVar <;> rfl)).trans
      (Pick.uniform_meaning count input draws))

/-- The conditional resampling move: a marked population to a marked
population. -/
def moveProgram : Code (markedTy count result :: context) .prob (markedTy count result) :=
  (unpacked count).subst pairRead

theorem move_safe :
    Safe (moveProgram (context := context) (result := result) count) Measure.Set.univ :=
  Safe.subst (unpacked count) pairRead (fun boundVar => pairRead_safe boundVar)
    (unpacked_safe count)

theorem move_law (input : (environment context).Carrier)
    (draws : (space (populationTy count result)).Carrier) (old : Shape.Index [count]) :
    Laws.embed .prob (space (markedTy count result))
        (meaning (moveProgram count) (move_safe count)
          (((draws, old), input) : (environment (markedTy count result :: context)).Carrier)) =
      SFinite.bind (SFinite.ofProbability (Empty.uniformLaw count))
        (freshKernel count input draws old) :=
  (congrArg (Laws.embed .prob (space (markedTy count result)))
    (subst_at (unpacked count) (unpacked_safe count) pairRead
      (fun boundVar => pairRead_safe boundVar) (move_safe count) _ _
      (fun boundVar => pairRead_lookup (first := populationTy count result)
        (second := .index [count]) input
        ((draws, old) : (space (markedTy count result)).Carrier) boundVar))).trans
    (unpacked_law count input draws old)

/-- The move as a kernel of the marked population, at one environment. -/
noncomputable def moveAt (input : (environment context).Carrier) :
    Hom (space (markedTy count result)) (SFinite.object (space (markedTy count result))) :=
  sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (moveProgram count) (move_safe count))) input

/-- The program is a conditional move of resampling. -/
theorem moves (input : (environment context).Carrier) :
    Moves count input (moveAt (result := result) count input) := by
  intro draws parent
  refine (move_law count input draws (parent, ())).trans ?_
  refine (uniform_bind count _ draws).trans
    (SFinite.laneAverage_congr _ draws fun child => ?_)
  exact placing_law count input draws (parent, ()) (child, ())

/-- The move keeps the marked value. -/
theorem retains (input : (environment context).Carrier) :
    SFinite.Retains (reference count result) (reference count result)
      (moveAt (result := result) count input) := by
  intro held
  show SFinite.Concentrated (Laws.embed .prob (space (markedTy count result))
    (meaning (moveProgram count) (move_safe count)
      (((held.1, held.2), input) : (environment (markedTy count result :: context)).Carrier))) _
  rw [move_law]
  refine SFinite.concentrated_bind _ _ fun fresh => ?_
  show SFinite.Concentrated (Laws.embed .prob (space (markedTy count result))
    (meaning (placing count) (placing_safe count)
      ((fresh, held.2, held.1, input) :
        (environment (.index [count] :: .index [count] :: populationTy count result ::
          context)).Carrier))) _
  rw [placing_law]
  show SFinite.Concentrated (SFinite.bind (ancestorsLaw count input held.1)
    (Hom.comp (SFinite.unit _) (placed count input held.1 fresh held.2))) _
  refine SFinite.concentrated_bind _ _ fun parents => ?_
  show SFinite.Concentrated
    (SFinite.pure (space (markedTy count result)) (placed count input held.1 fresh held.2 parents))
    _
  refine SFinite.concentrated_pure _ ?_
  show reference count result
      (gatherAt count input held.1
        (overwriteAt (entry := .index [count]) count fresh (held.2, parents)), fresh) =
    reference count result held
  rw [Marked.reference_apply, gatherAt_apply, overwriteAt_apply, Shape.indexEqual_iff.mpr rfl]
  rfl

/-- Resampling, at one environment. -/
noncomputable def step (input : (environment context).Carrier) :
    Hom (space (populationTy count result)) (SFinite.object (space (populationTy count result))) :=
  sectionLaw (Hom.comp (Laws.embed .prob _) (meaning (resampleProgram count) (resample_safe count)))
    input

/-- Resampling is a conditional step for every target, lifted by the move. -/
theorem conditional_step (input : (environment context).Carrier)
    (target : SFinite.Law (space result)) :
    SFinite.ConditionalStep (mark count result) (reference count result) (mark count result)
      (reference count result) target target (step count input)
      fun conditional => Hom.comp (SFinite.extend (moveAt count input)) conditional :=
  SFinite.ConditionalStep.of_move target
    (Hom.ext fun draws => square count input (moves count input) draws) (retains count input)

variable (conditional : Code (result :: context) .prob (markedTy count result))
  (conditionalSafe : Safe conditional Measure.Set.univ)

/-- A conditional program followed by the move. -/
def afterProgram : Code (result :: context) .prob (markedTy count result) :=
  ch% do
    let samples ← conditional
    (moveProgram count).rename (Renaming.lift (Renaming.weaken result))

include conditionalSafe in
theorem after_safe : Safe (afterProgram count conditional) Measure.Set.univ :=
  Safe.bind conditionalSafe
    (Safe.rename (moveProgram count) (Renaming.lift (Renaming.weaken result)) (move_safe count))

/-- The program's law is the conditional program's law bound to the move. -/
theorem after_law (input : (environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed .prob _)
        (meaning (afterProgram count conditional) (after_safe count conditional conditionalSafe)))
        input =
      Hom.comp (SFinite.extend (moveAt count input))
        (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning conditional conditionalSafe))
          input) := by
  apply Hom.ext
  intro point
  show Laws.embed .prob (space (markedTy count result))
      (meaning (afterProgram count conditional) _
        ((point, input) : (environment (result :: context)).Carrier)) =
    SFinite.bind (Laws.embed .prob _ (meaning conditional conditionalSafe (point, input)))
      (moveAt count input)
  refine (bind_embed_everywhere _ _ (after_safe count conditional conditionalSafe)
    conditionalSafe
    (Safe.rename (moveProgram count) (Renaming.lift (Renaming.weaken result)) (move_safe count))
    (point, input)).trans ?_
  refine SFinite.bind_congr rfl fun held => ?_
  exact congrArg (Laws.embed .prob (space (markedTy count result)))
    (rename_at (moveProgram count) (move_safe count) (Renaming.lift (Renaming.weaken result)) _
      ((held, point, input) : (environment (markedTy count result :: result :: context)).Carrier)
      (held, input) (fun boundVar => by cases boundVar <;> rfl))

end RePPL.Inference.SMC.Population.Conditional.Resample.Move

namespace RePPL.Inference.SMC.Population.Conditional

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy resampleProgram)
open Population.Marked (markedTy mark reference)
open MCMC.Invariant.Law (sectionLaw)
open Resample.Move (afterProgram after_safe after_law conditional_step step moveAt)

variable {context : Ctx} {current : Ty} {X : Core.Law.QSpace}
  {encode : Hom X (environment context)} {count : Nat} [NeZero count]

/-- Conditional resampling is a conditional move from a target to itself,
beside the unconditional resampling step. -/
@[macro_inline] def resampleMove {grade : Grade} {source : Code context grade current}
    (sourceSafe : Safe source Measure.Set.univ) :
    ConditionalMoveAnswer encode count (resampleProgram count) source source where
  exhibit := afterProgram count
  holds :=
    ⟨(_, _), fun x conditional => Hom.comp (SFinite.extend (moveAt count (encode x))) conditional,
      ⟨⟨sourceSafe, rfl⟩, ⟨sourceSafe, rfl⟩⟩,
      ⟨Population.Resample.resample_safe count, fun x => conditional_step count (encode x) _⟩,
      fun conditional conditionalSafe =>
        ⟨after_safe count conditional conditionalSafe,
          fun x => after_law count conditional conditionalSafe (encode x)⟩⟩

/-- A conditional population followed by the conditional resampling move is a
conditional population for the same target, beside the resampled forward
population. -/
@[macro_inline] def resampleAt {grade : Grade} {source : Code context grade current}
    {forward : Code context .prob (populationTy count current)}
    (held : ConditionalAnswer encode count forward source) :
    ConditionalAnswer encode count (.bind forward (resampleProgram count)) source :=
  applyAt held (resampleMove held.safe)

end RePPL.Inference.SMC.Population.Conditional
