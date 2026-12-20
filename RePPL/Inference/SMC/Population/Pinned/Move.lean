module

public import RePPL.Inference.SMC.Population.Pinned
public import RePPL.Ch.Meaning.Safe.Images.Lookup

@[expose] public section

set_option autoImplicit false

/-!
# The conditional propagation move as a program

`moveProgram` takes a marked population and a new value. It runs the lane
program on the population, writes the pinned entry over the marked lane and
keeps the mark. The pinned entry is a value of the new value and the marked
lane's entry (`pin`).

Its law is the step followed by the write (`move_meaning`), so it supplies the
move of `Pinned.conditional_step` (`moves`). `liftProgram` draws a conditional
program at the new value's parent and moves the result: its law is the lift of
that conditional step (`lift_law`).

The program is assembled by substitution: the lane program read at the
population, the pin read at the new value and the marked entry, the overwrite
read at the mark, the pinned entry and the new population. Each is read back
by `Meaning.subst_at` with `Safe.Images.push_lookup`.
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Pinned.Move

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Ch.Meaning.Safe.Images
  (pairRead pairRead_safe pairRead_lookup push_lookup ofRenaming_lookup)
open Ch.Meaning.Safe.Substitution (images_push)
open Forms.Population (populationTy laneProgram)
open Population.Marked (markedTy)
open Population.Overwrite (overwriteValue overwrite_safe overwriteAt overwrite_at)
open MCMC.Invariant.Law (sectionLaw)

variable {context : Ctx} {current next : Ty} (count : Nat)
  (lane : Code (.product current (.real .nonneg) :: context) .prob (.product next (.real .nonneg)))
  (laneSafe : Safe lane Measure.Set.univ)
  (pin : Val (next :: .product current (.real .nonneg) :: context) (.product next (.real .nonneg)))
  (pinSafe : Safe pin Measure.Set.univ)

/-- Read a context beneath four binders. -/
def beneath {first second third fourth : Ty} :
    Renaming context (first :: second :: third :: fourth :: context) :=
  fun boundVar => .tail (.tail (.tail (.tail boundVar)))

/-- The pin's context read beneath the new population, the mark, the
population and the new value: the new value, then the marked lane's entry. -/
def pinRead :
    Substitution (next :: .product current (.real .nonneg) :: context)
      (populationTy count next :: .index [count] :: populationTy count current :: next ::
        context) :=
  Substitution.push
    (Substitution.push (Substitution.ofRenaming beneath)
      (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))))
    (.var (.tail (.tail (.tail .head))))

theorem pinRead_safe :
    ∀ {ty : Ty} (boundVar : Var (next :: .product current (.real .nonneg) :: context) ty),
      Safe (pinRead (context := context) (current := current) (next := next) count boundVar)
        Measure.Set.univ :=
  images_push (Safe.var _)
    (images_push (Safe.tensorIndex (Safe.var _) (Safe.var _)) (Safe.Images.ofRenaming beneath))

theorem pinRead_lookup (input : (environment context).Carrier) (arrival : (space next).Carrier)
    (population : (space (populationTy count current)).Carrier) (index : Shape.Index [count])
    (reached : (space (populationTy count next)).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (next :: .product current (.real .nonneg) :: context) ty),
      meaning (pinRead count boundVar) (pinRead_safe count boundVar)
          ((reached, index, population, arrival, input) :
            (environment (populationTy count next :: .index [count] ::
              populationTy count current :: next :: context)).Carrier) =
        lookup boundVar ((arrival, population index, input) :
          (environment (next :: .product current (.real .nonneg) :: context)).Carrier) :=
  push_lookup (Safe.var _)
    (images_push (Safe.tensorIndex (Safe.var _) (Safe.var _)) (Safe.Images.ofRenaming beneath))
    _ _ _
    (push_lookup (Safe.tensorIndex (Safe.var _) (Safe.var _)) (Safe.Images.ofRenaming beneath)
      _ _ _ (fun boundVar => ofRenaming_lookup beneath _ boundVar)
      (by
        erw [Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _),
          Safe.Values.var_apply, Safe.Values.var_apply]
        rfl))
    (Safe.Values.var_apply _ _ _)

/-- The pinned entry beneath the move's binders. -/
def pinned :
    Val (populationTy count next :: .index [count] :: populationTy count current :: next ::
      context) (.product next (.real .nonneg)) :=
  pin.subst (pinRead count)

include pinSafe in
theorem pinned_safe : Safe (pinned count pin) Measure.Set.univ :=
  Safe.subst pin (pinRead count) (fun boundVar => pinRead_safe count boundVar) pinSafe

theorem pinned_meaning (input : (environment context).Carrier) (arrival : (space next).Carrier)
    (population : (space (populationTy count current)).Carrier) (index : Shape.Index [count])
    (reached : (space (populationTy count next)).Carrier) :
    meaning (pinned count pin) (pinned_safe count pin pinSafe)
        ((reached, index, population, arrival, input) :
          (environment (populationTy count next :: .index [count] ::
            populationTy count current :: next :: context)).Carrier) =
      meaning pin pinSafe (arrival, population index, input) :=
  subst_at pin pinSafe (pinRead count) (fun boundVar => pinRead_safe count boundVar)
    (pinned_safe count pin pinSafe) _ _ fun boundVar =>
      pinRead_lookup count input arrival population index reached boundVar

/-- The overwrite's context read beneath the move's binders: the mark, the
pinned entry, the new population. -/
def writeRead :
    Substitution
      (.index [count] :: .product next (.real .nonneg) :: populationTy count next :: context)
      (populationTy count next :: .index [count] :: populationTy count current :: next ::
        context) :=
  Substitution.push
    (Substitution.push (Substitution.push (Substitution.ofRenaming beneath) (.var .head))
      (pinned count pin))
    (.var (.tail .head))

include pinSafe in
theorem writeRead_safe :
    ∀ {ty : Ty} (boundVar : Var (.index [count] :: .product next (.real .nonneg) ::
        populationTy count next :: context) ty),
      Safe (writeRead count pin boundVar) Measure.Set.univ :=
  images_push (Safe.var _)
    (images_push (pinned_safe count pin pinSafe)
      (images_push (Safe.var _) (Safe.Images.ofRenaming beneath)))

/-- The new population with the pinned entry written over the marked lane. -/
def written :
    Val (populationTy count next :: .index [count] :: populationTy count current :: next ::
      context) (populationTy count next) :=
  (overwriteValue count).subst (writeRead count pin)

include pinSafe in
theorem written_safe : Safe (written count pin) Measure.Set.univ :=
  Safe.subst (overwriteValue count) (writeRead count pin)
    (fun boundVar => writeRead_safe count pin pinSafe boundVar) (overwrite_safe count)

theorem written_meaning (input : (environment context).Carrier) (arrival : (space next).Carrier)
    (population : (space (populationTy count current)).Carrier) (index : Shape.Index [count])
    (reached : (space (populationTy count next)).Carrier) :
    meaning (written count pin) (written_safe count pin pinSafe)
        ((reached, index, population, arrival, input) :
          (environment (populationTy count next :: .index [count] ::
            populationTy count current :: next :: context)).Carrier) =
      overwriteAt count index (meaning pin pinSafe (arrival, population index, input), reached) :=
  (subst_at (overwriteValue count) (overwrite_safe count) (writeRead count pin)
    (fun boundVar => writeRead_safe count pin pinSafe boundVar)
    (written_safe count pin pinSafe) _
    ((index, meaning pin pinSafe (arrival, population index, input), reached, input) :
      (environment (.index [count] :: .product next (.real .nonneg) ::
        populationTy count next :: context)).Carrier)
    (push_lookup (Safe.var _)
      (images_push (pinned_safe count pin pinSafe)
        (images_push (Safe.var _) (Safe.Images.ofRenaming beneath)))
      _ _ _
      (push_lookup (pinned_safe count pin pinSafe)
        (images_push (Safe.var _) (Safe.Images.ofRenaming beneath)) _ _ _
        (push_lookup (Safe.var _) (Safe.Images.ofRenaming beneath) _ _ _
          (fun boundVar => ofRenaming_lookup beneath _ boundVar) (Safe.Values.var_apply _ _ _))
        (pinned_meaning count pin pinSafe input arrival population index reached))
      (Safe.Values.var_apply _ _ _))).trans
    (overwrite_at count input reached _ index)

/-- The lane program's context read beneath the mark, the population and the
new value. -/
def laneRead :
    Renaming (populationTy count current :: context)
      (.index [count] :: populationTy count current :: next :: context) :=
  Renaming.extend (fun boundVar => .tail (.tail (.tail boundVar))) (.tail .head)

/-- The move with the mark and the population as two variables. -/
def unpacked :
    Code (.index [count] :: populationTy count current :: next :: context) .prob
      (markedTy count next) :=
  let draw := (laneProgram count lane).rename (laneRead count)
  ch% mark ⊢ do
    let proposed ← draw
    return (written count pin, mark)

include laneSafe pinSafe in
theorem unpacked_safe : Safe (unpacked count lane pin) Measure.Set.univ :=
  Safe.bind (Safe.rename (laneProgram count lane) (laneRead count)
      (Bind.laneProgram_safe count laneSafe))
    (Safe.ret (Safe.pair (written_safe count pin pinSafe) (Safe.var _)))

theorem unpacked_meaning (input : (environment context).Carrier) (arrival : (space next).Carrier)
    (population : (space (populationTy count current)).Carrier) (index : Fin count) :
    meaning (unpacked count lane pin)
        (unpacked_safe count lane laneSafe pin pinSafe)
        ((((index, ()) : Shape.Index [count]), population, arrival, input) :
          (environment (.index [count] :: populationTy count current :: next :: context)).Carrier) =
      Probability.map
        (placed count index (meaning pin pinSafe (arrival, population (index, ()), input)))
        (meaning (laneProgram count lane) (Bind.laneProgram_safe count laneSafe)
          (population, input)) := by
  erw [bind_apply_everywhere _ _ _
      (Safe.rename (laneProgram count lane) (laneRead count)
        (Bind.laneProgram_safe count laneSafe))
      (Safe.ret (Safe.pair (written_safe count pin pinSafe) (Safe.var _))),
    Laws.sequence_apply]
  have run := rename_at (laneProgram count lane) (Bind.laneProgram_safe count laneSafe)
    (laneRead (next := next) count)
    (Safe.rename (laneProgram count lane) (laneRead count) (Bind.laneProgram_safe count laneSafe))
    ((((index, ()) : Shape.Index [count]), population, arrival, input) :
      (environment (.index [count] :: populationTy count current :: next :: context)).Carrier)
    (population, input) (fun boundVar => by cases boundVar <;> rfl)
  change Probability.bind
    (meaning ((laneProgram count lane).rename (laneRead count)) _ _) _ = _
  rw [run]
  apply congrArg (Probability.bind _)
  apply Hom.ext
  intro reached
  change meaning (.ret (.pair (written count pin) (.var (.tail .head)))) _
      (reached, ((index, ()) : Shape.Index [count]), population, arrival, input) =
    Probability.pure (space (markedTy count next))
      (placed count index (meaning pin pinSafe (arrival, population (index, ()), input)) reached)
  rw [Safe.Rules.ret_everywhere_of _ _
    (Safe.pair (written_safe count pin pinSafe) (Safe.var _))]
  apply congrArg (Probability.pure _)
  erw [Safe.Rules.pair_apply _ _ _ (written_safe count pin pinSafe) (Safe.var _),
    written_meaning, Safe.Values.var_apply]
  rfl

/-- The conditional propagation move: a marked population and a new value to
a marked population. -/
def moveProgram : Code (markedTy count current :: next :: context) .prob (markedTy count next) :=
  (unpacked count lane pin).subst pairRead

include laneSafe pinSafe in
theorem move_safe : Safe (moveProgram count lane pin) Measure.Set.univ :=
  Safe.subst (unpacked count lane pin) pairRead (fun boundVar => pairRead_safe boundVar)
    (unpacked_safe count lane laneSafe pin pinSafe)

/-- The move's law: the step, then the pinned entry written over the marked
lane. -/
theorem move_meaning (input : (environment context).Carrier) (arrival : (space next).Carrier)
    (population : (space (populationTy count current)).Carrier) (index : Fin count) :
    meaning (moveProgram count lane pin)
        (move_safe count lane laneSafe pin pinSafe)
        (((population, ((index, ()) : Shape.Index [count])), arrival, input) :
          (environment (markedTy count current :: next :: context)).Carrier) =
      Probability.map
        (placed count index (meaning pin pinSafe (arrival, population (index, ()), input)))
        (meaning (laneProgram count lane) (Bind.laneProgram_safe count laneSafe)
          (population, input)) :=
  (subst_at (unpacked count lane pin)
    (unpacked_safe count lane laneSafe pin pinSafe) pairRead
    (fun boundVar => pairRead_safe boundVar) (move_safe count lane laneSafe pin pinSafe) _ _
    (fun boundVar => pairRead_lookup (context := next :: context)
      (first := populationTy count current) (second := .index [count]) (arrival, input)
      ((population, ((index, ()) : Shape.Index [count])) :
        (space (markedTy count current)).Carrier) boundVar)).trans
    (unpacked_meaning count lane laneSafe pin pinSafe input arrival population index)

/-- The pin as a morphism of the marked lane's entry and the new value, at
one environment. -/
noncomputable def pinAt (input : (environment context).Carrier) :
    Hom (Space.product (space (.product current (.real .nonneg))) (space next))
      (space (.product next (.real .nonneg))) :=
  Hom.comp (meaning pin pinSafe)
    (Space.pair (Space.second _ _)
      (Space.pair (Space.first _ _) (Hom.constant _ (environment context) input)))

/-- The move as a kernel of the new value and the marked population, at one
environment. -/
noncomputable def moveAt (input : (environment context).Carrier) :
    Hom (Space.product (space next) (space (markedTy count current)))
      (SFinite.object (space (markedTy count next))) :=
  Hom.comp
    (Hom.comp (Laws.embed .prob _)
      (meaning (moveProgram count lane pin)
        (move_safe count lane laneSafe pin pinSafe)))
    (Space.pair (Space.second _ _)
      (Space.pair (Space.first _ _) (Hom.constant _ (environment context) input)))

/-- The program is the move of the conditional propagation step. -/
theorem moves (input : (environment context).Carrier) :
    Moves count laneSafe input (pinAt pin pinSafe input)
      (moveAt count lane laneSafe pin pinSafe input) := by
  intro arrival population index
  exact (congrArg (Laws.embed .prob (space (markedTy count next)))
    (move_meaning count lane laneSafe pin pinSafe input arrival
      population index)).trans (SFinite.ofProbability_map _ _)

variable (parent : Val (next :: context) current) (parentSafe : Safe parent Measure.Set.univ)
  (conditional : Code (current :: context) .prob (markedTy count current))
  (conditionalSafe : Safe conditional Measure.Set.univ)

/-- A conditional program's context read at the new value: the new value's
parent in front. -/
def parentRead : Substitution (current :: context) (next :: context) :=
  Substitution.push (Substitution.ofRenaming (Renaming.weaken next)) parent

include parentSafe in
theorem parentRead_safe :
    ∀ {ty : Ty} (boundVar : Var (current :: context) ty),
      Safe (parentRead parent boundVar) Measure.Set.univ :=
  images_push parentSafe (Safe.Images.ofRenaming (Renaming.weaken next))

/-- The lifted conditional program: the conditional program at the new
value's parent, then the move. -/
def liftProgram : Code (next :: context) .prob (markedTy count next) :=
  let draw := conditional.subst (parentRead parent)
  ch% do
    let population ← draw
    moveProgram count lane pin

include laneSafe pinSafe parentSafe conditionalSafe in
theorem lift_safe : Safe (liftProgram count lane pin parent conditional) Measure.Set.univ :=
  Safe.bind
    (Safe.subst conditional (parentRead parent)
      (fun boundVar => parentRead_safe parent parentSafe boundVar) conditionalSafe)
    (move_safe count lane laneSafe pin pinSafe)

/-- The parent of a new value, at one environment. -/
noncomputable def parentAt (input : (environment context).Carrier) :
    Hom (space next) (space current) :=
  Hom.comp (meaning parent parentSafe)
    (Space.pair (Hom.identity _) (Hom.constant _ (environment context) input))

/-- The lifted program's law is the conditional program's law at the parent,
bound to the move. -/
theorem lift_law (input : (environment context).Carrier) :
    sectionLaw (Hom.comp (Laws.embed .prob _)
        (meaning (liftProgram count lane pin parent conditional)
          (lift_safe count lane laneSafe pin pinSafe parent parentSafe conditional
            conditionalSafe))) input =
      SFinite.bindContext
        (Hom.comp
          (sectionLaw (Hom.comp (Laws.embed .prob _) (meaning conditional conditionalSafe)) input)
          (parentAt parent parentSafe input))
        (moveAt count lane laneSafe pin pinSafe input) := by
  apply Hom.ext
  intro arrival
  rw [SFinite.bindContext_apply]
  show Laws.embed .prob (space (markedTy count next))
      (meaning (liftProgram count lane pin parent conditional) _
        ((arrival, input) : (environment (next :: context)).Carrier)) = _
  refine (bind_embed_everywhere _ _
    (lift_safe count lane laneSafe pin pinSafe parent parentSafe conditional conditionalSafe)
    (Safe.subst conditional (parentRead parent)
      (fun boundVar => parentRead_safe parent parentSafe boundVar) conditionalSafe)
    (move_safe count lane laneSafe pin pinSafe) (arrival, input)).trans ?_
  refine SFinite.bind_congr ?_ fun held => rfl
  exact congrArg (Laws.embed .prob (space (markedTy count current)))
    (subst_at conditional conditionalSafe (parentRead parent)
      (fun boundVar => parentRead_safe parent parentSafe boundVar) _
      ((arrival, input) : (environment (next :: context)).Carrier)
      ((meaning parent parentSafe (arrival, input), input) :
        (environment (current :: context)).Carrier)
      (push_lookup parentSafe (Safe.Images.ofRenaming (Renaming.weaken next)) _ _ _
        (fun boundVar => ofRenaming_lookup (Renaming.weaken next) _ boundVar) rfl))

variable [NeZero count]

/-- The propagation step is a conditional step from a target to its
extension, lifted by `liftProgram`'s law. -/
theorem lift_step (input : (environment context).Carrier)
    (target : SFinite.Law (space current))
    (extension : Hom (space current) (SFinite.object (space next)))
    (parented : ∀ point, SFinite.Concentrated (extension point)
      fun arrival => parentAt parent parentSafe input arrival = point)
    (holds : ∀ entry arrival, (pinAt pin pinSafe input (entry, arrival)).1 = arrival)
    (weighs : Weighs laneSafe input extension (pinAt pin pinSafe input)) :
    SFinite.ConditionalStep (Marked.mark count current) (Marked.reference count current)
      (Marked.mark count next) (Marked.reference count next) target
      (SFinite.bind target extension) (step count laneSafe input)
      fun held => SFinite.bindContext (Hom.comp held (parentAt parent parentSafe input))
        (moveAt count lane laneSafe pin pinSafe input) :=
  conditional_step count laneSafe input extension (pinAt pin pinSafe input)
    (moveAt count lane laneSafe pin pinSafe input) target (parentAt parent parentSafe input)
    parented holds weighs (moves count lane laneSafe pin pinSafe input)

end RePPL.Inference.SMC.Population.Pinned.Move
