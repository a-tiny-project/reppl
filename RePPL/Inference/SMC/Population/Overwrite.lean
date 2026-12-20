module

public import RePPL.Inference.SMC.Population.Bind
public import Probability.QuasiBorel.SFinite.Sequence.Overwrite

@[expose] public section

set_option autoImplicit false

/-!
# Writing over one lane of a population

`overwriteValue` writes an entry over one lane of a tensor. A lane program's
population keeps its law when a fresh draw of one lane is written over that
lane (`laneProgram_overwrite`): the population is an independent product of
its lanes (`Probability.QuasiBorel.SFinite.sequence_overwrite`).

So the held lane of a conditional step is distributed as any other lane, and a
conditional step may run the step as it is and write the held entry over the
marked lane.
-/

open Probability Probability.QuasiBorel

namespace RePPL.Inference.SMC.Population.Overwrite

open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Meaning Ch.Syntax.Binding
open Ch.Meaning.Space.Types Ch.Meaning.Space.Monad Ch.Meaning.Safe.Meaning
open Forms.Population (populationTy laneProgram)

variable {context : Ctx} {entry : Ty} (count : Nat)

/-- Write an entry over one lane of a tensor. The context is the lane, the
entry, then the tensor. -/
def overwriteValue :
    Val (.index [count] :: entry :: .tensor [count] entry :: context) (.tensor [count] entry) :=
  ch% entries, replacement, index ⊢
    ⟨i ↦ if i == index then replacement else entries[i]⟩

theorem overwrite_safe :
    Safe (overwriteValue (context := context) (entry := entry) count) Measure.Set.univ :=
  Safe.tabulate (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) (Safe.var _)
    (Safe.tensorIndex (Safe.var _) (Safe.var _)))

/-- The overwritten tensor holds the entry at the lane and the tensor's own
entry elsewhere. -/
theorem overwrite_apply (input : (environment context).Carrier)
    (population : (space (.tensor [count] entry)).Carrier) (held : (space entry).Carrier)
    (lane index : Shape.Index [count]) :
    meaning (overwriteValue count) (overwrite_safe count) (lane, held, population, input) index =
      cond (Shape.indexEqual [count] index lane) held (population index) := by
  unfold overwriteValue
  erw [Safe.Values.tabulate_apply _ _
      (Safe.iteOn (Safe.indexEq (Safe.var _) (Safe.var _)) (Safe.var _)
        (Safe.tensorIndex (Safe.var _) (Safe.var _))),
    Safe.Values.ite_apply _ _ _ _ (Safe.indexEq (Safe.var _) (Safe.var _)) (Safe.var _)
      (Safe.tensorIndex (Safe.var _) (Safe.var _)),
    Safe.Rules.indexEq_apply _ _ _ (Safe.var _) (Safe.var _),
    Safe.Rules.tensorIndex_apply _ _ _ (Safe.var _) (Safe.var _)]
  simp only [Safe.Values.var_apply]
  rfl

/-- Writing over a lane, as a morphism of the entry and the tensor. -/
noncomputable def overwriteAt (lane : Shape.Index [count]) :
    Hom (Space.product (space entry) (space (.tensor [count] entry)))
      (space (.tensor [count] entry)) :=
  Hom.comp (meaning (overwriteValue (context := []) (entry := entry) count) (overwrite_safe count))
    (Space.pair (Hom.constant _ (space (.index [count])) lane)
      (Space.pair (Space.first _ _)
        (Space.pair (Space.second _ _) (Hom.constant _ (environment []) ()))))

theorem overwriteAt_apply (lane index : Shape.Index [count]) (held : (space entry).Carrier)
    (population : (space (.tensor [count] entry)).Carrier) :
    overwriteAt count lane (held, population) index =
      cond (Shape.indexEqual [count] index lane) held (population index) :=
  overwrite_apply (context := []) count () population held lane index

/-- The overwrite's meaning in any context is the morphism. -/
theorem overwrite_at (input : (environment context).Carrier)
    (population : (space (.tensor [count] entry)).Carrier) (held : (space entry).Carrier)
    (lane : Shape.Index [count]) :
    meaning (overwriteValue count) (overwrite_safe count) (lane, held, population, input) =
      overwriteAt count lane (held, population) :=
  Hom.ext fun index => (overwrite_apply count input population held lane index).trans
    (overwriteAt_apply count lane index held population).symm

/-- A tuple of lanes as a tensor. -/
noncomputable def assemble (entry : Ty) :
    Hom (Space.pi fun _ : Fin count => space entry) (space (.tensor [count] entry)) :=
  Hom.comp (Space.Tensor.ofEntries [count] entry)
    (Space.Tensor.Laws.readPositions [count] (space entry))

theorem assemble_apply (lanes : (Space.pi fun _ : Fin count => space entry).Carrier)
    (position : Shape.Index [count]) :
    assemble count entry lanes position = lanes position.1 :=
  rfl

/-- Writing over a lane of an assembled tensor assembles the tuple written
over at that lane. -/
theorem overwrite_assemble (index : Fin count) :
    Hom.comp (overwriteAt count ((index, ()) : Shape.Index [count]))
        (Space.productMap (Hom.identity (space entry)) (assemble count entry)) =
      Hom.comp (assemble count entry) (SFinite.overwrite (space entry) count index) := by
  apply Hom.ext
  intro point
  apply Hom.ext
  intro position
  refine (overwriteAt_apply count (index, ()) position point.1
    (assemble count entry point.2)).trans ?_
  rw [assemble_apply]
  show _ = if position.1 = index then point.1 else point.2 position.1
  by_cases here : position.1 = index
  · rw [ite_eq_left here,
      Shape.indexEqual_iff.mpr (show position = (index, ()) from Prod.ext here rfl)]
    rfl
  · rw [ite_eq_right here]
    have apart : Shape.indexEqual [count] position (index, ()) = false :=
      Bool.eq_false_iff.mpr fun same => here (congrArg Prod.fst (Shape.indexEqual_iff.mp same))
    rw [apart]
    rfl

/-- An assembled independent tuple keeps its law when a fresh draw of one
lane is written over that lane. -/
theorem assemble_overwrite {parameter : Space SFinite.realSource}
    (family : Fin count → Hom parameter (Probability.object (space entry)))
    (point : parameter.Carrier) (index : Fin count) :
    SFinite.map (overwriteAt count ((index, ()) : Shape.Index [count]))
        (SFinite.product (space entry) (space (.tensor [count] entry))
          (SFinite.ofProbability (family index point),
            SFinite.ofProbability (Probability.map (assemble count entry)
              (Probability.sequence count family point)))) =
      SFinite.ofProbability (Probability.map (assemble count entry)
        (Probability.sequence count family point)) := by
  have natural := SFinite.product_natural (Hom.identity (space entry)) (assemble count entry)
    (SFinite.ofProbability (family index point))
    (SFinite.ofProbability (Probability.sequence count family point))
  rw [SFinite.map_id_apply] at natural
  rw [SFinite.ofProbability_map, ← natural, SFinite.map_comp_apply, overwrite_assemble]
  refine (SFinite.map_comp_apply (assemble count entry) _ _).symm.trans
    (congrArg (SFinite.map (assemble count entry)) ?_)
  rw [Probability.ofProbability_sequence]
  exact SFinite.sequence_overwrite count
    (fun lane => Hom.comp (SFinite.ofProbabilityHom _) (family lane))
    point index (SFinite.ofProbability_probability _)

variable {current next : Ty}
  {lane : Code (.product current (.real .nonneg) :: context) .prob (.product next (.real .nonneg))}
  (laneSafe : Safe lane Measure.Set.univ)

/-- The lane program's law at a population, lane by lane. -/
noncomputable def laneFamily (index : Fin count) :
    Hom (environment (populationTy count current :: context))
      (Probability.object (space (.product next (.real .nonneg)))) :=
  Hom.comp (meaning lane laneSafe)
    (Space.pair
      (Hom.comp (Space.evaluate _ _)
        (Space.pair (Space.first _ _) (Hom.constant _ (atomic (.index [count])) (index, ()))))
      (Space.second _ _))

/-- A lane program's population is the assembled independent tuple of its
lanes' laws. -/
theorem laneProgram_sequence (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) :
    meaning (laneProgram count lane) (Bind.laneProgram_safe count laneSafe) (draws, input) =
      Probability.map (assemble count (.product next (.real .nonneg)))
        (Probability.sequence count (laneFamily count laneSafe) (draws, input)) := by
  let renamedSafe := Safe.rename lane
    (Renaming.lift (Renaming.weaken (populationTy count current))) laneSafe
  unfold laneProgram
  erw [Safe.Values.vmap_apply _ _ _ (Safe.var _) renamedSafe, Space.Tensor.Laws.product_flat]
  change Probability.map _ (Probability.map _ _) = _
  rw [← Hom.comp_apply, ← Probability.map_comp]
  refine congrArg (Probability.map (assemble count (.product next (.real .nonneg)))) ?_
  refine Probability.sequence_congr_at count _ _ fun index => ?_
  change meaning (lane.rename _) renamedSafe
    ((meaning (.var (.head : Var (populationTy count current :: context)
      (populationTy count current))) (Safe.var _) (draws, input)) (index, ()), draws, input) = _
  rw [Safe.Values.var_apply]
  exact rename_at lane laneSafe _ renamedSafe _ _ (fun boundVar => by
    cases boundVar <;> rfl)

/-- A lane program's population keeps its law when a fresh draw of one lane is
written over that lane. -/
theorem laneProgram_overwrite (input : (environment context).Carrier)
    (draws : (space (populationTy count current)).Carrier) (index : Fin count) :
    SFinite.map (overwriteAt count ((index, ()) : Shape.Index [count]))
        (SFinite.product (space (.product next (.real .nonneg))) (space (populationTy count next))
          (SFinite.ofProbability (meaning lane laneSafe (draws (index, ()), input)),
            SFinite.ofProbability (meaning (laneProgram count lane)
              (Bind.laneProgram_safe count laneSafe) (draws, input)))) =
      SFinite.ofProbability (meaning (laneProgram count lane)
        (Bind.laneProgram_safe count laneSafe) (draws, input)) := by
  rw [laneProgram_sequence]
  exact assemble_overwrite count (laneFamily count laneSafe) (draws, input) index

end RePPL.Inference.SMC.Population.Overwrite
