import RePPL.Ch.HigherOrder.Traversal
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- Contravariant context action of typed source renaming. -/
noncomputable def renameEnvironment {source target : Ctx} (contextMap : Renaming source target) :
    QuasiBorel.Hom (environment target) (environment source) :=
  assemble (fun boundVar => lookup (contextMap boundVar))

/-- Lifting a renaming under a binder keeps pointwise agreement at any new head. -/
@[trust_claim] theorem renamed_agreement {source target : Ctx} {bound : Ty} (contextMap : Renaming source target)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      lookup (contextMap boundVar) input = lookup boundVar original)
    (argument : (space bound).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (bound :: source) ty),
      lookup (contextMap.lift boundVar) (argument, input) = lookup boundVar (argument, original) :=
          by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact agreement boundVar

/-- Renaming puts a variable for each variable. -/
@[trust_claim] def Kit.renaming : Kit where
  Admits value := ∃ boundVar, value = .var boundVar
  var boundVar := ⟨boundVar, rfl⟩
  weaken := by
    rintro context ty bound value ⟨boundVar, rfl⟩
    exact ⟨.tail boundVar, rfl⟩
  interpretable := by
    rintro context ty value ⟨boundVar, rfl⟩
    exact trivial
  interpret_weaken := by
    rintro context ty bound value ⟨boundVar, rfl⟩ argument input
    rfl

/-- A renaming's substitution has only variables as images. -/
@[trust_claim] theorem Kit.Images.ofRenaming {source target : Ctx}
    (contextMap : Renaming source target) :
    Kit.renaming.Images (RePPL.Ch.Substitution.ofRenaming contextMap) :=
  fun boundVar => ⟨contextMap boundVar, rfl⟩

/-- Pointwise renaming compatibility allows arbitrary higher-order environments.
Both conditions are premises, so the law needs no transfer between them. -/
@[trust_claim] theorem interpret_rename_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (interpretable : Interpretable phrase) {target : Ctx}
    (contextMap : Renaming source target) (renamed : Interpretable (phrase.rename contextMap))
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      lookup (contextMap boundVar) input = lookup boundVar original) :
    interpret (phrase.rename contextMap) renamed input = interpret phrase interpretable original := by
  revert renamed
  rw [← Phrase.subst_ofRenaming]
  exact fun renamed => interpret_traverse_at phrase interpretable _
    (Kit.Images.ofRenaming contextMap) renamed input original agreement

/-- A recursion's least law commutes with renaming: the bodies' readings agree
at related environments, and the held laws agree everywhere. -/
@[trust_claim] theorem Recur.least_rename {source target : Ctx} {grade : Grade} {ty : Ty}
    (body : Phrase (.thunk grade ty :: source) (.code grade ty))
    (reads : Recur.Reads Kit.renaming body)
    (contextMap : Renaming source target) (reading : (Recur.bodyReading body).Dom)
    (renamedReading : (Recur.bodyReading (body.rename contextMap.lift)).Dom)
    (holds : Recur.Holds grade ty source) (renamedHolds : Recur.Holds grade ty target)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {value : Ty} (boundVar : Var source value),
      lookup (contextMap boundVar) input = lookup boundVar original) :
    Recur.least ((Recur.bodyReading (body.rename contextMap.lift)).get renamedReading)
        renamedHolds input =
      Recur.least ((Recur.bodyReading body).get reading) holds original := by
  revert renamedReading
  rw [← Phrase.subst_ofRenaming, ← RePPL.Ch.Substitution.lift_ofRenaming]
  exact fun renamedReading => Recur.least_traverse body reads _
    (Kit.Images.ofRenaming contextMap) reading renamedReading holds renamedHolds input original
    agreement

/-- A phrase's condition transfers to its renaming. -/
@[trust_claim] theorem Interpretable.rename {source : Ctx} {judgment : Judgment}
    {phrase : Phrase source judgment} (interpretable : Interpretable phrase) {target : Ctx}
    (contextMap : Renaming source target) :
    Interpretable (phrase.rename contextMap) := by
  rw [← Phrase.subst_ofRenaming]
  exact interpretable.traverse _ (Kit.Images.ofRenaming contextMap)

/-- Source renaming denotes composition with its environment morphism. -/
@[trust_claim] theorem interpret_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (interpretable : Interpretable phrase)
    (contextMap : Renaming source target) :
    interpret (phrase.rename contextMap) (interpretable.rename contextMap) =
      QuasiBorel.Hom.comp (interpret phrase interpretable) (renameEnvironment contextMap) := by
  apply QuasiBorel.Hom.ext
  intro input
  apply interpret_rename_at
  intro ty boundVar
  exact (lookup_assemble (fun boundVar => lookup (contextMap boundVar)) boundVar input).symm

/-- Readiness of a code phrase transfers to its renaming: the renamed law at a
point is the phrase's law at the renamed environment, whichever evidence
interprets the renaming. -/
@[trust_claim] theorem normalize_ready_rename {source target : Ctx} {result : Ty}
    {phrase : Phrase source (.code .sfin result)} {interpretable : Interpretable phrase}
    (ready : ∀ point, Measure.Measure.IsNormalizable (interpret phrase interpretable point).val)
    (contextMap : Renaming source target) (renamed : Interpretable (phrase.rename contextMap))
    (point : (environment target).Carrier) :
    Measure.Measure.IsNormalizable (interpret (phrase.rename contextMap) renamed point).val := by
  rw [show renamed = interpretable.rename contextMap from rfl,
    interpret_rename phrase interpretable contextMap, QuasiBorel.Hom.comp_apply]
  exact ready _

/-- Readiness of a code phrase transfers to its weakening under one more binder. -/
@[trust_claim] theorem normalize_ready_weaken {context : Ctx} {bound result : Ty}
    {phrase : Phrase context (.code .sfin result)} {interpretable : Interpretable phrase}
    (ready : ∀ point, Measure.Measure.IsNormalizable (interpret phrase interpretable point).val)
    (weakened : Interpretable (phrase.weaken bound))
    (point : (environment (bound :: context)).Carrier) :
    Measure.Measure.IsNormalizable (interpret (phrase.weaken bound) weakened point).val :=
  normalize_ready_rename ready (Renaming.weaken bound) weakened point

/-- Pointwise renaming compatibility at pure values and argument tuples. -/
@[trust_claim] theorem meaning_rename_at {source : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (supported : Supported phrase) [NotCode judgment]
    {target : Ctx} (contextMap : Renaming source target)
    (input : (environment target).Carrier) (original : (environment source).Carrier)
    (agreement : ∀ {ty : Ty} (boundVar : Var source ty),
      lookup (contextMap boundVar) input = lookup boundVar original) :
    meaning (phrase.rename contextMap) (supported.rename contextMap) input =
      meaning phrase supported original :=
  interpret_rename_at phrase _ contextMap _ input original agreement

/-- Source renaming of a pure value denotes composition with its environment
morphism. -/
@[trust_claim] theorem meaning_rename {source target : Ctx} {judgment : Judgment}
    (phrase : Phrase source judgment) (supported : Supported phrase) [NotCode judgment]
    (contextMap : Renaming source target) :
    meaning (phrase.rename contextMap) (supported.rename contextMap) =
      QuasiBorel.Hom.comp (meaning phrase supported) (renameEnvironment contextMap) :=
  interpret_rename phrase (Interpretable.of_pure supported) contextMap

end RePPL.Ch.HigherOrder
