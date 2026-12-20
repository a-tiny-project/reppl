module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fold.Split
public import RePPL.Ch.Syntax.Binding.Append

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Writes

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Meaning.FirstOrder.Fold (append)
open RePPL.Ch.Meaning.Fold.Collect (Log)
open RePPL.Ch.Meaning.Fold.Split (listLog Collects write write_apply)
open RePPL.Ch.Meaning.Fold.Laws.Fold (append_safe append_apply)

variable {source target : Ctx} {item : Ty}

def Agrees (frame : Renaming source target) (input : (environment target).Carrier)
    (original : (environment source).Carrier) : Prop :=
  ∀ {ty : Ty} (boundVar : Var source ty), lookup (frame boundVar) input = lookup boundVar original

theorem Agrees.lift {frame : Renaming source target} {input : (environment target).Carrier}
    {original : (environment source).Carrier} (agrees : Agrees frame input original) {bound : Ty}
    (value : (space bound).Carrier) :
    Agrees (Renaming.lift (bound := bound) frame) (value, input) (value, original) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => exact agrees boundVar

def Writes {grade : Grade} (frame : Renaming source target) (log : Var target (.list item))
    (code : Code target grade (.list item)) (safe : Safe code Measure.Set.univ) : Prop :=
  ∃ block : Hom (environment source) (SFinite.object (space item)),
    ∀ input original, Agrees frame input original →
      Space.Monad.Laws.embed grade (space (.list item)) (meaning code safe input) =
        SFinite.bind (block original) ((listLog item).writeAt (lookup log input))

structure Skip (source target : Ctx) where
  frame : Renaming source target
  reading : PartialRenaming target source
  sound : ∀ {ty : Ty} (boundVar : Var target ty) (image : Var source ty),
    reading boundVar = some image → frame image = boundVar

def Skip.drop (bound : Ty) {context : Ctx} : Skip context (bound :: context) where
  frame := Renaming.weaken bound
  reading := Syntax.Binding.Append.dropFront [bound]
  sound := fun boundVar image found => Syntax.Binding.Append.inBack_of_dropFront [bound] boundVar image found

def Skip.lift (skip : Skip source target) (bound : Ty) : Skip (bound :: source) (bound :: target) where
  frame := Renaming.lift skip.frame
  reading := PartialRenaming.lift skip.reading
  sound := by
    intro ty boundVar image found
    cases boundVar with
    | head =>
        cases found
        rfl
    | tail boundVar =>
        have mapped : Option.map Var.tail (skip.reading boundVar) = some image := found
        cases read : skip.reading boundVar with
        | none =>
            rw [read] at mapped
            exact nomatch mapped
        | some inner =>
            rw [read] at mapped
            cases mapped
            exact congrArg Var.tail (skip.sound boundVar inner read)

def Skip.log (element : Ty) {context : Ctx} :
    Skip (element :: context) (element :: .list item :: context) :=
  (Skip.drop (.list item)).lift element

def wrote (log : Var target (.list item)) (value : Val target item) : Val target (.list item) :=
  ch% append log [value]

theorem writes_unit {grade : Grade} (skip : Skip source target) (log : Var target (.list item))
    {value : Val target item} {kept : Val source item}
    (reads : PartialRenaming.renameOption value skip.reading = some kept)
    (keptSafe : Safe kept Measure.Set.univ)
    (safe : Safe (Surface.Derived.Fold.unit (grade := grade) (wrote log value)) Measure.Set.univ) :
    Writes skip.frame log (Surface.Derived.Fold.unit (grade := grade) (wrote log value)) safe := by
  have same : kept.rename skip.frame = value :=
    PartialRenaming.rename_of_renameOption value skip.reading skip.frame
      (fun boundVar image => skip.sound boundVar image) reads
  subst same
  have renamed : Safe (kept.rename skip.frame) Measure.Set.univ := Safe.rename _ _ keptSafe
  have wroteSafe : Safe (wrote log (kept.rename skip.frame)) Measure.Set.univ :=
    append_safe (Safe.var _) (Safe.listCons renamed Safe.listNil)
  refine ⟨Hom.comp (SFinite.unit (space item)) (meaning kept keptSafe),
    fun input original agrees => ?_⟩
  rw [Rule.Fold.unit_embed _ safe wroteSafe input]
  refine Eq.trans ?_ (SFinite.pure_bind (meaning kept keptSafe original) _).symm
  show SFinite.pure _ _ =
    SFinite.pure _ (write (lookup log input, meaning kept keptSafe original))
  rw [write_apply]
  refine congrArg (SFinite.pure _) ?_
  refine (append_apply wroteSafe (Safe.var _) (Safe.listCons renamed Safe.listNil) input).trans ?_
  rw [Safe.Values.var_apply, Safe.Rules.listCons_apply _ _ _ renamed Safe.listNil,
    FirstOrder.List.decode_encode, Safe.Rules.listNil_apply, FirstOrder.List.decode_encode,
    rename_at kept keptSafe skip.frame renamed input original fun boundVar => agrees boundVar]
  rfl

theorem writes_bind {left right : Grade} {first : Ty} (skip : Skip source target)
    (log : Var target (.list item)) {drawn : Code target left first} {draw : Code source left first}
    {body : Code (first :: target) right (.list item)}
    (reads : PartialRenaming.renameOption drawn skip.reading = some draw)
    (drawSafe : Safe draw Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (bodyWrites : Writes (skip.lift first).frame (.tail log) body bodySafe)
    (safe : Safe (Phrase.bind drawn body) Measure.Set.univ) :
    Writes skip.frame log (Phrase.bind drawn body) safe := by
  have same : draw.rename skip.frame = drawn :=
    PartialRenaming.rename_of_renameOption drawn skip.reading skip.frame
      (fun boundVar image => skip.sound boundVar image) reads
  subst same
  obtain ⟨block, bodyWrites⟩ := bodyWrites
  have renamed : Safe (draw.rename skip.frame) Measure.Set.univ := Safe.rename _ _ drawSafe
  refine ⟨SFinite.bindContext
      (Hom.comp (Space.Monad.Laws.embed left (space first)) (meaning draw drawSafe))
      (Hom.comp block (Space.swap (environment source) (space first))),
    fun input original agrees => ?_⟩
  rw [bind_embed_everywhere _ _ safe renamed bodySafe input,
    rename_at draw drawSafe skip.frame renamed input original fun boundVar => agrees boundVar,
    SFinite.bindContext_apply, SFinite.bind_assoc]
  refine SFinite.bind_congr rfl fun value => ?_
  exact bodyWrites (value, input) (value, original) (agrees.lift value)

theorem collects_of_writes {context : Ctx} {grade : Grade} {element : Ty}
    (step : Code (element :: .list item :: context) grade (.list item))
    (stepSafe : Safe step Measure.Set.univ)
    (writes : Writes (Skip.log (item := item) element).frame (.tail .head) step stepSafe)
    (input : (environment context).Carrier) : Collects step stepSafe input := by
  obtain ⟨block, writes⟩ := writes
  refine ⟨fun row => block (row, input), fun row => Hom.ext fun log => ?_⟩
  show Space.Monad.Laws.embed grade (space (.list item)) (meaning step stepSafe (row, log, input)) = _
  rw [Log.step_apply]
  exact writes (row, log, input) (row, input) fun boundVar => by cases boundVar <;> rfl

end RePPL.Ch.Meaning.Fold.Writes
