module

public import RePPL.Ch.Defun.Records
public import RePPL.Ch.Syntax.Walk.PhraseEq
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Defun.Frame

structure SourceSite where
  value : Nat
  deriving DecidableEq, Repr

structure ApplicationSite where
  value : Nat
  deriving DecidableEq, Repr

structure BlockId where
  value : Nat
  deriving DecidableEq, Repr

structure SiteDesc (outer : Syntax.Core.Ctx) where
  key : Records.Key
  captures : Syntax.Core.Ctx
  body : Syntax.Core.Phrase ((key.parameters ++ captures) ++ outer) key.body
  sourceSite : SourceSite

structure BlockDesc (outer : Syntax.Core.Ctx) where
  locals : Syntax.Core.Ctx
  judgment : Syntax.Core.Judgment
  body : Syntax.Core.Phrase (locals ++ outer) judgment
  sourceSite : Option SourceSite

structure CutDesc where
  callerBlock : BlockId
  applicationSite : ApplicationSite
  calleeKey : Records.Key
  resumeBlock : BlockId
  savedLocals : Syntax.Core.Ctx

structure EntryDesc (outer : Syntax.Core.Ctx) (judgment : Syntax.Core.Judgment) where
  source : Syntax.Core.Phrase outer judgment
  wrapperBlock : BlockId

structure CodePlan (outer : Syntax.Core.Ctx) (judgment : Syntax.Core.Judgment) where
  sites : Array (SiteDesc outer)
  blocks : Array (BlockDesc outer)
  cuts : Array CutDesc
  entry : EntryDesc outer judgment

abbrev BlockSyntax (outer : Syntax.Core.Ctx) :=
  (locals : Syntax.Core.Ctx) × (judgment : Syntax.Core.Judgment) × Syntax.Core.Phrase (locals ++ outer) judgment

def BlockDesc.syntax {outer : Syntax.Core.Ctx} (block : BlockDesc outer) : BlockSyntax outer :=
  ⟨block.locals, block.judgment, block.body⟩

def resultTy : Records.Key → Syntax.Type.Ty
  | .arrow _ result => result
  | .thunk _ result => result

def CutDesc.ValidAt {outer : Syntax.Core.Ctx} (cut : CutDesc) :
    Option (BlockDesc outer) → Option (BlockDesc outer) → Prop
  | some caller, some resume =>
      caller.locals = cut.savedLocals ∧
        resume.locals = resultTy cut.calleeKey :: cut.savedLocals ∧
        resume.judgment = caller.judgment
  | _, _ => False

def CutDesc.decideValidAt {outer : Syntax.Core.Ctx} (cut : CutDesc) :
    (caller resume : Option (BlockDesc outer)) → Decidable (cut.ValidAt caller resume)
  | some caller, some resume =>
      inferInstanceAs (Decidable
          (caller.locals = cut.savedLocals ∧
            resume.locals = resultTy cut.calleeKey :: cut.savedLocals ∧
            resume.judgment = caller.judgment))
  | none, _ => isFalse id
  | some _, none => isFalse id

def CutDesc.Valid {outer : Syntax.Core.Ctx} (blocks : Array (BlockDesc outer)) (cut : CutDesc) :
    Prop :=
  cut.ValidAt blocks[cut.callerBlock.value]? blocks[cut.resumeBlock.value]?

instance {outer : Syntax.Core.Ctx} (blocks : Array (BlockDesc outer)) (cut : CutDesc) :
    Decidable (cut.Valid blocks) :=
  cut.decideValidAt blocks[cut.callerBlock.value]? blocks[cut.resumeBlock.value]?

def EntryDesc.ValidAt {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (entry : EntryDesc outer judgment) : Option (BlockDesc outer) → Prop
  | some block => block.syntax = ⟨[], judgment, entry.source⟩
  | none => False

def EntryDesc.decideValidAt {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (entry : EntryDesc outer judgment) :
    (block : Option (BlockDesc outer)) → Decidable (entry.ValidAt block)
  | some block =>
      inferInstanceAs (Decidable
          (block.syntax = ⟨[], judgment, entry.source⟩))
  | none => isFalse id

def EntryDesc.Valid {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (blocks : Array (BlockDesc outer)) (entry : EntryDesc outer judgment) : Prop :=
  entry.ValidAt blocks[entry.wrapperBlock.value]?

instance {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (blocks : Array (BlockDesc outer)) (entry : EntryDesc outer judgment) :
    Decidable (entry.Valid blocks) :=
  entry.decideValidAt blocks[entry.wrapperBlock.value]?

structure CodePlan.IndexValid {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (plan : CodePlan outer judgment) : Prop where
  entry : plan.entry.Valid plan.blocks
  sites : (plan.sites.toList.map SiteDesc.sourceSite).Nodup
  applications : (plan.cuts.toList.map CutDesc.applicationSite).Nodup
  cuts : ∀ cut ∈ plan.cuts.toList, cut.Valid plan.blocks ∧
    ∃ site ∈ plan.sites.toList, site.key = cut.calleeKey

instance {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (plan : CodePlan outer judgment) : Decidable plan.IndexValid :=
  decidable_of_iff (plan.entry.Valid plan.blocks ∧
      (plan.sites.toList.map SiteDesc.sourceSite).Nodup ∧
      (plan.cuts.toList.map CutDesc.applicationSite).Nodup ∧
      ∀ cut ∈ plan.cuts.toList, cut.Valid plan.blocks ∧
        ∃ site ∈ plan.sites.toList, site.key = cut.calleeKey)
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.entry, h.sites, h.applications, h.cuts⟩⟩

inductive Refusal where
  | entry
  | duplicateSourceSite
  | duplicateApplication
  | cut (index : Nat)
  deriving DecidableEq, Repr

def CodePlan.refusal {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (plan : CodePlan outer judgment) : Option Refusal :=
  if ¬plan.entry.Valid plan.blocks then some .entry
  else if ¬(plan.sites.toList.map SiteDesc.sourceSite).Nodup then some .duplicateSourceSite
  else if ¬(plan.cuts.toList.map CutDesc.applicationSite).Nodup then some .duplicateApplication
  else
    (plan.cuts.toList.findIdx? fun cut =>
        !decide (cut.Valid plan.blocks ∧
          ∃ site ∈ plan.sites.toList, site.key = cut.calleeKey)).map .cut

structure IndexedPlan (outer : Syntax.Core.Ctx) (judgment : Syntax.Core.Judgment) where
  plan : CodePlan outer judgment
  valid : plan.IndexValid

def CodePlan.check {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (plan : CodePlan outer judgment) : Option (IndexedPlan outer judgment) :=
  if valid : plan.IndexValid then some ⟨plan, valid⟩ else none

structure SiteSelection {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (plan : CodePlan outer judgment) (key : Records.Key) where
  index : Fin plan.sites.size
  key_eq : plan.sites[index].key = key

structure CutSelection {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (checked : IndexedPlan outer judgment) where
  index : Fin checked.plan.cuts.size

theorem CutSelection.valid {outer : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    {checked : IndexedPlan outer judgment} (selected : CutSelection checked) :
    checked.plan.cuts[selected.index].Valid checked.plan.blocks :=
  (checked.valid.cuts _ (by simp)).1

end RePPL.Ch.Defun.Frame

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
