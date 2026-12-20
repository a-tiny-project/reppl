module
public import RePPL.Ch.Syntax.Binding.Call

public import RePPL.Api
public import RePPL.Inference.Marginal.Drawn
public import RePPL.Ch.Syntax.Binding.Append
public import RePPL.Inference.Marginal.Family
public import RePPL.Ch.Meaning.Space.Suffix

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Square RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append RePPL.Ch.Meaning.Space.Append

variable {Γ Γ₀ Δ Δ₀ L : Ctx} {A B V : Ty} {g h : Grade}

export RePPL.Ch.Syntax.Binding.Append
  (inBack underFront dropFront dropBack underFrontPartial inBack_of_dropFront)

def strip : {Δ₀ Δ : Ctx} → Suffix Δ₀ Δ → PartialRenaming Δ Δ₀
  | _, _, .refl, _, boundVar => some boundVar
  | _, _, .cons _, _, .head => none
  | _, _, .cons ending, _, .tail boundVar => strip ending boundVar

def suffixTail : {Γ Δ : Ctx} → Suffix (A :: Γ) Δ → Suffix Γ Δ
  | _, _, .refl => .cons .refl
  | _, _, .cons ending => .cons (suffixTail ending)

def suffixStrip : {Γ Δ₀ Δ : Ctx} → Suffix Γ Δ → Suffix Δ₀ Δ → Option (Suffix Γ Δ₀)
  | _, _, _, ending, .refl => some ending
  | _, _, _, .refl, .cons _ => none
  | _, _, _, .cons ending, .cons base => suffixStrip ending base

def dropHead {Γ : Ctx} : PartialRenaming (V :: Γ) Γ
  | _, .head => none
  | _, .tail boundVar => some boundVar

def insertSecond (W : Ty) {Γ : Ctx} : Renaming (V :: Γ) (V :: W :: Γ)
  | _, .head => .head
  | _, .tail boundVar => .tail (.tail boundVar)

def two {S T : Ty} (first : Val Δ S) (second : Val Δ T) : Substitution [S, T] Δ :=
  (Assignment.cons first (.cons second .nil)).substitution

structure Cell (Δ L : Ctx) (value : Ty) where
  stat : Ty
  family : DrawFamily stat value
  param : Ty
  place : Val Δ param
  statistic : Val (param :: L) stat

def Cell.root {stat : Ty} (F : DrawFamily stat V) (place : Val Δ stat) : Cell Δ L V :=
  ⟨stat, F, stat, place, .var .head⟩

def Cell.images (cell : Cell Δ L V) : Substitution (cell.param :: L) (L ++ Δ) := fun
  | .head => cell.place.rename (inBack L)
  | .tail boundVar => .var (inFront boundVar)

def Cell.weaken (B : Ty) (cell : Cell Δ L V) : Cell (B :: Δ) L V :=
  { cell with place := cell.place.weaken B }

inductive Cells (Δ : Ctx) : Ctx → Type
  | nil : Cells Δ []
  | cons {V : Ty} {L : Ctx} : Cell Δ L V → Cells Δ L → Cells Δ (V :: L)

inductive Reads (Δ L : Ctx) : Ctx → Type
  | nil : Reads Δ L []
  | cons {A : Ty} {Γ : Ctx} (value : Val (L ++ Δ) A) : Reads Δ L Γ → Reads Δ L (A :: Γ)
  | same {Γ : Ctx} : Suffix Γ Δ → Reads Δ L Γ

structure Frame (Δ Γ : Ctx) where
  latents : Ctx
  cells : Cells Δ latents
  reads : Reads Δ latents Γ

namespace Cells

def weaken (B : Ty) : {L : Ctx} → Cells Δ L → Cells (B :: Δ) L
  | _, .nil => .nil
  | _, .cons cell rest => .cons (cell.weaken B) (weaken B rest)

def before : (L : Ctx) → Var L V → Ctx
  | _ :: L, .head => L
  | _ :: L, .tail index => before L index

def get : {L : Ctx} → Cells Δ L → (index : Var L V) → Cell Δ (before L index) V
  | _, .cons cell _, .head => cell
  | _, .cons _ rest, .tail index => rest.get index

def rebase : {L : Ctx} → (cells : Cells Δ L) → (index : Var L V) →
    Cells ((cells.get index).param :: Δ) L
  | _, .cons cell rest, .head =>
      .cons ⟨cell.stat, cell.family, cell.param, .var .head, cell.statistic⟩ (rest.weaken cell.param)
  | _, .cons cell rest, .tail index => .cons (cell.weaken _) (rest.rebase index)

def packTy : {L : Ctx} → Cells Δ L → Ty → Ty
  | _, .nil, T => T
  | _, .cons cell rest, T => .product cell.param (rest.packTy T)

def pack : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} → Val Δ T → Val Δ (cells.packTy T)
  | _, .nil, _, last => last
  | _, .cons cell rest, _, last => .pair cell.place (rest.pack last)

def unpack {Δ' : Ctx} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} → Val Δ' (cells.packTy T) → Cells Δ' L
  | _, .nil, _, _ => .nil
  | _, .cons cell rest, _, packed =>
      .cons ⟨cell.stat, cell.family, cell.param, .projectFirst packed, cell.statistic⟩
        (rest.unpack (.projectSecond packed))

def last {Δ' : Ctx} : {L : Ctx} → (cells : Cells Δ L) → {T : Ty} → Val Δ' (cells.packTy T) → Val Δ' T
  | _, .nil, _, packed => packed
  | _, .cons _ rest, _, packed => rest.last (.projectSecond packed)

end Cells

namespace Reads

def subst : {Γ : Ctx} → Reads Δ L Γ → Substitution Γ (L ++ Δ)
  | _, .nil => fun boundVar => nomatch boundVar
  | _, .cons value rest => fun
      | .head => value
      | .tail boundVar => rest.subst boundVar
  | _, .same ending => fun boundVar => .var (inBack L (ending.var boundVar))

def rename {Δ' L' : Ctx} (map : Renaming (L ++ Δ) (L' ++ Δ'))
    (ending : {Γ : Ctx} → Suffix Γ Δ → Suffix Γ Δ') : {Γ : Ctx} → Reads Δ L Γ → Reads Δ' L' Γ
  | _, .nil => .nil
  | _, .cons value rest => .cons (value.rename map) (rename map ending rest)
  | _, .same suffix => .same (ending suffix)

def weaken (B : Ty) (reads : Reads Δ L Γ) : Reads (B :: Δ) L Γ :=
  reads.rename (underFront (Renaming.weaken B) L) .cons

def grow (V : Ty) (reads : Reads Δ L Γ) : Reads Δ (V :: L) Γ :=
  reads.rename (Renaming.weaken V) id

def insert (W : Ty) (reads : Reads Δ (V :: L) Γ) : Reads Δ (V :: W :: L) Γ :=
  reads.rename (Δ' := Δ) (L' := V :: W :: L) (insertSecond W) id

def head : Reads Δ L (A :: Γ) → Val (L ++ Δ) A
  | .cons value _ => value
  | .same ending => .var (inBack L (ending.var .head))

def tail : Reads Δ L (A :: Γ) → Reads Δ L Γ
  | .cons _ rest => rest
  | .same ending => .same (suffixTail ending)

def drop : {Γ : Ctx} → Reads Δ L Γ → Suffix Γ₀ Γ → Reads Δ L Γ₀
  | _, reads, .refl => reads
  | _, reads, .cons ending => drop reads.tail ending

def shed : {Γ : Ctx} → Reads Δ (V :: L) Γ → Option (Reads Δ L Γ)
  | _, .nil => some .nil
  | _, .cons value rest =>
      (PartialRenaming.renameOption value dropHead).bind fun value' =>
        (shed rest).map fun rest' => .cons value' rest'
  | _, .same ending => some (.same ending)

def rebase (D : Ty) (base : Suffix Δ₀ Δ) : {Γ : Ctx} → Reads Δ L Γ → Option (Reads (D :: Δ₀) L Γ)
  | _, .nil => some .nil
  | _, .cons value rest =>
      (PartialRenaming.renameOption value (underFrontPartial (strip base) L)).bind fun value' =>
        (rebase D base rest).map fun rest' =>
          .cons (value'.rename (underFront (Renaming.weaken D) L)) rest'
  | _, .same ending => (suffixStrip ending base).map fun ending' => .same (.cons ending')

end Reads

namespace Frame

def same (Γ : Ctx) : Frame Γ Γ := ⟨[], .nil, .same .refl⟩

def translate (b : Frame Δ Γ) {judgment : Judgment} (phrase : Phrase Γ judgment) :
    Option (Phrase Δ judgment) :=
  PartialRenaming.renameOption (phrase.subst b.reads.subst) (dropFront b.latents)

def pass (b : Frame Δ Γ) (A : Ty) : Frame (A :: Δ) (A :: Γ) :=
  ⟨b.latents, b.cells.weaken A, .cons (.var (inBack b.latents .head)) (b.reads.weaken A)⟩

def defer {stat param : Ty} (b : Frame Δ Γ) (D : DrawFamily stat A)
    (statistic : Val (param :: b.latents) stat) : Frame (param :: Δ) (A :: Γ) :=
  ⟨A :: b.latents, .cons ⟨stat, D, param, .var .head, statistic⟩ (b.cells.weaken param),
    .cons (.var .head) ((b.reads.weaken param).grow A)⟩

def alias (b : Frame Δ Γ) (value : Val Γ A) : Frame (.unit :: Δ) (A :: Γ) :=
  ⟨b.latents, b.cells.weaken .unit,
    .cons ((value.subst b.reads.subst).rename (underFront (Renaming.weaken .unit) b.latents))
      (b.reads.weaken .unit)⟩

def absorb (b : Frame Δ Γ) (index : Var b.latents V) :
    Frame ((b.cells.get index).param :: Δ) (.unit :: Γ) :=
  ⟨b.latents, b.cells.rebase index, .cons .unit (b.reads.weaken _)⟩

def gc : {L : Ctx} → Cells Δ L → Reads Δ L Γ → Frame Δ Γ
  | _, .nil, reads => ⟨[], .nil, reads⟩
  | _, .cons cell rest, reads =>
      match reads.shed with
      | some reads' => gc rest reads'
      | none => ⟨_, .cons cell rest, reads⟩

structure Reified (Δ Δ₀ Γ : Ctx) where
  result : Ty
  pack : Val Δ result
  after : Frame (result :: Δ₀) Γ

def reify (b : Frame Δ (A :: Γ)) (sourceBase : Suffix Γ₀ Γ) (residualBase : Suffix Δ₀ Δ) :
    Option (Reified Δ Δ₀ (A :: Γ₀)) :=
  let kept : Frame Δ (A :: Γ₀) := gc b.cells (.cons b.reads.head (b.reads.tail.drop sourceBase))
  match kept.reads.rebase (kept.cells.packTy .unit) residualBase with
  | some reads =>
      some ⟨kept.cells.packTy .unit, kept.cells.pack .unit,
        ⟨kept.latents, kept.cells.unpack (.var .head), reads⟩⟩
  | none =>
      match PartialRenaming.renameOption kept.reads.head (dropFront kept.latents),
        kept.reads.tail.rebase (kept.cells.packTy A) residualBase with
      | some value, some rest =>
          some ⟨kept.cells.packTy A, kept.cells.pack value,
            ⟨kept.latents, kept.cells.unpack (.var .head),
              .cons ((kept.cells.last (.var .head)).rename (inBack kept.latents)) rest⟩⟩
      | _, _ => none

def drawAll : {L : Ctx} → Cells Δ L → Code (L ++ Δ) .prob A → Code Δ .prob A
  | _, .nil, rest => rest
  | _, .cons (L := L') cell cells, rest =>
      drawAll cells
        (Code.bind (cell.family.draw.subst fun | .head => cell.statistic.subst cell.images) rest)

def readback (b : Frame Δ (A :: Γ)) : Code Δ .prob A :=
  drawAll b.cells (Code.ret b.reads.head)

end Frame

def Cells.Defined : {L : Ctx} → Cells Δ L → Prop
  | _, .nil => True
  | _, .cons cell rest =>
      Ch.Meaning.Safe cell.place Measure.Set.univ ∧
        Ch.Meaning.Safe cell.statistic Measure.Set.univ ∧ rest.Defined

def Reads.Defined : {Γ : Ctx} → Reads Δ L Γ → Prop
  | _, .nil => True
  | _, .cons value rest => Ch.Meaning.Safe value Measure.Set.univ ∧ rest.Defined
  | _, .same _ => True

structure Frame.Defined (b : Frame Δ Γ) : Prop where
  cells : b.cells.Defined
  reads : b.reads.Defined

noncomputable def Cell.kernel (cell : Cell Δ L V) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ) :
    Hom (Space.product (environment Δ) (environment L)) (SFinite.object (space V)) :=
  Hom.comp (law cell.family.draw cell.family.drawSafe)
    (Space.pair
      (Hom.comp (Safe.Meaning.meaning cell.statistic statisticSafe)
        (Space.productMap (Safe.Meaning.meaning cell.place placeSafe) (Hom.identity _)))
      (Hom.constant _ (environment []) ()))

theorem Cell.kernel_apply (cell : Cell Δ L V) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ) (residual : (environment Δ).Carrier)
    (latent : (environment L).Carrier) :
    cell.kernel placeSafe statisticSafe (residual, latent) =
      law cell.family.draw cell.family.drawSafe
        (Safe.Meaning.meaning cell.statistic statisticSafe
          (Safe.Meaning.meaning cell.place placeSafe residual, latent), ()) := rfl

theorem Cell.kernel_root {stat : Ty} (F : DrawFamily stat V) (place : Val Δ stat)
    (placeSafe : Safe place Measure.Set.univ)
    (statisticSafe : Safe (Cell.root (L := L) F place).statistic Measure.Set.univ)
    (residual : (environment Δ).Carrier) (latent : (environment L).Carrier) :
    (Cell.root F place : Cell Δ L V).kernel placeSafe statisticSafe (residual, latent) =
      F.drawLaw (Safe.Meaning.meaning place placeSafe residual) :=
  congrArg (fun point => law F.draw F.drawSafe (point, ())) (Safe.Values.var_apply _ _ _)

noncomputable def Cells.law : {L : Ctx} → (cells : Cells Δ L) → cells.Defined →
    Hom (environment Δ) (SFinite.object (environment L))
  | _, .nil, _ => Hom.comp (SFinite.unit _) (Hom.constant _ (environment []) ())
  | _, .cons cell rest, safe =>
      SFinite.bindContext (rest.law safe.2.2)
        (SFinite.bindContext (cell.kernel safe.1 safe.2.1)
          (Hom.comp (SFinite.unit _)
            (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))

noncomputable def Reads.env : {Γ : Ctx} → (reads : Reads Δ L Γ) → reads.Defined →
    Hom (Space.product (environment L) (environment Δ)) (environment Γ)
  | _, .nil, _ => Hom.constant _ (environment []) ()
  | _, .cons value rest, safe =>
      Space.pair (Hom.comp (Safe.Meaning.meaning value safe.1) (joinOf L)) (rest.env safe.2)
  | _, .same ending, _ => Hom.comp ending.env (Space.second _ _)

noncomputable def Frame.drawn (b : Frame Δ Γ) (safe : b.Defined) :
    Drawn (environment b.latents) (environment Δ) (environment Γ) :=
  ⟨b.cells.law safe.cells, b.reads.env safe.reads⟩

theorem lookup_inBack : (L : Ctx) → {ty : Ty} → (boundVar : Var Δ ty) →
    (point : (environment (L ++ Δ)).Carrier) →
    Space.Types.lookup (inBack L boundVar) point = Space.Types.lookup boundVar (backOf (Γ₀ := Δ) L point)
  | [], _, _, _ => rfl
  | _ :: L, _, boundVar, point => lookup_inBack L boundVar point.2

theorem inFront_of_dropBack : (L : Ctx) → ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty) (image : Var L ty),
    dropBack L boundVar = some image → inFront (Δ := Δ) image = boundVar
  | [], _, _, _, found => nomatch found
  | _ :: _, _, .head, _, found => by cases found; rfl
  | _ :: L, _, .tail boundVar, image, found => by
      change (dropBack L boundVar).map Var.tail = some image at found
      cases reading : dropBack (Δ := Δ) L boundVar with
      | none => rw [reading] at found; cases found
      | some image' =>
        rw [reading] at found
        cases found
        exact congrArg Var.tail (inFront_of_dropBack L boundVar image' reading)

theorem lookup_underFront {Δ' : Ctx} (map : Renaming Δ Δ') (residual' : (environment Δ').Carrier)
    (residual : (environment Δ).Carrier)
    (maps : ∀ {ty : Ty} (boundVar : Var Δ ty),
      Space.Types.lookup (map boundVar) residual' = Space.Types.lookup boundVar residual) :
    (L : Ctx) → (latent : (environment L).Carrier) → ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      Space.Types.lookup (underFront map L boundVar) (joinOf (Γ₀ := Δ') L (latent, residual')) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (latent, residual))
  | [], _, _, boundVar => maps boundVar
  | _ :: _, _, _, .head => rfl
  | _ :: L, latent, _, .tail boundVar => lookup_underFront map residual' residual maps L latent.2 boundVar

theorem Cell.images_safe (cell : Cell Δ L V) (placeSafe : Safe cell.place Measure.Set.univ) :
    ∀ {ty : Ty} (boundVar : Var (cell.param :: L) ty), Safe (cell.images boundVar) Measure.Set.univ
  | _, .head => Safe.rename _ _ placeSafe
  | _, .tail _ => Safe.var _

theorem Cell.meaning_images (cell : Cell Δ L V) (placeSafe : Safe cell.place Measure.Set.univ)
    (statisticSafe : Safe cell.statistic Measure.Set.univ)
    (safe : Safe (cell.statistic.subst cell.images) Measure.Set.univ)
    (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (cell.statistic.subst cell.images) safe (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning cell.statistic statisticSafe
        (Safe.Meaning.meaning cell.place placeSafe residual, latent) :=
  Safe.Meaning.subst_at cell.statistic statisticSafe cell.images (cell.images_safe placeSafe) safe _ _ fun
    | .head =>
        Safe.Meaning.rename_at cell.place placeSafe (inBack L) _ _ residual fun boundVar =>
          (lookup_inBack L boundVar _).trans
            (congrArg (Space.Types.lookup boundVar) (backOf_joinOf L latent residual))
    | .tail boundVar =>
        (Safe.Values.var_apply _ _ _).trans ((lookup_inFront (Γ₀ := Δ) boundVar _).trans
          (congrArg (Space.Types.lookup boundVar) (frontOf_joinOf L latent residual)))

namespace Cells

theorem safe_weaken (B : Ty) : {L : Ctx} → (cells : Cells Δ L) → cells.Defined → (cells.weaken B).Defined
  | _, .nil, _ => trivial
  | _, .cons cell rest, safe =>
      ⟨Safe.rename cell.place (Renaming.weaken B) safe.1, safe.2.1, safe_weaken B rest safe.2.2⟩

theorem law_weaken (B : Ty) : {L : Ctx} → (cells : Cells Δ L) → (safe : cells.Defined) →
    (weakened : (cells.weaken B).Defined) → (value : (space B).Carrier) →
    (residual : (environment Δ).Carrier) →
    (cells.weaken B).law weakened (value, residual) = cells.law safe residual
  | _, .nil, _, _, _, _ => rfl
  | _, .cons cell rest, safe, weakened, value, residual => by
      show SFinite.bindContext _ _ _ = SFinite.bindContext _ _ _
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply,
        law_weaken B rest safe.2.2 weakened.2.2 value residual]
      refine SFinite.bind_congr rfl fun latent => ?_
      show SFinite.bindContext ((cell.weaken B).kernel weakened.1 weakened.2.1) _
          ((value, residual), latent) = SFinite.bindContext (cell.kernel safe.1 safe.2.1) _ (residual, latent)
      rw [SFinite.bindContext_apply, SFinite.bindContext_apply]
      refine SFinite.bind_congr ?_ fun _ => rfl
      exact congrArg
        (fun place => Marginal.law cell.family.draw cell.family.drawSafe
          (Safe.Meaning.meaning cell.statistic safe.2.1 (place, latent), ()))
        (Safe.Meaning.weaken cell.place safe.1 weakened.1 value residual)

end Cells

namespace Reads

theorem allSafe : {Γ : Ctx} → (reads : Reads Δ L Γ) → reads.Defined → ∀ {ty : Ty} (boundVar : Var Γ ty),
    Ch.Meaning.Safe (reads.subst boundVar) Measure.Set.univ
  | _, .nil, _, _, boundVar => nomatch boundVar
  | _, .cons _ _, safe, _, .head => safe.1
  | _, .cons _ rest, safe, _, .tail boundVar => rest.allSafe safe.2 boundVar
  | _, .same _, _, _, _ => Safe.var _

theorem lookup_env : {Γ : Ctx} → (reads : Reads Δ L Γ) → (safe : reads.Defined) →
    ∀ (latent : (environment L).Carrier) (residual : (environment Δ).Carrier) {ty : Ty}
      (boundVar : Var Γ ty),
      Safe.Meaning.meaning (reads.subst boundVar) (reads.allSafe safe boundVar)
          (joinOf (Γ₀ := Δ) L (latent, residual)) =
        Space.Types.lookup boundVar (reads.env safe (latent, residual))
  | _, .nil, _, _, _, _, boundVar => nomatch boundVar
  | _, .cons _ _, _, _, _, _, .head => rfl
  | _, .cons _ rest, safe, latent, residual, _, .tail boundVar =>
      rest.lookup_env safe.2 latent residual boundVar
  | _, .same ending, _, latent, residual, _, boundVar =>
      (Safe.Values.var_apply _ _ _).trans
        ((lookup_inBack L _ _).trans
          ((congrArg (Space.Types.lookup (ending.var boundVar)) (backOf_joinOf L latent residual)).trans
            (Suffix.lookup_env ending boundVar residual)))

theorem safe_rename {Δ' L' : Ctx} (map : Renaming (L ++ Δ) (L' ++ Δ'))
    (ending : {Γ : Ctx} → Suffix Γ Δ → Suffix Γ Δ') : {Γ : Ctx} → (reads : Reads Δ L Γ) →
    reads.Defined → (reads.rename map ending).Defined
  | _, .nil, _ => trivial
  | _, .cons value rest, safe => ⟨Safe.rename value map safe.1, safe_rename map ending rest safe.2⟩
  | _, .same _, _ => trivial

theorem env_rename {Δ' L' : Ctx} (map : Renaming (L ++ Δ) (L' ++ Δ'))
    (ending : {Γ : Ctx} → Suffix Γ Δ → Suffix Γ Δ') (latent' : (environment L').Carrier)
    (residual' : (environment Δ').Carrier) (latent : (environment L).Carrier)
    (residual : (environment Δ).Carrier)
    (maps : ∀ {ty : Ty} (boundVar : Var (L ++ Δ) ty),
      Space.Types.lookup (map boundVar) (joinOf (Γ₀ := Δ') L' (latent', residual')) =
        Space.Types.lookup boundVar (joinOf (Γ₀ := Δ) L (latent, residual)))
    (ends : ∀ {Γ : Ctx} (suffix : Suffix Γ Δ), (ending suffix).env residual' = suffix.env residual) :
    {Γ : Ctx} → (reads : Reads Δ L Γ) → (safe : reads.Defined) →
    (renamed : (reads.rename map ending).Defined) →
    (reads.rename map ending).env renamed (latent', residual') = reads.env safe (latent, residual)
  | _, .nil, _, _ => rfl
  | _, .cons value rest, safe, renamed =>
      Prod.ext (Safe.Meaning.rename_at value safe.1 map renamed.1 _ _ maps)
        (env_rename map ending latent' residual' latent residual maps ends rest safe.2 renamed.2)
  | _, .same suffix, _, _ => ends suffix

theorem env_weaken (B : Ty) (reads : Reads Δ L Γ) (safe : reads.Defined) (weakened : (reads.weaken B).Defined)
    (latent : (environment L).Carrier) (value : (space B).Carrier) (residual : (environment Δ).Carrier) :
    (reads.weaken B).env weakened (latent, (value, residual)) = reads.env safe (latent, residual) :=
  env_rename (Δ' := B :: Δ) (underFront (Renaming.weaken B) L) Suffix.cons latent (value, residual) latent residual
    (fun boundVar => lookup_underFront (Renaming.weaken B) (value, residual) residual (fun _ => rfl) L latent boundVar)
    (fun _ => rfl) reads safe weakened

end Reads

theorem Frame.rename_translate (b : Frame Δ Γ) {judgment : Judgment} {phrase : Phrase Γ judgment}
    {phrase' : Phrase Δ judgment} (reads : b.translate phrase = some phrase') :
    phrase'.rename (inBack b.latents) = phrase.subst b.reads.subst :=
  PartialRenaming.rename_of_renameOption _ (dropFront b.latents) (inBack b.latents)
    (inBack_of_dropFront b.latents) reads

theorem Frame.meaning_reads (b : Frame Δ Γ) {ty : Ty} (value : Val Γ ty)
    (valueSafe : Safe value Measure.Set.univ)
    (readingSafe : Safe (value.subst b.reads.subst) Measure.Set.univ) (safe : b.Defined)
    (latent : (environment b.latents).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning value valueSafe ((b.drawn safe).read (latent, residual)) =
      Safe.Meaning.meaning (value.subst b.reads.subst) readingSafe
        (joinOf (Γ₀ := Δ) b.latents (latent, residual)) :=
  (Safe.Meaning.subst_at value valueSafe b.reads.subst (b.reads.allSafe safe.reads) readingSafe
    (joinOf (Γ₀ := Δ) b.latents (latent, residual)) _
    fun boundVar => b.reads.lookup_env safe.reads latent residual boundVar).symm

theorem entry_congr {L S X : Space.{0, 0} SFinite.realSource} {d d' : Drawn L S X} (point : S.Carrier)
    (cells : d.cells point = d'.cells point)
    (read : ∀ latent, d.read (latent, point) = d'.read (latent, point)) :
    d.entry point = d'.entry point := by
  rw [d.entry_apply, d'.entry_apply, cells]
  exact SFinite.bind_congr rfl fun latent => congrArg (SFinite.pure _) (read latent)

theorem Frame.meaning_translate (b : Frame Δ Γ) {judgment : Judgment} {phrase : Phrase Γ judgment}
    {phrase' : Phrase Δ judgment} (reads : b.translate phrase = some phrase') (safe : b.Defined)
    (sourceSafe : Ch.Meaning.Safe phrase Measure.Set.univ)
    (residualSafe : Ch.Meaning.Safe phrase' Measure.Set.univ)
    (latent : (environment b.latents).Carrier) (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning phrase sourceSafe ((b.drawn safe).read (latent, residual)) =
      Safe.Meaning.meaning phrase' residualSafe residual := by
  have renamed : phrase'.rename (inBack b.latents) = phrase.subst b.reads.subst :=
    b.rename_translate reads
  have key : ∀ renamedSafe : Ch.Meaning.Safe (phrase'.rename (inBack b.latents)) Measure.Set.univ,
      Safe.Meaning.meaning (phrase'.rename (inBack b.latents)) renamedSafe
          (joinOf (Γ₀ := Δ) b.latents (latent, residual)) =
        Safe.Meaning.meaning phrase sourceSafe (b.reads.env safe.reads (latent, residual)) := by
    rw [renamed]
    exact fun substituted =>
      Safe.Meaning.subst_at phrase sourceSafe b.reads.subst (b.reads.allSafe safe.reads) substituted _ _
        (b.reads.lookup_env safe.reads latent residual)
  exact (key (Safe.rename phrase' _ residualSafe)).symm.trans
    (Safe.Meaning.rename_at phrase' residualSafe (inBack b.latents) _ _ residual fun boundVar =>
      (lookup_inBack b.latents boundVar _).trans
        (congrArg (Space.Types.lookup boundVar) (backOf_joinOf b.latents latent residual)))

theorem Frame.law_translate (b : Frame Δ Γ) {M : Code Γ g A} {M' : Code Δ g A}
    (reads : b.translate M = some M') (safe : b.Defined)
    (sourceSafe : Ch.Meaning.Safe M Measure.Set.univ)
    (residualSafe : Ch.Meaning.Safe M' Measure.Set.univ) (latent : (environment b.latents).Carrier)
    (residual : (environment Δ).Carrier) :
    Marginal.law M sourceSafe ((b.drawn safe).read (latent, residual)) =
      Marginal.law M' residualSafe residual :=
  congrArg (Space.Monad.Laws.embed g (space A))
    (b.meaning_translate reads safe sourceSafe residualSafe latent residual)

theorem Frame.same_entry (safe : (Frame.same Γ).Defined) :
    ((Frame.same Γ).drawn safe).entry = SFinite.unit (environment Γ) :=
  Hom.ext fun residual => by
    rw [Drawn.entry_apply]
    exact (SFinite.pure_bind (domain := Space.terminal SFinite.realSource) () _).trans rfl

theorem Frame.pass_defined (b : Frame Δ Γ) (A : Ty) (safe : b.Defined) : (b.pass A).Defined :=
  ⟨b.cells.safe_weaken A safe.cells, Safe.var _, Reads.safe_rename _ _ b.reads safe.reads⟩

theorem Frame.pass_entry (b : Frame Δ Γ) (A : Ty) (safe : b.Defined) (passed : (b.pass A).Defined)
    (point : (environment (A :: Δ)).Carrier) :
    ((b.pass A).drawn passed).entry point = ((b.drawn safe).pass A).entry point := by
  refine entry_congr point (Cells.law_weaken A b.cells safe.cells passed.cells point.1 point.2)
    fun latent => ?_
  refine Prod.ext ((Safe.Values.var_apply _ _ _).trans ?_)
    (Reads.env_weaken A b.reads safe.reads passed.reads.2 latent point.1 point.2)
  exact (lookup_inBack b.latents .head _).trans
    (congrArg Prod.fst (backOf_joinOf (Γ₀ := A :: Δ) b.latents latent point))

/-- Core relational marginalization judgment `J sourceBase residualBase b M R b'`
linking a source λCh computation `M : Code Γ g A` to a residual computation
`R : Code Δ h B` between an entry frame `b : Frame Δ Γ` (which holds deferred
conjugate latents and reconstructs source environments from residual ones) and
an exit frame `b' : Frame (B :: Δ₀) (A :: Γ₀)` (which reconstructs the source
result and retained environment after `R` runs).

`holds` discharges that every defined entry frame yields a defined exit frame
satisfying the exact `Marg` marginal law commuting square between `M` and `R`.

Semantic judgment assembled automatically by the `marginalize` tactic from
structural rules (`J.seq`, `J.pass`, `J.defer`, `J.absorb`, `J.returned`) and
packaged into a `Collapsed M` answer via `Collapsed.mk`. -/
@[api marginalization]
structure J (sourceBase : Suffix Γ₀ Γ) (residualBase : Suffix Δ₀ Δ) (b : Frame Δ Γ) (M : Code Γ g A)
    (R : Code Δ h B) (b' : Frame (B :: Δ₀) (A :: Γ₀)) : Prop where
  /-- Every defined entry frame yields a defined exit frame and the marginal law. -/
  holds : ∀ safe : b.Defined, ∃ safe' : b'.Defined,
    Marg (fun _ => True) (b.drawn safe).entry M
      (Space.productMap (Hom.identity (space A)) sourceBase.env) R
      (Hom.comp (b'.drawn safe').entry (Space.productMap (Hom.identity (space B)) residualBase.env))
      fun _ => True

structure DrawsAs {stat param : Ty} (b : Frame Δ Γ) (M : Code Γ g A) (D : DrawFamily stat A)
    (place : Val Δ param) (statistic : Val (param :: b.latents) stat) : Prop where
  sourceSafe : Safe M Measure.Set.univ
  placeSafe : Safe place Measure.Set.univ
  statisticSafe : b.Defined → Safe statistic Measure.Set.univ
  draws : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier)
    (latent : (environment b.latents).Carrier),
    law M sourceSafe ((b.drawn safe).read (latent, residual)) =
      law D.draw D.drawSafe
        (Safe.Meaning.meaning statistic (statisticSafe safe)
          (Safe.Meaning.meaning place placeSafe residual, latent), ())

theorem DrawsAs.root {stat : Ty} {b : Frame Δ Γ} {M : Code Γ g A} {D : DrawFamily stat A}
    {place : Val Δ stat} (sourceSafe : Safe M Measure.Set.univ)
    (placeSafe : Safe place Measure.Set.univ)
    (draws : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier)
      (latent : (environment b.latents).Carrier),
      law M sourceSafe ((b.drawn safe).read (latent, residual)) =
        law D.draw D.drawSafe (Safe.Meaning.meaning place placeSafe residual, ())) :
    DrawsAs b M D place (.var .head) where
  sourceSafe := sourceSafe
  placeSafe := placeSafe
  statisticSafe _ := Safe.var _
  draws safe residual latent :=
    (draws safe residual latent).trans
      (congrArg (fun point => law D.draw D.drawSafe (point, ()))
        (Safe.Values.var_apply (Var.head (context := b.latents)) (Safe.var _)
          (Safe.Meaning.meaning place placeSafe residual, latent)).symm)

theorem DrawsAs.root_draws {stat : Ty} {b : Frame Δ Γ} {M : Code Γ g A} {D : DrawFamily stat A}
    {place : Val Δ stat} (draws : DrawsAs b M D place (.var .head)) (safe : b.Defined)
    (residual : (environment Δ).Carrier) (latent : (environment b.latents).Carrier) :
    law M draws.sourceSafe ((b.drawn safe).read (latent, residual)) =
      law D.draw D.drawSafe (Safe.Meaning.meaning place draws.placeSafe residual, ()) :=
  (draws.draws safe residual latent).trans
    (congrArg (fun point => law D.draw D.drawSafe (point, ()))
      (Safe.Values.var_apply (Var.head (context := b.latents)) (draws.statisticSafe safe)
        (Safe.Meaning.meaning place draws.placeSafe residual, latent)))

structure ScoresAt {obs : Ty} (b : Frame Δ Γ) (weight : Val Γ (.real .nonneg))
    (reading : Val (b.latents ++ Δ) V) (likelihood : Val [V, obs] (.real .nonneg))
    (observation : Val (b.latents ++ Δ) obs) : Prop where
  weightSafe : Safe weight Measure.Set.univ
  readingSafe : b.Defined → Safe reading Measure.Set.univ
  likelihoodSafe : Safe likelihood Measure.Set.univ
  observationSafe : b.Defined → Safe observation Measure.Set.univ
  scores : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier)
    (latent : (environment b.latents).Carrier),
    Safe.Meaning.meaning weight weightSafe ((b.drawn safe).read (latent, residual)) =
      Safe.Meaning.meaning likelihood likelihoodSafe
        (Safe.Meaning.meaning reading (readingSafe safe) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
          (Safe.Meaning.meaning observation (observationSafe safe)
            (joinOf (Γ₀ := Δ) b.latents (latent, residual)), ()))

theorem meaning_inBack {L : Ctx} {ty : Ty} (value : Val Δ ty) (valueSafe : Safe value Measure.Set.univ)
    (renamed : Safe (value.rename (inBack L)) Measure.Set.univ) (latent : (environment L).Carrier)
    (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning (value.rename (inBack L)) renamed (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Safe.Meaning.meaning value valueSafe residual :=
  Safe.Meaning.rename_at value valueSafe (inBack L) renamed _ residual fun boundVar =>
    (lookup_inBack L boundVar _).trans (congrArg (Space.Types.lookup boundVar) (backOf_joinOf L latent residual))

theorem reading_lookup {L : Ctx} {reading : Val (L ++ Δ) V} {index : Var L V}
    (reads : PartialRenaming.renameOption reading (dropBack L) = some (.var index))
    (readingSafe : Safe reading Measure.Set.univ) (latent : (environment L).Carrier)
    (residual : (environment Δ).Carrier) :
    Safe.Meaning.meaning reading readingSafe (joinOf (Γ₀ := Δ) L (latent, residual)) =
      Space.Types.lookup index latent := by
  have renamed : (Phrase.var (inFront (Δ := Δ) index) : Val (L ++ Δ) V) = reading :=
    PartialRenaming.rename_of_renameOption _ (dropBack L) inFront (inFront_of_dropBack L) reads
  subst renamed
  exact (Safe.Values.var_apply _ _ _).trans ((lookup_inFront index _).trans
    (congrArg (Space.Types.lookup index) (frontOf_joinOf L latent residual)))

structure ChainsAs {θ : Ty} (b : Frame Δ Γ) (M : Code Γ g A) (index : Var b.latents V)
    (kernel : Code [V, θ] .prob A) (parameter : Val Δ θ) : Prop where
  sourceSafe : Safe M Measure.Set.univ
  kernelSafe : Safe kernel Measure.Set.univ
  parameterSafe : Safe parameter Measure.Set.univ
  chains : ∀ (safe : b.Defined) (residual : (environment Δ).Carrier)
    (latent : (environment b.latents).Carrier),
    law M sourceSafe ((b.drawn safe).read (latent, residual)) =
      law kernel kernelSafe
        (Space.Types.lookup index latent,
          (Safe.Meaning.meaning parameter parameterSafe residual, ()))

section Rules

variable {C D : Ty} {g' h' : Grade}

def raiseRight : {g : Grade} → (h : Grade) → Code Γ g A → Code Γ (Grade.join g h) A
  | .prob, .prob, M => M
  | .prob, .sfin, M => Code.lift M
  | .sfin, _, M => M

def raiseLeft : (h : Grade) → {g : Grade} → Code Γ g A → Code Γ (Grade.join h g) A
  | .prob, _, M => M
  | .sfin, .prob, M => Code.lift M
  | .sfin, .sfin, M => M

/-- Sequential composition rule for marginalization judgments `J`: chains a
judgment for `M` (from entry frame `b` to intermediate frame `b₁`) with a
judgment for continuation `N` (from `b₁` to exit frame `b'`), yielding a
judgment relating `Code.bind M N` to `Code.bind R S`.

Requires `first` and `second` to match at the intermediate frame `b₁` and
threads frame definedness and marginal-law commutativity across the bind.

Core compositional rule applied automatically by the `marginalize` tactic when
traversing `do`/bind sequences in λCh programs. -/
@[api marginalization]
theorem J.seq {sourceBase : Suffix Γ₀ Γ} {residualBase : Suffix Δ₀ Δ} {b : Frame Δ Γ}
    {M : Code Γ g A} {R : Code Δ h B} {b₁ : Frame (B :: Δ) (A :: Γ)}
    {N : Code (A :: Γ) g' C} {S : Code (B :: Δ) h' D} {b' : Frame (D :: Δ₀) (C :: Γ₀)}
    (first : J .refl .refl b M R b₁) (second : J (.cons sourceBase) (.cons residualBase) b₁ N S b') :
    J sourceBase residualBase b (Code.bind M N) (Code.bind R S) b' := by
  refine ⟨fun safe => ?_⟩
  obtain ⟨safe₁, first⟩ := first.holds safe
  obtain ⟨safe', second⟩ := second.holds safe₁
  exact ⟨safe', Marg.block first second fun _ _ => trivial⟩

/-- Keep a safe computation in an empty frame. Its result remains available for readback. -/
@[api marginalization]
theorem J.identity (M : Code Γ g A) (safe : Safe M Measure.Set.univ) :
    J .refl .refl (Frame.same Γ) M M (Frame.same (A :: Γ)) := by
  refine ⟨fun h => ⟨⟨trivial, trivial⟩, ?_⟩⟩
  rw [Frame.same_entry, Frame.same_entry]
  exact Marg.identity M safe

/-- Pass-through rule for marginalization judgments `J`: keeps a source λCh
computation `M` in the residual program as `M'` whenever `M` does not depend on
any currently deferred latent and translates directly through the entry frame
`b`.

Requires `reads : b.translate M = some M'` plus global safety proofs
`sourceSafe` for `M` and `residualSafe` for `M'`, updating the frame via
`b.pass A`.

Applied automatically by `marginalize` to draws, scores, and operations that
stay in the residual computation rather than being deferred or absorbed. -/
@[api marginalization]
theorem J.pass {b : Frame Δ Γ} {M : Code Γ g A} {M' : Code Δ g A}
    (reads : b.translate M = some M') (sourceSafe : Safe M Measure.Set.univ)
    (residualSafe : Safe M' Measure.Set.univ) : J .refl .refl b M M' (b.pass A) := by
  refine ⟨fun safe => ⟨b.pass_defined A safe, ?_⟩⟩
  exact (Marg.pass (b.drawn safe) sourceSafe residualSafe
    (fun residual _ latent => b.law_translate reads safe sourceSafe residualSafe latent residual)
    (fun _ _ => concentrated_of_forall fun _ => trivial)).exit_congr fun point _ =>
      b.pass_entry A safe _ point

end Rules

end RePPL.Inference.Marginal.Frame
