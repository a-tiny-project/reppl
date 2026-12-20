module
public meta import RePPL.Ch.Meaning.Safe.Tactic
import RePPL.Ch.Syntax.EvalSimp

public import RePPL.Inference.Marginal.Frame.Reading
public import RePPL.Inference.Marginal.Affine.Marginal
public import RePPL.Inference.Marginal.Frame.Join
public import RePPL.Ch.Surface.Derived.Reduce
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Marginal.Linear

open RePPL.Inference.Marginal.Frame

open RePPL RePPL.Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Syntax.Binding
open Ch.Meaning Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel
open RePPL.Inference.Marginal
open RePPL.Ch.Syntax.Binding.Append (inFront)
open RePPL.Ch.Meaning.Space.Append (lookup_inFront frontOf joinOf frontOf_joinOf backOf
  backOf_joinOf)
open RePPL.Inference.Marginal.Frame.Reading
open RePPL.Inference.Marginal.Affine.Marginal
open RePPL.Inference.Marginal.Affine.Emit (affine? affine_eval)
open RePPL.Distributions.Functions.List (headOf reals realList_reals)
open Probability.Real.Construction.Dedekind (add)
open Probability.Analysis.Gaussian (dot)
open RePPL.Ch.Surface.Derived.Reduce (Reduced)

variable {Γ Δ W : Ctx}

def shiftSecond {A B : Ty} : {ty : Ty} → Var (A :: W) ty → Var (A :: B :: W) ty
  | _, .head => .head
  | _, .tail image => .tail (.tail image)

theorem lookup_shiftSecond {A B : Ty} : {ty : Ty} → (image : Var (A :: W) ty) →
    (head : (space A).Carrier) → (second : (space B).Carrier) → (point : (environment W).Carrier) →
      Space.Types.lookup (shiftSecond (B := B) image) (head, second, point) =
        Space.Types.lookup image (head, point)
  | _, .head, _, _, _ => rfl
  | _, .tail _, _, _, _ => rfl

def toHead {A : Ty} : {W : Ctx} → Var W A → Renaming W (A :: W)
  | _ :: _, .head => fun boundVar => match boundVar with
      | .head => .head
      | .tail rest => .tail (.tail rest)
  | _ :: _, .tail x => fun boundVar => match boundVar with
      | .head => .tail .head
      | .tail rest => shiftSecond (toHead x rest)

theorem lookup_toHead {A : Ty} : {W : Ctx} → (x : Var W A) → (point : (environment W).Carrier) →
    ∀ {ty : Ty} (boundVar : Var W ty),
      Space.Types.lookup (toHead x boundVar) (Space.Types.lookup x point, point) =
        Space.Types.lookup boundVar point
  | _ :: _, .head, _, _, .head => rfl
  | _ :: _, .head, _, _, .tail _ => rfl
  | _ :: _, .tail _, _, _, .head => rfl
  | _ :: _, .tail x, (head, point), _, .tail rest =>
      (lookup_shiftSecond (toHead x rest) (Space.Types.lookup x point) head point).trans
        (lookup_toHead x point rest)

@[reducible] def scaledAt (slope : Val W (.real .all)) : Val (.real .all :: W) (.real .all) :=
  Val.mul rfl (slope.weaken _) (.var .head)

theorem scaledAt_safe {slope : Val W (.real .all)} (slopeSafe : Safe slope Measure.Set.univ) :
    Safe (scaledAt slope) Measure.Set.univ := by
  have weakened := Safe.rename _ (Renaming.weaken (.real .all)) slopeSafe
  safe

theorem scaledAt_pure {slope : Val W (.real .all)} (slopePure : Pure slope) :
    Pure (scaledAt slope) := by
  have weakened : (slope.weaken (.real .all)).admitted = true :=
    (Phrase.admitted_rename _ _).trans slopePure
  show (scaledAt slope).admitted = true
  simp only [Phrase.admitted, weakened]
  rfl

theorem meaning_scaled (firstOrder : Ch.Carrier.Space.FirstOrderContext W)
    (value : Val (.real .all :: W) (.real .all)) (pure : Pure value)
    (safe : Safe value Measure.Set.univ) (answer : Val W (.product (.real .all) (.list (.real .all))))
    (held : affine? (value.subst nodeImages) = .ok answer) (answerPure : Pure answer)
    (offsetZero : ∀ rest, ((offsetOf answer).eval Ch.Carrier.Base.base (offsetOf_pure answerPure) rest).val =
      Probability.Real.Construction.Dedekind.zero)
    (formSafe : Safe (scaledAt (slopeOf answer)) Measure.Set.univ)
    (input : (environment (.real .all :: W)).Carrier) :
    Safe.Meaning.meaning value safe input =
      Safe.Meaning.meaning (scaledAt (slopeOf answer)) formSafe input := by
  have scalar : Syntax.FirstOrder (.real .all) := .real _
  have full : Ch.Carrier.Space.FirstOrderContext (.real .all :: W) := ⟨scalar, firstOrder⟩
  have formPure := scaledAt_pure (slopeOf_pure answerPure)
  rw [← Ch.Meaning.Space.Comparison.ofAtomic_toAtomic scalar (Safe.Meaning.meaning value safe input),
    ← Ch.Meaning.Space.Comparison.ofAtomic_toAtomic scalar
      (Safe.Meaning.meaning (scaledAt (slopeOf answer)) formSafe input),
    RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning full scalar value pure safe input,
    RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning full scalar _ formPure formSafe input]
  congr 1
  generalize Ch.Meaning.FirstOrder.Values.toAtomicEnvironment full input = point
  obtain ⟨x, rest⟩ := point
  apply Subtype.ext
  rw [eval_affine firstOrder value pure answer held answerPure x rest]
  have offset := offsetZero rest
  simp only [offsetOf, phrase_eval] at offset
  rw [offset, Probability.Real.Construction.Dedekind.zero_add]
  simp only [phrase_eval]
  rw [weaken_eval (slopeOf answer) _ (slopeOf_pure answerPure)]
  unfold slopeOf
  rw [RePPL.Distributions.Functions.List.headOf_eval]
  simp only [phrase_eval]
  rfl

def body (b : Frame Δ Γ) (mean : Val Γ (.real .all)) (index : Var b.latents (.real .all)) :
    Val (.real .all :: (b.latents ++ Δ)) (.real .all) :=
  (mean.subst b.reads.subst).rename (toHead (inFront (Δ := Δ) index))

structure LinearAt (b : Frame Δ Γ) (mean : Val Γ (.real .all))
    (reading : Val (b.latents ++ Δ) (.real .all)) (slope : Val Δ (.real .all)) : Prop where
  meanSafe : Safe mean Measure.Set.univ
  slopeSafe : Safe slope Measure.Set.univ
  readingSafe : b.Defined → Safe reading Measure.Set.univ
  reads : ∀ (safe : b.Defined) (latent : (environment b.latents).Carrier)
      (residual : (environment Δ).Carrier),
    Safe.Meaning.meaning mean meanSafe ((b.drawn safe).read (latent, residual)) =
      Space.Operations.binaryValue (BinaryOp.mul (d := .all) (e := .all) rfl)
        (Safe.Meaning.meaning slope slopeSafe residual,
          Safe.Meaning.meaning reading (readingSafe safe) (joinOf (Γ₀ := Δ) b.latents (latent, residual)))

theorem LinearAt.mul {b : Frame Δ Γ} {slope latent : Val Γ (.real .all)}
    {slope' : Val Δ (.real .all)} {proof : Domain.mulRow .all .all = some .all}
    (readsSlope : b.translate slope = some slope')
    (slopeSafe : Safe slope Measure.Set.univ := by safe)
    (latentSafe : Safe latent Measure.Set.univ := by safe)
    (slopeSafe' : Safe slope' Measure.Set.univ := by safe) :
    LinearAt b (Val.mul proof slope latent) (latent.subst b.reads.subst) slope' where
  meanSafe := Safe.binary _ slopeSafe latentSafe
  slopeSafe := slopeSafe'
  readingSafe safe := Safe.subst _ _ (b.reads.allSafe safe.reads) latentSafe
  reads safe point residual := by
    rw [val_mul_meaning _ _ _ (Safe.binary _ slopeSafe latentSafe) slopeSafe latentSafe,
      b.meaning_translate readsSlope safe slopeSafe slopeSafe' point residual,
      b.meaning_reads latent latentSafe (Safe.subst _ _ (b.reads.allSafe safe.reads) latentSafe) safe point residual]

theorem LinearAt.cell {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) (.real .all)} {slope : Val Δ (.real .all)}
    {index : Var b.latents (.real .all)} (linear : LinearAt b mean reading slope)
    (cell : PartialRenaming.renameOption reading (dropBack b.latents) = some (.var index)) :
    LinearAt b mean (.var (inFront (Δ := Δ) index)) slope := by
  have renamed : (Phrase.var (inFront (Δ := Δ) index) : Val (b.latents ++ Δ) (.real .all)) = reading :=
    PartialRenaming.rename_of_renameOption _ (dropBack b.latents) inFront
      (inFront_of_dropBack b.latents) cell
  subst renamed
  exact linear

theorem LinearAt.affineAt {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {index : Var b.latents (.real .all)}
    {answer : Val (b.latents ++ Δ) (.product (.real .all) (.list (.real .all)))}
    {slope : Val Δ (.real .all)}
    (firstOrder : Ch.Carrier.Space.FirstOrderContext (b.latents ++ Δ))
    (bodyPure : Pure (body b mean index))
    (held : affine? ((body b mean index).subst nodeImages) = .ok answer) (answerPure : Pure answer)
    (offsetZero : ∀ rest,
      ((offsetOf answer).eval Ch.Carrier.Base.base (offsetOf_pure answerPure) rest).val =
        Probability.Real.Construction.Dedekind.zero)
    (readsSlope : PartialRenaming.renameOption (slopeOf answer) (dropFront b.latents) = some slope)
    (meanSafe : Safe mean Measure.Set.univ := by safe)
    (slopeSafe : Safe slope Measure.Set.univ := by safe) :
    LinearAt b mean (.var (inFront (Δ := Δ) index)) slope where
  meanSafe := meanSafe
  slopeSafe := slopeSafe
  readingSafe _ := Safe.var _
  reads safe latent residual := by
    have substSafe : Safe (mean.subst b.reads.subst) Measure.Set.univ :=
      Safe.subst mean b.reads.subst (b.reads.allSafe safe.reads) meanSafe
    have bodySafe : Safe (body b mean index) Measure.Set.univ :=
      Safe.rename _ (toHead (inFront (Δ := Δ) index)) substSafe
    have renamed : slope.rename (inBack b.latents) = slopeOf answer :=
      PartialRenaming.rename_of_renameOption _ (dropFront b.latents) (inBack b.latents)
        (inBack_of_dropFront b.latents) readsSlope
    have liftedSafe : Safe (slopeOf answer) Measure.Set.univ :=
      safe_congr renamed.symm (Safe.rename slope (inBack b.latents) slopeSafe)
    have atSource := Safe.Meaning.subst_at mean meanSafe b.reads.subst (b.reads.allSafe safe.reads)
      substSafe _ _ (b.reads.lookup_env safe.reads latent residual)
    have atBody := Safe.Meaning.rename_at _ substSafe (toHead (inFront (Δ := Δ) index)) bodySafe
      (Space.Types.lookup (inFront (Δ := Δ) index) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
        joinOf (Γ₀ := Δ) b.latents (latent, residual))
      (joinOf (Γ₀ := Δ) b.latents (latent, residual))
      (lookup_toHead (inFront (Δ := Δ) index) (joinOf (Γ₀ := Δ) b.latents (latent, residual)))
    have scaled := meaning_scaled firstOrder (body b mean index) bodyPure bodySafe answer held
      answerPure offsetZero (scaledAt_safe liftedSafe)
      (Space.Types.lookup (inFront (Δ := Δ) index) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
        joinOf (Γ₀ := Δ) b.latents (latent, residual))
    have slopeAt : Safe.Meaning.meaning (slopeOf answer) liftedSafe
          (joinOf (Γ₀ := Δ) b.latents (latent, residual)) =
        Safe.Meaning.meaning slope slopeSafe residual :=
      (meaning_congr renamed.symm liftedSafe (Safe.rename slope (inBack b.latents) slopeSafe) _).trans
        (Safe.Meaning.rename_at slope slopeSafe (inBack b.latents) _ _ residual fun boundVar =>
          (lookup_inBack b.latents boundVar _).trans
            (congrArg (Space.Types.lookup boundVar) (backOf_joinOf b.latents latent residual)))
    refine atSource.symm.trans (atBody.symm.trans (scaled.trans ?_))
    refine (Safe.Values.binary_apply (BinaryOp.mul rfl) _ (.var .head) (scaledAt_safe liftedSafe)
      (Safe.rename _ _ liftedSafe) (Safe.var _) _).trans ?_
    rw [Safe.Meaning.weaken _ liftedSafe, Safe.Values.var_apply, slopeAt]
    exact congrArg (fun value => Space.Operations.binaryValue (BinaryOp.mul (d := .all) (e := .all) rfl)
        (Safe.Meaning.meaning slope slopeSafe residual, value))
      (Safe.Values.var_apply (inFront (Δ := Δ) index) (Safe.var _)
        (joinOf (Γ₀ := Δ) b.latents (latent, residual))).symm

@[reducible] def one : Val W (.real .all) := ch% 1

theorem one_safe : Safe (one (W := W)) Measure.Set.univ := Safe.literal _ _

theorem one_mul_at (oneSafe : Safe (one (W := W)) Measure.Set.univ) (point : (environment W).Carrier)
    (value : (space (.real .all)).Carrier) :
    Space.Operations.binaryValue (BinaryOp.mul (d := .all) (e := .all) rfl)
      (Safe.Meaning.meaning one oneSafe point, value) = value := by
  rw [Safe.Rules.literal_apply]
  apply Subtype.ext
  show Carrier.Base.base.mul (Carrier.Base.base.rat 1) value.val = value.val
  rw [show Carrier.Base.base.rat 1 = Probability.Real.Construction.Dedekind.one from
    Probability.Real.Construction.Dedekind.ofRat_one]
  exact Probability.Real.Construction.Dedekind.one_mul value.val

theorem LinearAt.one {b : Frame Δ Γ} {latent : Val Γ (.real .all)}
    (latentSafe : Safe latent Measure.Set.univ := by safe) :
    LinearAt b latent (latent.subst b.reads.subst) one where
  meanSafe := latentSafe
  slopeSafe := one_safe
  readingSafe safe := Safe.subst _ _ (b.reads.allSafe safe.reads) latentSafe
  reads safe point residual := by
    rw [b.meaning_reads latent latentSafe (Safe.subst _ _ (b.reads.allSafe safe.reads) latentSafe) safe point
      residual, one_mul_at]

theorem LinearAt.scale_left {b : Frame Δ Γ} {factor mean : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) (.real .all)} {slope factor' : Val Δ (.real .all)}
    {proof : Domain.mulRow .all .all = some .all}
    (linear : LinearAt b mean reading slope) (readsFactor : b.translate factor = some factor')
    (factorSafe : Safe factor Measure.Set.univ := by safe)
    (factorSafe' : Safe factor' Measure.Set.univ := by safe) :
    LinearAt b (Val.mul proof factor mean) reading (Val.mul rfl factor' slope) where
  meanSafe := Safe.binary _ factorSafe linear.meanSafe
  slopeSafe := Safe.binary _ factorSafe' linear.slopeSafe
  readingSafe := linear.readingSafe
  reads safe latent residual := by
    rw [val_mul_meaning _ _ _ _ factorSafe linear.meanSafe,
      val_mul_meaning _ _ _ _ factorSafe' linear.slopeSafe,
      b.meaning_translate readsFactor safe factorSafe factorSafe' latent residual,
      linear.reads safe latent residual]
    apply Subtype.ext
    exact (Probability.Real.Construction.Dedekind.mul_assoc _ _ _).symm

theorem LinearAt.scale_right {b : Frame Δ Γ} {factor mean : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) (.real .all)} {slope factor' : Val Δ (.real .all)}
    {proof : Domain.mulRow .all .all = some .all}
    (linear : LinearAt b mean reading slope) (readsFactor : b.translate factor = some factor')
    (factorSafe : Safe factor Measure.Set.univ := by safe)
    (factorSafe' : Safe factor' Measure.Set.univ := by safe) :
    LinearAt b (Val.mul proof mean factor) reading (Val.mul rfl slope factor') where
  meanSafe := Safe.binary _ linear.meanSafe factorSafe
  slopeSafe := Safe.binary _ linear.slopeSafe factorSafe'
  readingSafe := linear.readingSafe
  reads safe latent residual := by
    rw [val_mul_meaning _ _ _ _ linear.meanSafe factorSafe,
      val_mul_meaning _ _ _ _ linear.slopeSafe factorSafe',
      b.meaning_translate readsFactor safe factorSafe factorSafe' latent residual,
      linear.reads safe latent residual]
    apply Subtype.ext
    exact (Probability.Real.Construction.Dedekind.mul_assoc _ _ _).trans
      ((congrArg (Probability.Real.Construction.Dedekind.mul _)
        (Probability.Real.Construction.Dedekind.mul_comm _ _)).trans
        (Probability.Real.Construction.Dedekind.mul_assoc _ _ _).symm)

theorem LinearAt.add {b : Frame Δ Γ} {first second : Val Γ (.real .all)}
    {reading : Val (b.latents ++ Δ) (.real .all)} {firstSlope secondSlope : Val Δ (.real .all)}
    {proof : Domain.addRow .all .all = some .all}
    (firstLinear : LinearAt b first reading firstSlope)
    (secondLinear : LinearAt b second reading secondSlope) :
    LinearAt b (Val.add proof first second) reading (Val.add rfl firstSlope secondSlope) where
  meanSafe := Safe.binary _ firstLinear.meanSafe secondLinear.meanSafe
  slopeSafe := Safe.binary _ firstLinear.slopeSafe secondLinear.slopeSafe
  readingSafe := firstLinear.readingSafe
  reads safe latent residual := by
    rw [Safe.Values.binary_apply (.add proof) _ _ _ firstLinear.meanSafe secondLinear.meanSafe,
      Safe.Values.binary_apply (.add rfl) _ _ _ firstLinear.slopeSafe secondLinear.slopeSafe,
      firstLinear.reads safe latent residual, secondLinear.reads safe latent residual]
    apply Subtype.ext
    exact (Probability.Real.Construction.Dedekind.add_mul _ _ _).symm

theorem LinearAt.factor_left {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {inner : Val (b.latents ++ Δ) (.real .all)} {slope factor : Val Δ (.real .all)}
    {proof : Domain.mulRow .all .all = some .all}
    (linear : LinearAt b mean (Val.mul proof (factor.rename (inBack b.latents)) inner) slope)
    (factorSafe : Safe factor Measure.Set.univ := by safe)
    (innerSafe : Safe inner Measure.Set.univ := by safe) :
    LinearAt b mean inner (Val.mul rfl slope factor) where
  meanSafe := linear.meanSafe
  slopeSafe := Safe.binary _ linear.slopeSafe factorSafe
  readingSafe _ := innerSafe
  reads safe latent residual := by
    have renamedSafe := Safe.rename factor (inBack b.latents) factorSafe
    rw [linear.reads safe latent residual,
      val_mul_meaning _ _ _ _ renamedSafe innerSafe,
      meaning_inBack factor factorSafe renamedSafe latent residual,
      val_mul_meaning _ _ _ _ linear.slopeSafe factorSafe]
    apply Subtype.ext
    exact (Probability.Real.Construction.Dedekind.mul_assoc _ _ _).symm

theorem LinearAt.factor_right {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {inner : Val (b.latents ++ Δ) (.real .all)} {slope factor : Val Δ (.real .all)}
    {proof : Domain.mulRow .all .all = some .all}
    (linear : LinearAt b mean (Val.mul proof inner (factor.rename (inBack b.latents))) slope)
    (factorSafe : Safe factor Measure.Set.univ := by safe)
    (innerSafe : Safe inner Measure.Set.univ := by safe) :
    LinearAt b mean inner (Val.mul rfl slope factor) where
  meanSafe := linear.meanSafe
  slopeSafe := Safe.binary _ linear.slopeSafe factorSafe
  readingSafe _ := innerSafe
  reads safe latent residual := by
    have renamedSafe := Safe.rename factor (inBack b.latents) factorSafe
    rw [linear.reads safe latent residual,
      val_mul_meaning _ _ _ _ innerSafe renamedSafe,
      meaning_inBack factor factorSafe renamedSafe latent residual,
      val_mul_meaning _ _ _ _ linear.slopeSafe factorSafe]
    apply Subtype.ext
    exact (congrArg (Probability.Real.Construction.Dedekind.mul _)
        (Probability.Real.Construction.Dedekind.mul_comm _ _)).trans
      (Probability.Real.Construction.Dedekind.mul_assoc _ _ _).symm

open RePPL.Inference.Marginal.Frame.Join (tag Joins) in

theorem LinearAt.join {L : Ctx} {B₁ B₂ : Ty} {cells : Cells (.sum B₁ B₂ :: Δ) L}
    {cells₁ : Cells (B₁ :: Δ) L} {cells₂ : Cells (B₂ :: Δ) L} {reads : Reads (.sum B₁ B₂ :: Δ) L Γ}
    {reads₁ : Reads (B₁ :: Δ) L Γ} {reads₂ : Reads (B₂ :: Δ) L Γ} {mean : Val Γ (.real .all)}
    {reading : Val (L ++ .sum B₁ B₂ :: Δ) (.real .all)}
    {reading₁ : Val (L ++ B₁ :: Δ) (.real .all)} {reading₂ : Val (L ++ B₂ :: Δ) (.real .all)}
    {slope₁ : Val (B₁ :: Δ) (.real .all)} {slope₂ : Val (B₂ :: Δ) (.real .all)}
    (joinsReads : ∀ {ty : Ty} (boundVar : Var Γ ty),
      Joins L (reads.subst boundVar) (reads₁.subst boundVar) (reads₂.subst boundVar))
    (arms : Frame.Defined ⟨L, cells, reads⟩ →
      Frame.Defined ⟨L, cells₁, reads₁⟩ ∧ Frame.Defined ⟨L, cells₂, reads₂⟩)
    (joinsReading : Joins L reading reading₁ reading₂)
    (first : LinearAt ⟨L, cells₁, reads₁⟩ mean reading₁ slope₁)
    (second : LinearAt ⟨L, cells₂, reads₂⟩ mean reading₂ slope₂) :
    LinearAt ⟨L, cells, reads⟩ mean reading (tag [] slope₁ slope₂) where
  meanSafe := first.meanSafe
  slopeSafe := (Joins.tagged (L := []) slope₁ slope₂).safe first.slopeSafe second.slopeSafe
  readingSafe safe :=
    joinsReading.safe (first.readingSafe (arms safe).1) (second.readingSafe (arms safe).2)
  reads safe latent residual := by
    obtain ⟨safe₁, safe₂⟩ := arms safe
    have slopeSafe := (Joins.tagged (L := []) slope₁ slope₂).safe first.slopeSafe second.slopeSafe
    have readingSafe :=
      joinsReading.safe (first.readingSafe safe₁) (second.readingSafe safe₂)
    rcases residual with ⟨payload | payload, rest⟩
    · have env : (Frame.drawn ⟨L, cells, reads⟩ safe).read (latent, (Sum.inl payload, rest)) =
          (Frame.drawn ⟨L, cells₁, reads₁⟩ safe₁).read (latent, (payload, rest)) :=
        RePPL.Ch.Meaning.Space.Append.environment_ext fun boundVar =>
          (reads.lookup_env safe.reads latent _ boundVar).symm.trans
            (((joinsReads boundVar).first_at (reads.allSafe safe.reads boundVar)
              (reads₁.allSafe safe₁.reads boundVar) (reads₂.allSafe safe₂.reads boundVar)
              latent payload rest).trans (reads₁.lookup_env safe₁.reads latent _ boundVar))
      exact (congrArg (fun point => Safe.Meaning.meaning mean first.meanSafe point) env).trans
        ((first.reads safe₁ latent (payload, rest)).trans
          (congrArg (Space.Operations.binaryValue (BinaryOp.mul (d := .all) (e := .all) rfl))
            (Prod.ext
              ((Joins.tagged (L := []) slope₁ slope₂).first_at slopeSafe first.slopeSafe
                second.slopeSafe () payload rest).symm
              (joinsReading.first_at readingSafe (first.readingSafe safe₁)
                (second.readingSafe safe₂) latent payload rest).symm)))
    · have env : (Frame.drawn ⟨L, cells, reads⟩ safe).read (latent, (Sum.inr payload, rest)) =
          (Frame.drawn ⟨L, cells₂, reads₂⟩ safe₂).read (latent, (payload, rest)) :=
        RePPL.Ch.Meaning.Space.Append.environment_ext fun boundVar =>
          (reads.lookup_env safe.reads latent _ boundVar).symm.trans
            (((joinsReads boundVar).second_at (reads.allSafe safe.reads boundVar)
              (reads₁.allSafe safe₁.reads boundVar) (reads₂.allSafe safe₂.reads boundVar)
              latent payload rest).trans (reads₂.lookup_env safe₂.reads latent _ boundVar))
      exact (congrArg (fun point => Safe.Meaning.meaning mean second.meanSafe point) env).trans
        ((second.reads safe₂ latent (payload, rest)).trans
          (congrArg (Space.Operations.binaryValue (BinaryOp.mul (d := .all) (e := .all) rfl))
            (Prod.ext
              ((Joins.tagged (L := []) slope₁ slope₂).second_at slopeSafe first.slopeSafe
                second.slopeSafe () payload rest).symm
              (joinsReading.second_at readingSafe (first.readingSafe safe₁)
                (second.readingSafe safe₂) latent payload rest).symm)))

/-- What the affine reader answers for a mean over a list of nodes: an
intercept and the coefficients, one for each node from the head. -/
abbrev ReadRow : Ty := .product (.real .all) (.list (.real .all))

abbrev nodesCarrier : Syntax.FirstOrder (.list (.real .all)) := .list (.real .all)

abbrev readRowCarrier : Syntax.FirstOrder ReadRow := .product (.real .all) nodesCarrier

/-- **A mean read as a row.** At the frame's reads, `mean` is the row's
intercept plus its coefficients against the nodes `reading` holds, coefficient
`j` against node `j` from the head (`dot`, which stops at the shorter list).
Unlike `LinearAt` the intercept is kept, and the nodes are one list-valued
cell. The intercept and the coefficients are two values, so what is built from
a row names each and projects neither from a pair. -/
structure RowAt (b : Frame Δ Γ) (mean : Val Γ (.real .all))
    (reading : Val (b.latents ++ Δ) (.list (.real .all))) (offset : Val Δ (.real .all))
    (coefficients : Val Δ (.list (.real .all))) : Prop where
  meanSafe : Safe mean Measure.Set.univ
  offsetSafe : Safe offset Measure.Set.univ
  coefficientsSafe : Safe coefficients Measure.Set.univ
  readingSafe : b.Defined → Safe reading Measure.Set.univ
  reads : ∀ (safe : b.Defined) (latent : (environment b.latents).Carrier)
      (residual : (environment Δ).Carrier),
    (Safe.Meaning.meaning mean meanSafe ((b.drawn safe).read (latent, residual))).val =
      add (Safe.Meaning.meaning offset offsetSafe residual).val
        (dot (reals (Space.Comparison.toAtomic nodesCarrier
            (Safe.Meaning.meaning coefficients coefficientsSafe residual)))
          (reals (Space.Comparison.toAtomic nodesCarrier
            (Safe.Meaning.meaning reading (readingSafe safe)
              (joinOf (Γ₀ := Δ) b.latents (latent, residual))))))

/-- The mean at the frame's reads, with the list cell at `index` moved to the
head: the form the affine reader takes. -/
def rowBody (b : Frame Δ Γ) (mean : Val Γ (.real .all)) (index : Var b.latents (.list (.real .all))) :
    Val (.list (.real .all) :: (b.latents ++ Δ)) (.real .all) :=
  (mean.subst b.reads.subst).rename (toHead (inFront (Δ := Δ) index))

/-- The reals of the continuous base satisfy the unit laws. -/
theorem base_unital : Ch.Carrier.Base.base.Unital where
  zero_add x := by
    show add (Real.Construction.Dedekind.selection.ofRat 0) x = x
    rw [Real.Construction.Dedekind.ofRat_zero, Real.Construction.Dedekind.zero_add]
  add_zero x := by
    show add x (Real.Construction.Dedekind.selection.ofRat 0) = x
    rw [Real.Construction.Dedekind.ofRat_zero, Real.Construction.Dedekind.add_zero]
  one_mul x := by
    show Real.Construction.Dedekind.mul (Real.Construction.Dedekind.selection.ofRat 1) x = x
    rw [Real.Construction.Dedekind.ofRat_one, Real.Construction.Dedekind.one_mul]
  mul_one x := by
    show Real.Construction.Dedekind.mul x (Real.Construction.Dedekind.selection.ofRat 1) = x
    rw [Real.Construction.Dedekind.ofRat_one, Real.Construction.Dedekind.mul_one]
  zero_mul x := by
    show Real.Construction.Dedekind.mul (Real.Construction.Dedekind.selection.ofRat 0) x = _
    rw [Real.Construction.Dedekind.ofRat_zero, Real.Construction.Dedekind.zero_mul]
    exact Real.Construction.Dedekind.ofRat_zero.symm
  mul_zero x := by
    show Real.Construction.Dedekind.mul x (Real.Construction.Dedekind.selection.ofRat 0) = _
    rw [Real.Construction.Dedekind.ofRat_zero, Real.Construction.Dedekind.mul_zero]
    exact Real.Construction.Dedekind.ofRat_zero.symm

theorem meaning_row (firstOrder : Ch.Carrier.Space.FirstOrderContext W)
    (value : Val (.list (.real .all) :: W) (.real .all)) (pure : Pure value)
    (safe : Safe value Measure.Set.univ) (answer : Val W ReadRow)
    (held : affine? value = .ok answer) (answerPure : Pure answer)
    (reduced : Reduced answer) (reducedSafe : Safe reduced.result Measure.Set.univ)
    (nodes : (space (.list (.real .all))).Carrier) (rest : (environment W).Carrier) :
    (Safe.Meaning.meaning value safe (nodes, rest)).val =
      add (Safe.Meaning.meaning reduced.result reducedSafe rest).1.val
        (dot (reals (Space.Comparison.toAtomic nodesCarrier
            (Safe.Meaning.meaning reduced.result reducedSafe rest).2))
          (reals (Space.Comparison.toAtomic nodesCarrier nodes))) := by
  have carried := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning
    (Ch.Carrier.Space.FirstOrderContext.cons nodesCarrier firstOrder) (.real .all) value pure safe
    (nodes, rest)
  have answered := RePPL.Ch.Meaning.Safe.FirstOrder.toAtomic_meaning firstOrder readRowCarrier
    reduced.result (reduced.pure answerPure) reducedSafe rest
  have evaluated := affine_eval (Ch.Meaning.FirstOrder.Values.toAtomicEnvironment firstOrder rest)
    (reals (Space.Comparison.toAtomic nodesCarrier nodes)) value answer held pure answerPure
  rw [realList_reals] at evaluated
  rw [← reduced.eval _ base_unital answerPure, ← answered] at evaluated
  exact (congrArg Subtype.val carried).trans evaluated

/-- **The affine reader's answer is a row.** When `affine?` answers `lifted`
for the mean over the cell at `index`, and `lifted` reduced reads no latent
cell and is a pair, the mean is read as the row of the pair's parts. Safety comes from purity, so a mean that
matches on the nodes is admitted. -/
theorem RowAt.affine {b : Frame Δ Γ} {mean : Val Γ (.real .all)}
    {index : Var b.latents (.list (.real .all))} {lifted : Val (b.latents ++ Δ) ReadRow}
    {offset : Val Δ (.real .all)} {coefficients : Val Δ (.list (.real .all))}
    (firstOrder : Ch.Carrier.Space.FirstOrderContext (b.latents ++ Δ))
    (bodyPure : Pure (rowBody b mean index))
    (held : affine? (rowBody b mean index) = .ok lifted) (liftedPure : Pure lifted)
    (reduced : Reduced lifted)
    (readsReadRow : PartialRenaming.renameOption reduced.result (dropFront b.latents) =
      some (Phrase.pair offset coefficients))
    (meanPure : Pure mean) (offsetPure : Pure offset) (coefficientsPure : Pure coefficients) :
    RowAt b mean (.var (inFront (Δ := Δ) index)) offset coefficients where
  meanSafe := Safe.of_pure meanPure _
  offsetSafe := Safe.of_pure offsetPure _
  coefficientsSafe := Safe.of_pure coefficientsPure _
  readingSafe _ := Safe.var _
  reads safe latent residual := by
    have meanSafe : Safe mean Measure.Set.univ := Safe.of_pure meanPure _
    have answerPure : Pure (Phrase.pair offset coefficients) :=
      Bool.and_eq_true_iff.mpr ⟨offsetPure, coefficientsPure⟩
    have answerSafe : Safe (Phrase.pair offset coefficients) Measure.Set.univ :=
      Safe.of_pure answerPure _
    have substSafe : Safe (mean.subst b.reads.subst) Measure.Set.univ :=
      Safe.subst mean b.reads.subst (b.reads.allSafe safe.reads) meanSafe
    have bodySafe : Safe (rowBody b mean index) Measure.Set.univ :=
      Safe.rename _ (toHead (inFront (Δ := Δ) index)) substSafe
    have renamed : (Phrase.pair offset coefficients).rename (inBack b.latents) = reduced.result :=
      PartialRenaming.rename_of_renameOption _ (dropFront b.latents) (inBack b.latents)
        (inBack_of_dropFront b.latents) readsReadRow
    have liftedSafe : Safe reduced.result Measure.Set.univ :=
      safe_congr renamed.symm (Safe.rename (Phrase.pair offset coefficients) (inBack b.latents) answerSafe)
    have atSource := Safe.Meaning.subst_at mean meanSafe b.reads.subst (b.reads.allSafe safe.reads)
      substSafe _ _ (b.reads.lookup_env safe.reads latent residual)
    have atBody := Safe.Meaning.rename_at _ substSafe (toHead (inFront (Δ := Δ) index)) bodySafe
      (Space.Types.lookup (inFront (Δ := Δ) index) (joinOf (Γ₀ := Δ) b.latents (latent, residual)),
        joinOf (Γ₀ := Δ) b.latents (latent, residual))
      (joinOf (Γ₀ := Δ) b.latents (latent, residual))
      (lookup_toHead (inFront (Δ := Δ) index) (joinOf (Γ₀ := Δ) b.latents (latent, residual)))
    have row := meaning_row firstOrder (rowBody b mean index) bodyPure bodySafe lifted held
      liftedPure reduced liftedSafe
      (Space.Types.lookup (inFront (Δ := Δ) index) (joinOf (Γ₀ := Δ) b.latents (latent, residual)))
      (joinOf (Γ₀ := Δ) b.latents (latent, residual))
    have answerAt : Safe.Meaning.meaning reduced.result liftedSafe
          (joinOf (Γ₀ := Δ) b.latents (latent, residual)) =
        Safe.Meaning.meaning (Phrase.pair offset coefficients) answerSafe residual :=
      (meaning_congr renamed.symm liftedSafe (Safe.rename (Phrase.pair offset coefficients) (inBack b.latents) answerSafe) _).trans
        (Safe.Meaning.rename_at (Phrase.pair offset coefficients) answerSafe (inBack b.latents) _ _ residual fun boundVar =>
          (lookup_inBack b.latents boundVar _).trans
            (congrArg (Space.Types.lookup boundVar) (backOf_joinOf b.latents latent residual)))
    rw [answerAt] at row
    refine (congrArg Subtype.val (atSource.symm.trans atBody.symm)).trans (row.trans ?_)
    rw [Safe.Values.var_apply,
      Safe.Rules.pair_apply offset coefficients answerSafe (Safe.of_pure offsetPure _)
        (Safe.of_pure coefficientsPure _)]

end RePPL.Inference.Marginal.Linear

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
