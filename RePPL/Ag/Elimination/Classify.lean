import RePPL.Ag.Elimination.Family
import RePPL.Ch.Finite.Rename
import Trust.Claim

/-! # Classifying a program against a family

A frame relates a source context to the context of a residual program that
carries a family's statistic and never its latent. Each source variable has an
image over the latent and the residual context (`embed`). The variables both
programs bind are `kept`, and a kept variable's image is that variable. The
frame holds at a residual environment where the statistic is valid and every
image reads the latent only below the statistic's length.

A witness is a derivation that a residual program stands for a source program
at a frame. Kept code is copied, and so is any code whose image reads no latent,
at that image. A draw the family reads moves the statistic
and binds nothing. A score becomes the family's weight. A returned value that
reads the latent becomes the family's sampler. A case split on a kept value, or
on a value whose image reads no latent, is kept with a derivation for each
branch, and one whose scrutinee reads as a
known injection is that branch. A bound program that itself binds or splits is
derived with its continuation moved inside, and a bound `lift` is derived
unlifted. Code under a `superpose` or a `mem` is never taken apart: it is kept
whole or the program has no witness. `Witness.sound` states what a
witness proves: the residual's law, at every environment where the frame holds,
is the source's law averaged over the latent's law at the statistic.

A witness names the source it derives, and nothing here finds one. A search
that guesses a witness must check the named source against the program.
-/

set_option autoImplicit false

namespace RePPL.Ag.Elimination

open Ch Ch.Semantics
open Ch.HigherOrder (Interpretable FirstOrderInterpretation SubstitutionInterpretable)
open Problib Problib.Measure Problib.Real

/-- A read draw's parameters and view are pure. -/
def DrawRead.IsPure {row block element : Ty} {context : Ctx} {ty : Ty} :
    DrawRead row block element context ty → Prop
  | .row parameters view => Pure parameters ∧ Pure view
  | .block parameters view => Pure parameters ∧ Pure view

theorem DrawRead.IsPure.view {row block element : Ty} {context : Ctx} {ty : Ty}
    {read : DrawRead row block element context ty} (pure : read.IsPure) : Pure read.view := by
  cases read <;> exact pure.2

/-- The latent's known length after a read draw. A block's length is not
tracked. -/
def DrawRead.size {row block element : Ty} {context : Ctx} {ty : Ty} :
    DrawRead row block element context ty → Option Nat → Option Nat
  | .row _ _, size => size.map (· + 1)
  | .block _ _, _ => none

theorem Family.move_pure (F : Family) {context : Ctx} {ty : Ty} {s : Val context F.stat}
    (sPure : Pure s) {read : F.Read context ty} (readPure : read.IsPure) :
    Pure (F.move s read) := by
  cases read with
  | row r view => exact F.extend_pure sPure readPure.1
  | block b view => exact F.entry_pure sPure readPure.1

/-- Two interpretations of one program have one kernel. -/
theorem kernel_congr {context : Ctx} {grade : Grade} {ty : Ty} {e : FirstOrderContext context}
    {o : FirstOrder ty} {p p' : Code context grade ty} (same : p = p')
    (i : FirstOrderInterpretation e o p) (i' : FirstOrderInterpretation e o p') :
    i.kernel = i'.kernel := by
  subst same
  rfl

/-- Binding a bound program's result is binding its two steps in turn. -/
theorem kernel_assoc {context : Ctx} {firstGrade secondGrade grade : Grade} {first second ty : Ty}
    {e : FirstOrderContext context} {o : FirstOrder ty} (firstType : FirstOrder first)
    (secondType : FirstOrder second) {a : Code context firstGrade first}
    {b : Code (first :: context) secondGrade second} {k : Code (second :: context) grade ty}
    (i : FirstOrderInterpretation e o (.bind (.bind a b) k))
    (i' : FirstOrderInterpretation e o
      (.bind a (.bind b (k.rename (Renaming.lift (Renaming.weaken first))))))
    (ρ : Env base context) : i.kernel ρ = i'.kernel ρ := by
  have ib : FirstOrderInterpretation (FirstOrderContext.cons firstType e) secondType b :=
    ⟨i'.interpretable.2.1⟩
  have ik : FirstOrderInterpretation (FirstOrderContext.cons secondType e) o k :=
    ⟨i.interpretable.2⟩
  have ibk : FirstOrderInterpretation (FirstOrderContext.cons firstType e) o
      (.bind b (k.rename (Renaming.lift (Renaming.weaken first)))) := ⟨i'.interpretable.2⟩
  have ikUp : FirstOrderInterpretation
      (FirstOrderContext.cons secondType (FirstOrderContext.cons firstType e)) o
      (k.rename (Renaming.lift (Renaming.weaken first))) := ⟨i'.interpretable.2.2⟩
  rw [FirstOrderInterpretation.kernel_bind_apply secondType i ρ,
    FirstOrderInterpretation.kernel_bind_apply firstType
      (⟨i.interpretable.1⟩ : FirstOrderInterpretation e secondType (.bind a b)) ρ,
    FirstOrderInterpretation.kernel_bind_apply firstType i' ρ, Measure.bind_assoc]
  refine congrArg (Measure.bind _) (Kernel.ext fun value => ?_)
  show (ib.kernel (value, ρ)).bind _ = ibk.kernel (value, ρ)
  rw [FirstOrderInterpretation.kernel_bind_apply secondType ibk (value, ρ)]
  refine congrArg (Measure.bind _) (Kernel.ext fun next => ?_)
  show ik.kernel (next, ρ) = ikUp.kernel (next, value, ρ)
  rw [FirstOrderInterpretation.kernel_rename_apply ikUp ik, Renaming.eval_lift,
    Renaming.eval_weaken]

/-- Binding a case split's result is splitting first and binding in each
branch. -/
theorem kernel_commute {context : Ctx} {splitGrade grade : Grade} {left right bound ty : Ty}
    {e : FirstOrderContext context} {o : FirstOrder ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) (boundType : FirstOrder bound)
    {scrutinee : Val context (.sum left right)} (scrutineePure : Pure scrutinee)
    {l : Code (left :: context) splitGrade bound} {r : Code (right :: context) splitGrade bound}
    {k : Code (bound :: context) grade ty}
    (i : FirstOrderInterpretation e o (.bind (.sumCases scrutinee l r) k))
    (i' : FirstOrderInterpretation e o (.sumCases scrutinee
      (.bind l (k.rename (Renaming.lift (Renaming.weaken left))))
      (.bind r (k.rename (Renaming.lift (Renaming.weaken right))))))
    (ρ : Env base context) : i.kernel ρ = i'.kernel ρ := by
  have ik : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k :=
    ⟨i.interpretable.2⟩
  have il : FirstOrderInterpretation (FirstOrderContext.cons leftType e) boundType l :=
    ⟨i.interpretable.1.2.1⟩
  have ir : FirstOrderInterpretation (FirstOrderContext.cons rightType e) boundType r :=
    ⟨i.interpretable.1.2.2⟩
  have il' : FirstOrderInterpretation (FirstOrderContext.cons leftType e) o
      (.bind l (k.rename (Renaming.lift (Renaming.weaken left)))) := ⟨i'.interpretable.2.1⟩
  have ir' : FirstOrderInterpretation (FirstOrderContext.cons rightType e) o
      (.bind r (k.rename (Renaming.lift (Renaming.weaken right)))) := ⟨i'.interpretable.2.2⟩
  have under : ∀ {head : Ty} (headType : FirstOrder head) (value : head.denote base)
      (next : bound.denote base)
      (up : FirstOrderInterpretation
        (FirstOrderContext.cons boundType (FirstOrderContext.cons headType e)) o
        (k.rename (Renaming.lift (Renaming.weaken head)))),
      ik.kernel (next, ρ) = up.kernel (next, value, ρ) := fun headType value next up => by
    rw [FirstOrderInterpretation.kernel_rename_apply up ik, Renaming.eval_lift,
      Renaming.eval_weaken]
  rw [FirstOrderInterpretation.kernel_bind_apply boundType i ρ,
    FirstOrderInterpretation.kernel_sumCases_apply leftType rightType
      (⟨i.interpretable.1⟩ : FirstOrderInterpretation e boundType (.sumCases scrutinee l r))
      il ir scrutineePure ρ,
    FirstOrderInterpretation.kernel_sumCases_apply leftType rightType i' il' ir' scrutineePure ρ]
  cases scrutinee.eval base scrutineePure ρ with
  | inl value =>
      show (il.kernel (value, ρ)).bind _ = il'.kernel (value, ρ)
      rw [FirstOrderInterpretation.kernel_bind_apply boundType il' (value, ρ)]
      exact congrArg (Measure.bind _)
        (Kernel.ext fun next => under leftType value next ⟨il'.interpretable.2⟩)
  | inr value =>
      show (ir.kernel (value, ρ)).bind _ = ir'.kernel (value, ρ)
      rw [FirstOrderInterpretation.kernel_bind_apply boundType ir' (value, ρ)]
      exact congrArg (Measure.bind _)
        (Kernel.ext fun next => under rightType value next ⟨ir'.interpretable.2⟩)

/-- Binding a lifted program's result is binding the program's. -/
theorem kernel_liftLeft {context : Ctx} {grade : Grade} {bound ty : Ty}
    {e : FirstOrderContext context} {o : FirstOrder ty} (boundType : FirstOrder bound)
    {c : Code context .prob bound} {k : Code (bound :: context) grade ty}
    (i : FirstOrderInterpretation e o (.bind (.lift c) k))
    (i' : FirstOrderInterpretation e o (.bind c k)) (ρ : Env base context) :
    i.kernel ρ = i'.kernel ρ := by
  refine ((FirstOrderInterpretation.kernel_bind_apply boundType i ρ).trans ?_).trans
    (FirstOrderInterpretation.kernel_bind_apply boundType i' ρ).symm
  exact congrArg (fun law : Measure boundType.space => law.bind _)
    (FirstOrderInterpretation.kernel_lift_apply
      (⟨i.interpretable.1⟩ : FirstOrderInterpretation e boundType (.lift c)) ρ)

theorem inl_pure {context : Ctx} {left right : Ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {image : Val context left} (imagePure : Pure image) :
    Pure (Phrase.inl (right := right) image) :=
  Bool.and_eq_true_iff.mpr ⟨leftType.total, Bool.and_eq_true_iff.mpr ⟨rightType.total, imagePure⟩⟩

theorem inr_pure {context : Ctx} {left right : Ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {image : Val context right} (imagePure : Pure image) :
    Pure (Phrase.inr (left := left) image) :=
  Bool.and_eq_true_iff.mpr ⟨leftType.total, Bool.and_eq_true_iff.mpr ⟨rightType.total, imagePure⟩⟩

/-- A value case split evaluates to the selected branch at the case's value. -/
theorem eval_valueSumCases {context : Ctx} {left right result : Ty}
    (scrutinee : Val context (.sum left right)) (l : Val (left :: context) result)
    (r : Val (right :: context) result) (pure : Pure (Phrase.valueSumCases scrutinee l r))
    (scrutineePure : Pure scrutinee) (leftPure : Pure l) (rightPure : Pure r)
    (env : Env base context) :
    (Phrase.valueSumCases scrutinee l r).eval base pure env =
      Sum.elim (fun value => l.eval base leftPure (value, env))
        (fun value => r.eval base rightPure (value, env))
        (scrutinee.eval base scrutineePure env) := by
  simp only [Phrase.eval]
  cases scrutinee.eval base scrutineePure env <;> rfl

/-- An integral against a law is the integral of a step's integrals against
the stepped law, where the integrand is the step's integral almost everywhere. -/
theorem lintegral_step {α : Type} {space : Space α} {before : Measure space}
    {step : Kernel space space} {through : α → ENNReal}
    (throughMeasurable : ENNRealMeasurable space through) {integrand : α → ENNReal}
    (same : before.AE fun point => integrand point = lintegral (step point) through) :
    lintegral before integrand = lintegral (before.bind step) through :=
  (lintegral_congr_ae same).trans (Measure.lintegral_bind before step throughMeasurable).symm

/-- The head variable at a type equal to the head's. -/
def headAt (rest : Ctx) (bound : Ty) : (ty : Ty) → bound = ty → Var (bound :: rest) ty
  | _, rfl => .head

/-- The variable a renaming sends to a given one, where there is one. -/
def preimage : (kept : Ctx) → {source : Ctx} → Renaming kept source →
    Ch.Finite.PartialRenaming source kept
  | [], _, _, _, _ => none
  | bound :: rest, _, back, ty, boundVar =>
      if same : bound = ty then
        if back (headAt rest bound ty same) = boundVar then some (headAt rest bound ty same)
        else Var.tail <$> preimage rest (fun inner => back (.tail inner)) boundVar
      else Var.tail <$> preimage rest (fun inner => back (.tail inner)) boundVar

/-- The renaming sends a variable's preimage to it. -/
theorem preimage_sound : ∀ (kept : Ctx) {source : Ctx} (back : Renaming kept source) {ty : Ty}
    (boundVar : Var source ty) (image : Var kept ty),
    preimage kept back boundVar = some image → back image = boundVar
  | [], _, _, _, _, image, _ => nomatch image
  | bound :: rest, _, back, ty, boundVar, image, found => by
      have below : ∀ image : Var (bound :: rest) ty,
          Var.tail <$> preimage rest (fun inner => back (.tail inner)) boundVar = some image →
          back image = boundVar := by
        intro image found
        cases seen : preimage rest (fun inner => back (.tail inner)) boundVar with
        | none =>
            rw [seen] at found
            cases found
        | some innerVar =>
            rw [seen] at found
            have same : Var.tail innerVar = image := Option.some.inj found
            rw [← same]
            exact preimage_sound rest (fun inner => back (.tail inner)) boundVar innerVar seen
      simp only [preimage] at found
      split at found
      · split at found
        · cases found
          assumption
        · exact below image found
      · exact below image found

/-- A frame: how a source context reads over the latent and a residual
context, and the statistic the residual carries. -/
structure Frame (F : Family) (source residual : Ctx) where
  /-- The variables both programs bind. -/
  kept : Ctx
  into : Renaming kept residual
  back : Renaming kept source
  /-- A source variable's value over the latent and the residual context. -/
  embed : Substitution source (F.latent :: residual)
  embedPure : ∀ {ty : Ty} (boundVar : Var source ty), Pure (embed boundVar)
  /-- A kept variable's image is the variable. -/
  coherent : ∀ {ty : Ty} (boundVar : Var kept ty),
    embed (back boundVar) = .var (.tail (into boundVar))
  stat : Val residual F.stat
  statPure : Pure stat
  /-- The latent's length where it is known. -/
  size : Option Nat
  /-- What the residual environment is known to hold: each cell its value. -/
  known : Env base residual → Prop

namespace Frame

variable {F : Family} {source residual : Ctx}

/-- The statistic's value. -/
noncomputable def value (φ : Frame F source residual) (ρ : Env base residual) :
    F.stat.denote base :=
  φ.stat.eval base φ.statPure ρ

/-- The source environment at a latent. -/
noncomputable def read (φ : Frame F source residual) (ρ : Env base residual)
    (latent : Latent F.element) : Env base source :=
  Substitution.eval base φ.embed φ.embedPure (latent, ρ)

/-- The frame holds at a residual environment: the cells hold their values,
the statistic is valid and has the known size, and the images read the latent
only below the statistic's length. -/
structure Holds (φ : Frame F source residual) (ρ : Env base residual) : Prop where
  known : φ.known ρ
  valid : F.Valid (φ.value ρ)
  sized : ∀ count, φ.size = some count → F.dim (φ.value ρ) = count
  prefixed : ∀ latent rest : Latent F.element, latent.length = F.dim (φ.value ρ) →
    φ.read ρ (latent ++ rest) = φ.read ρ latent

/-- The images read a longer latent only below the statistic's length too. -/
theorem Holds.read_append {φ : Frame F source residual} {ρ : Env base residual}
    (holds : φ.Holds ρ) (latent rest : Latent F.element)
    (long : F.dim (φ.value ρ) ≤ latent.length) :
    φ.read ρ (latent ++ rest) = φ.read ρ latent := by
  have split : latent.take (F.dim (φ.value ρ)) ++ latent.drop (F.dim (φ.value ρ)) = latent :=
    List.take_append_drop _ latent
  have short : (latent.take (F.dim (φ.value ρ))).length = F.dim (φ.value ρ) := by
    rw [List.length_take]
    exact Nat.min_eq_left long
  have whole := holds.prefixed (latent.take (F.dim (φ.value ρ)))
    (latent.drop (F.dim (φ.value ρ)) ++ rest) short
  have part := holds.prefixed (latent.take (F.dim (φ.value ρ)))
    (latent.drop (F.dim (φ.value ρ))) short
  rw [← List.append_assoc, split] at whole
  rw [split] at part
  exact whole.trans part.symm

/-- A kept variable reads the residual environment at every latent. -/
theorem back_read (φ : Frame F source residual) (ρ : Env base residual)
    (latent : Latent F.element) :
    Renaming.eval base φ.back (φ.read ρ latent) = Renaming.eval base φ.into ρ := by
  apply Env.ext
  intro ty boundVar
  have image : ∀ (value : Val (F.latent :: residual) ty) (pure : Pure value),
      value = .var (.tail (φ.into boundVar)) →
      value.eval base pure (latent, ρ) = (φ.into boundVar).get base ρ := by
    intro value pure same
    subst same
    rfl
  simp only [Renaming.eval, read, Substitution.eval, Var.get_tabulate]
  exact image _ _ (φ.coherent boundVar)

/-- Kept code under the images is that code in the residual, weakened past
the latent. -/
theorem subst_back (φ : Frame F source residual) {judgment : Judgment}
    (c : Phrase φ.kept judgment) :
    (c.rename φ.back).subst φ.embed = (c.rename φ.into).rename (Renaming.weaken F.latent) := by
  have images : c.subst (Substitution.preRename φ.back φ.embed) =
      c.subst (Substitution.ofRenaming (Renaming.comp φ.into (Renaming.weaken F.latent))) :=
    congrArg (Phrase.subst c) (funext fun ty => funext fun boundVar => φ.coherent boundVar)
  exact (Phrase.subst_rename c φ.back φ.embed).trans (images.trans
    ((Phrase.subst_ofRenaming c _).trans
      (Phrase.rename_comp c φ.into (Renaming.weaken F.latent)).symm))

/-- Kept code the source interprets is interpretable in the residual. -/
theorem interpretable_into (φ : Frame F source residual) {judgment : Judgment}
    (c : Phrase φ.kept judgment) (given : Interpretable (c.rename φ.back)) :
    Interpretable (c.rename φ.into) := by
  have lowered := given.subst φ.embed fun boundVar => Interpretable.of_pure (φ.embedPure boundVar)
  rw [φ.subst_back c] at lowered
  have closed := lowered.subst (Substitution.single (Val.listNil (element := F.element)))
    (SubstitutionInterpretable.single (Interpretable.of_pure
      (show Pure (Val.listNil (context := residual) (element := F.element)) by
        simpa [Ch.Pure, Phrase.admitted] using F.elementFirstOrder.total)))
  have same : ((c.rename φ.into).rename (Renaming.weaken F.latent)).subst
      (Substitution.single (Val.listNil (element := F.element))) = c.rename φ.into :=
    Phrase.subst_single_rename (c.rename φ.into) Val.listNil
  rw [same] at closed
  exact closed

/-- The renaming that moves a value over the latent beneath one more residual
binder. -/
def under (F : Family) (residual : Ctx) (bound : Ty) :
    Renaming (F.latent :: residual) (F.latent :: bound :: residual) :=
  Renaming.lift (Renaming.weaken bound)

theorem eval_under {ty bound : Ty} (value : Val (F.latent :: residual) ty)
    (pure : Pure (value.rename (under F residual bound))) (valuePure : Pure value)
    (latent : Latent F.element) (head : bound.denote base) (ρ : Env base residual) :
    (value.rename (under F residual bound)).eval base pure (latent, head, ρ) =
      value.eval base valuePure (latent, ρ) := by
  have renamed := congrFun (Phrase.eval_rename base value (under F residual bound) pure)
    (latent, head, ρ)
  simp only [under, JDen.comap, Renaming.eval_lift, Renaming.eval_weaken] at renamed
  exact renamed

theorem eval_weaken {ty bound : Ty} (value : Val residual ty)
    (pure : Pure (value.weaken bound)) (valuePure : Pure value) (head : bound.denote base)
    (ρ : Env base residual) :
    (value.weaken bound).eval base pure (head, ρ) = value.eval base valuePure ρ := by
  have renamed := congrFun (Phrase.eval_rename base value (Renaming.weaken bound) pure) (head, ρ)
  simp only [JDen.comap, Renaming.eval_weaken] at renamed
  exact renamed

/-! ### Transitions -/

/-- Bind a residual-only value: every image and the statistic move beneath it,
and the environment is known to hold it. -/
def cell (φ : Frame F source residual) {bound : Ty} (value : Val residual bound)
    (pure : Pure value) : Frame F source (bound :: residual) where
  kept := φ.kept
  into := Renaming.skip bound φ.into
  back := φ.back
  embed := fun boundVar => (φ.embed boundVar).rename (under F residual bound)
  embedPure := fun boundVar => (Phrase.admitted_rename _ _).trans (φ.embedPure boundVar)
  coherent := fun boundVar => by
    show (φ.embed (φ.back boundVar)).rename (under F residual bound) = _
    rw [φ.coherent boundVar]
    rfl
  stat := φ.stat.weaken bound
  statPure := (Phrase.admitted_rename _ _).trans φ.statPure
  size := φ.size
  known := fun ρ => ρ.1 = value.eval base pure ρ.2 ∧ φ.known ρ.2

/-- The images beneath a binder both programs keep. -/
def keepEmbed (φ : Frame F source residual) (bound : Ty) :
    Substitution (bound :: source) (F.latent :: bound :: residual)
  | _, .head => .var (.tail .head)
  | _, .tail boundVar => (φ.embed boundVar).rename (under F residual bound)

/-- Go beneath a binder both programs keep. -/
def keep (φ : Frame F source residual) {bound : Ty} (boundType : FirstOrder bound) :
    Frame F (bound :: source) (bound :: residual) where
  kept := bound :: φ.kept
  into := Renaming.lift φ.into
  back := Renaming.lift φ.back
  embed := φ.keepEmbed bound
  embedPure := fun boundVar => by
    cases boundVar with
    | head => exact boundType.total
    | tail boundVar => exact (Phrase.admitted_rename _ _).trans (φ.embedPure boundVar)
  coherent := fun boundVar => by
    cases boundVar with
    | head => rfl
    | tail boundVar =>
        show (φ.embed (φ.back boundVar)).rename (under F residual bound) = _
        rw [φ.coherent boundVar]
        rfl
  stat := φ.stat.weaken bound
  statPure := (Phrase.admitted_rename _ _).trans φ.statPure
  size := φ.size
  known := fun ρ => φ.known ρ.2

/-- The images with one more source variable. -/
def growEmbed (φ : Frame F source residual) {bound : Ty}
    (image : Val (F.latent :: residual) bound) :
    Substitution (bound :: source) (F.latent :: residual)
  | _, .head => image
  | _, .tail boundVar => φ.embed boundVar

/-- Go beneath a source binder the residual does not bind, at its image. -/
def grow (φ : Frame F source residual) {bound : Ty} (image : Val (F.latent :: residual) bound)
    (imagePure : Pure image) : Frame F (bound :: source) residual where
  kept := φ.kept
  into := φ.into
  back := Renaming.skip bound φ.back
  embed := φ.growEmbed image
  embedPure := fun boundVar => by
    cases boundVar with
    | head => exact imagePure
    | tail boundVar => exact φ.embedPure boundVar
  coherent := fun boundVar => φ.coherent boundVar
  stat := φ.stat
  statPure := φ.statPure
  size := φ.size
  known := φ.known

/-- Carry another statistic. -/
def moved (φ : Frame F source residual) (stat : Val residual F.stat) (statPure : Pure stat)
    (size : Option Nat) : Frame F source residual :=
  { φ with stat := stat, statPure := statPure, size := size }

theorem value_cell (φ : Frame F source residual) {bound : Ty} (value : Val residual bound)
    (pure : Pure value) (head : bound.denote base) (ρ : Env base residual) :
    (φ.cell value pure).value (head, ρ) = φ.value ρ :=
  eval_weaken φ.stat _ φ.statPure head ρ

theorem read_cell (φ : Frame F source residual) {bound : Ty} (value : Val residual bound)
    (pure : Pure value) (head : bound.denote base) (ρ : Env base residual)
    (latent : Latent F.element) :
    (φ.cell value pure).read (head, ρ) latent = φ.read ρ latent := by
  apply Env.ext
  intro ty boundVar
  simp only [read, Substitution.eval, Var.get_tabulate]
  exact eval_under (φ.embed boundVar) _ (φ.embedPure boundVar) latent head ρ

theorem value_keep (φ : Frame F source residual) {bound : Ty} (boundType : FirstOrder bound)
    (head : bound.denote base) (ρ : Env base residual) :
    (φ.keep boundType).value (head, ρ) = φ.value ρ :=
  eval_weaken φ.stat _ φ.statPure head ρ

theorem read_keep (φ : Frame F source residual) {bound : Ty} (boundType : FirstOrder bound)
    (head : bound.denote base) (ρ : Env base residual) (latent : Latent F.element) :
    (φ.keep boundType).read (head, ρ) latent = (head, φ.read ρ latent) := by
  apply Env.ext
  intro ty boundVar
  simp only [read, Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      refine (eval_under (φ.embed boundVar) _ (φ.embedPure boundVar) latent head ρ).trans ?_
      exact (Var.get_tabulate base boundVar fun {ty} boundVar =>
        (φ.embed boundVar).eval base (φ.embedPure boundVar) (latent, ρ)).symm

theorem read_grow (φ : Frame F source residual) {bound : Ty}
    (image : Val (F.latent :: residual) bound) (imagePure : Pure image) (ρ : Env base residual)
    (latent : Latent F.element) :
    (φ.grow image imagePure).read ρ latent =
      (image.eval base imagePure (latent, ρ), φ.read ρ latent) := by
  apply Env.ext
  intro ty boundVar
  simp only [read, Substitution.eval, Var.get_tabulate]
  cases boundVar with
  | head => rfl
  | tail boundVar =>
      exact (Var.get_tabulate base boundVar fun {ty} boundVar =>
        (φ.embed boundVar).eval base (φ.embedPure boundVar) (latent, ρ)).symm

theorem Holds.cell {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {bound : Ty} (value : Val residual bound) (pure : Pure value) :
    (φ.cell value pure).Holds (value.eval base pure ρ, ρ) where
  known := ⟨rfl, holds.known⟩
  valid := by
    rw [value_cell]
    exact holds.valid
  sized := by
    rw [value_cell]
    exact holds.sized
  prefixed := by
    intro latent rest short
    rw [value_cell] at short
    rw [read_cell, read_cell]
    exact holds.prefixed latent rest short

theorem Holds.keep {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {bound : Ty} (boundType : FirstOrder bound) (head : bound.denote base) :
    (φ.keep boundType).Holds (head, ρ) where
  known := holds.known
  valid := by
    rw [value_keep]
    exact holds.valid
  sized := by
    rw [value_keep]
    exact holds.sized
  prefixed := by
    intro latent rest short
    rw [value_keep] at short
    rw [read_keep, read_keep, holds.prefixed latent rest short]

theorem Holds.grow {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {bound : Ty} (image : Val (F.latent :: residual) bound) (imagePure : Pure image)
    (imagePrefixed : ∀ latent rest : Latent F.element, latent.length = F.dim (φ.value ρ) →
      image.eval base imagePure (latent ++ rest, ρ) = image.eval base imagePure (latent, ρ)) :
    (φ.grow image imagePure).Holds ρ where
  known := holds.known
  valid := holds.valid
  sized := holds.sized
  prefixed := by
    intro latent rest short
    rw [read_grow, read_grow, imagePrefixed latent rest short, holds.prefixed latent rest short]

theorem Holds.moved {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    (stat : Val residual F.stat) (statPure : Pure stat) (size : Option Nat)
    (valid : F.Valid (stat.eval base statPure ρ))
    (sized : ∀ count, size = some count → F.dim (stat.eval base statPure ρ) = count)
    (grows : F.dim (φ.value ρ) ≤ F.dim (stat.eval base statPure ρ)) :
    (φ.moved stat statPure size).Holds ρ where
  known := holds.known
  valid := valid
  sized := sized
  prefixed := fun latent rest short =>
    holds.read_append latent rest (Nat.le_trans grows (Nat.le_of_eq short.symm))

/-! ### Kept code -/

/-- Read source code as kept code, where it mentions only variables both
programs bind. -/
def strengthen? (φ : Frame F source residual) {judgment : Judgment}
    (c : Phrase source judgment) : Option (Phrase φ.kept judgment) :=
  Ch.Finite.renameOption c (preimage φ.kept φ.back)

/-- Code read as kept code is that code. -/
theorem rename_strengthen (φ : Frame F source residual) {judgment : Judgment}
    {c : Phrase source judgment} {kept : Phrase φ.kept judgment}
    (found : φ.strengthen? c = some kept) : kept.rename φ.back = c :=
  Ch.Finite.rename_of_renameOption c (preimage φ.kept φ.back) φ.back
    (fun boundVar image seen => preimage_sound φ.kept φ.back boundVar image seen) found

/-! ### Reading through a frame -/

/-- A value over the latent and the residual context reads as a source value:
where the frame holds, it is the source value at the source environment. -/
def Reads (φ : Frame F source residual) {ty : Ty} (value : Val source ty)
    (image : Val (F.latent :: residual) ty) : Prop :=
  ∀ (valuePure : Pure value) (imagePure : Pure image) (ρ : Env base residual), φ.Holds ρ →
    ∀ latent : Latent F.element,
      image.eval base imagePure (latent, ρ) = value.eval base valuePure (φ.read ρ latent)

/-- A source value under the images reads as that value. -/
theorem reads_subst (φ : Frame F source residual) {ty : Ty} (value : Val source ty) :
    φ.Reads value (value.subst φ.embed) :=
  fun valuePure imagePure ρ _ latent =>
    Phrase.eval_subst base value φ.embed _ (latent, ρ)
      (Substitution.agrees_eval base φ.embed φ.embedPure (latent, ρ)) valuePure imagePure

/-- Arguments that read as a call's arguments evaluate to them. -/
theorem eval_images (φ : Frame F source residual) {parameters : Ctx}
    {arguments : Substitution parameters source}
    {images : Substitution parameters (F.latent :: residual)}
    (argumentsPure : ∀ {ty : Ty} (boundVar : Var parameters ty), Pure (arguments boundVar))
    (imagesPure : ∀ {ty : Ty} (boundVar : Var parameters ty), Pure (images boundVar))
    (reads : ∀ {ty : Ty} (boundVar : Var parameters ty),
      φ.Reads (arguments boundVar) (images boundVar))
    {ρ : Env base residual} (holds : φ.Holds ρ) (latent : Latent F.element) :
    images.eval base imagesPure (latent, ρ) =
      arguments.eval base argumentsPure (φ.read ρ latent) := by
  apply Env.ext
  intro ty boundVar
  simp only [Substitution.eval, Var.get_tabulate]
  exact reads boundVar (argumentsPure boundVar) (imagesPure boundVar) ρ holds latent

theorem Holds.alias {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {bound : Ty} {value : Val source bound} (valuePure : Pure value)
    {image : Val (F.latent :: residual) bound} (imagePure : Pure image)
    (reads : φ.Reads value image) : (φ.grow image imagePure).Holds ρ :=
  holds.grow image imagePure fun latent rest short => by
    rw [reads valuePure imagePure ρ holds, reads valuePure imagePure ρ holds,
      holds.prefixed latent rest short]

/-- A scrutinee that reads as a left injection evaluates to it. -/
theorem reads_inl {φ : Frame F source residual} {left right : Ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {scrutinee : Val source (.sum left right)}
    (scrutineePure : Pure scrutinee) {image : Val (F.latent :: residual) left}
    (imagePure : Pure image) (reads : φ.Reads scrutinee (.inl image)) {ρ : Env base residual}
    (holds : φ.Holds ρ) (latent : Latent F.element) :
    scrutinee.eval base scrutineePure (φ.read ρ latent) =
      Sum.inl (image.eval base imagePure (latent, ρ)) :=
  (reads scrutineePure (inl_pure leftType rightType imagePure) ρ holds latent).symm

theorem reads_inr {φ : Frame F source residual} {left right : Ty} (leftType : FirstOrder left)
    (rightType : FirstOrder right) {scrutinee : Val source (.sum left right)}
    (scrutineePure : Pure scrutinee) {image : Val (F.latent :: residual) right}
    (imagePure : Pure image) (reads : φ.Reads scrutinee (.inr image)) {ρ : Env base residual}
    (holds : φ.Holds ρ) (latent : Latent F.element) :
    scrutinee.eval base scrutineePure (φ.read ρ latent) =
      Sum.inr (image.eval base imagePure (latent, ρ)) :=
  (reads scrutineePure (inr_pure leftType rightType imagePure) ρ holds latent).symm

theorem Holds.caseLeft {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {left right : Ty} (leftType : FirstOrder left) (rightType : FirstOrder right)
    {scrutinee : Val source (.sum left right)} (scrutineePure : Pure scrutinee)
    {image : Val (F.latent :: residual) left} (imagePure : Pure image)
    (reads : φ.Reads scrutinee (.inl image)) : (φ.grow image imagePure).Holds ρ :=
  holds.grow image imagePure fun latent rest short =>
    Sum.inl.inj (((reads_inl leftType rightType scrutineePure imagePure reads holds
      (latent ++ rest)).symm.trans (congrArg (scrutinee.eval base scrutineePure)
        (holds.prefixed latent rest short))).trans
      (reads_inl leftType rightType scrutineePure imagePure reads holds latent))

theorem Holds.caseRight {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {left right : Ty} (leftType : FirstOrder left) (rightType : FirstOrder right)
    {scrutinee : Val source (.sum left right)} (scrutineePure : Pure scrutinee)
    {image : Val (F.latent :: residual) right} (imagePure : Pure image)
    (reads : φ.Reads scrutinee (.inr image)) : (φ.grow image imagePure).Holds ρ :=
  holds.grow image imagePure fun latent rest short =>
    Sum.inr.inj (((reads_inr leftType rightType scrutineePure imagePure reads holds
      (latent ++ rest)).symm.trans (congrArg (scrutinee.eval base scrutineePure)
        (holds.prefixed latent rest short))).trans
      (reads_inr leftType rightType scrutineePure imagePure reads holds latent))

theorem Holds.restat {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    (stat : Val residual F.stat) (statPure : Pure stat)
    (same : stat.eval base statPure ρ = φ.value ρ) : (φ.moved stat statPure φ.size).Holds ρ :=
  holds.moved stat statPure φ.size (by rw [same]; exact holds.valid)
    (fun count sized => by rw [same]; exact holds.sized count sized)
    (Nat.le_of_eq (congrArg F.dim same).symm)

theorem Holds.score {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    (observation : Val residual F.obs) (observationPure : Pure observation) :
    (φ.moved (F.update φ.stat observation) (F.update_pure φ.statPure observationPure)
      φ.size).Holds ρ := by
  have updated : (F.update φ.stat observation).eval base
      (F.update_pure φ.statPure observationPure) ρ =
      F.updateFn (φ.value ρ) (observation.eval base observationPure ρ) :=
    F.update_eval φ.statPure observationPure ρ
  exact holds.moved _ _ _ (by rw [updated]; exact F.update_summarizes.keeps _ _ holds.valid)
    (fun count sized => by rw [updated, F.dim_update]; exact holds.sized count sized)
    (by rw [updated, F.dim_update]; exact Nat.le_refl _)

/-- A draw the family reads leaves a frame that holds: the statistic moves to
a valid one that is no shorter, and the view reads the latent below it. -/
theorem Holds.draw {φ : Frame F source residual} {ρ : Env base residual} (holds : φ.Holds ρ)
    {head : F.DrawHead} {images : Substitution (F.drawParameters head) (F.latent :: residual)}
    {read : F.Read residual (F.drawResult head)}
    (found : F.readDraw φ.stat φ.size head images = some read) (readPure : read.IsPure) :
    ((φ.moved (F.move φ.stat read) (F.move_pure φ.statPure readPure)
      (read.size φ.size)).grow read.view readPure.view).Holds ρ := by
  cases read with
  | row r view =>
      have moved : (F.move φ.stat (DrawRead.row r view)).eval base
          (F.move_pure φ.statPure readPure) ρ =
          F.extendFn (φ.value ρ) (r.eval base readPure.1 ρ) :=
        F.extend_eval φ.statPure readPure.1 ρ
      exact (holds.moved _ _ _ (by rw [moved]; exact F.extend_summarizes.keeps _ _ holds.valid)
        (fun count sized => by
          rw [moved, F.dim_extend]
          cases known : φ.size with
          | none => rw [DrawRead.size, known] at sized; cases sized
          | some before =>
              rw [DrawRead.size, known] at sized
              cases sized
              rw [holds.sized before known])
        (by rw [moved, F.dim_extend]; exact Nat.le_succ _)).grow view readPure.2
        (fun latent rest short => F.readDraw_row_local found φ.statPure readPure.1 readPure.2 ρ
          latent rest holds.sized (short.trans (congrArg F.dim moved)))
  | block b view =>
      have moved : (F.move φ.stat (DrawRead.block b view)).eval base
          (F.move_pure φ.statPure readPure) ρ =
          F.entryFn (φ.value ρ) (b.eval base readPure.1 ρ) :=
        F.entry_eval φ.statPure readPure.1 ρ
      exact (holds.moved _ _ _ (by rw [moved]; exact F.entry_summarizes.keeps _ _ holds.valid)
        (fun count sized => by cases sized)
        (by rw [moved]; exact F.dim_entry _ _)).grow view readPure.2
        (fun latent rest short => F.readDraw_block_local found φ.statPure readPure.1 readPure.2
          ρ latent rest holds.sized (short.trans (congrArg F.dim moved)))

/-! ### The frame of a whole program -/

/-- The frame of a whole program: every variable is kept and reads itself, and
the statistic is the empty one. -/
def initial (F : Family) {source : Ctx} (e : FirstOrderContext source) :
    Frame F source source where
  kept := source
  into := fun boundVar => boundVar
  back := fun boundVar => boundVar
  embed := fun boundVar => .var (.tail boundVar)
  embedPure := fun boundVar => (e.lookup boundVar).total
  coherent := fun _ => rfl
  stat := F.empty
  statPure := F.empty_pure
  size := some 0
  known := fun _ => True

theorem initial_read {source : Ctx} (e : FirstOrderContext source) (ρ : Env base source)
    (latent : Latent F.element) : (initial F e).read ρ latent = ρ := by
  apply Env.ext
  intro ty boundVar
  simp only [read, Substitution.eval, Var.get_tabulate]
  rfl

theorem initial_holds {source : Ctx} (e : FirstOrderContext source) (ρ : Env base source) :
    (initial F e).Holds ρ := by
  have value : (initial F e).value ρ = F.emptyFn := F.empty_eval ρ
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [value]
    exact F.empty_valid
  · intro count sized
    rw [value, F.empty_dim]
    exact Option.some.inj sized
  · intro latent rest _
    rw [initial_read, initial_read]

/-! ### The source averaged over the latent -/

variable {grade : Grade} {ty : Ty} {e : FirstOrderContext source} {o : FirstOrder ty}
  {p : Code source grade ty}

/-- The source program under the images, over the latent and the residual
context. -/
theorem lowered (φ : Frame F source residual) (e' : FirstOrderContext residual)
    (i : FirstOrderInterpretation e o p) :
    FirstOrderInterpretation (FirstOrderContext.cons F.latentFirstOrder e') o
      (p.subst φ.embed) :=
  ⟨i.interpretable.subst φ.embed fun boundVar => Interpretable.of_pure (φ.embedPure boundVar)⟩

theorem lowered_kernel (φ : Frame F source residual) (e' : FirstOrderContext residual)
    (i : FirstOrderInterpretation e o p) (ρ : Env base residual) (latent : Latent F.element) :
    (φ.lowered e' i).kernel (latent, ρ) = i.kernel (φ.read ρ latent) :=
  FirstOrderInterpretation.kernel_subst_apply (φ.lowered e' i) i φ.embedPure (latent, ρ)

/-- The source's law of a region is a measurable function of the latent. -/
theorem read_measurable (φ : Frame F source residual) (e' : FirstOrderContext residual)
    (i : FirstOrderInterpretation e o p) (ρ : Env base residual) {region : Set (ty.denote base)}
    (regionMeasurable : o.space.Measurable region) :
    ENNRealMeasurable (latentSpace F.elementFirstOrder)
      (fun latent => i.kernel (φ.read ρ latent) region) := by
  have same : (fun latent => i.kernel (φ.read ρ latent) region) =
      fun latent => (φ.lowered e' i).kernel (latent, ρ) region :=
    funext fun latent => by rw [φ.lowered_kernel e' i ρ latent]
  rw [same]
  exact ENNRealMeasurable.comp ((φ.lowered e' i).kernel.measurable regionMeasurable)
    (Space.pair_measurable (MeasurableMap.identity (latentSpace F.elementFirstOrder))
      (MeasurableMap.constant (latentSpace F.elementFirstOrder) e'.space ρ))

/-- The source's law at a residual environment, averaged over the latent's
law at the statistic. -/
noncomputable def averaged (φ : Frame F source residual) (e' : FirstOrderContext residual)
    (i : FirstOrderInterpretation e o p) (ρ : Env base residual) : Measure o.space :=
  (F.relateK (φ.value ρ)).bind ((φ.lowered e' i).kernel.precomp (fun latent => (latent, ρ))
    (Space.pair_measurable (MeasurableMap.identity (latentSpace F.elementFirstOrder))
      (MeasurableMap.constant (latentSpace F.elementFirstOrder) e'.space ρ)))

theorem averaged_apply (φ : Frame F source residual) (e' : FirstOrderContext residual)
    (i : FirstOrderInterpretation e o p) (ρ : Env base residual) {region : Set (ty.denote base)}
    (regionMeasurable : o.space.Measurable region) :
    φ.averaged e' i ρ region =
      lintegral (F.relateK (φ.value ρ)) fun latent => i.kernel (φ.read ρ latent) region := by
  rw [averaged, Measure.bind_apply _ _ regionMeasurable]
  exact congrArg (lintegral (F.relateK (φ.value ρ)))
    (funext fun latent =>
      congrArg (fun law : Measure o.space => law region) (φ.lowered_kernel e' i ρ latent))

/-- A residual interpretation averages a source interpretation: at every
environment where the frame holds, its law of a region is the source's,
integrated over the latent's law at the statistic. -/
def Averages (φ : Frame F source residual) {e' : FirstOrderContext residual}
    {residualGrade : Grade} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o p) (j : FirstOrderInterpretation e' o q) : Prop :=
  ∀ ρ, φ.Holds ρ → ∀ {region : Set (ty.denote base)}, o.space.Measurable region →
    j.kernel ρ region =
      lintegral (F.relateK (φ.value ρ)) fun latent => i.kernel (φ.read ρ latent) region

/-- Kept code has one law in the source at every latent and in the residual. -/
theorem kernel_into (φ : Frame F source residual) (e' : FirstOrderContext residual) {bound : Ty}
    (boundType : FirstOrder bound) {keptGrade : Grade} (c : Code φ.kept keptGrade bound)
    (ic : FirstOrderInterpretation e boundType (c.rename φ.back))
    (jc : FirstOrderInterpretation e' boundType (c.rename φ.into)) (ρ : Env base residual)
    (latent : Latent F.element) :
    ic.kernel (φ.read ρ latent) = jc.kernel ρ := by
  have weakened : FirstOrderInterpretation (FirstOrderContext.cons F.latentFirstOrder e')
      boundType ((c.rename φ.into).rename (Renaming.weaken F.latent)) :=
    ⟨jc.interpretable.rename _⟩
  rw [← lowered_kernel φ e' ic ρ latent, kernel_congr (φ.subst_back c) (φ.lowered e' ic) weakened,
    FirstOrderInterpretation.kernel_rename_apply weakened jc, Renaming.eval_weaken]

/-- A kept value has one value in the source at every latent and in the
residual. -/
theorem value_into (φ : Frame F source residual) {keptType : Ty} (value : Val φ.kept keptType)
    (backPure : Pure (value.rename φ.back)) (intoPure : Pure (value.rename φ.into))
    (ρ : Env base residual) (latent : Latent F.element) :
    (value.rename φ.back).eval base backPure (φ.read ρ latent) =
      (value.rename φ.into).eval base intoPure ρ := by
  have left := congrFun (Phrase.eval_rename base value φ.back backPure) (φ.read ρ latent)
  have right := congrFun (Phrase.eval_rename base value φ.into intoPure) ρ
  simp only [JDen.comap] at left right
  rw [φ.back_read ρ latent] at left
  exact left.trans right.symm

/-! ### Code and values whose image reads no latent -/

/-- Code whose image is a weakened residual phrase, so reads no latent, is
interpretable as that phrase. -/
theorem interpretable_image (φ : Frame F source residual) {judgment : Judgment}
    (c : Phrase source judgment) {image : Phrase residual judgment}
    (same : image.rename (Renaming.weaken F.latent) = c.subst φ.embed) (given : Interpretable c) :
    Interpretable image := by
  have lowered := given.subst φ.embed fun boundVar => Interpretable.of_pure (φ.embedPure boundVar)
  rw [← same] at lowered
  have closed := lowered.subst (Substitution.single (Val.listNil (element := F.element)))
    (SubstitutionInterpretable.single (Interpretable.of_pure
      (show Pure (Val.listNil (context := residual) (element := F.element)) by
        simpa [Ch.Pure, Phrase.admitted] using F.elementFirstOrder.total)))
  have dropped : (image.rename (Renaming.weaken F.latent)).subst
      (Substitution.single (Val.listNil (element := F.element))) = image :=
    Phrase.subst_single_rename image Val.listNil
  rw [dropped] at closed
  exact closed

/-- Code whose image reads no latent has one law in the source at every latent
and at its image. -/
theorem kernel_image (φ : Frame F source residual) (e' : FirstOrderContext residual)
    {bound : Ty} (boundType : FirstOrder bound) {keptGrade : Grade}
    (c : Code source keptGrade bound) {image : Code residual keptGrade bound}
    (same : image.rename (Renaming.weaken F.latent) = c.subst φ.embed)
    (ic : FirstOrderInterpretation e boundType c)
    (jc : FirstOrderInterpretation e' boundType image) (ρ : Env base residual)
    (latent : Latent F.element) :
    ic.kernel (φ.read ρ latent) = jc.kernel ρ := by
  have weakened : FirstOrderInterpretation (FirstOrderContext.cons F.latentFirstOrder e')
      boundType (image.rename (Renaming.weaken F.latent)) :=
    ⟨jc.interpretable.rename _⟩
  rw [← lowered_kernel φ e' ic ρ latent,
    kernel_congr same.symm (φ.lowered e' ic) weakened,
    FirstOrderInterpretation.kernel_rename_apply weakened jc, Renaming.eval_weaken]

/-- A value whose image reads no latent has one value in the source at every
latent and at its image. -/
theorem value_image (φ : Frame F source residual) {valueType : Ty} (value : Val source valueType)
    {image : Val residual valueType}
    (same : image.rename (Renaming.weaken F.latent) = value.subst φ.embed) (valuePure : Pure value)
    (imagePure : Pure image) (ρ : Env base residual) (latent : Latent F.element) :
    value.eval base valuePure (φ.read ρ latent) = image.eval base imagePure ρ := by
  have weakPure : Pure (image.weaken F.latent) := (Phrase.admitted_rename _ _).trans imagePure
  have substituted : Pure (value.subst φ.embed) := by
    rw [← same]
    exact weakPure
  have read := Phrase.eval_subst base value φ.embed _ (latent, ρ)
    (Substitution.agrees_eval base φ.embed φ.embedPure (latent, ρ)) valuePure substituted
  have dropped : ∀ (lowered : Val (F.latent :: residual) valueType)
      (_ : image.weaken F.latent = lowered) (loweredPure : Pure lowered),
      lowered.eval base loweredPure (latent, ρ) = image.eval base imagePure ρ := by
    intro lowered equal loweredPure
    subst equal
    exact eval_weaken image loweredPure imagePure latent ρ
  exact read.symm.trans (dropped _ same substituted)

/-- A value whose image reads no latent, bound in a cell at that image, is
read at the cell's variable. -/
theorem reads_image_cell (φ : Frame F source residual) {bound : Ty} (value : Val source bound)
    {image : Val residual bound} (found : Finite.dropHead? (value.subst φ.embed) = some image)
    (imagePure : Pure image) :
    (φ.cell image imagePure).Reads value (.var (.tail .head)) := by
  intro valuePure cellPure ρ holds latent
  obtain ⟨head, ρ⟩ := ρ
  rw [read_cell]
  exact (show head = image.eval base imagePure ρ ∧ φ.known ρ from holds.known).1.trans
    (φ.value_image value (Finite.weaken_of_dropHead? found) valuePure imagePure ρ latent).symm

end Frame

/-- A witness that a residual program stands for a source program at a frame.
It names the source it derives. -/
inductive Witness (F : Family) : {source residual : Ctx} → {grade residualGrade : Grade} →
    {ty : Ty} → Frame F source residual → Code source grade ty →
    Code residual residualGrade ty → Type where
  /-- A returned value that reads the latent is drawn by the sampler. -/
  | terminal {source residual : Ctx} {ty : Ty} (φ : Frame F source residual)
      (value : Val source ty) (valuePure : Pure value) (image : Val (F.latent :: residual) ty)
      (imagePure : Pure image) (reads : φ.Reads value image) :
      Witness F φ (.ret value) (F.sample φ.stat φ.size image)
  | lift {source residual : Ctx} {ty : Ty} {φ : Frame F source residual}
      {p : Code source .prob ty} {q : Code residual .prob ty} (below : Witness F φ p q) :
      Witness F φ (.lift p) (.lift q)
  /-- Code that reads no latent is kept, and both programs bind its result. -/
  | keep {source residual : Ctx} {ty bound : Ty} {keptGrade grade residualGrade : Grade}
      {φ : Frame F source residual} (boundType : FirstOrder bound)
      (c : Code φ.kept keptGrade bound) {k : Code (bound :: source) grade ty}
      {q : Code (bound :: residual) residualGrade ty}
      (below : Witness F (φ.keep boundType) k q) :
      Witness F φ (.bind (c.rename φ.back) k) (.bind (c.rename φ.into) q)
  /-- A pure value the source binds is read at its image and never bound. -/
  | alias {source residual : Ctx} {ty bound : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (boundType : FirstOrder bound) (value : Val source bound)
      (valuePure : Pure value) (image : Val (F.latent :: residual) bound)
      (imagePure : Pure image) (reads : φ.Reads value image)
      {k : Code (bound :: source) grade ty} {q : Code residual residualGrade ty}
      (below : Witness F (φ.grow image imagePure) k q) :
      Witness F φ (.bind (.ret value) k) q
  /-- A draw the family reads moves the statistic. Its result is read at the
  view. -/
  | draw {source residual : Ctx} {ty : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (head : F.DrawHead)
      (arguments : Substitution (F.drawParameters head) source)
      (argumentsPure : ∀ {ty : Ty} (boundVar : Var (F.drawParameters head) ty),
        Pure (arguments boundVar))
      (images : Substitution (F.drawParameters head) (F.latent :: residual))
      (imagesPure : ∀ {ty : Ty} (boundVar : Var (F.drawParameters head) ty),
        Pure (images boundVar))
      (reads : ∀ {ty : Ty} (boundVar : Var (F.drawParameters head) ty),
        φ.Reads (arguments boundVar) (images boundVar))
      (read : F.Read residual (F.drawResult head))
      (found : F.readDraw φ.stat φ.size head images = some read) (readPure : read.IsPure)
      {k : Code (F.drawResult head :: source) grade ty} {q : Code residual residualGrade ty}
      (below : Witness F ((φ.moved (F.move φ.stat read) (F.move_pure φ.statPure readPure)
        (read.size φ.size)).grow read.view readPure.view) k q) :
      Witness F φ (.bind ((F.drawCallee head).subst arguments) k) q
  /-- A score the family reads becomes the weight at the statistic, and the
  statistic is updated. -/
  | score {source residual : Ctx} {ty : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (head : F.ScoreHead)
      (arguments : Substitution (F.scoreParameters head) source)
      (argumentsPure : ∀ {ty : Ty} (boundVar : Var (F.scoreParameters head) ty),
        Pure (arguments boundVar))
      (images : Substitution (F.scoreParameters head) (F.latent :: residual))
      (imagesPure : ∀ {ty : Ty} (boundVar : Var (F.scoreParameters head) ty),
        Pure (images boundVar))
      (reads : ∀ {ty : Ty} (boundVar : Var (F.scoreParameters head) ty),
        φ.Reads (arguments boundVar) (images boundVar))
      (observation : Val residual F.obs)
      (found : F.readScore φ.stat head images = some observation)
      (observationPure : Pure observation)
      {k : Code (.unit :: source) grade ty} {q : Code (.unit :: residual) residualGrade ty}
      (below : Witness F ((φ.moved (F.update φ.stat observation)
        (F.update_pure φ.statPure observationPure) φ.size).keep FirstOrder.unit) k q) :
      Witness F φ (.bind (.score ((F.scoreCallee head).subst arguments)) k)
        (.bind (.score (F.weight φ.stat observation)) q)
  /-- The residual binds a value of its own. -/
  | cell {source residual : Ctx} {ty bound : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (boundType : FirstOrder bound) (value : Val residual bound)
      (valuePure : Pure value) {p : Code source grade ty}
      {q : Code (bound :: residual) residualGrade ty}
      (below : Witness F (φ.cell value valuePure) p q) :
      Witness F φ p (.bind (.ret value) q)
  /-- The statistic is written another way with the same value. -/
  | restat {source residual : Ctx} {ty : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (stat : Val residual F.stat) (statPure : Pure stat)
      (same : ∀ ρ, φ.Holds ρ → stat.eval base statPure ρ = φ.value ρ)
      {p : Code source grade ty} {q : Code residual residualGrade ty}
      (below : Witness F (φ.moved stat statPure φ.size) p q) :
      Witness F φ p q
  /-- A case split on a kept value is kept, and each branch is derived under
  its binder. -/
  | branch {source residual : Ctx} {ty left right : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (leftType : FirstOrder left) (rightType : FirstOrder right)
      (scrutinee : Val φ.kept (.sum left right)) (scrutineePure : Pure scrutinee)
      {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
      {ql : Code (left :: residual) residualGrade ty}
      {qr : Code (right :: residual) residualGrade ty}
      (onLeft : Witness F (φ.keep leftType) l ql) (onRight : Witness F (φ.keep rightType) r qr) :
      Witness F φ (.sumCases (scrutinee.rename φ.back) l r)
        (.sumCases (scrutinee.rename φ.into) ql qr)
  /-- A case split whose scrutinee reads as a left injection is its left
  branch, with the payload read at its image. -/
  | caseLeft {source residual : Ctx} {ty left right : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (leftType : FirstOrder left) (rightType : FirstOrder right)
      (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
      (image : Val (F.latent :: residual) left) (imagePure : Pure image)
      (reads : φ.Reads scrutinee (.inl image))
      {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
      {q : Code residual residualGrade ty} (below : Witness F (φ.grow image imagePure) l q) :
      Witness F φ (.sumCases scrutinee l r) q
  | caseRight {source residual : Ctx} {ty left right : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (leftType : FirstOrder left) (rightType : FirstOrder right)
      (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
      (image : Val (F.latent :: residual) right) (imagePure : Pure image)
      (reads : φ.Reads scrutinee (.inr image))
      {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
      {q : Code residual residualGrade ty} (below : Witness F (φ.grow image imagePure) r q) :
      Witness F φ (.sumCases scrutinee l r) q
  /-- A bound program that binds is derived as its two steps in turn. -/
  | assoc {source residual : Ctx} {ty first second : Ty}
      {firstGrade secondGrade grade residualGrade : Grade} {φ : Frame F source residual}
      (firstType : FirstOrder first) (secondType : FirstOrder second)
      {a : Code source firstGrade first} {b : Code (first :: source) secondGrade second}
      {k : Code (second :: source) grade ty} {q : Code residual residualGrade ty}
      (below : Witness F φ
        (.bind a (.bind b (k.rename (Renaming.lift (Renaming.weaken first))))) q) :
      Witness F φ (.bind (.bind a b) k) q
  /-- A bound case split is derived as the split with the binding in each
  branch. -/
  | commute {source residual : Ctx} {ty left right bound : Ty}
      {splitGrade grade residualGrade : Grade} {φ : Frame F source residual}
      (leftType : FirstOrder left) (rightType : FirstOrder right) (boundType : FirstOrder bound)
      (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
      {l : Code (left :: source) splitGrade bound} {r : Code (right :: source) splitGrade bound}
      {k : Code (bound :: source) grade ty} {q : Code residual residualGrade ty}
      (below : Witness F φ (.sumCases scrutinee
        (.bind l (k.rename (Renaming.lift (Renaming.weaken left))))
        (.bind r (k.rename (Renaming.lift (Renaming.weaken right))))) q) :
      Witness F φ (.bind (.sumCases scrutinee l r) k) q
  /-- A bound lifted program is derived as the bound program. -/
  | liftLeft {source residual : Ctx} {ty bound : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (boundType : FirstOrder bound)
      {c : Code source .prob bound} {k : Code (bound :: source) grade ty}
      {q : Code residual residualGrade ty} (below : Witness F φ (.bind c k) q) :
      Witness F φ (.bind (.lift c) k) q
  /-- Code whose image reads no latent is kept at that image. -/
  | keepImage {source residual : Ctx} {ty bound : Ty} {keptGrade grade residualGrade : Grade}
      {φ : Frame F source residual} (boundType : FirstOrder bound)
      (c : Code source keptGrade bound) (image : Code residual keptGrade bound)
      (found : Finite.dropHead? (c.subst φ.embed) = some image)
      {k : Code (bound :: source) grade ty} {q : Code (bound :: residual) residualGrade ty}
      (below : Witness F (φ.keep boundType) k q) :
      Witness F φ (.bind c k) (.bind image q)
  /-- A case split whose scrutinee's image reads no latent is kept at that
  image, and each branch is derived under its binder. -/
  | branchImage {source residual : Ctx} {ty left right : Ty} {grade residualGrade : Grade}
      {φ : Frame F source residual} (leftType : FirstOrder left) (rightType : FirstOrder right)
      (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
      (image : Val residual (.sum left right)) (imagePure : Pure image)
      (found : Finite.dropHead? (scrutinee.subst φ.embed) = some image)
      {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
      {ql : Code (left :: residual) residualGrade ty}
      {qr : Code (right :: residual) residualGrade ty}
      (onLeft : Witness F (φ.keep leftType) l ql) (onRight : Witness F (φ.keep rightType) r qr) :
      Witness F φ (.sumCases scrutinee l r) (.sumCases image ql qr)

namespace Witness

open Frame

variable {F : Family} {source residual : Ctx} {ty : Ty} {e : FirstOrderContext source}
  {e' : FirstOrderContext residual} {o : FirstOrder ty} {φ : Frame F source residual}

theorem averages_terminal (φ : Frame F source residual) {value : Val source ty}
    (valuePure : Pure value) {image : Val (F.latent :: residual) ty} (imagePure : Pure image)
    (reads : φ.Reads value image) (i : FirstOrderInterpretation e o (.ret value)) :
    ∃ j : FirstOrderInterpretation e' o (F.sample φ.stat φ.size image), φ.Averages i j := by
  refine ⟨⟨F.sample_interpretable φ.statPure imagePure⟩, fun ρ holds region regionMeasurable => ?_⟩
  rw [F.sample_law φ.statPure imagePure e' o _ ρ holds.valid holds.sized,
    ← Measure.bind_deterministic, Measure.bind_apply _ _ regionMeasurable]
  refine congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => ?_)
  rw [Kernel.deterministic_apply, FirstOrderInterpretation.kernel_ret_eval valuePure i]
  exact congrArg (fun point => Measure.dirac o.space point region)
    (reads valuePure imagePure ρ holds latent)

theorem averages_lift {p : Code source .prob ty} {q : Code residual .prob ty}
    (i : FirstOrderInterpretation e o (.lift p))
    (below : ∃ j : FirstOrderInterpretation e' o q,
      φ.Averages (⟨i.interpretable⟩ : FirstOrderInterpretation e o p) j) :
    ∃ j : FirstOrderInterpretation e' o (.lift q), φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨⟨j.interpretable⟩, fun ρ holds region regionMeasurable => ?_⟩
  rw [FirstOrderInterpretation.kernel_lift_apply]
  refine (averages ρ holds regionMeasurable).trans
    (congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => ?_))
  rw [FirstOrderInterpretation.kernel_lift_apply i]

theorem averages_cell {bound : Ty} {grade residualGrade : Grade} (boundType : FirstOrder bound)
    (value : Val residual bound) (valuePure : Pure value) {p : Code source grade ty}
    {q : Code (bound :: residual) residualGrade ty} (i : FirstOrderInterpretation e o p)
    (below : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons boundType e') o q,
      (φ.cell value valuePure).Averages i j) :
    ∃ j : FirstOrderInterpretation e' o (.bind (.ret value) q), φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨⟨⟨(show Interpretable value from Interpretable.of_pure valuePure),
    j.interpretable⟩⟩,
    fun ρ holds region regionMeasurable => ?_⟩
  rw [FirstOrderInterpretation.kernel_bind_apply boundType,
    FirstOrderInterpretation.kernel_ret_eval valuePure, Measure.dirac_bind, Kernel.precomp_apply]
  refine (averages _ (holds.cell value valuePure) regionMeasurable).trans ?_
  rw [value_cell]
  exact congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => by rw [read_cell])

theorem averages_restat {grade residualGrade : Grade} (stat : Val residual F.stat)
    (statPure : Pure stat) (same : ∀ ρ, φ.Holds ρ → stat.eval base statPure ρ = φ.value ρ)
    {p : Code source grade ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o p)
    (below : ∃ j : FirstOrderInterpretation e' o q,
      (φ.moved stat statPure φ.size).Averages i j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨j, fun ρ holds region regionMeasurable => ?_⟩
  have moved : (φ.moved stat statPure φ.size).Holds ρ :=
    holds.restat stat statPure (same ρ holds)
  refine (averages ρ moved regionMeasurable).trans ?_
  show lintegral (F.relateK (stat.eval base statPure ρ)) _ = _
  rw [same ρ holds]
  rfl

theorem averages_alias {bound : Ty} {grade residualGrade : Grade} (boundType : FirstOrder bound)
    (value : Val source bound) (valuePure : Pure value) (image : Val (F.latent :: residual) bound)
    (imagePure : Pure image) (reads : φ.Reads value image)
    {k : Code (bound :: source) grade ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind (.ret value) k))
    (below : ∃ j : FirstOrderInterpretation e' o q, (φ.grow image imagePure).Averages
      (⟨i.interpretable.2⟩ : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k)
      j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨j, fun ρ holds region regionMeasurable => ?_⟩
  have grown : (φ.grow image imagePure).Holds ρ := holds.alias valuePure imagePure reads
  refine (averages ρ grown regionMeasurable).trans
    (congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => ?_))
  rw [read_grow, reads valuePure imagePure ρ holds latent,
    FirstOrderInterpretation.kernel_bind_apply boundType i,
    FirstOrderInterpretation.kernel_ret_eval valuePure, Measure.dirac_bind, Kernel.precomp_apply]

/-- Under a kept binder the residual averages the source at each bound value. -/
theorem averages_under {bound : Ty} {grade residualGrade : Grade} (boundType : FirstOrder bound)
    {k : Code (bound :: source) grade ty} {q : Code (bound :: residual) residualGrade ty}
    {ik : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k}
    {j : FirstOrderInterpretation (FirstOrderContext.cons boundType e') o q}
    (averages : (φ.keep boundType).Averages ik j) {ρ : Env base residual} (holds : φ.Holds ρ)
    (head : bound.denote base) {region : Set (ty.denote base)}
    (regionMeasurable : o.space.Measurable region) :
    j.kernel (head, ρ) region =
      lintegral (F.relateK (φ.value ρ)) fun latent => ik.kernel (head, φ.read ρ latent) region :=
  (averages (head, ρ) (holds.keep boundType head) regionMeasurable).trans (by
    rw [value_keep]
    exact congrArg (lintegral (F.relateK (φ.value ρ)))
      (funext fun latent => by rw [read_keep]))

/-- Kept code at an image that reads no latent: the residual averages the
source as for kept code. -/
theorem averages_keepImage {bound : Ty} {keptGrade grade residualGrade : Grade}
    (boundType : FirstOrder bound) (c : Code source keptGrade bound)
    (image : Code residual keptGrade bound)
    (same : image.rename (Renaming.weaken F.latent) = c.subst φ.embed)
    {k : Code (bound :: source) grade ty} {q : Code (bound :: residual) residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind c k))
    (below : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons boundType e') o q,
      (φ.keep boundType).Averages
        (⟨i.interpretable.2⟩ : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k)
        j) :
    ∃ j : FirstOrderInterpretation e' o (.bind image q), φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  let ik : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k :=
    ⟨i.interpretable.2⟩
  have jc : FirstOrderInterpretation e' boundType image :=
    ⟨φ.interpretable_image c same i.interpretable.1⟩
  refine ⟨⟨⟨jc.interpretable, j.interpretable⟩⟩, fun ρ holds region regionMeasurable => ?_⟩
  have inner : ∀ head, j.kernel (head, ρ) region =
      lintegral (F.relateK (φ.value ρ)) fun latent => ik.kernel (head, φ.read ρ latent) region :=
    fun head => (averages (head, ρ) (holds.keep boundType head) regionMeasurable).trans (by
      rw [value_keep]
      exact congrArg (lintegral (F.relateK (φ.value ρ)))
        (funext fun latent => by rw [read_keep]))
  have outer : ∀ latent, i.kernel (φ.read ρ latent) region =
      lintegral (jc.kernel ρ) fun head => ik.kernel (head, φ.read ρ latent) region :=
    fun latent => by
      rw [FirstOrderInterpretation.kernel_bind_apply boundType i,
        Measure.bind_apply _ _ regionMeasurable, φ.kernel_image e' boundType c same _ jc ρ latent]
      rfl
  have joint : ENNRealMeasurable (Space.product boundType.space (latentSpace F.elementFirstOrder))
      (fun pair => ik.kernel (pair.1, φ.read ρ pair.2) region) := by
    have same : (fun pair : bound.denote base × Latent F.element =>
          ik.kernel (pair.1, φ.read ρ pair.2) region) =
        fun pair => ((φ.keep boundType).lowered (FirstOrderContext.cons boundType e') ik).kernel
          (pair.2, pair.1, ρ) region :=
      funext fun pair => by
        rw [(φ.keep boundType).lowered_kernel (FirstOrderContext.cons boundType e') ik
          (pair.1, ρ) pair.2, read_keep]
    rw [same]
    exact ENNRealMeasurable.comp
      (((φ.keep boundType).lowered (FirstOrderContext.cons boundType e') ik).kernel.measurable
        regionMeasurable)
      (Space.pair_measurable
        (Space.second_measurable boundType.space (latentSpace F.elementFirstOrder))
        (Space.pair_measurable
          (Space.first_measurable boundType.space (latentSpace F.elementFirstOrder))
          (MeasurableMap.constant
            (Space.product boundType.space (latentSpace F.elementFirstOrder)) e'.space ρ)))
  rw [FirstOrderInterpretation.kernel_bind_apply boundType,
    Measure.bind_apply _ _ regionMeasurable]
  refine Eq.trans (congrArg (lintegral (jc.kernel ρ)) (funext fun head => inner head)) ?_
  refine Eq.trans (lintegral_lintegral_swap (jc.kernel ρ) (F.relateK (φ.value ρ))
    (jc.kernel_isSFinite.measure ρ)
    (Measure.SFinite.ofFinite (F.relateK_probability _ holds.valid).to_finite) joint) ?_
  exact congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => (outer latent).symm)

theorem averages_keep {bound : Ty} {keptGrade grade residualGrade : Grade}
    (boundType : FirstOrder bound) (c : Code φ.kept keptGrade bound)
    {k : Code (bound :: source) grade ty} {q : Code (bound :: residual) residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind (c.rename φ.back) k))
    (below : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons boundType e') o q,
      (φ.keep boundType).Averages
        (⟨i.interpretable.2⟩ : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k)
        j) :
    ∃ j : FirstOrderInterpretation e' o (.bind (c.rename φ.into) q), φ.Averages i j :=
  averages_keepImage boundType (c.rename φ.back) (c.rename φ.into) (φ.subst_back c).symm i below

/-- A kept split at an image that reads no latent. -/
theorem averages_branchImage {left right : Ty} {grade residualGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
    (image : Val residual (.sum left right)) (imagePure : Pure image)
    (same : image.rename (Renaming.weaken F.latent) = scrutinee.subst φ.embed)
    {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
    {ql : Code (left :: residual) residualGrade ty}
    {qr : Code (right :: residual) residualGrade ty}
    (i : FirstOrderInterpretation e o (.sumCases scrutinee l r))
    (onLeft : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons leftType e') o ql,
      (φ.keep leftType).Averages
        (⟨i.interpretable.2.1⟩ : FirstOrderInterpretation (FirstOrderContext.cons leftType e) o l)
        j)
    (onRight : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons rightType e') o qr,
      (φ.keep rightType).Averages
        (⟨i.interpretable.2.2⟩ :
          FirstOrderInterpretation (FirstOrderContext.cons rightType e) o r)
        j) :
    ∃ j : FirstOrderInterpretation e' o (.sumCases image ql qr),
      φ.Averages i j := by
  obtain ⟨jl, averagesLeft⟩ := onLeft
  obtain ⟨jr, averagesRight⟩ := onRight
  have j : FirstOrderInterpretation e' o (.sumCases image ql qr) :=
    ⟨⟨φ.interpretable_image scrutinee same i.interpretable.1, jl.interpretable, jr.interpretable⟩⟩
  refine ⟨j, fun ρ holds region regionMeasurable => ?_⟩
  have split : ∀ latent, i.kernel (φ.read ρ latent) =
      Sum.elim
        (fun value => (⟨i.interpretable.2.1⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons leftType e) o l).kernel (value, φ.read ρ latent))
        (fun value => (⟨i.interpretable.2.2⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons rightType e) o r).kernel (value, φ.read ρ latent))
        (image.eval base imagePure ρ) :=
    fun latent => (FirstOrderInterpretation.kernel_sumCases_apply leftType rightType i _ _
      scrutineePure (φ.read ρ latent)).trans
      (congrArg (Sum.elim _ _) (φ.value_image scrutinee same scrutineePure imagePure ρ latent))
  rw [FirstOrderInterpretation.kernel_sumCases_apply leftType rightType j jl jr imagePure ρ]
  refine Eq.trans ?_ (congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent =>
    (congrArg (fun law : Measure o.space => law region) (split latent)).symm))
  generalize image.eval base imagePure ρ = taken
  cases taken with
  | inl value =>
      exact averages_under (e := e) (e' := e') leftType averagesLeft holds value
        regionMeasurable
  | inr value =>
      exact averages_under (e := e) (e' := e') rightType averagesRight holds value
        regionMeasurable

theorem averages_branch {left right : Ty} {grade residualGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : Val φ.kept (.sum left right)) (scrutineePure : Pure scrutinee)
    {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
    {ql : Code (left :: residual) residualGrade ty}
    {qr : Code (right :: residual) residualGrade ty}
    (i : FirstOrderInterpretation e o (.sumCases (scrutinee.rename φ.back) l r))
    (onLeft : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons leftType e') o ql,
      (φ.keep leftType).Averages
        (⟨i.interpretable.2.1⟩ : FirstOrderInterpretation (FirstOrderContext.cons leftType e) o l)
        j)
    (onRight : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons rightType e') o qr,
      (φ.keep rightType).Averages
        (⟨i.interpretable.2.2⟩ :
          FirstOrderInterpretation (FirstOrderContext.cons rightType e) o r)
        j) :
    ∃ j : FirstOrderInterpretation e' o (.sumCases (scrutinee.rename φ.into) ql qr),
      φ.Averages i j :=
  averages_branchImage leftType rightType (scrutinee.rename φ.back)
    ((Phrase.admitted_rename _ _).trans scrutineePure) (scrutinee.rename φ.into)
    ((Phrase.admitted_rename _ _).trans scrutineePure) (φ.subst_back scrutinee).symm i onLeft
    onRight

theorem averages_caseLeft {left right : Ty} {grade residualGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
    (image : Val (F.latent :: residual) left) (imagePure : Pure image)
    (reads : φ.Reads scrutinee (.inl image))
    {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
    {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.sumCases scrutinee l r))
    (below : ∃ j : FirstOrderInterpretation e' o q, (φ.grow image imagePure).Averages
      (⟨i.interpretable.2.1⟩ : FirstOrderInterpretation (FirstOrderContext.cons leftType e) o l)
      j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨j, fun ρ holds region regionMeasurable => ?_⟩
  refine (averages ρ (holds.caseLeft leftType rightType scrutineePure imagePure reads)
    regionMeasurable).trans
    (congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => ?_))
  rw [read_grow]
  exact (congrArg (fun law : Measure o.space => law region)
    ((FirstOrderInterpretation.kernel_sumCases_apply leftType rightType i ⟨i.interpretable.2.1⟩
      ⟨i.interpretable.2.2⟩ scrutineePure (φ.read ρ latent)).trans
      (congrArg (Sum.elim _ _)
        (reads_inl leftType rightType scrutineePure imagePure reads holds latent)))).symm

theorem averages_caseRight {left right : Ty} {grade residualGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right)
    (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
    (image : Val (F.latent :: residual) right) (imagePure : Pure image)
    (reads : φ.Reads scrutinee (.inr image))
    {l : Code (left :: source) grade ty} {r : Code (right :: source) grade ty}
    {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.sumCases scrutinee l r))
    (below : ∃ j : FirstOrderInterpretation e' o q, (φ.grow image imagePure).Averages
      (⟨i.interpretable.2.2⟩ : FirstOrderInterpretation (FirstOrderContext.cons rightType e) o r)
      j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨j, fun ρ holds region regionMeasurable => ?_⟩
  refine (averages ρ (holds.caseRight leftType rightType scrutineePure imagePure reads)
    regionMeasurable).trans
    (congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => ?_))
  rw [read_grow]
  exact (congrArg (fun law : Measure o.space => law region)
    ((FirstOrderInterpretation.kernel_sumCases_apply leftType rightType i ⟨i.interpretable.2.1⟩
      ⟨i.interpretable.2.2⟩ scrutineePure (φ.read ρ latent)).trans
      (congrArg (Sum.elim _ _)
        (reads_inr leftType rightType scrutineePure imagePure reads holds latent)))).symm

/-- A source with the same kernel is averaged by the same residual. -/
theorem averages_of_kernel {grade grade' residualGrade : Grade} {p : Code source grade ty}
    {p' : Code source grade' ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o p) (i' : FirstOrderInterpretation e o p')
    (same : ∀ env, i.kernel env = i'.kernel env)
    (below : ∃ j : FirstOrderInterpretation e' o q, φ.Averages i' j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨j, fun ρ holds region regionMeasurable => (averages ρ holds regionMeasurable).trans
    (congrArg (lintegral (F.relateK (φ.value ρ))) (funext fun latent => ?_))⟩
  rw [same]

theorem averages_assoc {first second : Ty} {firstGrade secondGrade grade residualGrade : Grade}
    (firstType : FirstOrder first) (secondType : FirstOrder second)
    {a : Code source firstGrade first} {b : Code (first :: source) secondGrade second}
    {k : Code (second :: source) grade ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind (.bind a b) k))
    (below : ∀ i' : FirstOrderInterpretation e o
        (.bind a (.bind b (k.rename (Renaming.lift (Renaming.weaken first))))),
      ∃ j : FirstOrderInterpretation e' o q, φ.Averages i' j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j :=
  have i' : FirstOrderInterpretation e o
      (.bind a (.bind b (k.rename (Renaming.lift (Renaming.weaken first))))) :=
    ⟨⟨i.interpretable.1.1, i.interpretable.1.2,
      Interpretable.rename (phrase := k) i.interpretable.2 _⟩⟩
  averages_of_kernel i i' (kernel_assoc firstType secondType i i') (below i')

theorem averages_commute {left right bound : Ty} {splitGrade grade residualGrade : Grade}
    (leftType : FirstOrder left) (rightType : FirstOrder right) (boundType : FirstOrder bound)
    (scrutinee : Val source (.sum left right)) (scrutineePure : Pure scrutinee)
    {l : Code (left :: source) splitGrade bound} {r : Code (right :: source) splitGrade bound}
    {k : Code (bound :: source) grade ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind (.sumCases scrutinee l r) k))
    (below : ∀ i' : FirstOrderInterpretation e o (.sumCases scrutinee
        (.bind l (k.rename (Renaming.lift (Renaming.weaken left))))
        (.bind r (k.rename (Renaming.lift (Renaming.weaken right))))),
      ∃ j : FirstOrderInterpretation e' o q, φ.Averages i' j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j :=
  have i' : FirstOrderInterpretation e o (.sumCases scrutinee
      (.bind l (k.rename (Renaming.lift (Renaming.weaken left))))
      (.bind r (k.rename (Renaming.lift (Renaming.weaken right))))) :=
    ⟨⟨i.interpretable.1.1,
      ⟨i.interpretable.1.2.1, Interpretable.rename (phrase := k) i.interpretable.2 _⟩,
      ⟨i.interpretable.1.2.2, Interpretable.rename (phrase := k) i.interpretable.2 _⟩⟩⟩
  averages_of_kernel i i'
    (kernel_commute leftType rightType boundType scrutineePure i i') (below i')

theorem averages_liftLeft {bound : Ty} {grade residualGrade : Grade}
    (boundType : FirstOrder bound) {c : Code source .prob bound}
    {k : Code (bound :: source) grade ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind (.lift c) k))
    (below : ∀ i' : FirstOrderInterpretation e o (.bind c k),
      ∃ j : FirstOrderInterpretation e' o q, φ.Averages i' j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j :=
  have i' : FirstOrderInterpretation e o (.bind c k) :=
    ⟨⟨i.interpretable.1, i.interpretable.2⟩⟩
  averages_of_kernel i i' (kernel_liftLeft boundType i i') (below i')

/-- One step of the latent that the family summarizes with weight one: the
source binds the step's result, and the residual reads it at the view. -/
theorem average_step {bound : Ty} {grade residualGrade : Grade} (boundType : FirstOrder bound)
    {first : Code source .prob bound} {k : Code (bound :: source) grade ty}
    {q : Code residual residualGrade ty} (i : FirstOrderInterpretation e o (.bind first k))
    (stat : Val residual F.stat) (statPure : Pure stat) (size : Option Nat)
    (view : Val (F.latent :: residual) bound) (viewPure : Pure view)
    (j : FirstOrderInterpretation e' o q)
    (averages : ((φ.moved stat statPure size).grow view viewPure).Averages
      (⟨i.interpretable.2⟩ : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k)
      j)
    {ρ : Env base residual} (holds : φ.Holds ρ)
    (step : Kernel (latentSpace F.elementFirstOrder) (latentSpace F.elementFirstOrder))
    (law : (F.relateK (φ.value ρ)).bind step = F.relateK (stat.eval base statPure ρ))
    (appends : ∀ latent, (step latent).AE fun grown => ∃ rest, grown = latent ++ rest)
    (stepReads : ∀ latent : Latent F.element, latent.length = F.dim (φ.value ρ) →
      (step latent).map (readAt view viewPure ρ)
          (readAt_measurable F.elementFirstOrder e' boundType view viewPure ρ) =
        (⟨i.interpretable.1⟩ : FirstOrderInterpretation e boundType first).kernel
          (φ.read ρ latent))
    (grown : ((φ.moved stat statPure size).grow view viewPure).Holds ρ)
    {region : Set (ty.denote base)} (regionMeasurable : o.space.Measurable region) :
    j.kernel ρ region =
      lintegral (F.relateK (φ.value ρ)) fun latent => i.kernel (φ.read ρ latent) region := by
  let ik : FirstOrderInterpretation (FirstOrderContext.cons boundType e) o k :=
    ⟨i.interpretable.2⟩
  have through : ENNRealMeasurable (latentSpace F.elementFirstOrder)
      (fun latent => ik.kernel (view.eval base viewPure (latent, ρ), φ.read ρ latent) region) := by
    have same : (fun latent =>
          ik.kernel (view.eval base viewPure (latent, ρ), φ.read ρ latent) region) =
        fun latent => ik.kernel
          (((φ.moved stat statPure size).grow view viewPure).read ρ latent) region :=
      funext fun latent => by
        rw [read_grow]
        rfl
    exact (congrArg (ENNRealMeasurable (latentSpace F.elementFirstOrder)) same).mpr
      (read_measurable _ e' ik ρ regionMeasurable)
  refine (averages ρ grown regionMeasurable).trans ?_
  refine Eq.trans (congrArg (lintegral (F.relateK (stat.eval base statPure ρ)))
    (funext fun latent => by rw [read_grow])) ?_
  rw [← law]
  refine (lintegral_step through ?_).symm
  refine (F.relateK_length _ holds.valid).mono fun latent short => ?_
  rw [FirstOrderInterpretation.kernel_bind_apply boundType i,
    Measure.bind_apply _ _ regionMeasurable, ← stepReads latent short]
  refine (lintegral_map _ _ _ ?_).trans ?_
  · exact Kernel.measurable _ regionMeasurable
  refine lintegral_congr_ae ((appends latent).mono fun grownLatent appended => ?_)
  obtain ⟨rest, appended⟩ := appended
  subst appended
  show _ = ik.kernel
    (view.eval base viewPure (latent ++ rest, ρ), φ.read ρ (latent ++ rest)) region
  rw [holds.prefixed latent rest short]
  rfl

theorem averages_draw {grade residualGrade : Grade} (head : F.DrawHead)
    (arguments : Substitution (F.drawParameters head) source)
    (argumentsPure : ∀ {ty : Ty} (boundVar : Var (F.drawParameters head) ty),
      Pure (arguments boundVar))
    (images : Substitution (F.drawParameters head) (F.latent :: residual))
    (imagesPure : ∀ {ty : Ty} (boundVar : Var (F.drawParameters head) ty),
      Pure (images boundVar))
    (reads : ∀ {ty : Ty} (boundVar : Var (F.drawParameters head) ty),
      φ.Reads (arguments boundVar) (images boundVar))
    (read : F.Read residual (F.drawResult head))
    (found : F.readDraw φ.stat φ.size head images = some read) (readPure : read.IsPure)
    {k : Code (F.drawResult head :: source) grade ty} {q : Code residual residualGrade ty}
    (i : FirstOrderInterpretation e o (.bind ((F.drawCallee head).subst arguments) k))
    (below : ∃ j : FirstOrderInterpretation e' o q,
      ((φ.moved (F.move φ.stat read) (F.move_pure φ.statPure readPure)
        (read.size φ.size)).grow read.view readPure.view).Averages
        (⟨i.interpretable.2⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons (F.drawResultFirstOrder head) e) o k) j) :
    ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  refine ⟨j, fun ρ holds region regionMeasurable => ?_⟩
  have callee : ∀ latent : Latent F.element,
      (⟨F.drawCallee_interpretable head⟩ : FirstOrderInterpretation
        (F.drawParametersFirstOrder head) (F.drawResultFirstOrder head)
        (F.drawCallee head)).kernel (images.eval base imagesPure (latent, ρ)) =
      (⟨i.interpretable.1⟩ : FirstOrderInterpretation e (F.drawResultFirstOrder head)
        ((F.drawCallee head).subst arguments)).kernel (φ.read ρ latent) :=
    fun latent => by
      rw [φ.eval_images argumentsPure imagesPure reads holds latent]
      exact (FirstOrderInterpretation.kernel_subst_apply _ _ argumentsPure _).symm
  cases read with
  | row r view =>
      have moved : (F.move φ.stat (DrawRead.row r view)).eval base
          (F.move_pure φ.statPure readPure) ρ =
          F.extendFn (φ.value ρ) (r.eval base readPure.1 ρ) :=
        F.extend_eval φ.statPure readPure.1 ρ
      refine average_step (F.drawResultFirstOrder head) i _ _ _ view readPure.2 j averages holds
        (F.rowDraw (r.eval base readPure.1 ρ))
        ((F.extend_summarizes.law _ _ holds.valid).trans
          ((Measure.one_smul _).trans (congrArg F.relateK moved.symm)))
        (F.rowDraw_prefix _)
        (fun latent short => (F.readDraw_row found φ.statPure readPure.1 readPure.2 imagesPure e'
          ρ latent holds.valid holds.sized short).trans (callee latent))
        (holds.draw found readPure) regionMeasurable
  | block b view =>
      have moved : (F.move φ.stat (DrawRead.block b view)).eval base
          (F.move_pure φ.statPure readPure) ρ =
          F.entryFn (φ.value ρ) (b.eval base readPure.1 ρ) :=
        F.entry_eval φ.statPure readPure.1 ρ
      refine average_step (F.drawResultFirstOrder head) i _ _ _ view readPure.2 j averages holds
        (F.blockDraw (b.eval base readPure.1 ρ))
        ((F.entry_summarizes.law _ _ holds.valid).trans
          ((Measure.one_smul _).trans (congrArg F.relateK moved.symm)))
        (F.blockDraw_prefix _)
        (fun latent short => (F.readDraw_block found φ.statPure readPure.1 readPure.2 imagesPure
          e' ρ latent holds.valid holds.sized short).trans (callee latent))
        (holds.draw found readPure) regionMeasurable

theorem averages_score {grade residualGrade : Grade} (head : F.ScoreHead)
    (arguments : Substitution (F.scoreParameters head) source)
    (argumentsPure : ∀ {ty : Ty} (boundVar : Var (F.scoreParameters head) ty),
      Pure (arguments boundVar))
    (images : Substitution (F.scoreParameters head) (F.latent :: residual))
    (imagesPure : ∀ {ty : Ty} (boundVar : Var (F.scoreParameters head) ty),
      Pure (images boundVar))
    (reads : ∀ {ty : Ty} (boundVar : Var (F.scoreParameters head) ty),
      φ.Reads (arguments boundVar) (images boundVar))
    (observation : Val residual F.obs)
    (found : F.readScore φ.stat head images = some observation)
    (observationPure : Pure observation)
    {k : Code (.unit :: source) grade ty} {q : Code (.unit :: residual) residualGrade ty}
    (i : FirstOrderInterpretation e o
      (.bind (.score ((F.scoreCallee head).subst arguments)) k))
    (below : ∃ j : FirstOrderInterpretation (FirstOrderContext.cons FirstOrder.unit e') o q,
      ((φ.moved (F.update φ.stat observation) (F.update_pure φ.statPure observationPure)
        φ.size).keep FirstOrder.unit).Averages
        (⟨i.interpretable.2⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons FirstOrder.unit e) o k) j) :
    ∃ j : FirstOrderInterpretation e' o (.bind (.score (F.weight φ.stat observation)) q),
      φ.Averages i j := by
  obtain ⟨j, averages⟩ := below
  let ik : FirstOrderInterpretation (FirstOrderContext.cons FirstOrder.unit e) o k :=
    ⟨i.interpretable.2⟩
  have weightPure : Pure (F.weight φ.stat observation) :=
    F.weight_pure φ.statPure observationPure
  have scorePure : Pure ((F.scoreCallee head).subst arguments) :=
    Ch.HigherOrder.Supported.subst (F.scoreCallee_pure head) arguments
      (Ch.HigherOrder.SubstitutionSupported.of_pure argumentsPure)
  refine ⟨⟨⟨(show Interpretable (F.weight φ.stat observation) from
      Interpretable.of_pure weightPure), j.interpretable⟩⟩,
    fun ρ holds region regionMeasurable => ?_⟩
  have updated : (F.update φ.stat observation).eval base
      (F.update_pure φ.statPure observationPure) ρ =
      F.updateFn (φ.value ρ) (observation.eval base observationPure ρ) :=
    F.update_eval φ.statPure observationPure ρ
  have moved : (φ.moved (F.update φ.stat observation)
      (F.update_pure φ.statPure observationPure) φ.size).Holds ρ :=
    holds.score observation observationPure
  have through : ENNRealMeasurable (latentSpace F.elementFirstOrder)
      (fun latent => ik.kernel ((), φ.read ρ latent) region) := by
    have same : (fun latent => ik.kernel ((), φ.read ρ latent) region) =
        fun latent => ik.kernel ((φ.keep FirstOrder.unit).read ((), ρ) latent) region :=
      funext fun latent => by rw [read_keep]
    rw [same]
    exact read_measurable _ (FirstOrderContext.cons FirstOrder.unit e') ik ((), ρ)
      regionMeasurable
  have source : (F.relateK (φ.value ρ)).AE fun latent =>
      i.kernel (φ.read ρ latent) region =
        lintegral (F.observe (observation.eval base observationPure ρ) latent)
          (fun latent => ik.kernel ((), φ.read ρ latent) region) :=
    (F.relateK_length _ holds.valid).mono fun latent short => by
      have scored : ((F.scoreCallee head).subst arguments).eval base scorePure (φ.read ρ latent) =
          (F.scoreCallee head).eval base (F.scoreCallee_pure head)
            (images.eval base imagesPure (latent, ρ)) := by
        rw [φ.eval_images argumentsPure imagesPure reads holds latent]
        exact Phrase.eval_subst base (F.scoreCallee head) arguments _ (φ.read ρ latent)
          (Substitution.agrees_eval base arguments argumentsPure (φ.read ρ latent))
          (F.scoreCallee_pure head) scorePure
      rw [FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit i,
        FirstOrderInterpretation.kernel_score_apply _ scorePure, Measure.smul_bind,
        Measure.dirac_bind, Measure.smul_apply_measurable _ _ regionMeasurable,
        Kernel.precomp_apply, scored,
        F.readScore_law found φ.statPure observationPure imagesPure ρ latent holds.valid short,
        F.observe_apply, lintegral_smul_measure, lintegral_dirac _ _ through]
  rw [FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit,
    FirstOrderInterpretation.kernel_score_apply _ weightPure, Measure.smul_bind,
    Measure.dirac_bind, Measure.smul_apply_measurable _ _ regionMeasurable, Kernel.precomp_apply,
    F.weight_eval φ.statPure observationPure ρ,
    averages ((), ρ) (moved.keep FirstOrder.unit ()) regionMeasurable, value_keep,
    lintegral_step through source, F.update_summarizes.law _ _ holds.valid,
    lintegral_smul_measure]
  refine congrArg (ENNReal.mul _) ?_
  show lintegral (F.relateK ((F.update φ.stat observation).eval base
    (F.update_pure φ.statPure observationPure) ρ)) _ = _
  rw [updated]
  exact congrArg (lintegral _) (funext fun latent => by
    rw [read_keep]
    rfl)

/-- The residual has an interpretation that averages the source's. -/
theorem averages {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) :
    ∀ (e : FirstOrderContext source) (e' : FirstOrderContext residual) (o : FirstOrder ty)
      (i : FirstOrderInterpretation e o p),
      ∃ j : FirstOrderInterpretation e' o q, φ.Averages i j := by
  induction w with
  | terminal φ value valuePure image imagePure reads =>
      intro e e' o i
      exact averages_terminal φ valuePure imagePure reads i
  | lift below ih =>
      intro e e' o i
      exact averages_lift i (ih e e' o ⟨i.interpretable⟩)
  | keep boundType c below ih =>
      intro e e' o i
      exact averages_keep boundType c i (ih _ _ o ⟨i.interpretable.2⟩)
  | keepImage boundType c image found below ih =>
      intro e e' o i
      exact averages_keepImage boundType c image (Finite.weaken_of_dropHead? found) i (ih _ _ o ⟨i.interpretable.2⟩)
  | alias boundType value valuePure image imagePure reads below ih =>
      intro e e' o i
      exact averages_alias boundType value valuePure image imagePure reads i
        (ih _ e' o ⟨i.interpretable.2⟩)
  | draw head arguments argumentsPure images imagesPure reads read found readPure below ih =>
      intro e e' o i
      exact averages_draw head arguments argumentsPure images imagesPure reads read found
        readPure i (ih _ e' o ⟨i.interpretable.2⟩)
  | score head arguments argumentsPure images imagesPure reads observation found
      observationPure below ih =>
      intro e e' o i
      exact averages_score head arguments argumentsPure images imagesPure reads observation
        found observationPure i (ih _ _ o ⟨i.interpretable.2⟩)
  | cell boundType value valuePure below ih =>
      intro e e' o i
      exact averages_cell boundType value valuePure i (ih e _ o i)
  | restat stat statPure same below ih =>
      intro e e' o i
      exact averages_restat stat statPure same i (ih e e' o i)
  | branch leftType rightType scrutinee scrutineePure onLeft onRight ihLeft ihRight =>
      intro e e' o i
      exact averages_branch leftType rightType scrutinee scrutineePure i
        (ihLeft _ _ o ⟨i.interpretable.2.1⟩) (ihRight _ _ o ⟨i.interpretable.2.2⟩)
  | branchImage leftType rightType scrutinee scrutineePure image imagePure found onLeft onRight
      ihLeft ihRight =>
      intro e e' o i
      exact averages_branchImage leftType rightType scrutinee scrutineePure image imagePure
        (Finite.weaken_of_dropHead? found) i
        (ihLeft _ _ o ⟨i.interpretable.2.1⟩) (ihRight _ _ o ⟨i.interpretable.2.2⟩)
  | caseLeft leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      intro e e' o i
      exact averages_caseLeft leftType rightType scrutinee scrutineePure image imagePure reads i
        (ih _ e' o ⟨i.interpretable.2.1⟩)
  | caseRight leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      intro e e' o i
      exact averages_caseRight leftType rightType scrutinee scrutineePure image imagePure reads i
        (ih _ e' o ⟨i.interpretable.2.2⟩)
  | assoc firstType secondType below ih =>
      intro e e' o i
      exact averages_assoc firstType secondType i (ih e e' o)
  | commute leftType rightType boundType scrutinee scrutineePure below ih =>
      intro e e' o i
      exact averages_commute leftType rightType boundType scrutinee scrutineePure i (ih e e' o)
  | liftLeft boundType below ih =>
      intro e e' o i
      exact averages_liftLeft boundType i (ih e e' o)

/-- The residual of an interpretable source is interpretable, with no premise
on any environment. -/
theorem interpretable {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) :
    Interpretable p → Interpretable q := by
  induction w with
  | terminal φ value valuePure image imagePure reads =>
      intro _
      exact F.sample_interpretable φ.statPure imagePure
  | lift below ih =>
      intro given
      exact ih given
  | keep boundType c below ih =>
      intro given
      exact ⟨Frame.interpretable_into _ c given.1, ih given.2⟩
  | keepImage boundType c image found below ih =>
      intro given
      exact ⟨Frame.interpretable_image _ c (Finite.weaken_of_dropHead? found) given.1, ih given.2⟩
  | alias boundType value valuePure image imagePure reads below ih =>
      intro given
      exact ih given.2
  | draw head arguments argumentsPure images imagesPure reads read found readPure below ih =>
      intro given
      exact ih given.2
  | score head arguments argumentsPure images imagesPure reads observation found
      observationPure below ih =>
      intro given
      exact ⟨Interpretable.of_pure (judgment := .val .nnreal)
        (F.weight_pure (Frame.statPure _) observationPure), ih given.2⟩
  | cell boundType value valuePure below ih =>
      intro given
      exact ⟨Interpretable.of_pure (judgment := .val _) valuePure, ih given⟩
  | restat stat statPure same below ih =>
      intro given
      exact ih given
  | branch leftType rightType scrutinee scrutineePure onLeft onRight ihLeft ihRight =>
      intro given
      exact ⟨Frame.interpretable_into _ scrutinee given.1, ihLeft given.2.1, ihRight given.2.2⟩
  | branchImage leftType rightType scrutinee scrutineePure image imagePure found onLeft onRight
      ihLeft ihRight =>
      intro given
      exact ⟨Frame.interpretable_image _ scrutinee (Finite.weaken_of_dropHead? found)
        given.1, ihLeft given.2.1, ihRight given.2.2⟩
  | caseLeft leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      intro given
      exact ih given.2.1
  | caseRight leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      intro given
      exact ih given.2.2
  | assoc firstType secondType below ih =>
      intro given
      exact ih ⟨given.1.1, given.1.2, Interpretable.rename given.2 _⟩
  | commute leftType rightType boundType scrutinee scrutineePure below ih =>
      intro given
      exact ih ⟨given.1.1, ⟨given.1.2.1, Interpretable.rename given.2 _⟩,
        ⟨given.1.2.2, Interpretable.rename given.2 _⟩⟩
  | liftLeft boundType below ih =>
      intro given
      exact ih ⟨given.1, given.2⟩

/-- Any interpretation of the residual has the averaged source's law where the
frame holds. -/
theorem kernel_eq {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q)
    (i : FirstOrderInterpretation e o p) (j : FirstOrderInterpretation e' o q)
    (ρ : Env base residual) (holds : φ.Holds ρ) : j.kernel ρ = φ.averaged e' i ρ := by
  obtain ⟨_, averages⟩ := w.averages e e' o i
  refine Measure.ext fun region regionMeasurable => ?_
  exact (averages ρ holds regionMeasurable).trans
    (φ.averaged_apply e' i ρ regionMeasurable).symm

/-- A witness is sound. The residual has an interpretation whose law, at every
environment where the frame holds, is the source's law averaged over the
latent's law at the statistic. -/
@[trust_claim] theorem sound {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) (e : FirstOrderContext source)
    (e' : FirstOrderContext residual) (o : FirstOrder ty)
    (i : FirstOrderInterpretation e o p) :
    ∃ j : FirstOrderInterpretation e' o q, ∀ ρ, φ.Holds ρ → j.kernel ρ = φ.averaged e' i ρ :=
  ⟨⟨w.interpretable i.interpretable⟩, fun ρ holds => w.kernel_eq i _ ρ holds⟩

/-- At the frame of a whole program the residual has the source's law. -/
@[trust_claim] theorem sound_initial {grade residualGrade : Grade} (e : FirstOrderContext source)
    {p : Code source grade ty} {q : Code source residualGrade ty}
    (w : Witness F (Frame.initial F e) p q) (o : FirstOrder ty)
    (i : FirstOrderInterpretation e o p) :
    ∃ j : FirstOrderInterpretation e o q, ∀ ρ, j.kernel ρ = i.kernel ρ := by
  obtain ⟨j, averages⟩ := w.averages e e o i
  refine ⟨j, fun ρ => Measure.ext fun region regionMeasurable => ?_⟩
  have value : (Frame.initial F e).value ρ = F.emptyFn := F.empty_eval ρ
  rw [averages ρ (Frame.initial_holds e ρ) regionMeasurable, value, F.relateK_empty,
    lintegral_dirac _ _ ((Frame.initial F e).read_measurable e i ρ regionMeasurable),
    Frame.initial_read e ρ]

/-! ### The collapsed residual: its weight and its sampler -/

/-- The residual keeps no code: it is weights, cells and the sampler. -/
def collapsed : {source residual : Ctx} → {grade residualGrade : Grade} → {ty : Ty} →
    {φ : Frame F source residual} → {p : Code source grade ty} →
    {q : Code residual residualGrade ty} → (w : Witness F φ p q) → Bool
  | _, _, _, _, _, _, _, _, .terminal .. => true
  | _, _, _, _, _, _, _, _, .lift below => below.collapsed
  | _, _, _, _, _, _, _, _, .keep .. => false
  | _, _, _, _, _, _, _, _, .keepImage .. => false
  | _, _, _, _, _, _, _, _, .alias (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .draw (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .score (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .cell (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .restat (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .branch (onLeft := onLeft) (onRight := onRight) .. =>
      onLeft.collapsed && onRight.collapsed
  | _, _, _, _, _, _, _, _, .branchImage (onLeft := onLeft) (onRight := onRight) .. =>
      onLeft.collapsed && onRight.collapsed
  | _, _, _, _, _, _, _, _, .caseLeft (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .caseRight (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .assoc (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .commute (below := below) .. => below.collapsed
  | _, _, _, _, _, _, _, _, .liftLeft (below := below) .. => below.collapsed

/-- The product of the residual's weights. -/
noncomputable def mass : {source residual : Ctx} → {grade residualGrade : Grade} → {ty : Ty} →
    {φ : Frame F source residual} → {p : Code source grade ty} →
    {q : Code residual residualGrade ty} → (w : Witness F φ p q) →
    Env base residual → ENNReal
  | _, _, _, _, _, _, _, _, .terminal .. => fun _ => ENNReal.one
  | _, _, _, _, _, _, _, _, .lift below => below.mass
  | _, _, _, _, _, _, _, _, .keep .. => fun _ => ENNReal.one
  | _, _, _, _, _, _, _, _, .keepImage .. => fun _ => ENNReal.one
  | _, _, _, _, _, _, _, _, .alias (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .draw (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .score (φ := φ) (observation := observation) (observationPure := observationPure)
      (below := below) .. => fun ρ =>
      ENNReal.mul (ENNReal.finite ((F.weight φ.stat observation).eval base
        (F.weight_pure φ.statPure observationPure) ρ)) (below.mass ((), ρ))
  | _, _, _, _, _, _, _, _, .cell (value := value) (valuePure := valuePure) (below := below) .. =>
      fun ρ =>
      below.mass (value.eval base valuePure ρ, ρ)
  | _, _, _, _, _, _, _, _, .restat (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .branch (φ := φ) (scrutinee := scrutinee)
      (scrutineePure := scrutineePure) (onLeft := onLeft) (onRight := onRight) .. => fun ρ =>
      Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
        ((scrutinee.rename φ.into).eval base
          ((Phrase.admitted_rename _ _).trans scrutineePure) ρ)
  | _, _, _, _, _, _, _, _, .branchImage (image := image) (imagePure := imagePure)
      (onLeft := onLeft) (onRight := onRight) .. => fun ρ =>
      Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
        (image.eval base imagePure ρ)
  | _, _, _, _, _, _, _, _, .caseLeft (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .caseRight (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .assoc (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .commute (below := below) .. => below.mass
  | _, _, _, _, _, _, _, _, .liftLeft (below := below) .. => below.mass

/-- The residual without its weights: the cells and the sampler. -/
def sampler : {source residual : Ctx} → {grade residualGrade : Grade} → {ty : Ty} →
    {φ : Frame F source residual} → {p : Code source grade ty} →
    {q : Code residual residualGrade ty} → (w : Witness F φ p q) →
    w.collapsed = true → Code residual .prob ty
  | _, _, _, _, _, _, _, _, .terminal φ _ _ image _ _ => fun _ => F.sample φ.stat φ.size image
  | _, _, _, _, _, _, _, _, .lift below => fun collapsed => below.sampler collapsed
  | _, _, _, _, _, _, _, _, .keep .. => fun collapsed => (Bool.false_ne_true collapsed).elim
  | _, _, _, _, _, _, _, _, .keepImage .. => fun collapsed => (Bool.false_ne_true collapsed).elim
  | _, _, _, _, _, _, _, _, .alias (below := below) .. => fun collapsed => below.sampler collapsed
  | _, _, _, _, _, _, _, _, .draw (below := below) .. => fun collapsed => below.sampler collapsed
  | _, _, _, _, _, _, _, _, .score (below := below) .. => fun collapsed =>
      .bind (.ret .unit) (below.sampler collapsed)
  | _, _, _, _, _, _, _, _, .cell (value := value) (below := below) .. => fun collapsed =>
      .bind (.ret value) (below.sampler collapsed)
  | _, _, _, _, _, _, _, _, .restat (below := below) .. => fun collapsed => below.sampler collapsed
  | _, _, _, _, _, _, _, _, .branch (φ := φ) (scrutinee := scrutinee) (onLeft := onLeft)
      (onRight := onRight) .. => fun collapsed =>
      .sumCases (scrutinee.rename φ.into)
        (onLeft.sampler (Bool.and_eq_true_iff.mp collapsed).1)
        (onRight.sampler (Bool.and_eq_true_iff.mp collapsed).2)
  | _, _, _, _, _, _, _, _, .branchImage (image := image) (onLeft := onLeft)
      (onRight := onRight) .. => fun collapsed =>
      .sumCases image
        (onLeft.sampler (Bool.and_eq_true_iff.mp collapsed).1)
        (onRight.sampler (Bool.and_eq_true_iff.mp collapsed).2)
  | _, _, _, _, _, _, _, _, .caseLeft (below := below) .. => fun collapsed =>
      below.sampler collapsed
  | _, _, _, _, _, _, _, _, .caseRight (below := below) .. => fun collapsed =>
      below.sampler collapsed
  | _, _, _, _, _, _, _, _, .assoc (below := below) .. => fun collapsed =>
      below.sampler collapsed
  | _, _, _, _, _, _, _, _, .commute (below := below) .. => fun collapsed =>
      below.sampler collapsed
  | _, _, _, _, _, _, _, _, .liftLeft (below := below) .. => fun collapsed =>
      below.sampler collapsed

/-- The product of the residual's weights as a value: each weight as the
residual scores it, and each cell as one redex. -/
def evidence : {source residual : Ctx} → {grade residualGrade : Grade} → {ty : Ty} →
    {φ : Frame F source residual} → {p : Code source grade ty} →
    {q : Code residual residualGrade ty} → (w : Witness F φ p q) →
    w.collapsed = true → Val residual .nnreal
  | _, _, _, _, _, _, _, _, .terminal .. => fun _ => .nnrat 1
  | _, _, _, _, _, _, _, _, .lift below => fun collapsed => below.evidence collapsed
  | _, _, _, _, _, _, _, _, .keep .. => fun collapsed => (Bool.false_ne_true collapsed).elim
  | _, _, _, _, _, _, _, _, .keepImage .. => fun collapsed => (Bool.false_ne_true collapsed).elim
  | _, _, _, _, _, _, _, _, .alias (below := below) .. => fun collapsed => below.evidence collapsed
  | _, _, _, _, _, _, _, _, .draw (below := below) .. => fun collapsed => below.evidence collapsed
  | _, _, _, _, _, _, _, _, .score (φ := φ) (observation := observation) (below := below) .. =>
      fun collapsed =>
      .nnrealMul (F.weight φ.stat observation) (.app (.lam (below.evidence collapsed)) .unit)
  | _, _, _, _, _, _, _, _, .cell (value := value) (below := below) .. => fun collapsed =>
      .app (.lam (below.evidence collapsed)) value
  | _, _, _, _, _, _, _, _, .restat (below := below) .. => fun collapsed => below.evidence collapsed
  | _, _, _, _, _, _, _, _, .branch (φ := φ) (scrutinee := scrutinee) (onLeft := onLeft)
      (onRight := onRight) .. => fun collapsed =>
      .valueSumCases (scrutinee.rename φ.into)
        (onLeft.evidence (Bool.and_eq_true_iff.mp collapsed).1)
        (onRight.evidence (Bool.and_eq_true_iff.mp collapsed).2)
  | _, _, _, _, _, _, _, _, .branchImage (image := image) (onLeft := onLeft)
      (onRight := onRight) .. => fun collapsed =>
      .valueSumCases image
        (onLeft.evidence (Bool.and_eq_true_iff.mp collapsed).1)
        (onRight.evidence (Bool.and_eq_true_iff.mp collapsed).2)
  | _, _, _, _, _, _, _, _, .caseLeft (below := below) .. => fun collapsed =>
      below.evidence collapsed
  | _, _, _, _, _, _, _, _, .caseRight (below := below) .. => fun collapsed =>
      below.evidence collapsed
  | _, _, _, _, _, _, _, _, .assoc (below := below) .. => fun collapsed =>
      below.evidence collapsed
  | _, _, _, _, _, _, _, _, .commute (below := below) .. => fun collapsed =>
      below.evidence collapsed
  | _, _, _, _, _, _, _, _, .liftLeft (below := below) .. => fun collapsed =>
      below.evidence collapsed

/-- A redex of a pure body at a pure argument is pure at first-order types. -/
theorem redex_pure {context : Ctx} {argument result : Ty}
    {body : Val (argument :: context) result} {value : Val context argument}
    (argumentType : FirstOrder argument) (resultType : FirstOrder result) (bodyPure : Pure body)
    (valuePure : Pure value) : Pure (Phrase.app (.lam body) value) :=
  Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨argumentType.total,
      Bool.and_eq_true_iff.mpr ⟨resultType.total, bodyPure⟩⟩, valuePure⟩

/-- The body of a pure redex is pure. -/
theorem redex_body {context : Ctx} {argument result : Ty}
    {body : Val (argument :: context) result} {value : Val context argument}
    (pure : Pure (Phrase.app (.lam body) value)) : Pure body :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pure).1).2).2

theorem evidence_pure {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) :
    ∀ collapsed : w.collapsed = true, Pure (w.evidence collapsed) := by
  induction w with
  | terminal φ value valuePure image imagePure reads =>
      intro _
      rfl
  | lift below ih => exact ih
  | keep boundType c below ih =>
      intro collapsed
      exact (Bool.false_ne_true collapsed).elim
  | keepImage boundType c image found below ih =>
      intro collapsed
      exact (Bool.false_ne_true collapsed).elim
  | alias boundType value valuePure image imagePure reads below ih => exact ih
  | draw head arguments argumentsPure images imagesPure reads read found readPure below ih =>
      exact ih
  | score head arguments argumentsPure images imagesPure reads observation found
      observationPure below ih =>
      intro collapsed
      exact Bool.and_eq_true_iff.mpr ⟨F.weight_pure (Frame.statPure _) observationPure,
        redex_pure FirstOrder.unit FirstOrder.nnreal (ih collapsed) rfl⟩
  | cell boundType value valuePure below ih =>
      intro collapsed
      exact redex_pure boundType FirstOrder.nnreal (ih collapsed) valuePure
  | restat stat statPure same below ih => exact ih
  | branch leftType rightType scrutinee scrutineePure onLeft onRight ihLeft ihRight =>
      intro collapsed
      exact Bool.and_eq_true_iff.mpr ⟨(Phrase.admitted_rename _ _).trans scrutineePure,
        Bool.and_eq_true_iff.mpr ⟨ihLeft (Bool.and_eq_true_iff.mp collapsed).1,
          ihRight (Bool.and_eq_true_iff.mp collapsed).2⟩⟩
  | branchImage leftType rightType scrutinee scrutineePure image imagePure found onLeft onRight
      ihLeft ihRight =>
      intro collapsed
      exact Bool.and_eq_true_iff.mpr ⟨imagePure,
        Bool.and_eq_true_iff.mpr ⟨ihLeft (Bool.and_eq_true_iff.mp collapsed).1,
          ihRight (Bool.and_eq_true_iff.mp collapsed).2⟩⟩
  | caseLeft leftType rightType scrutinee scrutineePure image imagePure reads below ih => exact ih
  | caseRight leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      exact ih
  | assoc firstType secondType below ih => exact ih
  | commute leftType rightType boundType scrutinee scrutineePure below ih => exact ih
  | liftLeft boundType below ih => exact ih

/-- The evidence evaluates to the mass. -/
theorem evidence_eval {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) :
    ∀ (collapsed : w.collapsed = true) (pure : Pure (w.evidence collapsed))
      (ρ : Env base residual),
      ENNReal.finite ((w.evidence collapsed).eval base pure ρ) = w.mass ρ := by
  induction w with
  | terminal φ value valuePure image imagePure reads =>
      intro _ _ _
      exact Problib.Probability.NNRat.toENNReal_one
  | lift below ih => exact ih
  | keep boundType c below ih =>
      intro collapsed
      exact (Bool.false_ne_true collapsed).elim
  | keepImage boundType c image found below ih =>
      intro collapsed
      exact (Bool.false_ne_true collapsed).elim
  | alias boundType value valuePure image imagePure reads below ih => exact ih
  | draw head arguments argumentsPure images imagesPure reads read found readPure below ih =>
      exact ih
  | score head arguments argumentsPure images imagesPure reads observation found
      observationPure below ih =>
      intro collapsed pure ρ
      refine Eq.trans (ENNReal.finite_mul_finite _ _).symm ?_
      exact congrArg (ENNReal.mul _)
        (ih collapsed (redex_body (Bool.and_eq_true_iff.mp pure).2) ((), ρ))
  | cell boundType value valuePure below ih =>
      intro collapsed pure ρ
      exact ih collapsed (redex_body pure)
        (value.eval base valuePure ρ, ρ)
  | restat stat statPure same below ih => exact ih
  | @branch source residual ty left right grade residualGrade φ leftType rightType scrutinee
      scrutineePure l r ql qr onLeft onRight ihLeft ihRight =>
      intro collapsed pure ρ
      have halves := Bool.and_eq_true_iff.mp collapsed
      have parts := Bool.and_eq_true_iff.mp pure
      have sides := Bool.and_eq_true_iff.mp parts.2
      refine Eq.trans (congrArg ENNReal.finite
        (eval_valueSumCases _ _ _ pure parts.1 sides.1 sides.2 ρ)) ?_
      show ENNReal.finite (Sum.elim _ _ ((scrutinee.rename φ.into).eval base parts.1 ρ)) =
        Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
          ((scrutinee.rename φ.into).eval base parts.1 ρ)
      generalize (scrutinee.rename φ.into).eval base parts.1 ρ = taken
      cases taken with
      | inl value => exact ihLeft halves.1 sides.1 (value, ρ)
      | inr value => exact ihRight halves.2 sides.2 (value, ρ)
  | @branchImage source residual ty left right grade residualGrade φ leftType rightType
      scrutinee scrutineePure image imagePure found l r ql qr onLeft onRight ihLeft ihRight =>
      intro collapsed pure ρ
      have halves := Bool.and_eq_true_iff.mp collapsed
      have parts := Bool.and_eq_true_iff.mp pure
      have sides := Bool.and_eq_true_iff.mp parts.2
      refine Eq.trans (congrArg ENNReal.finite
        (eval_valueSumCases _ _ _ pure parts.1 sides.1 sides.2 ρ)) ?_
      show ENNReal.finite (Sum.elim _ _ (image.eval base parts.1 ρ)) =
        Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
          (image.eval base parts.1 ρ)
      generalize image.eval base parts.1 ρ = taken
      cases taken with
      | inl value => exact ihLeft halves.1 sides.1 (value, ρ)
      | inr value => exact ihRight halves.2 sides.2 (value, ρ)
  | caseLeft leftType rightType scrutinee scrutineePure image imagePure reads below ih => exact ih
  | caseRight leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      exact ih
  | assoc firstType secondType below ih => exact ih
  | commute leftType rightType boundType scrutinee scrutineePure below ih => exact ih
  | liftLeft boundType below ih => exact ih

/-- A collapsed residual's law is its mass times its sampler's law. -/
@[trust_claim] theorem collapsed_law {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) :
    ∀ (collapsed : w.collapsed = true) (e' : FirstOrderContext residual) (o : FirstOrder ty)
      (j : FirstOrderInterpretation e' o q)
      (sampled : FirstOrderInterpretation e' o (w.sampler collapsed)) (ρ : Env base residual),
      j.kernel ρ = Measure.smul (w.mass ρ) (sampled.kernel ρ) := by
  induction w with
  | terminal φ value valuePure image imagePure reads =>
      intro _ e' o j sampled ρ
      exact (Measure.one_smul _).symm
  | lift below ih =>
      intro collapsed e' o j sampled ρ
      rw [FirstOrderInterpretation.kernel_lift_apply j]
      exact ih collapsed e' o ⟨j.interpretable⟩ sampled ρ
  | keep boundType c below ih =>
      intro collapsed
      exact (Bool.false_ne_true collapsed).elim
  | keepImage boundType c image found below ih =>
      intro collapsed
      exact (Bool.false_ne_true collapsed).elim
  | alias boundType value valuePure image imagePure reads below ih => exact ih
  | draw head arguments argumentsPure images imagesPure reads read found readPure below ih =>
      exact ih
  | @score source residual ty grade residualGrade φ head arguments argumentsPure images
      imagesPure reads observation found observationPure k q below ih =>
      intro collapsed e' o j sampled ρ
      have left : j.kernel ρ = Measure.smul
          (ENNReal.finite ((F.weight φ.stat observation).eval base
            (F.weight_pure φ.statPure observationPure) ρ))
          ((⟨j.interpretable.2⟩ : FirstOrderInterpretation
            (FirstOrderContext.cons FirstOrder.unit e') o _).kernel ((), ρ)) := by
        rw [FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit j,
          FirstOrderInterpretation.kernel_score_apply _
            (F.weight_pure φ.statPure observationPure),
          Measure.smul_bind, Measure.dirac_bind]
        rfl
      have right : sampled.kernel ρ = (⟨sampled.interpretable.2⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons FirstOrder.unit e') o (below.sampler collapsed)).kernel
          ((), ρ) := by
        refine (FirstOrderInterpretation.kernel_bind_apply FirstOrder.unit
          (source := Code.ret Val.unit) (body := below.sampler collapsed) sampled ρ).trans ?_
        rw [FirstOrderInterpretation.kernel_ret_eval (rfl : Pure Val.unit), Measure.dirac_bind]
        rfl
      rw [left, right, ih collapsed _ o ⟨j.interpretable.2⟩ ⟨sampled.interpretable.2⟩ ((), ρ),
        Measure.smul_smul]
      rfl
  | cell boundType value valuePure below ih =>
      intro collapsed e' o j sampled ρ
      have left : j.kernel ρ = (⟨j.interpretable.2⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons boundType e') o _).kernel (value.eval base valuePure ρ, ρ) := by
        rw [FirstOrderInterpretation.kernel_bind_apply boundType j,
          FirstOrderInterpretation.kernel_ret_eval valuePure, Measure.dirac_bind]
        rfl
      have right : sampled.kernel ρ = (⟨sampled.interpretable.2⟩ : FirstOrderInterpretation
          (FirstOrderContext.cons boundType e') o (below.sampler collapsed)).kernel
          (value.eval base valuePure ρ, ρ) := by
        refine (FirstOrderInterpretation.kernel_bind_apply boundType
          (source := Code.ret value) (body := below.sampler collapsed) sampled ρ).trans ?_
        rw [FirstOrderInterpretation.kernel_ret_eval valuePure, Measure.dirac_bind]
        rfl
      rw [left, right]
      exact ih collapsed _ o ⟨j.interpretable.2⟩ ⟨sampled.interpretable.2⟩ _
  | restat stat statPure same below ih => exact ih
  | @branch source residual ty left right grade residualGrade φ leftType rightType scrutinee
      scrutineePure l r ql qr onLeft onRight ihLeft ihRight =>
      intro collapsed e' o j sampled ρ
      have halves := Bool.and_eq_true_iff.mp collapsed
      have intoPure : Pure (scrutinee.rename φ.into) :=
        (Phrase.admitted_rename _ _).trans scrutineePure
      have left := FirstOrderInterpretation.kernel_sumCases_apply leftType rightType j
        ⟨j.interpretable.2.1⟩ ⟨j.interpretable.2.2⟩ intoPure ρ
      have right := FirstOrderInterpretation.kernel_sumCases_apply leftType rightType
        (scrutinee := scrutinee.rename φ.into) (first := onLeft.sampler halves.1)
        (second := onRight.sampler halves.2) sampled ⟨sampled.interpretable.2.1⟩
        ⟨sampled.interpretable.2.2⟩ intoPure ρ
      refine left.trans (Eq.trans ?_ (congrArg (Measure.smul _) right.symm))
      show Sum.elim _ _ ((scrutinee.rename φ.into).eval base intoPure ρ) =
        Measure.smul
          (Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
            ((scrutinee.rename φ.into).eval base intoPure ρ))
          (Sum.elim _ _ ((scrutinee.rename φ.into).eval base intoPure ρ))
      generalize (scrutinee.rename φ.into).eval base intoPure ρ = taken
      cases taken with
      | inl value =>
          exact ihLeft halves.1 _ o ⟨j.interpretable.2.1⟩ ⟨sampled.interpretable.2.1⟩ (value, ρ)
      | inr value =>
          exact ihRight halves.2 _ o ⟨j.interpretable.2.2⟩ ⟨sampled.interpretable.2.2⟩ (value, ρ)
  | @branchImage source residual ty left right grade residualGrade φ leftType rightType
      scrutinee scrutineePure image imagePure found l r ql qr onLeft onRight ihLeft ihRight =>
      intro collapsed e' o j sampled ρ
      have halves := Bool.and_eq_true_iff.mp collapsed
      have left := FirstOrderInterpretation.kernel_sumCases_apply leftType rightType j
        ⟨j.interpretable.2.1⟩ ⟨j.interpretable.2.2⟩ imagePure ρ
      have right := FirstOrderInterpretation.kernel_sumCases_apply leftType rightType
        (scrutinee := image) (first := onLeft.sampler halves.1)
        (second := onRight.sampler halves.2) sampled ⟨sampled.interpretable.2.1⟩
        ⟨sampled.interpretable.2.2⟩ imagePure ρ
      refine left.trans (Eq.trans ?_ (congrArg (Measure.smul _) right.symm))
      show Sum.elim _ _ (image.eval base imagePure ρ) =
        Measure.smul
          (Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
            (image.eval base imagePure ρ))
          (Sum.elim _ _ (image.eval base imagePure ρ))
      generalize image.eval base imagePure ρ = taken
      cases taken with
      | inl value =>
          exact ihLeft halves.1 _ o ⟨j.interpretable.2.1⟩ ⟨sampled.interpretable.2.1⟩ (value, ρ)
      | inr value =>
          exact ihRight halves.2 _ o ⟨j.interpretable.2.2⟩ ⟨sampled.interpretable.2.2⟩ (value, ρ)
  | caseLeft leftType rightType scrutinee scrutineePure image imagePure reads below ih => exact ih
  | caseRight leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      exact ih
  | assoc firstType secondType below ih => exact ih
  | commute leftType rightType boundType scrutinee scrutineePure below ih => exact ih
  | liftLeft boundType below ih => exact ih

/-- The mass is positive where the frame holds. -/
theorem mass_ne_zero {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) :
    ∀ ρ : Env base residual, φ.Holds ρ → w.mass ρ ≠ ENNReal.zero := by
  induction w with
  | terminal φ value valuePure image imagePure reads =>
      intro _ _
      exact ENNReal.one_ne_zero
  | lift below ih => exact ih
  | keep boundType c below ih =>
      intro _ _
      exact ENNReal.one_ne_zero
  | keepImage boundType c image found below ih =>
      intro _ _
      exact ENNReal.one_ne_zero
  | alias boundType value valuePure image imagePure reads below ih =>
      intro ρ holds
      exact ih ρ (holds.alias valuePure imagePure reads)
  | draw head arguments argumentsPure images imagesPure reads read found readPure below ih =>
      intro ρ holds
      exact ih ρ (holds.draw found readPure)
  | score head arguments argumentsPure images imagesPure reads observation found
      observationPure below ih =>
      intro ρ holds zero
      rcases ENNReal.mul_eq_zero_iff.mp zero with weightZero | restZero
      · exact F.weight_positive _ _ holds.valid
          ((F.weight_eval (Frame.statPure _) observationPure ρ).symm.trans
            (ENNReal.finite_injective weightZero))
      · exact ih ((), ρ) ((holds.score observation observationPure).keep FirstOrder.unit ())
          restZero
  | cell boundType value valuePure below ih =>
      intro ρ holds
      exact ih _ (holds.cell value valuePure)
  | restat stat statPure same below ih =>
      intro ρ holds
      exact ih ρ (holds.restat stat statPure (same ρ holds))
  | @branch source residual ty left right grade residualGrade φ leftType rightType scrutinee
      scrutineePure l r ql qr onLeft onRight ihLeft ihRight =>
      intro ρ holds
      have intoPure : Pure (scrutinee.rename φ.into) :=
        (Phrase.admitted_rename _ _).trans scrutineePure
      show Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
        ((scrutinee.rename φ.into).eval base intoPure ρ) ≠ ENNReal.zero
      generalize (scrutinee.rename φ.into).eval base intoPure ρ = taken
      cases taken with
      | inl value => exact ihLeft (value, ρ) (holds.keep leftType value)
      | inr value => exact ihRight (value, ρ) (holds.keep rightType value)
  | @branchImage source residual ty left right grade residualGrade φ leftType rightType
      scrutinee scrutineePure image imagePure found l r ql qr onLeft onRight ihLeft ihRight =>
      intro ρ holds
      show Sum.elim (fun value => onLeft.mass (value, ρ)) (fun value => onRight.mass (value, ρ))
        (image.eval base imagePure ρ) ≠ ENNReal.zero
      generalize image.eval base imagePure ρ = taken
      cases taken with
      | inl value => exact ihLeft (value, ρ) (holds.keep leftType value)
      | inr value => exact ihRight (value, ρ) (holds.keep rightType value)
  | caseLeft leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      intro ρ holds
      exact ih ρ (holds.caseLeft leftType rightType scrutineePure imagePure reads)
  | caseRight leftType rightType scrutinee scrutineePure image imagePure reads below ih =>
      intro ρ holds
      exact ih ρ (holds.caseRight leftType rightType scrutineePure imagePure reads)
  | assoc firstType secondType below ih => exact ih
  | commute leftType rightType boundType scrutinee scrutineePure below ih => exact ih
  | liftLeft boundType below ih => exact ih

/-- A collapsed residual's mass is finite. -/
theorem mass_ne_top {grade residualGrade : Grade} {p : Code source grade ty}
    {q : Code residual residualGrade ty} (w : Witness F φ p q) (collapsed : w.collapsed = true)
    (ρ : Env base residual) : w.mass ρ ≠ ENNReal.top := by
  rw [← w.evidence_eval collapsed (w.evidence_pure collapsed) ρ]
  exact ENNReal.finite_ne_top _

end Witness

end RePPL.Ag.Elimination
