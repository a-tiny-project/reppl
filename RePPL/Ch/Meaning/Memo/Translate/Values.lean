module

public import RePPL.Ch.Meaning.Memo.Translate.Purity

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

def castValue {source target : Ty} (same : source = target) :
    (Space.Types.space source).Carrier → (Space.Types.space target).Carrier :=
  Eq.mp (congrArg (fun ty => (Space.Types.space ty).Carrier) same)

def Values.stableOr (carried : Carried) {ty : Ty} (latent : Latent Effect ty)
    (fallback : Hom (Sound.TableSpace carried) (Space.Types.space ty) →
      (Space.Types.space (Latent.passing carried.store latent)).Carrier →
      (Sound.StoreSpace carried.store).Carrier → Prop)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (target : (Space.Types.space (Latent.passing carried.store latent)).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) : Prop :=
  if stable : latent.stable = true then
    source = Hom.constant _ _ (castValue (Latent.passing_of_stable carried.store latent stable) target)
  else fallback source target store

noncomputable def Values.applyFamily {carried : Carried} {argument answer : Space.{0, 0} SFinite.realSource}
    (function : Hom (Sound.TableSpace carried) (Space.exponential argument answer))
    (value : Hom (Sound.TableSpace carried) argument) : Hom (Sound.TableSpace carried) answer :=
  Hom.comp (Space.evaluate argument answer) (Space.pair function value)

def Values (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store)) :
    (ty : Ty) → (latent : Latent Effect ty) →
      Hom (Sound.TableSpace carried) (Space.Types.space ty) →
      (Space.Types.space (Latent.passing carried.store latent)).Carrier →
      (Sound.StoreSpace carried.store).Carrier → Prop
  | .unit, _, source, target, _ => source = Hom.constant _ _ target
  | .bool, _, source, target, _ => source = Hom.constant _ _ target
  | .atom, _, source, target, _ => source = Hom.constant _ _ target
  | .nat, _, source, target, _ => source = Hom.constant _ _ target
  | .real _, _, source, target, _ => source = Hom.constant _ _ target
  | .index _, _, source, target, _ => source = Hom.constant _ _ target
  | .data .., _, source, target, _ => source = Hom.constant _ _ target
  | .product left right, (first, second), source, target, store =>
      Values carried realize world left first (Hom.comp (Space.first _ _) source) target.1 store ∧
        Values carried realize world right second (Hom.comp (Space.second _ _) source) target.2 store
  | .sum left right, (first, second), source, target, store =>
      match target with
      | .inl value => ∃ family,
          source = Hom.comp (Space.inl _ _) family ∧ Values carried realize world left first family value store
      | .inr value => ∃ family,
          source = Hom.comp (Space.inr _ _) family ∧ Values carried realize world right second family value store
  | .tensor shape element, latent, source, target, store =>
      ∀ index, Values carried realize world element latent
        (Values.applyFamily source (Hom.constant _ _ index))
        ((show Hom (Space.Types.space (.index shape))
          (Space.Types.space (Latent.passing carried.store (ty := element) latent)) from target) index) store
  | .arrow argument answer, (.pure, given, returned), source, target, store =>
      Values.stableOr carried (ty := .arrow argument answer) (.pure, given, returned)
        (fun source target store => ∀ later, world.le store later →
          ∀ value value', Values carried realize world argument given value value' later →
            Values carried realize world answer returned (Values.applyFamily source value) ((show Hom (Space.Types.space (Latent.passing carried.store given))
              (Space.Types.space (Latent.passing carried.store returned)) from target) value') later)
        source target store
  | .arrow argument answer, (.reads, given, returned), source, target, store =>
      Values.stableOr carried (ty := .arrow argument answer) (.reads, given, returned)
        (fun source target store => ∀ later, world.le store later →
          ∀ value value', Values carried realize world argument given value value' later →
            Simulate.Square Simulate.Observation.equal realize world
              (Values carried realize world answer returned)
              (Hom.comp (SFinite.unit _) (Values.applyFamily source value))
              (Hom.comp (Space.Monad.Laws.embed .prob _)
                (Hom.comp target (Space.pairLeft _ _ value'))) later) source target store
  | .thunk grade answer, (.pure, latent), source, target, store =>
      Values.stableOr carried (ty := .thunk grade answer) (.pure, latent)
        (fun source target store => ∀ later, world.le store later →
          PureSquare world (Values carried realize world answer latent)
            (Hom.comp (Space.Monad.Laws.embed grade _) source)
            (PureSquare.keepLaw (storeTy := carried.store)
              ((Space.Monad.Laws.embed grade (Space.Types.space (Latent.passing carried.store latent))).toFun
                target)) later)
        source target store
  | .thunk grade answer, (.reads, latent), source, target, store =>
      Values.stableOr carried (ty := .thunk grade answer) (.reads, latent)
        (fun source target store => ∀ later, world.le store later →
          Simulate.Square Simulate.Observation.equal realize world
            (Values carried realize world answer latent)
            (Hom.comp (Space.Monad.Laws.embed grade _) source)
            (Hom.comp (Space.Monad.Laws.embed grade _) target) later) source target store
termination_by structural ty _ _ _ _ => ty

def V (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store)) :
    ValueRelation carried :=
  fun {_} {_} latent mapped source target store =>
    Values carried realize world _ latent source (castValue mapped.symm target) store

private theorem stableOr_mono {carried : Carried} {world : Simulate.World (Sound.StoreSpace carried.store)}
    {ty : Ty} {latent : Latent Effect ty}
    {fallback : Hom (Sound.TableSpace carried) (Space.Types.space ty) →
      (Space.Types.space (Latent.passing carried.store latent)).Carrier →
      (Sound.StoreSpace carried.store).Carrier → Prop}
    (moves : ∀ source target earlier later, world.le earlier later →
      fallback source target earlier → fallback source target later)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (target : (Space.Types.space (Latent.passing carried.store latent)).Carrier)
    (earlier later : (Sound.StoreSpace carried.store).Carrier) (above : world.le earlier later)
    (related : Values.stableOr carried latent fallback source target earlier) :
    Values.stableOr carried latent fallback source target later := by
  by_cases stable : latent.stable = true
  · simpa only [Values.stableOr, dite_eq_left stable] using related
  · simp only [Values.stableOr, dite_eq_right stable] at related ⊢
    exact moves source target earlier later above related

theorem Values.mono (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store)) :
    (ty : Ty) → (latent : Latent Effect ty) →
      (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) →
      (target : (Space.Types.space (Latent.passing carried.store latent)).Carrier) →
      (earlier later : (Sound.StoreSpace carried.store).Carrier) → world.le earlier later →
      Values carried realize world ty latent source target earlier → Values carried realize world ty latent source target later
  | .unit, _, _, _, _, _, _, related
  | .bool, _, _, _, _, _, _, related
  | .atom, _, _, _, _, _, _, related
  | .nat, _, _, _, _, _, _, related
  | .real _, _, _, _, _, _, _, related
  | .index _, _, _, _, _, _, _, related
  | .data .., _, _, _, _, _, _, related => related
  | .product left right, (first, second), source, target, earlier, later, above, related =>
      ⟨Values.mono carried realize world left first _ _ earlier later above related.1,
        Values.mono carried realize world right second _ _ earlier later above related.2⟩
  | .sum left right, (first, second), source, target, earlier, later, above, related => by
      cases target with
      | inl value =>
          obtain ⟨family, same, holds⟩ := related
          exact ⟨family, same, Values.mono carried realize world left first _ _ earlier later above holds⟩
      | inr value =>
          obtain ⟨family, same, holds⟩ := related
          exact ⟨family, same, Values.mono carried realize world right second _ _ earlier later above holds⟩
  | .tensor shape element, latent, source, target, earlier, later, above, related =>
      fun index => Values.mono carried realize world element latent _ _ earlier later above (related index)
  | .arrow argument answer, (.pure, given, returned), source, target, earlier, later, above, related => by
      apply stableOr_mono (source := source) (target := target) (earlier := earlier) (later := later)
        (above := above) (related := related)
      intro source target earlier later above related future higher value value' holds
      exact related future (world.trans above higher) value value' holds
  | .arrow argument answer, (.reads, given, returned), source, target, earlier, later, above, related => by
      apply stableOr_mono (source := source) (target := target) (earlier := earlier) (later := later)
        (above := above) (related := related)
      intro source target earlier later above related future higher value value' holds
      exact related future (world.trans above higher) value value' holds
  | .thunk grade answer, (.pure, latent), source, target, earlier, later, above, related => by
      apply stableOr_mono (source := source) (target := target) (earlier := earlier) (later := later)
        (above := above) (related := related)
      intro source target earlier later above related future higher observation _ continuation continuation' resumes
      exact related future (world.trans above higher) observation continuation continuation' resumes
  | .thunk grade answer, (.reads, latent), source, target, earlier, later, above, related => by
      apply stableOr_mono (source := source) (target := target) (earlier := earlier) (later := later)
        (above := above) (related := related)
      intro source target earlier later above related future higher
      exact related future (world.trans above higher)
termination_by structural ty _ _ _ _ _ _ _ => ty

theorem V.mono {carried : Carried}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {ty passed : Ty} (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (target : (Space.Types.space passed).Carrier) (earlier later : (Sound.StoreSpace carried.store).Carrier)
    (above : world.le earlier later)
    (related : V carried realize world latent mapped source target earlier) :
    V carried realize world latent mapped source target later :=
  Values.mono carried realize world ty latent source _ earlier later above related

private theorem castValue_self {ty : Ty} (same : ty = ty) (value : (Space.Types.space ty).Carrier) :
    castValue same value = value := by
  have proof : same = rfl := Subsingleton.elim _ _
  rw [proof]
  rfl

private theorem castValue_trans {first second third : Ty} (one : first = second) (two : second = third)
    (value : (Space.Types.space first).Carrier) :
    castValue two (castValue one value) = castValue (one.trans two) value := by
  cases one
  cases two
  rfl

private theorem productEq {first first' second second' : Ty} (left : first = first') (right : second = second') :
    Ty.product first second = Ty.product first' second' := by
  cases left
  cases right
  rfl

private theorem sumEq {first first' second second' : Ty} (left : first = first') (right : second = second') :
    Ty.sum first second = Ty.sum first' second' := by
  cases left
  cases right
  rfl

private theorem castValue_product {first first' second second' : Ty}
    (left : first = first') (right : second = second')
    (value : (Space.Types.space (.product first second)).Carrier) :
    castValue (productEq left right) value = (castValue left value.1, castValue right value.2) := by
  cases left
  cases right
  rfl

private theorem castValue_inl {first first' second second' : Ty}
    (left : first = first') (right : second = second') (value : (Space.Types.space first).Carrier) :
    castValue (sumEq left right) (Sum.inl value) = Sum.inl (castValue left value) := by
  cases left
  cases right
  rfl

private theorem castValue_inr {first first' second second' : Ty}
    (left : first = first') (right : second = second') (value : (Space.Types.space second).Carrier) :
    castValue (sumEq left right) (Sum.inr value) = Sum.inr (castValue right value) := by
  cases left
  cases right
  rfl

private theorem castValue_tensor {shape : Shape} {source target : Ty} (same : source = target)
    (value : (Space.Types.space (.tensor shape source)).Carrier)
    (index : (Space.Types.space (.index shape)).Carrier) :
    (show Hom (Space.Types.space (.index shape)) (Space.Types.space target) from
      castValue (congrArg (Ty.tensor shape) same) value) index =
      castValue same ((show Hom (Space.Types.space (.index shape)) (Space.Types.space source) from value) index) := by
  cases same
  rfl

theorem Values.stable (carried : Carried)
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store)) :
    (ty : Ty) → (latent : Latent Effect ty) → (stable : latent.stable = true) →
      (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) →
      (target : (Space.Types.space (Latent.passing carried.store latent)).Carrier) →
      (store : (Sound.StoreSpace carried.store).Carrier) →
      (Values carried realize world ty latent source target store ↔ source = Hom.constant _ _
        (castValue (Latent.passing_of_stable carried.store latent stable) target))
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .atom, _, _, _, _, _
  | .nat, _, _, _, _, _ | .real _, _, _, _, _, _ | .index _, _, _, _, _, _
  | .data .., _, _, _, _, _ => by
      rfl
  | .product left right, (first, second), stable, source, target, store => by
      have parts : first.stable = true ∧ second.stable = true := by
        simpa only [Latent.stable, Bool.and_eq_true] using stable
      have proof : Latent.passing_of_stable carried.store (ty := .product left right) (first, second) stable =
          productEq (Latent.passing_of_stable carried.store first parts.1)
            (Latent.passing_of_stable carried.store second parts.2) := Subsingleton.elim _ _
      rw [proof, castValue_product, Values,
        Values.stable carried realize world left first parts.1,
        Values.stable carried realize world right second parts.2]
      constructor
      · intro related
        refine Hom.ext fun table => ?_
        exact Prod.ext (congrArg (fun reading => reading table) related.1)
          (congrArg (fun reading => reading table) related.2)
      · intro related
        constructor
        · refine Hom.ext fun table => ?_
          exact congrArg Prod.fst (congrArg (fun reading => reading table) related)
        · refine Hom.ext fun table => ?_
          exact congrArg Prod.snd (congrArg (fun reading => reading table) related)
  | .sum left right, (first, second), stable, source, target, store => by
      have parts : first.stable = true ∧ second.stable = true := by
        simpa only [Latent.stable, Bool.and_eq_true] using stable
      have proof : Latent.passing_of_stable carried.store (ty := .sum left right) (first, second) stable =
          sumEq (Latent.passing_of_stable carried.store first parts.1)
            (Latent.passing_of_stable carried.store second parts.2) := Subsingleton.elim _ _
      cases target with
      | inl value =>
          rw [proof, castValue_inl (Latent.passing_of_stable carried.store first parts.1)
            (Latent.passing_of_stable carried.store second parts.2), Values]
          constructor
          · intro ⟨family, same, related⟩
            have equal := (Values.stable carried realize world left first parts.1 family value store).mp related
            rw [same, equal]
            exact Hom.ext fun _ => rfl
          · intro same
            refine ⟨Hom.constant _ _ (castValue (Latent.passing_of_stable carried.store first parts.1) value),
              same.trans (Hom.ext fun _ => rfl), ?_⟩
            exact (Values.stable carried realize world left first parts.1 _ value store).mpr rfl
      | inr value =>
          rw [proof, castValue_inr (Latent.passing_of_stable carried.store first parts.1)
            (Latent.passing_of_stable carried.store second parts.2), Values]
          constructor
          · intro ⟨family, same, related⟩
            have equal := (Values.stable carried realize world right second parts.2 family value store).mp related
            rw [same, equal]
            exact Hom.ext fun _ => rfl
          · intro same
            refine ⟨Hom.constant _ _ (castValue (Latent.passing_of_stable carried.store second parts.2) value),
              same.trans (Hom.ext fun _ => rfl), ?_⟩
            exact (Values.stable carried realize world right second parts.2 _ value store).mpr rfl
  | .tensor shape element, latent, stable, source, target, store => by
      have proof : Latent.passing_of_stable carried.store (ty := .tensor shape element) latent stable =
          congrArg (Ty.tensor shape) (Latent.passing_of_stable carried.store (ty := element) latent stable) :=
        Subsingleton.elim _ _
      have at_ := castValue_tensor (Latent.passing_of_stable carried.store (ty := element) latent stable) target
      rw [proof]
      constructor
      · intro related
        refine Hom.ext fun table => Hom.ext fun index => ?_
        have equal := (Values.stable carried realize world element latent stable _ _ store).mp (related index)
        exact (congrArg (fun reading => reading table) equal).trans (at_ index).symm
      · intro related index
        apply (Values.stable carried realize world element latent stable _ _ store).mpr
        refine Hom.ext fun table => ?_
        have equal := congrArg (fun reading => reading table) related
        exact (congrArg (fun reading : Hom (Space.Types.space (.index shape)) (Space.Types.space element) =>
          reading index) equal).trans (at_ index)
  | .arrow _ _, (.pure, _, _), stable, _, _, _
  | .arrow _ _, (.reads, _, _), stable, _, _, _
  | .thunk _ _, (.pure, _), stable, _, _, _
  | .thunk _ _, (.reads, _), stable, _, _, _ => by
      simp only [Values, Values.stableOr, dite_eq_left stable]
termination_by structural ty _ _ _ _ _ => ty

theorem V.pure {carried : Carried}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {ty : Ty} (source : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (target : (Space.Types.space ty).Carrier) (store : (Sound.StoreSpace carried.store).Carrier) :
    V carried realize world (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty) source target store ↔
      source = Hom.constant _ _ target := by
  unfold V
  rw [Values.stable carried realize world ty _ (Latent.stable_fill_pure ty), castValue_trans]
  rw [castValue_self]

namespace Related

variable {carried : Carried} {base : Ctx}

private theorem image_shifted
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {target : Ctx} {bound ty : Ty} (choice : Option (Hole.Image carried target ty))
    (image : Hole.Image carried (bound :: target) ty)
    (found : Hole.Image.tail bound <$> choice = some image)
    (store : (Sound.StoreSpace carried.store).Carrier)
    (input : (Space.Types.environment (bound :: target)).Carrier)
    (family : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (holds : ∀ image, choice = some image →
      V carried realize world image.latent image.mapped family
        (Space.Types.lookup image.targetVar input.2) store) :
    V carried realize world image.latent image.mapped family (Space.Types.lookup image.targetVar input) store := by
  cases choice with
  | none => cases found
  | some image' => cases found; exact holds image' rfl

theorem image
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {source target : Ctx} (hole : Hole carried base source target) :
    ∀ (store : (Sound.StoreSpace carried.store).Carrier)
      (input : (Space.Types.environment target).Carrier)
      (family : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
      Related (V carried realize world) hole store input family →
        ∀ {ty : Ty} (boundVar : Var source ty) (image : Hole.Image carried target ty),
          hole.image? boundVar = some image →
            V carried realize world image.latent image.mapped
              (Hom.comp (Space.Types.lookup boundVar) family)
              (Space.Types.lookup image.targetVar input) store := by
  induction hole with
  | here =>
      intro store input family related ty boundVar image found
      subst related
      cases boundVar with
      | head => cases found
      | tail boundVar =>
          cases found
          exact (V.pure realize world _ _ _).mpr (Hom.ext fun _ => rfl)
  | there bound inner holds =>
      intro store input family related ty boundVar image found
      cases boundVar with
      | head => cases found; exact (V.pure realize world _ _ _).mpr related.1
      | tail boundVar =>
          exact image_shifted realize world (inner.image? boundVar) image found store input _
            (fun image found => holds store input.2 _ related.2 boundVar image found)
  | reading latent mapped inner holds =>
      intro store input family related ty boundVar image found
      cases boundVar with
      | head => cases found; exact related.1
      | tail boundVar =>
          exact image_shifted realize world (inner.image? boundVar) image found store input _
            (fun image found => holds store input.2 _ related.2 boundVar image found)
  | rankAgain state answer inner holds =>
      intro store input family related ty boundVar image found
      cases boundVar with
      | head => cases found
      | tail boundVar =>
          exact image_shifted realize world (inner.image? boundVar) image found store input _
            (fun image found => holds store input.2 _ related.2 boundVar image found)
  | extra bound inner holds =>
      intro store input family related ty boundVar image found
      exact image_shifted realize world (inner.image? boundVar) image found store input _
        (fun image found => holds store input.2 family related boundVar image found)

end Related

end RePPL.Ch.Meaning.Memo.Translate
