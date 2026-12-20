module

import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.Fix.Induction
public import RePPL.Ch.Meaning.Square
public import RePPL.Ch.Syntax.Binding.Drops
meta import Trust.Claim

/-!
# Weighted samplers of `fix`

A weighted sampler of `fix init body` is `fix init body'`, a recursion from the
same initial state whose body returns each result beside a weight, and whose
weighted law integrates every test as the target's law does: at every
environment and measurable test `t`,
`∫ t d(fix init body) = ∫ w · t(y) d(fix init body')` (`fix_lintegral`).

It is read off the law square `fix_commutes`: the target's law is the
sampler's read through the weighted lane, the square from the point mass at
each environment. That square holds at the least fixed points by
`Square.Commutes.fix`. At equal approximant points the square is agreement on
the weighted test pair `(t, (y, w) ↦ w · t y)` (`tests`, `agree_iff_commutes`),
so the step of the induction is `Keeping`: a target child and a sampler child keep the weighted tests at every
pair of approximants that agree on them, on every pair of regions. `Keeping`
holds case by case of a body's reading (`fixRead`), and nothing else:
- a child that never names `again` is the sampler's own law, related at every
  environment (`keeping_own`);
- `force (app again s)` is a call of the sampler's own recursion at the same
  state (`keeping_call`), where the agreeing approximants are the hypothesis;
- `bind source body` binds the source's sampler into the continuation's, whose
  binder carries the source's weight, and multiplies the two weights
  (`keeping_bind`);
- `sumCases s first second` splits on the same scrutinee (`keeping_cases`).

The sampler's binders stand beside the target's (`Paired`): one more binder,
plain or carrying a weight. Environments are related when the target's,
without `again`, is the sampler's with its weights dropped (`Paired.Related`).
A child that never names `again` is a phrase in the erased context renamed in
(`Paired.insert`), and its sampler is a phrase over the sampler's erased
context renamed in (`Paired.insert'`); a value it reads is substituted through
the weight-dropping projection (`Paired.values`).

Mass one is not part of this theorem: a terminating sampler is a separate
premise of the rule that uses it.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Weighted

open Probability Probability.QuasiBorel
open SFinite (Agree Keeps)

/-- The weight a sampler returns beside each result. -/
abbrev weight : Syntax.Type.Ty := .real .nonneg

/-- A weighted sampler's tests at a type: every measurable test of the target's
results, paired with the test weighed by the sampler's weight. -/
def tests (ty : Syntax.Type.Ty) :
    SFinite.Tests (Space.Types.space ty) (Space.Types.space (.product ty weight)) :=
  fun t t' => Measure.ENNRealMeasurable (Space.Types.space ty).toMeasurable t ∧
    t' = fun pair => Real.ENNReal.mul (Real.ENNReal.finite pair.2) (t pair.1)

@[trust_claim] theorem tests_measurable {ty : Syntax.Type.Ty}
    {t : (Space.Types.space ty).Carrier → Real.ENNReal}
    {t' : (Space.Types.space (.product ty weight)).Carrier → Real.ENNReal} (paired : tests ty t t') :
    Measure.ENNRealMeasurable (Space.Types.space ty).toMeasurable t ∧
      Measure.ENNRealMeasurable (Space.Types.space (.product ty weight)).toMeasurable t' := by
  obtain ⟨measurable, rfl⟩ := paired
  have finite : Measure.ENNRealMeasurable (Space.Types.space weight).toMeasurable
      Real.ENNReal.finite :=
    SFinite.weight_measurable (Hom.ofMeasurable (Measure.MeasurableMap.comp
      Measure.Real.finite_measurable (Measure.MeasurableMap.identity _)))
  exact ⟨measurable, Measure.ENNRealMeasurable.mul
    (Measure.ENNRealMeasurable.comp finite (Space.second _ _).toMeasurable)
    (Measure.ENNRealMeasurable.comp measurable (Space.first _ _).toMeasurable)⟩

section Paired

variable (state result : Syntax.Type.Ty) (context : Syntax.Core.Ctx)

/-- Where a sampler body's binders stand beside a target body's: at the two
bodies' roots, under a binder both bind, and under a binder the sampler binds
with the weight its source returned. -/
inductive Paired : Syntax.Core.Ctx → Syntax.Core.Ctx → Type where
  | root : Paired (state :: .arrow state (.thunk .sfin result) :: context)
      (state :: .arrow state (.thunk .sfin (.product result weight)) :: context)
  | plain {current current' : Syntax.Core.Ctx} (bound : Syntax.Type.Ty) :
      Paired current current' → Paired (bound :: current) (bound :: current')
  | weighted {current current' : Syntax.Core.Ctx} (bound : Syntax.Type.Ty) :
      Paired current current' → Paired (bound :: current) (.product bound weight :: current')

end Paired

/-- Erase the second binder of a context: the inverse of `FixScope.dropSecond`. -/
@[trust_claim] def skipSecond {first second : Syntax.Type.Ty} {context : Syntax.Core.Ctx} :
    Syntax.Binding.Renaming (first :: context) (first :: second :: context)
  | _, .head => .head
  | _, .tail boundVar => .tail (.tail boundVar)

/-- A value under one more plain binder. -/
@[trust_claim] def liftValues {bound : Syntax.Type.Ty} {erased erased' : Syntax.Core.Ctx}
    (inner : Syntax.Binding.Substitution erased erased') :
    Syntax.Binding.Substitution (bound :: erased) (bound :: erased')
  | _, .head => .var .head
  | _, .tail boundVar => (inner boundVar).weaken bound

/-- A value under one more binder the sampler binds with a weight: the bound
value is the pair's first component. -/
@[trust_claim] def liftWeighted {bound : Syntax.Type.Ty} {erased erased' : Syntax.Core.Ctx}
    (inner : Syntax.Binding.Substitution erased erased') :
    Syntax.Binding.Substitution (bound :: erased) (.product bound weight :: erased')
  | _, .head => .projectFirst (.var .head)
  | _, .tail boundVar => (inner boundVar).weaken (.product bound weight)

namespace Paired

variable {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}

/-- The target context with `again` erased. -/
@[implicit_reducible, trust_claim] def erased : {current current' : Syntax.Core.Ctx} →
    Paired state result context current current' → Syntax.Core.Ctx
  | _, _, .root => state :: context
  | _, _, .plain bound paired => bound :: paired.erased
  | _, _, .weighted bound paired => bound :: paired.erased

/-- The sampler context with its `again` erased. -/
@[implicit_reducible, trust_claim] def erased' : {current current' : Syntax.Core.Ctx} →
    Paired state result context current current' → Syntax.Core.Ctx
  | _, _, .root => state :: context
  | _, _, .plain bound paired => bound :: paired.erased'
  | _, _, .weighted bound paired => .product bound weight :: paired.erased'

/-- Partial renaming erasing `again` from the target context. -/
@[implicit_reducible, trust_claim] def drop : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Binding.PartialRenaming current paired.erased
  | _, _, .root => Safe.FixScope.dropSecond
  | _, _, .plain _ paired => Syntax.Binding.PartialRenaming.lift paired.drop
  | _, _, .weighted _ paired => Syntax.Binding.PartialRenaming.lift paired.drop

/-- Partial renaming erasing `again` from the sampler context. -/
@[implicit_reducible, trust_claim] def drop' : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Binding.PartialRenaming current' paired.erased'
  | _, _, .root => Safe.FixScope.dropSecond
  | _, _, .plain _ paired => Syntax.Binding.PartialRenaming.lift paired.drop'
  | _, _, .weighted _ paired => Syntax.Binding.PartialRenaming.lift paired.drop'

/-- The target's `again` variable. -/
@[implicit_reducible, trust_claim] def again : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Core.Var current (.arrow state (.thunk .sfin result))
  | _, _, .root => .tail .head
  | _, _, .plain _ paired => .tail paired.again
  | _, _, .weighted _ paired => .tail paired.again

/-- The sampler's `again` variable. -/
@[implicit_reducible, trust_claim] def again' : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Core.Var current' (.arrow state (.thunk .sfin (.product result weight)))
  | _, _, .root => .tail .head
  | _, _, .plain _ paired => .tail paired.again'
  | _, _, .weighted _ paired => .tail paired.again'

theorem dropAgain : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current'),
    paired.drop paired.again = none
  | _, _, .root => rfl
  | _, _, .plain _ paired => by
      change Syntax.Binding.PartialRenaming.lift paired.drop (.tail paired.again) = none
      rw [Syntax.Binding.PartialRenaming.lift_tail, paired.dropAgain]
      rfl
  | _, _, .weighted _ paired => by
      change Syntax.Binding.PartialRenaming.lift paired.drop (.tail paired.again) = none
      rw [Syntax.Binding.PartialRenaming.lift_tail, paired.dropAgain]
      rfl

theorem dropAgain' : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current'),
    paired.drop' paired.again' = none
  | _, _, .root => rfl
  | _, _, .plain _ paired => by
      change Syntax.Binding.PartialRenaming.lift paired.drop' (.tail paired.again') = none
      rw [Syntax.Binding.PartialRenaming.lift_tail, paired.dropAgain']
      rfl
  | _, _, .weighted _ paired => by
      change Syntax.Binding.PartialRenaming.lift paired.drop' (.tail paired.again') = none
      rw [Syntax.Binding.PartialRenaming.lift_tail, paired.dropAgain']
      rfl

@[implicit_reducible] noncomputable def outer : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Hom (Space.Types.environment current) (Space.Types.environment context)
  | _, _, .root => Hom.comp (Space.second _ _) (Space.second _ _)
  | _, _, .plain _ paired => Hom.comp paired.outer (Space.second _ _)
  | _, _, .weighted _ paired => Hom.comp paired.outer (Space.second _ _)

@[implicit_reducible] noncomputable def outer' : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Hom (Space.Types.environment current') (Space.Types.environment context)
  | _, _, .root => Hom.comp (Space.second _ _) (Space.second _ _)
  | _, _, .plain _ paired => Hom.comp paired.outer' (Space.second _ _)
  | _, _, .weighted _ paired => Hom.comp paired.outer' (Space.second _ _)

/-- The target's `again` scope. Its clauses:
- `root.scope = FixScope.root state result context`;
- `(plain bound paired).scope = paired.scope.cons bound`;
- `(weighted bound paired).scope = paired.scope.cons bound`. -/
@[implicit_reducible, trust_claim] noncomputable def scope {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') :
    Safe.FixScope state result context current where
  erased := paired.erased
  drop := paired.drop
  again := paired.again
  dropAgain := paired.dropAgain
  outer := paired.outer

/-- The sampler's `again` scope. Its clauses:
- `root.scope' = FixScope.root state (.product result weight) context`;
- `(plain bound paired).scope' = paired.scope'.cons bound`;
- `(weighted bound paired).scope' = paired.scope'.cons (.product bound weight)`. -/
@[implicit_reducible, trust_claim] noncomputable def scope' {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') :
    Safe.FixScope state (.product result weight) context current' where
  erased := paired.erased'
  drop := paired.drop'
  again := paired.again'
  dropAgain := paired.dropAgain'
  outer := paired.outer'

/-- The target's erasure of `again` as a thinning. Its clauses:
- `root.thin = keep (drop (refl context))`: the state is kept and `again` erased;
- `(plain bound paired).thin = keep paired.thin`;
- `(weighted bound paired).thin = keep paired.thin`. -/
@[implicit_reducible] def thin : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Binding.Drops.Thin current paired.erased
  | _, _, .root => .keep _ _ state (.drop _ _ _ (.refl context))
  | _, _, .plain bound paired => .keep _ _ bound paired.thin
  | _, _, .weighted bound paired => .keep _ _ bound paired.thin

theorem drop_eq_thin {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var current ty),
      paired.scope.drop boundVar = paired.thin.rename boundVar := by
  induction paired with
  | root =>
    intro _ boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar => cases boundVar <;> rfl
  | plain _ below inner | weighted _ below inner =>
    intro _ boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar =>
      show Syntax.Binding.PartialRenaming.lift below.scope.drop (.tail boundVar) =
        Syntax.Binding.PartialRenaming.lift below.thin.rename (.tail boundVar)
      rw [Syntax.Binding.PartialRenaming.lift_tail, Syntax.Binding.PartialRenaming.lift_tail, inner boundVar]

/-- A strengthening certified by syntax: `Drops` at `paired.thin` gives the
renaming by `paired.scope.drop`. -/
theorem renameOption_of_drops {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase current judgment}
    {erased : Syntax.Core.Phrase paired.scope.erased judgment}
    (drops : Syntax.Binding.Drops current paired.scope.erased paired.thin judgment phrase erased) :
    Syntax.Binding.PartialRenaming.renameOption phrase paired.scope.drop = some erased := by
  have same : (paired.scope.drop : Syntax.Binding.PartialRenaming current paired.scope.erased) =
      (paired.thin.rename : Syntax.Binding.PartialRenaming current paired.scope.erased) := by
    funext _ boundVar
    exact drop_eq_thin paired boundVar
  rw [same]
  exact Syntax.Binding.Drops.sound drops

/-- The target's erased context, renamed back in beside `again`. -/
@[trust_claim] def insert : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Binding.Renaming paired.erased current
  | _, _, .root => skipSecond
  | _, _, .plain _ paired => Syntax.Binding.Renaming.lift paired.insert
  | _, _, .weighted _ paired => Syntax.Binding.Renaming.lift paired.insert

/-- The sampler's erased context, renamed back in beside its `again`. -/
@[trust_claim] def insert' : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Binding.Renaming paired.erased' current'
  | _, _, .root => skipSecond
  | _, _, .plain _ paired => Syntax.Binding.Renaming.lift paired.insert'
  | _, _, .weighted _ paired => Syntax.Binding.Renaming.lift paired.insert'

/-- Each target variable as a sampler value: itself, or the value beside a
carried weight. -/
@[trust_claim] def values : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      Syntax.Binding.Substitution paired.erased paired.erased'
  | _, _, .root => fun boundVar => .var boundVar
  | _, _, .plain _ paired => liftValues paired.values
  | _, _, .weighted _ paired => liftWeighted paired.values

/-- A target environment without `again`. -/
@[trust_claim] def erase : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      (Space.Types.environment current).Carrier →
        (Space.Types.environment paired.scope.erased).Carrier
  | _, _, .root, input => (input.1, input.2.2)
  | _, _, .plain _ paired, input => (input.1, paired.erase input.2)
  | _, _, .weighted _ paired, input => (input.1, paired.erase input.2)

/-- A sampler environment without its `again`. -/
@[trust_claim] def erase' : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      (Space.Types.environment current').Carrier →
        (Space.Types.environment paired.scope'.erased).Carrier
  | _, _, .root, input => (input.1, input.2.2)
  | _, _, .plain _ paired, input => (input.1, paired.erase' input.2)
  | _, _, .weighted _ paired, input => (input.1, paired.erase' input.2)

/-- A sampler's erased environment with its carried weights dropped. -/
@[trust_claim] def down : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      (Space.Types.environment paired.scope'.erased).Carrier →
        (Space.Types.environment paired.scope.erased).Carrier
  | _, _, .root, input => input
  | _, _, .plain _ paired, input => (input.1, paired.down input.2)
  | _, _, .weighted _ paired, input => (input.1.1, paired.down input.2)

/-- The outer environment of an erased one. -/
@[trust_claim] def outerOf : {current current' : Syntax.Core.Ctx} →
    (paired : Paired state result context current current') →
      (Space.Types.environment paired.scope.erased).Carrier → (Space.Types.environment context).Carrier
  | _, _, .root, input => input.2
  | _, _, .plain _ paired, input => paired.outerOf input.2
  | _, _, .weighted _ paired, input => paired.outerOf input.2

/-- Related environments: the target's without `again` is the sampler's
without its `again` and its carried weights. -/
@[trust_claim] def Related {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current')
    (input : (Space.Types.environment current).Carrier)
    (input' : (Space.Types.environment current').Carrier) : Prop :=
  paired.erase input = paired.down (paired.erase' input')

@[trust_claim] theorem outer_erase : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') (input),
    paired.scope.outer input = paired.outerOf (paired.erase input)
  | _, _, .root, _ => rfl
  | _, _, .plain _ paired, input => outer_erase paired input.2
  | _, _, .weighted _ paired, input => outer_erase paired input.2

@[trust_claim] theorem outer_erase' : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') (input),
    paired.scope'.outer input = paired.outerOf (paired.down (paired.erase' input))
  | _, _, .root, _ => rfl
  | _, _, .plain _ paired, input => outer_erase' paired input.2
  | _, _, .weighted _ paired, input => outer_erase' paired input.2

/-- Related environments have the same outer environment. -/
@[trust_claim] theorem outer_related {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {input input'}
    (related : paired.Related input input') : paired.scope.outer input = paired.scope'.outer input' :=
  (outer_erase paired input).trans
    ((congrArg paired.outerOf related).trans (outer_erase' paired input').symm)

@[trust_claim] theorem lookup_insert : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var paired.scope.erased ty) (input),
    Space.Types.lookup (paired.insert boundVar) input =
      Space.Types.lookup boundVar (paired.erase input)
  | _, _, .root, _, boundVar, _ => by cases boundVar <;> rfl
  | _, _, .plain _ paired, _, boundVar, input => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact lookup_insert paired boundVar input.2
  | _, _, .weighted _ paired, _, boundVar, input => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact lookup_insert paired boundVar input.2

@[trust_claim] theorem lookup_insert' : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var paired.scope'.erased ty) (input),
    Space.Types.lookup (paired.insert' boundVar) input =
      Space.Types.lookup boundVar (paired.erase' input)
  | _, _, .root, _, boundVar, _ => by cases boundVar <;> rfl
  | _, _, .plain _ paired, _, boundVar, input => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact lookup_insert' paired boundVar input.2
  | _, _, .weighted _ paired, _, boundVar, input => by
      cases boundVar with
      | head => rfl
      | tail boundVar => exact lookup_insert' paired boundVar input.2

@[trust_claim] theorem values_safe : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var paired.scope.erased ty),
    Safe (paired.values boundVar) Measure.Set.univ
  | _, _, .root, _, _ => Safe.var _
  | _, _, .plain _ paired, _, boundVar => by
      cases boundVar with
      | head => exact Safe.var _
      | tail boundVar => exact Safe.rename _ _ (values_safe paired boundVar)
  | _, _, .weighted _ paired, _, boundVar => by
      cases boundVar with
      | head => exact Safe.projectFirst (Safe.var _)
      | tail boundVar => exact Safe.rename _ _ (values_safe paired boundVar)

@[trust_claim] theorem values_meaning : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var paired.scope.erased ty) (input),
    Safe.Meaning.meaning (paired.values boundVar) (values_safe paired boundVar) input =
      Space.Types.lookup boundVar (paired.down input)
  | _, _, .root, _, boundVar, input => Safe.Values.var_apply boundVar _ input
  | _, _, .plain _ paired, _, boundVar, input => by
      cases boundVar with
      | head => exact Safe.Values.var_apply _ _ input
      | tail boundVar =>
          exact (Safe.Meaning.weaken (paired.values boundVar) (values_safe paired boundVar) _
            input.1 input.2).trans (values_meaning paired boundVar input.2)
  | _, _, .weighted _ paired, _, boundVar, input => by
      cases boundVar with
      | head =>
          exact (Safe.Rules.projectFirst_apply _ _ (Safe.var _) input).trans
            (congrArg Prod.fst (Safe.Values.var_apply _ _ input))
      | tail boundVar =>
          exact (Safe.Meaning.weaken (paired.values boundVar) (values_safe paired boundVar) _
            input.1 input.2).trans (values_meaning paired boundVar input.2)

@[trust_claim] theorem drop_insert : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var paired.scope.erased ty),
    paired.scope.drop (paired.insert boundVar) = some boundVar
  | _, _, .root, _, boundVar => by cases boundVar <;> rfl
  | _, _, .plain _ paired, _, boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          show Syntax.Core.Var.tail <$> paired.scope.drop (paired.insert boundVar) = _
          rw [drop_insert paired boundVar]
          rfl
  | _, _, .weighted _ paired, _, boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          show Syntax.Core.Var.tail <$> paired.scope.drop (paired.insert boundVar) = _
          rw [drop_insert paired boundVar]
          rfl

@[trust_claim] theorem drop_insert' : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var paired.scope'.erased ty),
    paired.scope'.drop (paired.insert' boundVar) = some boundVar
  | _, _, .root, _, boundVar => by cases boundVar <;> rfl
  | _, _, .plain _ paired, _, boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          show Syntax.Core.Var.tail <$> paired.scope'.drop (paired.insert' boundVar) = _
          rw [drop_insert' paired boundVar]
          rfl
  | _, _, .weighted _ paired, _, boundVar => by
      cases boundVar with
      | head => rfl
      | tail boundVar =>
          show Syntax.Core.Var.tail <$> paired.scope'.drop (paired.insert' boundVar) = _
          rw [drop_insert' paired boundVar]
          rfl

@[trust_claim] theorem insert_of_drop : ∀ {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {ty : Syntax.Type.Ty}
    (boundVar : Syntax.Core.Var current ty) (image : Syntax.Core.Var paired.scope.erased ty),
    paired.scope.drop boundVar = some image → paired.insert image = boundVar
  | _, _, .root, _, .head, _, found => by
      cases found
      rfl
  | _, _, .root, _, .tail .head, _, found => nomatch found
  | _, _, .root, _, .tail (.tail _), _, found => by
      cases found
      rfl
  | _, _, .plain bound inner, _, .head, _, found => by
      cases found
      rfl
  | _, _, .plain _ paired, _, .tail boundVar, image, found => by
      change Syntax.Core.Var.tail <$> paired.scope.drop boundVar = some image at found
      revert found
      cases dropped : paired.scope.drop boundVar with
      | none => intro found; cases found
      | some inner =>
          intro found
          cases found
          exact congrArg Syntax.Core.Var.tail (insert_of_drop paired boundVar inner dropped)
  | _, _, .weighted bound inner, _, .head, _, found => by
      cases found
      rfl
  | _, _, .weighted _ paired, _, .tail boundVar, image, found => by
      change Syntax.Core.Var.tail <$> paired.scope.drop boundVar = some image at found
      revert found
      cases dropped : paired.scope.drop boundVar with
      | none => intro found; cases found
      | some inner =>
          intro found
          cases found
          exact congrArg Syntax.Core.Var.tail (insert_of_drop paired boundVar inner dropped)

/-- A phrase renamed in from the erased context never names `again`. -/
@[trust_claim] theorem omits_insert {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase paired.scope.erased judgment) :
    paired.scope.omits (phrase.rename paired.insert) = true := by
  unfold Safe.FixScope.omits
  rw [Syntax.Binding.PartialRenaming.renameOption_rename phrase paired.insert paired.scope.drop
      (fun boundVar => some boundVar) (drop_insert paired),
    Syntax.Binding.PartialRenaming.renameOption_identity]
  rfl

/-- A sampler phrase renamed in from its erased context never names its `again`. -/
@[trust_claim] theorem omits_insert' {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase paired.scope'.erased judgment) :
    paired.scope'.omits (phrase.rename paired.insert') = true := by
  unfold Safe.FixScope.omits
  rw [Syntax.Binding.PartialRenaming.renameOption_rename phrase paired.insert' paired.scope'.drop
      (fun boundVar => some boundVar) (drop_insert' paired),
    Syntax.Binding.PartialRenaming.renameOption_identity]
  rfl

/-- A phrase that never names `again` is its erased form renamed back in. -/
@[trust_claim] theorem insert_erased {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    {phrase : Syntax.Core.Phrase current judgment}
    {erased : Syntax.Core.Phrase paired.scope.erased judgment}
    (strengthened : Syntax.Binding.PartialRenaming.renameOption phrase paired.scope.drop =
      some erased) :
    erased.rename paired.insert = phrase :=
  Syntax.Binding.PartialRenaming.rename_of_renameOption phrase paired.scope.drop paired.insert
    (insert_of_drop paired) strengthened

/-- A target phrase renamed in means its erased form at the erased environment. -/
@[trust_claim] theorem meaningOn_insert {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase paired.scope.erased judgment) (safe : Safe phrase Measure.Set.univ)
    {region : Safe.Region current} (renamed : Safe (phrase.rename paired.insert) region)
    (point : region.space.Carrier) :
    Safe.meaningOn (phrase.rename paired.insert) region renamed point =
      Safe.Meaning.meaning phrase safe (paired.erase point.val) := by
  rw [Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename phrase paired.insert safe) renamed point]
  exact Safe.Meaning.rename_at phrase safe paired.insert _ point.val _ (lookup_insert paired · point.val)

/-- A sampler phrase renamed in means its erased form at the erased environment. -/
@[trust_claim] theorem meaningOn_insert' {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase paired.scope'.erased judgment) (safe : Safe phrase Measure.Set.univ)
    {region : Safe.Region current'} (renamed : Safe (phrase.rename paired.insert') region)
    (point : region.space.Carrier) :
    Safe.meaningOn (phrase.rename paired.insert') region renamed point =
      Safe.Meaning.meaning phrase safe (paired.erase' point.val) := by
  rw [Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename phrase paired.insert' safe) renamed point]
  exact Safe.Meaning.rename_at phrase safe paired.insert' _ point.val _ (lookup_insert' paired · point.val)

/-- A target phrase substituted into the sampler's erased context means the
phrase at the environment with the weights dropped. -/
@[trust_claim] theorem meaning_values {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase paired.scope.erased judgment) (safe : Safe phrase Measure.Set.univ)
    (substituted : Safe (phrase.subst paired.values) Measure.Set.univ)
    (input : (Space.Types.environment paired.scope'.erased).Carrier) :
    Safe.Meaning.meaning (phrase.subst paired.values) substituted input =
      Safe.Meaning.meaning phrase safe (paired.down input) :=
  Safe.Meaning.subst_at phrase safe paired.values (values_safe paired) substituted input _
    (values_meaning paired · input)

end Paired

/-! ### The weighted step -/

variable {state result : Syntax.Type.Ty} {context : Syntax.Core.Ctx}

/-- Both bodies read on every state at every outer environment. -/
abbrev everywhere (state : Syntax.Type.Ty) (context : Syntax.Core.Ctx) :
    Safe.Invariant state context :=
  Safe.Invariant.anyState state Measure.Set.univ

/-- Related approximant points: the same state and outer environment. -/
@[trust_claim] def Same : (everywhere state context).space.Carrier →
    (everywhere state context).space.Carrier → Prop :=
  fun point point' => point.val = point'.val

/-- A family of tests pairing a result type's tests with tests of its
weighted results. -/
abbrev Family : Type :=
  ∀ ty : Syntax.Type.Ty, SFinite.Tests (Space.Types.space ty) (Space.Types.space (.product ty weight))

/-- A child and a sampler child keep a family of tests on every pair of
regions: their readings at approximants that agree on the family at the same
points agree on it at related environments. -/
@[trust_claim] def KeepingAt (family : Family) {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {grade grade' : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase current (.code grade ty))
    (phrase' : Syntax.Core.Phrase current' (.code grade' (.product ty weight))) : Prop :=
  ∀ (region : Safe.Region current) (region' : Safe.Region current'),
    ∃ (reads : (Safe.fixChild paired.scope phrase (Safe.denoteOn phrase region)
        (Safe.fixRead phrase paired.scope (everywhere state context) region)).Dom)
      (reads' : (Safe.fixChild paired.scope' phrase' (Safe.denoteOn phrase' region')
        (Safe.fixRead phrase' paired.scope' (everywhere state context) region')).Dom),
      Keeps Same (family result)
        (fun (q : region.space.Carrier) (q' : region'.space.Carrier) => paired.Related q.val q'.val)
        (family ty)
        ((Safe.fixChild paired.scope phrase (Safe.denoteOn phrase region)
          (Safe.fixRead phrase paired.scope (everywhere state context) region)).get reads)
        ((Safe.fixChild paired.scope' phrase' (Safe.denoteOn phrase' region')
          (Safe.fixRead phrase' paired.scope' (everywhere state context) region')).get reads')

/-- A target child and a sampler child keep the weighted tests. -/
abbrev Keeping {current current' : Syntax.Core.Ctx}
    (paired : Paired state result context current current') {grade grade' : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (phrase : Syntax.Core.Phrase current (.code grade ty))
    (phrase' : Syntax.Core.Phrase current' (.code grade' (.product ty weight))) : Prop :=
  KeepingAt tests paired phrase phrase'

section Cases

variable {current current' : Syntax.Core.Ctx} (paired : Paired state result context current current')
  {family : Family}

/-- A child at the erased context renamed in, whose sampler is a phrase of the
sampler's erased context that weighs it in the family at every environment. -/
@[trust_claim] theorem keeping_inserted {grade grade' : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (erased : Syntax.Core.Phrase paired.scope.erased (.code grade ty))
    (sampler : Syntax.Core.Phrase paired.scope'.erased (.code grade' (.product ty weight)))
    (safe : Safe erased Measure.Set.univ) (safe' : Safe sampler Measure.Set.univ)
    (weighs : ∀ (input : (Space.Types.environment paired.scope'.erased).Carrier) t t',
      family ty t t' →
      Measure.lintegral
          (Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning erased safe (paired.down input))).val t =
        Measure.lintegral
          (Space.Monad.Laws.embed grade' (Space.Types.space (.product ty weight))
            (Safe.Meaning.meaning sampler safe' input)).val t') :
    KeepingAt family paired (erased.rename paired.insert) (sampler.rename paired.insert') := by
  intro region region'
  have regionSafe : Safe (erased.rename paired.insert) region :=
    Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename erased paired.insert safe)
  have regionSafe' : Safe (sampler.rename paired.insert') region' :=
    Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename sampler paired.insert' safe')
  obtain ⟨reads, value⟩ := Induction.fixChild_own_operator paired.scope (everywhere state context)
    _ (paired.omits_insert erased) regionSafe
  obtain ⟨reads', value'⟩ := Induction.fixChild_own_operator paired.scope'
    (everywhere state context) _ (paired.omits_insert' sampler) regionSafe'
  refine ⟨reads, reads', fun f g _ q q' related t t' paired_ => ?_⟩
  rw [value f q, value' g q', paired.meaningOn_insert erased safe regionSafe q,
    paired.meaningOn_insert' sampler safe' regionSafe' q',
    show paired.erase q.val = paired.down (paired.erase' q'.val) from related]
  exact weighs _ t t' paired_

/-- A child that never names `again`, whose sampler is a phrase of the
sampler's erased context that weighs the erased child in the family at every
environment. -/
@[trust_claim] theorem keeping_own {grade grade' : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (phrase : Syntax.Core.Phrase current (.code grade ty))
    {erased : Syntax.Core.Phrase paired.scope.erased (.code grade ty)}
    (strengthened : Syntax.Binding.PartialRenaming.renameOption phrase paired.scope.drop =
      some erased)
    (sampler : Syntax.Core.Phrase paired.scope'.erased (.code grade' (.product ty weight)))
    (safe : Safe erased Measure.Set.univ) (safe' : Safe sampler Measure.Set.univ)
    (weighs : ∀ (input : (Space.Types.environment paired.scope'.erased).Carrier) t t',
      family ty t t' →
      Measure.lintegral
          (Space.Monad.Laws.embed grade (Space.Types.space ty)
            (Safe.Meaning.meaning erased safe (paired.down input))).val t =
        Measure.lintegral
          (Space.Monad.Laws.embed grade' (Space.Types.space (.product ty weight))
            (Safe.Meaning.meaning sampler safe' input)).val t') :
    KeepingAt family paired phrase (sampler.rename paired.insert') := by
  obtain rfl := paired.insert_erased strengthened
  exact keeping_inserted paired erased sampler safe safe' weighs

/-- A call of `again` at a state that never names it: the sampler calls its own
recursion at the same state. -/
@[trust_claim] theorem keeping_call (argument : Syntax.Core.Phrase current (.val state))
    {erased : Syntax.Core.Phrase paired.scope.erased (.val state)}
    (strengthened : Syntax.Binding.PartialRenaming.renameOption argument paired.scope.drop =
      some erased)
    (safe : Safe erased Measure.Set.univ) :
    KeepingAt family paired (.force (.app (.var paired.scope.again) argument))
      (.force (.app (.var paired.scope'.again) ((erased.subst paired.values).rename
        paired.insert'))) := by
  obtain rfl := paired.insert_erased strengthened
  intro region region'
  have substituted : Safe (erased.subst paired.values) Measure.Set.univ :=
    Safe.subst erased paired.values (Paired.values_safe paired) safe
  have regionSafe : Safe (erased.rename paired.insert) region :=
    Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename erased paired.insert safe)
  have regionSafe' : Safe ((erased.subst paired.values).rename paired.insert') region' :=
    Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.rename (erased.subst paired.values) paired.insert' substituted)
  obtain ⟨reads, value⟩ := Induction.fixChild_call_operator paired.scope (everywhere state context)
    _ (paired.omits_insert erased) regionSafe (fun _ => trivial)
  obtain ⟨reads', value'⟩ := Induction.fixChild_call_operator paired.scope'
    (everywhere state context) _ (paired.omits_insert' (erased.subst paired.values)) regionSafe'
    (fun _ => trivial)
  refine ⟨reads, reads', fun f g agree q q' related t t' paired_ => ?_⟩
  rw [value f q, value' g q']
  refine agree _ _ ?_ t t' paired_
  show (_, _) = (_, _)
  rw [paired.meaningOn_insert erased safe regionSafe q,
    paired.meaningOn_insert' (erased.subst paired.values) substituted regionSafe' q',
    paired.meaning_values erased safe substituted,
    show paired.erase q.val = paired.down (paired.erase' q'.val) from related,
    paired.outer_related related]

/-- A case split on a scrutinee that never names `again`: the sampler splits on
the same scrutinee, and its branches keep the target's. -/
@[trust_claim] theorem keeping_cases {grade grade' : Syntax.Type.Grade}
    {left right ty : Syntax.Type.Ty} (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    {erased : Syntax.Core.Phrase paired.scope.erased (.val (.sum left right))}
    (strengthened : Syntax.Binding.PartialRenaming.renameOption scrutinee paired.scope.drop =
      some erased)
    (safe : Safe erased Measure.Set.univ)
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    {first' : Syntax.Core.Phrase (left :: current') (.code grade' (.product ty weight))}
    {second' : Syntax.Core.Phrase (right :: current') (.code grade' (.product ty weight))}
    (named : paired.scope.omits (.sumCases scrutinee first second) = false)
    (named' : paired.scope'.omits
      (.sumCases ((erased.subst paired.values).rename paired.insert') first' second') = false)
    (firsts : KeepingAt family (.plain left paired) first first')
    (seconds : KeepingAt family (.plain right paired) second second') :
    KeepingAt family paired (.sumCases scrutinee first second)
      (.sumCases ((erased.subst paired.values).rename paired.insert') first' second') := by
  obtain rfl := paired.insert_erased strengthened
  intro region region'
  have substituted : Safe (erased.subst paired.values) Measure.Set.univ :=
    Safe.subst erased paired.values (Paired.values_safe paired) safe
  have regionSafe : Safe (erased.rename paired.insert) region :=
    Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename erased paired.insert safe)
  have regionSafe' : Safe ((erased.subst paired.values).rename paired.insert') region' :=
    Safe.safe_restrict _ (fun _ _ => trivial)
      (Safe.rename (erased.subst paired.values) paired.insert' substituted)
  obtain ⟨firstReads, firstReads', firstKeeps⟩ :=
    firsts (region.leftCases (Safe.meaningOn _ region regionSafe))
      (region'.leftCases (Safe.meaningOn _ region' regionSafe'))
  obtain ⟨secondReads, secondReads', secondKeeps⟩ :=
    seconds (region.rightCases (Safe.meaningOn _ region regionSafe))
      (region'.rightCases (Safe.meaningOn _ region' regionSafe'))
  obtain ⟨reads, value⟩ := Induction.fixChild_cases_operator paired.scope
    (everywhere state context) _ first second named (paired.omits_insert erased) regionSafe
    firstReads secondReads
  obtain ⟨reads', value'⟩ := Induction.fixChild_cases_operator paired.scope'
    (everywhere state context) _ first' second' named'
    (paired.omits_insert' (erased.subst paired.values)) regionSafe' firstReads' secondReads'
  refine ⟨reads, reads', fun f g agree q q' related t t' paired_ => ?_⟩
  have same : Safe.meaningOn _ region regionSafe q = Safe.meaningOn _ region' regionSafe' q' := by
    rw [paired.meaningOn_insert erased safe regionSafe q,
      paired.meaningOn_insert' (erased.subst paired.values) substituted regionSafe' q',
      paired.meaning_values erased safe substituted,
      show paired.erase q.val = paired.down (paired.erase' q'.val) from related]
  cases selected : Safe.meaningOn _ region regionSafe q with
  | inl value_ =>
      rw [(value f q).1 value_ selected, (value' g q').1 value_ (same.symm.trans selected)]
      exact firstKeeps f g agree ⟨(value_, q.val), q.property, selected⟩
        ⟨(value_, q'.val), q'.property, same.symm.trans selected⟩
        (show (value_, paired.erase q.val) = (value_, paired.down (paired.erase' q'.val)) by
          rw [show paired.erase q.val = paired.down (paired.erase' q'.val) from related])
        t t' paired_
  | inr value_ =>
      rw [(value f q).2 value_ selected, (value' g q').2 value_ (same.symm.trans selected)]
      exact secondKeeps f g agree ⟨(value_, q.val), q.property, selected⟩
        ⟨(value_, q'.val), q'.property, same.symm.trans selected⟩
        (show (value_, paired.erase q.val) = (value_, paired.down (paired.erase' q'.val)) by
          rw [show paired.erase q.val = paired.down (paired.erase' q'.val) from related])
        t t' paired_

end Cases

/-! ### Binds -/

section Bind

/-- The sampler's result after a weighted bind's continuation: the
continuation's value, weighed by the source's weight and its own. -/
@[trust_claim] def multiply {current : Syntax.Core.Ctx} {first ty : Syntax.Type.Ty} :
    Syntax.Core.Phrase (.product ty weight :: .product first weight :: current)
      (.val (.product ty weight)) := ch% firstSample, sample ⊢ (sample.1, firstSample.2 * sample.2)

@[trust_claim] theorem multiply_safe {current : Syntax.Core.Ctx} {first ty : Syntax.Type.Ty}
    (region : Safe.Region (.product ty weight :: .product first weight :: current)) :
    Safe (multiply (current := current) (first := first) (ty := ty)) region :=
  Safe.pair (Safe.projectFirst (Safe.var _))
    (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.projectSecond (Safe.var _)))

/-- A sampler continuation under a weighted binder, followed by the product of
the carried weight and its own. -/
@[reducible] def reweigh {current : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.product first weight :: current) (.code grade (.product ty weight))) :
    Syntax.Core.Phrase (.product first weight :: current)
      (.code (Syntax.Type.Grade.join grade .sfin) (.product ty weight)) :=
  ch% do
    let sample ← body
    lift (pure multiply)

@[trust_claim] theorem multiply_omits {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    (scope : Safe.FixScope state result context current) (first ty : Syntax.Type.Ty) :
    ((scope.cons (.product first weight)).cons (.product ty weight)).omits
      (Syntax.Core.Phrase.lift (.ret (multiply (current := current) (first := first) (ty := ty)))) =
        true :=
  rfl

/-- The multiplied pair: the continuation's value, with the product weight. -/
@[trust_claim] theorem multiply_meaningOn {current : Syntax.Core.Ctx} {first ty : Syntax.Type.Ty}
    (region : Safe.Region (.product ty weight :: .product first weight :: current))
    (point : region.space.Carrier) :
    Safe.meaningOn (multiply (current := current) (first := first) (ty := ty)) region
        (multiply_safe region) point =
      (point.val.1.1, Real.NNReal.mul point.val.2.1.2 point.val.1.2) := by
  rw [Safe.Meaning.meaningOn_eq_meaning _ (multiply_safe _) _ point]
  refine (Safe.Rules.pair_apply _ _ (multiply_safe _) (Safe.projectFirst (Safe.var _))
    (Safe.binary _ (Safe.projectSecond (Safe.var _)) (Safe.projectSecond (Safe.var _)))
    point.val).trans ?_
  rw [Safe.Rules.projectFirst_apply _ _ (Safe.var _),
    Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var _))
      (Safe.projectSecond (Safe.var _)),
    Safe.Rules.projectSecond_apply _ _ (Safe.var _), Safe.Rules.projectSecond_apply _ _ (Safe.var _)]
  simp only [Safe.Values.var_apply]
  rfl

/-- A bind names `again` where its source or its continuation does. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.omits_bind
    {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    (scope : Safe.FixScope state result context current) {left right : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} (source : Syntax.Core.Phrase current (.code left first))
    (body : Syntax.Core.Phrase (first :: current) (.code right ty)) :
    scope.omits (.bind source body) = (scope.omits source && (scope.cons first).omits body) := by
  show (Syntax.Core.Phrase.bind <$> Syntax.Binding.PartialRenaming.renameOption source scope.drop <*>
      Syntax.Binding.PartialRenaming.renameOption body
        (Syntax.Binding.PartialRenaming.lift scope.drop)).isSome =
    ((Syntax.Binding.PartialRenaming.renameOption source scope.drop).isSome &&
      (Syntax.Binding.PartialRenaming.renameOption body
        (Syntax.Binding.PartialRenaming.lift scope.drop)).isSome)
  cases Syntax.Binding.PartialRenaming.renameOption source scope.drop <;>
    cases Syntax.Binding.PartialRenaming.renameOption body
      (Syntax.Binding.PartialRenaming.lift scope.drop) <;> rfl

/-- A case split names `again` where its scrutinee or a branch does. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.FixScope.omits_sumCases
    {state result : Syntax.Type.Ty} {context current : Syntax.Core.Ctx}
    (scope : Safe.FixScope state result context current) {grade : Syntax.Type.Grade}
    {left right ty : Syntax.Type.Ty} (scrutinee : Syntax.Core.Phrase current (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: current) (.code grade ty))
    (second : Syntax.Core.Phrase (right :: current) (.code grade ty)) :
    scope.omits (.sumCases scrutinee first second) =
      (scope.omits scrutinee && (scope.cons left).omits first &&
        (scope.cons right).omits second) := by
  show (Syntax.Core.Phrase.sumCases <$>
      Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop <*>
      Syntax.Binding.PartialRenaming.renameOption first
        (Syntax.Binding.PartialRenaming.lift scope.drop) <*>
      Syntax.Binding.PartialRenaming.renameOption second
        (Syntax.Binding.PartialRenaming.lift scope.drop)).isSome =
    ((Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop).isSome &&
      (Syntax.Binding.PartialRenaming.renameOption first
        (Syntax.Binding.PartialRenaming.lift scope.drop)).isSome &&
      (Syntax.Binding.PartialRenaming.renameOption second
        (Syntax.Binding.PartialRenaming.lift scope.drop)).isSome)
  cases Syntax.Binding.PartialRenaming.renameOption scrutinee scope.drop <;>
    cases Syntax.Binding.PartialRenaming.renameOption first
      (Syntax.Binding.PartialRenaming.lift scope.drop) <;>
    cases Syntax.Binding.PartialRenaming.renameOption second
      (Syntax.Binding.PartialRenaming.lift scope.drop) <;> rfl

/-- Reweighing a continuation names `again` where the continuation does. -/
@[trust_claim] theorem omits_reweigh {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} (scope : Safe.FixScope state result context current)
    {grade : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.product first weight :: current) (.code grade (.product ty weight))) :
    (scope.cons (.product first weight)).omits (reweigh body) =
      (scope.cons (.product first weight)).omits body := by
  rw [Safe.FixScope.omits_bind, multiply_omits, Bool.and_true]

/-- A reweighed continuation reads, at every approximant and point, as the
continuation's reading there bound into the multiplied pair. -/
@[trust_claim] theorem reweigh_operator {state result : Syntax.Type.Ty}
    {context current : Syntax.Core.Ctx} (scope : Safe.FixScope state result context current)
    (invariant : Safe.Invariant state context) {grade : Syntax.Type.Grade} {first ty : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (.product first weight :: current) (.code grade (.product ty weight)))
    {region : Safe.Region (.product first weight :: current)}
    (reads : (Safe.fixChild (scope.cons (.product first weight)) body (Safe.denoteOn body region)
      (Safe.fixRead body (scope.cons (.product first weight)) invariant region)).Dom) :
    ∃ reweighs : (Safe.fixChild (scope.cons (.product first weight)) (reweigh body)
        (Safe.denoteOn (reweigh body) region)
        (Safe.fixRead (reweigh body) (scope.cons (.product first weight)) invariant region)).Dom,
      ∀ family point,
        ((Safe.fixChild (scope.cons (.product first weight)) (reweigh body)
                (Safe.denoteOn (reweigh body) region)
                (Safe.fixRead (reweigh body) (scope.cons (.product first weight)) invariant
                  region)).get
              reweighs).operator
            family point =
          SFinite.bind
            (((Safe.fixChild (scope.cons (.product first weight)) body (Safe.denoteOn body region)
                  (Safe.fixRead body (scope.cons (.product first weight)) invariant region)).get
                reads).operator
              family point)
            (Hom.comp (SFinite.unit (Space.Types.space (.product ty weight)))
              (Hom.comp (Safe.meaningOn multiply (region.extend (.product ty weight))
                  (multiply_safe _))
                (Hom.comp (region.extendMap (.product ty weight))
                  (Space.pair (Hom.identity _) (Hom.constant _ _ point))))) := by
  have multiplySafe : Safe (Syntax.Core.Phrase.lift (.ret (multiply (current := current)
      (first := first) (ty := ty)))) (region.extend (.product ty weight)) :=
    Safe.lift (Safe.ret (multiply_safe _))
  cases omitted : (scope.cons (.product first weight)).omits body with
  | false =>
      have named : (scope.cons (.product first weight)).omits (reweigh body) = false :=
        (omits_reweigh scope body).trans omitted
      obtain ⟨multiplyReads, multiplyValue⟩ := Induction.fixChild_own_operator
        ((scope.cons (.product first weight)).cons (.product ty weight)) invariant _
        (multiply_omits scope first ty) multiplySafe
      obtain ⟨reweighs, value⟩ := Induction.fixChild_bind_operator
        (scope.cons (.product first weight)) invariant body _ named reads multiplyReads
      refine ⟨reweighs, fun family point => (value family point).trans ?_⟩
      congr 1
      apply Hom.ext
      intro drawn
      exact (multiplyValue family _).trans
        (congrFun (congrArg Hom.toFun (Safe.Meaning.lift_ret _ multiplySafe)) _)
  | true =>
      have bodySafe : Safe body region :=
        StateLoop.fixChild_own_dom (scope.cons (.product first weight)) body omitted reads
      have omits : (scope.cons (.product first weight)).omits (reweigh body) = true :=
        (omits_reweigh scope body).trans omitted
      have reweighSafe : Safe (reweigh body) region :=
        Safe.Meaning.bind_safe body _ bodySafe multiplySafe
      obtain ⟨_, bodyValue⟩ := Induction.fixChild_own_operator (scope.cons (.product first weight))
        invariant body omitted bodySafe
      obtain ⟨reweighs, value⟩ := Induction.fixChild_own_operator
        (scope.cons (.product first weight)) invariant (reweigh body) omits reweighSafe
      refine ⟨reweighs, fun family point => ?_⟩
      rw [value family point, bodyValue family point,
        Safe.Meaning.bind_embed body _ reweighSafe bodySafe multiplySafe point]
      congr 1
      apply Hom.ext
      intro drawn
      exact congrFun (congrArg Hom.toFun (Safe.Meaning.lift_ret _ multiplySafe)) _

variable {current current' : Syntax.Core.Ctx} (paired : Paired state result context current current')

/-- A bind that names `again`: the sampler binds the source's sampler into the
continuation's under a weighted binder, and multiplies the weights. -/
@[trust_claim] theorem keeping_bind {left right left' right' : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    {source' : Syntax.Core.Phrase current' (.code left' (.product first weight))}
    {body' : Syntax.Core.Phrase (.product first weight :: current')
      (.code right' (.product ty weight))}
    (named : paired.scope.omits (.bind source body) = false)
    (named' : paired.scope'.omits (.bind source' (reweigh body')) = false)
    (sources : Keeping paired source source') (bodies : Keeping (.weighted first paired) body body') :
    Keeping paired (.bind source body) (.bind source' (reweigh body')) := by
  intro region region'
  obtain ⟨sourceReads, sourceReads', sourceKeeps⟩ := sources region region'
  obtain ⟨bodyReads, bodyReads', bodyKeeps⟩ :=
    bodies (region.extend first) (region'.extend (.product first weight))
  obtain ⟨reweighs, reweighValue⟩ := reweigh_operator paired.scope' (everywhere state context)
    body' bodyReads'
  obtain ⟨reads, value⟩ := Induction.fixChild_bind_operator paired.scope (everywhere state context)
    source body named sourceReads bodyReads
  obtain ⟨reads', value'⟩ := Induction.fixChild_bind_operator paired.scope'
    (everywhere state context) source' (reweigh body') named' sourceReads' reweighs
  refine ⟨reads, reads', fun f g agree q q' related t t' paired_ => ?_⟩
  have measurable' := (tests_measurable paired_).2
  obtain ⟨measurable, rfl⟩ := paired_
  rw [value f q, value' g q', SFinite.bind_val, SFinite.bind_val,
    Measure.Measure.lintegral_bind _ _ measurable, Measure.Measure.lintegral_bind _ _ measurable']
  refine sourceKeeps f g agree q q' related _ _ ⟨?_, funext fun drawn => ?_⟩
  · exact Measure.Kernel.lintegral_measurable
      (SFinite.toKernel (Hom.comp
        (((Safe.fixChild (paired.scope.cons first) body (Safe.denoteOn body (region.extend first))
              (Safe.fixRead body (paired.scope.cons first) (everywhere state context)
                (region.extend first))).get
            bodyReads).operator
          f)
        (Hom.comp (region.extendMap first) (Space.pair (Hom.identity _) (Hom.constant _ _ q)))))
      measurable
  · change Measure.lintegral
        (((Safe.fixChild (paired.scope'.cons (.product first weight)) (reweigh body')
              (Safe.denoteOn (reweigh body') (region'.extend (.product first weight)))
              (Safe.fixRead (reweigh body') (paired.scope'.cons (.product first weight))
                (everywhere state context) (region'.extend (.product first weight)))).get
            reweighs).operator g
          ((region'.extendMap (.product first weight)) (drawn, q'))).val _ =
      Real.ENNReal.mul (Real.ENNReal.finite drawn.2)
        (Measure.lintegral
          (((Safe.fixChild (paired.scope.cons first) body (Safe.denoteOn body (region.extend first))
                (Safe.fixRead body (paired.scope.cons first) (everywhere state context)
                  (region.extend first))).get
              bodyReads).operator f
            ((region.extendMap first) (drawn.1, q))).val t)
    rw [reweighValue g, SFinite.bind_val, Measure.Measure.lintegral_bind _ _ measurable']
    have inner : ∀ drawnNext : (Space.Types.space (.product ty weight)).Carrier,
        Measure.lintegral (SFinite.toKernel (Hom.comp
            (SFinite.unit (Space.Types.space (.product ty weight)))
            (Hom.comp (Safe.meaningOn multiply
                ((region'.extend (.product first weight)).extend (.product ty weight))
                (multiply_safe _))
              (Hom.comp ((region'.extend (.product first weight)).extendMap (.product ty weight))
                (Space.pair (Hom.identity _)
                  (Hom.constant _ _ ((region'.extendMap (.product first weight)) (drawn, q'))))))) drawnNext)
          (fun pair => Real.ENNReal.mul (Real.ENNReal.finite pair.2) (t pair.1)) =
        Real.ENNReal.mul (Real.ENNReal.finite drawn.2)
          (Real.ENNReal.mul (Real.ENNReal.finite drawnNext.2) (t drawnNext.1)) := by
      intro drawnNext
      show Measure.lintegral (SFinite.unit (Space.Types.space (.product ty weight))
          (Safe.meaningOn multiply
            ((region'.extend (.product first weight)).extend (.product ty weight))
            (multiply_safe _)
            (((region'.extend (.product first weight)).extendMap (.product ty weight))
              (drawnNext, (region'.extendMap (.product first weight)) (drawn, q'))))).val _ = _
      rw [multiply_meaningOn]
      change Measure.lintegral (Measure.Measure.dirac _ _) _ = _
      rw [Measure.lintegral_dirac _ _ measurable']
      change Real.ENNReal.mul (Real.ENNReal.finite (Real.NNReal.mul drawn.2 drawnNext.2))
          (t drawnNext.1) = _
      rw [← Real.ENNReal.finite_mul_finite, Real.ENNReal.mul_assoc]
    rw [Measure.lintegral_congr _ inner, Measure.lintegral_smul _ _ measurable']
    refine congrArg (Real.ENNReal.mul (Real.ENNReal.finite drawn.2)) ?_
    refine (bodyKeeps f g agree _ _ ?_ t _ ⟨measurable, rfl⟩).symm
    show (drawn.1, paired.erase q.val) = (drawn.1, paired.down (paired.erase' q'.val))
    rw [show paired.erase q.val = paired.down (paired.erase' q'.val) from related]

end Bind

/-! ### Naming `again` -/

section Omits

variable {current current' : Syntax.Core.Ctx} (paired : Paired state result context current current')

/-- A weighted bind's sampler names its `again` where the target bind names
the target's, when its parts do. -/
@[trust_claim] theorem omits_bind_reweigh {left right left' right' : Syntax.Type.Grade}
    {first ty : Syntax.Type.Ty} {source : Syntax.Core.Phrase current (.code left first)}
    {body : Syntax.Core.Phrase (first :: current) (.code right ty)}
    {source' : Syntax.Core.Phrase current' (.code left' (.product first weight))}
    {body' : Syntax.Core.Phrase (.product first weight :: current')
      (.code right' (.product ty weight))}
    (sources : paired.scope'.omits source' = paired.scope.omits source)
    (bodies : (Paired.weighted first paired).scope'.omits body' =
      (Paired.weighted first paired).scope.omits body) :
    paired.scope'.omits (.bind source' (reweigh body')) = paired.scope.omits (.bind source body) := by
  rw [Safe.FixScope.omits_bind paired.scope' source' (reweigh body'), omits_reweigh,
    Safe.FixScope.omits_bind paired.scope source body, sources]
  exact congrArg (paired.scope.omits source && ·) bodies

/-- A case split's sampler names its `again` where the target split names the
target's, when its branches do. -/
@[trust_claim] theorem omits_cases_insert {grade grade' : Syntax.Type.Grade}
    {left right ty : Syntax.Type.Ty} {scrutinee : Syntax.Core.Phrase current (.val (.sum left right))}
    {erased : Syntax.Core.Phrase paired.scope.erased (.val (.sum left right))}
    (strengthened : Syntax.Binding.PartialRenaming.renameOption scrutinee paired.scope.drop =
      some erased)
    {first : Syntax.Core.Phrase (left :: current) (.code grade ty)}
    {second : Syntax.Core.Phrase (right :: current) (.code grade ty)}
    {first' : Syntax.Core.Phrase (left :: current') (.code grade' (.product ty weight))}
    {second' : Syntax.Core.Phrase (right :: current') (.code grade' (.product ty weight))}
    (firsts : (Paired.plain left paired).scope'.omits first' =
      (Paired.plain left paired).scope.omits first)
    (seconds : (Paired.plain right paired).scope'.omits second' =
      (Paired.plain right paired).scope.omits second) :
    paired.scope'.omits
        (.sumCases ((erased.subst paired.values).rename paired.insert') first' second') =
      paired.scope.omits (.sumCases scrutinee first second) := by
  obtain rfl := paired.insert_erased strengthened
  rw [Safe.FixScope.omits_sumCases, Safe.FixScope.omits_sumCases, paired.omits_insert',
    paired.omits_insert]
  exact congr (congrArg (fun named named' => true && named && named') firsts) seconds

end Omits

/-! ### The recursion -/

/-- A sampler body that keeps a target's at their roots recurses safely from
any initial state safe everywhere. -/
@[trust_claim] theorem fix_sampler_safe {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : Keeping .root body body') (initSafe : Safe init Measure.Set.univ) :
    Safe (.fix init body') Measure.Set.univ := by
  obtain ⟨_, reads', _⟩ := keeping (everywhere state context).body
    (everywhere state context).body
  exact Law.fix_safe initSafe (everywhere state context)
    (Safe.Invariant.anyState_measurableOver Measure.Set.univ) (fun _ => trivial) reads'

/-- At the same approximant points, agreement on the weighted tests is the
square from the point mass with the weighted lane as exit. -/
@[trust_claim] theorem agree_iff_commutes
    (f : SFinite.FamilyHom (everywhere state context).space (Space.Types.space result))
    (g : SFinite.FamilyHom (everywhere state context).space
      (Space.Types.space (.product result weight))) :
    SFinite.Agree Same (tests result) f g ↔
      ∀ point, Square.Commutes (SFinite.unit _) f g
        (SFinite.weightedLane (Space.Types.space result)) point := by
  refine ⟨fun agree point => ?_, fun square point point' same t _ paired => ?_⟩
  · show SFinite.bind (SFinite.pure _ point) f = _
    rw [SFinite.pure_bind]
    exact (Square.bind_weightedLane_iff _ _).mpr fun t measurable =>
      agree point point rfl t _ ⟨measurable, rfl⟩
  · obtain ⟨measurable, rfl⟩ := paired
    obtain rfl : point = point' := Subtype.ext same
    have equal : SFinite.bind (SFinite.pure _ point) f = _ := square point
    rw [SFinite.pure_bind] at equal
    exact (Square.bind_weightedLane_iff _ _).mp equal t measurable

/-- A weighted sampler of `fix init body` at the law: where the sampler's body
keeps the target's at their roots, the target's law is the sampler's read
through the weighted lane, at every environment. -/
@[trust_claim] theorem fix_commutes {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : Keeping .root body body') (initSafe : Safe init Measure.Set.univ) :
    ∃ (safe : Safe (.fix init body) Measure.Set.univ)
      (safe' : Safe (.fix init body') Measure.Set.univ),
      ∀ point, Safe.meaningOn (.fix init body) Measure.Set.univ safe point =
        SFinite.bind (Safe.meaningOn (.fix init body') Measure.Set.univ safe' point)
          (SFinite.weightedLane (Space.Types.space result)) := by
  obtain ⟨reads, reads', keeps⟩ := keeping (everywhere state context).body
    (everywhere state context).body
  have root : ∀ point,
      everywhere state context ((Safe.denoteOn init Measure.Set.univ).get initSafe point,
        point.val) := fun _ => trivial
  have safe : Safe (.fix init body) Measure.Set.univ :=
    Law.fix_safe initSafe (everywhere state context)
      (Safe.Invariant.anyState_measurableOver Measure.Set.univ) root reads
  have safe' : Safe (.fix init body') Measure.Set.univ :=
    Law.fix_safe initSafe (everywhere state context)
      (Safe.Invariant.anyState_measurableOver Measure.Set.univ) root reads'
  have step := Induction.keeps_operator reads reads' keeps (related := Same) fun x x' same => by
    show (x.val.1, x.val.2) = (x'.val.1, x'.val.2)
    rw [show x.val = x'.val from same]
  have least := Square.Commutes.fix (entry := SFinite.unit _)
    (exit := SFinite.weightedLane (Space.Types.space result))
    (Law.fixOperator body (everywhere state context) reads)
    (Law.fixOperator body' (everywhere state context) reads') (fun _ => True)
    fun _ unfolded point _ => (agree_iff_commutes _ _).mp
      (step _ _ ((agree_iff_commutes _ _).mpr fun point => unfolded point trivial)) point
  refine ⟨safe, safe', fun point => ?_⟩
  rw [Law.fix_get safe (everywhere state context) initSafe root reads point,
    Law.fix_get safe' (everywhere state context) initSafe root reads' point]
  have square : SFinite.bind (SFinite.pure _ (Law.fixStart initSafe root point)) _ = _ :=
    least _ trivial
  rw [SFinite.pure_bind] at square
  exact square

/-- A weighted sampler of `fix init body`: where the sampler's body keeps the
target's at their roots, the sampler weighs every measurable test as the
target's law integrates it, at every environment. -/
@[trust_claim] theorem fix_lintegral {init : Syntax.Core.Phrase context (.val state)}
    {body : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin result) :: context)
      (.code .sfin result)}
    {body' : Syntax.Core.Phrase (state :: .arrow state (.thunk .sfin (.product result weight)) ::
      context) (.code .sfin (.product result weight))}
    (keeping : Keeping .root body body') (initSafe : Safe init Measure.Set.univ) :
    ∃ (safe : Safe (.fix init body) Measure.Set.univ)
      (safe' : Safe (.fix init body') Measure.Set.univ),
      ∀ point {t : (Space.Types.space result).Carrier → Real.ENNReal},
        Measure.ENNRealMeasurable (Space.Types.space result).toMeasurable t →
          Measure.lintegral (Safe.meaningOn (.fix init body) Measure.Set.univ safe point).val t =
            Measure.lintegral (Safe.meaningOn (.fix init body') Measure.Set.univ safe' point).val
              (fun pair => Real.ENNReal.mul (Real.ENNReal.finite pair.2) (t pair.1)) := by
  obtain ⟨safe, safe', square⟩ := fix_commutes keeping initSafe
  exact ⟨safe, safe', fun point _ measurable =>
    (Square.bind_weightedLane_iff _ _).mp (square point) _ measurable⟩

end RePPL.Ch.Meaning.Fix.Weighted
