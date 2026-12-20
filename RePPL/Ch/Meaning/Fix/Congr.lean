module

public import RePPL.Ch.Meaning.Fix.Instantiation
public import RePPL.Ch.Meaning.Fix.Law
public import RePPL.Ch.Meaning.Rewrite
public import RePPL.Ch.Meaning.Safe.Accept
public import RePPL.Ch.Meaning.Safe.PartialRenaming
public import RePPL.Ch.Meaning.Fold.Laws
meta import Trust.Claim

@[expose] public section

/-!
# A `fix` rewrites with its body

`fix init body` means the least law of its body's positive reading (`fixRead`),
not of the body's meaning, so a rewrite of the body carries to the `fix` only
where both bodies read. `Readable` is that reading's four cases, as `fixRead`
reads them:
- `own`: a child that never names `again`, given by its strengthening past
  `again` (`renameOption` at the scope's `drop`), safe everywhere;
- `call`: `force (app again s)` at a strengthened state, safe everywhere;
- `bind`: a bind that names `again`, of readable children;
- `cases`: a case split that names `again`, on a strengthened scrutinee safe
  everywhere, of readable branches.

A readable child reads on every region of the invariant that holds every state
at every environment, and its reading at an approximant family is its own
meaning with `again` holding the family (`Readable.specializes`). The scopes the
reading opens (`Opened`) carry an environment to that one (`Opened.realize`),
and a strengthened child reads the same there (`Opened.meaning_realize`). This
is `Fix.Kernel.KernelRead.specializes` at any carrier.

Two readable bodies whose meanings rewrite have one operator, so one least law,
and the `fix`es rewrite (`fix_congr_lawRefines`). `readable` decides `Readable`
from an `Accept`, which certifies the strengthened pieces safe everywhere
(`readable_sound`).
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fix.Congr

open Probability Probability.QuasiBorel
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Syntax.Binding.PartialRenaming (renameOption rename_of_renameOption)
open RePPL.Ch.Syntax.Binding (PartialRenaming Substitution)
open RePPL.Ch.Meaning.Safe (Accept)

variable {state result : Ty} {context : Ctx}

/-- The approximant families a `fix` body reads, over every state at every
environment. -/
abbrev Family (state result : Ty) (context : Ctx) : Type :=
  SFinite.FamilyHom (Safe.Invariant.space (Measure.Set.univ : Safe.Invariant state context))
    (Space.Types.space result)

/-- The scopes a `fix` body's reading opens: the body's own, then one binder
at a time. -/
inductive Opened : {current : Ctx} → Safe.FixScope state result context current → Type where
  | root : Opened (Safe.FixScope.root state result context)
  | cons {current : Ctx} {scope : Safe.FixScope state result context current}
      (opened : Opened scope) (bound : Ty) : Opened (scope.cons bound)

namespace Opened

/-- Each erased variable, renamed back into the opened context. -/
def insert : {current : Ctx} → {scope : Safe.FixScope state result context current} →
    Opened scope → Syntax.Binding.Renaming scope.erased current
  | _, _, .root => Kernel.Built.rootInsert
  | _, _, .cons opened _ => Syntax.Binding.Renaming.lift opened.insert

/-- Renaming an erased variable back undoes the erasure. -/
theorem insert_drop :
    {current : Ctx} → {scope : Safe.FixScope state result context current} →
      (opened : Opened scope) →
      ∀ {ty : Ty} (boundVar : Var current ty) (image : Var scope.erased ty),
        scope.drop boundVar = some image → opened.insert image = boundVar
  | _, _, .root, _, .head, _, found => by
      cases found
      rfl
  | _, _, .root, _, .tail .head, _, found => by cases found
  | _, _, .root, _, .tail (.tail _), _, found => by
      cases found
      rfl
  | _, _, .cons _ _, _, .head, _, found => by
      cases found
      rfl
  | _, _, .cons (scope := scope) opened _, _, .tail boundVar, image, found => by
      change Var.tail <$> scope.drop boundVar = some image at found
      revert found
      cases dropped : scope.drop boundVar with
      | none => intro found; cases found
      | some outer =>
          intro found
          cases found
          exact congrArg Var.tail (insert_drop opened boundVar outer dropped)

/-- An environment of the opened context with `again` holding the family at
the outer environment. -/
noncomputable def realize (family : Family state result context) :
    {current : Ctx} → {scope : Safe.FixScope state result context current} →
      Opened scope → (Space.Types.environment current).Carrier →
        (Space.Types.environment current).Carrier
  | _, _, .root => fun point => (point.1, (Instantiation.againAt family point.2.2, point.2.2))
  | _, _, .cons opened _ => fun point => (point.1, opened.realize family point.2)

variable (family : Family state result context)

/-- Realizing `again` keeps every erased variable. -/
theorem lookup_insert_realize :
    {current : Ctx} → {scope : Safe.FixScope state result context current} →
      (opened : Opened scope) →
      ∀ {ty : Ty} (boundVar : Var scope.erased ty) (point : (Space.Types.environment current).Carrier),
        Space.Types.lookup (opened.insert boundVar) (opened.realize family point) =
          Space.Types.lookup (opened.insert boundVar) point
  | _, _, .root, _, .head, _ => rfl
  | _, _, .root, _, .tail _, _ => rfl
  | _, _, .cons _ _, _, .head, _ => rfl
  | _, _, .cons opened _, _, .tail boundVar, point =>
      lookup_insert_realize opened boundVar point.2

/-- A realized `again` holds the family at the outer environment. -/
theorem again_realize :
    {current : Ctx} → {scope : Safe.FixScope state result context current} →
      (opened : Opened scope) → ∀ point : (Space.Types.environment current).Carrier,
        Space.Types.lookup scope.again (opened.realize family point) =
          Instantiation.againAt family (scope.outer point)
  | _, _, .root, _ => rfl
  | _, _, .cons opened _, point => again_realize opened point.2

/-- A strengthened phrase means the same with `again` realized. -/
theorem meaning_realize {current : Ctx} {scope : Safe.FixScope state result context current}
    (opened : Opened scope) {judgment : Judgment} {phrase : Phrase current judgment}
    {dropped : Phrase scope.erased judgment} (found : renameOption phrase scope.drop = some dropped)
    (droppedSafe : Safe dropped Measure.Set.univ) (phraseSafe : Safe phrase Measure.Set.univ)
    (point : (Space.Types.environment current).Carrier) :
    Safe.Meaning.meaning phrase phraseSafe (opened.realize family point) =
      Safe.Meaning.meaning phrase phraseSafe point := by
  have renamed := rename_of_renameOption phrase scope.drop opened.insert opened.insert_drop found
  subst renamed
  exact (Safe.Meaning.rename_at dropped droppedSafe opened.insert phraseSafe _
      (Space.Renaming.renameEnvironment opened.insert point) fun boundVar =>
        (lookup_insert_realize family opened boundVar point).trans
          (Space.Traversal.lookup_assemble
            (fun boundVar => Space.Types.lookup (opened.insert boundVar)) boundVar point).symm).trans
    (Safe.Meaning.rename_at dropped droppedSafe opened.insert phraseSafe point _ fun boundVar =>
      (Space.Traversal.lookup_assemble
        (fun boundVar => Space.Types.lookup (opened.insert boundVar)) boundVar point).symm).symm

/-- Erasing a variable renamed back gives the variable. -/
theorem drop_insert :
    {current : Ctx} → {scope : Safe.FixScope state result context current} →
      (opened : Opened scope) → ∀ {ty : Ty} (image : Var scope.erased ty),
        scope.drop (opened.insert image) = some image
  | _, _, .root, _, .head => rfl
  | _, _, .root, _, .tail _ => rfl
  | _, _, .cons _ _, _, .head => rfl
  | _, _, .cons (scope := scope) opened _, _, .tail image => by
      show PartialRenaming.lift scope.drop (.tail (opened.insert image)) = _
      rw [PartialRenaming.lift_tail, drop_insert opened image]
      rfl

/-- A value for each variable of a `fix` body's context over the erased one: each kept
variable as itself, and `again` as the call that fails. -/
def rootFill : Substitution (state :: .arrow state (.thunk .sfin result) :: context) (state :: context) :=
  Substitution.lift (Substitution.single (.lam (.thunk .fail)))

theorem rootFill_safe : ∀ {ty : Ty}
    (boundVar : Var (state :: .arrow state (.thunk .sfin result) :: context) ty),
    Safe (rootFill boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.rename _ _ (Safe.lam (Safe.thunk Safe.fail))
  | _, .tail (.tail outer) => Safe.rename _ _ (Safe.var outer)

/-- `rootFill` beneath the binders a scope has opened. -/
noncomputable def fill : {current : Ctx} → {scope : Safe.FixScope state result context current} →
    Opened scope → Substitution current scope.erased
  | _, _, .root => rootFill
  | _, _, .cons opened bound => Substitution.lift (opened.fill)

theorem fill_safe : {current : Ctx} → {scope : Safe.FixScope state result context current} →
    (opened : Opened scope) → ∀ {ty : Ty} (boundVar : Var current ty),
      Safe (opened.fill boundVar) Measure.Set.univ
  | _, _, .root, _, boundVar => rootFill_safe boundVar
  | _, _, .cons _ _, _, .head => Safe.var _
  | _, _, .cons opened _, _, .tail boundVar => Safe.rename _ _ (opened.fill_safe boundVar)

/-- What a phrase safe everywhere drops to is safe everywhere. -/
theorem dropped_safe {current : Ctx} {scope : Safe.FixScope state result context current}
    (opened : Opened scope) {judgment : Judgment} {phrase : Phrase current judgment}
    {dropped : Phrase scope.erased judgment} (found : renameOption phrase scope.drop = some dropped)
    (safe : Safe phrase Measure.Set.univ) : Safe dropped Measure.Set.univ :=
  Safe.PartialRenaming.safe_of_renameOption phrase dropped scope.drop found opened.fill opened.fill_safe safe

end Opened

/-- The children a `fix` body's reading reads, in `fixRead`'s four cases. -/
inductive Readable : {current : Ctx} → {scope : Safe.FixScope state result context current} →
    Opened scope → {grade : Grade} → {ty : Ty} → Code current grade ty → Prop where
  | own {current : Ctx} {scope : Safe.FixScope state result context current}
      {opened : Opened scope} {grade : Grade} {ty : Ty} {code : Code current grade ty}
      {dropped : Code scope.erased grade ty} (found : renameOption code scope.drop = some dropped)
      (safe : Safe dropped Measure.Set.univ) : Readable opened code
  | call {current : Ctx} {scope : Safe.FixScope state result context current}
      {opened : Opened scope} {argument : Val current state} {dropped : Val scope.erased state}
      (found : renameOption argument scope.drop = some dropped)
      (safe : Safe dropped Measure.Set.univ) :
      Readable opened (.force (.app (.var scope.again) argument))
  | bind {current : Ctx} {scope : Safe.FixScope state result context current}
      {opened : Opened scope} {left right : Grade} {first ty : Ty} {source : Code current left first}
      {body : Code (first :: current) right ty}
      (named : scope.omits (Phrase.bind source body) = false) (sources : Readable opened source)
      (bodies : Readable (opened.cons first) body) : Readable opened (.bind source body)
  | cases {current : Ctx} {scope : Safe.FixScope state result context current}
      {opened : Opened scope} {left right ty : Ty} {grade : Grade}
      {scrutinee : Val current (.sum left right)} {first : Code (left :: current) grade ty}
      {second : Code (right :: current) grade ty} {dropped : Val scope.erased (.sum left right)}
      (named : scope.omits (Phrase.sumCases scrutinee first second) = false)
      (found : renameOption scrutinee scope.drop = some dropped)
      (safe : Safe dropped Measure.Set.univ) (firsts : Readable (opened.cons left) first)
      (seconds : Readable (opened.cons right) second) :
      Readable opened (.sumCases scrutinee first second)

/-- A strengthened phrase is safe everywhere when its strengthening is. -/
theorem strengthened_safe {current : Ctx} {scope : Safe.FixScope state result context current}
    (opened : Opened scope) {judgment : Judgment} {phrase : Phrase current judgment}
    {dropped : Phrase scope.erased judgment} (found : renameOption phrase scope.drop = some dropped)
    (safe : Safe dropped Measure.Set.univ) : Safe phrase Measure.Set.univ := by
  have renamed := rename_of_renameOption phrase scope.drop opened.insert opened.insert_drop found
  subst renamed
  exact Safe.rename dropped opened.insert safe

/-- A readable child that omits `again` is its own: it drops `again`, to code safe
everywhere. -/
theorem Readable.owned {current : Ctx} {scope : Safe.FixScope state result context current}
    {opened : Opened scope} {grade : Grade} {ty : Ty} {code : Code current grade ty}
    (readable : Readable opened code) (omits : scope.omits code = true) :
    ∃ dropped, renameOption code scope.drop = some dropped ∧ Safe dropped Measure.Set.univ := by
  cases readable with
  | own found safe => exact ⟨_, found, safe⟩
  | call found safe => rw [Safe.FixScope.omits_call] at omits; cases omits
  | bind named _ _ => rw [named] at omits; cases omits
  | cases named _ _ _ _ => rw [named] at omits; cases omits

/-- A bind of readable parts is readable, whether or not it names `again`. -/
theorem Readable.ofBind {current : Ctx} {scope : Safe.FixScope state result context current}
    {opened : Opened scope} {left right : Grade} {first ty : Ty} {source : Code current left first}
    {body : Code (first :: current) right ty} (sources : Readable opened source)
    (bodies : Readable (opened.cons first) body) : Readable opened (.bind source body) := by
  cases named : scope.omits (Phrase.bind source body) with
  | false => exact .bind named sources bodies
  | true =>
      have both := named
      unfold Safe.FixScope.omits at both
      simp only [phrase_walk] at both
      cases sourceFound : renameOption source scope.drop with
      | none => rw [sourceFound] at both; cases both
      | some sourceDropped =>
          cases bodyFound : renameOption body (PartialRenaming.lift scope.drop) with
          | none => rw [sourceFound, bodyFound] at both; cases both
          | some bodyDropped =>
              obtain ⟨_, sourceFound', sourceSafe⟩ := sources.owned (congrArg Option.isSome sourceFound)
              obtain ⟨_, bodyFound', bodySafe⟩ := bodies.owned (congrArg Option.isSome bodyFound)
              refine .own (dropped := .bind _ _) ?_ (Safe.Meaning.bind_safe _ _ sourceSafe bodySafe)
              simp only [phrase_walk]
              rw [sourceFound']
              erw [bodyFound']
              rfl

/-- A case split of readable branches is readable, whether or not it names `again`. -/
theorem Readable.ofCases {current : Ctx} {scope : Safe.FixScope state result context current}
    {opened : Opened scope} {left right ty : Ty} {grade : Grade}
    {scrutinee : Val current (.sum left right)} {first : Code (left :: current) grade ty}
    {second : Code (right :: current) grade ty} {dropped : Val scope.erased (.sum left right)}
    (found : renameOption scrutinee scope.drop = some dropped) (safe : Safe dropped Measure.Set.univ)
    (firsts : Readable (opened.cons left) first) (seconds : Readable (opened.cons right) second) :
    Readable opened (.sumCases scrutinee first second) := by
  cases named : scope.omits (Phrase.sumCases scrutinee first second) with
  | false => exact .cases named found safe firsts seconds
  | true =>
      have both := named
      unfold Safe.FixScope.omits at both
      simp only [phrase_walk] at both
      rw [found] at both
      cases firstFound : renameOption first (PartialRenaming.lift scope.drop) with
      | none => rw [firstFound] at both; cases both
      | some firstDropped =>
          cases secondFound : renameOption second (PartialRenaming.lift scope.drop) with
          | none => rw [firstFound, secondFound] at both; cases both
          | some secondDropped =>
              obtain ⟨_, firstFound', firstSafe⟩ := firsts.owned (congrArg Option.isSome firstFound)
              obtain ⟨_, secondFound', secondSafe⟩ := seconds.owned (congrArg Option.isSome secondFound)
              refine .own (dropped := .sumCases dropped _ _) ?_
                (Fold.Laws.sumCases_safe_everywhere safe firstSafe secondSafe)
              simp only [phrase_walk]
              rw [found]
              erw [firstFound', secondFound']
              rfl

/-- A readable child is safe everywhere, reads on every region, and its reading
at an approximant family is its meaning with `again` holding the family. -/
@[trust_claim] theorem Readable.specializes {current : Ctx}
    {scope : Safe.FixScope state result context current} {opened : Opened scope} {grade : Grade}
    {ty : Ty} {code : Code current grade ty} (readable : Readable opened code) :
    ∃ safe : Safe code Measure.Set.univ,
      ∀ region : Safe.Region current,
        ∃ reads : (Safe.fixChild scope code (Safe.denoteOn code region)
            (Safe.fixRead code scope Measure.Set.univ region)).Dom,
          ∀ (family : Family state result context) point,
            ((Safe.fixChild scope code (Safe.denoteOn code region)
                    (Safe.fixRead code scope Measure.Set.univ region)).get
                  reads).operator
                family point =
              Space.Monad.Laws.embed grade (Space.Types.space ty)
                (Safe.Meaning.meaning code safe (opened.realize family point.val)) := by
  induction readable with
  | @own current scope opened grade ty code dropped found safe =>
      have codeSafe := strengthened_safe opened found safe
      refine ⟨codeSafe, fun region => ?_⟩
      have regional := Safe.safe_restrict code (fun _ _ => trivial) codeSafe (smaller := region)
      obtain ⟨reads, equal⟩ := Induction.fixChild_own_operator scope Measure.Set.univ code
        (congrArg Option.isSome found) regional
      refine ⟨reads, fun family point => (equal family point).trans ?_⟩
      exact congrArg (Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun
        ((Safe.Meaning.meaningOn_eq_meaning code codeSafe regional point).trans
          (Opened.meaning_realize family opened found safe codeSafe point.val).symm)
  | @call current scope opened argument dropped found safe =>
      have argumentSafe := strengthened_safe opened found safe
      have codeSafe := Safe.force (Safe.app (Safe.var scope.again) argumentSafe)
      refine ⟨codeSafe, fun region => ?_⟩
      have regional :=
        Safe.safe_restrict argument (fun _ _ => trivial) argumentSafe (smaller := region)
      obtain ⟨reads, equal⟩ := Induction.fixChild_call_operator scope Measure.Set.univ argument
        (congrArg Option.isSome found) regional (fun _ => trivial)
      refine ⟨reads, fun family point => (equal family point).trans ?_⟩
      rw [Safe.Values.force_apply _ _ (Safe.app (Safe.var scope.again) argumentSafe),
        Safe.Values.app_apply _ _ _ (Safe.var scope.again) argumentSafe, Safe.Values.var_apply,
        Opened.again_realize family opened point.val,
        Opened.meaning_realize family opened found safe argumentSafe point.val,
        ← Safe.Meaning.meaningOn_eq_meaning argument argumentSafe regional point]
      rfl
  | @bind current scope opened left right first ty source body named sources bodies sourceIH
      bodyIH =>
      obtain ⟨sourceSafe, sourceSpecializes⟩ := sourceIH
      obtain ⟨bodySafe, bodySpecializes⟩ := bodyIH
      have codeSafe := Safe.bind sourceSafe bodySafe
      refine ⟨codeSafe, fun region => ?_⟩
      obtain ⟨sourceReads, sourceEqual⟩ := sourceSpecializes region
      obtain ⟨bodyReads, bodyEqual⟩ := bodySpecializes (region.extend first)
      obtain ⟨reads, equal⟩ := Induction.fixChild_bind_operator scope Measure.Set.univ source body
        named sourceReads bodyReads
      refine ⟨reads, fun family point => (equal family point).trans ?_⟩
      rw [Safe.Meaning.bind_embed_everywhere source body codeSafe sourceSafe bodySafe
        (opened.realize family point.val)]
      apply SFinite.bind_congr (sourceEqual family point)
      intro value
      exact bodyEqual family (region.extendMap first (value, point))
  | @cases current scope opened left right ty grade scrutinee first second dropped named found safe
      firsts seconds firstIH secondIH =>
      have scrutineeSafe := strengthened_safe opened found safe
      obtain ⟨firstSafe, firstSpecializes⟩ := firstIH
      obtain ⟨secondSafe, secondSpecializes⟩ := secondIH
      have codeSafe := Fold.Laws.sumCases_safe_everywhere scrutineeSafe firstSafe secondSafe
      refine ⟨codeSafe, fun region => ?_⟩
      have regional :=
        Safe.safe_restrict scrutinee (fun _ _ => trivial) scrutineeSafe (smaller := region)
      obtain ⟨firstReads, firstEqual⟩ :=
        firstSpecializes (region.leftCases (Safe.meaningOn scrutinee region regional))
      obtain ⟨secondReads, secondEqual⟩ :=
        secondSpecializes (region.rightCases (Safe.meaningOn scrutinee region regional))
      obtain ⟨reads, equal⟩ := Induction.fixChild_cases_operator scope Measure.Set.univ scrutinee
        first second named (congrArg Option.isSome found) regional firstReads secondReads
      refine ⟨reads, fun family point => ?_⟩
      have tags : Safe.meaningOn scrutinee region regional point =
          Safe.Meaning.meaning scrutinee scrutineeSafe (opened.realize family point.val) :=
        (Safe.Meaning.meaningOn_eq_meaning scrutinee scrutineeSafe regional point).trans
          (Opened.meaning_realize family opened found safe scrutineeSafe point.val).symm
      rw [Safe.Meaning.sumCases_everywhere scrutinee first second codeSafe scrutineeSafe firstSafe
          secondSafe,
        Space.Operations.sumCases_apply]
      cases tagged : Safe.meaningOn scrutinee region regional point with
      | inl value =>
          rw [← tags, tagged]
          exact ((equal family point).1 value tagged).trans
            (firstEqual family ⟨(value, point.val), point.property, tagged⟩)
      | inr value =>
          rw [← tags, tagged]
          exact ((equal family point).2 value tagged).trans
            (secondEqual family ⟨(value, point.val), point.property, tagged⟩)

theorem Readable.operator_specializes
    {body : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    (readable : Readable .root body) :
    ∃ safe : Safe body Measure.Set.univ,
      ∃ reads : Law.FixReads body Measure.Set.univ,
        ∀ family point,
          (Law.fixOperator body Measure.Set.univ reads).operator family point =
            Safe.Meaning.meaning body safe
              (point.val.1, (Instantiation.againAt family point.val.2, point.val.2)) := by
  obtain ⟨safe, specializes⟩ := readable.specializes
  obtain ⟨reads, equal⟩ := specializes (Safe.Invariant.body Measure.Set.univ)
  exact ⟨safe, reads, fun family point => equal family ((Safe.Invariant.entry Measure.Set.univ) point)⟩

/-! ### Deciding readability -/

section Decide

open RePPL.Ch.Syntax.Binding (PartialRenaming)

variable (accept : Accept)

/-- Whether a value strengthens past `again` to one `accept` takes. -/
def strengthens {current erased : Ctx} (drop : PartialRenaming current erased) {ty : Ty}
    (value : Val current ty) : Bool :=
  match renameOption value drop with
  | some dropped => accept.val dropped
  | none => false

/-- Whether a variable applied to a value is a call of `again` at a state that
strengthens. -/
def callOf {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {argumentTy : Ty} {grade : Grade}
    {ty : Ty} (boundVar : Var current (.arrow argumentTy (.thunk grade ty)))
    (argument : Val current argumentTy) : Bool :=
  if same : Ty.arrow argumentTy (.thunk grade ty) = .arrow state (.thunk .sfin result) then
    if (same ▸ boundVar : Var current (.arrow state (.thunk .sfin result))) = again then
      strengthens accept drop ((Ty.arrow.inj same).1 ▸ argument)
    else false
  else false

/-- Whether a function applied to a value is a call of `again`. -/
def callFunction {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {argumentTy : Ty} {grade : Grade}
    {ty : Ty} : Val current (.arrow argumentTy (.thunk grade ty)) → Val current argumentTy → Bool
  | .var boundVar, argument => callOf accept drop again boundVar argument
  | _, _ => false

/-- Whether a forced thunk is a call of `again`. -/
def callThunk {current erased : Ctx} (drop : PartialRenaming current erased)
    (again : Var current (.arrow state (.thunk .sfin result))) {grade : Grade} {ty : Ty} :
    Val current (.thunk grade ty) → Bool
  | .app function argument => callFunction accept drop again function argument
  | _ => false

/-- A child's own test when it strengthens past `again`, and `otherwise` when it
does not. -/
def ownOr {current erased : Ctx} (drop : PartialRenaming current erased) {grade : Grade} {ty : Ty}
    (code : Code current grade ty) (otherwise : Bool) : Bool :=
  match renameOption code drop with
  | some dropped => accept.code dropped
  | none => otherwise

/-- Whether a child of a `fix` body reads, at the partial renaming that erases
`again` and at `again` itself, with its strengthened pieces taken by
`accept`. -/
def readable : {current erased : Ctx} → PartialRenaming current erased →
    Var current (.arrow state (.thunk .sfin result)) → {grade : Grade} → {ty : Ty} →
      Code current grade ty → Bool
  | _, _, drop, again, _, _, .force thunk =>
      ownOr accept drop (.force thunk) (callThunk accept drop again thunk)
  | _, _, drop, again, _, _, .bind source body =>
      ownOr accept drop (.bind source body)
        (readable drop again source && readable (PartialRenaming.lift drop) (.tail again) body)
  | _, _, drop, again, _, _, .sumCases scrutinee first second =>
      ownOr accept drop (.sumCases scrutinee first second)
        (strengthens accept drop scrutinee &&
          (readable (PartialRenaming.lift drop) (.tail again) first &&
            readable (PartialRenaming.lift drop) (.tail again) second))
  | _, _, drop, _, _, _, code => ownOr accept drop code false

variable {accept}

theorem strengthens_sound {current erased : Ctx} {drop : PartialRenaming current erased} {ty : Ty}
    {value : Val current ty} (holds : strengthens accept drop value = true) :
    ∃ dropped, renameOption value drop = some dropped ∧ Safe dropped Measure.Set.univ := by
  unfold strengthens at holds
  split at holds
  next dropped found => exact ⟨dropped, found, accept.val_safe dropped holds⟩
  next => cases holds

theorem ownOr_sound {current erased : Ctx} {drop : PartialRenaming current erased} {grade : Grade}
    {ty : Ty} {code : Code current grade ty} {otherwise : Bool}
    (holds : ownOr accept drop code otherwise = true) :
    (∃ dropped, renameOption code drop = some dropped ∧ Safe dropped Measure.Set.univ) ∨
      (renameOption code drop = none ∧ otherwise = true) := by
  unfold ownOr at holds
  split at holds
  next dropped found => exact .inl ⟨dropped, found, accept.code_safe dropped holds⟩
  next found => exact .inr ⟨found, holds⟩

theorem callOf_sound {current : Ctx} {scope : Safe.FixScope state result context current}
    (opened : Opened scope) {argumentTy : Ty} {grade : Grade} {ty : Ty}
    (boundVar : Var current (.arrow argumentTy (.thunk grade ty))) (argument : Val current argumentTy)
    (holds : callOf accept scope.drop scope.again boundVar argument = true) :
    Readable opened (Phrase.force (.app (.var boundVar) argument)) := by
  unfold callOf at holds
  split at holds
  next same =>
    obtain ⟨argumentSame, thunkSame⟩ := Ty.arrow.inj same
    obtain ⟨gradeSame, resultSame⟩ := Ty.thunk.inj thunkSame
    have argumentSame := argumentSame.symm
    have resultSame := resultSame.symm
    subst argumentSame gradeSame resultSame
    split at holds
    next called =>
      have called : boundVar = scope.again := called
      subst called
      obtain ⟨dropped, found, safe⟩ := strengthens_sound holds
      exact .call found safe
    next => cases holds
  next => cases holds

theorem callThunk_sound {current : Ctx} {scope : Safe.FixScope state result context current}
    (opened : Opened scope) {grade : Grade} {ty : Ty} (thunk : Val current (.thunk grade ty))
    (holds : callThunk accept scope.drop scope.again thunk = true) :
    Readable opened (Phrase.force thunk) := by
  cases thunk with
  | app function argument =>
      cases function with
      | var boundVar => exact callOf_sound opened boundVar argument holds
      | _ => cases holds
  | _ => cases holds

/-- `readable` decides `Readable`. -/
@[trust_claim] theorem readable_sound : (size : Nat) →
    ∀ {current : Ctx} {scope : Safe.FixScope state result context current} (opened : Opened scope)
      {grade : Grade} {ty : Ty} (code : Code current grade ty), code.size ≤ size →
        readable accept scope.drop scope.again code = true → Readable opened code
  | 0, _, _, _, _, _, code, small, _ => by cases code <;> simp [Phrase.size] at small
  | size + 1, _, scope, opened, _, _, code, small, holds => by
      cases code with
      | force thunk =>
          unfold readable at holds
          rcases ownOr_sound holds with ⟨dropped, found, safe⟩ | ⟨_, holds⟩
          · exact .own found safe
          · exact callThunk_sound opened thunk holds
      | bind source body =>
          unfold readable at holds
          rcases ownOr_sound holds with ⟨dropped, found, safe⟩ | ⟨found, holds⟩
          · exact .own found safe
          · simp only [Bool.and_eq_true] at holds
            simp only [Phrase.size] at small
            have named : scope.omits (Phrase.bind source body) = false := by
              unfold Safe.FixScope.omits
              rw [found]
              rfl
            exact .bind named (readable_sound size opened source (by omega) holds.1)
              (readable_sound size (opened.cons _) body (by omega) holds.2)
      | sumCases scrutinee first second =>
          unfold readable at holds
          rcases ownOr_sound holds with ⟨dropped, found, safe⟩ | ⟨found, holds⟩
          · exact .own found safe
          · simp only [Bool.and_eq_true] at holds
            simp only [Phrase.size] at small
            have named : scope.omits (Phrase.sumCases scrutinee first second) = false := by
              unfold Safe.FixScope.omits
              rw [found]
              rfl
            obtain ⟨dropped, scrutineeFound, scrutineeSafe⟩ := strengthens_sound holds.1
            exact .cases named scrutineeFound scrutineeSafe
              (readable_sound size (opened.cons _) first (by omega) holds.2.1)
              (readable_sound size (opened.cons _) second (by omega) holds.2.2)
      | _ =>
          unfold readable at holds
          rcases ownOr_sound holds with ⟨dropped, found, safe⟩ | ⟨_, holds⟩
          · exact .own found safe
          · cases holds

end Decide

/-! ### The congruence -/

/-- A `fix` rewrites with its body, where both bodies read: their operators on
every state at every environment agree, so their least laws do. -/
@[trust_claim] theorem fix_congr_lawRefines {init : Val context state}
    {body rewritten : Code (state :: .arrow state (.thunk .sfin result) :: context) .sfin result}
    (readable : Readable Opened.root body) (rewrittenReadable : Readable Opened.root rewritten)
    (refines : Rewrite.LawRefines body rewritten) :
    Rewrite.LawRefines (Phrase.fix init body) (Phrase.fix init rewritten) := by
  obtain ⟨bodySafe, specializes⟩ := readable.specializes
  obtain ⟨rewrittenSafe, rewrittenSpecializes⟩ := rewrittenReadable.specializes
  obtain ⟨_, same⟩ := refines.meaning bodySafe
  obtain ⟨reads, equal⟩ :=
    specializes (Safe.Invariant.body (result := result) (Measure.Set.univ : Safe.Invariant state context))
  obtain ⟨rewrittenReads, rewrittenEqual⟩ :=
    rewrittenSpecializes (Safe.Invariant.body (result := result) (Measure.Set.univ : Safe.Invariant state context))
  have operators :
      (Law.fixOperator body Measure.Set.univ reads).operator =
        (Law.fixOperator rewritten Measure.Set.univ rewrittenReads).operator :=
    funext fun family => Hom.ext fun point =>
      (equal family _).trans
        ((congrArg (Space.Monad.Laws.embed .sfin (Space.Types.space result)).toFun
            (congrFun (congrArg Hom.toFun same) _).symm).trans
          (rewrittenEqual family _).symm)
  intro region safe
  have initSafe := Safe.fix_init safe
  have rewrittenFixSafe : Safe (Phrase.fix init rewritten) region :=
    Law.fix_safe initSafe Measure.Set.univ (Safe.measurable_of_forall fun _ => trivial)
      (fun _ => trivial) rewrittenReads
  refine ⟨rewrittenFixSafe, Hom.ext fun point => ?_⟩
  rw [Law.fix_get rewrittenFixSafe Measure.Set.univ initSafe (fun _ => trivial) rewrittenReads point,
    Law.fix_get safe Measure.Set.univ initSafe (fun _ => trivial) reads point,
    SFinite.least_congr_operator _ _ operators]

end RePPL.Ch.Meaning.Fix.Congr
