module

public import RePPL.Ch.Cps.Translate
public import RePPL.Ch.Meaning.Fix.Induction
import RePPL.Ch.Meaning.Safe.Tactic
public import RePPL.Ch.Meaning.Safe.List
public import Probability.Measure.Kernel.Composition.Bind.Monotone
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

/-!
# The law of a `fix` body run over an explicit stack

A `fix` body related to a step by `Translates` means, at every environment,
what the state loop over that step means from a call at the initial state on
the empty stack. Both meanings are least laws of positive maps: the `fix` reads
its body's operator (`Fix.Law.fix_get`), and the loop reads Probability's state
loop over its step's law (`Fix.StateLoop.stateFix_get_of_safe`).

The two least laws bound each other through their approximants, ordered on
measurable sets (`LawLe`). Write `μ` for the `fix`'s least law and `L` for the
loop's, and `Run H T` for a step code's law bound into `H` on a next state and
returned on an answer. A translated body at a point of its region relates its
reading, bound into `H` at the returned result on the point's stack, to `Run H`
of its translation at a related target environment (`Related`). The relation is
one statement for every derivation, proved once over the derivation for any
transitive order that bind keeps, given its two leaves: a call, and a result
returned onto a frame. A call bound into the rest of the body is a call whose
result returns onto the rest's frame, and a join runs its code's own derivation
over the pushed frame, so both reach the rest through the second leaf.

- From below, at the `m`-th approximant `K` of the body's operator, the call
  leaf is the induction hypothesis on `m`, and a returned result resumes the
  rest from its frame by the loop's fixed point.
- From above, at the loop's `n`-th approximant, the call leaf is the statement
  at `n`, and a returned result reads the frame at `n - 1` through the rest's
  derivation. The statement at `n + 1` reads the body at `n`.

At the empty stack a returned result answers, so the bounds close at the root.

A scope's translation is sound against the `fix` body's own scope (`Sound`):
the call-free locals are read the same on both sides, never through `again`,
the program context is read beneath them, and a site body reads back the locals
a frame captured. A narrowed scope keeps some of a sound scope's locals and the
program context, so it is sound (`Sound.narrow`), and the target it reads is
the scope's own read back through `embed` (`Related.narrow`).

The `fix` is read on every state at every environment (`everywhere`), on which
a translated body always reads (`translates_reads`). The two least laws agree
at a call on the empty stack (`least_eq`), so the `fix` and the loop mean the
same law at every environment (`fix_eq_loop`), given site bodies safe
everywhere. A promoted `fix` makes its loop safe (`loop_safe`) with the same
law (`promote_eq_loop`).
-/

namespace RePPL.Ch.Cps.Law

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning
open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Cps.Translate
open RePPL.Ch.Defun.Records (tuple Layout)

/-! ### The order on laws -/

section Order

variable {X Y : QuasiBorel.Space Space.Types.randomSource}

/-- One law lies below another on every measurable set. -/
def LawLe (first second : (SFinite.object X).Carrier) : Prop :=
  ∀ set, X.toMeasurable.Measurable set → Real.ENNReal.le (first.val set) (second.val set)

theorem LawLe.refl (law : (SFinite.object X).Carrier) : LawLe law law :=
  fun _ _ => Real.ENNReal.le_refl _

theorem LawLe.trans {first second third : (SFinite.object X).Carrier}
    (lower : LawLe first second) (upper : LawLe second third) : LawLe first third :=
  fun set measurable => Real.ENNReal.le_trans (lower set measurable) (upper set measurable)

theorem LawLe.of_eq {first second : (SFinite.object X).Carrier} (equal : first = second) :
    LawLe first second :=
  equal ▸ LawLe.refl first

theorem LawLe.antisymm {first second : (SFinite.object X).Carrier}
    (lower : LawLe first second) (upper : LawLe second first) : first = second :=
  SFinite.Law.ext (Measure.Measure.ext fun set measurable =>
    Real.ENNReal.le_antisymm (lower set measurable) (upper set measurable))

/-- Bind keeps the order in its law and its kernel. -/
theorem bind_le_bind {first second : (SFinite.object X).Carrier}
    {lower upper : Hom X (SFinite.object Y)} (laws : LawLe first second)
    (kernels : ∀ point, LawLe (lower point) (upper point)) :
    LawLe (SFinite.bind first lower) (SFinite.bind second upper) := by
  intro set measurable
  rw [SFinite.bind_val, SFinite.bind_val]
  exact Measure.Measure.bind_le_bind (lower := SFinite.toKernel lower)
    (upper := SFinite.toKernel upper) laws (fun point => kernels point) set measurable

end Order

/-! ### Sound scopes -/

section Scopes

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- A translation scope sound against a `fix` body's scope: the scopes name the
same `again`, call-free locals never reach it, the outer environment is the
program context beneath the locals, and a site body reads back from a frame the
locals and the stack it was pushed on. -/
structure Sound {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target)
    (fixScope : Safe.FixScope state result context source) : Prop where
  again : fixScope.again = scope.againVar
  drop : ∀ {ty : Ty} (boundVar : Var local_ ty), fixScope.drop (scope.sourceMap boundVar) ≠ none
  outerRead : ∀ (input : (Space.Types.environment source).Carrier) {ty : Ty}
    (boundVar : Var context ty),
    Space.Types.lookup boundVar (fixScope.outer input) =
      Space.Types.lookup (scope.sourceMap (scope.outer boundVar)) input
  captureSafe : Safe scope.capture Measure.Set.univ
  restoreSafe : ∀ {ty : Ty} (boundVar : Var target ty), Safe (scope.restore boundVar) Measure.Set.univ
  restores : ∀ (input : (Space.Types.environment target).Carrier)
    (rest : (Space.Types.space (stack layout)).Carrier)
    (environment : (Space.Types.environment context).Carrier),
    (∀ {ty : Ty} (boundVar : Var context ty),
      Space.Types.lookup (scope.targetMap (scope.outer boundVar)) input =
        Space.Types.lookup boundVar environment) →
    (∀ {ty : Ty} (boundVar : Var local_ ty),
      Safe.Meaning.meaning (scope.restore (scope.targetMap boundVar))
          (restoreSafe (scope.targetMap boundVar))
          (Safe.Meaning.meaning scope.capture captureSafe input, rest, environment) =
        Space.Types.lookup (scope.targetMap boundVar) input) ∧
    Safe.Meaning.meaning (scope.restore scope.stackVar) (restoreSafe scope.stackVar)
        (Safe.Meaning.meaning scope.capture captureSafe input, rest, environment) = rest

/-- Call-free code read through a sound scope never names `again`. -/
theorem Sound.omits {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) {judgment : Judgment} (phrase : Phrase local_ judgment) :
    fixScope.omits (phrase.rename scope.sourceMap) = true := by
  have total : ∀ {ty : Ty} (boundVar : Var local_ ty),
      fixScope.drop (scope.sourceMap boundVar) =
        some ((fixScope.drop (scope.sourceMap boundVar)).get
          (Option.isSome_iff_ne_none.2 (sound.drop boundVar))) :=
    fun boundVar => (Option.some_get _).symm
  unfold Safe.FixScope.omits
  rw [PartialRenaming.renameOption_rename phrase scope.sourceMap fixScope.drop
      (fun {_} boundVar => some ((fixScope.drop (scope.sourceMap boundVar)).get
        (Option.isSome_iff_ne_none.2 (sound.drop boundVar))))
      (fun boundVar => total boundVar),
    Safe.Substitution.renameOption_total phrase
      (fun {_} boundVar => (fixScope.drop (scope.sourceMap boundVar)).get
        (Option.isSome_iff_ne_none.2 (sound.drop boundVar)))]
  rfl

/-- Code that names `again` is not call-free at a sound scope. -/
theorem Sound.calls {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) {judgment : Judgment} {phrase : Phrase source judgment}
    (calls : scope.Calls phrase) : fixScope.omits phrase = false := by
  unfold Safe.FixScope.omits
  rw [calls fixScope.drop (sound.again ▸ fixScope.dropAgain)]
  rfl

/-- The root scope is sound against the body's own scope, beneath the state. -/
theorem root_sound :
    Sound (Scope.root (state := state) (result := result) (layout := layout) (context := context))
      (Safe.FixScope.root state result context) where
  again := rfl
  drop := by
    intro _ boundVar
    cases boundVar <;> exact Option.some_ne_none _
  outerRead := fun _ _ _ => rfl
  captureSafe := Safe.pair (Safe.var _) Safe.unit
  restoreSafe := by
    intro _ boundVar
    cases boundVar with
    | head => exact Safe.projectFirst (Safe.var _)
    | tail _ => exact Safe.var _
  restores := by
    intro input rest environment outerAt
    refine ⟨fun boundVar => ?_, ?_⟩
    · cases boundVar with
      | head =>
          exact (Safe.Rules.projectFirst_apply (Phrase.var .head) _ (Safe.var _) _).trans
            ((congrArg Prod.fst (Safe.Values.var_apply .head (Safe.var _) _)).trans
              ((congrArg Prod.fst
                  (Safe.Rules.pair_apply _ _ _ (Safe.var _) Safe.unit input)).trans
                (Safe.Values.var_apply .head (Safe.var _) input)))
      | tail boundVar =>
          exact (Safe.Values.var_apply (.tail (.tail boundVar)) (Safe.var _)
            (_, rest, environment)).trans (outerAt boundVar).symm
    · exact Safe.Values.var_apply (.tail .head) (Safe.var _) _

/-- A sound scope stays sound beneath one more binder. -/
theorem Sound.cons {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) (bound : Ty) :
    Sound (scope.cons bound) (fixScope.cons bound) where
  again := congrArg Var.tail sound.again
  drop := by
    intro _ boundVar
    cases boundVar with
    | head => exact Option.some_ne_none _
    | tail boundVar =>
        show Var.tail <$> fixScope.drop (scope.sourceMap boundVar) ≠ none
        cases dropped : fixScope.drop (scope.sourceMap boundVar) with
        | none => exact absurd dropped (sound.drop boundVar)
        | some _ => exact Option.some_ne_none _
  outerRead := fun input _ boundVar => sound.outerRead input.2 boundVar
  captureSafe := Safe.pair (Safe.var _) (Safe.weaken sound.captureSafe)
  restoreSafe := by
    intro _ boundVar
    cases boundVar with
    | head => exact Safe.projectFirst (Safe.var _)
    | tail boundVar =>
        exact Safe.subst _ _ (fun replaced => by
            cases replaced with
            | head =>
                exact (Safe.projectSecond (Safe.var .head) :
                  Safe (Phrase.projectSecond (Phrase.var .head)) _)
            | tail replaced =>
                exact (Safe.var (.tail replaced) : Safe (Phrase.var (.tail replaced)) _))
          (sound.restoreSafe boundVar)
  restores := by
    intro input rest environment outerAt
    obtain ⟨value, before⟩ := input
    have captured : Safe.Meaning.meaning (scope.cons bound).capture
        (Safe.pair (Safe.var _) (Safe.weaken sound.captureSafe)) (value, before) =
        (value, Safe.Meaning.meaning scope.capture sound.captureSafe before) :=
      (Safe.Rules.pair_apply (Phrase.var .head) (scope.capture.weaken bound) _ (Safe.var _)
          (Safe.weaken sound.captureSafe) (value, before)).trans
        (Prod.ext (Safe.Values.var_apply .head (Safe.var _) (value, before))
          (Safe.Meaning.weaken scope.capture sound.captureSafe (Safe.weaken sound.captureSafe)
            value before))
    have restored := sound.restores before rest environment fun boundVar => outerAt boundVar
    have shifted : ∀ {ty : Ty} (boundVar : Var target ty) safe,
        Safe.Meaning.meaning (restoreCons (bound := bound) scope.restore (.tail boundVar)) safe
            ((value, Safe.Meaning.meaning scope.capture sound.captureSafe before), rest,
              environment) =
          Safe.Meaning.meaning (scope.restore boundVar) (sound.restoreSafe boundVar)
            (Safe.Meaning.meaning scope.capture sound.captureSafe before, rest, environment) := by
      intro _ boundVar safe
      refine Safe.Meaning.subst_at (scope.restore boundVar) (sound.restoreSafe boundVar) _
        (fun replaced => by
          cases replaced with
          | head =>
              exact (Safe.projectSecond (Safe.var .head) :
                Safe (Phrase.projectSecond (Phrase.var .head)) _)
          | tail replaced =>
              exact (Safe.var (.tail replaced) : Safe (Phrase.var (.tail replaced)) _))
        safe _ _ fun replaced => ?_
      cases replaced with
      | head =>
          exact (Safe.Rules.projectSecond_apply (Phrase.var .head) _ (Safe.var _) _).trans
            ((congrArg Prod.snd (Safe.Values.var_apply .head (Safe.var _) _)).trans rfl)
      | tail replaced => exact Safe.Values.var_apply (.tail replaced) (Safe.var _) _
    refine ⟨fun boundVar => ?_, ?_⟩
    · rw [captured]
      cases boundVar with
      | head =>
          exact (Safe.Rules.projectFirst_apply (Phrase.var .head) _ (Safe.var _) _).trans
            ((congrArg Prod.fst (Safe.Values.var_apply .head (Safe.var _) _)).trans rfl)
      | tail boundVar =>
          exact (shifted (scope.targetMap boundVar) _).trans (restored.1 boundVar)
    · rw [captured]
      exact (shifted scope.stackVar _).trans restored.2

/-- A sound scope stays sound over a pushed stack. -/
theorem Sound.over {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) : Sound scope.over fixScope where
  again := sound.again
  drop := sound.drop
  outerRead := sound.outerRead
  captureSafe := Safe.weaken sound.captureSafe
  restoreSafe := by
    intro _ boundVar
    cases boundVar with
    | head => exact Safe.var _
    | tail boundVar => exact sound.restoreSafe boundVar
  restores := by
    intro input rest environment outerAt
    obtain ⟨pushed, before⟩ := input
    have captured : Safe.Meaning.meaning scope.over.capture (Safe.weaken sound.captureSafe)
        (pushed, before) = Safe.Meaning.meaning scope.capture sound.captureSafe before :=
      Safe.Meaning.weaken scope.capture sound.captureSafe (Safe.weaken sound.captureSafe) pushed before
    have restored := sound.restores before rest environment fun boundVar => outerAt boundVar
    refine ⟨fun boundVar => ?_, ?_⟩
    · rw [captured]
      exact restored.1 boundVar
    · rw [captured]
      exact Safe.Values.var_apply (.tail .head) (Safe.var _) _

/-- A narrowed scope's captured locals are variables, so safe. -/
theorem narrow_captureSafe {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → (keep : Renaming kept local_) →
      Safe (scope.narrow kept keep).capture Measure.Set.univ
  | [], _ => Safe.unit
  | _ :: kept, _ => Safe.pair (Safe.var _) (Safe.weaken (narrow_captureSafe scope kept _))

/-- The scope with no locals but the program context is sound. -/
theorem Sound.base {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) : Sound scope.base fixScope where
  again := sound.again
  drop := fun boundVar => sound.drop (scope.outer boundVar)
  outerRead := fun input _ boundVar => sound.outerRead input boundVar
  captureSafe := Safe.unit
  restoreSafe := fun _ => Safe.var _
  restores := by
    intro input rest environment outerAt
    refine ⟨fun boundVar => ?_, ?_⟩
    · exact (Safe.Values.var_apply _ (Safe.var _) _).trans (outerAt boundVar).symm
    · exact Safe.Values.var_apply _ (Safe.var _) _

/-- A sound scope stays sound with one more local kept, at a source variable
that is not `again`. -/
theorem Sound.keepOne {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) {bound : Ty} (sourceVar : Var source bound)
    (kept : fixScope.drop sourceVar ≠ none) : Sound (scope.keepOne sourceVar) fixScope where
  again := sound.again
  drop := by
    intro _ boundVar
    cases boundVar with
    | head => exact kept
    | tail boundVar => exact sound.drop boundVar
  outerRead := fun input _ boundVar => sound.outerRead input boundVar
  captureSafe := (sound.cons bound).captureSafe
  restoreSafe := (sound.cons bound).restoreSafe
  restores := (sound.cons bound).restores

/-- A narrowed sound scope is sound. -/
theorem Sound.narrow {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) :
    (kept : Ctx) → (keep : Renaming kept local_) → Sound (scope.narrow kept keep) fixScope
  | [], _ => sound.base
  | _ :: kept, keep => (sound.narrow kept _).keepOne _ (sound.drop (keep .head))

/-- The local of a scope that a narrowed scope's local reads. -/
def keepOf {local_ source target : Ctx} (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → Renaming kept local_ → Renaming (kept ++ context) local_
  | [], _, _, boundVar => scope.outer boundVar
  | _ :: _, keep, _, .head => keep .head
  | _ :: kept, keep, _, .tail boundVar => keepOf scope kept (fun boundVar => keep (.tail boundVar)) boundVar

theorem narrow_sourceMap {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → (keep : Renaming kept local_) → ∀ {ty : Ty} (boundVar : Var (kept ++ context) ty),
      (scope.narrow kept keep).sourceMap boundVar = scope.sourceMap (keepOf scope kept keep boundVar)
  | [], _, _, _ => rfl
  | _ :: _, _, _, .head => rfl
  | _ :: kept, _, _, .tail boundVar => narrow_sourceMap scope kept _ boundVar

theorem embed_targetMap {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → (keep : Renaming kept local_) → ∀ {ty : Ty} (boundVar : Var (kept ++ context) ty),
      scope.embed kept keep ((scope.narrow kept keep).targetMap boundVar) =
        scope.targetMap (keepOf scope kept keep boundVar)
  | [], _, _, _ => rfl
  | _ :: _, _, _, .head => rfl
  | _ :: kept, _, _, .tail boundVar => embed_targetMap scope kept _ boundVar

theorem keepOf_outer {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → (keep : Renaming kept local_) → ∀ {ty : Ty} (boundVar : Var context ty),
      keepOf scope kept keep ((scope.narrow kept keep).outer boundVar) = scope.outer boundVar
  | [], _, _, _ => rfl
  | _ :: kept, _, _, boundVar => keepOf_outer scope kept _ boundVar

theorem embed_stackVar {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target) :
    (kept : Ctx) → (keep : Renaming kept local_) →
      scope.embed kept keep (scope.narrow kept keep).stackVar = scope.stackVar
  | [], _ => rfl
  | _ :: kept, _ => embed_stackVar scope kept _

end Scopes

/-! ### The loop's step -/

section Machine

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- A case split whose scrutinee and branches are safe everywhere is safe
everywhere. -/
theorem sumCases_safe {current : Ctx} {left right ty : Ty} {grade : Grade}
    {scrutinee : Val current (.sum left right)} {first : Code (left :: current) grade ty}
    {second : Code (right :: current) grade ty} (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ) :
    Safe (Phrase.sumCases scrutinee first second) Measure.Set.univ :=
  Safe.sumCases scrutineeSafe (Safe.safe_restrict first (fun _ _ => trivial) firstSafe)
    (Safe.safe_restrict second (fun _ _ => trivial) secondSafe)

/-- A case split on a left value runs its first branch at the payload. -/
theorem sumCases_at_inl {current : Ctx} {left right ty : Ty} {grade : Grade}
    (scrutinee : Val current (.sum left right)) (first : Code (left :: current) grade ty)
    (second : Code (right :: current) grade ty)
    (safe : Safe (Phrase.sumCases scrutinee first second) Measure.Set.univ)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) (input : (Space.Types.environment current).Carrier)
    (value : (Space.Types.space left).Carrier)
    (selected : Safe.Meaning.meaning scrutinee scrutineeSafe input = Sum.inl value) :
    Safe.Meaning.meaning (Phrase.sumCases scrutinee first second) safe input =
      Safe.Meaning.meaning first firstSafe (value, input) := by
  rw [Safe.Meaning.sumCases_everywhere scrutinee first second safe scrutineeSafe firstSafe
      secondSafe input, Space.Operations.sumCases_apply, selected]

/-- A case split on a right value runs its second branch at the payload. -/
theorem sumCases_at_inr {current : Ctx} {left right ty : Ty} {grade : Grade}
    (scrutinee : Val current (.sum left right)) (first : Code (left :: current) grade ty)
    (second : Code (right :: current) grade ty)
    (safe : Safe (Phrase.sumCases scrutinee first second) Measure.Set.univ)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (firstSafe : Safe first Measure.Set.univ)
    (secondSafe : Safe second Measure.Set.univ) (input : (Space.Types.environment current).Carrier)
    (value : (Space.Types.space right).Carrier)
    (selected : Safe.Meaning.meaning scrutinee scrutineeSafe input = Sum.inr value) :
    Safe.Meaning.meaning (Phrase.sumCases scrutinee first second) safe input =
      Safe.Meaning.meaning second secondSafe (value, input) := by
  rw [Safe.Meaning.sumCases_everywhere scrutinee first second safe scrutineeSafe firstSafe
      secondSafe input, Space.Operations.sumCases_apply, selected]

/-- The view of an empty list everywhere is the empty tag. -/
theorem listView_nil {current : Ctx} {element : Ty} (child : Val current (.list element))
    (safe : Safe (Phrase.listView child) Measure.Set.univ) (childSafe : Safe child Measure.Set.univ)
    (input : (Space.Types.environment current).Carrier)
    (empty : Safe.Meaning.meaning child childSafe input = FirstOrder.List.encode []) :
    Safe.Meaning.meaning (Phrase.listView child) safe input = Sum.inl () := by
  refine (Safe.Meaning.meaning_apply _ _ input).trans
    ((Safe.List.listViewOn_apply child safe childSafe ⟨input, trivial⟩).trans ?_)
  rw [← Safe.Meaning.meaning_apply child childSafe input, empty, FirstOrder.List.decode_encode]

/-- The view of a list with a first element everywhere is that element and the
rest. -/
theorem listView_cons {current : Ctx} {element : Ty} (child : Val current (.list element))
    (safe : Safe (Phrase.listView child) Measure.Set.univ) (childSafe : Safe child Measure.Set.univ)
    (input : (Space.Types.environment current).Carrier)
    (head : (Space.Types.space element).Carrier) (tail : List (Space.Types.space element).Carrier)
    (nonempty : Safe.Meaning.meaning child childSafe input = FirstOrder.List.encode (head :: tail)) :
    Safe.Meaning.meaning (Phrase.listView child) safe input =
      Sum.inr (head, FirstOrder.List.encode tail) := by
  refine (Safe.Meaning.meaning_apply _ _ input).trans
    ((Safe.List.listViewOn_apply child safe childSafe ⟨input, trivial⟩).trans ?_)
  rw [← Safe.Meaning.meaning_apply child childSafe input, nonempty, FirstOrder.List.decode_encode]

/-- A site's frame, as a value: its captured locals, tagged down the layout. -/
def frameValue : {layout : Layout} → (path : Layout.Path layout) →
    (Space.Types.space (tuple path.captures)).Carrier →
    (Space.Types.space (frame layout)).Carrier
  | .leaf _, .here, captured => captured
  | .node _ _, .left path, captured => Sum.inl (frameValue path captured)
  | .node _ _, .right path, captured => Sum.inr (frameValue path captured)

theorem inject_safe {current : Ctx} : {layout : Layout} → (path : Layout.Path layout) →
    {captured : Val current (tuple path.captures)} → Safe captured Measure.Set.univ →
    Safe (inject path captured) Measure.Set.univ
  | .leaf _, .here, _, safe => safe
  | .node _ _, .left path, _, safe => Safe.inl (inject_safe path safe)
  | .node _ _, .right path, _, safe => Safe.inr (inject_safe path safe)

/-- A site's frame means its frame value at the captured locals' meaning. -/
theorem inject_apply {current : Ctx} : {layout : Layout} → (path : Layout.Path layout) →
    (captured : Val current (tuple path.captures)) → (safe : Safe captured Measure.Set.univ) →
    (injected : Safe (inject path captured) Measure.Set.univ) →
    (input : (Space.Types.environment current).Carrier) →
    Safe.Meaning.meaning (inject path captured) injected input =
      frameValue path (Safe.Meaning.meaning captured safe input)
  | .leaf _, .here, _, _, _, _ => rfl
  | .node _ _, .left path, captured, safe, _, input =>
      (Safe.Rules.inl_apply (inject path captured) _ (inject_safe path safe) input).trans
        (congrArg Sum.inl (inject_apply path captured safe (inject_safe path safe) input))
  | .node _ _, .right path, captured, safe, _, input =>
      (Safe.Rules.inr_apply (inject path captured) _ (inject_safe path safe) input).trans
        (congrArg Sum.inr (inject_apply path captured safe (inject_safe path safe) input))

theorem dispatch_safe {current : Ctx} {grade : Grade} {ty : Ty} : (layout : Layout) →
    (site : (path : Layout.Path layout) → Code (tuple path.captures :: current) grade ty) →
    (∀ path, Safe (site path) Measure.Set.univ) → {value : Val current (frame layout)} →
    Safe value Measure.Set.univ → Safe (dispatch layout site value) Measure.Set.univ
  | .leaf _, site, sitesSafe, value, valueSafe =>
      Safe.subst (site .here) _ (Safe.Equations.single_images value valueSafe) (sitesSafe .here)
  | .node left right, _, sitesSafe, _, valueSafe =>
      sumCases_safe valueSafe
        (dispatch_safe left _
          (fun path => Safe.rename _ _ (sitesSafe (.left path))) (Safe.var _))
        (dispatch_safe right _
          (fun path => Safe.rename _ _ (sitesSafe (.right path))) (Safe.var _))

/-- Dispatching on a site's frame runs that site's code at the frame's captured
locals. -/
theorem dispatch_apply {current : Ctx} {grade : Grade} {ty : Ty} : (layout : Layout) →
    (site : (path : Layout.Path layout) → Code (tuple path.captures :: current) grade ty) →
    (sitesSafe : ∀ path, Safe (site path) Measure.Set.univ) →
    (value : Val current (frame layout)) → (valueSafe : Safe value Measure.Set.univ) →
    (safe : Safe (dispatch layout site value) Measure.Set.univ) →
    (path : Layout.Path layout) → (captured : (Space.Types.space (tuple path.captures)).Carrier) →
    (input : (Space.Types.environment current).Carrier) →
    Safe.Meaning.meaning value valueSafe input = frameValue path captured →
    Safe.Meaning.meaning (dispatch layout site value) safe input =
      Safe.Meaning.meaning (site path) (sitesSafe path) (captured, input)
  | .leaf _, site, sitesSafe, value, valueSafe, safe, .here, captured, input, selected =>
      Safe.Meaning.subst_at (site .here) (sitesSafe .here) _
        (Safe.Equations.single_images value valueSafe) safe input (captured, input) fun boundVar =>
          (Safe.Equations.single_at value valueSafe input boundVar).trans (by
            cases boundVar with
            | head => exact selected
            | tail _ => rfl)
  | .node left right, site, sitesSafe, value, valueSafe, safe, .left path, captured, input,
      selected => by
      have firstSafe := dispatch_safe (current := frame left :: current) left
        (fun path => (site (.left path)).rename (Renaming.lift (Renaming.weaken _)))
        (fun path => Safe.rename _ _ (sitesSafe (.left path))) (Safe.var .head)
      have secondSafe := dispatch_safe (current := frame right :: current) right
        (fun path => (site (.right path)).rename (Renaming.lift (Renaming.weaken _)))
        (fun path => Safe.rename _ _ (sitesSafe (.right path))) (Safe.var .head)
      refine (sumCases_at_inl value _ _ safe valueSafe firstSafe secondSafe input
        (frameValue path captured) selected).trans ?_
      refine (dispatch_apply left _ (fun path => Safe.rename _ _ (sitesSafe (.left path)))
        (.var .head) (Safe.var _) firstSafe path captured _
        (Safe.Values.var_apply .head (Safe.var _) _)).trans ?_
      exact Safe.Meaning.rename_at (site (.left path)) (sitesSafe (.left path)) _ _ _ _
        fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail _ => rfl
  | .node left right, site, sitesSafe, value, valueSafe, safe, .right path, captured, input,
      selected => by
      have firstSafe := dispatch_safe (current := frame left :: current) left
        (fun path => (site (.left path)).rename (Renaming.lift (Renaming.weaken _)))
        (fun path => Safe.rename _ _ (sitesSafe (.left path))) (Safe.var .head)
      have secondSafe := dispatch_safe (current := frame right :: current) right
        (fun path => (site (.right path)).rename (Renaming.lift (Renaming.weaken _)))
        (fun path => Safe.rename _ _ (sitesSafe (.right path))) (Safe.var .head)
      refine (sumCases_at_inr value _ _ safe valueSafe firstSafe secondSafe input
        (frameValue path captured) selected).trans ?_
      refine (dispatch_apply right _ (fun path => Safe.rename _ _ (sitesSafe (.right path)))
        (.var .head) (Safe.var _) secondSafe path captured _
        (Safe.Values.var_apply .head (Safe.var _) _)).trans ?_
      exact Safe.Meaning.rename_at (site (.right path)) (sitesSafe (.right path)) _ _ _ _
        fun boundVar => by
          cases boundVar with
          | head => rfl
          | tail _ => rfl

variable (entry : Code (state :: stack layout :: context) .sfin (outcome state result layout))
  (bodies : Bodies state result layout context)
  (entrySafe : Safe entry Measure.Set.univ) (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ)

theorem enter_safe : ∀ {ty : Ty} (boundVar : Var (state :: stack layout :: context) ty),
    Safe (enter (state := state) (result := result) boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.projectSecond (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

theorem resume_safe (captures : Ctx) :
    ∀ {ty : Ty} (boundVar : Var (siteContext state result layout captures context) ty),
      Safe (resume (state := state) captures boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail .head => Safe.var _
  | _, .tail (.tail .head) => Safe.projectSecond (Safe.var _)
  | _, .tail (.tail (.tail _)) => Safe.var _

include entrySafe bodiesSafe in
/-- The loop's step is safe everywhere when the entry and the site bodies are. -/
theorem step_safe : Safe (step entry bodies) Measure.Set.univ :=
  sumCases_safe (Safe.projectFirst (Safe.var _))
    (Safe.subst entry _ enter_safe entrySafe)
    (sumCases_safe (Safe.listView (Safe.projectSecond (Safe.var _)))
      (Safe.lift (Safe.ret (Safe.inr (Safe.var _))))
      (dispatch_safe layout _
        (fun path => Safe.subst (bodies path) _ (resume_safe path.captures) (bodiesSafe path))
        (Safe.projectFirst (Safe.var _))))

end Machine

section Steps

variable {state result : Ty} {layout : Layout} {context : Ctx}
  (entry : Code (state :: stack layout :: context) .sfin (outcome state result layout))
  (bodies : Bodies state result layout context)
  (entrySafe : Safe entry Measure.Set.univ) (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ)

include bodiesSafe in
theorem returned_safe :
    Safe (Phrase.sumCases (.listView (.projectSecond (.var (.tail .head))))
        (.lift (.ret (.inr (.var (.tail .head)))))
        (dispatch layout (fun path => (bodies path).subst (resume path.captures))
          (.projectFirst (.var .head))) :
        Code (result :: machine state result layout :: context) .sfin (outcome state result layout))
      Measure.Set.univ :=
  sumCases_safe (Safe.listView (Safe.projectSecond (Safe.var _)))
    (Safe.lift (Safe.ret (Safe.inr (Safe.var _))))
    (dispatch_safe layout _
      (fun path => Safe.subst (bodies path) _ (resume_safe path.captures) (bodiesSafe path))
      (Safe.projectFirst (Safe.var _)))

include entrySafe bodiesSafe in
/-- At a call, the step runs the entry at the called state on the loop's stack. -/
theorem step_call (current : (Space.Types.space state).Carrier)
    (stackValue : (Space.Types.space (stack layout)).Carrier)
    (environment : (Space.Types.environment context).Carrier)
    (safe : Safe (step entry bodies) Measure.Set.univ) :
    Safe.Meaning.meaning (step entry bodies) safe ((Sum.inl current, stackValue), environment) =
      Safe.Meaning.meaning entry entrySafe (current, stackValue, environment) := by
  refine (sumCases_at_inl _ _ _ safe (Safe.projectFirst (Safe.var _))
    (Safe.subst entry _ enter_safe entrySafe) (returned_safe bodies bodiesSafe) _ current
    ((Safe.Rules.projectFirst_apply (Phrase.var .head) _ (Safe.var _) _).trans
      ((congrArg Prod.fst (Safe.Values.var_apply .head (Safe.var _) _)).trans rfl))).trans ?_
  refine Safe.Meaning.subst_at entry entrySafe _ enter_safe _ _ _ fun boundVar => ?_
  cases boundVar with
  | head => exact Safe.Values.var_apply .head (Safe.var _) _
  | tail boundVar =>
      cases boundVar with
      | head =>
          exact (Safe.Rules.projectSecond_apply (Phrase.var (.tail .head)) _ (Safe.var _) _).trans
            ((congrArg Prod.snd (Safe.Values.var_apply (.tail .head) (Safe.var _) _)).trans rfl)
      | tail boundVar => exact Safe.Values.var_apply (.tail (.tail boundVar)) (Safe.var _) _

include entrySafe bodiesSafe in
/-- A result on the empty stack answers. -/
theorem step_answer (value : (Space.Types.space result).Carrier)
    (environment : (Space.Types.environment context).Carrier)
    (safe : Safe (step entry bodies) Measure.Set.univ) :
    Safe.Meaning.meaning (step entry bodies) safe
        ((Sum.inr value, FirstOrder.List.encode []), environment) =
      SFinite.unit _ (Sum.inr value) := by
  refine (sumCases_at_inr _ _ _ safe (Safe.projectFirst (Safe.var _))
    (Safe.subst entry _ enter_safe entrySafe) (returned_safe bodies bodiesSafe) _ value
    ((Safe.Rules.projectFirst_apply (Phrase.var .head) _ (Safe.var _) _).trans
      ((congrArg Prod.fst (Safe.Values.var_apply .head (Safe.var _) _)).trans rfl))).trans ?_
  refine (sumCases_at_inl _ _ _ (returned_safe bodies bodiesSafe)
    (Safe.listView (Safe.projectSecond (Safe.var _))) (Safe.lift (Safe.ret (Safe.inr (Safe.var _))))
    (dispatch_safe layout _
      (fun path => Safe.subst (bodies path) _ (resume_safe path.captures) (bodiesSafe path))
      (Safe.projectFirst (Safe.var _))) _ ()
    (listView_nil _ _ (Safe.projectSecond (Safe.var _)) _
      ((Safe.Rules.projectSecond_apply (Phrase.var (.tail .head)) _ (Safe.var _) _).trans
        ((congrArg Prod.snd (Safe.Values.var_apply (.tail .head) (Safe.var _) _)).trans
          rfl)))).trans ?_
  · refine (Safe.Rules.lift_ret_apply _ _ (Safe.inr (Safe.var _)) _).trans ?_
    exact congrArg (SFinite.unit _)
      ((Safe.Rules.inr_apply _ _ (Safe.var _) _).trans
        ((congrArg Sum.inr (Safe.Values.var_apply (.tail .head) (Safe.var _) _)).trans rfl))

include entrySafe bodiesSafe in
/-- A result on a frame resumes the frame's site body at the result, its
captured locals and the rest of the stack. -/
theorem step_resume (value : (Space.Types.space result).Carrier) (path : Layout.Path layout)
    (captured : (Space.Types.space (tuple path.captures)).Carrier)
    (frames : List (Space.Types.space (frame layout)).Carrier)
    (environment : (Space.Types.environment context).Carrier)
    (safe : Safe (step entry bodies) Measure.Set.univ) :
    Safe.Meaning.meaning (step entry bodies) safe
        ((Sum.inr value, FirstOrder.List.encode (frameValue path captured :: frames)),
          environment) =
      Safe.Meaning.meaning (bodies path) (bodiesSafe path)
        (value, captured, FirstOrder.List.encode frames, environment) := by
  refine (sumCases_at_inr _ _ _ safe (Safe.projectFirst (Safe.var _))
    (Safe.subst entry _ enter_safe entrySafe) (returned_safe bodies bodiesSafe) _ value
    ((Safe.Rules.projectFirst_apply (Phrase.var .head) _ (Safe.var _) _).trans
      ((congrArg Prod.fst (Safe.Values.var_apply .head (Safe.var _) _)).trans rfl))).trans ?_
  have sitesSafe : ∀ path : Layout.Path layout,
      Safe ((bodies path).subst (resume path.captures)) Measure.Set.univ :=
    fun path => Safe.subst (bodies path) _ (resume_safe path.captures) (bodiesSafe path)
  refine (sumCases_at_inr _ _ _ (returned_safe bodies bodiesSafe)
    (Safe.listView (Safe.projectSecond (Safe.var _))) (Safe.lift (Safe.ret (Safe.inr (Safe.var _))))
    (dispatch_safe layout _ sitesSafe (Safe.projectFirst (Safe.var _))) _
    (frameValue path captured, FirstOrder.List.encode frames)
    (listView_cons _ _ (Safe.projectSecond (Safe.var _)) _ _ _
      ((Safe.Rules.projectSecond_apply (Phrase.var (.tail .head)) _ (Safe.var _) _).trans
        ((congrArg Prod.snd (Safe.Values.var_apply (.tail .head) (Safe.var _) _)).trans
          rfl)))).trans ?_
  · refine (dispatch_apply layout _ sitesSafe _ (Safe.projectFirst (Safe.var _)) _ path captured _
      ((Safe.Rules.projectFirst_apply (Phrase.var .head) _ (Safe.var _) _).trans
        ((congrArg Prod.fst (Safe.Values.var_apply .head (Safe.var _) _)).trans rfl))).trans ?_
    refine Safe.Meaning.subst_at (bodies path) (bodiesSafe path) _ (resume_safe path.captures) _ _ _
      fun boundVar => ?_
    cases boundVar with
    | head => exact Safe.Values.var_apply (.tail (.tail .head)) (Safe.var _) _
    | tail boundVar =>
        cases boundVar with
        | head => exact Safe.Values.var_apply .head (Safe.var _) _
        | tail boundVar =>
            cases boundVar with
            | head =>
                exact (Safe.Rules.projectSecond_apply (Phrase.var (.tail .head)) _ (Safe.var _)
                  _).trans ((congrArg Prod.snd
                    (Safe.Values.var_apply (.tail .head) (Safe.var _) _)).trans rfl)
            | tail boundVar =>
                exact Safe.Values.var_apply (.tail (.tail (.tail (.tail boundVar)))) (Safe.var _) _

end Steps

/-! ### Environments related through a scope -/

section Related

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- A source and a target environment of a scope, beside a program
environment: the call-free locals read the same on both sides, and the program
context is read beneath them. -/
structure Related {local_ source target : Ctx}
    (scope : Scope state result layout context local_ source target)
    (sourceEnv : (Space.Types.environment source).Carrier)
    (targetEnv : (Space.Types.environment target).Carrier)
    (environment : (Space.Types.environment context).Carrier) : Prop where
  locals : ∀ {ty : Ty} (boundVar : Var local_ ty),
    Space.Types.lookup (scope.sourceMap boundVar) sourceEnv =
      Space.Types.lookup (scope.targetMap boundVar) targetEnv
  outerAt : ∀ {ty : Ty} (boundVar : Var context ty),
    Space.Types.lookup (scope.targetMap (scope.outer boundVar)) targetEnv =
      Space.Types.lookup boundVar environment

variable {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
  {sourceEnv : (Space.Types.environment source).Carrier}
  {targetEnv : (Space.Types.environment target).Carrier}
  {environment : (Space.Types.environment context).Carrier}

/-- Related environments stay related beneath one more binder holding one
value on both sides. -/
theorem Related.cons (related : Related scope sourceEnv targetEnv environment) (bound : Ty)
    (value : (Space.Types.space bound).Carrier) :
    Related (scope.cons bound) (value, sourceEnv)
      (value, targetEnv) environment where
  locals := by
    intro _ boundVar
    cases boundVar with
    | head => rfl
    | tail boundVar => exact related.locals boundVar
  outerAt := fun boundVar => related.outerAt boundVar

/-- Related environments stay related over a pushed stack. -/
theorem Related.over (related : Related scope sourceEnv targetEnv environment)
    (pushed : (Space.Types.space (stack layout)).Carrier) :
    Related scope.over sourceEnv (pushed, targetEnv) environment where
  locals := fun boundVar => related.locals boundVar
  outerAt := fun boundVar => related.outerAt boundVar

/-- Related environments stay related at a narrowed scope, its target read
back through `embed`. -/
theorem Related.narrow (related : Related scope sourceEnv targetEnv environment) (kept : Ctx)
    (keep : Renaming kept local_) :
    Related (scope.narrow kept keep) sourceEnv
      (Space.Renaming.renameEnvironment (scope.embed kept keep) targetEnv) environment where
  locals := fun boundVar => by
    rw [narrow_sourceMap]
    refine (related.locals _).trans ?_
    rw [← embed_targetMap scope kept keep boundVar]
    exact (Space.Traversal.lookup_assemble
      (fun boundVar => Space.Types.lookup (scope.embed kept keep boundVar)) _ targetEnv).symm
  outerAt := fun boundVar => by
    refine (Space.Traversal.lookup_assemble
      (fun boundVar => Space.Types.lookup (scope.embed kept keep boundVar)) _ targetEnv).trans ?_
    rw [embed_targetMap, keepOf_outer]
    exact related.outerAt boundVar

/-- A narrowed scope reads the scope's stack. -/
theorem narrow_stack (kept : Ctx) (keep : Renaming kept local_) :
    Space.Types.lookup (scope.narrow kept keep).stackVar
        (Space.Renaming.renameEnvironment (scope.embed kept keep) targetEnv) =
      Space.Types.lookup scope.stackVar targetEnv :=
  (Space.Traversal.lookup_assemble
    (fun boundVar => Space.Types.lookup (scope.embed kept keep boundVar)) _ targetEnv).trans
      (by rw [embed_stackVar])

/-- A step read back through `embed` means the step at the environment `embed`
reads. -/
theorem embed_apply (kept : Ctx) (keep : Renaming kept local_)
    (step : Code (kept ++ stack layout :: context) .sfin (outcome state result layout))
    (stepSafe : Safe step Measure.Set.univ)
    (translatedSafe : Safe (step.rename (scope.embed kept keep)) Measure.Set.univ) :
    Safe.Meaning.meaning (step.rename (scope.embed kept keep)) translatedSafe targetEnv =
      Safe.Meaning.meaning step stepSafe
        (Space.Renaming.renameEnvironment (scope.embed kept keep) targetEnv) :=
  Safe.Meaning.rename_at step stepSafe (scope.embed kept keep) translatedSafe targetEnv _
    fun boundVar => (Space.Traversal.lookup_assemble
      (fun boundVar => Space.Types.lookup (scope.embed kept keep boundVar)) boundVar targetEnv).symm

/-- Call-free code reads the same through both sides of a scope at related
environments. -/
theorem Related.transfer (related : Related scope sourceEnv targetEnv environment)
    {judgment : Judgment} (phrase : Phrase local_ judgment) (safe : Safe phrase Measure.Set.univ)
    (sourceSafe : Safe (phrase.rename scope.sourceMap) Measure.Set.univ)
    (targetSafe : Safe (phrase.rename scope.targetMap) Measure.Set.univ) :
    Safe.Meaning.meaning (phrase.rename scope.targetMap) targetSafe targetEnv =
      Safe.Meaning.meaning (phrase.rename scope.sourceMap) sourceSafe sourceEnv :=
  (Safe.Meaning.rename_at phrase safe scope.targetMap targetSafe targetEnv
      (Space.Renaming.renameEnvironment scope.sourceMap sourceEnv) fun boundVar =>
        (related.locals boundVar).symm.trans
          (Space.Traversal.lookup_assemble
            (fun boundVar => Space.Types.lookup (scope.sourceMap boundVar)) boundVar
            sourceEnv).symm).trans
    (Safe.Meaning.rename_at phrase safe scope.sourceMap sourceSafe sourceEnv _ fun boundVar =>
      (Space.Traversal.lookup_assemble
        (fun boundVar => Space.Types.lookup (scope.sourceMap boundVar)) boundVar
        sourceEnv).symm).symm

/-- A sound scope's projection to the program context reads the program
environment at related environments. -/
theorem Related.outer_eq {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope)
    (related : Related scope sourceEnv targetEnv environment) :
    fixScope.outer sourceEnv = environment :=
  Safe.Substitution.environment_ext _ _ fun boundVar =>
    (sound.outerRead sourceEnv boundVar).trans
      ((related.locals (scope.outer boundVar)).trans (related.outerAt boundVar))

end Related

/-! ### Which pieces name `again` -/

section Omits

variable {state result : Ty} {context current : Ctx}

/-- A bind omits `again` when its source and its continuation do. -/
theorem omits_bind (fixScope : Safe.FixScope state result context current)
    {left right : Grade} {first ty : Ty} (source : Phrase current (.code left first))
    (rest : Phrase (first :: current) (.code right ty)) :
    fixScope.omits (Phrase.bind source rest) =
      (fixScope.omits source && (fixScope.cons first).omits rest) := by
  unfold Safe.FixScope.omits
  show (Phrase.bind <$> PartialRenaming.renameOption source fixScope.drop <*>
      PartialRenaming.renameOption rest (PartialRenaming.lift fixScope.drop)).isSome =
    ((PartialRenaming.renameOption source fixScope.drop).isSome &&
      (PartialRenaming.renameOption rest (PartialRenaming.lift fixScope.drop)).isSome)
  cases PartialRenaming.renameOption source fixScope.drop <;>
    cases PartialRenaming.renameOption rest (PartialRenaming.lift fixScope.drop) <;> rfl

/-- A case split omits `again` when its scrutinee and both branches do. -/
theorem omits_sumCases (fixScope : Safe.FixScope state result context current)
    {left right ty : Ty} {grade : Grade} (scrutinee : Phrase current (.val (.sum left right)))
    (first : Phrase (left :: current) (.code grade ty))
    (second : Phrase (right :: current) (.code grade ty)) :
    fixScope.omits (Phrase.sumCases scrutinee first second) =
      (fixScope.omits scrutinee && (fixScope.cons left).omits first &&
        (fixScope.cons right).omits second) := by
  unfold Safe.FixScope.omits
  show (Phrase.sumCases <$> PartialRenaming.renameOption scrutinee fixScope.drop <*>
      PartialRenaming.renameOption first (PartialRenaming.lift fixScope.drop) <*>
      PartialRenaming.renameOption second (PartialRenaming.lift fixScope.drop)).isSome =
    ((PartialRenaming.renameOption scrutinee fixScope.drop).isSome &&
      (PartialRenaming.renameOption first (PartialRenaming.lift fixScope.drop)).isSome &&
      (PartialRenaming.renameOption second (PartialRenaming.lift fixScope.drop)).isSome)
  cases PartialRenaming.renameOption scrutinee fixScope.drop <;>
    cases PartialRenaming.renameOption first (PartialRenaming.lift fixScope.drop) <;>
    cases PartialRenaming.renameOption second (PartialRenaming.lift fixScope.drop) <;> rfl

end Omits

/-! ### Translations are safe -/

section Safety

variable {state result : Ty} {layout : Layout} {context : Ctx}
  {bodies : Bodies state result layout context}

theorem cast_safe {current : Ctx} {first second : Ctx} (same : first = second)
    {value : Val current (tuple second)} (safe : Safe value Measure.Set.univ) :
    Safe (same.symm ▸ value : Val current (tuple first)) Measure.Set.univ := by
  subst same
  exact safe

theorem cast_apply {current : Ctx} {first second : Ctx} (same : first = second)
    (value : Val current (tuple second)) (safe : Safe value Measure.Set.univ)
    (castSafe : Safe (same.symm ▸ value : Val current (tuple first)) Measure.Set.univ)
    (input : (Space.Types.environment current).Carrier) :
    Safe.Meaning.meaning (same.symm ▸ value : Val current (tuple first)) castSafe input =
      same.symm ▸ Safe.Meaning.meaning value safe input := by
  subst same
  rfl

/-- A translation is safe everywhere at a scope whose captured locals are. -/
theorem translates_safe {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {phrase : Code source .sfin result} {translated : Code target .sfin (outcome state result layout)}
    (translates : Translates bodies scope phrase translated) :
    Safe scope.capture Measure.Set.univ → Safe translated Measure.Set.univ := by
  induction translates with
  | answer code safe =>
      intro _
      exact Safe.Meaning.bind_safe _ _ (Safe.rename _ _ safe)
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (Safe.lift (Safe.ret (Safe.inl (Safe.pair (Safe.inr (Safe.var _)) (Safe.var _))))))
  | tail argument safe =>
      intro _
      exact Safe.lift (Safe.ret (Safe.inl (Safe.pair (Safe.inl (Safe.rename _ _ safe)) (Safe.var _))))
  | push argument safe path captured _ _ _ =>
      intro captureSafe
      exact Safe.lift (Safe.ret (Safe.inl (Safe.pair (Safe.inl (Safe.rename _ _ safe))
        (Safe.listCons (inject_safe path (cast_safe captured captureSafe)) (Safe.var _)))))
  | pushNarrow argument safe kept keep path captured _ _ _ =>
      intro _
      exact Safe.lift (Safe.ret (Safe.inl (Safe.pair (Safe.inl (Safe.rename _ _ safe))
        (Safe.listCons (inject_safe path
          (cast_safe captured (Safe.rename _ _ (narrow_captureSafe _ kept keep)))) (Safe.var _)))))
  | join path captured _ _ _ _ startSafe _ =>
      intro captureSafe
      exact Safe.Meaning.bind_safe _ _
        (Safe.lift (Safe.ret (Safe.listCons (inject_safe path (cast_safe captured captureSafe))
          (Safe.var _))))
        (Safe.safe_restrict _ (fun _ _ => trivial) (startSafe (Safe.weaken captureSafe)))
  | bindProb code safe _ restSafe =>
      intro captureSafe
      exact Safe.Meaning.bind_safe _ _ (Safe.rename _ _ safe)
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (restSafe (Safe.pair (Safe.var _) (Safe.weaken captureSafe))))
  | bindSfin code safe _ restSafe =>
      intro captureSafe
      exact Safe.Meaning.bind_safe _ _ (Safe.rename _ _ safe)
        (Safe.safe_restrict _ (fun _ _ => trivial)
          (restSafe (Safe.pair (Safe.var _) (Safe.weaken captureSafe))))
  | narrow kept keep _ stepSafe =>
      intro _
      exact Safe.rename _ _ (stepSafe (narrow_captureSafe _ kept keep))
  | cases scrutinee safe _ _ firstSafe secondSafe =>
      intro captureSafe
      exact sumCases_safe (Safe.rename _ _ safe)
        (firstSafe (Safe.pair (Safe.var _) (Safe.weaken captureSafe)))
        (secondSafe (Safe.pair (Safe.var _) (Safe.weaken captureSafe)))

end Safety

/-! ### Call-free bodies -/

section CallFree

variable {state result : Ty} {layout : Layout} {context : Ctx}
  {bodies : Bodies state result layout context}

/-- A returned result on a stack, as the step's outcome. -/
noncomputable def stopped (stackValue : (Space.Types.space (stack layout)).Carrier) :
    Hom (Space.Types.space result) (SFinite.object (Space.Types.space (outcome state result layout))) :=
  Hom.comp (SFinite.unit _)
    (Hom.comp (Space.inl (Space.Types.space (machine state result layout)) (Space.Types.space result))
      (Space.pair (Space.inr (Space.Types.space state) (Space.Types.space result))
        (Hom.constant _ (Space.Types.space (stack layout)) stackValue)))

theorem answered_apply {target : Ctx} (stackVar : Var target (stack layout))
    (safe : Safe (Phrase.lift (Phrase.ret
      (Phrase.inl (right := result) (Phrase.pair (Phrase.inr (left := state) (Phrase.var .head))
        (Phrase.var (.tail stackVar))))) :
        Code (result :: target) .sfin (outcome state result layout)) Measure.Set.univ)
    (value : (Space.Types.space result).Carrier) (input : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (Phrase.lift (Phrase.ret
      (Phrase.inl (right := result) (Phrase.pair (Phrase.inr (left := state) (Phrase.var .head))
        (Phrase.var (.tail stackVar)))))) safe (value, input) =
      stopped (state := state) (result := result) (Space.Types.lookup stackVar input) value := by
  refine (Safe.Rules.lift_ret_apply _ _
    (Safe.inl (Safe.pair (Safe.inr (Safe.var _)) (Safe.var _))) _).trans ?_
  refine congrArg (SFinite.unit _) ((Safe.Rules.inl_apply _ _
    (Safe.pair (Safe.inr (Safe.var _)) (Safe.var _)) _).trans (congrArg Sum.inl ?_))
  refine (Safe.Rules.pair_apply _ _ _ (Safe.inr (Safe.var _)) (Safe.var _) _).trans (Prod.ext ?_ ?_)
  · exact (Safe.Rules.inr_apply _ _ (Safe.var _) _).trans
      (congrArg Sum.inr (Safe.Values.var_apply .head (Safe.var _) _))
  · exact Safe.Values.var_apply (.tail stackVar) (Safe.var _) _

/-- A body that never calls `again` translates to its own law, returned on the
stack. -/
theorem callFree {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {phrase : Code source .sfin result} {translated : Code target .sfin (outcome state result layout)}
    (translates : Translates bodies scope phrase translated) :
    ∀ {fixScope : Safe.FixScope state result context source},
      Sound scope fixScope → fixScope.omits phrase = true →
      ∃ phraseSafe : Safe phrase Measure.Set.univ,
        ∀ (translatedSafe : Safe translated Measure.Set.univ) sourceEnv targetEnv environment,
          Related scope sourceEnv targetEnv environment →
          Safe.Meaning.meaning translated translatedSafe targetEnv =
            SFinite.bind (Safe.Meaning.meaning phrase phraseSafe sourceEnv)
              (stopped (state := state) (Space.Types.lookup scope.stackVar targetEnv)) := by
  induction translates with
  | answer code safe =>
      intro fixScope sound _
      refine ⟨Safe.rename _ _ safe, fun translatedSafe sourceEnv targetEnv environment related => ?_⟩
      refine (Safe.Meaning.bind_embed_everywhere _ _ translatedSafe (Safe.rename _ _ safe)
        (Safe.lift (Safe.ret (Safe.inl (Safe.pair (Safe.inr (Safe.var _)) (Safe.var _)))))
        targetEnv).trans ?_
      exact SFinite.bind_congr (related.transfer code safe _ _) fun value =>
        answered_apply _ _ value targetEnv
  | @tail _ _ _ scope argument safe =>
      intro fixScope sound omitted
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      rw [sound.again, omitted] at named
      exact absurd named (by decide)
  | @push _ _ _ scope argument safe path captured _ _ _ _ _ =>
      intro fixScope sound omitted
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      rw [sound.again] at named
      rw [omits_bind, named, Bool.false_and] at omitted
      exact absurd omitted (by decide)
  | @pushNarrow _ _ _ scope argument safe _ _ path captured _ _ _ _ _ =>
      intro fixScope sound omitted
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      rw [sound.again] at named
      rw [omits_bind, named, Bool.false_and] at omitted
      exact absurd omitted (by decide)
  | join path captured calls _ _ _ _ _ =>
      intro fixScope sound omitted
      rw [omits_bind, sound.calls calls, Bool.false_and] at omitted
      exact absurd omitted (by decide)
  | bindProb code safe rest restFree =>
      intro fixScope sound omitted
      rw [omits_bind] at omitted
      obtain ⟨restSafe, restEqual⟩ :=
        restFree (sound.cons _) (Bool.and_eq_true_iff.1 omitted).2
      refine ⟨Safe.Meaning.bind_safe _ _ (Safe.rename _ _ safe)
        (Safe.safe_restrict _ (fun _ _ => trivial) restSafe),
        fun translatedSafe sourceEnv targetEnv environment related => ?_⟩
      have restStepSafe := translates_safe rest (sound.cons _).captureSafe
      refine (Safe.Meaning.bind_embed_everywhere _ _ translatedSafe (Safe.rename _ _ safe)
        restStepSafe targetEnv).trans ?_
      refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law _)
        (Safe.Meaning.bind_embed_everywhere _ _ _ (Safe.rename _ _ safe) restSafe sourceEnv)).symm
      rw [SFinite.bind_assoc]
      exact SFinite.bind_congr
        (congrArg (Space.Monad.Laws.embed .prob (Space.Types.space _)).toFun (related.transfer code safe _ _)) fun value =>
          restEqual restStepSafe _ _ _ (related.cons _ value)
  | bindSfin code safe rest restFree =>
      intro fixScope sound omitted
      rw [omits_bind] at omitted
      obtain ⟨restSafe, restEqual⟩ :=
        restFree (sound.cons _) (Bool.and_eq_true_iff.1 omitted).2
      refine ⟨Safe.Meaning.bind_safe _ _ (Safe.rename _ _ safe)
        (Safe.safe_restrict _ (fun _ _ => trivial) restSafe),
        fun translatedSafe sourceEnv targetEnv environment related => ?_⟩
      have restStepSafe := translates_safe rest (sound.cons _).captureSafe
      refine (Safe.Meaning.bind_embed_everywhere _ _ translatedSafe (Safe.rename _ _ safe)
        restStepSafe targetEnv).trans ?_
      refine Eq.trans ?_ (congrArg (fun law => SFinite.bind law _)
        (Safe.Meaning.bind_embed_everywhere _ _ _ (Safe.rename _ _ safe) restSafe sourceEnv)).symm
      rw [SFinite.bind_assoc]
      exact SFinite.bind_congr
        (congrArg (Space.Monad.Laws.embed .sfin (Space.Types.space _)).toFun (related.transfer code safe _ _)) fun value =>
          restEqual restStepSafe _ _ _ (related.cons _ value)
  | @narrow _ _ _ scope kept keep _ step stepTranslates stepFree =>
      intro fixScope sound omitted
      obtain ⟨phraseSafe, equal⟩ := stepFree (sound.narrow kept keep) omitted
      refine ⟨phraseSafe, fun translatedSafe sourceEnv targetEnv environment related => ?_⟩
      have stepSafe := translates_safe stepTranslates (narrow_captureSafe scope kept keep)
      rw [embed_apply kept keep step stepSafe translatedSafe,
        equal stepSafe sourceEnv _ environment (related.narrow kept keep), narrow_stack]
  | @cases _ _ _ scope _ _ scrutinee safe _ _ _ _ first second firstFree secondFree =>
      intro fixScope sound omitted
      rw [omits_sumCases, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at omitted
      obtain ⟨firstSafe, firstEqual⟩ := firstFree (sound.cons _) omitted.1.2
      obtain ⟨secondSafe, secondEqual⟩ := secondFree (sound.cons _) omitted.2
      refine ⟨sumCases_safe (Safe.rename _ _ safe) firstSafe secondSafe,
        fun translatedSafe sourceEnv targetEnv environment related => ?_⟩
      have firstStepSafe := translates_safe first (sound.cons _).captureSafe
      have secondStepSafe := translates_safe second (sound.cons _).captureSafe
      have transfer := related.transfer scrutinee safe (Safe.rename _ _ safe) (Safe.rename _ _ safe)
      cases selected : Safe.Meaning.meaning (scrutinee.rename scope.sourceMap)
          (Safe.rename _ _ safe) sourceEnv with
      | inl value =>
          rw [sumCases_at_inl _ _ _ translatedSafe (Safe.rename _ _ safe) firstStepSafe
              secondStepSafe targetEnv value (transfer.trans selected),
            sumCases_at_inl _ _ _ _ (Safe.rename _ _ safe) firstSafe secondSafe sourceEnv value
              selected]
          exact firstEqual firstStepSafe _ _ _ (related.cons _ value)
      | inr value =>
          rw [sumCases_at_inr _ _ _ translatedSafe (Safe.rename _ _ safe) firstStepSafe
              secondStepSafe targetEnv value (transfer.trans selected),
            sumCases_at_inr _ _ _ _ (Safe.rename _ _ safe) firstSafe secondSafe sourceEnv value
              selected]
          exact secondEqual secondStepSafe _ _ _ (related.cons _ value)

end CallFree

/-! ### The body's reading -/

section Reading

variable {state result : Ty} {layout : Layout} {context : Ctx}
  {bodies : Bodies state result layout context}

/-- Every state at every environment: the invariant the law reads a `fix` on. -/
abbrev everywhere (state : Ty) (context : Ctx) : Safe.Invariant state context :=
  Safe.Invariant.anyState state Measure.Set.univ

theorem everywhere_holds {state : Ty} {context : Ctx}
    (point : (Space.product (Space.Types.space state) (Space.Types.environment context)).Carrier) :
    everywhere state context point :=
  trivial

/-- A translated body reads on every region of a sound scope. -/
theorem translates_reads {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {phrase : Code source .sfin result} {translated : Code target .sfin (outcome state result layout)}
    (translates : Translates bodies scope phrase translated) :
    ∀ {fixScope : Safe.FixScope state result context source},
      Sound scope fixScope → ∀ region : Safe.Region source,
        (Safe.fixChild fixScope phrase (Safe.denoteOn phrase region)
          (Safe.fixRead phrase fixScope (everywhere state context) region)).Dom := by
  induction translates with
  | answer code safe =>
      intro fixScope sound region
      obtain ⟨reads, _⟩ := Fix.Induction.fixChild_own_operator fixScope (everywhere state context) _
        (sound.omits code) (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe))
      exact reads
  | @tail _ _ _ scope argument safe =>
      intro fixScope sound region
      rw [← sound.again]
      obtain ⟨reads, _⟩ := Fix.Induction.fixChild_call_operator fixScope (everywhere state context)
        (argument.rename scope.sourceMap) (sound.omits argument)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)) (fun _ => trivial)
      exact reads
  | @push _ _ _ scope argument safe path captured rest _ _ _ restReads =>
      intro fixScope sound region
      rw [← sound.again]
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      obtain ⟨sourceReads, _⟩ := Fix.Induction.fixChild_call_operator fixScope
        (everywhere state context) (argument.rename scope.sourceMap) (sound.omits argument)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)) (fun _ => trivial)
      obtain ⟨reads, _⟩ := Fix.Induction.fixChild_bind_operator fixScope (everywhere state context)
        _ rest (by rw [omits_bind, named, Bool.false_and]) sourceReads
        (restReads (sound.cons result) (region.extend result))
      exact reads
  | @pushNarrow _ _ _ scope argument safe kept keep path captured rest _ _ _ restReads =>
      intro fixScope sound region
      rw [← sound.again]
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      obtain ⟨sourceReads, _⟩ := Fix.Induction.fixChild_call_operator fixScope
        (everywhere state context) (argument.rename scope.sourceMap) (sound.omits argument)
        (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)) (fun _ => trivial)
      obtain ⟨reads, _⟩ := Fix.Induction.fixChild_bind_operator fixScope (everywhere state context)
        _ rest (by rw [omits_bind, named, Bool.false_and]) sourceReads
        (restReads ((sound.narrow kept keep).cons result) (region.extend result))
      exact reads
  | @join _ _ _ scope path captured start calls _ rest _ _ _ _ startReads restReads =>
      intro fixScope sound region
      obtain ⟨reads, _⟩ := Fix.Induction.fixChild_bind_operator fixScope (everywhere state context)
        start rest (by rw [omits_bind, sound.calls calls, Bool.false_and])
        (startReads sound.over region) (restReads (sound.cons result) (region.extend result))
      exact reads
  | @bindProb _ _ _ scope first code safe rest _ restTranslates restReads =>
      intro fixScope sound region
      by_cases omitted : fixScope.omits (Phrase.bind (code.rename scope.sourceMap) rest) = true
      · obtain ⟨phraseSafe, _⟩ := callFree (.bindProb code safe restTranslates) sound omitted
        obtain ⟨reads, _⟩ := Fix.Induction.fixChild_own_operator fixScope (everywhere state context)
          _ omitted (Safe.safe_restrict _ (fun _ _ => trivial) phraseSafe)
        exact reads
      · obtain ⟨sourceReads, _⟩ := Fix.Induction.fixChild_own_operator fixScope
          (everywhere state context) _ (sound.omits code)
          (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe))
        obtain ⟨reads, _⟩ := Fix.Induction.fixChild_bind_operator fixScope
          (everywhere state context) _ rest (Bool.eq_false_iff.2 omitted) sourceReads
          (restReads (sound.cons first) (region.extend first))
        exact reads
  | @bindSfin _ _ _ scope first code safe rest _ restTranslates restReads =>
      intro fixScope sound region
      by_cases omitted : fixScope.omits (Phrase.bind (code.rename scope.sourceMap) rest) = true
      · obtain ⟨phraseSafe, _⟩ := callFree (.bindSfin code safe restTranslates) sound omitted
        obtain ⟨reads, _⟩ := Fix.Induction.fixChild_own_operator fixScope (everywhere state context)
          _ omitted (Safe.safe_restrict _ (fun _ _ => trivial) phraseSafe)
        exact reads
      · obtain ⟨sourceReads, _⟩ := Fix.Induction.fixChild_own_operator fixScope
          (everywhere state context) _ (sound.omits code)
          (Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe))
        obtain ⟨reads, _⟩ := Fix.Induction.fixChild_bind_operator fixScope
          (everywhere state context) _ rest (Bool.eq_false_iff.2 omitted) sourceReads
          (restReads (sound.cons first) (region.extend first))
        exact reads
  | narrow kept keep _ stepReads =>
      intro fixScope sound region
      exact stepReads (sound.narrow kept keep) region
  | @cases _ _ _ scope left right scrutinee safe first second _ _ firstTranslates secondTranslates
      firstReads secondReads =>
      intro fixScope sound region
      by_cases omitted :
          fixScope.omits (Phrase.sumCases (scrutinee.rename scope.sourceMap) first second) = true
      · obtain ⟨phraseSafe, _⟩ :=
          callFree (.cases scrutinee safe firstTranslates secondTranslates) sound omitted
        obtain ⟨reads, _⟩ := Fix.Induction.fixChild_own_operator fixScope (everywhere state context)
          _ omitted (Safe.safe_restrict _ (fun _ _ => trivial) phraseSafe)
        exact reads
      · have scrutineeSafe : Safe (scrutinee.rename scope.sourceMap) region :=
          Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
        obtain ⟨reads, _⟩ := Fix.Induction.fixChild_cases_operator fixScope
          (everywhere state context) _ first second (Bool.eq_false_iff.2 omitted)
          (sound.omits scrutinee) scrutineeSafe (firstReads (sound.cons left) _)
          (secondReads (sound.cons right) _)
        exact reads

end Reading

/-! ### Running a step's law -/

section Run

variable {state result : Ty} {layout : Layout} {context : Ctx}

/-- A family on the loop's states, read at a returned result on a stack. -/
noncomputable def returned
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (stackValue : (Space.Types.space (stack layout)).Carrier) :
    SFinite.FamilyHom (Space.Types.space result) (Space.Types.space result) :=
  Hom.comp family
    (Space.pair (Space.inr (Space.Types.space state) (Space.Types.space result))
      (Hom.constant _ (Space.Types.space (stack layout)) stackValue))

/-- A step's law, continued by a family at a next state and answered at a
result: one step of Probability's state loop. -/
noncomputable def run
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (law : (SFinite.object (Space.Types.space (outcome state result layout))).Carrier) :
    (SFinite.object (Space.Types.space result)).Carrier :=
  SFinite.bind law (Space.copair family (SFinite.unit _))

theorem run_unit
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (outcomeValue : (Space.Types.space (outcome state result layout)).Carrier) :
    run family (SFinite.unit _ outcomeValue) =
      Space.copair family (SFinite.unit _) outcomeValue :=
  SFinite.pure_bind _ _

theorem run_stopped
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (law : (SFinite.object (Space.Types.space result)).Carrier)
    (stackValue : (Space.Types.space (stack layout)).Carrier) :
    run family (SFinite.bind law (stopped (state := state) stackValue)) =
      SFinite.bind law (returned family stackValue) := by
  unfold run
  rw [SFinite.bind_assoc]
  exact SFinite.bind_congr rfl fun _ => SFinite.pure_bind _ _

/-- A tail call's translation means a call at the argument on the same stack. -/
theorem called_apply {target : Ctx} (argument : Val target state)
    (stackVar : Var target (stack layout)) (argumentSafe : Safe argument Measure.Set.univ)
    (safe : Safe (Phrase.lift (Phrase.ret (Phrase.inl (right := result)
      (Phrase.pair (Phrase.inl (right := result) argument) (Phrase.var stackVar)))))
      Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    Safe.Meaning.meaning (Phrase.lift (Phrase.ret (Phrase.inl (right := result)
      (Phrase.pair (Phrase.inl (right := result) argument) (Phrase.var stackVar))))) safe input =
      SFinite.unit (Space.Types.space (outcome state result layout))
        (Sum.inl (Sum.inl (Safe.Meaning.meaning argument argumentSafe input),
          Space.Types.lookup stackVar input)) := by
  refine (Safe.Rules.lift_ret_apply _ _
    (Safe.inl (Safe.pair (Safe.inl argumentSafe) (Safe.var _))) input).trans ?_
  refine congrArg (SFinite.unit _) ((Safe.Rules.inl_apply _ _
    (Safe.pair (Safe.inl argumentSafe) (Safe.var _)) input).trans (congrArg Sum.inl ?_))
  refine (Safe.Rules.pair_apply _ _ _ (Safe.inl argumentSafe) (Safe.var _) input).trans
    (Prod.ext ?_ ?_)
  · exact Safe.Rules.inl_apply _ _ argumentSafe input
  · exact Safe.Values.var_apply stackVar (Safe.var _) input

/-- A bound call's translation means a call at the argument on the stack with
the frame pushed. -/
theorem pushed_apply {target : Ctx} (argument : Val target state) (frameVal : Val target (frame layout))
    (stackVar : Var target (stack layout)) (argumentSafe : Safe argument Measure.Set.univ)
    (frameSafe : Safe frameVal Measure.Set.univ)
    (safe : Safe (Phrase.lift (Phrase.ret (Phrase.inl (right := result)
      (Phrase.pair (Phrase.inl (right := result) argument)
        (Phrase.listCons frameVal (Phrase.var stackVar)))))) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (frameMeaning : (Space.Types.space (frame layout)).Carrier)
    (framed : Safe.Meaning.meaning frameVal frameSafe input = frameMeaning) :
    Safe.Meaning.meaning (Phrase.lift (Phrase.ret (Phrase.inl (right := result)
      (Phrase.pair (Phrase.inl (right := result) argument)
        (Phrase.listCons frameVal (Phrase.var stackVar)))))) safe input =
      SFinite.unit (Space.Types.space (outcome state result layout))
        (Sum.inl (Sum.inl (Safe.Meaning.meaning argument argumentSafe input),
          FirstOrder.List.encode (frameMeaning ::
            FirstOrder.List.decode (Space.Types.lookup stackVar input)))) := by
  refine (Safe.Rules.lift_ret_apply _ _
    (Safe.inl (Safe.pair (Safe.inl argumentSafe) (Safe.listCons frameSafe (Safe.var _)))) input).trans
    ?_
  refine congrArg (SFinite.unit _) ((Safe.Rules.inl_apply _ _
    (Safe.pair (Safe.inl argumentSafe) (Safe.listCons frameSafe (Safe.var _))) input).trans
      (congrArg Sum.inl ?_))
  refine (Safe.Rules.pair_apply _ _ _ (Safe.inl argumentSafe) (Safe.listCons frameSafe (Safe.var _))
    input).trans (Prod.ext ?_ ?_)
  · exact Safe.Rules.inl_apply _ _ argumentSafe input
  · refine (Safe.Rules.listCons_apply _ _ _ frameSafe (Safe.var _) input).trans ?_
    rw [framed, Safe.Values.var_apply stackVar (Safe.var _) input]

/-- A join's translation means the step over the stack with the frame
pushed. -/
theorem joined_apply {target : Ctx} (frameVal : Val target (frame layout))
    (stackVar : Var target (stack layout)) (frameSafe : Safe frameVal Measure.Set.univ)
    (startStep : Code (stack layout :: target) .sfin (outcome state result layout))
    (startSafe : Safe startStep Measure.Set.univ)
    (safe : Safe (Phrase.bind (Phrase.lift (Phrase.ret (Phrase.listCons frameVal (Phrase.var stackVar))))
      startStep) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (frameMeaning : (Space.Types.space (frame layout)).Carrier)
    (framed : Safe.Meaning.meaning frameVal frameSafe input = frameMeaning) :
    Safe.Meaning.meaning (Phrase.bind (Phrase.lift (Phrase.ret
        (Phrase.listCons frameVal (Phrase.var stackVar)))) startStep) safe input =
      Safe.Meaning.meaning startStep startSafe
        (FirstOrder.List.encode (frameMeaning ::
          FirstOrder.List.decode (Space.Types.lookup stackVar input)), input) := by
  refine (Safe.Meaning.bind_embed_everywhere _ _ safe
    (Safe.lift (Safe.ret (Safe.listCons frameSafe (Safe.var _)))) startSafe input).trans ?_
  rw [Safe.Rules.lift_ret_apply _ _ (Safe.listCons frameSafe (Safe.var _)) input]
  refine (SFinite.pure_bind _ _).trans ?_
  refine congrArg (fun stackValue => Safe.Meaning.meaning startStep startSafe (stackValue, input)) ?_
  refine (Safe.Rules.listCons_apply _ _ _ frameSafe (Safe.var _) input).trans ?_
  rw [framed, Safe.Values.var_apply stackVar (Safe.var _) input]

/-- A site body cast along its captured locals reads the cast tuple as the
original. -/
theorem cast_body_apply {first second : Ctx} (same : first = second)
    (code : Code (siteContext state result layout second context) .sfin (outcome state result layout))
    (safe : Safe code Measure.Set.univ)
    (castSafe : Safe (same.symm ▸ code :
      Code (siteContext state result layout first context) .sfin (outcome state result layout))
      Measure.Set.univ)
    (value : (Space.Types.space result).Carrier)
    (captured : (Space.Types.space (tuple second)).Carrier)
    (stackValue : (Space.Types.space (stack layout)).Carrier)
    (environment : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (same.symm ▸ code :
        Code (siteContext state result layout first context) .sfin (outcome state result layout))
        castSafe
        (value, (same.symm ▸ captured : (Space.Types.space (tuple first)).Carrier), stackValue,
          environment) =
      Safe.Meaning.meaning code safe (value, captured, stackValue, environment) := by
  subst same
  rfl

end Run

/-- A site body read back through a sound scope substitutes safely. -/
theorem restore_lift_safe {state result : Ty} {layout : Layout} {context : Ctx}
    {local_ source target : Ctx} {scope : Scope state result layout context local_ source target}
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) :
    ∀ {ty : Ty} (boundVar : Var (result :: target) ty),
      Safe (Substitution.lift (bound := result) scope.restore boundVar) Measure.Set.univ
  | _, .head => Safe.var _
  | _, .tail boundVar => Safe.weaken (sound.restoreSafe boundVar)

/-! ### The simulation -/

section Simulation

variable {state result : Ty} {layout : Layout} {context : Ctx}
  {bodies : Bodies state result layout context}

/-- A body that never calls `again`, read at a related point and bound into a
family at the returned result, is that family run on its translation. -/
theorem free_run {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {phrase : Code source .sfin result} {translated : Code target .sfin (outcome state result layout)}
    (translates : Translates bodies scope phrase translated)
    {fixScope : Safe.FixScope state result context source}
    (sound : Sound scope fixScope) (omitted : fixScope.omits phrase = true)
    (region : Safe.Region source)
    (reads : (Safe.fixChild fixScope phrase (Safe.denoteOn phrase region)
      (Safe.fixRead phrase fixScope (everywhere state context) region)).Dom)
    (point : region.space.Carrier) (targetEnv : (Space.Types.environment target).Carrier)
    (translatedSafe : Safe translated Measure.Set.univ)
    {environment : (Space.Types.environment context).Carrier}
    (related : Related scope point.val targetEnv environment)
    (approximant : SFinite.FamilyHom (everywhere state context).space (Space.Types.space result))
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result)) :
    SFinite.bind (((Safe.fixChild fixScope phrase (Safe.denoteOn phrase region)
          (Safe.fixRead phrase fixScope (everywhere state context) region)).get reads).operator
        approximant point)
        (returned family (Space.Types.lookup scope.stackVar targetEnv)) =
      run family (Safe.Meaning.meaning translated translatedSafe targetEnv) := by
  obtain ⟨phraseSafe, equal⟩ := callFree translates sound omitted
  have regionSafe : Safe phrase region := Safe.safe_restrict _ (fun _ _ => trivial) phraseSafe
  obtain ⟨_, own⟩ := Fix.Induction.fixChild_own_operator fixScope (everywhere state context) phrase
    omitted regionSafe
  rw [own approximant point, equal translatedSafe point.val targetEnv environment related,
    run_stopped]
  exact congrArg (fun law => SFinite.bind law (returned family (Space.Types.lookup scope.stackVar targetEnv)))
    (Safe.Meaning.meaningOn_eq_meaning phrase phraseSafe regionSafe point)

variable (rel : (SFinite.object (Space.Types.space result)).Carrier →
    (SFinite.object (Space.Types.space result)).Carrier → Prop)
  (relRefl : ∀ law, rel law law)
  (relBind : ∀ (ty : Ty) (law : (SFinite.object (Space.Types.space ty)).Carrier)
    (first second : Hom (Space.Types.space ty) (SFinite.object (Space.Types.space result))),
    (∀ value, rel (first value) (second value)) →
      rel (SFinite.bind law first) (SFinite.bind law second))
  (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ)
  (approximant : SFinite.FamilyHom (everywhere state context).space (Space.Types.space result))
  (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
    (Space.Types.space result))
  (environment : (Space.Types.environment context).Carrier)

include relRefl relBind in
/-- A translated body read at an approximant and a point, bound into a family at
the returned result on the point's stack, is related to the family run on its
translation at a related target environment, for any transitive relation that
bind keeps, given the relation at a call and at a result returned onto a frame. -/
theorem simulate
    (called : ∀ current stackValue,
      rel (SFinite.bind (approximant (⟨(current, environment), everywhere_holds _⟩ :
          (everywhere state context).space.Carrier)) (returned family stackValue))
        (family (Sum.inl current, stackValue)))
    (relTrans : ∀ {first second third}, rel first second → rel second third → rel first third)
    (resumed : ∀ value stackValue (path : Layout.Path layout)
        (captured : (Space.Types.space (tuple path.captures)).Carrier)
        (rest : (SFinite.object (Space.Types.space result)).Carrier),
      rel rest (run family (Safe.Meaning.meaning (bodies path) (bodiesSafe path)
        (value, captured, stackValue, environment))) →
      rel rest (family (Sum.inr value,
        FirstOrder.List.encode (frameValue path captured :: FirstOrder.List.decode stackValue))))
    {local_ source target : Ctx}
    {scope : Scope state result layout context local_ source target}
    {phrase : Code source .sfin result} {translated : Code target .sfin (outcome state result layout)}
    (translates : Translates bodies scope phrase translated) :
    ∀ {fixScope : Safe.FixScope state result context source},
      Sound scope fixScope → ∀ (region : Safe.Region source)
        (reads : (Safe.fixChild fixScope phrase (Safe.denoteOn phrase region)
          (Safe.fixRead phrase fixScope (everywhere state context) region)).Dom)
        (point : region.space.Carrier) (targetEnv : (Space.Types.environment target).Carrier)
        (translatedSafe : Safe translated Measure.Set.univ),
        Related scope point.val targetEnv environment →
        rel (SFinite.bind (((Safe.fixChild fixScope phrase (Safe.denoteOn phrase region)
              (Safe.fixRead phrase fixScope (everywhere state context) region)).get reads).operator
            approximant point)
            (returned family (Space.Types.lookup scope.stackVar targetEnv)))
          (run family (Safe.Meaning.meaning translated translatedSafe targetEnv)) := by
  have transport : ∀ {first first' second second'}, first = first' → second = second' →
      rel first' second' → rel first second :=
    fun firsts seconds related => (congr (congrArg rel firsts) seconds).mpr related
  have pushed : ∀ current stackValue (path : Layout.Path layout)
      (captured : (Space.Types.space (tuple path.captures)).Carrier)
      (rest : Hom (Space.Types.space result) (SFinite.object (Space.Types.space result))),
      (∀ value, rel (rest value)
        (run family (Safe.Meaning.meaning (bodies path) (bodiesSafe path)
          (value, captured, stackValue, environment)))) →
      rel (SFinite.bind (approximant (⟨(current, environment), everywhere_holds _⟩ :
          (everywhere state context).space.Carrier)) rest)
        (family (Sum.inl current,
          FirstOrder.List.encode (frameValue path captured :: FirstOrder.List.decode stackValue))) :=
    fun current stackValue path captured rest kernels =>
      relTrans (relBind result _ rest _ fun value =>
          resumed value stackValue path captured _ (kernels value))
        (called current _)
  induction translates with
  | answer code safe =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      rw [free_run (bodies := bodies) (.answer code safe) sound (sound.omits code) region reads point targetEnv
        translatedSafe related approximant family]
      exact relRefl _
  | @tail _ _ _ scope argument safe =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      revert reads
      rw [← sound.again]
      intro reads
      have argumentSafe : Safe (argument.rename scope.sourceMap) region :=
        Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
      obtain ⟨_, call⟩ := Fix.Induction.fixChild_call_operator fixScope (everywhere state context)
        (argument.rename scope.sourceMap) (sound.omits argument) argumentSafe (fun _ => everywhere_holds _)
      have here : (⟨(Safe.meaningOn (argument.rename scope.sourceMap) region argumentSafe point,
            fixScope.outer point.val), everywhere_holds _⟩ : (everywhere state context).space.Carrier) =
          ⟨(Safe.Meaning.meaning (argument.rename scope.targetMap) (Safe.rename _ _ safe) targetEnv,
            environment), everywhere_holds _⟩ :=
        Subtype.ext (Prod.ext
          ((Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename _ _ safe) argumentSafe point).trans
            (related.transfer argument safe _ _).symm)
          (related.outer_eq sound))
      rw [call approximant point]
      exact transport (congrArg (fun here => SFinite.bind (approximant here) _) here)
        ((congrArg (run family)
          (called_apply _ _ (Safe.rename _ _ safe) translatedSafe targetEnv)).trans
            (run_unit family _))
        (called _ _)
  | @push _ _ target scope argument safe path captured rest restStep restTranslates bodyEq
      restSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      revert reads
      rw [← sound.again]
      intro reads
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      have argumentSafe : Safe (argument.rename scope.sourceMap) region :=
        Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
      obtain ⟨sourceReads, call⟩ := Fix.Induction.fixChild_call_operator fixScope
        (everywhere state context) (argument.rename scope.sourceMap) (sound.omits argument)
        argumentSafe (fun _ => everywhere_holds _)
      have restReads := translates_reads restTranslates (sound.cons result) (region.extend result)
      obtain ⟨_, bound⟩ := Fix.Induction.fixChild_bind_operator fixScope (everywhere state context)
        _ rest (by rw [omits_bind, named, Bool.false_and]) sourceReads restReads
      have here : (⟨(Safe.meaningOn (argument.rename scope.sourceMap) region argumentSafe point,
            fixScope.outer point.val), everywhere_holds _⟩ : (everywhere state context).space.Carrier) =
          ⟨(Safe.Meaning.meaning (argument.rename scope.targetMap) (Safe.rename _ _ safe) targetEnv,
            environment), everywhere_holds _⟩ :=
        Subtype.ext (Prod.ext
          ((Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename _ _ safe) argumentSafe point).trans
            (related.transfer argument safe _ _).symm)
          (related.outer_eq sound))
      have captureCast := cast_safe captured sound.captureSafe
      have frameSafe := inject_safe path captureCast
      rw [bound approximant point, call approximant point, SFinite.bind_assoc]
      refine transport (congrArg (fun here => SFinite.bind (approximant here) _) here)
        ((congrArg (run family)
          (pushed_apply _ _ _ (Safe.rename _ _ safe) frameSafe translatedSafe targetEnv _
            ((inject_apply path _ captureCast frameSafe targetEnv).trans
              (congrArg (frameValue path)
                (cast_apply captured scope.capture sound.captureSafe captureCast
                  targetEnv))))).trans
          (run_unit family _)) ?_
      refine pushed _ _ path _ _ fun value => ?_
      have restStepSafe := translates_safe restTranslates (sound.cons result).captureSafe
      obtain ⟨restoresLocals, restoresStack⟩ := sound.restores targetEnv
        (Space.Types.lookup scope.stackVar targetEnv) environment related.outerAt
      have restored : Related scope point.val
          (Space.Traversal.assemble
            (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar) (sound.restoreSafe boundVar))
            (Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv,
              Space.Types.lookup scope.stackVar targetEnv, environment))
          environment :=
        { locals := fun boundVar =>
            (related.locals boundVar).trans ((restoresLocals boundVar).symm.trans
              (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).symm)
          outerAt := fun boundVar =>
            (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).trans
              ((restoresLocals (scope.outer boundVar)).trans (related.outerAt boundVar)) }
      have simulated := restSimulates (sound.cons result) _ restReads
        (region.extendMap result (value, point)) (value, _) restStepSafe (restored.cons result value)
      have stackRestored :
          Space.Types.lookup (scope.cons result).stackVar
              (value, Space.Traversal.assemble
                (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                  (sound.restoreSafe boundVar))
                (Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv,
                  Space.Types.lookup scope.stackVar targetEnv, environment)) =
            Space.Types.lookup scope.stackVar targetEnv :=
        (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).trans restoresStack
      rw [stackRestored] at simulated
      have restoreImages := @restore_lift_safe _ _ _ _ _ _ _ _ _ sound
      have bodyMeaning :
          Safe.Meaning.meaning (bodies path) (bodiesSafe path)
              (value, (captured.symm ▸ Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv :
                (Space.Types.space (tuple path.captures)).Carrier),
                Space.Types.lookup scope.stackVar targetEnv, environment) =
            Safe.Meaning.meaning restStep restStepSafe
              (value, Space.Traversal.assemble
                (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                  (sound.restoreSafe boundVar))
                (Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv,
                  Space.Types.lookup scope.stackVar targetEnv, environment)) := by
        rw [Safe.Meaning.meaning_congr (bodiesSafe path) (bodyEq ▸ bodiesSafe path) bodyEq]
        refine (cast_body_apply captured _ (Safe.subst _ _ restoreImages restStepSafe) _ _ _ _ _).trans
          ?_
        refine Safe.Meaning.subst_at restStep restStepSafe _ restoreImages _ _ _ fun boundVar => ?_
        cases boundVar with
        | head => exact Safe.Values.var_apply .head (Safe.var _) _
        | tail boundVar =>
            exact (Safe.Meaning.weaken (scope.restore boundVar) (sound.restoreSafe boundVar) _ _ _).trans
              (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).symm
      rw [bodyMeaning]
      exact simulated
  | @pushNarrow _ _ target scope argument safe kept keep path captured rest restStep restTranslates bodyEq
      restSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      revert reads
      rw [← sound.again]
      intro reads
      let restScope := scope.narrow kept keep
      have restSound : Sound restScope fixScope := sound.narrow kept keep
      let restTargetEnv := Space.Renaming.renameEnvironment (scope.embed kept keep) targetEnv
      have restRelated : Related restScope point.val restTargetEnv environment :=
        related.narrow kept keep
      have named := fixScope.omits_call (argument.rename scope.sourceMap)
      have argumentSafe : Safe (argument.rename scope.sourceMap) region :=
        Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
      obtain ⟨sourceReads, call⟩ := Fix.Induction.fixChild_call_operator fixScope
        (everywhere state context) (argument.rename scope.sourceMap) (sound.omits argument)
        argumentSafe (fun _ => everywhere_holds _)
      have restReads := translates_reads restTranslates (restSound.cons result) (region.extend result)
      obtain ⟨_, bound⟩ := Fix.Induction.fixChild_bind_operator fixScope (everywhere state context)
        _ rest (by rw [omits_bind, named, Bool.false_and]) sourceReads restReads
      have here : (⟨(Safe.meaningOn (argument.rename scope.sourceMap) region argumentSafe point,
            fixScope.outer point.val), everywhere_holds _⟩ : (everywhere state context).space.Carrier) =
          ⟨(Safe.Meaning.meaning (argument.rename scope.targetMap) (Safe.rename _ _ safe) targetEnv,
            environment), everywhere_holds _⟩ :=
        Subtype.ext (Prod.ext
          ((Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename _ _ safe) argumentSafe point).trans
            (related.transfer argument safe _ _).symm)
          (related.outer_eq sound))
      have embedCaptureSafe :
          Safe (restScope.capture.rename (scope.embed kept keep)) Measure.Set.univ :=
        Safe.rename _ _ (narrow_captureSafe scope kept keep)
      have captureEq :
          Safe.Meaning.meaning (restScope.capture.rename (scope.embed kept keep))
              embedCaptureSafe targetEnv =
            Safe.Meaning.meaning restScope.capture restSound.captureSafe restTargetEnv := by
        refine (Safe.Meaning.rename_at restScope.capture (narrow_captureSafe scope kept keep)
          (scope.embed kept keep) embedCaptureSafe targetEnv restTargetEnv
          fun boundVar => (Space.Traversal.lookup_assemble
            (fun boundVar => Space.Types.lookup (scope.embed kept keep boundVar)) boundVar
            targetEnv).symm).trans ?_
        exact congrArg (fun f => f restTargetEnv)
          (Safe.Meaning.meaning_congr (narrow_captureSafe scope kept keep) restSound.captureSafe rfl)
      have captureCast := cast_safe captured embedCaptureSafe
      have frameSafe := inject_safe path captureCast
      rw [bound approximant point, call approximant point, SFinite.bind_assoc]
      refine transport (congrArg (fun here => SFinite.bind (approximant here) _) here)
        ((congrArg (run family)
          (pushed_apply _ _ _ (Safe.rename _ _ safe) frameSafe translatedSafe targetEnv _
            ((inject_apply path _ captureCast frameSafe targetEnv).trans
              (congrArg (frameValue path)
                ((cast_apply captured _ embedCaptureSafe captureCast targetEnv).trans
                  (congrArg (fun v => (captured.symm ▸ v : (Space.Types.space (tuple path.captures)).Carrier))
                    captureEq)))))).trans
          (run_unit family _)) ?_
      refine pushed _ _ path _ _ fun value => ?_
      have restStepSafe := translates_safe restTranslates (restSound.cons result).captureSafe
      obtain ⟨restoresLocals, restoresStack⟩ := restSound.restores restTargetEnv
        (Space.Types.lookup scope.stackVar targetEnv) environment restRelated.outerAt
      have restored : Related restScope point.val
          (Space.Traversal.assemble
            (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
              (restSound.restoreSafe boundVar))
            (Safe.Meaning.meaning restScope.capture restSound.captureSafe restTargetEnv,
              Space.Types.lookup scope.stackVar targetEnv, environment))
          environment :=
        { locals := fun boundVar =>
            (restRelated.locals boundVar).trans ((restoresLocals boundVar).symm.trans
              (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
                (restSound.restoreSafe boundVar)) _ _).symm)
          outerAt := fun boundVar =>
            (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
                (restSound.restoreSafe boundVar)) _ _).trans
              ((restoresLocals (restScope.outer boundVar)).trans (restRelated.outerAt boundVar)) }
      have simulated := restSimulates (restSound.cons result) _ restReads
        (region.extendMap result (value, point)) (value, _) restStepSafe (restored.cons result value)
      have stackRestored :
          Space.Types.lookup (restScope.cons result).stackVar
              (value, Space.Traversal.assemble
                (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
                  (restSound.restoreSafe boundVar))
                (Safe.Meaning.meaning restScope.capture restSound.captureSafe restTargetEnv,
                  Space.Types.lookup scope.stackVar targetEnv, environment)) =
            Space.Types.lookup scope.stackVar targetEnv :=
        (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
                (restSound.restoreSafe boundVar)) _ _).trans restoresStack
      rw [stackRestored] at simulated
      have restoreImages := @restore_lift_safe _ _ _ _ _ _ _ _ _ restSound
      have bodyMeaning :
          Safe.Meaning.meaning (bodies path) (bodiesSafe path)
              (value, (captured.symm ▸ Safe.Meaning.meaning restScope.capture restSound.captureSafe restTargetEnv :
                (Space.Types.space (tuple path.captures)).Carrier),
                Space.Types.lookup scope.stackVar targetEnv, environment) =
            Safe.Meaning.meaning restStep restStepSafe
              (value, Space.Traversal.assemble
                (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
                  (restSound.restoreSafe boundVar))
                (Safe.Meaning.meaning restScope.capture restSound.captureSafe restTargetEnv,
                  Space.Types.lookup scope.stackVar targetEnv, environment)) := by
        rw [Safe.Meaning.meaning_congr (bodiesSafe path) (bodyEq ▸ bodiesSafe path) bodyEq]
        refine (cast_body_apply captured _ (Safe.subst _ _ restoreImages restStepSafe) _ _ _ _ _).trans
          ?_
        refine Safe.Meaning.subst_at restStep restStepSafe _ restoreImages _ _ _ fun boundVar => ?_
        cases boundVar with
        | head => exact Safe.Values.var_apply .head (Safe.var _) _
        | tail boundVar =>
            exact (Safe.Meaning.weaken (restScope.restore boundVar) (restSound.restoreSafe boundVar) _ _ _).trans
              (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (restScope.restore boundVar)
                (restSound.restoreSafe boundVar)) _ _).symm
      rw [bodyMeaning]
      exact simulated
  | @join _ _ target scope path captured start calls startStep rest restStep startTranslates
      restTranslates bodyEq startSimulates restSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      have startReads := translates_reads startTranslates sound.over region
      have restReads := translates_reads restTranslates (sound.cons result) (region.extend result)
      obtain ⟨_, bound⟩ := Fix.Induction.fixChild_bind_operator fixScope (everywhere state context)
        start rest (by rw [omits_bind, sound.calls calls, Bool.false_and]) startReads restReads
      have captureCast := cast_safe captured sound.captureSafe
      have frameSafe := inject_safe path captureCast
      have startStepSafe := translates_safe startTranslates sound.over.captureSafe
      rw [bound approximant point, SFinite.bind_assoc]
      refine transport rfl (congrArg (run family)
        (joined_apply _ _ frameSafe _ startStepSafe translatedSafe targetEnv _
          ((inject_apply path _ captureCast frameSafe targetEnv).trans
            (congrArg (frameValue path)
              (cast_apply captured scope.capture sound.captureSafe captureCast targetEnv))))) ?_
      refine relTrans (relBind result _ _ _ fun value => ?_)
        (startSimulates sound.over region startReads point _ startStepSafe (related.over _))
      refine resumed value _ path _ _ ?_
      have restStepSafe := translates_safe restTranslates (sound.cons result).captureSafe
      obtain ⟨restoresLocals, restoresStack⟩ := sound.restores targetEnv
        (Space.Types.lookup scope.stackVar targetEnv) environment related.outerAt
      have restored : Related scope point.val
          (Space.Traversal.assemble
            (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar) (sound.restoreSafe boundVar))
            (Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv,
              Space.Types.lookup scope.stackVar targetEnv, environment))
          environment :=
        { locals := fun boundVar =>
            (related.locals boundVar).trans ((restoresLocals boundVar).symm.trans
              (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).symm)
          outerAt := fun boundVar =>
            (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).trans
              ((restoresLocals (scope.outer boundVar)).trans (related.outerAt boundVar)) }
      have simulated := restSimulates (sound.cons result) _ restReads
        (region.extendMap result (value, point)) (value, _) restStepSafe (restored.cons result value)
      have stackRestored :
          Space.Types.lookup (scope.cons result).stackVar
              (value, Space.Traversal.assemble
                (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                  (sound.restoreSafe boundVar))
                (Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv,
                  Space.Types.lookup scope.stackVar targetEnv, environment)) =
            Space.Types.lookup scope.stackVar targetEnv :=
        (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).trans restoresStack
      rw [stackRestored] at simulated
      have restoreImages := @restore_lift_safe _ _ _ _ _ _ _ _ _ sound
      have bodyMeaning :
          Safe.Meaning.meaning (bodies path) (bodiesSafe path)
              (value, (captured.symm ▸ Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv :
                (Space.Types.space (tuple path.captures)).Carrier),
                Space.Types.lookup scope.stackVar targetEnv, environment) =
            Safe.Meaning.meaning restStep restStepSafe
              (value, Space.Traversal.assemble
                (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                  (sound.restoreSafe boundVar))
                (Safe.Meaning.meaning scope.capture sound.captureSafe targetEnv,
                  Space.Types.lookup scope.stackVar targetEnv, environment)) := by
        rw [Safe.Meaning.meaning_congr (bodiesSafe path) (bodyEq ▸ bodiesSafe path) bodyEq]
        refine (cast_body_apply captured _ (Safe.subst _ _ restoreImages restStepSafe) _ _ _ _ _).trans
          ?_
        refine Safe.Meaning.subst_at restStep restStepSafe _ restoreImages _ _ _ fun boundVar => ?_
        cases boundVar with
        | head => exact Safe.Values.var_apply .head (Safe.var _) _
        | tail boundVar =>
            exact (Safe.Meaning.weaken (scope.restore boundVar) (sound.restoreSafe boundVar) _ _ _).trans
              (Space.Traversal.lookup_assemble
              (fun boundVar => Safe.Meaning.meaning (scope.restore boundVar)
                (sound.restoreSafe boundVar)) _ _).symm
      rw [bodyMeaning]
      exact simulated
  | @bindProb _ _ _ scope first code safe rest restStep restTranslates restSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      by_cases omitted : fixScope.omits (Phrase.bind (code.rename scope.sourceMap) rest) = true
      · rw [free_run (.bindProb code safe restTranslates) sound omitted region reads point targetEnv
          translatedSafe related approximant family]
        exact relRefl _
      · have codeSafe : Safe (code.rename scope.sourceMap) region :=
          Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
        obtain ⟨sourceReads, own⟩ := Fix.Induction.fixChild_own_operator fixScope
          (everywhere state context) _ (sound.omits code) codeSafe
        have restReads := translates_reads restTranslates (sound.cons first) (region.extend first)
        obtain ⟨_, bound⟩ := Fix.Induction.fixChild_bind_operator fixScope
          (everywhere state context) _ rest (Bool.eq_false_iff.2 omitted) sourceReads restReads
        have restStepSafe := translates_safe restTranslates (sound.cons first).captureSafe
        have translatedEq : Safe.Meaning.meaning (Phrase.bind (code.rename scope.targetMap) restStep)
            translatedSafe targetEnv = _ :=
          Safe.Meaning.bind_embed_everywhere _ _ translatedSafe (Safe.rename _ _ safe) restStepSafe
            targetEnv
        rw [bound approximant point, own approximant point, SFinite.bind_assoc, translatedEq, run,
          SFinite.bind_assoc, related.transfer code safe (Safe.rename _ _ safe) (Safe.rename _ _ safe),
          Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename _ _ safe) codeSafe point]
        exact relBind first _ _ _ fun value =>
          restSimulates (sound.cons first) _ restReads (region.extendMap first (value, point))
            (value, targetEnv) restStepSafe (related.cons first value)
  | @bindSfin _ _ _ scope first code safe rest restStep restTranslates restSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      by_cases omitted : fixScope.omits (Phrase.bind (code.rename scope.sourceMap) rest) = true
      · rw [free_run (.bindSfin code safe restTranslates) sound omitted region reads point targetEnv
          translatedSafe related approximant family]
        exact relRefl _
      · have codeSafe : Safe (code.rename scope.sourceMap) region :=
          Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
        obtain ⟨sourceReads, own⟩ := Fix.Induction.fixChild_own_operator fixScope
          (everywhere state context) _ (sound.omits code) codeSafe
        have restReads := translates_reads restTranslates (sound.cons first) (region.extend first)
        obtain ⟨_, bound⟩ := Fix.Induction.fixChild_bind_operator fixScope
          (everywhere state context) _ rest (Bool.eq_false_iff.2 omitted) sourceReads restReads
        have restStepSafe := translates_safe restTranslates (sound.cons first).captureSafe
        have translatedEq : Safe.Meaning.meaning (Phrase.bind (code.rename scope.targetMap) restStep)
            translatedSafe targetEnv = _ :=
          Safe.Meaning.bind_embed_everywhere _ _ translatedSafe (Safe.rename _ _ safe) restStepSafe
            targetEnv
        rw [bound approximant point, own approximant point, SFinite.bind_assoc, translatedEq, run,
          SFinite.bind_assoc, related.transfer code safe (Safe.rename _ _ safe) (Safe.rename _ _ safe),
          Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename _ _ safe) codeSafe point]
        exact relBind first _ _ _ fun value =>
          restSimulates (sound.cons first) _ restReads (region.extendMap first (value, point))
            (value, targetEnv) restStepSafe (related.cons first value)
  | @narrow _ _ _ scope kept keep _ step stepTranslates stepSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      have stepSafe := translates_safe stepTranslates (narrow_captureSafe scope kept keep)
      have simulated := stepSimulates (sound.narrow kept keep) region reads point _ stepSafe
        (related.narrow kept keep)
      rw [narrow_stack] at simulated
      rw [embed_apply kept keep step stepSafe translatedSafe]
      exact simulated
  | @cases _ _ _ scope left right scrutinee safe first second firstStep secondStep firstTranslates
      secondTranslates firstSimulates secondSimulates =>
      intro fixScope sound region reads point targetEnv translatedSafe related
      by_cases omitted :
          fixScope.omits (Phrase.sumCases (scrutinee.rename scope.sourceMap) first second) = true
      · rw [free_run (.cases scrutinee safe firstTranslates secondTranslates) sound omitted region
          reads point targetEnv translatedSafe related approximant family]
        exact relRefl _
      · have scrutineeSafe : Safe (scrutinee.rename scope.sourceMap) region :=
          Safe.safe_restrict _ (fun _ _ => trivial) (Safe.rename _ _ safe)
        obtain ⟨_, split⟩ := Fix.Induction.fixChild_cases_operator fixScope
          (everywhere state context) _ first second (Bool.eq_false_iff.2 omitted)
          (sound.omits scrutinee) scrutineeSafe
          (translates_reads firstTranslates (sound.cons left) _)
          (translates_reads secondTranslates (sound.cons right) _)
        have firstStepSafe := translates_safe firstTranslates (sound.cons left).captureSafe
        have secondStepSafe := translates_safe secondTranslates (sound.cons right).captureSafe
        have transfer :=
          related.transfer scrutinee safe (Safe.rename _ _ safe) (Safe.rename _ _ safe)
        have here := Safe.Meaning.meaningOn_eq_meaning _ (Safe.rename _ _ safe) scrutineeSafe point
        cases selected : Safe.Meaning.meaning (scrutinee.rename scope.sourceMap)
            (Safe.rename _ _ safe) point.val with
        | inl value =>
            rw [(split approximant point).1 value (here.trans selected),
              sumCases_at_inl _ _ _ translatedSafe (Safe.rename _ _ safe) firstStepSafe
                secondStepSafe targetEnv value (transfer.trans selected)]
            exact firstSimulates (sound.cons left) _ _ _ (value, targetEnv) firstStepSafe
              (related.cons left value)
        | inr value =>
            rw [(split approximant point).2 value (here.trans selected),
              sumCases_at_inr _ _ _ translatedSafe (Safe.rename _ _ safe) firstStepSafe
                secondStepSafe targetEnv value (transfer.trans selected)]
            exact secondSimulates (sound.cons right) _ _ _ (value, targetEnv) secondStepSafe
              (related.cons right value)

end Simulation

/-! ### The law -/

section Law

variable {state result : Ty} {layout : Layout} {context : Ctx}
  {body : Code (state :: again state result :: context) .sfin result}
  {entry : Code (state :: stack layout :: context) .sfin (outcome state result layout)}
  {bodies : Bodies state result layout context}
  (translates : Translates bodies Scope.root body entry)
  (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ)

include translates in
/-- A translated body reads on every state at every environment. -/
theorem body_reads : Fix.Law.FixReads body (everywhere state context) :=
  translates_reads translates root_sound _

include translates in
theorem entry_safe : Safe entry Measure.Set.univ :=
  translates_safe translates root_sound.captureSafe

/-- The loop's step at an environment, as Probability's state-loop step. -/
noncomputable def stepFamily (stepSafe : Safe (step entry bodies) Measure.Set.univ)
    (environment : (Space.Types.environment context).Carrier) :
    SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.sum (Space.Types.space (machine state result layout)) (Space.Types.space result)) :=
  Hom.comp
    (Hom.comp (Space.Monad.Laws.embed .sfin (Space.Types.space (outcome state result layout)))
      (Safe.Meaning.meaning (step entry bodies) stepSafe))
    (Space.pair (Hom.identity _) (Hom.constant _ (Space.Types.environment context) environment))

variable (stepSafe : Safe (step entry bodies) Measure.Set.univ)
  (environment : (Space.Types.environment context).Carrier)

include translates bodiesSafe in
theorem operator_call
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (current : (Space.Types.space state).Carrier)
    (stackValue : (Space.Types.space (stack layout)).Carrier) :
    (SFinite.stateLoop (stepFamily stepSafe environment)).operator family (Sum.inl current, stackValue) =
      run family (Safe.Meaning.meaning entry (entry_safe translates) (current, stackValue, environment)) :=
  congrArg (run family)
    (step_call entry bodies (entry_safe translates) bodiesSafe current stackValue environment stepSafe)

include translates bodiesSafe in
theorem operator_answer
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (value : (Space.Types.space result).Carrier) :
    (SFinite.stateLoop (stepFamily stepSafe environment)).operator family
        (Sum.inr value, FirstOrder.List.encode []) =
      SFinite.unit _ value :=
  (congrArg (run family)
    (step_answer entry bodies (entry_safe translates) bodiesSafe value environment stepSafe)).trans
    (run_unit family _)

include translates in
theorem operator_resume
    (family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result))
    (value : (Space.Types.space result).Carrier) (path : Layout.Path layout)
    (captured : (Space.Types.space (tuple path.captures)).Carrier)
    (stackValue : (Space.Types.space (stack layout)).Carrier) :
    (SFinite.stateLoop (stepFamily stepSafe environment)).operator family
        (Sum.inr value,
          FirstOrder.List.encode (frameValue path captured :: FirstOrder.List.decode stackValue)) =
      run family (Safe.Meaning.meaning (bodies path) (bodiesSafe path)
        (value, captured, stackValue, environment)) := by
  refine congrArg (run family) ((step_resume entry bodies (entry_safe translates) bodiesSafe value
    path captured (FirstOrder.List.decode stackValue) environment stepSafe).trans ?_)
  rw [FirstOrder.List.encode_decode]

theorem least_step
    (machineValue : (Space.Types.space (machine state result layout)).Carrier) :
    SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment)) machineValue =
      (SFinite.stateLoop (stepFamily stepSafe environment)).operator
        (SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment))) machineValue :=
  (congrArg (fun family : SFinite.FamilyHom _ _ => family machineValue)
    (SFinite.least_unfold (SFinite.stateLoop (stepFamily stepSafe environment)))).symm

theorem lawLe_zero {X : QuasiBorel.Space Space.Types.randomSource}
    (law : (SFinite.object X).Carrier) : LawLe (SFinite.zero X) law :=
  fun set measurable => SFinite.zeroFamily_below
    (Hom.constant (SFinite.object X) (SFinite.object X) law) law set measurable

theorem unroll_le_least {X Y : QuasiBorel.Space Space.Types.randomSource}
    (F : SFinite.PositiveMap X Y X Y) (count : Nat) (point : X.Carrier) :
    LawLe (SFinite.unroll F count point) (SFinite.least F point) := fun set measurable => by
  rw [SFinite.least_apply F point measurable]
  exact Real.ENNReal.le_iSup (fun count => (SFinite.unroll F count point).val set) count

theorem least_le_of {X Y : QuasiBorel.Space Space.Types.randomSource}
    (F : SFinite.PositiveMap X Y X Y) (point : X.Carrier) (law : (SFinite.object Y).Carrier)
    (bounded : ∀ count, LawLe (SFinite.unroll F count point) law) :
    LawLe (SFinite.least F point) law := fun set measurable => by
  rw [SFinite.least_apply F point measurable]
  exact Real.ENNReal.iSup_le fun count => bounded count set measurable

include translates bodiesSafe in
/-- From below: every unfolding of the body's operator, bound into the loop's
least law at the returned result, lies below the loop's least law at the call. -/
theorem unroll_below : ∀ (count : Nat) current stackValue,
    LawLe (SFinite.bind
        (SFinite.unroll (Fix.Law.fixOperator body (everywhere state context) (body_reads translates))
          count (⟨(current, environment), everywhere_holds _⟩ : (everywhere state context).space.Carrier))
        (returned (SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment))) stackValue))
      (SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment)) (Sum.inl current, stackValue))
  | 0, _, _ => (LawLe.of_eq (SFinite.zero_bind _)).trans (lawLe_zero _)
  | count + 1, current, stackValue => by
      have simulated := simulate (fun first second => LawLe first second) LawLe.refl
        (fun _ law _ _ kernels => bind_le_bind (LawLe.refl law) kernels) bodiesSafe
        (SFinite.unroll (Fix.Law.fixOperator body (everywhere state context) (body_reads translates))
          count)
        (SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment))) environment
        (unroll_below count) (fun lower upper => lower.trans upper)
        (fun value stackValue path captured rest kernel =>
          kernel.trans (LawLe.of_eq
            ((operator_resume translates bodiesSafe stepSafe environment _ value path captured
              stackValue).symm.trans
              (least_step stepSafe environment _).symm)))
        translates root_sound _ (body_reads translates)
        ((everywhere state context).entry ⟨(current, environment), everywhere_holds _⟩)
        (current, stackValue, environment) (entry_safe translates)
        { locals := by
            intro _ boundVar
            cases boundVar <;> rfl
          outerAt := fun _ => rfl }
      exact simulated.trans (LawLe.of_eq
        ((operator_call translates bodiesSafe stepSafe environment _ current stackValue).symm.trans
          (least_step stepSafe environment _).symm))

include translates bodiesSafe in
/-- From above: every unfolding of the loop lies below the body's least law bound
into that unfolding at the returned result. -/
theorem unroll_above : ∀ (count : Nat) current stackValue,
    LawLe (SFinite.unroll (SFinite.stateLoop (stepFamily stepSafe environment)) count
        (Sum.inl current, stackValue))
      (SFinite.bind
        (SFinite.least (Fix.Law.fixOperator body (everywhere state context) (body_reads translates))
          (⟨(current, environment), everywhere_holds _⟩ : (everywhere state context).space.Carrier))
        (returned (SFinite.unroll (SFinite.stateLoop (stepFamily stepSafe environment)) count)
          stackValue))
  | 0, _, _ => lawLe_zero _
  | count + 1, current, stackValue => by
      have simulated := simulate (fun first second => LawLe second first) LawLe.refl
        (fun _ law _ _ kernels => bind_le_bind (LawLe.refl law) kernels) bodiesSafe
        (SFinite.least (Fix.Law.fixOperator body (everywhere state context) (body_reads translates)))
        (SFinite.unroll (SFinite.stateLoop (stepFamily stepSafe environment)) count) environment
        (unroll_above count) (fun lower upper => upper.trans lower)
        (fun value stackValue path captured rest kernel =>
          LawLe.trans (SFinite.unroll_mono _ count _) ((LawLe.of_eq
            ((operator_resume translates bodiesSafe stepSafe environment _ value path captured
              stackValue))).trans kernel))
        translates root_sound _ (body_reads translates)
        ((everywhere state context).entry ⟨(current, environment), everywhere_holds _⟩)
        (current, stackValue, environment) (entry_safe translates)
        { locals := by
            intro _ boundVar
            cases boundVar <;> rfl
          outerAt := fun _ => rfl }
      have unfolded := congrArg
        (fun family : SFinite.FamilyHom _ _ =>
          family (⟨(current, environment), everywhere_holds _⟩ :
            (everywhere state context).space.Carrier))
        (SFinite.least_unfold
          (Fix.Law.fixOperator body (everywhere state context) (body_reads translates)))
      refine (LawLe.of_eq (operator_call translates bodiesSafe stepSafe environment _ current
        stackValue)).trans (simulated.trans ?_)
      refine LawLe.trans (LawLe.of_eq (congrArg (fun law => SFinite.bind law _) unfolded)) ?_
      exact bind_le_bind (LawLe.refl _) fun value => SFinite.unroll_mono _ count _

include translates bodiesSafe in
/-- The body's least law at a state is the loop's least law at a call there on
the empty stack. -/
theorem least_eq (current : (Space.Types.space state).Carrier) :
    SFinite.least (Fix.Law.fixOperator body (everywhere state context) (body_reads translates))
        (⟨(current, environment), everywhere_holds _⟩ : (everywhere state context).space.Carrier) =
      SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment))
        (Sum.inl current, FirstOrder.List.encode []) := by
  have answered : ∀ family : SFinite.FamilyHom (Space.Types.space (machine state result layout))
      (Space.Types.space result),
      (∀ value, family (Sum.inr value, FirstOrder.List.encode []) = SFinite.unit _ value) →
      ∀ law : (SFinite.object (Space.Types.space result)).Carrier,
        SFinite.bind law (returned family (FirstOrder.List.encode [])) = law :=
    fun family answers law => (SFinite.bind_congr rfl answers).trans (SFinite.bind_unit law)
  have loopAnswers : ∀ value,
      SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment))
          (Sum.inr value, FirstOrder.List.encode []) = SFinite.unit _ value :=
    fun value => (least_step stepSafe environment _).trans
      (operator_answer translates bodiesSafe stepSafe environment _ value)
  refine LawLe.antisymm ?_ ?_
  · exact least_le_of
      (Fix.Law.fixOperator body (everywhere state context) (body_reads translates)) _ _
      fun count => (LawLe.of_eq (answered _ loopAnswers _).symm).trans
        (unroll_below translates bodiesSafe stepSafe environment count current
          (FirstOrder.List.encode []))
  · exact least_le_of (SFinite.stateLoop (stepFamily stepSafe environment))
      (Sum.inl current, FirstOrder.List.encode []) _ fun count =>
      (unroll_above translates bodiesSafe stepSafe environment count current
        (FirstOrder.List.encode [])).trans
        ((bind_le_bind (LawLe.refl _)
          (lower := returned (SFinite.unroll (SFinite.stateLoop (stepFamily stepSafe environment))
            count) (FirstOrder.List.encode []))
          (upper := returned (SFinite.least (SFinite.stateLoop (stepFamily stepSafe environment)))
            (FirstOrder.List.encode []))
          fun _ => unroll_le_least _ count _).trans
          (LawLe.of_eq (answered _ loopAnswers _)))

end Law

/-! ### Meanings -/

section Meaning

variable {state result : Ty} {layout : Layout} {context : Ctx}
  {body : Code (state :: again state result :: context) .sfin result}
  {entry : Code (state :: stack layout :: context) .sfin (outcome state result layout)}
  {bodies : Bodies state result layout context}
  (translates : Translates bodies Scope.root body entry)
  (bodiesSafe : ∀ path, Safe (bodies path) Measure.Set.univ) (init : Val context state)

include translates in
/-- A translated `fix` is safe wherever its initial state is. -/
theorem fix_safe (initSafe : Safe init Measure.Set.univ) :
    Safe (Phrase.fix init body) Measure.Set.univ :=
  Fix.Law.fix_safe initSafe (everywhere state context)
    (Safe.Invariant.anyState_measurableOver Measure.Set.univ) (fun _ => everywhere_holds _)
    (body_reads translates)

theorem startOn_apply {region : Safe.Region context} (initSafe : Safe init region)
    (safe : Safe (.pair (.inl (right := result) init) (.listNil (element := frame layout))) region)
    (point : region.space.Carrier) :
    Safe.meaningOn (.pair (.inl (right := result) init) (.listNil (element := frame layout))) region safe point =
      (Sum.inl (Safe.meaningOn init region initSafe point), FirstOrder.List.encode []) :=
  (Safe.pairOn_apply _ _ safe (Safe.inl initSafe) Safe.listNil point).trans
    (Prod.ext (Safe.inlOn_apply _ (Safe.inl initSafe) initSafe point)
      (Safe.List.listNilOn_apply Safe.listNil point))

include translates bodiesSafe in
theorem stateFix_safe_on {region : Safe.Region context} (initSafe : Safe init region) :
    Safe (Code.stateFix (.pair (.inl init) .listNil) (step entry bodies)) region :=
  have stepOn : Safe (step entry bodies) (Safe.Invariant.anyState (machine state result layout) region) :=
    Safe.safe_restrict _ (fun _ _ => trivial) (step_safe entry bodies (entry_safe translates) bodiesSafe)
  Fix.StateLoop.stateFix_safe _ _ (Safe.pair (Safe.inl initSafe) Safe.listNil)
    (Safe.Invariant.anyState _ region) Safe.Invariant.anyState_measurable
    (fun point => point.property) stepOn (Safe.Invariant.anyState_stays stepOn)

theorem start_apply (initSafe : Safe init Measure.Set.univ)
    (safe : Safe (Phrase.pair (Phrase.inl (right := result) init)
      (Phrase.listNil (element := frame layout))) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.pair (Phrase.inl (right := result) init)
        (Phrase.listNil (element := frame layout))) safe input =
      ((Sum.inl (Safe.Meaning.meaning init initSafe input), FirstOrder.List.encode []) :
        (Space.Types.space (machine state result layout)).Carrier) := by
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact startOn_apply init initSafe safe ⟨input, trivial⟩

include translates bodiesSafe in
/-- The loop over a translated body's step is safe wherever its initial state
is. -/
theorem stateFix_safe (initSafe : Safe init Measure.Set.univ) :
    Safe (Code.stateFix (.pair (.inl init) .listNil) (step entry bodies)) Measure.Set.univ :=
  stateFix_safe_on translates bodiesSafe init initSafe

include translates bodiesSafe in
theorem fix_eq_loop_on {region : Safe.Region context}
    (fixSafe : Safe (.fix init body) region)
    (loopSafe : Safe (Code.stateFix (.pair (.inl init) .listNil) (step entry bodies)) region)
    (point : region.space.Carrier) :
    Safe.meaningOn (.fix init body) region fixSafe point =
      Safe.meaningOn (Code.stateFix (.pair (.inl init) .listNil) (step entry bodies)) region loopSafe point := by
  have stepSafe := step_safe entry bodies (entry_safe translates) bodiesSafe
  have initSafe := Safe.fix_init fixSafe
  have startSafe := Safe.pair (Safe.inl (right := result) initSafe) (Safe.listNil (element := frame layout))
  refine (Fix.Law.fix_get fixSafe (everywhere state context) initSafe
    (fun _ => everywhere_holds _) (body_reads translates) point).trans ?_
  refine Eq.trans ?_ (Fix.StateLoop.stateFix_get_of_safe _ _ loopSafe startSafe stepSafe point).symm
  refine (least_eq translates bodiesSafe stepSafe point.val _).trans ?_
  apply congrArg (SFinite.least (SFinite.stateLoop (stepFamily stepSafe point.val)))
  exact (congrArg (fun current => (Sum.inl current, FirstOrder.List.encode []))
    (congrArg (fun meaning => meaning point) (Safe.meaningOn_eq_get init region initSafe)).symm).trans
      (startOn_apply init initSafe startSafe point).symm

include translates bodiesSafe in
theorem loop_safe_on {region : Safe.Region context}
    (safe : Safe (Code.promote (.fix init body)) region) : Safe (loop init entry bodies) region := by
  have sourceFix := Safe.promote_body safe
  have targetFix := stateFix_safe_on translates bodiesSafe init (Safe.fix_init sourceFix)
  exact Safe.promoteOn targetFix
    (fun point => (fix_eq_loop_on translates bodiesSafe init sourceFix targetFix point) ▸
      Safe.promote_probability safe point)

include translates bodiesSafe in
theorem promote_eq_loop_on {region : Safe.Region context}
    (safe : Safe (Code.promote (.fix init body)) region)
    (loopSafe : Safe (loop init entry bodies) region) (point : region.space.Carrier) :
    SFinite.ofProbability (Safe.meaningOn (Code.promote (.fix init body)) region safe point) =
      SFinite.ofProbability (Safe.meaningOn (loop init entry bodies) region loopSafe point) :=
  (Safe.promoteOn_apply _ safe (Safe.promote_body safe) point).trans
    ((fix_eq_loop_on translates bodiesSafe init (Safe.promote_body safe)
      (Safe.promote_body loopSafe) point).trans
      (Safe.promoteOn_apply _ loopSafe (Safe.promote_body loopSafe) point).symm)

include translates bodiesSafe in
/-- Suppose we translate the body of a `fix` into a step on an explicit stack.
In every environment, the `fix` has the same law as the state loop that starts
with a call at the initial state on an empty stack. -/
theorem fix_eq_loop (fixSafe : Safe (Phrase.fix init body) Measure.Set.univ)
    (loopSafe : Safe (Code.stateFix (.pair (.inl init) .listNil) (step entry bodies))
      Measure.Set.univ)
    (environment : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Phrase.fix init body) fixSafe environment =
      Safe.Meaning.meaning (Code.stateFix (.pair (.inl init) .listNil) (step entry bodies)) loopSafe
        environment := by
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact fix_eq_loop_on translates bodiesSafe init fixSafe loopSafe ⟨environment, trivial⟩

include translates bodiesSafe in
/-- A promoted translated `fix` makes its loop safe. -/
theorem loop_safe (safe : Safe (Code.promote (Phrase.fix init body)) Measure.Set.univ) :
    Safe (loop init entry bodies) Measure.Set.univ :=
  loop_safe_on translates bodiesSafe init safe

include translates bodiesSafe in
/-- A promoted translated `fix` and its loop have one law at every
environment. -/
theorem promote_eq_loop (safe : Safe (Code.promote (Phrase.fix init body)) Measure.Set.univ)
    (loopSafe : Safe (loop init entry bodies) Measure.Set.univ)
    (environment : (Space.Types.environment context).Carrier) :
    SFinite.ofProbability (Safe.Meaning.meaning (loop init entry bodies) loopSafe environment) =
      SFinite.ofProbability
        (Safe.Meaning.meaning (Code.promote (Phrase.fix init body)) safe environment) := by
  rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
  exact (promote_eq_loop_on translates bodiesSafe init safe loopSafe ⟨environment, trivial⟩).symm

end Meaning

end RePPL.Ch.Cps.Law
