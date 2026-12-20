module

public import RePPL.Ch.Meaning.Memo.Translate.Execution
public import RePPL.Ch.Meaning.Memo.Translate.Coercion

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Execution

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

variable {carried : Carried}

noncomputable def callTarget {argument answer : Ty} : (effect : Effect) →
    (Space.Types.space (Evaluation.Arrow carried.store effect argument answer)).Carrier →
    (Space.Types.space argument).Carrier → ValueTarget carried.store effect answer
  | .pure, function, value =>
      (show Hom (Space.Types.space argument) (Space.Types.space answer) from function) value
  | .reads, function, value =>
      Hom.comp (show Hom (Space.Types.space (.product argument carried.store))
        (Space.Monad.laws .prob (Space.Types.space (.product answer carried.store))) from function)
        (Space.pairLeft _ _ value)

theorem values_call
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {argument answer : Ty} (effect : Effect) (given : Latent Effect argument) (returned : Latent Effect answer)
    (function : Hom (Sound.TableSpace carried) (Space.Types.space (.arrow argument answer)))
    (function' : (Space.Types.space (Evaluation.Arrow carried.store effect
      (Latent.passing carried.store given) (Latent.passing carried.store returned))).Carrier)
    (value : Hom (Sound.TableSpace carried) (Space.Types.space argument))
    (value' : (Space.Types.space (Latent.passing carried.store given)).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier)
    (functionRelated : V carried actualM world (effect, given, returned)
      (Evaluation.passing_arrow effect given returned rfl rfl) function function' store)
    (valueRelated : Values carried actualM world argument given value value' store) :
    ValueSquare actualM world effect returned rfl (Values.applyFamily function value)
      (callTarget effect function' value') store := by
  cases effect with
  | pure =>
      change Values carried actualM world answer returned _ _ store
      apply (Coercion.values_pureArrow_iff actualM world given returned function function' store).mp functionRelated
        store (world.refl store) value value' valueRelated
  | reads =>
      have unstable : Latent.stable (ty := .arrow argument answer) (.reads, given, returned) ≠ true := by
        simp [Latent.stable]
      have applies := functionRelated
      change Values carried actualM world (.arrow argument answer) (.reads, given, returned) function function' store at applies
      simp only [Values, Values.stableOr, dite_eq_right unstable] at applies
      intro Observed continuation continuation' related
      exact applies store (world.refl store) value value' valueRelated continuation continuation' related

theorem call_at {context : Ctx} {argument answer : Ty} (effect : Effect)
    (function : Val context (Evaluation.Arrow carried.store effect argument answer))
    (value : Val context argument) (functionSafe : Safe function Measure.Set.univ)
    (argumentSafe : Safe value Measure.Set.univ)
    (safe : valueSafe effect (Evaluation.call effect function value))
    (input : (Space.Types.environment context).Carrier) :
    valueAt effect (Evaluation.call effect function value) safe input =
      callTarget effect (Safe.Meaning.meaning function functionSafe input)
        (Safe.Meaning.meaning value argumentSafe input) := by
  cases effect with
  | pure => exact Safe.Values.app_apply function value safe functionSafe argumentSafe input
  | reads =>
      have weakFunction : Safe (function.weaken carried.store) Measure.Set.univ := Safe.rename _ _ functionSafe
      have weakValue : Safe (value.weaken carried.store) Measure.Set.univ := Safe.rename _ _ argumentSafe
      have packed : Safe (.pair (value.weaken carried.store) (.var .head)) Measure.Set.univ :=
        Safe.pair weakValue (Safe.var _)
      have applied : Safe (.app (function.weaken carried.store)
          (.pair (value.weaken carried.store) (.var .head))) Measure.Set.univ := Safe.app weakFunction packed
      refine Hom.ext fun store => ?_
      change Safe.Meaning.meaning (.force (.app (function.weaken carried.store)
        (.pair (value.weaken carried.store) (.var .head)))) safe (store, input) = _
      rw [Safe.Values.force_apply _ safe applied, Safe.Values.app_apply _ _ applied weakFunction packed,
        Safe.Meaning.weaken function functionSafe weakFunction,
        Safe.Rules.pair_apply _ _ packed weakValue (Safe.var _), Safe.Meaning.weaken value argumentSafe weakValue,
        Safe.Values.var_apply]
      rfl

theorem argumentStore_safe {context : Ctx} {bound : Ty} :
    ∀ {ty : Ty} (boundVar : Var (carried.store :: bound :: context) ty),
      Safe (Evaluation.argumentStore boundVar) Measure.Set.univ
  | _, .head => Safe.projectSecond (Safe.var _)
  | _, .tail .head => Safe.projectFirst (Safe.var _)
  | _, .tail (.tail _) => Safe.var _

theorem argumentStore_at {context : Ctx} {bound : Ty}
    (value : (Space.Types.space bound).Carrier) (store : (Sound.StoreSpace carried.store).Carrier)
    (input : (Space.Types.environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (carried.store :: bound :: context) ty),
      Safe.Meaning.meaning (Evaluation.argumentStore boundVar) (argumentStore_safe boundVar)
        ((value, store), input) = Space.Types.lookup boundVar (store, (value, input))
  | _, .head => by
      refine (Safe.Rules.projectSecond_apply (.var .head) (Safe.projectSecond (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail .head => by
      refine (Safe.Rules.projectFirst_apply (.var .head) (Safe.projectFirst (Safe.var _))
        (Safe.var _) _).trans ?_
      rw [Safe.Values.var_apply]
      rfl
  | _, .tail (.tail boundVar) => Safe.Values.var_apply (.tail boundVar) _ _

theorem lambda_safe {context : Ctx} {argument answer : Ty} (effect : Effect)
    (body : Evaluation carried.store effect (argument :: context) answer) (safe : valueSafe effect body) :
    Safe (Evaluation.lambda effect body) Measure.Set.univ := by
  cases effect with
  | pure => exact Safe.lam safe
  | reads => exact Safe.lam (Safe.thunk (Safe.subst body _ argumentStore_safe safe))

theorem lambda_pure_at {context : Ctx} {argument answer : Ty}
    (body : Val (argument :: context) answer) (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (Evaluation.lambda (store := carried.store) .pure body) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (value : (Space.Types.space argument).Carrier) :
    (show Hom (Space.Types.space argument) (Space.Types.space answer) from
      Safe.Meaning.meaning (Evaluation.lambda (store := carried.store) .pure body) safe input) value =
      Safe.Meaning.meaning body bodySafe (value, input) :=
  Safe.Values.lam_apply body safe bodySafe input value

theorem lambda_reads_at {context : Ctx} {argument answer : Ty}
    (body : Code (carried.store :: argument :: context) .prob (.product answer carried.store))
    (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (Evaluation.lambda .reads body) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (value : (Space.Types.space argument).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) :
    (show Hom (Space.Types.space (.product argument carried.store))
      (Space.Monad.laws .prob (Space.Types.space (.product answer carried.store))) from
      Safe.Meaning.meaning (Evaluation.lambda .reads body) safe input) (value, store) =
      Safe.Meaning.meaning body bodySafe (store, (value, input)) := by
  have substituted : Safe (body.subst Evaluation.argumentStore) Measure.Set.univ :=
    Safe.subst body _ argumentStore_safe bodySafe
  have suspended : Safe (.thunk (body.subst Evaluation.argumentStore)) Measure.Set.univ := Safe.thunk substituted
  refine (Safe.Values.lam_apply _ safe suspended input (value, store)).trans ?_
  refine (Safe.Values.thunk_apply _ suspended substituted ((value, store), input)).trans ?_
  exact Safe.Meaning.subst_at body bodySafe Evaluation.argumentStore argumentStore_safe substituted
    ((value, store), input) (store, (value, input)) (argumentStore_at value store input)

theorem thunk_pure_at {context : Ctx} {answer : Ty} {grade : Grade}
    (body : Code context grade answer) (bodySafe : Safe body Measure.Set.univ)
    (safe : Safe (Evaluation.thunk (store := carried.store) .pure body) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning (Evaluation.thunk (store := carried.store) .pure body) safe input =
      Safe.Meaning.meaning body bodySafe input :=
  Safe.Values.thunk_apply body safe bodySafe input

theorem thunk_reads_at {context : Ctx} {answer : Ty} {grade : Grade}
    (body : Code (carried.store :: context) grade (.product answer carried.store))
    (bodySafe : Safe body Measure.Set.univ) (safe : Safe (Evaluation.thunk .reads body) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) (store : (Sound.StoreSpace carried.store).Carrier) :
    (show Hom (Sound.StoreSpace carried.store) (Space.Monad.laws grade (Space.Types.space (.product answer carried.store)))
      from Safe.Meaning.meaning (Evaluation.thunk .reads body) safe input) store =
      Safe.Meaning.meaning body bodySafe (store, input) := by
  have suspended : Safe (.thunk body) Measure.Set.univ := Safe.thunk bodySafe
  exact (Safe.Values.lam_apply _ safe suspended input store).trans
    (Safe.Values.thunk_apply body suspended bodySafe (store, input))

theorem force_pure_at {context : Ctx} {answer : Ty} {grade : Grade}
    (value : Val context (.thunk grade answer)) (valueSafe : Safe value Measure.Set.univ)
    (safe : Safe (Evaluation.forceAt (store := carried.store) .pure value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeAt .pure (Evaluation.forceAt (store := carried.store) .pure value) safe input =
      Safe.Meaning.meaning value valueSafe input := Safe.Values.force_apply value safe valueSafe input

theorem force_reads_at {context : Ctx} {answer : Ty} {grade : Grade}
    (value : Val context (Evaluation.Thunk carried.store .reads grade answer)) (valueSafe : Safe value Measure.Set.univ)
    (safe : Safe (Evaluation.forceAt .reads value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeAt .reads (Evaluation.forceAt .reads value) safe input =
      (show Hom (Sound.StoreSpace carried.store) (Space.Monad.laws grade (Space.Types.space (.product answer carried.store)))
        from Safe.Meaning.meaning value valueSafe input) := by
  have weakened : Safe (value.weaken carried.store) Measure.Set.univ := Safe.rename _ _ valueSafe
  have applied : Safe (.app (value.weaken carried.store) (.var .head)) Measure.Set.univ :=
    Safe.app weakened (Safe.var _)
  refine Hom.ext fun store => ?_
  change Safe.Meaning.meaning (.force (.app (value.weaken carried.store) (.var .head))) safe (store, input) = _
  rw [Safe.Values.force_apply _ safe applied, Safe.Values.app_apply _ _ applied weakened (Safe.var _),
    Safe.Meaning.weaken value valueSafe weakened, Safe.Values.var_apply]
  rfl

end RePPL.Ch.Meaning.Memo.Translate.Execution
