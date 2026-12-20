module

public import RePPL.Ch.Meaning.Memo.Translate.Typed
public import RePPL.Ch.Meaning.Memo.Translate.Functions
public import RePPL.Ch.Meaning.Memo.Translate.BindFamily
public import RePPL.Ch.Meaning.Memo.Translate.FoldValues

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate.Typed

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

variable {carried : Carried} {base : Ctx}

/-- What a translation's table means at each outer environment: the table law
given a store, the order in which stores grow, and the outer environments the
simulation covers. -/
structure Model (carried : Carried) (base : Ctx) where
  realize : (Space.Types.environment base).Carrier →
    Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried))
  world : (Space.Types.environment base).Carrier → Simulate.World (Sound.StoreSpace carried.store)
  admits : (Space.Types.environment base).Carrier → Prop

def ValueSimulation (model : Model carried base)
    {source target : Ctx} (hole : Hole carried base source target) {ty passed : Ty}
    (effect : Effect) (latent : Latent Effect ty) (mapped : Latent.passing carried.store latent = passed)
    (value : Val source ty) (out : Evaluation carried.store effect target passed) : Prop :=
  ∀ (safe : Safe value Measure.Set.univ) (outSafe : Execution.valueSafe effect out)
    (input : (Space.Types.environment target).Carrier), model.admits (Sound.lowered hole input) →
    ∀ (store : (Sound.StoreSpace carried.store).Carrier)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
    Related (V carried (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input))) hole store input family →
      Execution.ValueSquare (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) effect latent mapped
        (Hom.comp (Safe.Meaning.meaning value safe) family)
        (Execution.valueAt effect out outSafe input) store

def CodeSimulation (model : Model carried base)
    {source target : Ctx} (hole : Hole carried base source target) {grade : Grade} {ty passed : Ty}
    (effect : Effect) (latent : Latent Effect ty) (mapped : Latent.passing carried.store latent = passed)
    (code : Code source grade ty)
    (out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)) : Prop :=
  ∀ (safe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier), model.admits (Sound.lowered hole input) →
    ∀ (store : (Sound.StoreSpace carried.store).Carrier)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment source)),
    Related (V carried (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input))) hole store input family →
      Execution.CodeSquare (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) effect latent mapped
        (Hom.comp (Safe.Meaning.meaning code safe) family)
        (Execution.codeAt effect out outSafe input) store

private theorem code_run_iff
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {grade : Grade} {ty passed : Ty} (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (source : Hom (Sound.TableSpace carried) (Space.Monad.laws grade (Space.Types.space ty)))
    {target : Ctx}
    (out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed))
    (outSafe : Safe out Measure.Set.univ) (input : (Space.Types.environment target).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) :
    Execution.CodeSquare actualM world effect latent mapped source (Execution.codeAt effect out outSafe input) store ↔
      Execution.EffectSquare actualM world effect (V carried actualM world latent mapped)
        (Hom.comp (Space.Monad.Laws.embed grade _) source) (BindFamily.codeRun effect out outSafe input) store := by
  cases effect <;> rfl

private theorem value_run
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {ty passed : Ty} (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) {target : Ctx}
    (out : Evaluation carried.store effect target passed) (outSafe : Execution.valueSafe effect out)
    (input : (Space.Types.environment target).Carrier) (store : (Sound.StoreSpace carried.store).Carrier)
    (related : Execution.ValueSquare actualM world effect latent mapped source (Execution.valueAt effect out outSafe input) store) :
    Execution.EffectSquare actualM world effect (V carried actualM world latent mapped)
      (Hom.comp (SFinite.unit _) source) (BindFamily.valueRun effect out outSafe input) store := by
  cases effect with
  | pure => exact PureSquare.ret related
  | reads =>
      intro Observed continuation continuation' resumes
      exact related continuation continuation' resumes

variable (model : Model carried base) {reader : Reader carried base}

theorem ValueSimulation.kept {source target : Ctx} {hole : Hole carried base source target} {ty : Ty}
    {value : Val source ty} {out : Val target ty}
    (found : PartialRenaming.renameOption value hole.drop = some out) :
    ValueSimulation model hole .pure (Latent.fill .pure ty)
      (Latent.passing_fill_pure carried.store ty) value out := by
  intro safe outSafe input admits store family related
  exact Execution.keptValue _ _ related found safe outSafe

theorem CodeSimulation.kept {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {ty : Ty} {code : Code source grade ty} {out : Code target grade ty}
    (found : PartialRenaming.renameOption code hole.drop = some out) :
    CodeSimulation model hole .pure (Latent.fill .pure ty)
      (Latent.passing_fill_pure carried.store ty) code out := by
  intro safe outSafe input admits store family related
  exact Execution.keptCode _ _ related found safe outSafe

theorem ValueSimulation.var {source target : Ctx} {hole : Hole carried base source target} {ty : Ty}
    (boundVar : Var source ty) (image : Hole.Image carried target ty)
    (found : hole.image? boundVar = some image) :
    ValueSimulation model hole .pure image.latent image.mapped
      (.var boundVar) (.var image.targetVar) := by
  intro safe outSafe input admits store family related
  have sourceSame : Safe.Meaning.meaning (.var boundVar) safe = Space.Types.lookup boundVar :=
    Hom.ext fun point => Safe.Values.var_apply boundVar safe point
  have targetSame : Execution.valueAt .pure (.var image.targetVar) outSafe input =
      Space.Types.lookup image.targetVar input := Safe.Values.var_apply image.targetVar outSafe input
  rw [sourceSame, targetSame]
  exact Execution.var _ _ related boundVar image found

theorem CodeSimulation.ret {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
    {effect : Effect} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {value : Val source ty} {out : Evaluation carried.store effect target passed}
    (holds : ValueSimulation model hole effect latent mapped value out) :
    CodeSimulation model hole effect latent mapped (.ret value) (Evaluation.returned effect out) := by
  intro safe outSafe input admits store family related
  exact Execution.returnCode _ _ effect latent mapped value out (Safe.ret_value safe)
    (Execution.returned_safe effect out outSafe) safe outSafe input family store
    (holds (Safe.ret_value safe) (Execution.returned_safe effect out outSafe) input admits store family related)

theorem ValueSimulation.app {source target : Ctx} {hole : Hole carried base source target}
    {argument answer argument' answer' : Ty} {effect : Effect}
    {given : Latent Effect argument} {returned : Latent Effect answer}
    {givenMap : Latent.passing carried.store given = argument'}
    {returnedMap : Latent.passing carried.store returned = answer'}
    {function : Val source (.arrow argument answer)} {value : Val source argument}
    {function' : Val target (Evaluation.Arrow carried.store effect argument' answer')}
    {value' : Val target argument'}
    (functionSafe' : Safe function' Measure.Set.univ) (valueSafe' : Safe value' Measure.Set.univ)
    (functionHolds : ValueSimulation model hole .pure (effect, given, returned)
      (Evaluation.passing_arrow effect given returned givenMap returnedMap) function function')
    (valueHolds : ValueSimulation model hole .pure given givenMap value value') :
    ValueSimulation model hole effect returned returnedMap
      (.app function value) (Evaluation.call effect function' value') := by
  cases givenMap
  cases returnedMap
  intro safe outSafe input admits store family related
  have functionSafe := Safe.app_function safe
  have argumentSafe := Safe.app_argument safe
  have sourceSame : Hom.comp (Safe.Meaning.meaning (.app function value) safe) family =
      Values.applyFamily (Hom.comp (Safe.Meaning.meaning function functionSafe) family)
        (Hom.comp (Safe.Meaning.meaning value argumentSafe) family) :=
    Hom.ext fun table => Safe.Values.app_apply function value safe functionSafe argumentSafe (family table)
  rw [sourceSame, Execution.call_at effect function' value' functionSafe' valueSafe' outSafe input]
  exact Execution.values_call _ _ effect given returned _ _ _ _ store
    (functionHolds functionSafe functionSafe' input admits store family related)
    (valueHolds argumentSafe valueSafe' input admits store family related)

theorem ValueSimulation.lam {source target : Ctx} {hole : Hole carried base source target}
    {argument answer argument' answer' : Ty} {effect : Effect}
    {given : Latent Effect argument} {returned : Latent Effect answer}
    {givenMap : Latent.passing carried.store given = argument'}
    {returnedMap : Latent.passing carried.store returned = answer'}
    {inner : Val (argument :: source) answer}
    {out : Evaluation carried.store effect (argument' :: target) answer'}
    (binder : Binder hole given givenMap) (innerOutSafe : Execution.valueSafe effect out)
    (holds : ValueSimulation model binder.extended effect returned returnedMap inner out) :
    ValueSimulation model hole .pure (effect, given, returned)
      (Evaluation.passing_arrow effect given returned givenMap returnedMap)
      (.lam inner) (Evaluation.lambda effect out) := by
  cases givenMap
  cases returnedMap
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have innerSafe : Safe inner Measure.Set.univ :=
    Safe.safe_restrict inner (fun _ _ => trivial) (Safe.lam_body safe)
  have bodyAt : ∀ later, world.le store later →
      ∀ value value', Values carried actualM world argument given value value' later →
        Execution.ValueSquare actualM world effect returned rfl
          (Hom.comp (Safe.Meaning.meaning inner innerSafe) (Space.pair value family))
          (Execution.valueAt effect out innerOutSafe (value', input)) later := by
    intro later above value value' valueRelated
    have tailRelated : Related (V carried actualM world) hole later input family :=
      Related.mono world (V.mono actualM world) hole store later input family above related
    have extended : Related (V carried (model.realize (Sound.lowered binder.extended (value', input))) (model.world (Sound.lowered binder.extended (value', input))))
        binder.extended later (value', input) (Space.pair value family) := by
      rw [Binder.lowered]
      exact Binder.related actualM world binder valueRelated tailRelated
    simpa only [Binder.lowered] using
      holds innerSafe innerOutSafe (value', input) (by rw [Binder.lowered]; exact admits) later (Space.pair value family) extended
  have sourceAt : ∀ value : Hom (Sound.TableSpace carried) (Space.Types.space argument),
      Values.applyFamily (Hom.comp (Safe.Meaning.meaning (.lam inner) safe) family) value =
        Hom.comp (Safe.Meaning.meaning inner innerSafe) (Space.pair value family) := by
    intro value
    exact Hom.ext fun table => Safe.Values.lam_apply inner safe innerSafe (family table) (value table)
  cases effect with
  | pure =>
      change Values carried actualM world (.arrow argument answer) (.pure, given, returned)
        (Hom.comp (Safe.Meaning.meaning (.lam inner) safe) family)
        (Safe.Meaning.meaning (Evaluation.lambda .pure out) outSafe input) store
      apply (Coercion.values_pureArrow_iff actualM world given returned _ _ store).mpr
      intro later above value value' valueRelated
      rw [sourceAt, Execution.lambda_pure_at out innerOutSafe outSafe input value']
      exact bodyAt later above value value' valueRelated
  | reads =>
      change Values carried actualM world (.arrow argument answer) (.reads, given, returned)
        (Hom.comp (Safe.Meaning.meaning (.lam inner) safe) family)
        (Safe.Meaning.meaning (Evaluation.lambda .reads out) outSafe input) store
      have unstable : Latent.stable (ty := .arrow argument answer) (.reads, given, returned) ≠ true := by
        simp [Latent.stable]
      simp only [Values, Values.stableOr, dite_eq_right unstable]
      intro later above value value' valueRelated
      have targetAt : Hom.comp (Space.Monad.Laws.embed .prob _)
          (Hom.comp (Safe.Meaning.meaning (Evaluation.lambda .reads out) outSafe input)
            (Space.pairLeft _ _ value')) =
          Hom.comp (Space.Monad.Laws.embed .prob _) (Execution.valueAt .reads out innerOutSafe (value', input)) := by
        apply congrArg (Hom.comp (Space.Monad.Laws.embed .prob _))
        exact Hom.ext fun after => Execution.lambda_reads_at out innerOutSafe outSafe input value' after
      rw [sourceAt, targetAt]
      intro Observed continuation continuation' resumes
      exact bodyAt later above value value' valueRelated continuation continuation' resumes

theorem ValueSimulation.pair {source target : Ctx} {hole : Hole carried base source target}
    {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {firstValue : Val source left} {secondValue : Val source right}
    {first' : Val target left'} {second' : Val target right'}
    (firstHolds : ValueSimulation model hole .pure first firstMap firstValue first')
    (secondHolds : ValueSimulation model hole .pure second secondMap secondValue second') :
    ValueSimulation model hole .pure (first, second)
      (Evaluation.passing_pair first second firstMap secondMap)
      (Phrase.pair firstValue secondValue) (Phrase.pair first' second') := by
  cases firstMap
  cases secondMap
  intro safe outSafe input admits store family related
  have firstSafe := Safe.pair_first safe
  have secondSafe := Safe.pair_second safe
  have firstSafe' := Safe.pair_first outSafe
  have secondSafe' := Safe.pair_second outSafe
  have sourceSame : Hom.comp (Safe.Meaning.meaning (Phrase.pair firstValue secondValue) safe) family =
      Space.pair (Hom.comp (Safe.Meaning.meaning firstValue firstSafe) family)
        (Hom.comp (Safe.Meaning.meaning secondValue secondSafe) family) :=
    Hom.ext fun table => Safe.Rules.pair_apply _ _ safe firstSafe secondSafe (family table)
  have targetSame := Safe.Rules.pair_apply first' second' outSafe firstSafe' secondSafe' input
  change Values carried (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) (.product left right) (first, second)
    (Hom.comp (Safe.Meaning.meaning (Phrase.pair firstValue secondValue) safe) family)
    (Safe.Meaning.meaning (Phrase.pair first' second') outSafe input) store
  rw [sourceSame, targetSame]
  simp only [Values, Space.first_pair, Space.second_pair]
  exact ⟨firstHolds firstSafe firstSafe' input admits store family related,
    secondHolds secondSafe secondSafe' input admits store family related⟩

theorem ValueSimulation.projectFirst {source target : Ctx} {hole : Hole carried base source target}
    {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {value : Val source (.product left right)} {out : Val target (.product left' right')}
    (valueSafe : Safe value Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (holds : ValueSimulation model hole .pure (first, second)
      (Evaluation.passing_pair first second firstMap secondMap) value out) :
    ValueSimulation model hole .pure first firstMap (.projectFirst value) (.projectFirst out) := by
  cases firstMap
  cases secondMap
  intro safe projectionSafe input admits store family related
  have sourceSame : Hom.comp (Safe.Meaning.meaning (.projectFirst value) safe) family =
      Hom.comp (Space.first _ _) (Hom.comp (Safe.Meaning.meaning value valueSafe) family) :=
    Hom.ext fun table => Safe.Rules.projectFirst_apply value safe valueSafe (family table)
  have targetSame := Safe.Rules.projectFirst_apply out projectionSafe outSafe input
  change Values carried (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) left first
    (Hom.comp (Safe.Meaning.meaning (.projectFirst value) safe) family)
    (Safe.Meaning.meaning (.projectFirst out) projectionSafe input) store
  rw [sourceSame, targetSame]
  exact (holds valueSafe outSafe input admits store family related).1

theorem ValueSimulation.projectSecond {source target : Ctx} {hole : Hole carried base source target}
    {left right left' right' : Ty} {first : Latent Effect left} {second : Latent Effect right}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {value : Val source (.product left right)} {out : Val target (.product left' right')}
    (valueSafe : Safe value Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (holds : ValueSimulation model hole .pure (first, second)
      (Evaluation.passing_pair first second firstMap secondMap) value out) :
    ValueSimulation model hole .pure second secondMap (.projectSecond value) (.projectSecond out) := by
  cases firstMap
  cases secondMap
  intro safe projectionSafe input admits store family related
  have sourceSame : Hom.comp (Safe.Meaning.meaning (.projectSecond value) safe) family =
      Hom.comp (Space.second _ _) (Hom.comp (Safe.Meaning.meaning value valueSafe) family) :=
    Hom.ext fun table => Safe.Rules.projectSecond_apply value safe valueSafe (family table)
  have targetSame := Safe.Rules.projectSecond_apply out projectionSafe outSafe input
  change Values carried (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) right second
    (Hom.comp (Safe.Meaning.meaning (.projectSecond value) safe) family)
    (Safe.Meaning.meaning (.projectSecond out) projectionSafe input) store
  rw [sourceSame, targetSame]
  exact (holds valueSafe outSafe input admits store family related).2

theorem ValueSimulation.thunk {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {answer passed : Ty} {effect : Effect} {latent : Latent Effect answer}
    {mapped : Latent.passing carried.store latent = passed}
    {code : Code source grade answer}
    {out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)}
    (innerOutSafe : Safe out Measure.Set.univ)
    (holds : CodeSimulation model hole effect latent mapped code out) :
    ValueSimulation model hole .pure (effect, latent)
      (Evaluation.passing_thunk effect latent mapped) (.thunk code) (Evaluation.thunk effect out) := by
  cases mapped
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have innerSafe := Safe.thunk_body safe
  have bodyAt : ∀ later, world.le store later →
      Execution.CodeSquare actualM world effect latent rfl (Hom.comp (Safe.Meaning.meaning code innerSafe) family)
        (Execution.codeAt effect out innerOutSafe input) later := by
    intro later above
    exact holds innerSafe innerOutSafe input admits later family
      (Related.mono world (V.mono actualM world) hole store later input family above related)
  have sourceSame : Hom.comp (Safe.Meaning.meaning (.thunk code) safe) family =
      Hom.comp (Safe.Meaning.meaning code innerSafe) family :=
    Hom.ext fun table => Safe.Values.thunk_apply code safe innerSafe (family table)
  cases effect with
  | pure =>
      change Values carried actualM world (.thunk grade answer) (.pure, latent)
        (Hom.comp (Safe.Meaning.meaning (.thunk code) safe) family)
        (Safe.Meaning.meaning (Evaluation.thunk .pure out) outSafe input) store
      apply (Coercion.values_pureThunk_iff actualM world latent _ _ store).mpr
      intro later above
      rw [sourceSame, Execution.thunk_pure_at out innerOutSafe outSafe input]
      exact bodyAt later above
  | reads =>
      change Values carried actualM world (.thunk grade answer) (.reads, latent)
        (Hom.comp (Safe.Meaning.meaning (.thunk code) safe) family)
        (Safe.Meaning.meaning (Evaluation.thunk .reads out) outSafe input) store
      have unstable : Latent.stable (ty := .thunk grade answer) (.reads, latent) ≠ true := by simp [Latent.stable]
      simp only [Values, Values.stableOr, dite_eq_right unstable]
      intro later above
      have targetAt : Hom.comp (Space.Monad.Laws.embed grade _)
          (Safe.Meaning.meaning (Evaluation.thunk .reads out) outSafe input) =
          Hom.comp (Space.Monad.Laws.embed grade _) (Execution.codeAt .reads out innerOutSafe input) := by
        apply congrArg (Hom.comp (Space.Monad.Laws.embed grade _))
        exact Hom.ext fun after => Execution.thunk_reads_at out innerOutSafe outSafe input after
      rw [sourceSame, targetAt]
      intro Observed continuation continuation' resumes
      exact bodyAt later above continuation continuation' resumes

theorem CodeSimulation.force {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {answer passed : Ty} {effect : Effect} {latent : Latent Effect answer}
    {mapped : Latent.passing carried.store latent = passed}
    {value : Val source (.thunk grade answer)} {out : Val target (Evaluation.Thunk carried.store effect grade passed)}
    (valueSafe' : Safe out Measure.Set.univ)
    (holds : ValueSimulation model hole .pure (effect, latent)
      (Evaluation.passing_thunk effect latent mapped) value out) :
    CodeSimulation model hole effect latent mapped (.force value) (Evaluation.forceAt effect out) := by
  cases mapped
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have valueSafe := Safe.force_child safe
  have valueRelated := holds valueSafe valueSafe' input admits store family related
  have sourceSame : Hom.comp (Safe.Meaning.meaning (.force value) safe) family =
      Hom.comp (Safe.Meaning.meaning value valueSafe) family :=
    Hom.ext fun table => Safe.Values.force_apply value safe valueSafe (family table)
  cases effect with
  | pure =>
      change Values carried actualM world (.thunk grade answer) (.pure, latent)
        (Hom.comp (Safe.Meaning.meaning value valueSafe) family)
        (Safe.Meaning.meaning out valueSafe' input) store at valueRelated
      rw [sourceSame, Execution.force_pure_at out valueSafe' outSafe input]
      exact (Coercion.values_pureThunk_iff actualM world latent _ _ store).mp valueRelated
        store (world.refl store)
  | reads =>
      change Values carried actualM world (.thunk grade answer) (.reads, latent)
        (Hom.comp (Safe.Meaning.meaning value valueSafe) family)
        (Safe.Meaning.meaning out valueSafe' input) store at valueRelated
      have unstable : Latent.stable (ty := .thunk grade answer) (.reads, latent) ≠ true := by simp [Latent.stable]
      simp only [Values, Values.stableOr, dite_eq_right unstable] at valueRelated
      rw [sourceSame, Execution.force_reads_at out valueSafe' outSafe input]
      intro Observed continuation continuation' resumes
      exact valueRelated store (world.refl store) continuation continuation' resumes

theorem ValueSimulation.raise {source target : Ctx} {hole : Hole carried base source target}
    {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {value : Val source ty} {out : Val target passed} (valueSafe : Safe out Measure.Set.univ)
    (holds : ValueSimulation model hole .pure latent mapped value out) :
    ValueSimulation model hole .reads latent mapped value (Evaluation.raise out) := by
  intro safe outSafe input admits store family related
  change Simulate.Square Simulate.Observation.equal _ _ (V carried _ _ latent mapped)
    (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning value safe) family))
    (BindFamily.valueRun .reads (Evaluation.raise out) outSafe input) store
  rw [BindFamily.raise_run out valueSafe outSafe input]
  exact Simulate.Square.ret (holds safe valueSafe input admits store family related)

theorem ValueSimulation.returning {source target : Ctx} {hole : Hole carried base source target}
    {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {value : Val source ty} {out : Evaluation carried.store .reads target passed}
    (holds : CodeSimulation model hole .reads latent mapped (.ret value) out) :
    ValueSimulation model hole .reads latent mapped value out := by
  intro safe outSafe input admits store family related
  have square : Execution.CodeSquare (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) .reads latent mapped
      (Hom.comp (Safe.Meaning.meaning (Code.ret value) (Safe.ret safe)) family)
      (Execution.codeAt .reads out outSafe input) store :=
    holds (Safe.ret safe) outSafe input admits store family related
  have returnSame : Hom.comp (Safe.Meaning.meaning (Code.ret value) (Safe.ret safe)) family =
      Hom.comp (Space.Monad.Laws.unit .prob _) (Hom.comp (Safe.Meaning.meaning value safe) family) :=
    Hom.ext fun table => Safe.Rules.ret_everywhere_of value (Safe.ret safe) safe (family table)
  have unitSame : Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Space.Monad.Laws.unit .prob _) (Hom.comp (Safe.Meaning.meaning value safe) family)) =
      Hom.comp (SFinite.unit (Space.Types.space ty)) (Hom.comp (Safe.Meaning.meaning value safe) family) :=
    Hom.ext fun table => Space.Laws.embed_unit .prob _
  rw [returnSame] at square
  change Simulate.Square Simulate.Observation.equal _ _ (V carried _ _ latent mapped)
    (Hom.comp (SFinite.unit (Space.Types.space ty)) (Hom.comp (Safe.Meaning.meaning value safe) family))
    (Hom.comp (Space.Monad.Laws.embed .prob _) (Execution.codeAt .reads out outSafe input)) store
  rw [← unitSame]
  exact square

theorem CodeSimulation.bind {source target : Ctx} {hole : Hole carried base source target}
    {bound passedBound ty passed : Ty} {left right : Effect} {leftGrade rightGrade : Grade}
    {given : Latent Effect bound} {returned : Latent Effect ty}
    {givenMap : Latent.passing carried.store given = passedBound}
    {returnedMap : Latent.passing carried.store returned = passed}
    {first : Code source leftGrade bound} {rest : Code (bound :: source) rightGrade ty}
    {first' : Code (PassedContext carried.store left target) leftGrade (PassedResult carried.store left passedBound)}
    {rest' : Code (PassedContext carried.store right (passedBound :: target)) rightGrade (PassedResult carried.store right passed)}
    (binder : Binder hole given givenMap)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (firstSafe' : Safe first' Measure.Set.univ) (restSafe' : Safe rest' Measure.Set.univ)
    (firstHolds : CodeSimulation model hole left given givenMap first first')
    (restHolds : CodeSimulation model binder.extended right returned returnedMap rest rest') :
    CodeSimulation model hole (left.join right) returned returnedMap
      (.bind first rest) (Evaluation.sequence left right first' rest') := by
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  rw [code_run_iff, BindFamily.bind_source first rest firstSafe restSafe safe family,
    BindFamily.sequence_run left right first' rest' firstSafe' restSafe' outSafe input]
  refine Execution.EffectSquare.bind actualM world left right (bound := V carried actualM world given givenMap) ?_ ?_
  · exact (code_run_iff actualM world left given givenMap _ first' firstSafe' input store).mp
      (firstHolds firstSafe firstSafe' input admits store family related)
  · intro value value' later above valueRelated
    rw [BindFamily.sourceCodeRest_at rest restSafe family value,
      BindFamily.codeRestRun_at right rest' restSafe' input value']
    apply (code_run_iff actualM world right returned returnedMap _ rest' restSafe' (value', input) later).mp
    have extended : Related (V carried (model.realize (Sound.lowered binder.extended (value', input))) (model.world (Sound.lowered binder.extended (value', input))))
        binder.extended later (value', input) (Space.pair value family) := by
      rw [Binder.lowered]
      exact Binder.related actualM world binder valueRelated
        (Related.mono world (V.mono actualM world) hole store later input family above related)
    simpa only [Binder.lowered] using
      restHolds restSafe restSafe' (value', input) (by rw [Binder.lowered]; exact admits) later (Space.pair value family) extended

theorem CodeSimulation.bindValue {source target : Ctx} {hole : Hole carried base source target}
    {bound passedBound ty passed : Ty} {left right : Effect} {grade : Grade}
    {given : Latent Effect bound} {returned : Latent Effect ty}
    {givenMap : Latent.passing carried.store given = passedBound}
    {returnedMap : Latent.passing carried.store returned = passed}
    {first : Val source bound} {rest : Code (bound :: source) grade ty}
    {first' : Evaluation carried.store left target passedBound}
    {rest' : Code (PassedContext carried.store right (passedBound :: target)) grade (PassedResult carried.store right passed)}
    (binder : Binder hole given givenMap)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (firstSafe' : Execution.valueSafe left first') (restSafe' : Safe rest' Measure.Set.univ)
    (firstHolds : ValueSimulation model hole left given givenMap first first')
    (restHolds : CodeSimulation model binder.extended right returned returnedMap rest rest') :
    CodeSimulation model hole (left.join right) returned returnedMap
      (rest.instantiate first) (Evaluation.bindCode left right first' rest') := by
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  rw [code_run_iff, BindFamily.bindCode_source first rest firstSafe restSafe safe family,
    BindFamily.bindCode_run left right first' rest' firstSafe' restSafe' outSafe input]
  refine Execution.EffectSquare.bind actualM world left right (bound := V carried actualM world given givenMap) ?_ ?_
  · exact value_run actualM world left given givenMap _ first' firstSafe' input store
      (firstHolds firstSafe firstSafe' input admits store family related)
  · intro value value' later above valueRelated
    rw [BindFamily.sourceCodeRest_at rest restSafe family value,
      BindFamily.codeRestRun_at right rest' restSafe' input value']
    apply (code_run_iff actualM world right returned returnedMap _ rest' restSafe' (value', input) later).mp
    have extended : Related (V carried (model.realize (Sound.lowered binder.extended (value', input))) (model.world (Sound.lowered binder.extended (value', input))))
        binder.extended later (value', input) (Space.pair value family) := by
      rw [Binder.lowered]
      exact Binder.related actualM world binder valueRelated
        (Related.mono world (V.mono actualM world) hole store later input family above related)
    simpa only [Binder.lowered] using
      restHolds restSafe restSafe' (value', input) (by rw [Binder.lowered]; exact admits) later (Space.pair value family) extended

theorem ValueSimulation.bind {source target : Ctx} {hole : Hole carried base source target}
    {bound passedBound ty passed : Ty} {left right : Effect}
    {given : Latent Effect bound} {returned : Latent Effect ty}
    {givenMap : Latent.passing carried.store given = passedBound}
    {returnedMap : Latent.passing carried.store returned = passed}
    {first : Val source bound} {rest : Val (bound :: source) ty}
    {first' : Evaluation carried.store left target passedBound} {rest' : Evaluation carried.store right (passedBound :: target) passed}
    (binder : Binder hole given givenMap)
    (firstSafe : Safe first Measure.Set.univ) (restSafe : Safe rest Measure.Set.univ)
    (firstSafe' : Execution.valueSafe left first') (restSafe' : Execution.valueSafe right rest')
    (firstHolds : ValueSimulation model hole left given givenMap first first')
    (restHolds : ValueSimulation model binder.extended right returned returnedMap rest rest') :
    ValueSimulation model hole (left.join right) returned returnedMap
      (rest.instantiate first) (Evaluation.bind left right first' rest') := by
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have restAt : ∀ value value' later, world.le store later →
      V carried actualM world given givenMap value value' later →
        Execution.ValueSquare actualM world right returned returnedMap
          (Hom.comp (Safe.Meaning.meaning rest restSafe) (Space.pair value family))
          (Execution.valueAt right rest' restSafe' (value', input)) later := by
    intro value value' later above valueRelated
    have extended : Related (V carried (model.realize (Sound.lowered binder.extended (value', input))) (model.world (Sound.lowered binder.extended (value', input))))
        binder.extended later (value', input) (Space.pair value family) := by
      rw [Binder.lowered]
      exact Binder.related actualM world binder valueRelated
        (Related.mono world (V.mono actualM world) hole store later input family above related)
    simpa only [Binder.lowered] using
      restHolds restSafe restSafe' (value', input) (by rw [Binder.lowered]; exact admits) later (Space.pair value family) extended
  have composed : Execution.EffectSquare actualM world (left.join right) (V carried actualM world returned returnedMap)
      (Hom.comp (SFinite.unit _) (Hom.comp (Safe.Meaning.meaning (rest.instantiate first) safe) family))
      (BindFamily.valueRun (left.join right) (Evaluation.bind left right first' rest') outSafe input) store := by
    rw [BindFamily.value_bind_source first rest firstSafe restSafe safe family,
      BindFamily.value_bind_run left right first' rest' firstSafe' restSafe' outSafe input]
    refine Execution.EffectSquare.bind actualM world left right (bound := V carried actualM world given givenMap) ?_ ?_
    · exact value_run actualM world left given givenMap _ first' firstSafe' input store
        (firstHolds firstSafe firstSafe' input admits store family related)
    · intro value value' later above valueRelated
      rw [BindFamily.sourceValueRest_at rest restSafe family value,
        BindFamily.valueRestRun_at right rest' restSafe' input value']
      exact value_run actualM world right returned returnedMap _ rest' restSafe' (value', input) later
        (restAt value value' later above valueRelated)
  cases left <;> cases right
  · simp only [Effect.join] at outSafe ⊢
    rw [BindFamily.instantiate_family first rest firstSafe restSafe safe family,
      BindFamily.value_bind_pure_at first' rest' firstSafe' restSafe' outSafe input]
    exact restAt _ _ store (world.refl store)
      (firstHolds firstSafe firstSafe' input admits store family related)
  · intro Observed continuation continuation' resumes; exact composed continuation continuation' resumes
  · intro Observed continuation continuation' resumes; exact composed continuation continuation' resumes
  · intro Observed continuation continuation' resumes; exact composed continuation continuation' resumes

theorem CodeSimulation.raise {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {ty passed : Ty} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed}
    {code : Code source grade ty} {out : Code target grade passed} (innerOutSafe : Safe out Measure.Set.univ)
    (holds : CodeSimulation model hole .pure latent mapped code out) :
    CodeSimulation model hole .reads latent mapped code (keep out) := by
  intro safe outSafe input admits store family related
  rw [code_run_iff, BindFamily.keep_run out innerOutSafe outSafe input]
  have squares := (code_run_iff _ _ .pure latent mapped _ out innerOutSafe input store).mp
    (holds safe innerOutSafe input admits store family related)
  intro Observed continuation continuation' resumes
  exact squares _ continuation continuation' resumes

theorem CodeSimulation.lift {source target : Ctx} {hole : Hole carried base source target}
    {ty passed : Ty} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed} {code : Code source .prob ty}
    {out : Code (PassedContext carried.store effect target) .prob (PassedResult carried.store effect passed)}
    (holds : CodeSimulation model hole effect latent mapped code out) :
    CodeSimulation model hole effect latent mapped (.lift code) (.lift out) := by
  intro safe outSafe input admits store family related
  have innerSafe := Safe.lift_body safe
  have innerOutSafe := Safe.lift_body outSafe
  have sourceSame : Hom.comp (Space.Monad.Laws.embed .sfin _)
      (Hom.comp (Safe.Meaning.meaning (.lift code) safe) family) =
      Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp (Safe.Meaning.meaning code innerSafe) family) :=
    Hom.ext fun table => Sound.lift_embed code safe innerSafe (family table)
  have targetSame : BindFamily.codeRun effect (.lift out) outSafe input =
      BindFamily.codeRun effect out innerOutSafe input := by
    cases effect with
    | pure => exact congrArg PureSquare.keepLaw (Sound.lift_embed out outSafe innerOutSafe input)
    | reads => exact Hom.ext fun after => Sound.lift_embed out outSafe innerOutSafe (after, input)
  rw [code_run_iff, sourceSame, targetSame]
  exact (code_run_iff _ _ effect latent mapped _ out innerOutSafe input store).mp
    (holds innerSafe innerOutSafe input admits store family related)

theorem CodeSimulation.promote {source target : Ctx} {hole : Hole carried base source target}
    {ty passed : Ty} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed} {code : Code source .sfin ty}
    {out : Code (PassedContext carried.store effect target) .sfin (PassedResult carried.store effect passed)}
    (holds : CodeSimulation model hole effect latent mapped code out) :
    CodeSimulation model hole effect latent mapped (.promote code) (.promote out) := by
  intro safe outSafe input admits store family related
  have innerSafe := Safe.promote_body safe
  have innerOutSafe := Safe.promote_body outSafe
  have sourceSame : Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Safe.Meaning.meaning (.promote code) safe) family) =
      Hom.comp (Space.Monad.Laws.embed .sfin _) (Hom.comp (Safe.Meaning.meaning code innerSafe) family) :=
    Hom.ext fun table => Safe.Promote.promote_apply code safe innerSafe (family table)
  have targetSame : BindFamily.codeRun effect (.promote out) outSafe input =
      BindFamily.codeRun effect out innerOutSafe input := by
    cases effect with
    | pure => exact congrArg PureSquare.keepLaw (Safe.Promote.promote_apply out outSafe innerOutSafe input)
    | reads => exact Hom.ext fun after => Safe.Promote.promote_apply out outSafe innerOutSafe (after, input)
  rw [code_run_iff, sourceSame, targetSame]
  exact (code_run_iff _ _ effect latent mapped _ out innerOutSafe input store).mp
    (holds innerSafe innerOutSafe input admits store family related)

/-- Where a promoted code's translation is simulated from a store its model
realizes as a probability law, the translation has mass one. The square under
the continuation that forgets its value equates the translation's mass with the
source's, and the source's promotion is safe. -/
theorem CodeSimulation.promote_probability
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val)
    {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
    {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {code : Code source .sfin ty}
    {out : Code (PassedContext carried.store .reads target) .sfin (PassedResult carried.store .reads passed)}
    (holds : CodeSimulation model hole .reads latent mapped code out)
    (safe : Safe (Code.promote code) Measure.Set.univ) (outSafe : Safe out Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) (admits : model.admits (Sound.lowered hole input))
    (store : (Sound.StoreSpace carried.store).Carrier)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment source))
    (related : Related (V carried (model.realize (Sound.lowered hole input))
      (model.world (Sound.lowered hole input))) hole store input family) :
    Measure.Measure.IsProbability (Safe.Meaning.meaning out outSafe (store, input)).val := by
  let done := SFinite.pure (Space.terminal SFinite.realSource) ()
  have run := holds (Safe.promote_body safe) outSafe input admits store family related
    (Hom.constant _ _ done) (Hom.constant _ _ done) fun _ _ later _ _ =>
      (SFinite.bind_congr rfl fun _ => rfl).trans
        (SFinite.bind_probability_const _ (normalized _ later) done)
  have sourceDone : Simulate.sourceRun (model.realize (Sound.lowered hole input))
      (Hom.comp (Space.Monad.Laws.embed .sfin _)
        (Hom.comp (Safe.Meaning.meaning code (Safe.promote_body safe)) family))
      (Hom.constant _ _ done) store = done := by
    refine Eq.trans ?_
      (SFinite.bind_probability_const (model.realize (Sound.lowered hole input) store) (normalized _ store) done)
    refine SFinite.bind_congr rfl fun table => ?_
    rw [SFinite.bindContext_apply]
    refine ((SFinite.bind_congr rfl fun _ => rfl).trans (SFinite.bind_const _ done)).trans ?_
    rw [show SFinite.mass _ ((Hom.comp (Space.Monad.Laws.embed .sfin _)
        (Hom.comp (Safe.Meaning.meaning code (Safe.promote_body safe)) family)) table) = Real.ENNReal.one from by
        show SFinite.mass _ (Safe.Meaning.meaning code (Safe.promote_body safe) (family table)) = _
        rw [SFinite.mass_apply, Safe.Meaning.meaning_apply]
        exact (Safe.promote_probability safe ⟨family table, trivial⟩).univ_eq_one, SFinite.scale_one]
    rfl
  have targetMass : SFinite.mass _ (Simulate.targetRun
      (Hom.comp (Space.Monad.Laws.embed .sfin _) (Execution.codeAt .reads out outSafe input))
      (Hom.constant _ _ done) store) =
      SFinite.mass _ (Safe.Meaning.meaning out outSafe (store, input)) := by
    unfold Simulate.targetRun
    rw [SFinite.bind_const, SFinite.mass_scale, SFinite.mass_pure, Real.ENNReal.mul_one]
    rfl
  have equal : done = Simulate.targetRun
      (Hom.comp (Space.Monad.Laws.embed .sfin _) (Execution.codeAt .reads out outSafe input))
      (Hom.constant _ _ done) store := sourceDone.symm.trans run
  exact ⟨targetMass.symm.trans ((congrArg (fun law => SFinite.mass _ law) equal).symm.trans
    (SFinite.mass_pure (space := Space.terminal SFinite.realSource) ()))⟩

/-- On a hole with no reading position, under a model that admits every
environment and realizes every store as a probability law, a simulated
promotion's translation is safe everywhere. -/
theorem CodeSimulation.promote_safe
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val)
    (admitted : ∀ environment, model.admits environment)
    {source target : Ctx} {hole : Hole carried base source target} (uniform : hole.uniform = true)
    {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {code : Code source .sfin ty}
    {out : Code (PassedContext carried.store .reads target) .sfin (PassedResult carried.store .reads passed)}
    (holds : CodeSimulation model hole .reads latent mapped code out)
    (safe : Safe (Code.promote code) Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
    Safe (Code.promote out) Measure.Set.univ :=
  Safe.promoteOn outSafe fun point => by
    obtain ⟨family, related⟩ := Related.uniform hole uniform point.val.1 point.val.2
    have probability := CodeSimulation.promote_probability model normalized holds safe outSafe
      point.val.2 (admitted _) point.val.1 family related
    rw [Safe.Meaning.meaning_apply] at probability
    exact probability

private theorem square_target_at {State Material Value Value' : Space.{0, 0} SFinite.realSource}
    {observation : Simulate.Observation} {realize : Hom State (SFinite.object Material)}
    {world : Simulate.World State} {values : Hom Material Value → Value'.Carrier → State.Carrier → Prop}
    {source : Hom Material (SFinite.object Value)}
    {target target' : Hom State (SFinite.object (Space.product Value' State))} {start : State.Carrier}
    (square : Simulate.Square observation realize world values source target start)
    (same : target start = target' start) :
    Simulate.Square observation realize world values source target' start := by
  intro _ continuation continuation' related
  have run := square continuation continuation' related
  unfold Simulate.targetRun at run ⊢
  rwa [← same]

/-- A total form translates to a total form where its promote is safe
everywhere and the model realizes every store as a probability law: the
source's body has mass one at every table, so does the translation's at every
related store, by the square that forgets the value, and at mass one each total
form is its body. -/
theorem CodeSimulation.total
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val)
    {source target : Ctx} {hole : Hole carried base source target} {ty passed : Ty}
    {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {code : Code source .sfin ty}
    {out : Code (PassedContext carried.store .reads target) .sfin (PassedResult carried.store .reads passed)}
    (fallback : Code (.sum .unit .unit :: Normalized ty :: source) .prob ty)
    (fallback' : Code (.sum .unit .unit :: Normalized (PassedResult carried.store .reads passed) ::
      PassedContext carried.store .reads target) .prob (PassedResult carried.store .reads passed))
    (fallbackSafe : ∀ region, Safe fallback region) (fallbackSafe' : ∀ region, Safe fallback' region)
    (codeSafe : Safe (Code.promote code) Measure.Set.univ)
    (holds : CodeSimulation model hole .reads latent mapped code out) :
    CodeSimulation model hole .reads latent mapped (Rewrite.total code fallback)
      (Rewrite.total out fallback') := by
  intro safe outSafe input admits store family related
  have innerSafe : Safe code Measure.Set.univ := Safe.promote_body codeSafe
  have innerOutSafe : Safe out Measure.Set.univ := Rewrite.total_body_safe outSafe
  have targetProbability := CodeSimulation.promote_probability model normalized holds codeSafe
    innerOutSafe input admits store family related
  have sourceSame : Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Safe.Meaning.meaning (Rewrite.total code fallback) safe) family) =
      Hom.comp (Space.Monad.Laws.embed .sfin _) (Hom.comp (Safe.Meaning.meaning code innerSafe) family) :=
    Hom.ext fun table => by
      show Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Rewrite.total code fallback) safe (family table)) =
        Safe.Meaning.meaning code innerSafe (family table)
      rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
      exact Rewrite.total_embed code fallback fallbackSafe safe innerSafe _
        (Safe.promote_probability codeSafe ⟨family table, trivial⟩)
  have targetSame : (Hom.comp (Space.Monad.Laws.embed .sfin _)
      (Execution.codeAt .reads out innerOutSafe input)) store =
      (Hom.comp (Space.Monad.Laws.embed .prob _)
        (Execution.codeAt .reads (Rewrite.total out fallback') outSafe input)) store := by
    show Safe.Meaning.meaning out innerOutSafe (store, input) =
      Space.Monad.Laws.embed .prob _ (Safe.Meaning.meaning (Rewrite.total out fallback') outSafe (store, input))
    rw [Safe.Meaning.meaning_apply, Safe.Meaning.meaning_apply]
    rw [Safe.Meaning.meaning_apply] at targetProbability
    exact (Rewrite.total_embed out fallback' fallbackSafe' outSafe innerOutSafe _ targetProbability).symm
  rw [code_run_iff, sourceSame]
  refine square_target_at (target := BindFamily.codeRun .reads out innerOutSafe input) ?_ targetSame
  exact (code_run_iff _ _ .reads latent mapped _ out innerOutSafe input store).mp
    (holds innerSafe innerOutSafe input admits store family related)

theorem CodeSimulation.rewrite {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {ty passed : Ty} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed} {code other : Code source grade ty}
    {out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)}
    (refines : Rewrite.LawRefines other code)
    (holds : CodeSimulation model hole effect latent mapped code out) :
    CodeSimulation model hole effect latent mapped other out := by
  intro safe outSafe input admits store family related
  obtain ⟨codeSafe, same⟩ := refines.meaning safe
  simpa only [same] using holds codeSafe outSafe input admits store family related

theorem ValueSimulation.rewrite {source target : Ctx} {hole : Hole carried base source target}
    {ty passed : Ty} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed} {value other : Val source ty}
    {out : Evaluation carried.store effect target passed} (refines : Rewrite.LawRefines other value)
    (holds : ValueSimulation model hole effect latent mapped value out) :
    ValueSimulation model hole effect latent mapped other out := by
  intro safe outSafe input admits store family related
  obtain ⟨valueSafe, same⟩ := refines.meaning safe
  simpa only [same] using holds valueSafe outSafe input admits store family related

theorem ValueSimulation.coerce {source target : Ctx} {hole : Hole carried base source target} {ty : Ty}
    (lower upper : Latent Effect ty) (below : lower.le upper = true)
    {value : Val source ty} {out : Val target (Latent.passing carried.store lower)}
    (valueSafe : Safe out Measure.Set.univ)
    (holds : ValueSimulation model hole .pure lower rfl value out) :
    ValueSimulation model hole .pure upper rfl value (Coercion.value carried.store ty lower upper below out) := by
  intro safe outSafe input admits store family related
  exact Coercion.preservesV carried _ _ ty lower upper below out valueSafe input _ store
    (holds safe valueSafe input admits store family related)

theorem branch_run {target : Ctx} {left right ty : Ty} {grade : Grade} (effect : Effect)
    (kept : Val target (.sum left right)) (keptSafe : Safe kept Measure.Set.univ)
    (first' : Code (PassedContext carried.store effect (left :: target)) grade (PassedResult carried.store effect ty))
    (second' : Code (PassedContext carried.store effect (right :: target)) grade (PassedResult carried.store effect ty))
    (firstSafe' : Safe first' Measure.Set.univ) (secondSafe' : Safe second' Measure.Set.univ)
    (outSafe : Safe (Evaluation.branch effect kept first' second') Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier) :
    BindFamily.codeRun effect (Evaluation.branch effect kept first' second') outSafe input =
      match Safe.Meaning.meaning kept keptSafe input with
      | .inl value => BindFamily.codeRun effect first' firstSafe' (value, input)
      | .inr value => BindFamily.codeRun effect second' secondSafe' (value, input) := by
  cases effect with
  | pure =>
      change PureSquare.keepLaw ((Space.Monad.Laws.embed grade _).toFun
          (Safe.Meaning.meaning (Phrase.sumCases kept first' second') outSafe input)) = _
      rw [Safe.Meaning.sumCases_everywhere _ _ _ outSafe keptSafe firstSafe' secondSafe',
        Space.Operations.sumCases_apply]
      cases Safe.Meaning.meaning kept keptSafe input <;> rfl
  | reads =>
      have firstRenamed : Safe (Phrase.rename first' (swapTop (store := carried.store))) Measure.Set.univ :=
        Safe.rename _ _ firstSafe'
      have secondRenamed : Safe (Phrase.rename second' (swapTop (store := carried.store))) Measure.Set.univ :=
        Safe.rename _ _ secondSafe'
      have weakSafe : Safe (kept.weaken carried.store) Measure.Set.univ := Safe.rename _ _ keptSafe
      refine Hom.ext fun store => ?_
      change Space.Monad.Laws.embed grade (Space.Types.space (.product ty carried.store))
          (Safe.Meaning.meaning (Phrase.sumCases (kept.weaken carried.store) (first'.rename swapTop)
            (second'.rename swapTop)) outSafe (store, input)) = _
      rw [Safe.Meaning.sumCases_everywhere _ _ _ outSafe weakSafe firstRenamed secondRenamed (store, input),
        Space.Operations.sumCases_apply, Safe.Meaning.weaken kept keptSafe]
      cases Safe.Meaning.meaning kept keptSafe input with
      | inl value =>
          exact congrArg (fun law => Space.Monad.Laws.embed grade
            (Space.Types.space (.product ty carried.store)) law)
            (Safe.Meaning.rename_at _ firstSafe' swapTop firstRenamed _ _
              (Sound.swapTop_at value store input))
      | inr value =>
          exact congrArg (fun law => Space.Monad.Laws.embed grade
            (Space.Types.space (.product ty carried.store)) law)
            (Safe.Meaning.rename_at _ secondSafe' swapTop secondRenamed _ _
              (Sound.swapTop_at value store input))

private theorem branch_source {source : Ctx} {left right ty : Ty} {grade : Grade}
    (scrutinee : Val source (.sum left right)) (first : Code (left :: source) grade ty)
    (second : Code (right :: source) grade ty) (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (safe : Safe (Phrase.sumCases scrutinee first second) Measure.Set.univ)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment source))
    (held : (Space.Types.space (.sum left right)).Carrier)
    (scrutineeAt : Hom.comp (Safe.Meaning.meaning scrutinee scrutineeSafe) family = Hom.constant _ _ held) :
    Hom.comp (Safe.Meaning.meaning (Phrase.sumCases scrutinee first second) safe) family =
      Sum.elim (fun value => Hom.comp (Safe.Meaning.meaning first firstSafe) (Space.pair (Hom.constant _ _ value) family))
        (fun value => Hom.comp (Safe.Meaning.meaning second secondSafe) (Space.pair (Hom.constant _ _ value) family))
        held := by
  have reads : ∀ table, Safe.Meaning.meaning scrutinee scrutineeSafe (family table) = held :=
    fun table => congrArg (fun reading => reading table) scrutineeAt
  cases held with
  | inl value =>
      refine Hom.ext fun table => ?_
      change Safe.Meaning.meaning (Phrase.sumCases scrutinee first second) safe (family table) = _
      rw [Safe.Meaning.sumCases_everywhere _ _ _ safe scrutineeSafe firstSafe secondSafe,
        Space.Operations.sumCases_apply, reads table]
      rfl
  | inr value =>
      refine Hom.ext fun table => ?_
      change Safe.Meaning.meaning (Phrase.sumCases scrutinee first second) safe (family table) = _
      rw [Safe.Meaning.sumCases_everywhere _ _ _ safe scrutineeSafe firstSafe secondSafe,
        Space.Operations.sumCases_apply, reads table]
      rfl

theorem CodeSimulation.sumCases {source target : Ctx} {hole : Hole carried base source target}
    {left right ty passed : Ty} {grade : Grade} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed}
    {scrutinee : Val source (.sum left right)} {kept : Val target (.sum left right)}
    {first : Code (left :: source) grade ty} {second : Code (right :: source) grade ty}
    {first' : Code (PassedContext carried.store effect (left :: target)) grade (PassedResult carried.store effect passed)}
    {second' : Code (PassedContext carried.store effect (right :: target)) grade (PassedResult carried.store effect passed)}
    (found : PartialRenaming.renameOption scrutinee hole.drop = some kept)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (firstSafe' : Safe first' Measure.Set.univ) (secondSafe' : Safe second' Measure.Set.univ)
    (firstHolds : CodeSimulation model (.there left hole) effect latent mapped first first')
    (secondHolds : CodeSimulation model (.there right hole) effect latent mapped second second') :
    CodeSimulation model hole effect latent mapped (.sumCases scrutinee first second)
      (Evaluation.branch effect kept first' second') := by
  intro safe outSafe input admits store family related
  have scrutineeAt := Related.kept_meaning related found scrutineeSafe keptSafe
  have extendedRealize : ∀ {bound : Ty} (value : (Space.Types.space bound).Carrier),
      Sound.lowered (.there bound hole) (value, input) =
        Sound.lowered hole input :=
    fun {bound} value => Sound.lowered_there hole bound value input
  rw [code_run_iff, branch_run effect kept keptSafe first' second' firstSafe' secondSafe' outSafe input,
    branch_source scrutinee first second scrutineeSafe firstSafe secondSafe safe family _ scrutineeAt]
  clear scrutineeAt
  cases Safe.Meaning.meaning kept keptSafe input with
  | inl value =>
      have square := (code_run_iff _ _ effect latent mapped _ first' firstSafe' (value, input) store).mp
        (firstHolds firstSafe firstSafe' (value, input) (by rw [Sound.lowered_there]; exact admits) store (Space.pair (Hom.constant _ _ value) family)
          (by rw [extendedRealize]; exact Related.there value related))
      rw [extendedRealize] at square
      exact square
  | inr value =>
      have square := (code_run_iff _ _ effect latent mapped _ second' secondSafe' (value, input) store).mp
        (secondHolds secondSafe secondSafe' (value, input) (by rw [Sound.lowered_there]; exact admits) store (Space.pair (Hom.constant _ _ value) family)
          (by rw [extendedRealize]; exact Related.there value related))
      rw [extendedRealize] at square
      exact square

theorem valueBranch_at {target : Ctx} {left right ty : Ty} (effect : Effect)
    (scrutinee : Val target (.sum left right)) (scrutineeSafe : Safe scrutinee Measure.Set.univ)
    (first' : Evaluation carried.store effect (left :: target) ty)
    (second' : Evaluation carried.store effect (right :: target) ty)
    (firstSafe' : Execution.valueSafe effect first') (secondSafe' : Execution.valueSafe effect second')
    (outSafe : Execution.valueSafe effect (Evaluation.valueBranch effect scrutinee first' second'))
    (input : (Space.Types.environment target).Carrier) :
    Execution.valueAt effect (Evaluation.valueBranch effect scrutinee first' second') outSafe input =
      match Safe.Meaning.meaning scrutinee scrutineeSafe input with
      | .inl value => Execution.valueAt effect first' firstSafe' (value, input)
      | .inr value => Execution.valueAt effect second' secondSafe' (value, input) := by
  cases effect with
  | pure =>
      change Safe.Meaning.meaning (Phrase.valueSumCases scrutinee first' second') outSafe input = _
      rw [Safe.Values.valueSumCases_apply _ _ _ outSafe scrutineeSafe firstSafe' secondSafe',
        Space.Operations.sumCases_apply]
      cases Safe.Meaning.meaning scrutinee scrutineeSafe input <;> rfl
  | reads =>
      have firstRenamed : Safe (Phrase.rename first' (swapTop (store := carried.store))) Measure.Set.univ :=
        Safe.rename _ _ firstSafe'
      have secondRenamed : Safe (Phrase.rename second' (swapTop (store := carried.store))) Measure.Set.univ :=
        Safe.rename _ _ secondSafe'
      have weakSafe : Safe (scrutinee.weaken carried.store) Measure.Set.univ :=
        Safe.rename _ _ scrutineeSafe
      refine Hom.ext fun store => ?_
      change Safe.Meaning.meaning (Phrase.sumCases (scrutinee.weaken carried.store)
          (Phrase.rename first' swapTop) (Phrase.rename second' swapTop)) outSafe (store, input) = _
      rw [Safe.Meaning.sumCases_everywhere _ _ _ outSafe weakSafe firstRenamed secondRenamed (store, input),
        Space.Operations.sumCases_apply, Safe.Meaning.weaken scrutinee scrutineeSafe]
      cases Safe.Meaning.meaning scrutinee scrutineeSafe input with
      | inl value =>
          exact Safe.Meaning.rename_at _ firstSafe' swapTop firstRenamed _ _
            (Sound.swapTop_at value store input)
      | inr value =>
          exact Safe.Meaning.rename_at _ secondSafe' swapTop secondRenamed _ _
            (Sound.swapTop_at value store input)

theorem ValueSimulation.valueSumCases {source target : Ctx} {hole : Hole carried base source target}
    {left right left' right' ty passed : Ty} {effect : Effect}
    {first : Latent Effect left} {second : Latent Effect right} {latent : Latent Effect ty}
    {firstMap : Latent.passing carried.store first = left'}
    {secondMap : Latent.passing carried.store second = right'}
    {mapped : Latent.passing carried.store latent = passed}
    {scrutinee : Val source (.sum left right)} {scrutinee' : Val target (.sum left' right')}
    {firstBranch : Val (left :: source) ty} {secondBranch : Val (right :: source) ty}
    {firstBranch' : Evaluation carried.store effect (left' :: target) passed}
    {secondBranch' : Evaluation carried.store effect (right' :: target) passed}
    (firstBinder : Binder hole first firstMap) (secondBinder : Binder hole second secondMap)
    (scrutineeSafe : Safe scrutinee Measure.Set.univ) (scrutineeSafe' : Safe scrutinee' Measure.Set.univ)
    (firstSafe : Safe firstBranch Measure.Set.univ) (secondSafe : Safe secondBranch Measure.Set.univ)
    (firstSafe' : Execution.valueSafe effect firstBranch')
    (secondSafe' : Execution.valueSafe effect secondBranch')
    (scrutineeHolds : ValueSimulation model hole .pure (first, second)
      (Evaluation.passing_sum first second firstMap secondMap) scrutinee scrutinee')
    (firstHolds : ValueSimulation model firstBinder.extended effect latent mapped
      firstBranch firstBranch')
    (secondHolds : ValueSimulation model secondBinder.extended effect latent mapped
      secondBranch secondBranch') :
    ValueSimulation model hole effect latent mapped
      (.valueSumCases scrutinee firstBranch secondBranch)
      (Evaluation.valueBranch effect scrutinee' firstBranch' secondBranch') := by
  cases firstMap
  cases secondMap
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have held : Values carried actualM world (.sum left right) (first, second)
      (Hom.comp (Safe.Meaning.meaning scrutinee scrutineeSafe) family)
      (Safe.Meaning.meaning scrutinee' scrutineeSafe' input) store :=
    scrutineeHolds scrutineeSafe scrutineeSafe' input admits store family related
  have sourceAt : ∀ table, Safe.Meaning.meaning (Phrase.valueSumCases scrutinee firstBranch secondBranch)
      safe (family table) =
        match Safe.Meaning.meaning scrutinee scrutineeSafe (family table) with
        | .inl value => Safe.Meaning.meaning firstBranch firstSafe (value, family table)
        | .inr value => Safe.Meaning.meaning secondBranch secondSafe (value, family table) := by
    intro table
    rw [Safe.Values.valueSumCases_apply _ _ _ safe scrutineeSafe firstSafe secondSafe]
    exact Space.Operations.sumCases_apply _ _ _ _
  rw [valueBranch_at effect scrutinee' scrutineeSafe' firstBranch' secondBranch' firstSafe' secondSafe'
    outSafe input]
  revert held
  cases Safe.Meaning.meaning scrutinee' scrutineeSafe' input with
  | inl value =>
      rintro ⟨payload, same, payloadHeld⟩
      have sourceSame : Hom.comp (Safe.Meaning.meaning (Phrase.valueSumCases scrutinee firstBranch
          secondBranch) safe) family =
          Hom.comp (Safe.Meaning.meaning firstBranch firstSafe) (Space.pair payload family) := by
        refine Hom.ext fun table => ?_
        have tagged := congrArg (fun reading => reading table) same
        change Safe.Meaning.meaning _ safe (family table) =
          Safe.Meaning.meaning firstBranch firstSafe (payload table, family table)
        rw [sourceAt table]
        change Safe.Meaning.meaning scrutinee scrutineeSafe (family table) = Sum.inl (payload table) at tagged
        rw [tagged]
      rw [sourceSame]
      have extended := Binder.related actualM world firstBinder payloadHeld related
      have square := firstHolds firstSafe firstSafe' (value, input) (by rw [Binder.lowered]; exact admits) store (Space.pair payload family)
        (by rw [Binder.lowered]; exact extended)
      rw [Binder.lowered] at square
      exact square
  | inr value =>
      rintro ⟨payload, same, payloadHeld⟩
      have sourceSame : Hom.comp (Safe.Meaning.meaning (Phrase.valueSumCases scrutinee firstBranch
          secondBranch) safe) family =
          Hom.comp (Safe.Meaning.meaning secondBranch secondSafe) (Space.pair payload family) := by
        refine Hom.ext fun table => ?_
        have tagged := congrArg (fun reading => reading table) same
        change Safe.Meaning.meaning _ safe (family table) =
          Safe.Meaning.meaning secondBranch secondSafe (payload table, family table)
        rw [sourceAt table]
        change Safe.Meaning.meaning scrutinee scrutineeSafe (family table) = Sum.inr (payload table) at tagged
        rw [tagged]
      rw [sourceSame]
      have extended := Binder.related actualM world secondBinder payloadHeld related
      have square := secondHolds secondSafe secondSafe' (value, input) (by rw [Binder.lowered]; exact admits) store (Space.pair payload family)
        (by rw [Binder.lowered]; exact extended)
      rw [Binder.lowered] at square
      exact square

theorem ValueSimulation.fold {source target : Ctx} {hole : Hole carried base source target}
    {children : Children} {fields : Fields children} {results results' : List Ty} {sort : Nat}
    {latents : Latents results}
    {passes : ∀ sort, Latent.passing carried.store (latents.get sort) = results'.getD sort .unit}
    {mapped : Latent.passing carried.store (Ty.algebraLatent fields latents) = Ty.algebra fields results'}
    {algebra : Val source (Ty.algebra fields results)} {tree : Val source (.data children fields sort)}
    {algebra' : Val target (Ty.algebra fields results')} {tree' : Val target (.data children fields sort)}
    (algebraHolds : ValueSimulation model hole .pure (Ty.algebraLatent fields latents) mapped
      algebra algebra')
    (treeHolds : ValueSimulation model hole .pure (Latent.fill .pure _)
      (Latent.passing_fill_pure carried.store _) tree tree') :
    ValueSimulation model hole .pure (latents.get sort) (passes sort)
      (Phrase.fold algebra tree ⟨rfl⟩) (Phrase.fold algebra' tree' ⟨rfl⟩) := by
  intro safe outSafe input admits store family related
  have algebraSafe := Safe.fold_algebra safe
  have treeSafe := Safe.fold_tree safe
  have algebraSafe' := Safe.fold_algebra outSafe
  have treeSafe' := Safe.fold_tree outSafe
  have algebraHeld := algebraHolds algebraSafe algebraSafe' input admits store family related
  have treeConstant := (V.pure _ _ _ _ store).mp (treeHolds treeSafe treeSafe' input admits store family related)
  have sourceSame : Hom.comp (Safe.Meaning.meaning (Phrase.fold algebra tree ⟨rfl⟩) safe) family =
      Hom.comp (Space.Data.fold fields results sort)
        (Space.pair (Hom.constant _ _ (Safe.Meaning.meaning tree' treeSafe' input))
          (Hom.comp (Safe.Meaning.meaning algebra algebraSafe) family)) := by
    refine Hom.ext fun table => ?_
    have treeAt := congrArg (fun reading => reading table) treeConstant
    change Safe.Meaning.meaning (Phrase.fold algebra tree ⟨rfl⟩) safe (family table) =
      Space.Data.fold fields results sort (Safe.Meaning.meaning tree' treeSafe' input,
        Safe.Meaning.meaning algebra algebraSafe (family table))
    change Safe.Meaning.meaning tree treeSafe (family table) = Safe.Meaning.meaning tree' treeSafe' input at treeAt
    rw [Safe.Rules.fold_apply _ _ safe algebraSafe treeSafe, treeAt]
  have targetSame : Safe.Meaning.meaning (Phrase.fold algebra' tree' ⟨rfl⟩) outSafe input =
      Space.Data.fold fields results' sort
        (Safe.Meaning.meaning tree' treeSafe' input, Safe.Meaning.meaning algebra' algebraSafe' input) :=
    Safe.Rules.fold_apply _ _ outSafe algebraSafe' treeSafe' input
  change V carried (model.realize (Sound.lowered hole input)) (model.world (Sound.lowered hole input)) (latents.get sort) (passes sort)
    (Hom.comp (Safe.Meaning.meaning (Phrase.fold algebra tree ⟨rfl⟩) safe) family)
    (Safe.Meaning.meaning (Phrase.fold algebra' tree' ⟨rfl⟩) outSafe input) store
  rw [sourceSame, targetSame]
  exact V.fold _ _ fields latents passes mapped _ _ store algebraHeld _

theorem CodeSimulation.foldM {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {element state passed : Ty} {latent : Latent Effect state}
    {mapped : Latent.passing carried.store latent = passed}
    {initial : Code source grade state} {step : Code (element :: state :: source) grade state}
    {rows : Val source (.list element)} {kept : Val target (.list element)}
    {initial' : Code (carried.store :: target) grade (.product passed carried.store)}
    {step' : Code (carried.store :: element :: passed :: target) grade (.product passed carried.store)}
    (binder : Binder hole latent mapped)
    (found : PartialRenaming.renameOption rows hole.drop = some kept)
    (rowsSafe : Safe rows Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (initialSafe' : Safe initial' Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (initialHolds : CodeSimulation model hole .reads latent mapped initial initial')
    (stepHolds : CodeSimulation model (.there element binder.extended) .reads latent mapped
      step step') :
    CodeSimulation model hole .reads latent mapped (.foldM initial step rows)
      (.foldM initial' (step'.subst foldSubst) (kept.weaken carried.store)) := by
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have loweredStep : ∀ (row : (Space.Types.space element).Carrier) (value' : (Space.Types.space passed).Carrier),
      Sound.lowered (.there element binder.extended) (row, (value', input)) = Sound.lowered hole input :=
    fun row value' => (Sound.lowered_there binder.extended element row (value', input)).trans
      (Binder.lowered binder value' input)
  have realizeStep : ∀ row value', model.realize (Sound.lowered (.there element binder.extended)
      (row, (value', input))) = actualM := fun row value' => congrArg model.realize (loweredStep row value')
  have worldStep : ∀ row value', model.world (Sound.lowered (.there element binder.extended)
      (row, (value', input))) = world := fun row value' => congrArg model.world (loweredStep row value')
  intro Observed continuation continuation' resumes
  exact Sound.foldM_family_values actualM world (V carried actualM world latent mapped) initial step rows initial' step'
    kept safe outSafe initialSafe stepSafe rowsSafe initialSafe' stepSafe' keptSafe family input store
    (Related.kept_meaning related found rowsSafe keptSafe)
    (initialHolds initialSafe initialSafe' input admits store family related)
    (fun row value value' later above valueRelated => by
      have extended : Related (V carried actualM world) (.there element binder.extended) later (row, (value', input))
          (Space.pair (Hom.constant _ _ row) (Space.pair value family)) :=
        Related.there row (Binder.related actualM world binder valueRelated
          (Related.mono world (V.mono actualM world) hole store later input family above related))
      rw [← realizeStep row value', ← worldStep row value']
      intro Observed continuation continuation' resumes
      exact stepHolds stepSafe stepSafe' (row, (value', input)) (by rw [loweredStep row value']; exact admits) later
        (Space.pair (Hom.constant _ _ row) (Space.pair value family))
        (by rw [realizeStep, worldStep]; exact extended) continuation continuation' resumes)
    continuation continuation' resumes

private theorem pure_sumRelation
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {state answer : Ty} {value : Hom (Sound.TableSpace carried) (Space.Types.space (.sum state answer))}
    {value' : (Space.Types.space (.sum state answer)).Carrier} {store : (Sound.StoreSpace carried.store).Carrier}
    (relates : V carried actualM world (Latent.fill .pure (.sum state answer))
      (Latent.passing_fill_pure carried.store (.sum state answer)) value value' store) :
    Simulate.sumRelation
      (V carried actualM world (Latent.fill .pure state) (Latent.passing_fill_pure carried.store state))
      (V carried actualM world (Latent.fill .pure answer) (Latent.passing_fill_pure carried.store answer))
      value value' store := by
  have same := (V.pure actualM world value value' store).mp relates
  subst same
  cases value' with
  | inl moved =>
      exact Or.inl ⟨Hom.constant _ _ moved, moved, rfl, Hom.ext fun _ => rfl,
        (V.pure actualM world _ moved store).mpr rfl⟩
  | inr done =>
      exact Or.inr ⟨Hom.constant _ _ done, done, rfl, Hom.ext fun _ => rfl,
        (V.pure actualM world _ done store).mpr rfl⟩

theorem CodeSimulation.stateFix {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {state answer : Ty} {initial : Val source state} {kept : Val target state}
    {step : Code (state :: source) grade (.sum state answer)}
    {step' : Code (carried.store :: state :: target) grade (.product (.sum state answer) carried.store)}
    (found : PartialRenaming.renameOption initial hole.drop = some kept)
    (initialSafe : Safe initial Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (stepSafe' : Safe step' Measure.Set.univ)
    (stepHolds : CodeSimulation model (.there state hole) .reads
      (Latent.fill .pure (.sum state answer)) (Latent.passing_fill_pure carried.store (.sum state answer))
      step step') :
    CodeSimulation model hole .reads (Latent.fill .pure answer)
      (Latent.passing_fill_pure carried.store answer) (Code.stateFix initial step)
      (Code.stateFix (.pair (kept.weaken carried.store) (.var .head)) (outcome step')) := by
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have realizeStep : ∀ (value' : (Space.Types.space state).Carrier),
      model.realize (Sound.lowered (.there state hole) (value', input)) = actualM :=
    fun value' => congrArg model.realize (Sound.lowered_there hole state value' input)
  have worldStep : ∀ (value' : (Space.Types.space state).Carrier),
      model.world (Sound.lowered (.there state hole) (value', input)) = world :=
    fun value' => congrArg model.world (Sound.lowered_there hole state value' input)
  intro Observed continuation continuation' resumes
  exact Sound.stateFix_family_values actualM world
    (V carried actualM world (Latent.fill .pure state) (Latent.passing_fill_pure carried.store state))
    (V carried actualM world (Latent.fill .pure answer) (Latent.passing_fill_pure carried.store answer))
    initial step kept step' safe outSafe initialSafe stepSafe keptSafe stepSafe' family input store
    ((V.pure actualM world _ _ store).mpr (Related.kept_meaning related found initialSafe keptSafe))
    (fun value value' later above valueRelated => by
      have same := (V.pure actualM world value value' later).mp valueRelated
      subst same
      have extended : Related (V carried actualM world) (.there state hole) later (value', input)
          (Space.pair (Hom.constant _ _ value') family) :=
        Related.there value' (Related.mono world (V.mono actualM world) hole store later input family above related)
      rw [← realizeStep value', ← worldStep value']
      intro Observed continuation continuation' resumes
      exact stepHolds stepSafe stepSafe' (value', input) (by rw [Sound.lowered_there]; exact admits) later
        (Space.pair (Hom.constant _ _ value') family)
        (by rw [realizeStep, worldStep]; exact extended) continuation continuation'
        (fun moved moved' state higher relates => resumes moved moved' state higher (pure_sumRelation _ _ relates)))
    continuation continuation' resumes

private theorem v_rankAgain_general
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {state answer state' sum' : Ty}
    {given : Latent Effect state} {inner : Latent Effect (.sum .unit answer)}
    (givenMap : Latent.passing carried.store given = state')
    (innerMap : Latent.passing carried.store inner = sum')
    (mapped : Latent.passing carried.store (ty := RankAgain state answer)
      (.pure, given, (.reads, inner)) =
      .arrow state' (.arrow carried.store (.thunk .prob (.product sum' carried.store))))
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (RankAgain state answer)))
    (target : (Space.Types.space
      (.arrow state' (.arrow carried.store (.thunk .prob (.product sum' carried.store))))).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) :
    V carried actualM world (.pure, given, (.reads, inner)) mapped source target store ↔
      ∀ later, world.le store later →
        ∀ val val', V carried actualM world given givenMap val val' later →
          Simulate.Square Simulate.Observation.equal actualM world
            (V carried actualM world inner innerMap)
            (Hom.comp (Space.Monad.Laws.embed .prob _) (Values.applyFamily source val))
            (Hom.comp (Space.Monad.Laws.embed .prob _)
              ((show Hom (Space.Types.space state')
                  (Space.Types.space (.arrow carried.store
                    (.thunk .prob (.product sum' carried.store)))) from target) val'))
            later := by
  cases givenMap
  cases innerMap
  have proof : mapped = rfl := Subsingleton.elim _ _
  subst proof
  have unstable : Latent.stable (ty := .thunk .prob (.sum .unit answer)) (.reads, inner) ≠ true := by
    simp [Latent.stable]
  change Values carried actualM world (RankAgain state answer) (.pure, given, (.reads, inner))
    source target store ↔ _
  rw [Coercion.values_pureArrow_iff (argument := state) (answer := .thunk .prob (.sum .unit answer))
    actualM world given (.reads, inner) source target store]
  constructor
  · intro holds later above val val' valRel
    have thunkRel : Values carried actualM world (.thunk .prob (.sum .unit answer)) (.reads, inner)
        (Values.applyFamily source val)
        ((show Hom (Space.Types.space (Latent.passing carried.store given))
          (Space.Types.space (Latent.passing carried.store (ty := .thunk .prob (.sum .unit answer)) (.reads, inner)))
          from target) val')
        later := holds later above val val' valRel
    unfold Values Values.stableOr at thunkRel
    rw [dite_eq_right unstable] at thunkRel
    intro Observed continuation continuation' resumes
    exact thunkRel later (world.refl later) continuation continuation' resumes
  · intro holds later above val val' valRel
    unfold Values Values.stableOr
    rw [dite_eq_right unstable]
    intro future higher Observed continuation continuation' resumes
    exact holds future (world.trans above higher) val val'
      (V.mono actualM world given rfl val val' later future higher valRel)
      continuation continuation' resumes

private theorem v_rankAgain_iff
    (actualM : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {state answer : Ty}
    (source : Hom (Sound.TableSpace carried) (Space.Types.space (RankAgain state answer)))
    (target : (Space.Types.space
      (.arrow state (.arrow carried.store (.thunk .prob (.product (.sum .unit answer) carried.store))))).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) :
    V carried actualM world (rankAgainLatent state answer)
      (rankAgainPassing carried.store state answer) source target store ↔
      ∀ later, world.le store later →
        ∀ argVal : (Space.Types.space state).Carrier,
          Simulate.Square Simulate.Observation.equal actualM world
            (V carried actualM world (Latent.fill .pure (.sum .unit answer))
              (Latent.passing_fill_pure carried.store (.sum .unit answer)))
            (Hom.comp (Space.Monad.Laws.embed .prob _)
              (Values.applyFamily source (Hom.constant _ _ argVal)))
            (Hom.comp (Space.Monad.Laws.embed .prob _)
              ((show Hom (Space.Types.space state)
                  (Space.Types.space (.arrow carried.store
                    (.thunk .prob (.product (.sum .unit answer) carried.store)))) from target) argVal))
            later := by
  unfold rankAgainLatent
  rw [v_rankAgain_general actualM world (Latent.passing_fill_pure carried.store state)
    (Latent.passing_fill_pure carried.store (.sum .unit answer))
    (rankAgainPassing carried.store state answer)]
  constructor
  · intro holds later above argVal Observed continuation continuation' resumes
    exact holds later above (Hom.constant _ _ argVal) argVal
      ((V.pure actualM world _ argVal later).mpr rfl) continuation continuation' resumes
  · intro holds later above val val' valRel Observed continuation continuation' resumes
    have same := (V.pure actualM world val val' later).mp valRel
    subst same
    exact holds later above val' continuation continuation' resumes

theorem CodeSimulation.rankCall {source target : Ctx} {hole : Hole carried base source target}
    {state answer : Ty} {sourceVar : Var source (RankAgain state answer)}
    {targetVar : Var target (RankAgainCarried carried.store state answer)}
    {argument : Val source state} {argument' : Val target state}
    (varFound : Hole.RankVar hole sourceVar targetVar)
    (argFound : PartialRenaming.renameOption argument hole.drop = some argument')
    (argumentSafe : Safe argument Measure.Set.univ) (argumentSafe' : Safe argument' Measure.Set.univ) :
    CodeSimulation model hole .reads (Latent.fill .pure (.sum .unit answer))
      (Latent.passing_fill_pure carried.store (.sum .unit answer))
      (.force (.app (.var sourceVar) argument)) (callRankAgain targetVar argument') := by
  intro safe outSafe input _ store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  have handleRel := Related.rankVar varFound store input family related
  have argConst := Related.kept_meaning related argFound argumentSafe argumentSafe'
  have sourceSame : Hom.comp (Safe.Meaning.meaning (.force (.app (.var sourceVar) argument)) safe) family =
      Values.applyFamily (Hom.comp (Space.Types.lookup sourceVar) family)
        (Hom.constant _ _ (Safe.Meaning.meaning argument' argumentSafe' input)) := by
    rw [← argConst]
    refine Hom.ext fun table => ?_
    have appSafe := Safe.app (Safe.var sourceVar) argumentSafe
    change Safe.Meaning.meaning (.force (.app (.var sourceVar) argument)) safe (family table) = _
    rw [Safe.Values.force_apply _ safe appSafe,
      Safe.Values.app_apply _ _ appSafe (Safe.var sourceVar) argumentSafe,
      Safe.Values.var_apply]
    rfl
  have targetSame : Execution.codeAt .reads (callRankAgain targetVar argument') outSafe input =
      ((show Hom (Space.Types.space state)
          (Space.Types.space (.arrow carried.store
            (.thunk .prob (.product (.sum .unit answer) carried.store)))) from
        Safe.Meaning.meaning (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
          Sound.curriedRankAgain_safe (Space.Types.lookup targetVar input, ()))
        (Safe.Meaning.meaning argument' argumentSafe' input)) :=
    Hom.ext fun s => Sound.callRankAgain_eq_curried targetVar argument' argumentSafe' outSafe s input
  change Simulate.Square Simulate.Observation.equal actualM world _
    (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Safe.Meaning.meaning (.force (.app (.var sourceVar) argument)) safe) family))
    (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Execution.codeAt .reads (callRankAgain targetVar argument') outSafe input)) store
  rw [sourceSame, targetSame]
  intro Observed continuation continuation' resumes
  exact (v_rankAgain_iff actualM world _ _ store).mp handleRel store (world.refl store)
    (Safe.Meaning.meaning argument' argumentSafe' input) continuation continuation' resumes

theorem CodeSimulation.rankFix {source target : Ctx} {hole : Hole carried base source target}
    {state answer rankTy : Ty} {order : RankType rankTy} {rank : Val [state] rankTy}
    {initial : Val source state} {kept : Val target state}
    {body : Code (state :: RankAgain state answer :: source) .prob answer}
    {body' : Code (carried.store :: state :: RankAgainCarried carried.store state answer :: target) .prob
      (.product answer carried.store)}
    (found : PartialRenaming.renameOption initial hole.drop = some kept)
    (rankSafe : Safe rank Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (keptSafe : Safe kept Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (bodySafe' : Safe body' Measure.Set.univ)
    (bodyHolds : CodeSimulation model (.there state (.rankAgain state answer hole)) .reads
      (Latent.fill .pure answer) (Latent.passing_fill_pure carried.store answer) body body') :
    CodeSimulation model hole .reads (Latent.fill .pure answer)
      (Latent.passing_fill_pure carried.store answer)
      (Code.rankFix order rank initial body)
      (Code.rankFix order (rankPair rank) (.pair (kept.weaken carried.store) (.var .head))
        (body'.subst rankUnpair)) := by
  letI := Classical.propDecidable
  intro safe outSafe input admits store family related
  let actualM := model.realize (Sound.lowered hole input)
  let world := model.world (Sound.lowered hole input)
  let srcRankHom : Hom (Space.Types.space state) (Space.Types.space rankTy) :=
    Hom.comp (Safe.meaningOn rank Measure.Set.univ safe.rankFix_rank) (Safe.Region.closedState state)
  let srcBodyHom : Hom
      (Space.product (Space.Types.space state)
        (Space.product (Space.Types.space (RankAgain state answer))
          (Safe.Region.space (Measure.Set.univ : Safe.Region source))))
      (Space.Monad.laws .prob (Space.Types.space answer)) :=
    Hom.comp (Safe.meaningOn body _ safe.rankFix_body)
      (Safe.Region.foldMap (Measure.Set.univ : Safe.Region source) (RankAgain state answer) state)
  let tgtRankHom : Hom (Space.Types.space (.product state carried.store)) (Space.Types.space rankTy) :=
    Hom.comp (Safe.meaningOn (rankPair rank) Measure.Set.univ outSafe.rankFix_rank)
      (Safe.Region.closedState (.product state carried.store))
  let tgtBodyHom : Hom
      (Space.product (Space.Types.space (.product state carried.store))
        (Space.product (Space.Types.space (RankAgainCarried carried.store state answer))
          (Safe.Region.space (Measure.Set.univ : Safe.Region (carried.store :: target)))))
      (Space.Monad.laws .prob (Space.Types.space (.product answer carried.store))) :=
    Hom.comp (Safe.meaningOn (body'.subst rankUnpair) _ outSafe.rankFix_body)
      (Safe.Region.foldMap (Measure.Set.univ : Safe.Region (carried.store :: target))
        (RankAgainCarried carried.store state answer) (.product state carried.store))
  let entryPt : (Safe.Region.space (Measure.Set.univ : Safe.Region (carried.store :: target))).Carrier :=
    ⟨(store, input), trivial⟩
  let srcEnvHom : Hom (Sound.TableSpace carried) (Safe.Region.space (Measure.Set.univ : Safe.Region source)) :=
    Hom.comp (Safe.Region.everywhere source) family
  let srcStatesAt (s : (Space.Types.space state).Carrier) :
      Hom (Sound.TableSpace carried) (Space.Monad.laws .prob (Space.Types.space answer)) :=
    Hom.comp (Space.Ranking.rankFixStates order .prob srcRankHom srcBodyHom)
      (Space.pair (Hom.constant _ _ s) srcEnvHom)
  let tgtStatesAt (s : (Space.Types.space state).Carrier) :
      Hom (Sound.StoreSpace carried.store)
        (Space.Monad.laws .prob (Space.Types.space (.product answer carried.store))) :=
    Hom.comp (Space.Ranking.rankFixStates order .prob tgtRankHom tgtBodyHom)
      (Space.pair (Space.pairLeft _ _ s) (Hom.constant _ _ entryPt))
  have rankSame : ∀ s st, Space.Ranking.rankValue order tgtRankHom (s, st) =
      Space.Ranking.rankValue order srcRankHom s := by
    intro s st
    have leftEq : tgtRankHom (s, st) = Safe.Meaning.meaning (rankPair rank)
        (Sound.rankPair_safe rankSafe) ((s, st), ()) :=
      Safe.Meaning.meaningOn_eq_meaning (rankPair rank) (Sound.rankPair_safe rankSafe)
        outSafe.rankFix_rank (Safe.Region.closedState (.product state carried.store) (s, st))
    have rightEq : srcRankHom s = Safe.Meaning.meaning rank rankSafe (s, ()) :=
      Safe.Meaning.meaningOn_eq_meaning rank rankSafe safe.rankFix_rank
        (Safe.Region.closedState state s)
    show Space.Comparison.toAtomic order.key.firstOrder (tgtRankHom (s, st)) =
      Space.Comparison.toAtomic order.key.firstOrder (srcRankHom s)
    rw [leftEq, rightEq, Sound.rankPair_apply rank rankSafe (s, st)]
  have substSafe : Safe (body'.subst rankUnpair) Measure.Set.univ :=
    Safe.subst body' _ Sound.rankUnpair_safe bodySafe'
  have tgtBodyAt : ∀ s st handle,
      tgtBodyHom ((s, st), (handle, entryPt)) =
        Safe.Meaning.meaning body' bodySafe' (st, (s, (handle, input))) := by
    intro s st handle
    refine (Safe.Meaning.meaningOn_eq_meaning (body'.subst rankUnpair) substSafe outSafe.rankFix_body
      (Safe.Region.foldMap (Measure.Set.univ : Safe.Region (carried.store :: target))
        (RankAgainCarried carried.store state answer) (.product state carried.store)
        ((s, st), (handle, entryPt)))).trans ?_
    exact Safe.Meaning.subst_at body' bodySafe' rankUnpair Sound.rankUnpair_safe substSafe
      ((s, st), (handle, (store, input))) (st, (s, (handle, input)))
      (Sound.rankUnpair_at s st store handle input)
  have srcBodyAt : ∀ s handle table,
      srcBodyHom (s, (handle, srcEnvHom table)) =
        Safe.Meaning.meaning body bodySafe (s, (handle, family table)) :=
    fun s handle table =>
      Safe.Meaning.meaningOn_eq_meaning body bodySafe safe.rankFix_body
        (Safe.Region.foldMap (Measure.Set.univ : Safe.Region source)
          (RankAgain state answer) state (s, (handle, srcEnvHom table)))
  have loweredStep : ∀ s handle,
      Sound.lowered (.there state (.rankAgain state answer hole)) (s, (handle, input)) =
        Sound.lowered hole input :=
    fun s handle =>
      (Sound.lowered_there (.rankAgain state answer hole) state s (handle, input)).trans
        (Sound.lowered_rankAgain hole state answer handle input)
  have statesSquare : ∀ level (current : (Space.Types.space state).Carrier),
      Space.Ranking.rankValue order srcRankHom current = level →
      ∀ later, world.le store later →
        Simulate.Square Simulate.Observation.equal actualM world
          (V carried actualM world (Latent.fill .pure answer)
            (Latent.passing_fill_pure carried.store answer))
          (Hom.comp (Space.Monad.Laws.embed .prob _) (srcStatesAt current))
          (Hom.comp (Space.Monad.Laws.embed .prob _) (tgtStatesAt current))
          later := by
    intro level
    induction level using (order.order Carrier.Base.base).wf.induction with
    | _ level ih =>
      intro current located later above
      let srcMaskHom : Hom (Sound.TableSpace carried) (Space.Types.space (RankAgain state answer)) :=
        Hom.comp
          (Space.Ranking.rankMask order .prob answer srcRankHom
            (Hom.comp (Space.Ranking.wrapResult .prob answer)
              (Space.Ranking.rankFixStates order .prob srcRankHom srcBodyHom)))
          (Space.pair (Hom.constant _ _ current) srcEnvHom)
      let tgtMask : (Space.Types.space (RankAgainCarried carried.store state answer)).Carrier :=
        Space.Ranking.rankMask order .prob (.product answer carried.store) tgtRankHom
          (Hom.comp (Space.Ranking.wrapResult .prob (.product answer carried.store))
            (Space.Ranking.rankFixStates order .prob tgtRankHom tgtBodyHom))
          ((current, later), entryPt)
      have maskRel : V carried actualM world (rankAgainLatent state answer)
          (rankAgainPassing carried.store state answer) srcMaskHom
          (Safe.Meaning.meaning (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
            Sound.curriedRankAgain_safe (tgtMask, ())) later := by
        apply (v_rankAgain_iff actualM world _ _ later).mpr
        intro future higher argVal Observed
        by_cases descends : (order.order Carrier.Base.base).lt
            (Space.Ranking.rankValue order srcRankHom argVal)
            (Space.Ranking.rankValue order srcRankHom current)
        · have callIH : Simulate.Square Simulate.Observation.equal actualM world
              (V carried actualM world (Latent.fill .pure answer)
                (Latent.passing_fill_pure carried.store answer))
              (Hom.comp (Space.Monad.Laws.embed .prob _) (srcStatesAt argVal))
              (Hom.comp (Space.Monad.Laws.embed .prob _) (tgtStatesAt argVal))
              future :=
            fun c c' r => ih _ (located ▸ descends) argVal rfl future (world.trans above higher) c c' r
          have srcCallEq : Hom.comp (Space.Monad.Laws.embed .prob _)
              (Values.applyFamily srcMaskHom (Hom.constant _ _ argVal)) =
              SFinite.bindContext (Hom.comp (Space.Monad.Laws.embed .prob _) (srcStatesAt argVal))
                (Hom.comp (SFinite.unit _)
                  (Hom.comp (Space.inr (Space.Types.space .unit) (Space.Types.space answer))
                    (Space.second _ _))) := by
            refine Hom.ext fun table => ?_
            have maskAt : (srcMaskHom table) argVal =
                Space.Ranking.wrapResult .prob answer
                  (Space.Ranking.rankFixStates order .prob srcRankHom srcBodyHom
                    (argVal, srcEnvHom table)) :=
              Space.Ranking.rankMask_lt order .prob answer srcRankHom _ (srcEnvHom table) descends
            change SFinite.ofProbability ((srcMaskHom table) argVal) = _
            rw [maskAt]
            show SFinite.ofProbability (QuasiBorel.Probability.map _ _) = _
            rw [SFinite.ofProbability_map, SFinite.bindContext_apply]
            exact SFinite.bind_congr rfl fun _ => rfl
          let wrapTarget : Hom
              (Space.product (Space.Types.space answer) (Sound.StoreSpace carried.store))
              (SFinite.object
                (Space.product (Space.Types.space (.sum .unit answer))
                  (Sound.StoreSpace carried.store))) :=
            Hom.comp (SFinite.unit _)
              (Space.pair
                (Hom.comp (Space.inr (Space.Types.space .unit) (Space.Types.space answer))
                  (Space.first _ _))
                (Space.second _ _))
          have tgtCallAt : (Hom.comp (Space.Monad.Laws.embed .prob _)
              ((show Hom (Space.Types.space state)
                  (Space.Types.space (.arrow carried.store
                    (.thunk .prob (.product (.sum .unit answer) carried.store)))) from
                Safe.Meaning.meaning
                  (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
                  Sound.curriedRankAgain_safe (tgtMask, ())) argVal)) future =
              (Hom.comp (SFinite.extend wrapTarget)
                (Hom.comp (Space.Monad.Laws.embed .prob _) (tgtStatesAt argVal))) future := by
            have tgtDescends : (order.order Carrier.Base.base).lt
                (Space.Ranking.rankValue order tgtRankHom (argVal, future))
                (Space.Ranking.rankValue order tgtRankHom (current, later)) := by
              rwa [rankSame, rankSame]
            have maskAt : tgtMask (argVal, future) =
                Space.Ranking.wrapResult .prob (.product answer carried.store)
                  (Space.Ranking.rankFixStates order .prob tgtRankHom tgtBodyHom
                    ((argVal, future), entryPt)) :=
              Space.Ranking.rankMask_lt order .prob (.product answer carried.store)
                tgtRankHom _ entryPt tgtDescends
            change Space.Monad.Laws.embed .prob _
              (((Safe.Meaning.meaning curriedRankAgain Sound.curriedRankAgain_safe (tgtMask, ()))
                argVal) future) = _
            rw [Sound.curriedRankAgain_apply,
              Sound.callRankAgain_embed (target := [state, RankAgainCarried carried.store state answer])
                (.tail .head) (.var .head) (Safe.var _)]
            have varEq : Safe.Meaning.meaning
                (Phrase.var (.head : Var [state, RankAgainCarried carried.store state answer] state))
                (Safe.var _) (argVal, (tgtMask, ())) = argVal := Safe.Values.var_apply _ _ _
            have lookupEq : Space.Types.lookup
                (.tail .head : Var [state, RankAgainCarried carried.store state answer]
                  (RankAgainCarried carried.store state answer))
                (argVal, (tgtMask, ())) = tgtMask := rfl
            rw [varEq, lookupEq, maskAt]
            show SFinite.bind (SFinite.ofProbability (QuasiBorel.Probability.map _ _)) _ =
              SFinite.bind (SFinite.ofProbability _) wrapTarget
            rw [SFinite.ofProbability_map, SFinite.bind_map]
            refine SFinite.bind_congr rfl fun outcome => ?_
            exact Sound.callRankAgain_cases_apply
              (target := [state, RankAgainCarried carried.store state answer])
              future (argVal, (tgtMask, ())) (Sum.inr outcome)
          have boundSquare : Simulate.Square Simulate.Observation.equal actualM world
              (V carried actualM world (Latent.fill .pure (.sum .unit answer))
                (Latent.passing_fill_pure carried.store (.sum .unit answer)))
              (SFinite.bindContext (Hom.comp (Space.Monad.Laws.embed .prob _) (srcStatesAt argVal))
                (Hom.comp (SFinite.unit _)
                  (Hom.comp (Space.inr (Space.Types.space .unit) (Space.Types.space answer))
                    (Space.second _ _))))
              (Hom.comp (SFinite.extend wrapTarget)
                (Hom.comp (Space.Monad.Laws.embed .prob _) (tgtStatesAt argVal)))
              future :=
            Simulate.Square.bind callIH fun val val' afterStore _ valRel => by
              have same := (V.pure actualM world val val' afterStore).mp valRel
              subst same
              let wrapped : (Space.Types.space (.sum .unit answer)).Carrier := Sum.inr val'
              have retSquare : Simulate.Square Simulate.Observation.equal actualM world
                  (V carried actualM world (Latent.fill .pure (.sum .unit answer))
                    (Latent.passing_fill_pure carried.store (.sum .unit answer)))
                  (Hom.comp (SFinite.unit _)
                    (Hom.constant _ (Space.Types.space (.sum .unit answer)) wrapped))
                  (Hom.comp (SFinite.unit _)
                    (Space.pairLeft (Space.Types.space (.sum .unit answer))
                      (Sound.StoreSpace carried.store) wrapped))
                  afterStore :=
                Simulate.Square.ret ((V.pure actualM world _ wrapped afterStore).mpr rfl)
              intro Observed continuation continuation' resumes
              exact retSquare continuation continuation' resumes
          rw [srcCallEq]
          intro continuation continuation' resumes
          have run := boundSquare continuation continuation' resumes
          unfold Simulate.targetRun at run ⊢
          rwa [tgtCallAt]
        · let blankAns : (Space.Types.space (.sum .unit answer)).Carrier := Sum.inl ()
          have srcBlockedEq : Hom.comp (Space.Monad.Laws.embed .prob _)
              (Values.applyFamily srcMaskHom (Hom.constant _ _ argVal)) =
              Hom.comp (SFinite.unit _)
                (Hom.constant _ (Space.Types.space (.sum .unit answer)) blankAns) := by
            refine Hom.ext fun table => ?_
            have maskAt : (srcMaskHom table) argVal = Space.Ranking.blankLaw .prob answer :=
              Space.Ranking.rankMask_not_lt order .prob answer srcRankHom _ (srcEnvHom table) descends
            change Space.Monad.Laws.embed .prob _ ((srcMaskHom table) argVal) = _
            rw [maskAt]
            exact Space.Laws.embed_unit
              (domain := Space.Types.space (.sum .unit answer)) .prob blankAns
          have tgtBlockedAt : (Hom.comp (Space.Monad.Laws.embed .prob _)
              ((show Hom (Space.Types.space state)
                  (Space.Types.space (.arrow carried.store
                    (.thunk .prob (.product (.sum .unit answer) carried.store)))) from
                Safe.Meaning.meaning
                  (curriedRankAgain (store := carried.store) (state := state) (answer := answer))
                  Sound.curriedRankAgain_safe (tgtMask, ())) argVal)) future =
              (Hom.comp (SFinite.unit _)
                (Space.pairLeft (Space.Types.space (.sum .unit answer))
                  (Sound.StoreSpace carried.store) blankAns)) future := by
            have tgtBlocked : ¬ (order.order Carrier.Base.base).lt
                (Space.Ranking.rankValue order tgtRankHom (argVal, future))
                (Space.Ranking.rankValue order tgtRankHom (current, later)) := by
              rwa [rankSame, rankSame]
            have maskAt : tgtMask (argVal, future) =
                Space.Ranking.blankLaw .prob (.product answer carried.store) :=
              Space.Ranking.rankMask_not_lt order .prob (.product answer carried.store)
                tgtRankHom _ entryPt tgtBlocked
            change Space.Monad.Laws.embed .prob _
              (((Safe.Meaning.meaning curriedRankAgain Sound.curriedRankAgain_safe (tgtMask, ()))
                argVal) future) = _
            rw [Sound.curriedRankAgain_apply,
              Sound.callRankAgain_embed (target := [state, RankAgainCarried carried.store state answer])
                (.tail .head) (.var .head) (Safe.var _)]
            have varEq : Safe.Meaning.meaning
                (Phrase.var (.head : Var [state, RankAgainCarried carried.store state answer] state))
                (Safe.var _) (argVal, (tgtMask, ())) = argVal := Safe.Values.var_apply _ _ _
            have lookupEq : Space.Types.lookup
                (.tail .head : Var [state, RankAgainCarried carried.store state answer]
                  (RankAgainCarried carried.store state answer))
                (argVal, (tgtMask, ())) = tgtMask := rfl
            rw [varEq, lookupEq, maskAt, Space.Ranking.blankLaw,
              Space.Laws.embed_unit
                (domain := Space.Types.space (.sum .unit (.product answer carried.store)))
                .prob (Sum.inl () : (Space.Types.space (.sum .unit (.product answer carried.store))).Carrier)]
            refine (SFinite.pure_bind
              (domain := Space.Types.space (.sum .unit (.product answer carried.store))) _ _).trans ?_
            exact Sound.callRankAgain_cases_apply
              (target := [state, RankAgainCarried carried.store state answer])
              future (argVal, (tgtMask, ())) (Sum.inl ())
          have retSquare : Simulate.Square Simulate.Observation.equal actualM world
              (V carried actualM world (Latent.fill .pure (.sum .unit answer))
                (Latent.passing_fill_pure carried.store (.sum .unit answer)))
              (Hom.comp (SFinite.unit _)
                (Hom.constant _ (Space.Types.space (.sum .unit answer)) blankAns))
              (Hom.comp (SFinite.unit _)
                (Space.pairLeft (Space.Types.space (.sum .unit answer))
                  (Sound.StoreSpace carried.store) blankAns))
              future :=
            Simulate.Square.ret ((V.pure actualM world _ blankAns future).mpr rfl)
          rw [srcBlockedEq]
          intro continuation continuation' resumes
          have run := retSquare continuation continuation' resumes
          unfold Simulate.targetRun at run ⊢
          rwa [tgtBlockedAt]
      have extended : Related (V carried actualM world)
          (.there state (.rankAgain state answer hole)) later (current, (tgtMask, input))
          (Space.pair (Hom.constant _ _ current) (Space.pair srcMaskHom family)) :=
        Related.there current (Related.rankAgain maskRel
          (Related.mono world (V.mono actualM world) hole store later input family above related))
      have stepSquare : Execution.CodeSquare actualM world .reads (Latent.fill .pure answer)
          (Latent.passing_fill_pure carried.store answer)
          (Hom.comp (Safe.Meaning.meaning body bodySafe)
            (Space.pair (Hom.constant _ _ current) (Space.pair srcMaskHom family)))
          (Execution.codeAt .reads body' bodySafe' (current, (tgtMask, input))) later := by
        have realizeStep : model.realize (Sound.lowered (.there state (.rankAgain state answer hole))
            (current, (tgtMask, input))) = actualM :=
          congrArg model.realize (loweredStep current tgtMask)
        have worldStep : model.world (Sound.lowered (.there state (.rankAgain state answer hole))
            (current, (tgtMask, input))) = world :=
          congrArg model.world (loweredStep current tgtMask)
        rw [← realizeStep, ← worldStep]
        intro Observed continuation continuation' resumes
        exact bodyHolds bodySafe bodySafe' (current, (tgtMask, input))
          (by rw [loweredStep]; exact admits) later
          (Space.pair (Hom.constant _ _ current) (Space.pair srcMaskHom family))
          (by rw [realizeStep, worldStep]; exact extended) continuation continuation' resumes
      have srcUnfold : srcStatesAt current =
          Hom.comp (Safe.Meaning.meaning body bodySafe)
            (Space.pair (Hom.constant _ _ current) (Space.pair srcMaskHom family)) := by
        refine Hom.ext fun table => ?_
        change Space.Ranking.rankFixStates order .prob srcRankHom srcBodyHom
          (current, srcEnvHom table) = _
        rw [Space.Ranking.rankFixStates_unfold]
        exact srcBodyAt current (srcMaskHom table) table
      have tgtUnfoldAt : (Hom.comp (Space.Monad.Laws.embed .prob _) (tgtStatesAt current)) later =
          (Hom.comp (Space.Monad.Laws.embed .prob _)
            (Execution.codeAt .reads body' bodySafe' (current, (tgtMask, input)))) later := by
        apply congrArg (Space.Monad.Laws.embed .prob _).toFun
        change Space.Ranking.rankFixStates order .prob tgtRankHom tgtBodyHom
          ((current, later), entryPt) = Safe.Meaning.meaning body' bodySafe'
          (later, (current, (tgtMask, input)))
        rw [Space.Ranking.rankFixStates_unfold]
        exact tgtBodyAt current later tgtMask
      rw [srcUnfold]
      intro Observed continuation continuation' resumes
      have run := stepSquare continuation continuation' resumes
      unfold Simulate.targetRun at run ⊢
      rwa [tgtUnfoldAt]
  let initVal := Safe.Meaning.meaning kept keptSafe input
  have initConst := Related.kept_meaning related found initialSafe keptSafe
  have srcRoot : Hom.comp (Safe.Meaning.meaning (Code.rankFix order rank initial body) safe) family =
      srcStatesAt initVal := by
    refine Hom.ext fun table => ?_
    have tableInit : Safe.Meaning.meaning initial initialSafe (family table) = initVal :=
      congrArg (fun f => f table) initConst
    let pt := srcEnvHom table
    refine (Safe.Meaning.meaningOn_eq_meaning _ safe safe pt).symm.trans ?_
    rw [Safe.rankFixOn_apply, Space.Ranking.rankFixValue_apply]
    have initOnEq : Safe.meaningOn initial Measure.Set.univ safe.rankFix_init pt = initVal :=
      (Safe.Meaning.meaningOn_eq_meaning initial initialSafe safe.rankFix_init pt).trans tableInit
    rw [initOnEq]
    rfl
  have tgtRootAt : (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Execution.codeAt .reads
        (Code.rankFix order (rankPair rank) (.pair (kept.weaken carried.store) (.var .head))
          (body'.subst rankUnpair))
        outSafe input)) store =
      (Hom.comp (Space.Monad.Laws.embed .prob _) (tgtStatesAt initVal)) store := by
    apply congrArg (Space.Monad.Laws.embed .prob _).toFun
    change Safe.Meaning.meaning _ outSafe (store, input) =
      Space.Ranking.rankFixStates order .prob tgtRankHom tgtBodyHom ((initVal, store), entryPt)
    refine (Safe.Meaning.meaningOn_eq_meaning _ outSafe outSafe entryPt).symm.trans ?_
    rw [Safe.rankFixOn_apply, Space.Ranking.rankFixValue_apply]
    have weakSafe : Safe (kept.weaken carried.store) Measure.Set.univ := Safe.rename _ _ keptSafe
    have pairSafe := Safe.pair weakSafe (Safe.var (.head : Var (carried.store :: target) carried.store))
    have initOnEq : Safe.meaningOn (.pair (kept.weaken carried.store) (.var .head))
        Measure.Set.univ outSafe.rankFix_init entryPt = (initVal, store) := by
      refine (Safe.Meaning.meaningOn_eq_meaning _ pairSafe outSafe.rankFix_init entryPt).trans ?_
      rw [Safe.Rules.pair_apply _ _ pairSafe weakSafe (Safe.var _),
        Safe.Meaning.weaken kept keptSafe weakSafe, Safe.Values.var_apply]
      rfl
    rw [initOnEq]
    rfl
  change Simulate.Square Simulate.Observation.equal actualM world _
    (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Safe.Meaning.meaning (Code.rankFix order rank initial body) safe) family))
    (Hom.comp (Space.Monad.Laws.embed .prob _)
      (Execution.codeAt .reads _ outSafe input)) store
  rw [srcRoot]
  intro Observed continuation continuation' resumes
  have run := statesSquare _ initVal rfl store (world.refl store) continuation continuation' resumes
  unfold Simulate.targetRun at run ⊢
  rwa [tgtRootAt]

/-- A reader is sound for a model when each read it emits simulates the read of
the table it translates. -/
def Reads (reader : Reader carried base) : Prop :=
  ∀ {source target : Ctx} {hole : Hole carried base source target}
    {key : Val source carried.key} {key' : Val target carried.key},
    PartialRenaming.renameOption key hole.drop = some key' →
    Safe key Measure.Set.univ → Safe key' Measure.Set.univ →
    ValueSimulation model hole .reads (Latent.fill .pure carried.answer)
      (Latent.passing_fill_pure carried.store carried.answer) (readAt hole key) (reader hole key')

attribute [local irreducible] CodeSimulation ValueSimulation

variable {model} in

theorem fundamentalWith {reader : Option (Reader carried base)}
    (reads : ∀ r, reader = some r → Reads model r)
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val) :
    (∀ {source target : Ctx} (hole : Hole carried base source target) {grade : Grade} {ty passed : Ty}
      (effect : Effect) (latent : Latent Effect ty) (mapped : Latent.passing carried.store latent = passed)
      (code : Code source grade ty)
      (out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)),
      TranslatesAtWith reader hole effect latent mapped code out →
        CodeSimulation model hole effect latent mapped code out) ∧
    (∀ {source target : Ctx} (hole : Hole carried base source target) {ty passed : Ty}
      (effect : Effect) (latent : Latent Effect ty) (mapped : Latent.passing carried.store latent = passed)
      (value : Val source ty) (out : Evaluation carried.store effect target passed),
      TranslatesValWith reader hole effect latent mapped value out →
        ValueSimulation model hole effect latent mapped value out) := by
  refine ⟨(fun {source target} hole {grade} {ty passed} effect latent mapped code out derivation => ?_),
    (fun {source target} hole {ty passed} effect latent mapped value out derivation => ?_)⟩
  all_goals
    first
    | apply TranslatesAtWith.rec
        (motive_1 := fun {_ _} hole {_} {_ _} effect latent mapped code out _ =>
          CodeSimulation model hole effect latent mapped code out)
        (motive_2 := fun {_ _} hole {_ _} effect latent mapped value out _ =>
          ValueSimulation model hole effect latent mapped value out)
        (t := derivation)
    | apply TranslatesValWith.rec
        (motive_1 := fun {_ _} hole {_} {_ _} effect latent mapped code out _ =>
          CodeSimulation model hole effect latent mapped code out)
        (motive_2 := fun {_ _} hole {_ _} effect latent mapped value out _ =>
          ValueSimulation model hole effect latent mapped value out)
        (t := derivation)
  all_goals
    intros
    try solve_by_elim [CodeSimulation.kept model, CodeSimulation.ret model,
      CodeSimulation.raise model, CodeSimulation.rewrite model,
      CodeSimulation.bind model, CodeSimulation.lift model,
      CodeSimulation.promote model, CodeSimulation.total model normalized, CodeSimulation.bindValue model,
      CodeSimulation.force model, CodeSimulation.rankCall model,
      ValueSimulation.kept model,
      ValueSimulation.var model,
      ValueSimulation.raise model, ValueSimulation.returning model,
      ValueSimulation.rewrite model,
      ValueSimulation.coerce model, ValueSimulation.bind model,
      ValueSimulation.pair model, ValueSimulation.projectFirst model,
      ValueSimulation.projectSecond model, ValueSimulation.app model,
      ValueSimulation.lam model, ValueSimulation.thunk model,
      ValueSimulation.valueSumCases model, ValueSimulation.fold model]
  all_goals
    first
    | rename_i r hasReader _ _ _ _ _ found keySafe keySafe'
      exact reads r hasReader found keySafe keySafe'
    | rename_i firstBinder secondBinder scrutineeSafe scrutineeSafe' firstSafe secondSafe firstSafe' secondSafe'
        _ _ _ scrutineeHolds firstHolds secondHolds
      exact ValueSimulation.valueSumCases model firstBinder secondBinder scrutineeSafe
        scrutineeSafe' firstSafe secondSafe firstSafe' secondSafe' scrutineeHolds firstHolds secondHolds
    | rename_i found scrutineeSafe keptSafe firstSafe secondSafe firstSafe' secondSafe' _ _ firstHolds secondHolds
      exact CodeSimulation.sumCases model found scrutineeSafe keptSafe firstSafe secondSafe
        firstSafe' secondSafe' firstHolds secondHolds
    | rename_i binder found rowsSafe keptSafe initialSafe stepSafe initialSafe' stepSafe' _ _ initialHolds stepHolds
      exact CodeSimulation.foldM model binder found rowsSafe keptSafe initialSafe stepSafe
        initialSafe' stepSafe' initialHolds stepHolds
    | rename_i found rankSafe initialSafe keptSafe bodySafe bodySafe' _ bodyHolds
      exact CodeSimulation.rankFix model found rankSafe initialSafe keptSafe bodySafe bodySafe' bodyHolds
    | rename_i found initialSafe keptSafe stepSafe stepSafe' _ stepHolds
      exact CodeSimulation.stateFix model found initialSafe keptSafe stepSafe stepSafe' stepHolds
    | skip
  all_goals
    rename_i binder firstSafe restSafe firstSafe' restSafe' firstDerivation restDerivation firstHolds restHolds
    first
    | exact CodeSimulation.bind model binder firstSafe restSafe firstSafe' restSafe' firstHolds restHolds
    | exact CodeSimulation.bindValue model binder firstSafe restSafe firstSafe' restSafe' firstHolds restHolds
    | exact ValueSimulation.bind model binder firstSafe restSafe firstSafe' restSafe' firstHolds restHolds

variable {model} in
theorem fundamental (reads : Reads model reader)
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val) :
    (∀ {source target : Ctx} (hole : Hole carried base source target) {grade : Grade} {ty passed : Ty}
      (effect : Effect) (latent : Latent Effect ty) (mapped : Latent.passing carried.store latent = passed)
      (code : Code source grade ty)
      (out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)),
      TranslatesAt reader hole effect latent mapped code out →
        CodeSimulation model hole effect latent mapped code out) ∧
    (∀ {source target : Ctx} (hole : Hole carried base source target) {ty passed : Ty}
      (effect : Effect) (latent : Latent Effect ty) (mapped : Latent.passing carried.store latent = passed)
      (value : Val source ty) (out : Evaluation carried.store effect target passed),
      TranslatesVal reader hole effect latent mapped value out →
        ValueSimulation model hole effect latent mapped value out) :=
  fundamentalWith (model := model) (fun _ eq => by cases eq; exact reads) normalized

theorem code_fundamental_noRead
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val)
    {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {ty passed : Ty} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed} {code : Code source grade ty}
    {out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)}
    (derivation : TranslatesAtWith (base := base) none hole effect latent mapped code out) :
    CodeSimulation model hole effect latent mapped code out :=
  (fundamentalWith (model := model) (fun _ eq => by cases eq) normalized).1 hole effect latent mapped code out derivation

theorem code_fundamental (reads : Reads model reader)
    (normalized : ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val)
    {source target : Ctx} {hole : Hole carried base source target}
    {grade : Grade} {ty passed : Ty} {effect : Effect} {latent : Latent Effect ty}
    {mapped : Latent.passing carried.store latent = passed} {code : Code source grade ty}
    {out : Code (PassedContext carried.store effect target) grade (PassedResult carried.store effect passed)}
    (derivation : TranslatesAt reader hole effect latent mapped code out) :
    CodeSimulation model hole effect latent mapped code out :=
  (fundamental reads normalized).1 hole effect latent mapped code out derivation

/-- A reader whose table, wherever its guard holds, a model reads that admits
every environment and realizes every store as a probability law: a promotion
it translates on a hole with no reading position is safe by its square. -/
def Total (reader : Reader carried base) (guard : Prop) : Prop :=
  guard → ∃ model : Model carried base, Reads model reader ∧ (∀ environment, model.admits environment) ∧
    ∀ environment store, Measure.Measure.IsProbability (model.realize environment store).val

/-- A total reader's promoted translation on a hole with no reading position is
safe everywhere, given its inner derivation and the source's safety. -/
theorem Total.promote_safe {guard : Prop} (total : Total reader guard) (guarded : guard)
    {source target : Ctx} {hole : Hole carried base source target} (uniform : hole.uniform = true)
    {ty passed : Ty} {latent : Latent Effect ty} {mapped : Latent.passing carried.store latent = passed}
    {code : Code source .sfin ty}
    {out : Code (PassedContext carried.store .reads target) .sfin (PassedResult carried.store .reads passed)}
    (derivation : TranslatesAt reader hole .reads latent mapped code out)
    (safe : Safe (Code.promote code) Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
    Safe (Code.promote out) Measure.Set.univ :=
  let ⟨model, reads, admitted, normalized⟩ := total guarded
  CodeSimulation.promote_safe model normalized admitted uniform (code_fundamental model reads normalized derivation) safe outSafe

end RePPL.Ch.Meaning.Memo.Translate.Typed
