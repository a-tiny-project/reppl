module

public import RePPL.Ch.Meaning.Memo.Translate.Values

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

namespace Execution

variable {carried : Carried} {storeTy : Ty}

@[implicit_reducible] def ValueTarget (storeTy : Ty) : Effect → Ty → Type
  | .pure, ty => (Space.Types.space ty).Carrier
  | .reads, ty => Hom (Sound.StoreSpace storeTy)
      (Space.Monad.laws .prob (Space.Types.space (.product ty storeTy)))

@[implicit_reducible] def CodeTarget (storeTy : Ty) (grade : Grade) : Effect → Ty → Type
  | .pure, ty => (Space.Monad.laws grade (Space.Types.space ty)).Carrier
  | .reads, ty => Hom (Sound.StoreSpace storeTy)
      (Space.Monad.laws grade (Space.Types.space (.product ty storeTy)))

def ValueSquare
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {ty passed : Ty} (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty)) :
    ValueTarget carried.store effect passed → (Sound.StoreSpace carried.store).Carrier → Prop :=
  match effect with
  | .pure => fun target store => V carried realize world latent mapped source target store
  | .reads => fun target store => Simulate.Square Simulate.Observation.equal realize world
      (V carried realize world latent mapped) (Hom.comp (SFinite.unit _) source)
      (Hom.comp (Space.Monad.Laws.embed .prob _) target) store

def EffectSquare {Value Value' : Space.{0, 0} SFinite.realSource}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (effect : Effect)
    (values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop)
    (source : Hom (Sound.TableSpace carried) (SFinite.object Value))
    (target : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store))))
    (start : (Sound.StoreSpace carried.store).Carrier) : Prop :=
  match effect with
  | .pure => PureSquare world values source target start
  | .reads => Simulate.Square Simulate.Observation.equal realize world values source target start

theorem EffectSquare.bind {Value Value' Bound Bound' : Space.{0, 0} SFinite.realSource}
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (left right : Effect)
    {bound : Hom (Sound.TableSpace carried) Bound → Bound'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop}
    {first : Hom (Sound.TableSpace carried) (SFinite.object Bound)}
    {first' : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Bound' (Sound.StoreSpace carried.store)))}
    {rest : Hom (Space.product (Sound.TableSpace carried) Bound) (SFinite.object Value)}
    {rest' : Hom (Space.product Bound' (Sound.StoreSpace carried.store))
      (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store)))}
    {start : (Sound.StoreSpace carried.store).Carrier}
    (firstSquare : EffectSquare realize world left bound first first' start)
    (restSquare : ∀ value value' later, world.le start later → bound value value' later →
      EffectSquare realize world right values
        (Hom.comp rest (Space.pair (Hom.identity _) value))
        (Hom.comp rest' (Space.pairLeft Bound' (Sound.StoreSpace carried.store) value')) later) :
    EffectSquare realize world (left.join right) values
      (SFinite.bindContext first rest) (Hom.comp (SFinite.extend rest') first') start := by
  cases left <;> cases right
  · exact PureSquare.bind firstSquare restSquare
  · exact Simulate.Square.bind (firstSquare realize) restSquare
  · exact Simulate.Square.bind firstSquare
      (fun value value' later above related => restSquare value value' later above related realize)
  · exact Simulate.Square.bind firstSquare restSquare

def CodeSquare
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {grade : Grade} {ty passed : Ty} (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (source : Hom (Sound.TableSpace carried) (Space.Monad.laws grade (Space.Types.space ty))) :
    CodeTarget carried.store grade effect passed → (Sound.StoreSpace carried.store).Carrier → Prop :=
  match effect with
  | .pure => fun target store => PureSquare world (V carried realize world latent mapped)
      (Hom.comp (Space.Monad.Laws.embed grade _) source)
      (PureSquare.keepLaw ((Space.Monad.Laws.embed grade (Space.Types.space passed)).toFun target)) store
  | .reads => fun target store => Simulate.Square Simulate.Observation.equal realize world
      (V carried realize world latent mapped) (Hom.comp (Space.Monad.Laws.embed grade _) source)
      (Hom.comp (Space.Monad.Laws.embed grade _) target) store

noncomputable def returnTarget {passed : Ty} :
    (effect : Effect) → ValueTarget storeTy effect passed → CodeTarget storeTy .prob effect passed
  | .pure, target => Space.Monad.Laws.unit .prob _ target
  | .reads, target => target

theorem returned
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {ty passed : Ty} (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (source : Hom (Sound.TableSpace carried) (Space.Types.space ty))
    (target : ValueTarget carried.store effect passed) (store : (Sound.StoreSpace carried.store).Carrier)
    (related : ValueSquare realize world effect latent mapped source target store) :
    CodeSquare realize world effect latent mapped
      (Hom.comp (Space.Monad.Laws.unit .prob _) source) (returnTarget effect target) store := by
  have sourceSame : Hom.comp (Space.Monad.Laws.embed .prob _)
      (Hom.comp (Space.Monad.Laws.unit .prob _) source) = Hom.comp (SFinite.unit _) source := by
    exact Hom.ext fun table => Space.Laws.embed_unit .prob (source table)
  cases effect with
  | pure =>
      change PureSquare world (V carried realize world latent mapped)
        (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp (Space.Monad.Laws.unit .prob _) source))
        (PureSquare.keepLaw ((Space.Monad.Laws.embed .prob (Space.Types.space passed)).apply
          (Space.Monad.Laws.unit .prob _ target))) store
      rw [sourceSame, Space.Laws.embed_unit, PureSquare.keepLaw_pure]
      exact PureSquare.ret related
  | reads =>
      change Simulate.Square Simulate.Observation.equal realize world
        (V carried realize world latent mapped)
        (Hom.comp (Space.Monad.Laws.embed .prob _) (Hom.comp (Space.Monad.Laws.unit .prob _) source))
        (Hom.comp (Space.Monad.Laws.embed .prob _) target) store
      rw [sourceSame]
      exact related

theorem CodeSquare.constant
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {grade : Grade} {ty : Ty} (law : (Space.Monad.laws grade (Space.Types.space ty)).Carrier)
    (store : (Sound.StoreSpace carried.store).Carrier) :
    CodeSquare realize world .pure (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty)
      (Hom.constant _ _ law) law store := by
  change PureSquare world (V carried realize world (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty))
    (Hom.constant _ _ ((Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun law))
    (PureSquare.keepLaw ((Space.Monad.Laws.embed grade (Space.Types.space ty)).toFun law)) store
  intro observation
  exact Simulate.Square.draw (fun value => (V.pure realize world _ _ _).mpr rfl) _

def valueSafe {context : Ctx} {passed : Ty} :
    (effect : Effect) → Evaluation storeTy effect context passed → Prop
  | .pure, value => Safe value Measure.Set.univ
  | .reads, code => Safe code Measure.Set.univ

noncomputable def valueAt {context : Ctx} {passed : Ty} :
    (effect : Effect) → (value : Evaluation storeTy effect context passed) → valueSafe effect value →
      (Space.Types.environment context).Carrier → ValueTarget storeTy effect passed
  | .pure, value, safe, input => Safe.Meaning.meaning value safe input
  | .reads, code, safe, input =>
      Hom.comp (Safe.Meaning.meaning code safe)
        (Space.pair (Hom.identity _) (Hom.constant _ _ input))

noncomputable def codeAt {context : Ctx} {grade : Grade} {passed : Ty} :
    (effect : Effect) →
      (code : Code (PassedContext storeTy effect context) grade (PassedResult storeTy effect passed)) →
      Safe code Measure.Set.univ → (Space.Types.environment context).Carrier →
        CodeTarget storeTy grade effect passed
  | .pure, code, safe, input => Safe.Meaning.meaning code safe input
  | .reads, code, safe, input =>
      Hom.comp (Safe.Meaning.meaning code safe)
        (Space.pair (Hom.identity _) (Hom.constant _ _ input))

theorem returned_safe {context : Ctx} {passed : Ty}
    (effect : Effect) (value : Evaluation storeTy effect context passed)
    (safe : Safe (Evaluation.returned effect value) Measure.Set.univ) : valueSafe effect value := by
  cases effect with
  | pure => exact Safe.ret_value safe
  | reads => exact safe

theorem returned_at {context : Ctx} {passed : Ty}
    (effect : Effect) (value : Evaluation storeTy effect context passed) (valueSafe : valueSafe effect value)
    (safe : Safe (Evaluation.returned effect value) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    codeAt effect (Evaluation.returned effect value) safe input =
      returnTarget effect (valueAt effect value valueSafe input) := by
  cases effect with
  | pure => exact Safe.Rules.ret_everywhere_of value safe valueSafe input
  | reads => rfl

theorem returnCode
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {source target : Ctx} {ty passed : Ty} (effect : Effect) (latent : Latent Effect ty)
    (mapped : Latent.passing carried.store latent = passed)
    (value : Val source ty) (out : Evaluation carried.store effect target passed)
    (sourceSafe : Safe value Measure.Set.univ) (outSafe : valueSafe effect out)
    (safe : Safe (Code.ret value) Measure.Set.univ)
    (codeSafe : Safe (Evaluation.returned effect out) Measure.Set.univ)
    (input : (Space.Types.environment target).Carrier)
    (family : Hom (Sound.TableSpace carried) (Space.Types.environment source))
    (store : (Sound.StoreSpace carried.store).Carrier)
    (related : ValueSquare realize world effect latent mapped
      (Hom.comp (Safe.Meaning.meaning value sourceSafe) family) (valueAt effect out outSafe input) store) :
    CodeSquare realize world effect latent mapped (Hom.comp (Safe.Meaning.meaning (Code.ret value) safe) family)
      (codeAt effect (Evaluation.returned effect out) codeSafe input) store := by
  have sourceSame : Hom.comp (Safe.Meaning.meaning (Code.ret value) safe) family =
      Hom.comp (Space.Monad.Laws.unit .prob _) (Hom.comp (Safe.Meaning.meaning value sourceSafe) family) :=
    Hom.ext fun table => Safe.Rules.ret_everywhere_of value safe sourceSafe (family table)
  rw [sourceSame, returned_at effect out outSafe codeSafe input]
  exact returned realize world effect latent mapped _ _ store related

theorem var
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {base source target : Ctx} {hole : Hole carried base source target}
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    (related : Related (V carried realize world) hole store input family)
    {ty : Ty} (boundVar : Var source ty) (image : Hole.Image carried target ty)
    (found : hole.image? boundVar = some image) :
    ValueSquare realize world .pure image.latent image.mapped
      (Hom.comp (Space.Types.lookup boundVar) family)
      (Space.Types.lookup image.targetVar input) store :=
  Related.image realize world hole store input family related boundVar image found

theorem keptValue
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {base source target : Ctx} {hole : Hole carried base source target}
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    (related : Related (V carried realize world) hole store input family)
    {ty : Ty} {value : Val source ty} {out : Val target ty}
    (found : PartialRenaming.renameOption value hole.drop = some out)
    (safe : Safe value Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
    ValueSquare realize world .pure (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty)
      (Hom.comp (Safe.Meaning.meaning value safe) family)
      (Safe.Meaning.meaning out outSafe input) store :=
  (V.pure realize world _ _ _).mpr (Related.kept_meaning related found safe outSafe)

theorem keptCode
    (realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)))
    (world : Simulate.World (Sound.StoreSpace carried.store))
    {base source target : Ctx} {hole : Hole carried base source target}
    {store : (Sound.StoreSpace carried.store).Carrier}
    {input : (Space.Types.environment target).Carrier}
    {family : Hom (Sound.TableSpace carried) (Space.Types.environment source)}
    (related : Related (V carried realize world) hole store input family)
    {grade : Grade} {ty : Ty} {code : Code source grade ty} {out : Code target grade ty}
    (found : PartialRenaming.renameOption code hole.drop = some out)
    (safe : Safe code Measure.Set.univ) (outSafe : Safe out Measure.Set.univ) :
    CodeSquare realize world .pure (Latent.fill .pure ty) (Latent.passing_fill_pure carried.store ty)
      (Hom.comp (Safe.Meaning.meaning code safe) family)
      (Safe.Meaning.meaning out outSafe input) store := by
  rw [Related.kept_meaning related found safe outSafe]
  exact CodeSquare.constant realize world _ store

end Execution

end RePPL.Ch.Meaning.Memo.Translate
