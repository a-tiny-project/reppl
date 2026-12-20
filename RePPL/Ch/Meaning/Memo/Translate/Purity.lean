module

public import RePPL.Ch.Meaning.Memo.Translate.Relation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Memo.Translate

open Probability Probability.QuasiBorel
open Syntax.Core Syntax.Type Syntax.Binding

def PureSquare {carried : Carried} {Value Value' : Space.{0, 0} SFinite.realSource}
    (world : Simulate.World (Sound.StoreSpace carried.store))
    (values : Hom (Sound.TableSpace carried) Value → Value'.Carrier → (Sound.StoreSpace carried.store).Carrier → Prop)
    (source : Hom (Sound.TableSpace carried) (SFinite.object Value))
    (target : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store))))
    (start : (Sound.StoreSpace carried.store).Carrier) : Prop :=
  ∀ realize : Hom (Sound.StoreSpace carried.store) (SFinite.object (Sound.TableSpace carried)),
    Simulate.Square Simulate.Observation.equal realize world values source target start

namespace PureSquare

variable {carried : Carried} {Value Value' Bound Bound' : Space.{0, 0} SFinite.realSource}
  {world : Simulate.World (Sound.StoreSpace carried.store)}

noncomputable def keepLaw {storeTy : Ty} (law : SFinite.Law Value) :
    Hom (Sound.StoreSpace storeTy) (SFinite.object (Space.product Value (Sound.StoreSpace storeTy))) :=
  SFinite.bindContext (Hom.constant _ _ law)
    (Hom.comp (SFinite.unit _) (Space.swap _ _))

theorem keepLaw_pure {storeTy : Ty} (value : Value.Carrier) :
    keepLaw (storeTy := storeTy) (SFinite.pure Value value) =
      Hom.comp (SFinite.unit _) (Space.pairLeft Value (Sound.StoreSpace storeTy) value) := by
  refine Hom.ext fun store => ?_
  unfold keepLaw
  rw [SFinite.bindContext_apply]
  change SFinite.bind (SFinite.pure Value value) _ = SFinite.pure (Space.product Value (Sound.StoreSpace storeTy)) (value, store)
  rw [SFinite.pure_bind]
  rfl

theorem keepLaw_project {storeTy : Ty} (law : SFinite.Law Value) (store : (Sound.StoreSpace storeTy).Carrier) :
    SFinite.bind (keepLaw (storeTy := storeTy) law store)
      (Hom.comp (SFinite.unit Value) (Space.first Value (Sound.StoreSpace storeTy))) = law := by
  unfold keepLaw
  rw [SFinite.bindContext_apply, SFinite.bind_assoc]
  refine (SFinite.bind_congr rfl fun value => ?_).trans (SFinite.bind_unit law)
  show SFinite.bind (SFinite.pure (Space.product Value (Sound.StoreSpace storeTy)) (value, store)) _ = SFinite.pure Value value
  exact SFinite.pure_bind _ _

theorem ret {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier →
      (Sound.StoreSpace carried.store).Carrier → Prop}
    {value : Hom (Sound.TableSpace carried) Value} {value' : Value'.Carrier}
    {start : (Sound.StoreSpace carried.store).Carrier} (related : values value value' start) :
    PureSquare world values (Hom.comp (SFinite.unit Value) value)
      (Hom.comp (SFinite.unit _) (Space.pairLeft Value' (Sound.StoreSpace carried.store) value')) start := by
  intro realize
  exact Simulate.Square.ret related

theorem bind {bound : Hom (Sound.TableSpace carried) Bound → Bound'.Carrier →
      (Sound.StoreSpace carried.store).Carrier → Prop}
    {values : Hom (Sound.TableSpace carried) Value → Value'.Carrier →
      (Sound.StoreSpace carried.store).Carrier → Prop}
    {first : Hom (Sound.TableSpace carried) (SFinite.object Bound)}
    {first' : Hom (Sound.StoreSpace carried.store) (SFinite.object (Space.product Bound' (Sound.StoreSpace carried.store)))}
    {rest : Hom (Space.product (Sound.TableSpace carried) Bound) (SFinite.object Value)}
    {rest' : Hom (Space.product Bound' (Sound.StoreSpace carried.store))
      (SFinite.object (Space.product Value' (Sound.StoreSpace carried.store)))}
    {start : (Sound.StoreSpace carried.store).Carrier}
    (firstSquare : PureSquare world bound first first' start)
    (restSquare : ∀ value value' later, world.le start later → bound value value' later →
      PureSquare world values
        (Hom.comp rest (Space.pair (Hom.identity _) value))
        (Hom.comp rest' (Space.pairLeft Bound' (Sound.StoreSpace carried.store) value')) later) :
    PureSquare world values (SFinite.bindContext first rest) (Hom.comp (SFinite.extend rest') first') start := by
  intro realize
  exact Simulate.Square.bind (firstSquare realize)
    (fun value value' later above related => restSquare value value' later above related realize)

theorem constant {grade : Grade}
    {source : Hom (Sound.TableSpace carried) (Space.Monad.laws grade Value)}
    {target : (Space.Monad.laws grade Value).Carrier} {start : (Sound.StoreSpace carried.store).Carrier}
    (square : PureSquare world (Simulate.Realizes (Space.first Value (Sound.TableSpace carried)))
      (Hom.comp (Space.Monad.Laws.embed grade Value) source)
      (keepLaw (Space.Monad.Laws.embed grade Value target)) start) :
    source = Hom.constant _ _ target := by
  refine Hom.ext fun table => ?_
  apply Space.Monad.Laws.embed_injective grade Value
  have law : SFinite.bind (SFinite.pure (Sound.TableSpace carried) table)
        (Hom.comp (Space.Monad.Laws.embed grade Value) source) =
      SFinite.bind (keepLaw (storeTy := carried.store) (Space.Monad.Laws.embed grade Value target) start)
        (Hom.comp (SFinite.unit Value) (Space.first Value (Sound.StoreSpace carried.store))) :=
    Simulate.Square.law (fun _ => SFinite.pure_probability _ table)
      (square (Hom.constant _ _ (SFinite.pure _ table)))
  rw [SFinite.pure_bind] at law
  exact law.trans (keepLaw_project _ start)

end PureSquare

end RePPL.Ch.Meaning.Memo.Translate
