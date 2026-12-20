module

public import RePPL.Ch.Meaning.Simulate.Deterministic
public import RePPL.Ch.Meaning.Simulate.Least

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Simulate.Deterministic

open Probability Probability.QuasiBorel

variable {Loop Loop' Value Value' : Space.{0, 0} SFinite.realSource}

noncomputable def familySource (family : SFinite.FamilyHom Loop Value) :
    SFinite.FamilyHom (Space.product Loop Hidden) Value :=
  Hom.comp family (Space.first Loop Hidden)

noncomputable def familyTarget (family : SFinite.FamilyHom Loop' Value') :
    SFinite.FamilyHom (Space.product Loop' Hidden) (Space.product Value' Hidden) :=
  Hom.comp (SFinite.map (Space.pair (Hom.identity Value') (Hom.constant Value' Hidden ())))
    (Hom.comp family (Space.first Loop' Hidden))

def FamilySquare (decode : Hom Value' Value) (states : Loop.Carrier → Loop'.Carrier → Prop)
    (source : SFinite.FamilyHom Loop Value) (target : SFinite.FamilyHom Loop' Value') : Prop :=
  Simulate.FamilySquare (SFinite.unit Hidden) (World.trivial Hidden)
    (fun initial initial' _ => states (initial ()) initial') (Realizes (value decode))
    (familySource source) (familyTarget target)

theorem FamilySquare.at {decode : Hom Value' Value} {states : Loop.Carrier → Loop'.Carrier → Prop}
    {source : SFinite.FamilyHom Loop Value} {target : SFinite.FamilyHom Loop' Value'}
    (square : FamilySquare decode states source target) (point : Loop.Carrier) (point' : Loop'.Carrier)
    (related : states point point') : Square decode (source point) (target point') :=
  square (Hom.constant Hidden Loop point) point' () related

theorem FamilySquare.of_at {decode : Hom Value' Value} {states : Loop.Carrier → Loop'.Carrier → Prop}
    {source : SFinite.FamilyHom Loop Value} {target : SFinite.FamilyHom Loop' Value'}
    (squares : ∀ point point', states point point' → Square decode (source point) (target point')) :
    FamilySquare decode states source target := by
  intro initial initial' start related
  cases start
  have sourceEqual : Hom.comp (familySource source) (Space.pair initial (Hom.identity Hidden)) =
      Deterministic.source (source (initial ())) := Hom.ext fun point => by cases point; rfl
  have targetEqual : Hom.comp (familyTarget target) (Space.pairLeft Loop' Hidden initial') =
      Deterministic.target (target initial') := Hom.ext fun point => rfl
  rw [sourceEqual, targetEqual]
  intro Observed continuation continuation' paired
  exact squares _ _ related continuation continuation' paired

theorem familySource_sum (source : Nat → SFinite.FamilyHom Loop Value) :
    familySource (SFinite.sum source) = SFinite.sum (fun n => familySource (source n)) :=
  Hom.ext fun _ => rfl

theorem familyTarget_sum (target : Nat → SFinite.FamilyHom Loop' Value') :
    familyTarget (SFinite.sum target) = SFinite.sum (fun n => familyTarget (target n)) :=
  Hom.ext fun point => SFinite.map_sum _ (fun n => target n point.1)

theorem familySource_add (first second : SFinite.FamilyHom Loop Value) :
    familySource (SFinite.addFamily first second) =
      SFinite.addFamily (familySource first) (familySource second) := by
  apply Hom.ext
  intro point
  apply SFinite.Law.ext
  change (SFinite.addFamily first second point.1).val = _
  rw [SFinite.addFamily_val, SFinite.addFamily_val]
  rfl

theorem familyTarget_add (first second : SFinite.FamilyHom Loop' Value') :
    familyTarget (SFinite.addFamily first second) =
      SFinite.addFamily (familyTarget first) (familyTarget second) := by
  apply Hom.ext
  intro point
  let decorate := Space.pair (Hom.identity Value') (Hom.constant Value' Hidden ())
  have mapped := congrArg (fun family : SFinite.FamilyHom Loop' (Space.product Value' Hidden) => family point.1)
    (SFinite.map_addFamily decorate first second)
  apply mapped.trans
  apply SFinite.Law.ext
  rw [SFinite.addFamily_val, SFinite.addFamily_val]
  rfl

theorem familySource_prefix (source : Nat → SFinite.FamilyHom Loop Value) (n : Nat) :
    familySource (SFinite.prefixSum source n) = SFinite.prefixSum (fun k => familySource (source k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [SFinite.prefixSum, familySource_add, ih]; rfl

theorem familyTarget_prefix (target : Nat → SFinite.FamilyHom Loop' Value') (n : Nat) :
    familyTarget (SFinite.prefixSum target n) = SFinite.prefixSum (fun k => familyTarget (target k)) n := by
  induction n with
  | zero => exact Hom.ext fun _ => SFinite.map_zero _
  | succ n ih => rw [SFinite.prefixSum, familyTarget_add, ih]; rfl

theorem FamilySquare.sum {decode : Hom Value' Value} {states : Loop.Carrier → Loop'.Carrier → Prop}
    (source : Nat → SFinite.FamilyHom Loop Value) (target : Nat → SFinite.FamilyHom Loop' Value')
    (prefixes : ∀ n, FamilySquare decode states (SFinite.prefixSum source n) (SFinite.prefixSum target n)) :
    FamilySquare decode states (SFinite.sum source) (SFinite.sum target) := by
  unfold FamilySquare
  rw [familySource_sum, familyTarget_sum]
  apply Simulate.FamilySquare.sum
  intro n
  have prior := prefixes n
  unfold FamilySquare at prior
  rw [familySource_prefix, familyTarget_prefix] at prior
  exact prior

theorem FamilySquare.least {decode : Hom Value' Value} {states : Loop.Carrier → Loop'.Carrier → Prop}
    (source : SFinite.PositiveMap Loop Value Loop Value)
    (target : SFinite.PositiveMap Loop' Value' Loop' Value')
    (step : ∀ n, FamilySquare decode states (SFinite.unroll source n) (SFinite.unroll target n) →
      FamilySquare decode states (source.operator (SFinite.unroll source n))
        (target.operator (SFinite.unroll target n))) :
    FamilySquare decode states (SFinite.least source) (SFinite.least target) := by
  refine SFinite.least_transfer source target (FamilySquare decode states) ?_ step ?_
  · apply FamilySquare.of_at
    intro point point' _
    exact of_map (SFinite.map_zero decode)
  · exact fun first second prefixes => FamilySquare.sum first second prefixes

end RePPL.Ch.Meaning.Simulate.Deterministic
