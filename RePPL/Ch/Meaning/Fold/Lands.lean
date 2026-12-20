module

public import RePPL.Ch.Meaning.Fold.Rule

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Lands

open Probability Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding
open RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types
open RePPL.Ch.Surface.Derived.Fold (unit)

variable {target : Ctx} {ty : Ty}

def Lands {grade : Grade} (goal : (environment target).Carrier → (space ty).Carrier → Prop)
    (code : Code target grade ty) (safe : Safe code Measure.Set.univ) : Prop :=
  ∀ input : (environment target).Carrier,
    SFinite.Concentrated (Space.Monad.Laws.embed grade (space ty) (meaning code safe input))
      (goal input)

theorem lands_mono {grade : Grade}
    {goal other : (environment target).Carrier → (space ty).Carrier → Prop}
    {code : Code target grade ty} {safe : Safe code Measure.Set.univ}
    (lands : Lands goal code safe)
    (weaker : ∀ input result, goal input result → other input result) :
    Lands other code safe :=
  fun input => SFinite.concentrated_mono (lands input) (weaker input)

theorem lands_unit {grade : Grade}
    {goal : (environment target).Carrier → (space ty).Carrier → Prop} {value : Val target ty}
    (valueSafe : Safe value Measure.Set.univ)
    (safe : Safe (unit (grade := grade) value) Measure.Set.univ)
    (holds : ∀ input, goal input (meaning value valueSafe input)) :
    Lands goal (unit (grade := grade) value) safe := by
  intro input
  rw [Rule.Fold.unit_embed _ safe valueSafe input]
  exact SFinite.concentrated_pure _ (holds input)

theorem lands_bind {left right : Grade} {first : Ty}
    {goal : (environment target).Carrier → (space ty).Carrier → Prop}
    {drawn : Code target left first} {body : Code (first :: target) right ty}
    (drawnSafe : Safe drawn Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (bodyLands : Lands
      (fun (point : (environment (first :: target)).Carrier) result => goal point.2 result) body
      bodySafe)
    (safe : Safe (Phrase.bind drawn body) Measure.Set.univ) :
    Lands goal (Phrase.bind drawn body) safe := by
  intro input
  rw [bind_embed_everywhere _ _ safe drawnSafe bodySafe input]
  apply SFinite.concentrated_bind
  intro value
  exact bodyLands (value, input)

theorem lands_let {grade right : Grade} {first : Ty}
    {goal : (environment target).Carrier → (space ty).Carrier → Prop} {value : Val target first}
    {body : Code (first :: target) right ty} (valueSafe : Safe value Measure.Set.univ)
    (unitSafe : Safe (unit (grade := grade) value) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ)
    (bodyLands : Lands
      (fun (point : (environment (first :: target)).Carrier) result =>
        point.1 = meaning value valueSafe point.2 → goal point.2 result)
      body bodySafe)
    (safe : Safe (Phrase.bind (unit (grade := grade) value) body) Measure.Set.univ) :
    Lands goal (Phrase.bind (unit (grade := grade) value) body) safe := by
  intro input
  rw [bind_embed_everywhere _ _ safe unitSafe bodySafe input,
    Rule.Fold.unit_embed _ unitSafe valueSafe input, SFinite.pure_bind]
  apply SFinite.concentrated_mono (bodyLands (meaning value valueSafe input, input))
  intro result holds
  exact holds rfl

end RePPL.Ch.Meaning.Fold.Lands
