module

public import RePPL.Ch.Meaning.Safe.Region
public import RePPL.Ch.Meaning.Safe.Rules
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Choir.Dialect.Region

open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Space.Types
open Probability Probability.QuasiBorel

/-- A finite nonnegative density read as an extended weight. -/
noncomputable def weightOf : Hom (space (.real .nonneg)) SFinite.weightSpace :=
  Hom.ofMeasurable (Measure.MeasurableMap.comp (Probability.Measure.Real.finite_measurable)
    (Probability.Measure.MeasurableMap.identity _))

@[trust_claim] theorem weightOf_apply (value : (space (.real .nonneg)).Carrier) :
    weightOf value = Real.ENNReal.finite value :=
  rfl

/-- At a certified environment, the density reads every possible result beside
that environment. The extension map retains the environment's region proof. -/
noncomputable def densityAt {context : Ctx} {result : Ty}
    (density : Val (result :: context) (.real .nonneg)) (scope : Safe.Region context)
    (safe : Safe density (scope.extend result)) (input : scope.space.Carrier) :
    Hom (space result) SFinite.weightSpace :=
  Hom.comp weightOf
    (Hom.comp (meaningOn density (scope.extend result) safe)
      (Hom.comp (scope.extendMap result)
        (Space.pair (Hom.identity (space result)) (Hom.constant (space result) scope.space input))))

@[trust_claim] theorem densityAt_apply {context : Ctx} {result : Ty}
    (density : Val (result :: context) (.real .nonneg)) (scope : Safe.Region context)
    (safe : Safe density (scope.extend result)) (input : scope.space.Carrier)
    (value : (space result).Carrier) :
    densityAt density scope safe input value =
      Real.ENNReal.finite
        (meaningOn density (scope.extend result) safe (scope.extendMap result (value, input))) :=
  rfl

/-- At an everywhere environment, a density's regional extension agrees
with its independent global reading at the result beside the environment. -/
@[trust_claim] theorem densityAt_meaning {context : Ctx} {result : Ty}
    (density : Val (result :: context) (.real .nonneg))
    (extended : Safe density (Region.extend (Measure.Set.univ : Safe.Region context) result))
    (global : Safe density Measure.Set.univ) (input : (environment context).Carrier)
    (value : (space result).Carrier) :
    densityAt density Measure.Set.univ extended (Region.everywhere context input) value =
      Real.ENNReal.finite (Meaning.meaning density global (value, input)) :=
  congrArg Real.ENNReal.finite
    (Meaning.meaningOn_eq_meaning density global extended
      (Region.extendMap (Measure.Set.univ : Safe.Region context) result
        (value, Region.everywhere context input)))

/-- Density one is the constant extended weight one on every region. -/
@[trust_claim] theorem densityAt_one {context : Ctx} {result : Ty} (scope : Safe.Region context)
    (safe : Safe (Phrase.rat (context := result :: context) .nonneg ⟨1, rfl⟩) (scope.extend result))
    (input : scope.space.Carrier) :
    densityAt (Phrase.rat (context := result :: context) .nonneg ⟨1, rfl⟩) scope safe input =
      Hom.constant (space result) SFinite.weightSpace Real.ENNReal.one := by
  apply Hom.ext
  intro value
  exact congrArg Real.ENNReal.finite ((literalOn_apply _ _ safe _).trans Real.NNReal.ofRat_one)

/-- A density read on a smaller region agrees with its everywhere reading
at the same environment. This uses the core's regional coherence law. -/
@[trust_claim] theorem densityAt_everywhere {context : Ctx} {result : Ty}
    (density : Val (result :: context) (.real .nonneg)) (scope : Safe.Region context)
    (safe : Safe density (scope.extend result))
    (everywhere : Safe density (Region.extend (Measure.Set.univ : Safe.Region context) result))
    (input : scope.space.Carrier) :
    densityAt density scope safe input =
      densityAt density Measure.Set.univ everywhere (Region.everywhere context input.val) := by
  apply Hom.ext
  intro value
  rw [densityAt_apply, densityAt_apply]
  exact congrArg Real.ENNReal.finite
    (meaningOn_coherent density safe everywhere
      (second := Region.extend (Measure.Set.univ : Safe.Region context) result)
      (point := (value, input.val)) input.property trivial)

/-- Inserting a binder below the result does not change its density. Both
readings retain the original environment's region proof. -/
@[trust_claim] theorem densityAt_lift {context : Ctx} {bound result : Ty}
    (density : Val (result :: context) (.real .nonneg)) (scope : Safe.Region context)
    (safe : Safe density (scope.extend result))
    (lifted : Safe (density.rename (Renaming.lift (Renaming.weaken bound)))
      ((scope.extend bound).extend result))
    (value : (space bound).Carrier) (input : scope.space.Carrier) :
    densityAt (density.rename (Renaming.lift (Renaming.weaken bound))) (scope.extend bound) lifted
        (scope.extendMap bound (value, input)) = densityAt density scope safe input := by
  obtain ⟨renamed, equal⟩ := Region.rename_safe density
    (Renaming.lift (Renaming.weaken bound))
    (region := scope.extend result) (targetRegion := (scope.extend bound).extend result)
    (fun point => (point.1, point.2.2))
    (fun _ _ boundVar => by cases boundVar <;> rfl) (fun _ member => member) safe
  apply Hom.ext
  intro point
  rw [densityAt_apply, densityAt_apply]
  exact congrArg Real.ENNReal.finite
    (equal ((scope.extend bound).extendMap result (point, scope.extendMap bound (value, input))))

/-- A density independent of the result weighs every result alike. -/
@[trust_claim] theorem densityAt_weaken {context : Ctx} {result : Ty}
    (outer : Val context (.real .nonneg)) (scope : Safe.Region context) (safe : Safe outer scope)
    (weakened : Safe (outer.rename (Renaming.weaken result)) (scope.extend result))
    (input : scope.space.Carrier) :
    densityAt (outer.rename (Renaming.weaken result)) scope weakened input =
      Hom.constant (space result) SFinite.weightSpace
        (Real.ENNReal.finite (meaningOn outer scope safe input)) := by
  obtain ⟨renamed, equal⟩ := Region.rename_safe outer (Renaming.weaken result)
    (region := scope) (targetRegion := scope.extend result) Prod.snd
    (fun _ _ _ => rfl) (fun _ member => member) safe
  apply Hom.ext
  intro point
  rw [densityAt_apply]
  exact congrArg Real.ENNReal.finite (equal (scope.extendMap result (point, input)))

end RePPL.Choir.Dialect.Region
