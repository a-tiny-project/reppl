module

public import RePPL.Ch.Meaning.Safe.List
public import RePPL.Ch.Meaning.Safe.Meaning
-- seal owner: proves the sealed meaning's laws from its body.
import all RePPL.Ch.Meaning.Safe.Core
import all RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim

/-!
# Renaming, instantiation and case splits on a region

A phrase safe on a region, renamed, is safe on any region whose environments
read, through the renaming, environments of the first, with its meaning there
(`rename_safe`). A phrase safe beneath a binder over a region, with a
value safe on the region put for the binder, is safe on the region, with its
meaning at the value beside the environment (`instantiate_safe`). The
phrase need be safe only on a region holding the value beside each environment
(`instantiate_safe_at`). Both read `denoteOn_subst` through the
environment the images assemble. So a case split on an injection, safe on a
region, is its selected branch instantiated at the payload, and the other
branch is read nowhere (`sumCases_inl_safe`, `sumCases_inr_safe`).

A phrase safe everywhere, with values safe on a region put for its variables,
is safe on the region, with its global meaning at any environment whose
variables read the values' meanings (`subst_on`).

A case split on a region, at a point whose scrutinee holds a known side, is
that side's branch at the payload beside the environment (`Region.cases_left`,
`Region.cases_right`), and a conditional at a point whose condition is known
is that branch (`Region.holds_true`, `Region.holds_false`). Unlike
`Region.cases_transport`, nothing compares two splits, so a split over a type
and one over its translation each read their own branch. A list fold and a
list view on a region read as they do everywhere (`listFold_on`,
`listView_on`).
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Region

open Probability Probability.QuasiBorel

namespace Region

variable {context : Syntax.Core.Ctx} {codomain : Space Space.Types.randomSource}

/-- A case split on a region, at a point whose scrutinee holds a left value,
is its left branch at that value beside the environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.cases_left {left right : Syntax.Type.Ty}
    {region : Region context} (tag : Hom region.space (Space.Types.space (.sum left right)))
    (leftBody : Hom (region.leftCases tag).space codomain)
    (rightBody : Hom (region.rightCases tag).space codomain) (point : region.space.Carrier)
    {value : (Space.Types.space left).Carrier} (tagged : tag point = .inl value) :
    Hom.cases (Hom.leftRegion_measurable tag) (Hom.comp leftBody (region.leftCasesMap tag))
        (Hom.comp rightBody (region.rightCasesMap tag)) point =
      leftBody ⟨(value, point.val), point.property, tagged⟩ := by
  have member : Hom.leftRegion tag point := by
    show (tag point).isLeft = true
    rw [tagged]
    rfl
  rw [Hom.cases_inside (Hom.leftRegion_measurable tag) _ _ point member]
  exact congrArg leftBody
    (Subtype.ext
      (Prod.ext (Sum.inl.inj ((Hom.leftPayload_spec tag ⟨point, member⟩).symm.trans tagged)) rfl))

/-- A case split on a region, at a point whose scrutinee holds a right value,
is its right branch at that value beside the environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.cases_right {left right : Syntax.Type.Ty}
    {region : Region context} (tag : Hom region.space (Space.Types.space (.sum left right)))
    (leftBody : Hom (region.leftCases tag).space codomain)
    (rightBody : Hom (region.rightCases tag).space codomain) (point : region.space.Carrier)
    {value : (Space.Types.space right).Carrier} (tagged : tag point = .inr value) :
    Hom.cases (Hom.leftRegion_measurable tag) (Hom.comp leftBody (region.leftCasesMap tag))
        (Hom.comp rightBody (region.rightCasesMap tag)) point =
      rightBody ⟨(value, point.val), point.property, tagged⟩ := by
  have outside : ¬Hom.leftRegion tag point := by
    show ¬(tag point).isLeft = true
    rw [tagged]
    exact Bool.false_ne_true
  rw [Hom.cases_outside (Hom.leftRegion_measurable tag) _ _ point outside]
  exact congrArg rightBody
    (Subtype.ext
      (Prod.ext (Sum.inr.inj ((Hom.rightPayload_spec tag ⟨point, outside⟩).symm.trans tagged)) rfl))

/-- A conditional on a region, at a point whose condition is true, is its
first branch there. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.holds_true {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool))
    (thenBody : Hom (region.restrict (region.holds tag)).space codomain)
    (elseBody : Hom (region.restrict (Measure.Set.complement (region.holds tag))).space codomain)
    (point : region.space.Carrier) (holds : tag point = true) :
    Hom.cases (region.holds_measurable tag) (Hom.comp thenBody (region.restrictMap _))
        (Hom.comp elseBody (region.restrictMap _)) point =
      thenBody ⟨point.val, point.property, holds⟩ := by
  rw [Hom.cases_inside (region.holds_measurable tag) _ _ point holds]
  rfl

/-- A conditional on a region, at a point whose condition is false, is its
second branch there. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.Region.holds_false {region : Region context}
    (tag : Hom region.space (Space.Types.space .bool))
    (thenBody : Hom (region.restrict (region.holds tag)).space codomain)
    (elseBody : Hom (region.restrict (Measure.Set.complement (region.holds tag))).space codomain)
    (point : region.space.Carrier) (holds : tag point = false) :
    Hom.cases (region.holds_measurable tag) (Hom.comp thenBody (region.restrictMap _))
        (Hom.comp elseBody (region.restrictMap _)) point =
      elseBody ⟨point.val, point.property,
        fun inside => Bool.false_ne_true (holds.symm.trans inside)⟩ := by
  have outside : ¬region.holds tag point := fun inside =>
    Bool.false_ne_true (holds.symm.trans inside)
  rw [Hom.cases_outside (region.holds_measurable tag) _ _ point outside]
  rfl

end Region

/-- RENAMING on a region: a phrase safe on a region is safe, renamed, on any
region whose environments read, through the renaming, environments of the
first, with its meaning there. -/
@[trust_claim] theorem rename_safe {source target : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} (phrase : Syntax.Core.Phrase source judgment)
    (contextMap : Syntax.Binding.Renaming source target) {region : Region source}
    {targetRegion : Region target}
    (image : (Space.Types.environment target).Carrier → (Space.Types.environment source).Carrier)
    (agreement : ∀ input {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Space.Types.lookup (contextMap boundVar) input = Space.Types.lookup boundVar (image input))
    (maps : ∀ input, targetRegion input → region (image input)) (safe : Safe phrase region) :
    ∃ renamed : Safe (phrase.rename contextMap) targetRegion,
      ∀ point,
        meaningOn (phrase.rename contextMap) targetRegion renamed point =
          meaningOn phrase region safe ⟨image point.val, maps _ point.property⟩ := by
  have images : Substitution.SafeKit.renaming.Images
      (Syntax.Binding.Substitution.ofRenaming contextMap) targetRegion :=
    ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩
  have same : ∀ point, images.map point = image point.val := fun point =>
    Substitution.environment_ext _ _ fun boundVar =>
      (Substitution.SafeKit.Images.lookup_map images boundVar point).trans
        (agreement point.val boundVar)
  obtain ⟨substituted, equal⟩ := Substitution.denoteOn_subst Substitution.SafeKit.renaming phrase _ region targetRegion
    images (fun point => by rw [same point]; exact maps _ point.property) safe
  rw [← Syntax.Core.Phrase.subst_ofRenaming]
  exact ⟨substituted, fun point => (equal point).trans (Substitution.get_congr _ _ (same point))⟩

/-- INSTANTIATION at a continuation region: a phrase safe beneath a binder on a
region that holds the value beside every environment of a region, with the
value put for the binder, is safe on that region, with its meaning at the
value beside the environment. The phrase is read at no other binder value. -/
@[trust_claim] theorem instantiate_safe_at {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {judgment : Syntax.Core.Judgment} (body : Syntax.Core.Phrase (bound :: context) judgment)
    (value : Syntax.Core.Phrase context (.val bound)) {region : Region context}
    {continuation : Region (bound :: context)} (valueSafe : Safe value region)
    (bodySafe : Safe body continuation)
    (enters : ∀ point : region.space.Carrier,
      continuation (meaningOn value region valueSafe point, point.val)) :
    ∃ instantiated : Safe (body.instantiate value) region,
      ∀ point,
        meaningOn (body.instantiate value) region instantiated point =
          meaningOn body continuation bodySafe
            ⟨(meaningOn value region valueSafe point, point.val), enters point⟩ := by
  have images : Substitution.SafeKit.substitution.Images (Syntax.Binding.Substitution.single value)
      region := Substitution.SafeKit.Images.ofSafe fun boundVar => by
    cases boundVar with
    | head => exact valueSafe
    | tail boundVar => exact trivial
  have tail : ∀ point, (images.map point).2 = point.val := fun point =>
    Substitution.environment_ext _ _ fun boundVar =>
      Substitution.SafeKit.Images.lookup_map images (.tail boundVar) point
  have head : ∀ point, (images.map point).1 = meaningOn value region valueSafe point := fun point =>
    Substitution.SafeKit.Images.lookup_map images .head point
  have same : ∀ point,
      images.map point = (meaningOn value region valueSafe point, point.val) := fun point =>
        Prod.ext (head point) (tail point)
  have maps : ∀ point, continuation (images.map point) := fun point => by
    rw [same point]
    exact enters point
  obtain ⟨substituted, equal⟩ :=
    Substitution.denoteOn_subst Substitution.SafeKit.substitution body (Syntax.Binding.Substitution.single value) continuation region
      images maps bodySafe
  exact ⟨substituted, fun point => (equal point).trans (Substitution.get_congr _ _ (same point))⟩

/-- INSTANTIATION on a region: a phrase safe beneath a binder over a region,
with a value safe on the region put for the binder, is safe on the region,
with its meaning at the value beside the environment. -/
@[trust_claim] theorem instantiate_safe {context : Syntax.Core.Ctx} {bound : Syntax.Type.Ty}
    {judgment : Syntax.Core.Judgment} (body : Syntax.Core.Phrase (bound :: context) judgment)
    (value : Syntax.Core.Phrase context (.val bound)) {region : Region context}
    (valueSafe : Safe value region) (bodySafe : Safe body (region.extend bound)) :
    ∃ instantiated : Safe (body.instantiate value) region,
      ∀ point,
        meaningOn (body.instantiate value) region instantiated point =
          meaningOn body (region.extend bound) bodySafe
            ⟨(meaningOn value region valueSafe point, point.val), point.property⟩ :=
  instantiate_safe_at body value valueSafe bodySafe fun point => point.property

/-- A value case on a region, at a point whose scrutinee holds a left value,
is its left branch at that value beside the environment. -/
@[trust_claim] theorem valueSumCasesOn_left {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {region : Region context}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.val result))
    (second : Syntax.Core.Phrase (right :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (meaningOn scrutinee region scrutineeSafe)))
    (point : region.space.Carrier) {value : (Space.Types.space left).Carrier}
    (tagged : meaningOn scrutinee region scrutineeSafe point = .inl value) :
    meaningOn (Syntax.Core.Phrase.valueSumCases scrutinee first second) region safe point =
      meaningOn first _ firstSafe ⟨(value, point.val), point.property, tagged⟩ :=
  Region.cases_left _ _ (meaningOn second _ safe.2.2) point tagged

/-- A value case on a region, at a point whose scrutinee holds a right value,
is its right branch at that value beside the environment. -/
@[trust_claim] theorem valueSumCasesOn_right {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {region : Region context}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.val result))
    (second : Syntax.Core.Phrase (right :: context) (.val result))
    (safe : Safe (Syntax.Core.Phrase.valueSumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (secondSafe : Safe second (region.rightCases (meaningOn scrutinee region scrutineeSafe)))
    (point : region.space.Carrier) {value : (Space.Types.space right).Carrier}
    (tagged : meaningOn scrutinee region scrutineeSafe point = .inr value) :
    meaningOn (Syntax.Core.Phrase.valueSumCases scrutinee first second) region safe point =
      meaningOn second _ secondSafe ⟨(value, point.val), point.property, tagged⟩ :=
  Region.cases_right _ (meaningOn first _ safe.2.1) _ point tagged

/-- A conditional on a region, at a point whose condition is true, is its first
branch there. -/
@[trust_claim] theorem iteOn_true {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {region : Region context} (condition : Syntax.Core.Phrase context (.val .bool))
    (first second : Syntax.Core.Phrase context (.val result))
    (safe : Safe (Syntax.Core.Phrase.ite condition first second) region)
    (conditionSafe : Safe condition region)
    (firstSafe : Safe first
      (region.restrict (region.holds (meaningOn condition region conditionSafe))))
    (point : region.space.Carrier) (holds : meaningOn condition region conditionSafe point = true) :
    meaningOn (Syntax.Core.Phrase.ite condition first second) region safe point =
      meaningOn first _ firstSafe ⟨point.val, point.property, holds⟩ :=
  Region.holds_true _ _ (meaningOn second _ safe.2.2) point holds

/-- A conditional on a region, at a point whose condition is false, is its
second branch there. -/
@[trust_claim] theorem iteOn_false {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    {region : Region context} (condition : Syntax.Core.Phrase context (.val .bool))
    (first second : Syntax.Core.Phrase context (.val result))
    (safe : Safe (Syntax.Core.Phrase.ite condition first second) region)
    (conditionSafe : Safe condition region)
    (secondSafe : Safe second
      (region.restrict
        (Measure.Set.complement (region.holds (meaningOn condition region conditionSafe)))))
    (point : region.space.Carrier)
    (holds : meaningOn condition region conditionSafe point = false) :
    meaningOn (Syntax.Core.Phrase.ite condition first second) region safe point =
      meaningOn second _ secondSafe
        ⟨point.val, point.property, fun inside => Bool.false_ne_true (holds.symm.trans inside)⟩ :=
  Region.holds_false _ (meaningOn first _ safe.2.1) _ point holds

/-- A code case on a region, at a point whose scrutinee holds a left value, is
its left branch at that value beside the environment. -/
@[trust_claim] theorem sumCasesOn_left {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {region : Region context}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (firstSafe : Safe first (region.leftCases (meaningOn scrutinee region scrutineeSafe)))
    (point : region.space.Carrier) {value : (Space.Types.space left).Carrier}
    (tagged : meaningOn scrutinee region scrutineeSafe point = .inl value) :
    meaningOn (Syntax.Core.Phrase.sumCases scrutinee first second) region safe point =
      meaningOn first _ firstSafe ⟨(value, point.val), point.property, tagged⟩ :=
  Region.cases_left _ _ (meaningOn second _ safe.2.2) point tagged

/-- A code case on a region, at a point whose scrutinee holds a right value, is
its right branch at that value beside the environment. -/
@[trust_claim] theorem sumCasesOn_right {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade} {region : Region context}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.sumCases scrutinee first second) region)
    (scrutineeSafe : Safe scrutinee region)
    (secondSafe : Safe second (region.rightCases (meaningOn scrutinee region scrutineeSafe)))
    (point : region.space.Carrier) {value : (Space.Types.space right).Carrier}
    (tagged : meaningOn scrutinee region scrutineeSafe point = .inr value) :
    meaningOn (Syntax.Core.Phrase.sumCases scrutinee first second) region safe point =
      meaningOn second _ secondSafe ⟨(value, point.val), point.property, tagged⟩ :=
  Region.cases_right _ (meaningOn first _ safe.2.1) _ point tagged

/-- A case split on a left injection, safe on a region, is its left branch
instantiated at the payload, safe on the region with the same meaning. The
right branch is read nowhere. -/
@[trust_claim] theorem sumCases_inl_safe {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val left))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inl value) first second) region)
    (valueSafe : Safe value region) :
    ∃ selected : Safe (first.instantiate value) region,
      ∀ point,
        meaningOn (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inl value) first second) region
            safe point = meaningOn (first.instantiate value) region selected point := by
  obtain ⟨scrutineeSafe, firstSafe, secondSafe⟩ := safe
  have tagged : ∀ point,
      meaningOn (Syntax.Core.Phrase.inl value) region scrutineeSafe point =
        .inl (meaningOn value region valueSafe point) := fun _ => rfl
  obtain ⟨selected, equal⟩ := instantiate_safe_at first value valueSafe firstSafe
    fun point => ⟨point.property, tagged point⟩
  exact ⟨selected,
    fun point =>
      (Region.cases_left _ _ (meaningOn second _ secondSafe) point (tagged point)).trans
        (equal point).symm⟩

/-- The right-hand counterpart of `sumCases_inl_safe`. -/
@[trust_claim] theorem sumCases_inr_safe {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val right))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inr value) first second) region)
    (valueSafe : Safe value region) :
    ∃ selected : Safe (second.instantiate value) region,
      ∀ point,
        meaningOn (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inr value) first second) region
            safe point = meaningOn (second.instantiate value) region selected point := by
  obtain ⟨scrutineeSafe, firstSafe, secondSafe⟩ := safe
  have tagged : ∀ point,
      meaningOn (Syntax.Core.Phrase.inr value) region scrutineeSafe point =
        .inr (meaningOn value region valueSafe point) := fun _ => rfl
  obtain ⟨selected, equal⟩ := instantiate_safe_at second value valueSafe secondSafe
    fun point => ⟨point.property, tagged point⟩
  exact ⟨selected,
    fun point =>
      (Region.cases_right _ (meaningOn first _ firstSafe) _ point (tagged point)).trans
        (equal point).symm⟩

/-- SUBSTITUTION on a region: a phrase safe everywhere, with values safe on a
region put for its variables, is safe on the region, and means its global
meaning at any environment whose variables read the values' meanings. -/
@[trust_claim] theorem subst_on {source target : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase source judgment) (safe : Safe phrase Measure.Set.univ)
    (substitution : Syntax.Binding.Substitution source target) {region : Region target}
    (images : ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
      Safe (substitution boundVar) region) :
    ∃ substituted : Safe (phrase.subst substitution) region,
      ∀ (point : region.space.Carrier) (original : (Space.Types.environment source).Carrier),
        (∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var source ty),
            meaningOn (substitution boundVar) region (images boundVar) point =
              Space.Types.lookup boundVar original) →
          meaningOn (phrase.subst substitution) region substituted point =
            Meaning.meaning phrase safe original := by
  obtain ⟨substituted, equal⟩ := Substitution.subst_safe phrase substitution (Substitution.SafeKit.Images.ofSafe images)
    (fun _ => trivial) safe
  exact ⟨substituted,
    fun point original agreement =>
      (equal point).trans (Substitution.get_congr _ _
        (Substitution.environment_ext _ _ fun boundVar =>
          (Substitution.SafeKit.Images.lookup_map _ boundVar point).trans (agreement boundVar)))⟩

/-- A list fold on a region folds its step's meaning over its list's, from its
initial value's. -/
@[trust_claim] theorem listFold_on {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty}
    (step : Syntax.Core.Phrase context (.val (.arrow element (.arrow result result))))
    (initial : Syntax.Core.Phrase context (.val result))
    (values : Syntax.Core.Phrase context (.val (.list element))) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.listFold step initial values) region)
    (stepSafe : Safe step region) (initialSafe : Safe initial region)
    (valuesSafe : Safe values region) (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.listFold step initial values) region safe point =
      (FirstOrder.List.decode (meaningOn values region valuesSafe point)).foldr
        (fun head rest => meaningOn step region stepSafe point head rest)
        (meaningOn initial region initialSafe point) :=
  List.listFoldOn_apply step initial values safe stepSafe initialSafe valuesSafe point

/-- A list view on a region splits its list's meaning into head and tail. -/
@[trust_claim] theorem listView_on {context : Syntax.Core.Ctx} {element : Syntax.Type.Ty}
    (values : Syntax.Core.Phrase context (.val (.list element))) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.listView values) region) (valuesSafe : Safe values region)
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.listView values) region safe point =
      (match FirstOrder.List.decode (meaningOn values region valuesSafe point) with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, FirstOrder.List.encode tail)) :=
  List.listViewOn_apply values safe valuesSafe point

end RePPL.Ch.Meaning.Safe.Region
