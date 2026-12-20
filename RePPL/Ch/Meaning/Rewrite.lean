module

public import RePPL.Api
public import RePPL.Ch.Meaning.FirstOrder.Values
public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Region
meta import Trust.Claim

@[expose] public section

/-! Rewrites between programs, stated on their laws.

`LawRefines` states a rewrite on regions: wherever the program is safe, the
rewrite is safe with the same meaning. Read at first-order carriers it gives
the rewrite the program's kernel (`LawRefines.kernel`, `KernelRefines`), and
joined programs have one kernel (`LawJoins.kernel_eq`). A bind rewrites with
either side, whatever region its continuation is safe on
(`bind_congr_lawRefines`, `bind_source_lawRefines`). A bind of a returned
value rewrites to its continuation instantiated at a value of the same meaning
(`ret_bind_lawRefines`). Sequencing is associative at any source grade, as
s-finite laws (`bind_assoc_embed`), so as a rewrite after a probability or an
s-finite source (`bind_assoc_lawRefines`, `bind_assoc_sfin_lawRefines`). After
a probability source, returning the bound variable leaves the source
(`bind_return_lawRefines`). A returned value safe on every region exchanges
with a bind it does not read (`ret_interchange_lawRefines`). A case split
rewrites with its branches, each read only on its case region
(`sumCases_congr_lawRefines`), one on an injection to its branch at the payload
(`sumCases_inl_lawRefines`, `sumCases_inr_lawRefines`), and a bind of a case split to the case split
of its branches' binds (`bind_sumCases_lawRefines`); a `vmap` with its body, read only on its
tensor's lanes, at every shape (`vmap_congr_lawRefines`); and a fold with its
initial code and step, the step read only at the region's elements and states
(`foldM_congr_lawRefines`). A force rewrites with its suspension
(`force_congr_lawRefines`), and a forced thunk to the code it suspends
(`force_thunk_lawRefines`). An abstraction applied to a value rewrites to its
body instantiated at the value (`beta_lawRefines`). A bind of a returned value case rewrites to the
code case of the continuation at each branch's value
(`ret_valueSumCases_bind_lawRefines`). Each of these chooses its rewrite's
continuation region from the program's, so it asks no premise the program's
safety does not give.
-/

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Rewrite

open Probability
open RePPL.Ch

open Probability.QuasiBorel

/-- Semantic equivalence guarantee for transforming one probabilistic program
into another: whenever the original model is well-defined on a set of inputs,
the rewritten model is also well-defined there and induces the exact same
probability distribution or weighted measure.

`LawRefines program rewritten` quantifies over every `region : Safe.Region
context` and `safe : Safe program region`, supplying `rewrittenSafe : Safe
rewritten region` with `Safe.meaningOn rewritten region rewrittenSafe =
Safe.meaningOn program region safe`. -/
@[trust_claim] def LawRefines {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (program rewritten : Syntax.Core.Phrase context judgment) : Prop :=
  ∀ (region : Safe.Region context) (safe : Safe program region),
    ∃ rewrittenSafe : Safe rewritten region,
      Safe.meaningOn rewritten region rewrittenSafe = Safe.meaningOn program region safe

@[trust_claim] theorem LawRefines.refl {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (program : Syntax.Core.Phrase context judgment) : LawRefines program program :=
  fun _ safe => ⟨safe, rfl⟩

@[trust_claim] theorem LawRefines.of_eq {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {program rewritten : Syntax.Core.Phrase context judgment}
    (same : program = rewritten) : LawRefines program rewritten :=
  same ▸ LawRefines.refl program

@[trust_claim] theorem LawRefines.of_denoteOn_eq {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {program rewritten : Syntax.Core.Phrase context judgment}
    (same : ∀ region, Safe.denoteOn program region = Safe.denoteOn rewritten region) :
    LawRefines program rewritten := by
  intro region safe
  refine ⟨by unfold Safe; rw [← same region]; exact safe, ?_⟩
  rw [Safe.meaningOn_eq_get, Safe.meaningOn_eq_get]
  simp only [same region]

/-- Programs safe everywhere with one global meaning refine to each other on
regions: on a region, each means its global meaning at the included
environment. -/
@[trust_claim] theorem LawRefines.of_meaning_eq {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {program rewritten : Syntax.Core.Phrase context judgment}
    (safe : Safe program Measure.Set.univ) (rewrittenSafe : Safe rewritten Measure.Set.univ)
    (same : Safe.Meaning.meaning rewritten rewrittenSafe = Safe.Meaning.meaning program safe) :
    LawRefines program rewritten := by
  intro region regionSafe
  refine ⟨Safe.safe_restrict rewritten (fun _ _ => trivial) rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.Meaning.meaningOn_eq_meaning rewritten rewrittenSafe,
    Safe.Meaning.meaningOn_eq_meaning program safe regionSafe, same]

@[trust_claim] theorem LawRefines.trans {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment}
    {program middle rewritten : Syntax.Core.Phrase context judgment}
    (first : LawRefines program middle) (second : LawRefines middle rewritten) :
    LawRefines program rewritten := by
  intro region safe
  obtain ⟨middleSafe, middleSame⟩ := first region safe
  obtain ⟨rewrittenSafe, same⟩ := second region middleSafe
  exact ⟨rewrittenSafe, same.trans middleSame⟩

/-- A refinement on regions, read everywhere: the rewrite is safe everywhere
the program is, with its global meaning. -/
@[trust_claim] theorem LawRefines.meaning {context : Syntax.Core.Ctx}
    {judgment : Syntax.Core.Judgment} {program rewritten : Syntax.Core.Phrase context judgment}
    (refines : LawRefines program rewritten) (safe : Safe program Measure.Set.univ) :
    ∃ rewrittenSafe : Safe rewritten Measure.Set.univ,
      Safe.Meaning.meaning rewritten rewrittenSafe = Safe.Meaning.meaning program safe := by
  obtain ⟨rewrittenSafe, same⟩ := refines Measure.Set.univ safe
  exact ⟨rewrittenSafe,
    (Safe.Meaning.meaning_eq_comp _ _).trans
      ((congrArg (fun law => Hom.comp law (Safe.Region.everywhere context)) same).trans
        (Safe.Meaning.meaning_eq_comp _ _).symm)⟩

/-- A refinement on regions read at first-order carriers: the rewrite has a
reading there with the program's kernel. -/
@[trust_claim] theorem LawRefines.kernel {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {result : Syntax.FirstOrder ty} {program rewritten : Syntax.Core.Code context grade ty}
    (refines : LawRefines program rewritten)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result program) :
    ∃ rewrittenReading : Safe.FirstOrder.FirstOrderInterpretation environment result rewritten,
      ∀ input, rewrittenReading.kernel input = reading.kernel input := by
  obtain ⟨rewrittenSafe, same⟩ := refines.meaning reading.safe
  refine ⟨⟨rewrittenSafe⟩, fun input => ?_⟩
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_apply, same]

/-- A rewrite read at first-order carriers: at every first-order reading of the
program, the rewrite has a reading with the program's kernel. -/
@[trust_claim] def KernelRefines {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (program rewritten : Syntax.Core.Code context grade ty) : Prop :=
  ∀ ⦃environment : Carrier.Space.FirstOrderContext context⦄ ⦃result : Syntax.FirstOrder ty⦄
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result program),
    ∃ rewrittenReading : Safe.FirstOrder.FirstOrderInterpretation environment result rewritten,
      ∀ input, rewrittenReading.kernel input = reading.kernel input

/-- A refinement on regions is one at first-order carriers. -/
@[trust_claim] theorem LawRefines.kernelRefines {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    {program rewritten : Syntax.Core.Code context grade ty}
    (refines : LawRefines program rewritten) : KernelRefines program rewritten :=
  fun _ _ reading => refines.kernel reading

/-- Two programs join on regions when both rewrite to one program. -/
@[trust_claim] def LawJoins {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} (program other : Syntax.Core.Code context grade ty) : Prop :=
  ∃ common : Syntax.Core.Code context grade ty, LawRefines program common ∧ LawRefines other common

/-- Programs that join have one meaning where both are safe everywhere. -/
@[trust_claim] theorem LawJoins.meaning_eq {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {program other : Syntax.Core.Code context grade ty}
    (joins : LawJoins program other) (safe : Safe program Measure.Set.univ)
    (otherSafe : Safe other Measure.Set.univ) :
    Safe.Meaning.meaning other otherSafe = Safe.Meaning.meaning program safe := by
  obtain ⟨_, programRefines, otherRefines⟩ := joins
  obtain ⟨_, programSame⟩ := programRefines.meaning safe
  obtain ⟨_, otherSame⟩ := otherRefines.meaning otherSafe
  exact otherSame.symm.trans programSame

/-- Programs that join have one kernel at any first-order carriers where both
are read. Both readings are asked for: joining gives neither. -/
@[trust_claim] theorem LawJoins.kernel_eq {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {ty : Syntax.Type.Ty} {environment : Carrier.Space.FirstOrderContext context}
    {result : Syntax.FirstOrder ty} {program other : Syntax.Core.Code context grade ty}
    (joins : LawJoins program other)
    (reading : Safe.FirstOrder.FirstOrderInterpretation environment result program)
    (otherReading : Safe.FirstOrder.FirstOrderInterpretation environment result other) :
    otherReading.kernel = reading.kernel := by
  refine Measure.Kernel.ext fun input => ?_
  rw [Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    Safe.FirstOrder.FirstOrderInterpretation.kernel_apply,
    joins.meaning_eq reading.safe otherReading.safe]

/-- A bind whose continuation rewrites, with its source kept, rewrites, on
whatever region its continuation is safe. The bound type is arbitrary. -/
@[trust_claim] theorem bind_congr_lawRefines {context : Syntax.Core.Ctx} {first ty : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade} (program : Syntax.Core.Code context left first)
    {body rewritten : Syntax.Core.Code (first :: context) right ty}
    (bodySound : LawRefines body rewritten) :
    LawRefines (Syntax.Core.Phrase.bind program body)
      (Syntax.Core.Phrase.bind program rewritten) := by
  intro region safe
  obtain ⟨sourceSafe, continuation, measurable, bodySafe, mass⟩ := Safe.bind_safe_witness safe
  obtain ⟨rewrittenSafe, same⟩ := bodySound continuation bodySafe
  have bindSafe : Safe (Syntax.Core.Phrase.bind program rewritten) region :=
    Safe.bind_safe_on program rewritten sourceSafe continuation measurable rewrittenSafe mass
  refine ⟨bindSafe, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join left right) (Space.Types.space ty)
  rw [Safe.Meaning.bind_glue program rewritten bindSafe sourceSafe measurable rewrittenSafe mass
      point,
    Safe.Meaning.bind_glue program body safe sourceSafe measurable bodySafe mass point, same]

@[trust_claim] theorem bind_lift_source_lawRefines {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} (program : Syntax.Core.Code context .prob first)
    (rest : Syntax.Core.Code (first :: context) .sfin result) :
    LawRefines (@Syntax.Core.Phrase.bind context first result .prob .sfin program rest)
      (@Syntax.Core.Phrase.bind context first result .sfin .sfin (.lift program) rest) :=
  LawRefines.of_denoteOn_eq (Safe.denoteOn_bind_lift_source program rest)

@[trust_claim] theorem bind_lift_body_lawRefines {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} (program : Syntax.Core.Code context .sfin first)
    (rest : Syntax.Core.Code (first :: context) .prob result) :
    LawRefines (@Syntax.Core.Phrase.bind context first result .sfin .prob program rest)
      (@Syntax.Core.Phrase.bind context first result .sfin .sfin program (.lift rest)) :=
  LawRefines.of_denoteOn_eq (Safe.denoteOn_bind_lift_body program rest)

@[trust_claim] theorem lift_source_bind_lawRefines {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} (program : Syntax.Core.Code context .prob first)
    (rest : Syntax.Core.Code (first :: context) .sfin result) :
    LawRefines (@Syntax.Core.Phrase.bind context first result .sfin .sfin (.lift program) rest)
      (@Syntax.Core.Phrase.bind context first result .prob .sfin program rest) :=
  LawRefines.of_denoteOn_eq fun region => (Safe.denoteOn_bind_lift_source program rest region).symm

@[trust_claim] theorem lift_body_bind_lawRefines {context : Syntax.Core.Ctx}
    {first result : Syntax.Type.Ty} (program : Syntax.Core.Code context .sfin first)
    (rest : Syntax.Core.Code (first :: context) .prob result) :
    LawRefines (@Syntax.Core.Phrase.bind context first result .sfin .sfin program (.lift rest))
      (@Syntax.Core.Phrase.bind context first result .sfin .prob program rest) :=
  LawRefines.of_denoteOn_eq fun region => (Safe.denoteOn_bind_lift_body program rest region).symm

/-- A bind whose source rewrites, with its continuation kept, rewrites. -/
@[trust_claim] theorem bind_source_lawRefines {context : Syntax.Core.Ctx}
    {first ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    {program rewritten : Syntax.Core.Code context left first}
    (body : Syntax.Core.Code (first :: context) right ty)
    (sourceSound : LawRefines program rewritten) :
    LawRefines (Syntax.Core.Phrase.bind program body) (Syntax.Core.Phrase.bind rewritten body) := by
  intro region safe
  obtain ⟨sourceSafe, continuation, measurable, bodySafe, mass⟩ := Safe.bind_safe_witness safe
  obtain ⟨rewrittenSafe, same⟩ := sourceSound region sourceSafe
  have rewrittenMass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (Safe.meaningOn rewritten region rewrittenSafe))
        (region.bindRegion continuation) point := by
    rw [same]
    exact mass
  have bindSafe : Safe (Syntax.Core.Phrase.bind rewritten body) region :=
    Safe.bind_safe_on rewritten body rewrittenSafe continuation measurable bodySafe rewrittenMass
  refine ⟨bindSafe, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join left right) (Space.Types.space ty)
  rw [Safe.Meaning.bind_glue rewritten body bindSafe rewrittenSafe measurable bodySafe rewrittenMass
      point,
    Safe.Meaning.bind_glue program body safe sourceSafe measurable bodySafe mass point, same]

/-- A Dirac law puts no mass off a measurable set exactly when its point lies
in the set. -/
private theorem unit_null_iff {bound : Syntax.Type.Ty}
    {set : Measure.Set (Space.Types.space bound).Carrier}
    (measurable : (Space.Types.space bound).toMeasurable.Measurable set)
    (point : (Space.Types.space bound).Carrier) :
    (Space.Monad.Laws.embed .prob (Space.Types.space bound)
            (Space.Monad.Laws.unit .prob _ point)).val
          (Measure.Set.complement set) = Probability.Real.ENNReal.zero ↔ set point := by
  have complementMeasurable : (Space.Types.space bound).toMeasurable.Measurable
      (Measure.Set.complement set) := (Space.Types.space bound).toMeasurable.complement measurable
  rw [Space.Laws.embed_unit, SFinite.pure_val,
    Measure.Measure.dirac_apply _ _ @complementMeasurable]
  constructor
  · intro null
    exact Classical.byContradiction fun outside =>
      Probability.Real.ENNReal.one_ne_zero ((ite_eq_left outside).symm.trans null)
  · intro inside
    exact ite_eq_right fun outside => outside inside

/-- A bind of a returned value rewrites to its continuation with a value of the
same meaning put for the binder, on every region where the bind is safe. The
bind's mass clause puts the returned value inside the continuation's region
beside each environment, where the continuation is safe. -/
@[trust_claim] theorem ret_bind_lawRefines {context : Syntax.Core.Ctx} {first ty : Syntax.Type.Ty}
    {right : Syntax.Type.Grade} {value replacement : Syntax.Core.Phrase context (.val first)}
    (replaces : LawRefines value replacement)
    (body : Syntax.Core.Code (first :: context) right ty) :
    LawRefines (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body)
      (body.instantiate replacement) := by
  intro region safe
  obtain ⟨sourceSafe, continuation, measurable, bodySafe, mass⟩ := Safe.bind_safe_witness safe
  have valueSafe : Safe value region := sourceSafe.ret_value
  obtain ⟨replacementSafe, replacementSame⟩ := replaces region valueSafe
  have inside : ∀ point : region.space.Carrier,
      continuation (Safe.meaningOn value region valueSafe point, point.val) := fun point =>
        (unit_null_iff (SFinite.regionSection_measurable measurable point)
            (Safe.meaningOn value region valueSafe point)).mp
          (by
            have held := mass point
            rw [Safe.Meaning.ret_eq] at held
            exact held)
  have images : Safe.Substitution.SafeKit.substitution.Images
      (Syntax.Binding.Substitution.single replacement) region :=
    Safe.Substitution.SafeKit.Images.ofSafe fun boundVar => by
      cases boundVar with
      | head => exact replacementSafe
      | tail boundVar => exact Safe.var _
  have tail : ∀ point, (images.map point).2 = point.val := fun point =>
    Safe.Substitution.environment_ext _ _ fun boundVar =>
      (Safe.Substitution.SafeKit.Images.lookup_map images (.tail boundVar) point).trans
        (Safe.varOn_apply boundVar _ point)
  have head : ∀ point,
      (images.map point).1 = Safe.meaningOn value region valueSafe point := fun point =>
        (Safe.Substitution.SafeKit.Images.lookup_map images .head point).trans
          (congrFun (congrArg Hom.toFun replacementSame) point)
  have maps : ∀ point, continuation (images.map point) := fun point => by
    rw [show images.map point = (Safe.meaningOn value region valueSafe point, point.val)
        from Prod.ext (head point) (tail point)]
    exact inside point
  obtain ⟨substituted, equal⟩ :=
    Safe.Substitution.denoteOn_subst Safe.Substitution.SafeKit.substitution body (Syntax.Binding.Substitution.single replacement) continuation
      region images maps bodySafe
  refine ⟨substituted, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join .prob right) (Space.Types.space ty)
  rw [Safe.Meaning.bind_glue (Syntax.Core.Phrase.ret value) body safe sourceSafe measurable bodySafe
      mass point]
  unfold SFinite.glue
  rw [SFinite.bindContext_apply, Safe.Meaning.ret_eq]
  show _ = SFinite.bind
      (Space.Monad.Laws.embed .prob (Space.Types.space first)
        (Space.Monad.Laws.unit .prob _ (Safe.meaningOn value region valueSafe point)))
      _
  rw [Space.Laws.embed_unit, SFinite.pure_bind]
  refine Eq.trans ?_
    (SFinite.extendZero_inside measurable
      (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space ty))
        (Hom.comp (Safe.meaningOn body continuation bodySafe) (region.bindMap continuation)))
      (point, Safe.meaningOn value region valueSafe point) (inside point)).symm
  show Space.Monad.Laws.embed right (Space.Types.space ty)
      (Safe.meaningOn (body.instantiate replacement) region substituted point) =
    Space.Monad.Laws.embed right (Space.Types.space ty)
      (Safe.meaningOn body continuation bodySafe
        ⟨(Safe.meaningOn value region valueSafe point, point.val), inside point⟩)
  have bodyPoint : Safe.meaningOn (body.instantiate replacement) region substituted point =
      Safe.meaningOn body continuation bodySafe
        ⟨(Safe.meaningOn value region valueSafe point, point.val), inside point⟩ :=
    (equal point).trans (congrArg _ (Subtype.ext (Prod.ext (head point) (tail point))))
  rw [bodyPoint]

/-- A point of some space, a value read from the point, and a binder value
lie in two nested continuation regions on a measurable set: the binder value
with the point's environment in the outer region, and the read value beside
them in the inner one. -/
private theorem nested_measurable {context : Syntax.Core.Ctx} {first bound : Syntax.Type.Ty}
    {region : Safe.Region context} {outer : Safe.Region (first :: context)}
    {inner : Safe.Region (bound :: first :: context)}
    (outerMeasurable :
      (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
        (region.bindRegion outer))
    (innerMeasurable : (Space.product outer.space (Space.Types.space bound)).toMeasurable.Measurable
      (outer.bindRegion inner))
    {domain : Space Space.Types.randomSource} (environmentMap : Hom domain region.space)
    (boundMap : Hom domain (Space.Types.space bound)) :
    (Space.product domain (Space.Types.space first)).toMeasurable.Measurable (fun pair =>
      ∃ _ : outer (pair.2, (environmentMap pair.1).val),
        inner (boundMap pair.1, (pair.2, (environmentMap pair.1).val))) := by
  let outerPairs : Measure.Set
      (Space.product domain (Space.Types.space first)).Carrier := fun pair =>
        outer (pair.2, (environmentMap pair.1).val)
  have outerPairsMeasurable :
      (Space.product domain (Space.Types.space first)).toMeasurable.Measurable outerPairs :=
    Hom.toMeasurable (Space.productMap environmentMap (Hom.identity _)) outerMeasurable
  let reading : Hom ((Space.product domain (Space.Types.space first)).subtype outerPairs)
      (Space.product outer.space (Space.Types.space bound)) :=
    Space.pair
      (Hom.subtypeLift
        (Hom.comp
          (Space.pair (Space.second _ _)
            (Hom.comp region.inclusion (Hom.comp environmentMap (Space.first _ _))))
          (Space.subtypeVal _ outerPairs))
        outer (fun point => point.property))
      (Hom.comp boundMap (Hom.comp (Space.first _ _) (Space.subtypeVal _ outerPairs)))
  have measured := @Space.subtype_measurable _ _ _ _ outerPairsMeasurable _
    (Hom.toMeasurable reading innerMeasurable)
  exact @measured

/-- THE BIND LAW at a point, at any continuation region: the source's law
bound to the continuation's, extended by zero off its region. -/
private theorem bind_at {context : Syntax.Core.Ctx} {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result))
    {region : Safe.Region context} {continuation : Safe.Region (first :: context)}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (sourceSafe : Safe source region)
    (measurable : (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
      (region.bindRegion continuation))
    (bodySafe : Safe body continuation)
    (mass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (Safe.meaningOn source region sourceSafe))
        (region.bindRegion continuation) point)
    (point : region.space.Carrier) :
    Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space result)
        (Safe.meaningOn (Syntax.Core.Phrase.bind source body) region safe point) =
      SFinite.bind
        (Space.Monad.Laws.embed left (Space.Types.space first)
          (Safe.meaningOn source region sourceSafe point))
        (Space.curry
          (SFinite.extendZero measurable
            (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space result))
              (Hom.comp (Safe.meaningOn body continuation bodySafe) (region.bindMap continuation))))
          point) :=
  (Safe.Meaning.bind_glue source body safe sourceSafe measurable bodySafe mass point).trans
    (SFinite.bindContext_apply _ _ point)

/-- Weakening beneath a binder reads the binder and the environment beneath the
new one. -/
private theorem lift_weaken_environment {context : Syntax.Core.Ctx} {top bound : Syntax.Type.Ty}
    (point : (Space.Types.environment (top :: bound :: context)).Carrier) :
    Space.Renaming.renameEnvironment (source := top :: context)
        (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound)) point =
      (point.1, point.2.2) :=
  Safe.Substitution.environment_ext _ _ fun boundVar =>
    (Space.Traversal.lookup_assemble _ boundVar point).trans
      (Space.Renaming.renamed_agreement (Syntax.Binding.Renaming.weaken bound) point.2
        point.2.2 (fun _ => rfl) point.1 boundVar)

/-- Returning the bound variable leaves a probability source, on every region
where the bind is safe. -/
@[trust_claim] theorem bind_return_lawRefines {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (program : Syntax.Core.Code context .prob ty) :
    LawRefines
      (Syntax.Core.Phrase.bind program
        (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var Syntax.Core.Var.head)))
      program := by
  intro region safe
  obtain ⟨sourceSafe, _⟩ := Safe.bind_safe_witness safe
  have returnSafe : Safe
      (Syntax.Core.Phrase.ret
        (Syntax.Core.Phrase.var (Syntax.Core.Var.head : Syntax.Core.Var (ty :: context) ty)))
      (region.extend ty) := Safe.ret (Safe.var _)
  have read : ∀ point : (region.extend ty).space.Carrier,
      Safe.meaningOn (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var Syntax.Core.Var.head))
          (region.extend ty) returnSafe point =
        Space.Monad.Laws.unit .prob _ point.val.1 := fun point =>
          (Safe.ret_apply _ returnSafe point).trans (congrArg (Space.Monad.Laws.unit .prob _).toFun
            (Safe.varOn_apply _ returnSafe.ret_value point))
  refine ⟨sourceSafe, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective .prob (Space.Types.space ty)
  refine Eq.trans ?_ (Safe.Meaning.bind_embed program _ safe sourceSafe returnSafe point).symm
  refine (SFinite.bind_unit _).symm.trans (congrArg (SFinite.bind _) (Hom.ext fun value => ?_))
  show _ = Space.Monad.Laws.embed .prob (Space.Types.space ty)
      (Safe.meaningOn (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var Syntax.Core.Var.head))
        (region.extend ty) returnSafe _)
  rw [read, Space.Laws.embed_unit]
  rfl

/-- Sequencing is associative at any source grade, on every region where the
nested bind is safe, read as s-finite laws: the two sequences join their grades
in different orders, which agree once the source grade is known. The rewrite's
continuation keeps the source values whose continuation puts no mass off the
outer continuation's region: a measurable set of full source mass, on which the
two sequences agree. -/
@[trust_claim] theorem bind_assoc_embed {context : Syntax.Core.Ctx}
    {first middle ty : Syntax.Type.Ty} {left inner outer : Syntax.Type.Grade}
    (program : Syntax.Core.Code context left first)
    (next : Syntax.Core.Code (first :: context) inner middle)
    (body : Syntax.Core.Code (middle :: context) outer ty) (region : Safe.Region context)
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.bind program next) body) region) :
    ∃ rewrittenSafe : Safe (Syntax.Core.Phrase.bind program
        (Syntax.Core.Phrase.bind next
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
        region,
      ∀ point,
        Space.Monad.Laws.embed (Syntax.Type.Grade.join left (Syntax.Type.Grade.join inner outer))
            (Space.Types.space ty) (Safe.meaningOn _ region rewrittenSafe point) =
          Space.Monad.Laws.embed (Syntax.Type.Grade.join (Syntax.Type.Grade.join left inner) outer)
            (Space.Types.space ty) (Safe.meaningOn _ region safe point) := by
  obtain ⟨outerSafe, bodyRegion, bodyMeasurable, bodySafe, bodyMass⟩ := Safe.bind_safe_witness safe
  obtain ⟨programSafe, sourceRegion, sourceMeasurable, nextSafe, sourceMass⟩ :=
    Safe.bind_safe_witness outerSafe
  let nextLaw := Hom.comp (Space.Monad.Laws.embed inner (Space.Types.space middle))
    (Hom.comp (Safe.meaningOn next sourceRegion nextSafe) (region.bindMap sourceRegion))
  let bodySection : Measure.Set (Space.product
    ((Space.product region.space (Space.Types.space first)).subtype
      (region.bindRegion sourceRegion))
    (Space.Types.space middle)).Carrier := fun pair => bodyRegion (pair.2, pair.1.val.1.val)
  have sectionMeasurable : (Space.product _ (Space.Types.space middle)).toMeasurable.Measurable
      bodySection :=
    Hom.toMeasurable
      (Space.productMap (Hom.comp (Space.first _ _) (Space.subtypeVal _ _)) (Hom.identity _))
      bodyMeasurable
  -- The source values whose continuation stays in the outer continuation's region.
  let kept : Safe.Region (first :: context) := fun point =>
    ∃ member : region point.2,
      ∃ inside : sourceRegion point,
        SFinite.safe nextLaw bodySection ⟨(⟨point.2, member⟩, point.1), inside⟩
  have keptMeasurable :
      (Space.product region.space (Space.Types.space first)).toMeasurable.Measurable
          (region.bindRegion kept) := by
    have same : region.bindRegion kept =
        fun pair =>
          ∃ inside : region.bindRegion sourceRegion pair,
            SFinite.safe nextLaw bodySection ⟨pair, inside⟩ := by
      funext pair
      exact propext ⟨fun ⟨_, held⟩ => held, fun held => ⟨pair.1.property, held⟩⟩
    rw [same]
    have measured := @Space.subtype_measurable _ _ _ _ sourceMeasurable _
      (@SFinite.safe_measurable _ _ nextLaw _ sectionMeasurable)
    exact @measured
  have expanded : ∀ point,
      Space.Monad.Laws.embed (Syntax.Type.Grade.join left inner) (Space.Types.space middle)
          (Safe.meaningOn (Syntax.Core.Phrase.bind program next) region outerSafe point) =
        SFinite.bind
          (Space.Monad.Laws.embed left (Space.Types.space first)
            (Safe.meaningOn program region programSafe point))
          (Space.curry (SFinite.extendZero sourceMeasurable nextLaw) point) :=
    bind_at program next outerSafe programSafe sourceMeasurable nextSafe sourceMass
  have keptMass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (Safe.meaningOn program region programSafe))
        (region.bindRegion kept) point := by
    intro point
    have composed :
        (SFinite.bind
                (Space.Monad.Laws.embed left (Space.Types.space first)
                  (Safe.meaningOn program region programSafe point))
                (Space.curry (SFinite.extendZero sourceMeasurable nextLaw) point)).val
              (Measure.Set.complement
                (SFinite.regionSection (region.bindRegion bodyRegion) point)) =
            Probability.Real.ENNReal.zero :=
      (congrArg
          (fun law : SFinite.Law (Space.Types.space middle) =>
            law.val
              (Measure.Set.complement (SFinite.regionSection (region.bindRegion bodyRegion) point)))
          (expanded point)).symm.trans
        (bodyMass point)
    obtain ⟨_, null⟩ := SFinite.bind_null_kernel _ _
      (SFinite.regionSection_measurable bodyMeasurable point) composed
    have sourceAE :
        (Space.Monad.Laws.embed left (Space.Types.space first)
              (Safe.meaningOn program region programSafe point)).val.AE
            (fun value => sourceRegion (value, point.val)) := sourceMass point
    exact (sourceAE.and null).mono fun value ⟨inside, massless⟩ =>
      ⟨point.property, inside,
        (congrArg
            (fun law : SFinite.Law (Space.Types.space middle) =>
              law.val (Measure.Set.complement
                (SFinite.regionSection (region.bindRegion bodyRegion) point)))
            (SFinite.extendZero_inside sourceMeasurable nextLaw (point, value) inside)).symm.trans
          massless⟩
  have keptInside : ∀ point, kept point → sourceRegion point := fun _ ⟨_, inside, _⟩ => inside
  have nextKept : Safe next kept := Safe.safe_restrict next keptInside nextSafe
  -- The outer continuation reads the outer result beside the environment.
  let lifted : Safe.Region (middle :: first :: context) := fun point =>
    bodyRegion (point.1, point.2.2)
  have keptRegion : ∀ point : kept.space.Carrier, region point.val.2 := fun point =>
    match point.property with
    | ⟨member, _⟩ => member
  have liftedMeasurable :
      (Space.product kept.space (Space.Types.space middle)).toMeasurable.Measurable
          (kept.bindRegion lifted) :=
    Hom.toMeasurable
      (Space.productMap
        (Hom.subtypeLift (Hom.comp (Space.second _ _) kept.inclusion) region keptRegion)
        (Hom.identity _))
      bodyMeasurable
  have liftedEnvironment : ∀ point : (Space.Types.environment (middle :: first :: context)).Carrier,
      Space.Renaming.renameEnvironment (source := middle :: context)
          (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)) point =
        (point.1, point.2.2) := lift_weaken_environment
  have liftedMaps : ∀ point : lifted.space.Carrier,
      bodyRegion (Space.Renaming.renameEnvironment (source := middle :: context)
        (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))
        point.val) := fun point => by
    rw [liftedEnvironment]
    exact point.property
  have renamedSafe : Safe
      (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))) lifted :=
    Safe.renameOn body _ liftedMaps bodySafe
  have liftedMass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed inner (Space.Types.space middle))
          (Safe.meaningOn next kept nextKept))
        (kept.bindRegion lifted) point := by
    intro point
    obtain ⟨member, inside, massless⟩ := point.property
    have same : Safe.meaningOn next kept nextKept point =
        Safe.meaningOn next sourceRegion nextSafe ⟨point.val, inside⟩ :=
      Safe.meaningOn_coherent next _ _ _ _
    show (Space.Monad.Laws.embed inner (Space.Types.space middle)
          (Safe.meaningOn next kept nextKept point)).val
        _ = _
    rw [same]
    exact massless
  have innerSafe : Safe
      (Syntax.Core.Phrase.bind next
        (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))))
      kept := Safe.bind_safe_on _ _ nextKept lifted liftedMeasurable renamedSafe liftedMass
  have rewrittenSafe : Safe
      (Syntax.Core.Phrase.bind program
        (Syntax.Core.Phrase.bind next
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
      region := Safe.bind_safe_on _ _ programSafe kept keptMeasurable innerSafe keptMass
  refine ⟨rewrittenSafe, fun point => ?_⟩
  have rewritten : Space.Monad.Laws.embed
        (Syntax.Type.Grade.join left (Syntax.Type.Grade.join inner outer))
        (Space.Types.space ty) (Safe.meaningOn _ region rewrittenSafe point) = _ :=
    bind_at program _ rewrittenSafe programSafe keptMeasurable innerSafe keptMass point
  have original : Space.Monad.Laws.embed
        (Syntax.Type.Grade.join (Syntax.Type.Grade.join left inner) outer) (Space.Types.space ty)
        (Safe.meaningOn _ region safe point) =
      SFinite.bind
        (Space.Monad.Laws.embed (Syntax.Type.Grade.join left inner) (Space.Types.space middle)
          (Safe.meaningOn (Syntax.Core.Phrase.bind program next) region outerSafe point))
        _ :=
    bind_at (Syntax.Core.Phrase.bind program next) body safe outerSafe bodyMeasurable bodySafe
      bodyMass point
  rw [rewritten, original, expanded, SFinite.bind_assoc]
  have keptAE :
      (Space.Monad.Laws.embed left (Space.Types.space first)
            (Safe.meaningOn program region programSafe point)).val.AE
          (fun value => kept (value, point.val)) := keptMass point
  refine SFinite.concentrated_of_ae _ keptAE _ _ fun value held => ?_
  obtain ⟨_, inside, massless⟩ := id held
  refine (SFinite.extendZero_inside keptMeasurable _ (point, value) held).trans ?_
  refine (bind_at next _ innerSafe nextKept liftedMeasurable renamedSafe liftedMass
      ⟨(value, point.val), held⟩).trans
    (Eq.trans ?_
      (congrArg
        (fun law =>
          SFinite.bind law
            (Space.curry
              (SFinite.extendZero bodyMeasurable
                (Hom.comp (Space.Monad.Laws.embed outer (Space.Types.space ty))
                  (Hom.comp (Safe.meaningOn body bodyRegion bodySafe) (region.bindMap bodyRegion))))
              point))
        (SFinite.extendZero_inside sourceMeasurable nextLaw (point, value) inside)).symm)
  have same : Safe.meaningOn next kept nextKept ⟨(value, point.val), held⟩ =
      Safe.meaningOn next sourceRegion nextSafe ⟨(value, point.val), inside⟩ :=
    Safe.meaningOn_coherent next _ _ _ _
  rw [same]
  have nextAE :
      (Space.Monad.Laws.embed inner (Space.Types.space middle)
            (Safe.meaningOn next sourceRegion nextSafe ⟨(value, point.val), inside⟩)).val.AE
          (fun result => bodyRegion (result, point.val)) := massless
  refine SFinite.concentrated_of_ae _ nextAE _ _ fun result stays => ?_
  refine (SFinite.extendZero_inside liftedMeasurable _ (⟨(value, point.val), held⟩, result)
      stays).trans
    (Eq.trans ?_ (SFinite.extendZero_inside bodyMeasurable _ (point, result) stays).symm)
  exact congrArg (Space.Monad.Laws.embed outer (Space.Types.space ty)).toFun
    ((Safe.Meaning.rename_on body _ liftedMaps bodySafe renamedSafe _).trans
      (congrArg _ (Subtype.ext (liftedEnvironment _))))

/-- Sequencing after a probability source is associative, on every region
where the nested bind is safe (`bind_assoc_embed`). -/
@[trust_claim] theorem bind_assoc_lawRefines {context : Syntax.Core.Ctx}
    {first middle ty : Syntax.Type.Ty} {inner outer : Syntax.Type.Grade}
    (program : Syntax.Core.Code context .prob first)
    (next : Syntax.Core.Code (first :: context) inner middle)
    (body : Syntax.Core.Code (middle :: context) outer ty) :
    LawRefines (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.bind (left := .prob) program next) body)
      (Syntax.Core.Phrase.bind (left := .prob) program
        (Syntax.Core.Phrase.bind next
          (body.rename
            (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))))) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := bind_assoc_embed program next body region safe
  exact ⟨rewrittenSafe, Hom.ext fun point =>
    Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join inner outer) (Space.Types.space ty)
      (same point)⟩

/-- Sequencing after an s-finite source is associative, on every region where
the nested bind is safe (`bind_assoc_embed`). -/
@[trust_claim] theorem bind_assoc_sfin_lawRefines {context : Syntax.Core.Ctx}
    {first middle ty : Syntax.Type.Ty} {inner outer : Syntax.Type.Grade}
    (program : Syntax.Core.Code context .sfin first)
    (next : Syntax.Core.Code (first :: context) inner middle)
    (body : Syntax.Core.Code (middle :: context) outer ty) :
    LawRefines (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.bind (left := .sfin) program next) body)
      (Syntax.Core.Phrase.bind (left := .sfin) (right := Syntax.Type.Grade.join inner outer) program
        (Syntax.Core.Phrase.bind next
          (body.rename
            (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first))))) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := bind_assoc_embed program next body region safe
  exact ⟨rewrittenSafe, Hom.ext fun point =>
    Space.Monad.Laws.embed_injective .sfin (Space.Types.space ty) (same point)⟩

/-- A return after a probability source groups with the source when what follows
reads only the returned value: the converse of `bind_assoc_lawRefines` at a
return, on every region where the sequence is safe. What follows is asked to be
safe on every region, because the grouped bind holds it beneath the returned
value alone, where no region of the source's values constrains it. -/
@[trust_claim] theorem ret_regroup_lawRefines {context : Syntax.Core.Ctx}
    {first middle ty : Syntax.Type.Ty} {outer : Syntax.Type.Grade}
    (program : Syntax.Core.Code context .prob first)
    (value : Syntax.Core.Val (first :: context) middle)
    (body : Syntax.Core.Code (middle :: context) outer ty)
    (bodySafe : Safe body Measure.Set.univ) :
    LawRefines
      (Syntax.Core.Phrase.bind (left := .prob) program
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value)
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Phrase.bind (left := .prob) program (Syntax.Core.Phrase.ret value)) body) := by
  intro region safe
  obtain ⟨programSafe, sourceRegion, sourceMeasurable, innerSafe, sourceMass⟩ :=
    Safe.bind_safe_witness safe
  have groupedSafe :=
    Safe.Meaning.bind_safe
      (Syntax.Core.Phrase.bind (left := .prob) program (Syntax.Core.Phrase.ret value)) body
      (Safe.bind_safe_on program (Syntax.Core.Phrase.ret value) programSafe sourceRegion
        sourceMeasurable (Safe.bind_source innerSafe) sourceMass)
      (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  obtain ⟨_, same⟩ :=
    bind_assoc_lawRefines program (Syntax.Core.Phrase.ret value) body region groupedSafe
  exact ⟨groupedSafe, same.symm⟩

/-- A return after an s-finite source groups with the source when what follows
reads only the returned value (`ret_regroup_lawRefines`). -/
@[trust_claim] theorem ret_regroup_sfin_lawRefines {context : Syntax.Core.Ctx}
    {first middle ty : Syntax.Type.Ty} {outer : Syntax.Type.Grade}
    (program : Syntax.Core.Code context .sfin first)
    (value : Syntax.Core.Val (first :: context) middle)
    (body : Syntax.Core.Code (middle :: context) outer ty)
    (bodySafe : Safe body Measure.Set.univ) :
    LawRefines
      (Syntax.Core.Phrase.bind (left := .sfin) program
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value)
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Phrase.bind (left := .sfin) program (Syntax.Core.Phrase.ret value)) body) := by
  intro region safe
  obtain ⟨programSafe, sourceRegion, sourceMeasurable, innerSafe, sourceMass⟩ :=
    Safe.bind_safe_witness safe
  have groupedSafe :=
    Safe.Meaning.bind_safe
      (Syntax.Core.Phrase.bind (left := .sfin) program (Syntax.Core.Phrase.ret value)) body
      (Safe.bind_safe_on program (Syntax.Core.Phrase.ret value) programSafe sourceRegion
        sourceMeasurable (Safe.bind_source innerSafe) sourceMass)
      (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)
  obtain ⟨_, same⟩ :=
    bind_assoc_sfin_lawRefines program (Syntax.Core.Phrase.ret value) body region groupedSafe
  exact ⟨groupedSafe, same.symm⟩

/-- A returned value that does not read a bind's value may be bound before the
bind, on every region where the bind is safe: the continuation then reads the
two in exchanged order. The value is asked to be safe on every region, because
the program holds it only beneath the bind's variable. The rewrite's
continuation keeps the values whose source then stays in both continuation
regions: a measurable set that holds the returned value. -/
@[trust_claim] theorem ret_interchange_lawRefines {context : Syntax.Core.Ctx}
    {first bound ty : Syntax.Type.Ty} {left right : Syntax.Type.Grade}
    (program : Syntax.Core.Code context left first) (value : Syntax.Core.Val context bound)
    (body : Syntax.Core.Code (bound :: first :: context) right ty)
    (valueSafe : ∀ region : Safe.Region context, Safe value region) :
    LawRefines
      (Syntax.Core.Phrase.bind program
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret (value.weaken first)) body))
      (@Syntax.Core.Phrase.bind context bound ty .prob (Syntax.Type.Grade.join left right)
        (Syntax.Core.Phrase.ret value)
        (Syntax.Core.Phrase.bind (program.weaken bound) (body.rename Space.Laws.swap))) := by
  intro region safe
  obtain ⟨programSafe, sourceRegion, sourceMeasurable, innerSafe, sourceMass⟩ :=
    Safe.bind_safe_witness safe
  obtain ⟨weakRetSafe, bodyRegion, bodyMeasurable, bodySafe, bodyMass⟩ :=
    Safe.bind_safe_witness innerSafe
  have weakSafe : Safe (value.weaken first) sourceRegion := weakRetSafe.ret_value
  have valueAt : ∀ point : region.space.Carrier,
      Safe.meaningOn value region (valueSafe region) point =
        Safe.Meaning.meaning value (valueSafe Measure.Set.univ) point.val := fun point =>
          Safe.Meaning.meaningOn_eq_meaning value _ _ point
  have weakAt : ∀ point : sourceRegion.space.Carrier,
      Safe.meaningOn (value.weaken first) sourceRegion weakSafe point =
        Safe.Meaning.meaning value (valueSafe Measure.Set.univ) point.val.2 := fun point =>
          (Safe.Meaning.rename_on value (Syntax.Binding.Renaming.weaken first)
              (region := Measure.Set.univ) (fun _ => trivial) (valueSafe _) weakSafe point).trans
            ((Safe.Meaning.meaning_apply _ _ _).symm.trans (congrArg
              (Safe.Meaning.meaning value (valueSafe Measure.Set.univ)).toFun
              (Safe.Meaning.renameEnvironment_weaken point.val)))
  -- The returned value lies in the continuation's region beside each source value.
  have weakInside : ∀ point : sourceRegion.space.Carrier,
      bodyRegion (Safe.Meaning.meaning value (valueSafe Measure.Set.univ) point.val.2,
        point.val) := fun point => by
    have inside :=
      (unit_null_iff (SFinite.regionSection_measurable bodyMeasurable point)
          (Safe.meaningOn (value.weaken first) sourceRegion weakSafe point)).mp
        (by
          have held := bodyMass point
          rw [Safe.Meaning.ret_eq] at held
          exact held)
    rw [weakAt] at inside
    exact inside
  let programLaws := Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
    (Hom.comp (Safe.meaningOn program region programSafe) (Space.first _ (Space.Types.space bound)))
  let pairs : Measure.Set (Space.product (Space.product region.space (Space.Types.space bound))
    (Space.Types.space first)).Carrier := fun pair =>
      ∃ _ : sourceRegion (pair.2, pair.1.1.val), bodyRegion (pair.1.2, (pair.2, pair.1.1.val))
  have pairsMeasurable : (Space.product _ (Space.Types.space first)).toMeasurable.Measurable
      pairs :=
    nested_measurable sourceMeasurable bodyMeasurable (Space.first _ _) (Space.second _ _)
  -- The bound values beside which the source stays in both continuation regions.
  let kept : Safe.Region (bound :: context) := fun point =>
    ∃ member : region point.2, SFinite.safe programLaws pairs (⟨point.2, member⟩, point.1)
  have keptMeasurable :
      (Space.product region.space (Space.Types.space bound)).toMeasurable.Measurable
          (region.bindRegion kept) := by
    have same : region.bindRegion kept = SFinite.safe programLaws pairs := by
      funext pair
      exact propext ⟨fun ⟨_, held⟩ => held, fun held => ⟨pair.1.property, held⟩⟩
    rw [same]
    have measured := @SFinite.safe_measurable _ _ programLaws _ pairsMeasurable
    exact @measured
  have pairsAE : ∀ point : region.space.Carrier,
      (Space.Monad.Laws.embed left (Space.Types.space first)
          (Safe.meaningOn program region programSafe point)).val.AE
        (fun source =>
          ∃ _ : sourceRegion (source, point.val),
            bodyRegion (Safe.Meaning.meaning value (valueSafe Measure.Set.univ) point.val,
              (source, point.val))) := fun point => by
    have sourceAE :
        (Space.Monad.Laws.embed left (Space.Types.space first)
              (Safe.meaningOn program region programSafe point)).val.AE
            (fun source => sourceRegion (source, point.val)) := sourceMass point
    exact sourceAE.mono fun source inside => ⟨inside, weakInside ⟨(source, point.val), inside⟩⟩
  have valueKept : ∀ point : region.space.Carrier,
      kept (Safe.meaningOn value region (valueSafe region) point, point.val) := fun point => by
    refine ⟨point.property, ?_⟩
    show (Space.Monad.Laws.embed left (Space.Types.space first)
          (Safe.meaningOn program region programSafe point)).val
        _ = _
    rw [valueAt]
    exact pairsAE point
  have keptMass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space bound))
          (Safe.meaningOn (Syntax.Core.Phrase.ret value) region (Safe.ret (valueSafe region))))
        (region.bindRegion kept) point := fun point => by
    rw [Safe.Meaning.ret_eq]
    exact (unit_null_iff (SFinite.regionSection_measurable keptMeasurable point)
        (Safe.meaningOn value region (valueSafe region) point)).mpr
      (valueKept point)
  have keptRegion : ∀ point : kept.space.Carrier, region point.val.2 := fun point =>
    match point.property with
    | ⟨member, _⟩ => member
  have weakMaps : ∀ point : kept.space.Carrier,
      region (Space.Renaming.renameEnvironment (source := context)
        (Syntax.Binding.Renaming.weaken bound) point.val) := fun point => by
    rw [Safe.Meaning.renameEnvironment_weaken]
    exact keptRegion point
  have programKept : Safe (program.weaken bound) kept :=
    Safe.renameOn program (Syntax.Binding.Renaming.weaken bound) weakMaps programSafe
  have programAt : ∀ point : kept.space.Carrier,
      Safe.meaningOn (program.weaken bound) kept programKept point =
        Safe.meaningOn program region programSafe ⟨point.val.2, keptRegion point⟩ := fun point =>
          (Safe.Meaning.rename_on program (Syntax.Binding.Renaming.weaken bound) weakMaps
              programSafe programKept point).trans
            (congrArg _ (Subtype.ext (Safe.Meaning.renameEnvironment_weaken point.val)))
  -- The exchanged continuation's region: the original's, read through the exchange.
  let exchanged : Safe.Region (first :: bound :: context) := fun point =>
    ∃ _ : sourceRegion (point.1, point.2.2), bodyRegion (point.2.1, (point.1, point.2.2))
  have exchangedMeasurable :
      (Space.product kept.space (Space.Types.space first)).toMeasurable.Measurable
          (kept.bindRegion exchanged) :=
    nested_measurable sourceMeasurable bodyMeasurable
      (Hom.subtypeLift (Hom.comp (Space.second _ _) kept.inclusion) region keptRegion)
      (Hom.comp (Space.first _ _) kept.inclusion)
  have swapEnvironment : ∀ point : (Space.Types.environment (first :: bound :: context)).Carrier,
      Space.Renaming.renameEnvironment (source := bound :: first :: context) Space.Laws.swap point =
        (point.2.1, (point.1, point.2.2)) := fun point =>
          Safe.Substitution.environment_ext _ _ fun boundVar =>
            (Space.Traversal.lookup_assemble _ boundVar point).trans
              (Space.Laws.swap_agreement point.1 point.2.1 point.2.2 boundVar)
  have swapMaps : ∀ point : exchanged.space.Carrier,
      bodyRegion (Space.Renaming.renameEnvironment (source := bound :: first :: context)
        Space.Laws.swap point.val) := fun point => by
    rw [swapEnvironment]
    exact match point.property with
    | ⟨_, inside⟩ => inside
  have swappedSafe : Safe (body.rename Space.Laws.swap) exchanged :=
    Safe.renameOn body Space.Laws.swap swapMaps bodySafe
  have exchangedMass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed left (Space.Types.space first))
          (Safe.meaningOn (program.weaken bound) kept programKept))
        (kept.bindRegion exchanged) point := by
    intro point
    obtain ⟨_, massless⟩ := point.property
    show (Space.Monad.Laws.embed left (Space.Types.space first)
          (Safe.meaningOn (program.weaken bound) kept programKept point)).val
        _ = _
    rw [programAt]
    exact massless
  have rewrittenInner : Safe
      (Syntax.Core.Phrase.bind (program.weaken bound) (body.rename Space.Laws.swap)) kept :=
    Safe.bind_safe_on _ _ programKept exchanged exchangedMeasurable swappedSafe exchangedMass
  have rewrittenSafe : Safe
      (@Syntax.Core.Phrase.bind context bound ty .prob (Syntax.Type.Grade.join left right)
        (Syntax.Core.Phrase.ret value)
        (Syntax.Core.Phrase.bind (program.weaken bound) (body.rename Space.Laws.swap)))
      region :=
    Safe.bind_safe_on _ _ (Safe.ret (valueSafe region)) kept keptMeasurable rewrittenInner keptMass
  refine ⟨rewrittenSafe, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join left right) (Space.Types.space ty)
  have rewritten : Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space ty)
        (Safe.meaningOn _ region rewrittenSafe point) =
      SFinite.bind
        (Space.Monad.Laws.embed .prob (Space.Types.space bound)
          (Space.Monad.Laws.unit .prob _ (Safe.meaningOn value region (valueSafe region) point)))
        _ :=
    (bind_at (Syntax.Core.Phrase.ret value) _ rewrittenSafe (Safe.ret (valueSafe region))
        keptMeasurable rewrittenInner keptMass point).trans
      (by rw [Safe.ret_apply])
  have original : Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space ty)
        (Safe.meaningOn _ region safe point) = _ :=
    bind_at program _ safe programSafe sourceMeasurable innerSafe sourceMass point
  rw [rewritten, original, Space.Laws.embed_unit, SFinite.pure_bind]
  let keptPoint : kept.space.Carrier :=
    ⟨(Safe.meaningOn value region (valueSafe region) point, point.val), valueKept point⟩
  refine (SFinite.extendZero_inside keptMeasurable _ (point, keptPoint.val.1)
      (valueKept point)).trans
    ?_
  refine (bind_at (program.weaken bound) _ rewrittenInner programKept exchangedMeasurable
      swappedSafe exchangedMass keptPoint).trans
    ?_
  rw [programAt]
  refine SFinite.concentrated_of_ae _ (pairsAE point) _ _ fun source ⟨inside, inBody⟩ => ?_
  have pairInside : kept.bindRegion exchanged (keptPoint, source) :=
    ⟨inside, by
      show bodyRegion (Safe.meaningOn value region (valueSafe region) point, (source, point.val))
      rw [valueAt]
      exact inBody⟩
  refine (SFinite.extendZero_inside exchangedMeasurable _ (keptPoint, source) pairInside).trans ?_
  refine Eq.trans ?_ (SFinite.extendZero_inside sourceMeasurable _ (point, source) inside).symm
  let sourcePoint : sourceRegion.space.Carrier := ⟨(source, point.val), inside⟩
  refine Eq.trans ?_
    (bind_at (Syntax.Core.Phrase.ret (value.weaken first)) body innerSafe weakRetSafe bodyMeasurable
      bodySafe bodyMass sourcePoint).symm
  rw [Safe.ret_apply (value.weaken first) weakRetSafe sourcePoint]
  show _ = SFinite.bind
      (Space.Monad.Laws.embed .prob (Space.Types.space bound)
        (Space.Monad.Laws.unit .prob _
          (Safe.meaningOn (value.weaken first) sourceRegion weakSafe sourcePoint)))
      _
  rw [Space.Laws.embed_unit, SFinite.pure_bind]
  have bodyInside : bodyRegion
      (Safe.meaningOn (value.weaken first) sourceRegion weakSafe sourcePoint, sourcePoint.val) :=
    (unit_null_iff (SFinite.regionSection_measurable bodyMeasurable sourcePoint)
        (Safe.meaningOn (value.weaken first) sourceRegion weakSafe sourcePoint)).mp
      (by
        have held := bodyMass sourcePoint
        rw [Safe.Meaning.ret_eq] at held
        exact held)
  refine Eq.trans ?_
    (SFinite.extendZero_inside bodyMeasurable _
      (sourcePoint, Safe.meaningOn (value.weaken first) sourceRegion weakSafe sourcePoint)
      bodyInside).symm
  exact congrArg (Space.Monad.Laws.embed right (Space.Types.space ty)).toFun
    ((Safe.Meaning.rename_on body Space.Laws.swap swapMaps bodySafe swappedSafe _).trans (congrArg _
      (Subtype.ext ((swapEnvironment _).trans
        (Prod.ext ((valueAt point).trans (weakAt sourcePoint).symm) rfl)))))

/-- A case split whose branches rewrite rewrites, with its scrutinee kept. Each
branch is read only on the case region its scrutinee selects. -/
@[trust_claim] theorem sumCases_congr_lawRefines {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    {first newFirst : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second newSecond : Syntax.Core.Phrase (right :: context) (.code grade result)}
    (firsts : LawRefines first newFirst) (seconds : LawRefines second newSecond) :
    LawRefines (Syntax.Core.Phrase.sumCases scrutinee first second)
      (Syntax.Core.Phrase.sumCases scrutinee newFirst newSecond) := by
  intro region safe
  obtain ⟨newFirstSafe, firstEqual⟩ := firsts _ safe.sumCases_first
  obtain ⟨newSecondSafe, secondEqual⟩ := seconds _ safe.sumCases_second
  have rewrittenSafe : Safe (Syntax.Core.Phrase.sumCases scrutinee newFirst newSecond) region :=
    Safe.sumCases safe.sumCases_scrutinee newFirstSafe newSecondSafe
  refine ⟨rewrittenSafe, Hom.ext fun point => ?_⟩
  rcases tagged : Safe.meaningOn scrutinee region safe.sumCases_scrutinee point with value | value
  · rw [Safe.Region.sumCasesOn_left scrutinee newFirst newSecond rewrittenSafe _ newFirstSafe point
        tagged,
      Safe.Region.sumCasesOn_left scrutinee first second safe _ safe.sumCases_first point tagged]
    exact congrFun (congrArg Hom.toFun firstEqual) _
  · rw [Safe.Region.sumCasesOn_right scrutinee newFirst newSecond rewrittenSafe _ newSecondSafe
        point tagged,
      Safe.Region.sumCasesOn_right scrutinee first second safe _ safe.sumCases_second point tagged]
    exact congrFun (congrArg Hom.toFun secondEqual) _

/-- A case split on a left injection rewrites to its left branch at the
payload, on every region where the case split is safe. -/
@[trust_claim] theorem sumCases_inl_lawRefines {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val left))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result)) :
    LawRefines (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inl value) first second)
      (first.instantiate value) := by
  intro region safe
  obtain ⟨selected, equal⟩ :=
    Safe.Region.sumCases_inl_safe value first second safe (Safe.inl_child safe.sumCases_scrutinee)
  exact ⟨selected, Hom.ext fun point => (equal point).symm⟩

/-- A case split on a right injection rewrites to its right branch at the
payload, on every region where the case split is safe. -/
@[trust_claim] theorem sumCases_inr_lawRefines {context : Syntax.Core.Ctx}
    {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val right))
    (first : Syntax.Core.Phrase (left :: context) (.code grade result))
    (second : Syntax.Core.Phrase (right :: context) (.code grade result)) :
    LawRefines (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inr value) first second)
      (second.instantiate value) := by
  intro region safe
  obtain ⟨selected, equal⟩ :=
    Safe.Region.sumCases_inr_safe value first second safe (Safe.inr_child safe.sumCases_scrutinee)
  exact ⟨selected, Hom.ext fun point => (equal point).symm⟩

/-- A branch that reads as a case split does at the environment beneath its
binder, bound into the case split's continuation weakened past that binder:
safe on the branch's region, with the bind's law there. Its continuation reads
the outer continuation's region beneath the binder. -/
private theorem bind_branch {context : Syntax.Core.Ctx} {bound first ty : Syntax.Type.Ty}
    {grade outer : Syntax.Type.Grade} (cases : Syntax.Core.Phrase context (.code grade first))
    (branch : Syntax.Core.Phrase (bound :: context) (.code grade first))
    (body : Syntax.Core.Phrase (first :: context) (.code outer ty)) {region : Safe.Region context}
    {branchRegion : Safe.Region (bound :: context)}
    (safe : Safe (Syntax.Core.Phrase.bind cases body) region) (branchSafe : Safe branch branchRegion)
    (inside : ∀ point : branchRegion.space.Carrier, region point.val.2)
    (reads : ∀ point : branchRegion.space.Carrier,
      Safe.meaningOn branch branchRegion branchSafe point =
        Safe.meaningOn cases region safe.bind_source ⟨point.val.2, inside point⟩) :
    ∃ boundSafe : Safe (Syntax.Core.Phrase.bind branch
        (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound))))
        branchRegion,
      ∀ point,
        Space.Monad.Laws.embed (Syntax.Type.Grade.join grade outer) (Space.Types.space ty)
            (Safe.meaningOn _ branchRegion boundSafe point) =
          Space.Monad.Laws.embed (Syntax.Type.Grade.join grade outer) (Space.Types.space ty)
            (Safe.meaningOn _ region safe ⟨point.val.2, inside point⟩) := by
  obtain ⟨casesSafe, continuation, measurable, bodySafe, mass⟩ := Safe.bind_safe_witness safe
  let lifted : Safe.Region (first :: bound :: context) := fun point =>
    continuation (point.1, point.2.2)
  have liftedMeasurable :
      (Space.product branchRegion.space (Space.Types.space first)).toMeasurable.Measurable
          (branchRegion.bindRegion lifted) :=
    Hom.toMeasurable
      (Space.productMap
        (Hom.subtypeLift (Hom.comp (Space.second _ _) branchRegion.inclusion) region inside)
        (Hom.identity _))
      measurable
  have liftedMaps : ∀ point : lifted.space.Carrier,
      continuation (Space.Renaming.renameEnvironment (source := first :: context)
        (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound)) point.val) :=
    fun point => by
      rw [lift_weaken_environment]
      exact point.property
  have renamedSafe : Safe
      (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound))) lifted :=
    Safe.renameOn body _ liftedMaps bodySafe
  have liftedMass : ∀ point,
      SFinite.safe
        (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space first))
          (Safe.meaningOn branch branchRegion branchSafe))
        (branchRegion.bindRegion lifted) point := by
    intro point
    show (Space.Monad.Laws.embed grade (Space.Types.space first)
          (Safe.meaningOn branch branchRegion branchSafe point)).val _ = _
    rw [reads point]
    exact mass ⟨point.val.2, inside point⟩
  have boundSafe : Safe (Syntax.Core.Phrase.bind branch
      (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken bound))))
      branchRegion :=
    Safe.bind_safe_on _ _ branchSafe lifted liftedMeasurable renamedSafe liftedMass
  refine ⟨boundSafe, fun point => ?_⟩
  rw [bind_at branch _ boundSafe branchSafe liftedMeasurable renamedSafe liftedMass point,
    bind_at cases body safe casesSafe measurable bodySafe mass ⟨point.val.2, inside point⟩,
    reads point]
  refine SFinite.bind_congr rfl fun value => ?_
  by_cases held : continuation (value, point.val.2)
  · refine (SFinite.extendZero_inside liftedMeasurable _ (point, value) held).trans
      (Eq.trans ?_ (SFinite.extendZero_inside measurable _ (⟨point.val.2, inside point⟩, value)
        held).symm)
    exact congrArg (Space.Monad.Laws.embed outer (Space.Types.space ty)).toFun
      ((Safe.Meaning.rename_on body _ liftedMaps bodySafe renamedSafe _).trans
        (congrArg _ (Subtype.ext (lift_weaken_environment _))))
  · exact (SFinite.extendZero_outside liftedMeasurable _ (point, value) held).trans
      (SFinite.extendZero_outside measurable _ (⟨point.val.2, inside point⟩, value) held).symm

/-- A bind of a case split rewrites to the case split of the binds of its
branches, the continuation weakened past each branch's binder (a commuting
conversion), on every region where the bind is safe. Each branch's continuation
reads the outer continuation's region beneath the branch's binder. -/
@[trust_claim] theorem bind_sumCases_lawRefines {context : Syntax.Core.Ctx}
    {left right first ty : Syntax.Type.Ty} {grade outer : Syntax.Type.Grade}
    (scrutinee : Syntax.Core.Phrase context (.val (.sum left right)))
    (firstBranch : Syntax.Core.Phrase (left :: context) (.code grade first))
    (secondBranch : Syntax.Core.Phrase (right :: context) (.code grade first))
    (body : Syntax.Core.Phrase (first :: context) (.code outer ty)) :
    LawRefines (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.sumCases scrutinee firstBranch secondBranch)
        body)
      (Syntax.Core.Phrase.sumCases scrutinee
        (Syntax.Core.Phrase.bind firstBranch
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken left))))
        (Syntax.Core.Phrase.bind secondBranch
          (body.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken right))))) := by
  intro region safe
  have casesSafe := Safe.bind_source safe
  have scrutineeSafe := Safe.sumCases_scrutinee casesSafe
  obtain ⟨firstBound, firstSame⟩ := bind_branch _ firstBranch body safe
    (Safe.sumCases_first casesSafe) (fun point => match point.property with
      | ⟨member, _⟩ => member)
    (fun point => by
      obtain ⟨member, tagged⟩ := point.property
      exact (Safe.Region.sumCasesOn_left scrutinee firstBranch secondBranch casesSafe
        scrutineeSafe (Safe.sumCases_first casesSafe) ⟨point.val.2, member⟩ tagged).symm)
  obtain ⟨secondBound, secondSame⟩ := bind_branch _ secondBranch body safe
    (Safe.sumCases_second casesSafe) (fun point => match point.property with
      | ⟨member, _⟩ => member)
    (fun point => by
      obtain ⟨member, tagged⟩ := point.property
      exact (Safe.Region.sumCasesOn_right scrutinee firstBranch secondBranch casesSafe
        scrutineeSafe (Safe.sumCases_second casesSafe) ⟨point.val.2, member⟩ tagged).symm)
  have rewrittenSafe := Safe.sumCases scrutineeSafe firstBound secondBound
  refine ⟨rewrittenSafe, Hom.ext fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join grade outer) (Space.Types.space ty)
  rcases tagged : Safe.meaningOn scrutinee region scrutineeSafe point with value | value
  · rw [Safe.Region.sumCasesOn_left scrutinee _ _ rewrittenSafe scrutineeSafe firstBound point tagged]
    exact firstSame ⟨(value, point.val), point.property, tagged⟩
  · rw [Safe.Region.sumCasesOn_right scrutinee _ _ rewrittenSafe scrutineeSafe secondBound point
      tagged]
    exact secondSame ⟨(value, point.val), point.property, tagged⟩

/-- A `vmap` whose body rewrites rewrites, with its tensor kept, at every shape,
empty extents included. The body is read only on the tensor's lanes. -/
@[trust_claim] theorem vmap_congr_lawRefines {context : Syntax.Core.Ctx} {shape : Syntax.Type.Shape}
    {argument result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (values : Syntax.Core.Phrase context (.val (.tensor shape argument)))
    {body newBody : Syntax.Core.Phrase (argument :: context) (.code grade result)}
    (bodies : LawRefines body newBody) :
    LawRefines (Syntax.Core.Phrase.vmap values body) (Syntax.Core.Phrase.vmap values newBody) := by
  intro region safe
  obtain ⟨newBodySafe, bodyEqual⟩ := bodies _ safe.vmap_body
  have rewrittenSafe : Safe (Syntax.Core.Phrase.vmap values newBody) region :=
    Safe.vmap safe.vmap_values newBodySafe
  refine ⟨rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.vmapOn_apply values newBody rewrittenSafe point,
    Safe.vmapOn_apply values body safe point]
  exact congrArg
    (fun (bodyLaw : Hom (region.lanes (Safe.meaningOn values region safe.vmap_values)).space
      (Space.Values.judgmentSpace (.code grade result))) =>
        Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result)
          ((Space.Tensor.Laws.product grade shape fun index =>
              Hom.comp bodyLaw
                (region.laneMap (Safe.meaningOn values region safe.vmap_values) index))
            point))
    bodyEqual

/-- A fold whose initial code and step rewrite rewrites, with its rows kept. The
step is read only at the elements and states over the region. -/
@[trust_claim] theorem foldM_congr_lawRefines {context : Syntax.Core.Ctx}
    {element state : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {initial newInitial : Syntax.Core.Phrase context (.code grade state)}
    {step newStep : Syntax.Core.Phrase (element :: state :: context) (.code grade state)}
    (rows : Syntax.Core.Phrase context (.val (.list element)))
    (initials : LawRefines initial newInitial) (steps : LawRefines step newStep) :
    LawRefines (Syntax.Core.Phrase.foldM initial step rows)
      (Syntax.Core.Phrase.foldM newInitial newStep rows) := by
  intro region safe
  obtain ⟨newInitialSafe, initialEqual⟩ := initials region safe.foldM_initial
  obtain ⟨newStepSafe, stepEqual⟩ := steps _ safe.foldM_step
  refine ⟨Safe.foldM newInitialSafe newStepSafe safe.foldM_rows, Hom.ext fun point => ?_⟩
  rw [Safe.foldMOn_apply newInitial newStep rows _ point,
    Safe.foldMOn_apply initial step rows safe point, initialEqual, stepEqual]

/-- A unary operation whose operand rewrites rewrites. -/
@[trust_claim] theorem unary_congr_lawRefines {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty} (op : Syntax.Core.UnaryOp argument result)
    {operand rewritten : Syntax.Core.Phrase context (.val argument)}
    (refines : LawRefines operand rewritten) :
    LawRefines (Syntax.Core.Phrase.unary op operand) (Syntax.Core.Phrase.unary op rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.unary_operand
  refine ⟨Safe.unary op rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.unaryOn_apply op rewritten _ rewrittenSafe point,
    Safe.unaryOn_apply op operand safe safe.unary_operand point, same]

/-- A score whose weight rewrites rewrites. -/
@[trust_claim] theorem score_congr_lawRefines {context : Syntax.Core.Ctx}
    {weight rewritten : Syntax.Core.Phrase context (.val (.real .nonneg))}
    (refines : LawRefines weight rewritten) :
    LawRefines (Syntax.Core.Phrase.score weight) (Syntax.Core.Phrase.score rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.score_weight
  refine ⟨Safe.score rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.scoreOn_apply rewritten _ rewrittenSafe point,
    Safe.scoreOn_apply weight safe safe.score_weight point, same]

/-- The total normalizer of a body that rewrites rewrites. -/
@[trust_claim] theorem normalizeTotal_congr_lawRefines {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} {body rewritten : Syntax.Core.Code context .sfin result}
    (refines : LawRefines body rewritten) :
    LawRefines (Syntax.Core.Code.normalizeTotal body)
      (Syntax.Core.Code.normalizeTotal rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.normalizeTotal_body
  refine ⟨Safe.normalizeTotal rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.normalizeTotal_apply rewritten _ rewrittenSafe point,
    Safe.normalizeTotal_apply body safe safe.normalizeTotal_body point, same]

/-- Lifted code whose body rewrites rewrites: a lift reads its body's law as
s-finite. -/
@[trust_claim] theorem lift_congr_lawRefines {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} {body rewritten : Syntax.Core.Code context .prob result}
    (refines : LawRefines body rewritten) :
    LawRefines (Syntax.Core.Phrase.lift body) (Syntax.Core.Phrase.lift rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.lift_body
  refine ⟨Safe.lift rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.lift_apply rewritten (Safe.lift rewrittenSafe) point,
    Safe.lift_apply body safe point, same]

/-- Promoted code whose body rewrites rewrites: the rewritten body has the
body's law, so it has mass one wherever the body does. -/
@[trust_claim] theorem promote_congr_lawRefines {context : Syntax.Core.Ctx}
    {result : Syntax.Type.Ty} {body rewritten : Syntax.Core.Code context .sfin result}
    (refines : LawRefines body rewritten) :
    LawRefines (Syntax.Core.Code.promote body) (Syntax.Core.Code.promote rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.promote_body
  have promoted : Safe (Syntax.Core.Code.promote rewritten) region :=
    Safe.promoteOn rewrittenSafe fun point => by
      rw [same]
      exact safe.promote_probability point
  refine ⟨promoted, Hom.ext fun point => SFinite.ofProbability_injective ?_⟩
  rw [Safe.promoteOn_apply rewritten promoted rewrittenSafe point,
    Safe.promoteOn_apply body safe safe.promote_body point, same]

/-- A returned value rewrites to any value that is safe wherever it is, with
the same meaning. -/
@[trust_claim] theorem ret_congr_lawRefines {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    {value rewritten : Syntax.Core.Val context ty} (refines : LawRefines value rewritten) :
    LawRefines (Syntax.Core.Phrase.ret value) (Syntax.Core.Phrase.ret rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.ret_value
  exact ⟨Safe.ret rewrittenSafe,
    (Safe.Meaning.ret_eq _ _).trans
      ((congrArg (QuasiBorel.Hom.comp (Space.Monad.Laws.unit .prob _)) same).trans
        (Safe.Meaning.ret_eq _ _).symm)⟩

/-- A force whose suspension rewrites rewrites. -/
@[trust_claim] theorem force_congr_lawRefines {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {suspended rewritten : Syntax.Core.Phrase context (.val (.thunk grade result))}
    (refines : LawRefines suspended rewritten) :
    LawRefines (Syntax.Core.Phrase.force suspended) (Syntax.Core.Phrase.force rewritten) := by
  intro region safe
  obtain ⟨rewrittenSafe, same⟩ := refines region safe.force_child
  refine ⟨Safe.force rewrittenSafe, Hom.ext fun point => ?_⟩
  rw [Safe.forceOn_apply rewritten _ rewrittenSafe point,
    Safe.forceOn_apply suspended safe safe.force_child point, same]

/-- Simplification rule for suspended computations: immediately forcing a
freshly suspended model (`force (thunk body)`) has the exact same probability
distribution or weighted measure as running `body` directly, allowing the
derivation engine to strip redundant thunk wrappers cleanly.

Requires only well-typedness of `body`, discharging `LawRefines
(Phrase.force (Phrase.thunk body)) body` for any grade (`Prob` or `Measure`)
and result type on every region where the force is safe.

Registered as a semantic rewrite rule applied automatically during program
simplification and `derive` normalization, or passed explicitly to combinators
taking a `LawRefines` witness. -/
@[api rules, trust_claim] theorem force_thunk_lawRefines {context : Syntax.Core.Ctx}
    {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code grade result)) :
    LawRefines (Syntax.Core.Phrase.force (Syntax.Core.Phrase.thunk body)) body := by
  intro region safe
  obtain ⟨same, equal⟩ := Safe.Substitution.force_thunk_safe body region
  exact ⟨same.mp safe, (equal (same.mp safe)).symm⟩

/-- An abstraction applied to a value rewrites to its body instantiated at the
value, on every region where the application is safe. -/
@[trust_claim] theorem beta_lawRefines {context : Syntax.Core.Ctx}
    {argument result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase (argument :: context) (.val result))
    (value : Syntax.Core.Phrase context (.val argument)) :
    LawRefines (Syntax.Core.Phrase.app (Syntax.Core.Phrase.lam body) value)
      (body.instantiate value) := by
  intro region safe
  obtain ⟨instantiated, same⟩ := Safe.Substitution.beta_safe body value safe
  refine ⟨instantiated, Hom.ext fun point => ?_⟩
  rw [Safe.meaningOn_eq_get, Safe.meaningOn_eq_get]
  exact same point

/-- A returned value case, bound into a continuation, rewrites to a code case
whose branches run the continuation at each branch's value. Each branch is read
only on its case region, so a branch the scrutinee never selects may be safe
nowhere. -/
@[trust_claim] theorem ret_valueSumCases_bind_lawRefines {context : Syntax.Core.Ctx}
    {left right bound result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (condition : Syntax.Core.Phrase context (.val (.sum left right)))
    (first : Syntax.Core.Phrase (left :: context) (.val bound))
    (second : Syntax.Core.Phrase (right :: context) (.val bound))
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result)) :
    LawRefines
      (Syntax.Core.Phrase.bind
        (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.valueSumCases condition first second)) body)
      (Syntax.Core.Phrase.sumCases condition
        (body.subst (Syntax.Binding.Substitution.replaceHead first))
        (body.subst (Syntax.Binding.Substitution.replaceHead second))) := by
  intro region safe
  obtain ⟨retSafe, _⟩ := Safe.bind_safe_witness safe
  have valueSafe : Safe (Syntax.Core.Phrase.valueSumCases condition first second) region :=
    retSafe.ret_value
  obtain ⟨continuation, bodySafe, enters, equal⟩ :=
    Safe.Equations.bind_dirac_on (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.valueSumCases condition first second)) body safe
      (Safe.ret valueSafe) (Safe.meaningOn _ region valueSafe)
      (Hom.ext fun point => Safe.ret_apply _ _ point)
  let tag := Safe.meaningOn condition region valueSafe.valueSumCases_scrutinee
  let firstLaw := Safe.meaningOn first (region.leftCases tag) valueSafe.valueSumCases_first
  let secondLaw := Safe.meaningOn second (region.rightCases tag) valueSafe.valueSumCases_second
  have leftImages : Safe.Substitution.SafeKit.substitution.Images
      (Syntax.Binding.Substitution.replaceHead first) (region.leftCases tag) :=
    Safe.Substitution.SafeKit.Images.ofSafe fun boundVar => by
      cases boundVar with
      | head => exact valueSafe.valueSumCases_first
      | tail boundVar => exact Safe.var _
  have rightImages : Safe.Substitution.SafeKit.substitution.Images
      (Syntax.Binding.Substitution.replaceHead second) (region.rightCases tag) :=
    Safe.Substitution.SafeKit.Images.ofSafe fun boundVar => by
      cases boundVar with
      | head => exact valueSafe.valueSumCases_second
      | tail boundVar => exact Safe.var _
  have leftSame : ∀ point, leftImages.map point = (firstLaw point, point.val.2) := fun point =>
    Prod.ext (Safe.Substitution.SafeKit.Images.lookup_map leftImages .head point)
      (Safe.Substitution.environment_ext _ _ fun boundVar =>
        (Safe.Substitution.SafeKit.Images.lookup_map leftImages (.tail boundVar) point).trans
          (Safe.varOn_apply (.tail boundVar) _ point))
  have rightSame : ∀ point, rightImages.map point = (secondLaw point, point.val.2) := fun point =>
    Prod.ext (Safe.Substitution.SafeKit.Images.lookup_map rightImages .head point)
      (Safe.Substitution.environment_ext _ _ fun boundVar =>
        (Safe.Substitution.SafeKit.Images.lookup_map rightImages (.tail boundVar) point).trans
          (Safe.varOn_apply (.tail boundVar) _ point))
  have leftValue : ∀ point : (region.leftCases tag).space.Carrier,
      Safe.meaningOn _ region valueSafe ⟨point.val.2, point.property.1⟩ =
        firstLaw point := fun point =>
          Safe.Region.valueSumCasesOn_left condition first second valueSafe _
            valueSafe.valueSumCases_first _ point.property.2
  have rightValue : ∀ point : (region.rightCases tag).space.Carrier,
      Safe.meaningOn _ region valueSafe ⟨point.val.2, point.property.1⟩ =
        secondLaw point := fun point =>
          Safe.Region.valueSumCasesOn_right condition first second valueSafe _
            valueSafe.valueSumCases_second _ point.property.2
  obtain ⟨newFirst, firstEqual⟩ :=
    Safe.Substitution.subst_safe body (Syntax.Binding.Substitution.replaceHead first) leftImages
      (fun point => by rw [leftSame point, ← leftValue point]; exact enters _) bodySafe
  obtain ⟨newSecond, secondEqual⟩ :=
    Safe.Substitution.subst_safe body (Syntax.Binding.Substitution.replaceHead second) rightImages
      (fun point => by rw [rightSame point, ← rightValue point]; exact enters _) bodySafe
  have rewrittenSafe : Safe
      (Syntax.Core.Phrase.sumCases condition
        (body.subst (Syntax.Binding.Substitution.replaceHead first))
        (body.subst (Syntax.Binding.Substitution.replaceHead second)))
      region := Safe.sumCases valueSafe.valueSumCases_scrutinee newFirst newSecond
  refine ⟨rewrittenSafe, Hom.ext fun point => Eq.trans ?_ (equal point).symm⟩
  rcases tagged : tag point with value | value
  · refine (Safe.Region.sumCasesOn_left condition _ _ rewrittenSafe
        valueSafe.valueSumCases_scrutinee newFirst point tagged).trans
      ((firstEqual _).trans ?_)
    exact congrArg (Safe.meaningOn body continuation bodySafe)
      (Subtype.ext ((leftSame _).trans (Prod.ext
        (Safe.Region.valueSumCasesOn_left condition first second valueSafe _
          valueSafe.valueSumCases_first point tagged).symm
        rfl)))
  · refine (Safe.Region.sumCasesOn_right condition _ _ rewrittenSafe
        valueSafe.valueSumCases_scrutinee newSecond point tagged).trans
      ((secondEqual _).trans ?_)
    exact congrArg (Safe.meaningOn body continuation bodySafe)
      (Subtype.ext ((rightSame _).trans (Prod.ext
        (Safe.Region.valueSumCasesOn_right condition first second valueSafe _
          valueSafe.valueSumCases_second point tagged).symm
        rfl)))

end RePPL.Ch.Meaning.Rewrite
