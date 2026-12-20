module

public import RePPL.Ch.Meaning.Safe.FirstOrder
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Rules
meta import Trust.Claim

/-!
# Readings of phrases on the general meaning

`Reads phrase region reading` says that `phrase` is safe on `region` and means
`reading` at every point of it. It ranges over every judgment: a value reads as
a morphism into its type's space, and code as a morphism into the laws of its
grade. Safety is held existentially, so a reading is composed from its parts'
readings and nothing is rewritten under a proof.

No rule here asks that a type be first order. A sequence composes through a
bound value of any type, and a substitution reads at any images. The
first-order carriers enter once, at the ends: a value read on a region is its
raw evaluation at first-order types (`Reads.eval`), and code read everywhere
has the kernel of its first-order interpretation at a first-order context and
result (`Reads.kernel_apply`).

The raw evaluator is reached without them too. A value read on a region
relates to its raw evaluation at every raw environment related to the
point's (`Reads.related`), at any context and type, and equals it when the
value's type alone is first order (`Reads.eval_related`). `Reads.eval` is
that fact at a first-order context, where every raw environment has a
related point.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning

open Probability Probability.QuasiBorel
open Safe (Region)

variable {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}

/-- A phrase is safe on a region and means the reading at every point of it. -/
@[trust_claim] def Reads (phrase : Syntax.Core.Phrase context judgment) (region : Region context)
    (reading : Hom region.space (Space.Values.judgmentSpace judgment)) : Prop :=
  ∃ safe : Safe phrase region, ∀ point, Safe.meaningOn phrase region safe point = reading point

namespace Reads

variable {phrase : Syntax.Core.Phrase context judgment} {region : Region context}
  {reading : Hom region.space (Space.Values.judgmentSpace judgment)}

/-- A phrase safe on a region reads as its meaning there. -/
@[trust_claim] theorem of_safe (phrase : Syntax.Core.Phrase context judgment)
    {region : Region context} (safe : Safe phrase region) :
    Reads phrase region (Safe.meaningOn phrase region safe) :=
  ⟨safe, fun _ => rfl⟩

/-- A phrase that reads on a region is safe there. -/
@[trust_claim] theorem safe (reads : Reads phrase region reading) : Safe phrase region :=
  match reads with
  | ⟨safe, _⟩ => safe

/-- A reading is the meaning, under every derivation of safety. -/
@[trust_claim] theorem apply (reads : Reads phrase region reading) (safe : Safe phrase region)
    (point : region.space.Carrier) : Safe.meaningOn phrase region safe point = reading point :=
  match reads with
  | ⟨_, same⟩ => same point

/-- A reading is the meaning, as morphisms. -/
@[trust_claim] theorem meaningOn_eq (reads : Reads phrase region reading)
    (safe : Safe phrase region) : Safe.meaningOn phrase region safe = reading :=
  Hom.ext (reads.apply safe)

/-- A phrase has one reading on a region. -/
@[trust_claim] theorem functional {other : Hom region.space (Space.Values.judgmentSpace judgment)}
    (first : Reads phrase region reading) (second : Reads phrase region other) :
    reading = other :=
  Hom.ext fun point => (first.apply first.safe point).symm.trans (second.apply first.safe point)

/-- A reading may be replaced by one equal to it at every point. -/
@[trust_claim] theorem congr {other : Hom region.space (Space.Values.judgmentSpace judgment)}
    (reads : Reads phrase region reading) (same : ∀ point, reading point = other point) :
    Reads phrase region other :=
  ⟨reads.safe, fun point => (reads.apply reads.safe point).trans (same point)⟩

/-- A reading on a region also holds on any subset of that region. -/
@[trust_claim] theorem restrict {smaller : Region context}
    (reads : Reads phrase region reading) (included : ∀ point, smaller point → region point)
    (part : Hom smaller.space (Space.Values.judgmentSpace judgment))
    (same : ∀ point : smaller.space.Carrier,
      part point = reading ⟨point.val, included _ point.property⟩) :
    Reads phrase smaller part :=
  ⟨Safe.safe_restrict phrase included reads.safe, fun point =>
    (Safe.meaningOn_restrict phrase included reads.safe point).trans
      ((reads.apply reads.safe _).trans (same point).symm)⟩

/-- Substitute into a phrase by evaluating its reading at the substituted
environment. The substitution must map the new region into the original one.
-/
@[trust_claim] theorem subst {source target : Syntax.Core.Ctx}
    {phrase : Syntax.Core.Phrase source judgment} {region : Region source}
    {reading : Hom region.space (Space.Values.judgmentSpace judgment)}
    (reads : Reads phrase region reading)
    {substitution : Syntax.Binding.Substitution source target} {targetRegion : Region target}
    (images : Safe.Substitution.SafeKit.substitution.Images substitution targetRegion)
    (maps : ∀ point, region (images.map point)) :
    Reads (phrase.subst substitution) targetRegion
      (Hom.comp reading (images.map.subtypeLift region maps)) := by
  obtain ⟨substituted, same⟩ :=
    Safe.Substitution.subst_safe phrase substitution images maps reads.safe
  exact ⟨substituted, fun point => (same point).trans (reads.apply reads.safe _)⟩

/-- Renaming a phrase amounts to renaming the environment in its reading. The
renamed environments must lie in the original region. -/
@[trust_claim] theorem rename {source target : Syntax.Core.Ctx}
    {phrase : Syntax.Core.Phrase source judgment} {region : Region source}
    {reading : Hom region.space (Space.Values.judgmentSpace judgment)}
    (reads : Reads phrase region reading)
    (contextMap : Syntax.Binding.Renaming source target) {targetRegion : Region target}
    (maps : ∀ point : targetRegion.space.Carrier,
      region (Space.Renaming.renameEnvironment contextMap point.val)) :
    Reads (phrase.rename contextMap) targetRegion
      (Hom.comp reading
        ((Hom.comp (Space.Renaming.renameEnvironment contextMap)
          targetRegion.inclusion).subtypeLift region maps)) :=
  ⟨Safe.renameOn phrase contextMap maps reads.safe, fun point =>
    (Safe.Meaning.rename_on phrase contextMap maps reads.safe _ point).trans
      (reads.apply reads.safe _)⟩

/-- If a phrase is safe everywhere, we can use its meaning at the renamed
environment on any region. This form avoids the membership proof in `rename`
and applies directly when the goal has no subspace restriction. -/
@[trust_claim] theorem rename_of_safe {source target : Syntax.Core.Ctx}
    (phrase : Syntax.Core.Phrase source judgment) (safe : Safe phrase Measure.Set.univ)
    (contextMap : Syntax.Binding.Renaming source target) (targetRegion : Region target) :
    Reads (phrase.rename contextMap) targetRegion
      (Hom.comp (Safe.Meaning.meaning phrase safe)
        (Hom.comp (Space.Renaming.renameEnvironment contextMap) targetRegion.inclusion)) :=
  (rename (of_safe phrase safe) contextMap fun _ => show Measure.Set.univ _ from trivial).congr
    fun _ => (Safe.Meaning.meaning_apply phrase safe _).symm

/-- A phrase safe everywhere reads on any region as its global meaning. A part
whose meaning is known everywhere is read inside a binder by that meaning,
without its constructs being read again. -/
@[trust_claim] theorem of_safe_everywhere (phrase : Syntax.Core.Phrase context judgment)
    (safe : Safe phrase Measure.Set.univ) (region : Region context) :
    Reads phrase region (Hom.comp (Safe.Meaning.meaning phrase safe) region.inclusion) :=
  restrict (of_safe phrase safe) (fun _ _ => trivial) _ fun _ =>
    Safe.Meaning.meaning_apply phrase safe _

/-- Look up the variable's entry in the environment. -/
@[trust_claim] theorem var {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty)
    (region : Region context) :
    Reads (Syntax.Core.Phrase.var boundVar) region
      (Hom.comp (Space.Types.lookup boundVar) region.inclusion) :=
  ⟨Safe.var boundVar, fun point => Safe.varOn_apply boundVar (Safe.var boundVar) point⟩

/-- Interpret a pair by pairing the readings of its two components. -/
@[trust_claim] theorem pair {left right : Syntax.Type.Ty}
    {first : Syntax.Core.Phrase context (.val left)}
    {second : Syntax.Core.Phrase context (.val right)}
    {firstReading : Hom region.space (Space.Types.space left)}
    {secondReading : Hom region.space (Space.Types.space right)}
    (firstReads : Reads first region firstReading)
    (secondReads : Reads second region secondReading) :
    Reads (Syntax.Core.Phrase.pair first second) region
      (Space.pair firstReading secondReading) :=
  ⟨Safe.pair firstReads.safe secondReads.safe, fun point =>
    (Safe.pairOn_apply first second (Safe.pair firstReads.safe secondReads.safe)
        firstReads.safe secondReads.safe point).trans
      (Prod.ext (firstReads.apply firstReads.safe point)
        (secondReads.apply secondReads.safe point))⟩

/-- Project the first component of the pair's reading. -/
@[trust_claim] theorem projectFirst {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    {reading : Hom region.space (Space.Types.space (.product left right))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.projectFirst child) region
      (Hom.comp (Space.first (Space.Types.space left) (Space.Types.space right)) reading) :=
  ⟨Safe.projectFirst reads.safe, fun point =>
    (Safe.projectFirstOn_apply child (Safe.projectFirst reads.safe) reads.safe point).trans
      (congrArg Prod.fst (reads.apply reads.safe point))⟩

/-- Project the second component of the pair's reading. -/
@[trust_claim] theorem projectSecond {left right : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.product left right))}
    {reading : Hom region.space (Space.Types.space (.product left right))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.projectSecond child) region
      (Hom.comp (Space.second (Space.Types.space left) (Space.Types.space right)) reading) :=
  ⟨Safe.projectSecond reads.safe, fun point =>
    (Safe.projectSecondOn_apply child (Safe.projectSecond reads.safe) reads.safe point).trans
      (congrArg Prod.snd (reads.apply reads.safe point))⟩

/-- Index the tensor's reading by the value of the index expression. -/
@[trust_claim] theorem tensorIndex {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {tensor : Syntax.Core.Phrase context (.val (.tensor shape element))}
    {index : Syntax.Core.Phrase context (.val (.index shape))}
    {tensorReading : Hom region.space (Space.Types.space (.tensor shape element))}
    {indexReading : Hom region.space (Space.Types.space (.index shape))}
    (tensorReads : Reads tensor region tensorReading)
    (indexReads : Reads index region indexReading) :
    Reads (Syntax.Core.Phrase.tensorIndex tensor index) region
      (Hom.comp (Space.evaluate (Space.Types.space (.index shape)) (Space.Types.space element))
        (Space.pair tensorReading indexReading)) :=
  ⟨Safe.tensorIndex tensorReads.safe indexReads.safe, fun point =>
    (Safe.tensorIndexOn_apply tensor index
        (Safe.tensorIndex tensorReads.safe indexReads.safe) tensorReads.safe indexReads.safe
        point).trans
      (_root_.congr (congrArg _ (tensorReads.apply tensorReads.safe point))
        (indexReads.apply indexReads.safe point))⟩

/-- Currying the body's reading in the index gives the reading of the
tabulation. -/
@[trust_claim] theorem tabulate {shape : Syntax.Type.Shape} {element : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (.index shape :: context) (.val element)}
    {bodyReading : Hom (region.extend (.index shape)).space (Space.Types.space element)}
    (bodyReads : Reads body (region.extend (.index shape)) bodyReading) :
    Reads (Syntax.Core.Phrase.tabulate body) region
      (Space.curry (Hom.comp bodyReading
        (Hom.comp (region.extendMap (.index shape))
          (Space.swap region.space (Space.Types.space (.index shape)))))) :=
  have safe : Safe (Syntax.Core.Phrase.tabulate body) region := Safe.tabulateOn bodyReads.safe
  ⟨safe, fun point => Hom.ext fun index =>
    (Safe.tabulateOn_apply body safe bodyReads.safe point index).trans
      (bodyReads.apply bodyReads.safe _)⟩

/-- Currying the body's reading in the argument gives the reading of the
function. -/
@[trust_claim] theorem lam {argument result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase (argument :: context) (.val result)}
    {bodyReading : Hom (region.extend argument).space (Space.Types.space result)}
    (bodyReads : Reads body (region.extend argument) bodyReading) :
    Reads (Syntax.Core.Phrase.lam body) region
      (Space.curry (Hom.comp bodyReading
        (Hom.comp (region.extendMap argument)
          (Space.swap region.space (Space.Types.space argument))))) :=
  have safe : Safe (Syntax.Core.Phrase.lam body) region := Safe.lamOn bodyReads.safe
  ⟨safe, fun point => Hom.ext fun value =>
    (Safe.lamOn_apply body safe bodyReads.safe point value).trans
      (bodyReads.apply bodyReads.safe _)⟩

/-- Apply the function's reading to the argument's reading. -/
@[trust_claim] theorem app {argument result : Syntax.Type.Ty}
    {function : Syntax.Core.Phrase context (.val (.arrow argument result))}
    {value : Syntax.Core.Phrase context (.val argument)}
    {functionReading : Hom region.space (Space.Types.space (.arrow argument result))}
    {valueReading : Hom region.space (Space.Types.space argument)}
    (functionReads : Reads function region functionReading)
    (valueReads : Reads value region valueReading) :
    Reads (Syntax.Core.Phrase.app function value) region
      (Hom.comp (Space.evaluate (Space.Types.space argument) (Space.Types.space result))
        (Space.pair functionReading valueReading)) :=
  ⟨Safe.app functionReads.safe valueReads.safe, fun point =>
    (Safe.appOn_apply function value (Safe.app functionReads.safe valueReads.safe)
        functionReads.safe valueReads.safe point).trans
      (_root_.congr (congrArg _ (functionReads.apply functionReads.safe point))
        (valueReads.apply valueReads.safe point))⟩

/-- A suspension has the reading of its body. -/
@[trust_claim] theorem thunk {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {body : Syntax.Core.Phrase context (.code grade result)}
    {reading : Hom region.space (Space.Monad.laws grade (Space.Types.space result))}
    (reads : Reads body region reading) :
    Reads (Syntax.Core.Phrase.thunk body) region reading :=
  ⟨Safe.thunk reads.safe, fun point =>
    (Safe.thunkOn_apply body (Safe.thunk reads.safe) reads.safe point).trans
      (reads.apply reads.safe point)⟩

/-- Forcing a suspension gives the law specified by its reading. -/
@[trust_claim] theorem force {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    {child : Syntax.Core.Phrase context (.val (.thunk grade result))}
    {reading : Hom region.space (Space.Monad.laws grade (Space.Types.space result))}
    (reads : Reads child region reading) :
    Reads (Syntax.Core.Phrase.force child) region reading :=
  ⟨Safe.force reads.safe, fun point =>
    (Safe.forceOn_apply child (Safe.force reads.safe) reads.safe point).trans
      (reads.apply reads.safe point)⟩

/-- The law of a score is the weight law at the value of its argument. -/
@[trust_claim] theorem score {weight : Syntax.Core.Phrase context (.val (.real .nonneg))}
    {reading : Hom region.space (Space.Types.space (.real .nonneg))}
    (reads : Reads weight region reading) :
    Reads (Syntax.Core.Phrase.score weight) region
      (Hom.comp Space.Primitive.scoreValue reading) :=
  ⟨Safe.score reads.safe, fun point =>
    (Safe.scoreOn_apply weight (Safe.score reads.safe) reads.safe point).trans
      (congrArg Space.Primitive.scoreValue (reads.apply reads.safe point))⟩

/-- A primitive call has the primitive's law at the environment formed by its
arguments. -/
@[trust_claim] theorem prim (primitive : Syntax.Core.Prim)
    {arguments : Syntax.Core.Phrase context (.args primitive.parameters)}
    {reading : Hom region.space (Space.Types.environment primitive.parameters)}
    (reads : Reads arguments region reading) :
    Reads (Syntax.Core.Phrase.prim primitive arguments) region
      (Hom.comp (Space.Primitive.primitiveValue primitive) reading) :=
  ⟨Safe.prim primitive reads.safe, fun point =>
    (Safe.primOn_apply primitive arguments (Safe.prim primitive reads.safe) reads.safe
        point).trans
      (congrArg (Space.Primitive.primitiveValue primitive) (reads.apply reads.safe point))⟩

/-- In each environment, use the reading of the branch selected by the
scrutinee. -/
@[trust_claim] theorem sumCases {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    {scrutinee : Syntax.Core.Phrase context (.val (.sum left right))}
    {first : Syntax.Core.Phrase (left :: context) (.code grade result)}
    {second : Syntax.Core.Phrase (right :: context) (.code grade result)}
    {scrutineeReading : Hom region.space (Space.Types.space (.sum left right))}
    {firstReading : Hom (region.leftCases scrutineeReading).space
      (Space.Monad.laws grade (Space.Types.space result))}
    {secondReading : Hom (region.rightCases scrutineeReading).space
      (Space.Monad.laws grade (Space.Types.space result))}
    (scrutineeReads : Reads scrutinee region scrutineeReading)
    (firstReads : Reads first (region.leftCases scrutineeReading) firstReading)
    (secondReads : Reads second (region.rightCases scrutineeReading) secondReading) :
    Reads (Syntax.Core.Phrase.sumCases scrutinee first second) region
      (Hom.cases (Hom.leftRegion_measurable scrutineeReading)
        (Hom.comp firstReading (region.leftCasesMap scrutineeReading))
        (Hom.comp secondReading (region.rightCasesMap scrutineeReading))) := by
  obtain ⟨scrutineeSafe, scrutineeSame⟩ := scrutineeReads
  obtain rfl : scrutineeReading = Safe.meaningOn scrutinee region scrutineeSafe :=
    Hom.ext fun point => (scrutineeSame point).symm
  obtain ⟨firstSafe, firstSame⟩ := firstReads
  obtain rfl : firstReading = Safe.meaningOn first _ firstSafe :=
    Hom.ext fun point => (firstSame point).symm
  obtain ⟨secondSafe, secondSame⟩ := secondReads
  obtain rfl : secondReading = Safe.meaningOn second _ secondSafe :=
    Hom.ext fun point => (secondSame point).symm
  exact ⟨Safe.sumCases scrutineeSafe firstSafe secondSafe, fun point =>
    Safe.sumCasesOn_apply scrutinee first second _ scrutineeSafe firstSafe secondSafe point⟩

/-- Index equality compares the two indices in the given environment. -/
@[trust_claim] theorem indexEq {shape : Syntax.Type.Shape}
    {left right : Syntax.Core.Phrase context (.val (.index shape))}
    {leftReading rightReading : Hom region.space (Space.Types.space (.index shape))}
    (leftReads : Reads left region leftReading) (rightReads : Reads right region rightReading) :
    Reads (Syntax.Core.Phrase.indexEq left right) region
      (Hom.comp (Space.Atoms.indexEq shape) (Space.pair leftReading rightReading)) :=
  ⟨Safe.indexEq leftReads.safe rightReads.safe, fun point =>
    (Safe.indexEqOn_apply left right (Safe.indexEq leftReads.safe rightReads.safe)
        leftReads.safe rightReads.safe point).trans
      (congrArg (Space.Atoms.indexEq shape)
        (Prod.ext (leftReads.apply leftReads.safe point)
          (rightReads.apply rightReads.safe point)))⟩

/-- Mapping a probabilistic program over a tensor gives the product of the
laws at its entries. We interpret the body with each entry alongside the
original environment. We need a reading only at entries the tensor supplies.
-/
@[trust_claim] theorem vmap {shape : Syntax.Type.Shape} {argument result : Syntax.Type.Ty}
    {grade : Syntax.Type.Grade}
    {values : Syntax.Core.Phrase context (.val (.tensor shape argument))}
    {body : Syntax.Core.Phrase (argument :: context) (.code grade result)}
    {valuesReading : Hom region.space (Space.Types.space (.tensor shape argument))}
    {bodyReading : Hom (region.lanes valuesReading).space
      (Space.Monad.laws grade (Space.Types.space result))}
    (valuesReads : Reads values region valuesReading)
    (bodyReads : Reads body (region.lanes valuesReading) bodyReading) :
    Reads (Syntax.Core.Phrase.vmap values body) region
      (Hom.comp (Space.Tensor.Laws.map grade (Space.Tensor.ofEntries shape result))
        (Space.Tensor.Laws.product grade shape fun index =>
          Hom.comp bodyReading (region.laneMap valuesReading index))) := by
  obtain ⟨valuesSafe, valuesSame⟩ := valuesReads
  obtain rfl : valuesReading = Safe.meaningOn values region valuesSafe :=
    Hom.ext fun point => (valuesSame point).symm
  obtain ⟨bodySafe, bodySame⟩ := bodyReads
  obtain rfl : bodyReading = Safe.meaningOn body _ bodySafe :=
    Hom.ext fun point => (bodySame point).symm
  exact ⟨Safe.vmap valuesSafe bodySafe, fun point =>
    Safe.vmapOn_apply values body (Safe.vmap valuesSafe bodySafe) point⟩

/-- A return has the point mass at the value it returns. -/
@[trust_claim] theorem ret {ty : Syntax.Type.Ty} {value : Syntax.Core.Phrase context (.val ty)}
    {reading : Hom region.space (Space.Types.space ty)} (reads : Reads value region reading) :
    Reads (Syntax.Core.Phrase.ret value) region
      (Hom.comp (Space.Monad.Laws.unit .prob (Space.Types.space ty)) reading) :=
  ⟨Safe.ret reads.safe, fun point =>
    (Safe.ret_apply value (Safe.ret reads.safe) point).trans
      (congrArg (Space.Monad.Laws.unit .prob (Space.Types.space ty))
        (reads.apply (Safe.ret reads.safe).ret_value point))⟩

/-- Lifting a probability program to a measure preserves its law. -/
@[trust_claim] theorem lift {ty : Syntax.Type.Ty} {body : Syntax.Core.Phrase context (.code .prob ty)}
    {reading : Hom region.space (Space.Monad.laws .prob (Space.Types.space ty))}
    (reads : Reads body region reading) :
    Reads (Syntax.Core.Phrase.lift body) region
      (Hom.comp (Space.Monad.Laws.embed .prob (Space.Types.space ty)) reading) :=
  ⟨Safe.lift reads.safe, fun point =>
    (Safe.lift_apply body (Safe.lift reads.safe) point).trans
      (congrArg SFinite.ofProbability (reads.apply (Safe.lift reads.safe).lift_body point))⟩

/-- Bind the source law to the continuation evaluated with the bound value
alongside the original environment. The bound value can have any type. -/
@[trust_claim] theorem bind {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
    {source : Syntax.Core.Phrase context (.code left first)}
    {body : Syntax.Core.Phrase (first :: context) (.code right result)}
    {sourceReading : Hom region.space (Space.Monad.laws left (Space.Types.space first))}
    {bodyReading :
      Hom (region.extend first).space (Space.Monad.laws right (Space.Types.space result))}
    (sourceReads : Reads source region sourceReading)
    (bodyReads : Reads body (region.extend first) bodyReading) :
    Reads (Syntax.Core.Phrase.bind source body) region
      (Space.Monad.Laws.sequence left right sourceReading
        (Hom.comp bodyReading (region.extendMap first))) := by
  have safe := Safe.Meaning.bind_safe source body sourceReads.safe bodyReads.safe
  refine ⟨safe, fun point => ?_⟩
  rw [Safe.Meaning.bind_apply source body safe sourceReads.safe bodyReads.safe point,
    sourceReads.meaningOn_eq, bodyReads.meaningOn_eq]

end Reads

section Everywhere

variable {phrase : Syntax.Core.Phrase context judgment}
  {reading : Hom (Region.space (Measure.Set.univ : Region context))
    (Space.Values.judgmentSpace judgment)}

/-- A phrase read everywhere has the reading as its global meaning. -/
@[trust_claim] theorem Reads.meaning (reads : Reads phrase Measure.Set.univ reading)
    (safe : Safe phrase Measure.Set.univ) (point : (Space.Types.environment context).Carrier) :
    Safe.Meaning.meaning phrase safe point = reading (Region.everywhere context point) :=
  (Safe.Meaning.meaning_apply phrase safe point).trans (reads.apply safe _)

end Everywhere

section FirstOrder

open Safe.FirstOrder (FirstOrderInterpretation)

variable {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}

/-- A value read on a region is its raw evaluation at first-order types, at
every raw environment the region holds and under every proof that it is pure. -/
@[trust_claim] theorem Reads.eval {value : Syntax.Core.Phrase context (.val ty)}
    {region : Region context} {reading : Hom region.space (Space.Types.space ty)}
    (reads : Reads value region reading)
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty)
    (pure : Syntax.Core.Pure value) (raw : Syntax.Core.Env Carrier.Base.base context)
    (member : region (FirstOrder.Values.ofAtomicEnvironmentHom environment raw)) :
    Space.Comparison.toAtomic result
        (reading ⟨FirstOrder.Values.ofAtomicEnvironmentHom environment raw, member⟩) =
      value.eval Carrier.Base.base pure raw := by
  have everywhere : Safe value Measure.Set.univ := Safe.of_pure pure _
  have same : reading ⟨FirstOrder.Values.ofAtomicEnvironmentHom environment raw, member⟩ =
      Safe.Meaning.meaning value everywhere
        (FirstOrder.Values.ofAtomicEnvironmentHom environment raw) :=
    (reads.apply reads.safe _).symm.trans
      ((Safe.meaningOn_coherent value reads.safe everywhere member trivial).trans
        (Safe.Meaning.meaning_apply value everywhere _).symm)
  rw [same]
  exact Safe.FirstOrder.toAtomic_meaning_ofAtomic environment result value pure everywhere raw

/-- A value read on a region relates to its raw evaluation, at every raw
environment related to the point's environment. It asks nothing first order
of the context or of the value's type. -/
@[trust_claim] theorem Reads.related {value : Syntax.Core.Phrase context (.val ty)}
    {region : Region context} {reading : Hom region.space (Space.Types.space ty)}
    (reads : Reads value region reading) (pure : Syntax.Core.Pure value)
    (point : region.space.Carrier) (raw : Syntax.Core.Env Carrier.Base.base context)
    (related : Space.Relation.EnvironmentsRelated context point.val raw) :
    Space.Relation.Related ty (reading point) (value.eval Carrier.Base.base pure raw) := by
  rw [← reads.apply reads.safe point]
  exact Safe.Relation.meaningOn_related value pure region reads.safe point raw related

/-- A value of first-order type read on a region is its raw evaluation, at
every raw environment related to the point's environment: the context need
not be first order. -/
@[trust_claim] theorem Reads.eval_related {value : Syntax.Core.Phrase context (.val ty)}
    {region : Region context} {reading : Hom region.space (Space.Types.space ty)}
    (reads : Reads value region reading) (result : Syntax.FirstOrder ty)
    (pure : Syntax.Core.Pure value) (point : region.space.Carrier)
    (raw : Syntax.Core.Env Carrier.Base.base context)
    (related : Space.Relation.EnvironmentsRelated context point.val raw) :
    Space.Comparison.toAtomic result (reading point) = value.eval Carrier.Base.base pure raw :=
  (FirstOrder.Values.related_iff_toAtomic result _ _).mp (reads.related pure point raw related)

/-- Code read everywhere is first-order at any first-order context and result. -/
@[trust_claim] theorem Reads.interpretation {code : Syntax.Core.Code context grade ty}
    {reading : Hom (Region.space (Measure.Set.univ : Region context))
      (Space.Monad.laws grade (Space.Types.space ty))}
    (reads : Reads code Measure.Set.univ reading)
    (environment : Carrier.Space.FirstOrderContext context) (result : Syntax.FirstOrder ty) :
    FirstOrderInterpretation environment result code :=
  ⟨reads.safe⟩

/-- A reading on the whole space gives the kernel of a first-order
interpretation by taking the corresponding measure on the carriers. Only the
context and result types need to be first order. -/
@[trust_claim] theorem Reads.kernel_apply {code : Syntax.Core.Code context grade ty}
    {reading : Hom (Region.space (Measure.Set.univ : Region context))
      (Space.Monad.laws grade (Space.Types.space ty))}
    (reads : Reads code Measure.Set.univ reading)
    {environment : Carrier.Space.FirstOrderContext context} {result : Syntax.FirstOrder ty}
    (interpretation : FirstOrderInterpretation environment result code)
    (raw : Syntax.Core.Env Carrier.Base.base context) :
    interpretation.kernel raw =
      FirstOrder.Values.lawMeasure grade result
        (reading (Region.everywhere context
          (FirstOrder.Values.ofAtomicEnvironmentHom environment raw))) := by
  rw [FirstOrderInterpretation.kernel_apply]
  exact congrArg (FirstOrder.Values.lawMeasure grade result)
    (reads.meaning interpretation.safe _)

end FirstOrder

end RePPL.Ch.Meaning
