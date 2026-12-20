module

public import RePPL.Ch.MemScope.Relation
public import RePPL.Ch.Meaning.Memo.Cache
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Normalize
public import RePPL.Ch.Meaning.FirstOrder.MemoProduct

/-!
# The supported scope

`Frag` is the fragment of phrases the cache theorem covers, by constructor. A
program gets its certificate by building a derivation of `Frag`, and no rule asks
for a law of the whole program.

The boundary is one rule, `pureCode` and `pureVal`: a subterm that reads only data
variables is drawn as its source law. A table handle in scope is not data, so a
phrase that captures one cannot use the rule, and every operator with no rule of
its own is refused while a handle is in its scope.

**Normalization is a certified barrier.** `normalizeTotal` has no rule of its own.
It classifies its body's mass at each fixed table, which is nonlinear in the
table's law, so no rule of `Comp`'s form can hold for a body that reads an unread
cell (`Tests.Ch.MemScope.Falsifiers`: the source reports zero mass half the time and
a fresh-on-first-read cache never does). A body that has already bound the cells it
reads as data variables takes `pureCode`: the read happens at the barrier, outside
the normalizer, and the normalizer sees a fixed value. That is the source's own
order, so the barrier changes no law.

Refused here, each by the absence of a rule, not by a premise:
- `normalizeTotal` with a handle in its scope.
- `fix` and `vmap` with a handle in scope. `fix` needs a limit rule; `vmap` needs
  initialize-once across lanes.
- A table result that is not data (a nested table or a thunk), and an initializer
  that reads a handle, because `mem` takes its initializer's captures as data.
- `superpose`, `promote`, `fail`, `sumCases` over handles, and data holding handles.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.MemScope.Fragment

open Probability Probability.QuasiBorel

/-- Every variable of a context is data. -/
def AllData : Syntax.Core.Ctx → Prop
  | [] => True
  | ty :: context => Cache.Data ty ∧ AllData context

/-- The result type of a value or code judgment. -/
abbrev resultOf : Syntax.Core.Judgment → Syntax.Type.Ty
  | .val ty => ty
  | .code _ ty => ty
  | .args _ => .unit

/-- A judgment's meaning, read as an s-finite law of its result. -/
noncomputable def lawOf :
    (judgment : Syntax.Core.Judgment) →
      Hom (Meaning.Space.Values.judgmentSpace judgment)
        (SFinite.object (Meaning.Space.Types.space (resultOf judgment)))
  | .val _ => SFinite.unit _
  | .code grade _ => Meaning.Space.Monad.Laws.embed grade _
  | .args _ => Hom.constant _ _ (SFinite.zero _)

/-- The supported fragment, by constructor. -/
inductive Frag : {context : Syntax.Core.Ctx} → {judgment : Syntax.Core.Judgment} → Syntax.Core.Phrase context judgment → Type where
  | var {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var context ty) : Frag (Syntax.Core.Phrase.var boundVar)
  /-- A value reading only data variables. -/
  | pureVal {context data : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} (select : Syntax.Binding.Renaming data context) (dataVars : AllData data)
      (result : Cache.Data ty) (value : Syntax.Core.Phrase data (.val ty)) (safe : Meaning.Safe value Measure.Set.univ) :
      Frag (value.rename select)
  /-- Code reading only data variables: the barrier for every operator with no
  rule of its own, `normalizeTotal` among them. -/
  | pureCode {context data : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty} (select : Syntax.Binding.Renaming data context)
      (dataVars : AllData data) (result : Cache.Data ty) (code : Syntax.Core.Phrase data (.code grade ty))
      (safe : Meaning.Safe code Measure.Set.univ) : Frag (code.rename select)
  | pair {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {first : Syntax.Core.Phrase context (.val left)}
      {second : Syntax.Core.Phrase context (.val right)} :
      Frag first → Frag second → Frag (Syntax.Core.Phrase.pair first second)
  | projectFirst {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {child : Syntax.Core.Phrase context (.val (.product left right))} :
      Frag child → Frag (Syntax.Core.Phrase.projectFirst child)
  | projectSecond {context : Syntax.Core.Ctx} {left right : Syntax.Type.Ty} {child : Syntax.Core.Phrase context (.val (.product left right))} :
      Frag child → Frag (Syntax.Core.Phrase.projectSecond child)
  | lam {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty} {body : Syntax.Core.Phrase (argument :: context) (.val result)} :
      Frag body → Frag (Syntax.Core.Phrase.lam body)
  | app {context : Syntax.Core.Ctx} {argument result : Syntax.Type.Ty} {function : Syntax.Core.Phrase context (.val (.arrow argument result))}
      {input : Syntax.Core.Phrase context (.val argument)} :
      Frag function → Frag input → Frag (Syntax.Core.Phrase.app function input)
  | ite {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty} {condition : Syntax.Core.Phrase context (.val .bool)}
      {first second : Syntax.Core.Phrase context (.val ty)} :
      Frag condition → Frag first → Frag second → Frag (Syntax.Core.Phrase.ite condition first second)
  | listFold {context : Syntax.Core.Ctx} {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
      {step : Syntax.Core.Phrase context (.val (.arrow element (.arrow result result)))}
      {initial : Syntax.Core.Phrase context (.val result)} {values : Syntax.Core.Phrase context (.val (.list element))} :
      Frag step → Frag initial → Frag values → Frag (Syntax.Core.Phrase.listFold step initial values)
  | thunk {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {body : Syntax.Core.Phrase context (.code grade result)} :
      Frag body → Frag (Syntax.Core.Phrase.thunk body)
  | force {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty} {child : Syntax.Core.Phrase context (.val (.thunk grade result))} :
      Frag child → Frag (Syntax.Core.Phrase.force child)
  | ret {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {value : Syntax.Core.Phrase context (.val result)} :
      Frag value → Frag (Syntax.Core.Phrase.ret value)
  | lift {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty} {body : Syntax.Core.Phrase context (.code .prob result)} :
      Frag body → Frag (Syntax.Core.Phrase.lift body)
  | bind {context : Syntax.Core.Ctx} {left right : Syntax.Type.Grade} {first result : Syntax.Type.Ty}
      {source : Syntax.Core.Phrase context (.code left first)} {body : Syntax.Core.Phrase (first :: context) (.code right result)} :
      Frag source → Frag body → Frag (Syntax.Core.Phrase.bind source body)
  | score {context : Syntax.Core.Ctx} {weight : Syntax.Core.Phrase context (.val (.real .nonneg))} :
      Frag weight → Frag (Syntax.Core.Phrase.score weight)
  /-- A table whose initializer reads only data variables. -/
  | mem {context data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty} (select : Syntax.Binding.Renaming data context)
      (dataVars : AllData data) (keyEvidence : Syntax.Core.Key key) (resultEvidence : Syntax.FirstOrder result)
      (resultData : Cache.Data result) (body : Syntax.Core.Phrase (key :: data) (.code .prob result))
      (safe : Meaning.Safe body Measure.Set.univ) :
      Frag (Syntax.Core.Phrase.mem keyEvidence (body.rename select.lift))

/-- The cache's reading of a data context's environment, through a selection. -/
noncomputable def dataEnv :
    {data context : Syntax.Core.Ctx} →
      Syntax.Binding.Renaming data context →
      AllData data →
      Hom (Cache.CEnv context) (Meaning.Space.Types.environment data)
  | [], _, _, _ => Space.terminate _
  | _ :: _, _, select, data =>
      Space.pair (Hom.comp (Cache.toSpace data.1) (Cache.clookup (select .head)))
        (dataEnv (fun boundVar => select (.tail boundVar)) data.2)

/-- Scoring in the cache leaves the heap. -/
noncomputable def scoreCache :
    Hom (Meaning.Space.Types.space (.real .nonneg)) (Cache (Cache.CV .unit)) :=
  Space.curry (SFinite.bindContext (Hom.comp Meaning.Space.Primitive.scoreValue (Space.first _ _))
    (Hom.comp (SFinite.unit (Space.product (Cache.CV .unit) Cache.Heap))
      (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _)))))

/-- The next identity. -/
noncomputable def bumpHom : Hom Cache.Heap Cache.Heap :=
  Space.pair
    (Hom.comp (Hom.ofMeasurable (Measure.MeasurableMap.from_discrete _ Nat.succ)) (Space.first _ _))
    (Space.second _ _)

section Read

variable {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}

/-- The context of a handle's read. -/
noncomputable abbrev ReadContext (data : Syntax.Core.Ctx) (key : Syntax.Type.Ty) :
    Space Meaning.Space.Types.randomSource :=
  Space.product
    (Space.product
      (Space.product (Meaning.Space.Types.space .nat) (Meaning.Space.Types.environment data))
      (Cache.CV key))
    Cache.Heap

/-- The key of a handle's read. -/
noncomputable def readKey {data : Syntax.Core.Ctx} {key : Syntax.Type.Ty}
    (keyData : Cache.Data key) : Hom (ReadContext data key) (Meaning.Space.Types.space key) :=
  Hom.comp (Cache.toSpace keyData) (Hom.comp (Space.second _ _) (Space.first _ _))

/-- The cell a handle's read finds. -/
noncomputable def readCell {data : Syntax.Core.Ctx} {key : Syntax.Type.Ty} (result : Syntax.Type.Ty)
    (keyData : Cache.Data key) :
    Hom (ReadContext data key) (Meaning.Space.Types.space (.sum result .unit)) :=
  Hom.comp (Space.evaluate _ _)
    (Space.pair
      (Hom.comp (Cache.cellsHom key result)
        (Space.pair (Space.second _ _)
          (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))))
      (readKey keyData))

/-- A stored cell returns. -/
noncomputable def readHit {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (resultData : Cache.Data result) :
    Hom (Space.product (ReadContext data key) (Meaning.Space.Types.space result))
      (SFinite.object (Space.product (Cache.CV result) Cache.Heap)) :=
  Hom.comp (SFinite.unit _)
    (Space.pair (Hom.comp (Cache.ofSpace resultData) (Space.second _ _))
      (Hom.comp (Space.second _ _) (Space.first _ _)))

/-- The body's law at a handle's read. -/
noncomputable def readLaw {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (keyData : Cache.Data key)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result))) :
    Hom (ReadContext data key) (SFinite.object (Meaning.Space.Types.space result)) :=
  Hom.comp (Meaning.Space.Monad.Laws.embed .prob _)
    (Hom.comp body
      (Space.pair (readKey keyData)
        (Hom.comp (Space.second _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))))

/-- Return the value drawn, with the cell stored. -/
noncomputable def readStore {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (equality : KeyEquality (Meaning.Space.Types.space key)) (keyData : Cache.Data key)
    (resultData : Cache.Data result) :
    Hom (Space.product (ReadContext data key) (Meaning.Space.Types.space result))
      (SFinite.object (Space.product (Cache.CV result) Cache.Heap)) :=
  Hom.comp (SFinite.unit _)
    (Space.pair (Hom.comp (Cache.ofSpace resultData) (Space.second _ _))
      (Hom.comp (Cache.storeHom key result equality)
        (Space.pair
          (Space.pair
            (Space.pair (Hom.comp (Space.second _ _) (Space.first _ _))
              (Hom.comp (Space.first _ _)
                (Hom.comp (Space.first _ _) (Hom.comp (Space.first _ _) (Space.first _ _)))))
            (Hom.comp (readKey keyData) (Space.first _ _)))
          (Space.second _ _))))

/-- An unread cell is drawn from the body and stored. -/
noncomputable def readMiss {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (equality : KeyEquality (Meaning.Space.Types.space key)) (keyData : Cache.Data key)
    (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result))) :
    Hom (ReadContext data key) (SFinite.object (Space.product (Cache.CV result) Cache.Heap)) :=
  SFinite.bindContext (readLaw keyData body) (readStore equality keyData resultData)

/-- A handle's read: a stored cell, or a draw from the body that is stored. -/
noncomputable def readKernel (equality : KeyEquality (Meaning.Space.Types.space key))
    (keyData : Cache.Data key)
    (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result))) :
    Hom (ReadContext data key) (SFinite.object (Space.product (Cache.CV result) Cache.Heap)) :=
  Cache.caseSum (readCell result keyData) (readHit resultData)
    (Hom.comp (readMiss equality keyData resultData body) (Space.first _ _))

/-- The handle at an identity and captured environment. -/
noncomputable def handleHom (equality : KeyEquality (Meaning.Space.Types.space key))
    (keyData : Cache.Data key)
    (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result))) :
    Hom (Space.product (Meaning.Space.Types.space .nat) (Meaning.Space.Types.environment data))
      (Cache.CV (.arrow key result)) :=
  Space.curry (Space.curry (readKernel equality keyData resultData body))

end Read

/-- After the rest of a fold: the step at the head, then its result at the rest. -/
noncomputable def foldNext {X : Space Meaning.Space.Types.randomSource}
    {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    (stepAt : Hom X (Cache.CV (.arrow element (.arrow result result)))) :
    Hom
      (Space.product
        (Space.product (Meaning.Space.Types.space element)
          (Space.product (Cache (Cache.CV result)) X))
        (Cache.CV result))
      (Cache (Cache.CV result)) :=
  Cache.cbind
    (Hom.comp (Space.evaluate _ _)
      (Space.pair
        (Hom.comp stepAt
          (Hom.comp (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))
        (Hom.comp (Cache.ofSpace elementData) (Hom.comp (Space.first _ _) (Space.first _ _)))))
    (Hom.comp (Space.evaluate _ _)
      (Space.pair (Space.second _ _) (Hom.comp (Space.second _ _) (Space.first _ _))))

/-- One step of a fold in the cache: the rest first, then the step at the head. -/
noncomputable def foldStep {X : Space Meaning.Space.Types.randomSource}
    {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    (stepAt : Hom X (Cache.CV (.arrow element (.arrow result result)))) :
    Hom
      (Space.product (Meaning.Space.Types.space element)
        (Space.product (Cache (Cache.CV result)) X))
      (Cache (Cache.CV result)) :=
  Cache.cbind (Hom.comp (Space.first _ _) (Space.second _ _)) (foldNext elementData stepAt)

/-- A fold in the cache. -/
noncomputable def foldCache {X : Space Meaning.Space.Types.randomSource}
    {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    (stepAt : Hom X (Cache.CV (.arrow element (.arrow result result))))
    (initialAt : Hom X (Cache.CV result)) :
    Hom (Space.product (Meaning.Space.Types.space (.list element)) X) (Cache (Cache.CV result)) :=
  Meaning.FirstOrder.List.foldHom (Cache.cunit initialAt) (foldStep elementData stepAt)

section Sequencing

variable {P : Space Meaning.Space.Types.randomSource}

/-- The pair of the two values a pair has bound. -/
noncomputable def pairLast (P A B : Space Meaning.Space.Types.randomSource) :
    Hom (Space.product (Space.product P A) B) (Space.product A B) :=
  Space.pair (Hom.comp (Space.second P A) (Space.first (Space.product P A) B))
    (Space.second (Space.product P A) B)

/-- The rest of a pair, after its first value. -/
noncomputable def pairNext {left right : Syntax.Type.Ty}
    (secondCache : Hom P (Cache (Cache.CV right))) :
    Hom (Space.product P (Cache.CV left)) (Cache (Cache.CV (.product left right))) :=
  Cache.cbind (Hom.comp secondCache (Space.first P (Cache.CV left)))
    (Cache.cunit (pairLast P (Cache.CV left) (Cache.CV right)))

/-- The first component of a bound pair. -/
noncomputable def takeFirst (P : Space Meaning.Space.Types.randomSource)
    (left right : Syntax.Type.Ty) :
    Hom (Space.product P (Cache.CV (.product left right))) (Cache.CV left) :=
  Hom.comp (Space.first (Cache.CV left) (Cache.CV right))
    (Space.second P (Space.product (Cache.CV left) (Cache.CV right)))

/-- The second component of a bound pair. -/
noncomputable def takeSecond (P : Space Meaning.Space.Types.randomSource)
    (left right : Syntax.Type.Ty) :
    Hom (Space.product P (Cache.CV (.product left right))) (Cache.CV right) :=
  Hom.comp (Space.second (Cache.CV left) (Cache.CV right))
    (Space.second P (Space.product (Cache.CV left) (Cache.CV right)))

/-- Apply the function a call has bound to the argument it has bound. -/
noncomputable def callLast (P : Space Meaning.Space.Types.randomSource)
    (argument result : Syntax.Type.Ty) :
    Hom (Space.product (Space.product P (Cache.CV (.arrow argument result))) (Cache.CV argument))
      (Cache (Cache.CV result)) :=
  Hom.comp (Space.evaluate (Cache.CV argument) (Cache (Cache.CV result)))
    (Space.pair
      (Hom.comp (Space.second P (Cache.CV (.arrow argument result)))
        (Space.first (Space.product P (Cache.CV (.arrow argument result))) (Cache.CV argument)))
      (Space.second (Space.product P (Cache.CV (.arrow argument result))) (Cache.CV argument)))

/-- The rest of a call, after its function. -/
noncomputable def callNext {argument result : Syntax.Type.Ty}
    (inputCache : Hom P (Cache (Cache.CV argument))) :
    Hom (Space.product P (Cache.CV (.arrow argument result))) (Cache (Cache.CV result)) :=
  Cache.cbind (Hom.comp inputCache (Space.first P (Cache.CV (.arrow argument result))))
    (callLast P argument result)

/-- The branch a bound condition selects. -/
noncomputable def choiceNext {ty : Syntax.Type.Ty} (yes no : Hom P (Cache (Cache.CV ty))) :
    Hom (Space.product P (Cache.CV .bool)) (Cache (Cache.CV ty)) :=
  Table.branch (Space.second P (Cache.CV .bool)) (Hom.comp yes (Space.first P (Cache.CV .bool)))
    (Hom.comp no (Space.first P (Cache.CV .bool)))

/-- A law no table reaches, drawn with the heap unchanged. -/
noncomputable def sampleCache {grade : Syntax.Type.Grade} {ty : Syntax.Type.Ty}
    (data : Cache.Data ty)
    (law : Hom P (Meaning.Space.Monad.laws grade (Meaning.Space.Types.space ty))) :
    Hom P (Cache (Cache.CV ty)) :=
  Space.curry (SFinite.bindContext
    (Hom.comp (Meaning.Space.Monad.Laws.embed grade (Meaning.Space.Types.space ty))
      (Hom.comp law (Space.first P Cache.Heap)))
    (Hom.comp (SFinite.unit (Space.product (Cache.CV ty) Cache.Heap))
      (Space.pair
        (Hom.comp (Cache.ofSpace data)
          (Space.second (Space.product P Cache.Heap) (Meaning.Space.Types.space ty)))
        (Hom.comp (Space.second P Cache.Heap)
          (Space.first (Space.product P Cache.Heap) (Meaning.Space.Types.space ty))))))

/-- A fold after its list, step and initial value have been bound. -/
noncomputable def foldLast (P : Space Meaning.Space.Types.randomSource)
    {element result : Syntax.Type.Ty} (elementData : Cache.Data element) :
    Hom
      (Space.product
        (Space.product (Space.product P (Cache.CV (.arrow element (.arrow result result))))
          (Cache.CV result))
        (Cache.CV (.list element)))
      (Cache (Cache.CV result)) :=
  let bound := Space.product (Space.product P (Cache.CV (.arrow element (.arrow result result))))
    (Cache.CV result)
  Hom.comp
    (foldCache elementData
      (Hom.comp (Space.second P (Cache.CV (.arrow element (.arrow result result))))
        (Space.first (Space.product P (Cache.CV (.arrow element (.arrow result result))))
          (Cache.CV result)))
      (Space.second (Space.product P (Cache.CV (.arrow element (.arrow result result))))
        (Cache.CV result)))
    (Space.pair (Space.second bound (Cache.CV (.list element)))
      (Space.first bound (Cache.CV (.list element))))

/-- A fold after its step and initial value. -/
noncomputable def foldAfterInitial {element result : Syntax.Type.Ty}
    (elementData : Cache.Data element) (valuesCache : Hom P (Cache (Cache.CV (.list element)))) :
    Hom
      (Space.product (Space.product P (Cache.CV (.arrow element (.arrow result result))))
        (Cache.CV result))
      (Cache (Cache.CV result)) :=
  Cache.cbind
    (Hom.comp valuesCache
      (Hom.comp (Space.first P (Cache.CV (.arrow element (.arrow result result))))
        (Space.first (Space.product P (Cache.CV (.arrow element (.arrow result result))))
          (Cache.CV result))))
    (foldLast P elementData)

/-- A fold after its step. -/
noncomputable def foldAfterStep {element result : Syntax.Type.Ty} (elementData : Cache.Data element)
    (initialCache : Hom P (Cache (Cache.CV result)))
    (valuesCache : Hom P (Cache (Cache.CV (.list element)))) :
    Hom (Space.product P (Cache.CV (.arrow element (.arrow result result))))
      (Cache (Cache.CV result)) :=
  Cache.cbind
    (Hom.comp initialCache (Space.first P (Cache.CV (.arrow element (.arrow result result)))))
    (foldAfterInitial elementData valuesCache)

/-- A table's allocation: a fresh identity and its handle. -/
noncomputable def allocCache {data : Syntax.Core.Ctx} {key result : Syntax.Type.Ty}
    (keyEvidence : Syntax.Core.Key key) (resultData : Cache.Data result)
    (body : Hom (Meaning.Space.Types.environment (key :: data))
      (Meaning.Space.Monad.laws .prob (Meaning.Space.Types.space result)))
    (captured : Hom P (Meaning.Space.Types.environment data)) :
    Hom P (Cache (Cache.CV (.arrow key result))) :=
  Space.curry (Hom.comp (SFinite.unit (Space.product (Cache.CV (.arrow key result)) Cache.Heap))
    (Space.pair
      (Hom.comp
        (handleHom (Cache.keyEquality keyEvidence)
          (Cache.keyData keyEvidence) resultData body)
        (Space.pair
          (Hom.comp (Space.first (Meaning.Space.Types.space .nat) _) (Space.second P Cache.Heap))
          (Hom.comp captured (Space.first P Cache.Heap))))
      (Hom.comp bumpHom (Space.second P Cache.Heap))))

end Sequencing

/-- The cache's translation, by the fragment's constructors. -/
noncomputable def Frag.translate :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      {phrase : Syntax.Core.Phrase context judgment} →
      Frag phrase →
      Hom (Cache.CEnv context) (Cache (Cache.CV (resultOf judgment)))
  | _, _, _, .var boundVar => Cache.cunit (Cache.clookup boundVar)
  | _, _, _, .pureVal select dataVars result value safe =>
      Cache.cunit (Hom.comp (Cache.ofSpace result)
        (Hom.comp (Meaning.Safe.Meaning.meaning value safe) (dataEnv select dataVars)))
  | _, _, _, .pureCode select dataVars result code safe =>
      sampleCache result
        (Hom.comp (Meaning.Safe.Meaning.meaning code safe) (dataEnv select dataVars))
  | _, _, _, .pair first second => Cache.cbind first.translate (pairNext second.translate)
  | _, _, _, .projectFirst child => Cache.cbind child.translate (Cache.cunit (takeFirst _ _ _))
  | _, _, _, .projectSecond child => Cache.cbind child.translate (Cache.cunit (takeSecond _ _ _))
  | _, _, _, .lam body => Cache.cunit (Space.curry (Hom.comp body.translate (Space.swap _ _)))
  | _, _, _, .app function input => Cache.cbind function.translate (callNext input.translate)
  | _, _, _, .ite condition first second =>
      Cache.cbind condition.translate (choiceNext first.translate second.translate)
  | _, _, _, .listFold elementData step initial values =>
      Cache.cbind step.translate (foldAfterStep elementData initial.translate values.translate)
  | _, _, _, .thunk body => Cache.cunit body.translate
  | _, _, _, .force child => Cache.cbind child.translate (Space.second _ _)
  | _, _, _, .ret value => value.translate
  | _, _, _, .lift body => body.translate
  | _, _, _, .bind source body =>
      Cache.cbind source.translate (Hom.comp body.translate (Space.swap _ _))
  | _, _, _, .score weight => Cache.cbind weight.translate (Hom.comp scoreCache (Space.second _ _))
  | _, _, _, .mem select dataVars keyEvidence _ resultData body safe =>
      allocCache keyEvidence resultData (Meaning.Safe.Meaning.meaning body safe)
        (dataEnv select dataVars)

/-- A fragment phrase is safe. -/
theorem Frag.safe :
    {context : Syntax.Core.Ctx} →
      {judgment : Syntax.Core.Judgment} →
      {phrase : Syntax.Core.Phrase context judgment} →
      Frag phrase →
      Meaning.Safe phrase Measure.Set.univ
  | _, _, _, .var boundVar => Meaning.Safe.var boundVar
  | _, _, _, .pureVal select _ _ value safe => Meaning.Safe.rename value select safe
  | _, _, _, .pureCode select _ _ code safe => Meaning.Safe.rename code select safe
  | _, _, _, .pair first second => Meaning.Safe.pair first.safe second.safe
  | _, _, _, .projectFirst child => Meaning.Safe.projectFirst child.safe
  | _, _, _, .projectSecond child => Meaning.Safe.projectSecond child.safe
  | _, _, _, .lam body => Meaning.Safe.lam body.safe
  | _, _, _, .app function input => Meaning.Safe.app function.safe input.safe
  | _, _, _, .ite condition first second => Meaning.Safe.ite condition.safe first.safe second.safe
  | _, _, _, .listFold _ step initial values =>
      Meaning.Safe.listFold step.safe initial.safe values.safe
  | _, _, _, .thunk body => Meaning.Safe.thunk body.safe
  | _, _, _, .force child => Meaning.Safe.force child.safe
  | _, _, _, .ret value => Meaning.Safe.ret value.safe
  | _, _, _, .lift body => Meaning.Safe.lift body.safe
  | _, _, _, .bind source body => Meaning.Safe.bind source.safe body.safe
  | _, _, _, .score weight => Meaning.Safe.score weight.safe
  | _, _, _, .mem select _ keyEvidence resultEvidence _ body safe =>
      Meaning.Safe.mem_firstOrder keyEvidence (Meaning.Safe.rename body select.lift safe)
        resultEvidence

end RePPL.Ch.MemScope.Fragment
