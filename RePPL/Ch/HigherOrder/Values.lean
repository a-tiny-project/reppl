import RePPL.Ch.HigherOrder.Countable
import RePPL.Ch.HigherOrder.Memo
import RePPL.Ch.HigherOrder.Operations
import RePPL.Ch.HigherOrder.Primitive
import RePPL.Ch.HigherOrder.Recur
import RePPL.Ch.HigherOrder.Support
import RePPL.Ch.HigherOrder.Tensor
import RePPL.Ch.TypeNotation
import Problib.QuasiBorel.SFinite.Probability.Normalize
import Trust.Claim

set_option autoImplicit false

namespace RePPL.Ch.HigherOrder

open Problib

/-- The QBS space of a judgment. Argument tuples share the typed product of an
environment. Code of a grade denotes the laws of that grade, as its thunk does. -/
@[reducible] noncomputable def judgmentSpace : Judgment → QuasiBorel.Space randomSource
  | .val ty => space ty
  | .args types => environment types
  | .code grade ty => laws grade (space ty)

/-- A literal's point of its QBS space: each scalar through the base's literal
field, and a tensor as the morphism its entries give out of the finite indices. -/
noncomputable def literalPoint : {ty : Ty} → (kind : LiteralType ty) → kind.Carrier →
    (space ty).Carrier
  | _, .bool, value => value
  | _, .nat, value => value
  | _, .real, value => Semantics.base.realLiteral value
  | _, .nnreal, value => Semantics.base.nnrealLiteral value
  | _, .positive, value => Semantics.base.positiveLiteral value
  | _, .unitInterval, value => Semantics.base.intervalLiteral value
  | _, .index _, value => value
  | _, .product left right, value => (literalPoint left value.1, literalPoint right value.2)
  | _, .tensor _ element, value => ofIndex fun index => literalPoint element (value.apply index)

universe u v w x

/-- A meaning together with the condition under which it exists. `get` never
inspects its proof, so a phrase whose condition holds reduces by `rfl`. -/
@[trust_claim] structure Denotation (α : Type u) where
  Dom : Prop
  get : Dom → α

namespace Denotation

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}

/-- A meaning that always exists. -/
@[reducible, trust_claim] def total (value : α) : Denotation α :=
  ⟨True, fun _ => value⟩

/-- A meaning this interpretation does not give. -/
@[reducible, trust_claim] def none : Denotation α :=
  ⟨False, False.elim⟩

/-- A meaning built from one child's meaning. -/
@[reducible, trust_claim] def map (child : Denotation α) (function : α → β) : Denotation β :=
  ⟨child.Dom, fun exists_ => function (child.get exists_)⟩

/-- A meaning built from two children's meanings. -/
@[reducible, trust_claim] def map2 (left : Denotation α) (right : Denotation β) (function : α → β → γ) :
    Denotation γ :=
  ⟨left.Dom ∧ right.Dom, fun exists_ => function (left.get exists_.1) (right.get exists_.2)⟩

/-- A meaning built from three children's meanings. -/
@[reducible, trust_claim] def map3 (first : Denotation α) (second : Denotation β) (third : Denotation γ)
    (function : α → β → γ → δ) : Denotation δ :=
  ⟨first.Dom ∧ second.Dom ∧ third.Dom, fun exists_ =>
    function (first.get exists_.1) (second.get exists_.2.1) (third.get exists_.2.2)⟩

end Denotation

namespace Recur

variable {context : Ctx} {grade : Grade} {ty : Ty} {current : Ctx}

/-- What the positive reading gives a phrase: a positive map at code, and
nothing at a value or argument tuple. -/
@[reducible] def Reading (context : Ctx) (grade : Grade) (ty : Ty) (current : Ctx) :
    Judgment → Type
  | .code _ result => Denotation (Map context grade ty current result)
  | .val _ => Unit
  | .args _ => Unit

/-- A phrase without a positive reading. -/
@[reducible] def unread : (judgment : Judgment) → Reading context grade ty current judgment
  | .code _ _ => .none
  | .val _ => ()
  | .args _ => ()

/-- A child that never names the recursive binder reads its own meaning.
Any other child reads its open reading. -/
@[reducible, trust_claim] noncomputable def child (scope : Scope context grade ty current)
    {childGrade : Grade} {result : Ty} (phrase : Phrase current (.code childGrade result))
    (own : Denotation (QuasiBorel.Hom (environment current) (laws childGrade (space result))))
    (opened : Denotation (Map context grade ty current result)) :
    Denotation (Map context grade ty current result) :=
  if scope.omits phrase then own.map leaf else opened

/-- Forcing the recursive binder is a call. No other force has an open
reading. -/
@[trust_claim] noncomputable def force (scope : Scope context grade ty current)
    {callGrade : Grade} {callTy : Ty} :
    Phrase current (.val (.thunk callGrade callTy)) →
      Denotation (Map context grade ty current callTy)
  | .var boundVar =>
      ⟨(⟨_, boundVar⟩ : Σ value, Var current value) = ⟨_, scope.again⟩,
        fun same => Eq.ndrec (motive := Map context grade ty current) (call scope)
          (Ty.thunk.inj (congrArg Sigma.fst same)).2.symm⟩
  | _ => .none

/-- The meaning of a recursion from its body's reading: it exists when the
reading does, the binder's position can be held, and at the probability grade
the least law has mass one at every environment. -/
@[trust_claim] noncomputable def meaning
    (reading : Denotation (Map context grade ty (.thunk grade ty :: context) ty)) :
    Denotation (QuasiBorel.Hom (environment context) (laws grade (space ty))) :=
  ⟨reading.Dom ∧ Holds grade ty context ∧
      ∀ (exists_ : reading.Dom) (holds : Holds grade ty context),
        Ready grade (reading.get exists_) holds,
    fun exists_ => law grade (reading.get exists_.1) exists_.2.1 (exists_.2.2 exists_.1 exists_.2.1)⟩

end Recur

mutual

/-- Interpret the actual Church phrase by composing existing QBS morphisms,
together with the condition under which it has a meaning. Code reads the law
monad of its grade. `normalize` has a meaning when its body's law has finite,
nonzero mass at every environment. `superpose` sums its body over the index
type's values. `mem` draws its body's independent laws over structural finite
keys at every result type; other keys require a first-order result. `vmap` draws the
product of its body's laws at the tensor's entries. `recur` has the least law
of its body's positive reading (`recurRead`), when the body has one. -/
@[trust_claim] noncomputable def denote : {context : Ctx} → {judgment : Judgment} →
    Phrase context judgment →
      Denotation (QuasiBorel.Hom (environment context) (judgmentSpace judgment))
  | _, _, .var boundVar => .total (lookup boundVar)
  | _, _, .unit => .total (QuasiBorel.Hom.constant _ _ ())
  | _, _, .bool value => .total (QuasiBorel.Hom.constant _ _ value)
  | _, _, .atom value => .total (QuasiBorel.Hom.constant _ _ value)
  | _, _, .atomEq left right =>
      .map2 (denote left) (denote right) fun left right =>
        QuasiBorel.Hom.comp atomEq
          (QuasiBorel.Space.pair left right)
  | _, _, .indexEq left right =>
      .map2 (denote left) (denote right) fun left right =>
        QuasiBorel.Hom.comp (indexEq _)
          (QuasiBorel.Space.pair left right)
  | _, _, .indexArith op left right =>
      .map2 (denote left) (denote right) fun left right =>
        QuasiBorel.Hom.comp (indexArith op)
          (QuasiBorel.Space.pair left right)
  | _, _, .nat value => .total (QuasiBorel.Hom.constant _ _ value)
  | _, _, .real value => .total (QuasiBorel.Hom.constant _ _ (Semantics.base.realLiteral value))
  | _, _, .nnrat value => .total (QuasiBorel.Hom.constant _ _ (Semantics.base.nnrealLiteral value))
  | _, _, .positive value =>
      .total (QuasiBorel.Hom.constant _ _ (Semantics.base.positiveLiteral value))
  | _, _, .interval value =>
      .total (QuasiBorel.Hom.constant _ _ (Semantics.base.intervalLiteral value))
  | _, _, .literal form value => .total (QuasiBorel.Hom.constant _ _ (literalPoint form.kind value))
  | _, _, .nullary op => .total (QuasiBorel.Hom.constant _ _ (nullaryValue op))
  | _, _, .unary op child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp (unaryValue op) child
  | _, _, .binary op left right =>
      .map2 (denote left) (denote right) fun left right =>
        QuasiBorel.Hom.comp (binaryValue op)
          (QuasiBorel.Space.pair left right)
  | _, _, .pair left right =>
      .map2 (denote left) (denote right) fun left right =>
        QuasiBorel.Space.pair left right
  | _, _, .projectFirst child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) child
  | _, _, .projectSecond child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) child
  | _, _, .inl child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.inl _ _) child
  | _, _, .inr child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.inr _ _) child
  | _, _, .valueSumCases scrutinee left right =>
      .map3 (denote scrutinee) (denote left) (denote right) fun scrutinee left right =>
        sumCases scrutinee left right
  | _, _, .lam body =>
      (denote body).map fun body =>
        abstractValue body
  | _, _, .app function argument =>
      .map2 (denote function) (denote argument) fun function argument =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
          (QuasiBorel.Space.pair function argument)
  | _, _, .ite condition left right =>
      .map3 (denote condition) (denote left) (denote right) fun condition left right =>
        choose condition left right
  | _, _, .reduce (shape := shape) op numeric child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp (reduce shape op numeric) child
  | _, _, .tabulate body =>
      (denote body).map fun body =>
        abstractValue body
  | _, _, .tensorIndex tensor index =>
      .map2 (denote tensor) (denote index) fun tensor index =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
          (QuasiBorel.Space.pair tensor index)
  | _, _, .listNil => .total (QuasiBorel.Hom.constant _ _ [])
  | _, _, .listCons head tail =>
      .map2 (denote head) (denote tail) fun head tail =>
        QuasiBorel.Hom.comp (QuasiBorel.Space.listCons _)
          (QuasiBorel.Space.pair head tail)
  | _, _, .listView child =>
      (denote child).map fun child =>
        QuasiBorel.Hom.comp
          (QuasiBorel.Space.sumMap (QuasiBorel.Hom.constant _ (space .unit) ())
            (QuasiBorel.Hom.identity _))
          (QuasiBorel.Hom.comp (QuasiBorel.Space.listView _) child)
  | _, _, .listFold step initial values =>
      .map3 (denote step) (denote initial) (denote values) fun step initial values =>
        QuasiBorel.Hom.comp
          (QuasiBorel.Space.listFold initial
            (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
              (QuasiBorel.Space.pair
                (QuasiBorel.Hom.comp (QuasiBorel.Space.evaluate _ _)
                  (QuasiBorel.Space.pair
                    (QuasiBorel.Hom.comp step
                      (QuasiBorel.Hom.comp (QuasiBorel.Space.second _ _) (QuasiBorel.Space.second _
                          _)))
                    (QuasiBorel.Space.first _ _)))
                (QuasiBorel.Hom.comp (QuasiBorel.Space.first _ _) (QuasiBorel.Space.second _ _)))))
          (QuasiBorel.Space.pair values
            (QuasiBorel.Hom.identity _))
  | _, _, .argsNil => .total (QuasiBorel.Space.terminate _)
  | _, _, .argsCons first rest =>
      .map2 (denote first) (denote rest) fun first rest =>
        QuasiBorel.Space.pair first rest
  | _, _, .thunk body => denote (judgment := .code _ _) body
  | _, _, .ret value =>
      (denote value).map fun value => QuasiBorel.Hom.comp (Laws.unit .prob _) value
  | _, _, .realFn function argument =>
      (denote argument).map fun argument =>
        QuasiBorel.Hom.comp (Laws.unit .prob _)
          (QuasiBorel.Hom.comp (realFunctionValue function) argument)
  | _, _, .prim primitive arguments =>
      (denote arguments).map fun arguments =>
        QuasiBorel.Hom.comp (primitiveValue primitive) arguments
  | _, _, .lift body =>
      (denote body).map fun body =>
        QuasiBorel.Hom.comp (QuasiBorel.SFinite.ofProbabilityHom _) body
  | _, _, .bind source body =>
      .map2 (denote source) (denote body) fun source body => Laws.sequence _ _ source body
  | _, _, .score weight =>
      (denote weight).map fun weight => QuasiBorel.Hom.comp scoreValue weight
  | _, _, .normalize body =>
      ⟨(denote body).Dom ∧ ∀ (exists_ : (denote body).Dom) point,
          Measure.Measure.IsNormalizable (((denote body).get exists_) point).val,
        fun exists_ => QuasiBorel.SFinite.normalize ((denote body).get exists_.1)
          (exists_.2 exists_.1)⟩
  | _, _, .sumCases scrutinee left right =>
      .map3 (denote scrutinee) (denote left) (denote right) fun scrutinee left right =>
        sumCases scrutinee left right
  | _, _, .superpose countable body =>
      (denote body).map fun body => superposeValue countable body
  | _, _, .mem (result := result) key body =>
      ⟨(denote body).Dom ∧ MemoResult key result,
        fun exists_ => selectedMemValue key exists_.2 ((denote body).get exists_.1)⟩
  | _, _, .vmap values body =>
      .map2 (denote values) (denote body) fun values body => vmapValue values body
  | _, _, .force child => denote (judgment := .val (.thunk _ _)) child
  | _, _, .recur body =>
      Recur.meaning (Recur.child (Recur.Scope.root _ _ _) body (denote body)
        (recurRead body (Recur.Scope.root _ _ _)))
termination_by structural _ _ phrase => phrase

/-- The positive reading of a phrase in a recursive body, given the binder's
scope. A force of the binder is a call, bind reads both children, and a case
split reads both branches after an independent scrutinee. Each child that
never names the binder reads its own meaning (`Recur.child`). -/
@[trust_claim] noncomputable def recurRead : {context : Ctx} → {grade : Grade} → {ty : Ty} →
    {current : Ctx} → {judgment : Judgment} → Phrase current judgment →
      Recur.Scope context grade ty current → Recur.Reading context grade ty current judgment
  | _, _, _, _, _, .force child, scope => Recur.force scope child
  | _, _, _, _, _, .bind source body, scope =>
      .map2 (Recur.child scope source (denote source) (recurRead source scope))
        (Recur.child (scope.cons _) body (denote body) (recurRead body (scope.cons _)))
        Recur.bind
  | _, _, _, _, _, .sumCases scrutinee first second, scope =>
      let branches := Denotation.map3 (denote scrutinee)
        (Recur.child (scope.cons _) first (denote first) (recurRead first (scope.cons _)))
        (Recur.child (scope.cons _) second (denote second) (recurRead second (scope.cons _)))
        Recur.cases
      ⟨scope.omits scrutinee = true ∧ branches.Dom, fun exists_ => branches.get exists_.2⟩
  | _, _, _, _, judgment, _, _ => Recur.unread judgment
termination_by structural _ _ _ _ _ phrase _ => phrase

end

/-- Evidence that the interpretation gives a phrase a meaning. -/
abbrev Interpretable {context : Ctx} {judgment : Judgment} (phrase : Phrase context judgment) :
    Prop :=
  (denote phrase).Dom

/-- The meaning of an interpretable phrase. -/
@[trust_claim] noncomputable def interpret {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (interpretable : Interpretable phrase) :
    QuasiBorel.Hom (environment context) (judgmentSpace judgment) :=
  (denote phrase).get interpretable

/-- Finite memo tables support functions and laws as entries. -/
@[trust_claim] theorem Interpretable.mem_finite {Γ : Ctx} {key τ : Ty}
    (finite : FiniteKey key) {body : Code (key :: Γ) .prob τ}
    (h : Interpretable body) : Interpretable (Code.mem finite.key body) := by
  refine ⟨h, ?_⟩
  simp only [MemoResult, finiteKey?_key]

@[trust_claim] theorem interpret_mem_finite {Γ : Ctx} {key τ : Ty}
    (finite : FiniteKey key) (body : Code (key :: Γ) .prob τ) (h : Interpretable body) :
    interpret (Code.mem finite.key body) (Interpretable.mem_finite finite h) =
      finiteMemValue finite (interpret body h) :=
  selectedMemValue_finite finite (Interpretable.mem_finite finite h).2
    (interpret body h)

/-- Every first-order result retains its memo interpretation at every key. -/
@[trust_claim] theorem Interpretable.mem_firstOrder {Γ : Ctx} {key τ : Ty}
    (keyEvidence : Key key) {body : Code (key :: Γ) .prob τ}
    (h : Interpretable body) (resultEvidence : Semantics.FirstOrder τ) :
    Interpretable (Code.mem keyEvidence body) :=
  ⟨h, MemoResult.firstOrder keyEvidence resultEvidence⟩

/-- `normalize` is interpretable when its body is, with finite, nonzero mass
at every environment. -/
@[trust_claim] theorem Interpretable.normalize {context : Ctx} {result : Ty}
    {body : Phrase context (.code .sfin result)} (interpretable : Interpretable body)
    (ready : ∀ point, Measure.Measure.IsNormalizable (interpret body interpretable point).val) :
    Interpretable (Phrase.normalize body) :=
  ⟨interpretable, fun _ => ready⟩

/-- `normalize` denotes Problib's normalization of its body's law family. -/
@[trust_claim] theorem interpret_normalize {context : Ctx} {result : Ty}
    (body : Phrase context (.code .sfin result))
    (interpretable : Interpretable (Phrase.normalize body)) :
    interpret (Phrase.normalize body) interpretable =
      QuasiBorel.SFinite.normalize (interpret body interpretable.1)
        (interpretable.2 interpretable.1) :=
  rfl

/-- Normalization reads only the law it normalizes: equal laws at two points of
two families normalize to the same probability law. -/
@[trust_claim] theorem normalize_congr_at {domain codomain : QuasiBorel.Space randomSource}
    {target : QuasiBorel.Space randomSource}
    (left : QuasiBorel.Hom domain (QuasiBorel.SFinite.object target))
    (leftReady : ∀ point, Measure.Measure.IsNormalizable (left point).val)
    (right : QuasiBorel.Hom codomain (QuasiBorel.SFinite.object target))
    (rightReady : ∀ point, Measure.Measure.IsNormalizable (right point).val)
    {leftPoint : domain.Carrier} {rightPoint : codomain.Carrier}
    (equal : left leftPoint = right rightPoint) :
    QuasiBorel.SFinite.normalize left leftReady leftPoint =
      QuasiBorel.SFinite.normalize right rightReady rightPoint := by
  have measures : (left leftPoint).val = (right rightPoint).val := by rw [equal]
  apply QuasiBorel.Probability.Law.ext
  apply Subtype.ext
  rw [QuasiBorel.SFinite.normalize_val, QuasiBorel.SFinite.normalize_val]
  exact Measure.Measure.normalize_congr measures (leftReady leftPoint) (rightReady rightPoint)

/-- The positive reading of a recursion's body, at the body's own scope. -/
@[reducible, trust_claim] noncomputable def Recur.bodyReading {context : Ctx} {grade : Grade}
    {ty : Ty} (body : Phrase (.thunk grade ty :: context) (.code grade ty)) :
    Denotation (Recur.Map context grade ty (.thunk grade ty :: context) ty) :=
  Recur.child (Recur.Scope.root context grade ty) body (denote body)
    (recurRead body (Recur.Scope.root context grade ty))

namespace Recur

variable {context : Ctx} {grade : Grade} {ty : Ty} {current : Ctx}

/-- A code child's reading at a scope. -/
@[reducible, trust_claim] noncomputable def read (scope : Scope context grade ty current)
    {childGrade : Grade} {result : Ty} (phrase : Phrase current (.code childGrade result)) :
    Denotation (Map context grade ty current result) :=
  child scope phrase (denote phrase) (recurRead phrase scope)

/-- A child that never names the binder reads its own meaning. -/
@[trust_claim] theorem child_omitted (scope : Scope context grade ty current)
    {childGrade : Grade} {result : Ty} (phrase : Phrase current (.code childGrade result))
    (own : Denotation (QuasiBorel.Hom (environment current) (laws childGrade (space result))))
    (opened : Denotation (Map context grade ty current result))
    (omitted : scope.omits phrase = true) (reading : (child scope phrase own opened).Dom) :
    ∃ ownReading : own.Dom, (child scope phrase own opened).get reading = leaf (own.get ownReading) := by
  revert reading
  unfold child
  split
  · exact fun reading => ⟨reading, rfl⟩
  · contradiction

/-- A child that names the binder reads its open reading. -/
@[trust_claim] theorem child_opened (scope : Scope context grade ty current)
    {childGrade : Grade} {result : Ty} (phrase : Phrase current (.code childGrade result))
    (own : Denotation (QuasiBorel.Hom (environment current) (laws childGrade (space result))))
    (opened : Denotation (Map context grade ty current result))
    (named : scope.omits phrase = false) (reading : (child scope phrase own opened).Dom) :
    ∃ openReading : opened.Dom, (child scope phrase own opened).get reading = opened.get openReading := by
  revert reading
  unfold child
  split
  · simp_all
  · exact fun reading => ⟨reading, rfl⟩

@[trust_claim] theorem leaf_operator {childGrade : Grade} {result : Ty}
    (meaning : QuasiBorel.Hom (environment current) (laws childGrade (space result)))
    (family : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (point : (environment current).Carrier) :
    (leaf (context := context) (grade := grade) (ty := ty) meaning).operator family point =
      Laws.embed childGrade (space result) (meaning point) :=
  rfl

@[trust_claim] theorem call_operator (scope : Scope context grade ty current)
    (family : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (point : (environment current).Carrier) :
    (call scope).operator family point = family (scope.capture point) :=
  rfl

@[trust_claim] theorem bind_operator {first result : Ty}
    (source : Map context grade ty current first) (body : Map context grade ty (first :: current) result)
    (family : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (point : (environment current).Carrier) :
    (bind source body).operator family point =
      QuasiBorel.SFinite.bind (source.operator family point)
        (QuasiBorel.Space.curry
          (QuasiBorel.Hom.comp (body.operator family) (QuasiBorel.Space.swap _ _)) point) := by
  rw [bind, QuasiBorel.SFinite.PositiveMap.bindContext_operator]
  exact QuasiBorel.SFinite.bindContext_apply _ _ point

@[trust_claim] theorem cases_operator {left right result : Ty}
    (scrutinee : QuasiBorel.Hom (environment current) (space (.sum left right)))
    (first : Map context grade ty (left :: current) result)
    (second : Map context grade ty (right :: current) result)
    (family : QuasiBorel.SFinite.FamilyHom (Outer context grade ty) (space ty))
    (point : (environment current).Carrier) :
    (cases scrutinee first second).operator family point =
      match scrutinee point with
      | .inl value => first.operator family (value, point)
      | .inr value => second.operator family (value, point) := by
  change QuasiBorel.Space.copair (first.operator family) (second.operator family)
    (sumCases scrutinee (QuasiBorel.Space.inl _ _) (QuasiBorel.Space.inr _ _) point) = _
  rw [sumCases_apply]
  cases scrutinee point <;> rfl

/-- A force with an open reading forces the recursive binder. -/
@[trust_claim] theorem force_dom (scope : Scope context grade ty current)
    {callGrade : Grade} {callTy : Ty} {value : Phrase current (.val (.thunk callGrade callTy))}
    (reading : (force scope value).Dom) :
    ∃ boundVar, value = .var boundVar ∧
      (⟨_, boundVar⟩ : Σ other, Var current other) = ⟨_, scope.again⟩ := by
  cases value with
  | var boundVar => exact ⟨boundVar, rfl, reading⟩
  | _ => exact False.elim reading

end Recur

/-- Read as an s-finite law, a recursion's meaning is the least law of its
body's reading. -/
@[trust_claim] theorem interpret_recur_embed {context : Ctx} {grade : Grade} {ty : Ty}
    (body : Phrase (.thunk grade ty :: context) (.code grade ty))
    (interpretable : Interpretable (Phrase.recur body)) :
    QuasiBorel.Hom.comp (Laws.embed grade _) (interpret (.recur body) interpretable) =
      Recur.least ((Recur.bodyReading body).get (And.left interpretable))
        (And.left (And.right interpretable)) :=
  Recur.embed_law _ _ _

/-- A value or argument-tuple judgment: anything but code. -/
@[trust_claim] class NotCode (judgment : Judgment) : Prop where
  notCode : ∀ grade ty, judgment ≠ .code grade ty

@[trust_claim] instance NotCode.val (ty : Ty) : NotCode (.val ty) :=
  ⟨fun _ _ equal => nomatch equal⟩

@[trust_claim] instance NotCode.args (types : List Ty) : NotCode (.args types) :=
  ⟨fun _ _ equal => nomatch equal⟩

/-- A pure value or argument tuple is interpretable. Purity rejects `thunk`, so
such a phrase contains no code. -/
@[trust_claim] theorem Interpretable.of_pure {context : Ctx} {judgment : Judgment}
    {phrase : Phrase context judgment} [notCode : NotCode judgment] (pure : Pure phrase) :
    Interpretable phrase := by
  revert notCode pure
  induction phrase with
  | ret | realFn | prim | lift | bind | score | normalize | sumCases | superpose | mem | vmap
    | force | recur => intro notCode; exact (notCode.notCode _ _ rfl).elim
  | thunk => intro _ pure; nomatch pure
  | nullary op => intro _ _; trivial
  | unary op child induction => intro _ pure; exact induction pure
  | binary op left right leftIH rightIH =>
      intro _ pure
      exact And.intro (leftIH (Pure.left pure)) (rightIH (Pure.right pure))
  | _ =>
      intro _ pure
      simp_all [Pure, Phrase.admitted, Interpretable, denote, NotCode.val, NotCode.args]

/-- Interpret a pure value or argument tuple. -/
@[trust_claim] noncomputable def meaning {context : Ctx} {judgment : Judgment}
    (phrase : Phrase context judgment) (supported : Supported phrase) [NotCode judgment] :
    QuasiBorel.Hom (environment context) (judgmentSpace judgment) :=
  interpret phrase (Interpretable.of_pure supported)

/-- Function abstraction uses the actual extended de Bruijn environment. -/
@[simp, trust_claim] theorem meaning_lam {context : Ctx} {argument result : Ty}
    (body : (context, argument) ⊢ result) (supported : Supported (Val.lam body))
    (input : (environment context).Carrier) (value : (space argument).Carrier) :
    meaning (Val.lam body) supported input value =
      meaning body (Pure.right (Pure.right supported)) (value, input) := rfl

/-- Application is evaluation in the existing QBS exponential. -/
@[simp, trust_claim] theorem meaning_app {context : Ctx} {argument result : Ty}
    (function : context ⊢ argument → result) (value : context ⊢ argument)
    (supported : Supported (Val.app function value)) (input : (environment context).Carrier) :
    meaning (Val.app function value) supported input =
      meaning function (Pure.left supported) input (meaning value (Pure.right supported) input) :=
  rfl

end RePPL.Ch.HigherOrder

namespace RePPL.Ch.HigherOrder
open Problib

@[simp] theorem meaning_listFold {context : Ctx} {element result : Ty}
    (step : context ⊢ element → result → result)
    (initial : context ⊢ result) (values : context ⊢ List element)
    (supported : Supported (Val.listFold step initial values))
    (input : (environment context).Carrier) :
    meaning (.listFold step initial values) supported input =
      (meaning values (Pure.right (Pure.right supported)) input).foldr
        (fun head rest => meaning step (Pure.left supported) input head rest)
        (meaning initial (Pure.left (Pure.right supported)) input) := by
  exact QuasiBorel.Space.listFold_apply _ _ _ _

@[simp] theorem meaning_listView {context : Ctx} {element : Ty}
    (values : context ⊢ List element) (supported : Supported values)
    (input : (environment context).Carrier) :
    meaning (.listView values) supported input =
      (match meaning values supported input with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, tail)) := by
  change Sum.map _ _ (QuasiBorel.Space.listView _ (meaning values supported input)) = _
  cases meaning values supported input <;> rfl

@[simp, trust_claim] theorem interpret_listFold {context : Ctx} {element result : Ty}
    (step : context ⊢ element → result → result)
    (initial : context ⊢ result) (values : context ⊢ List element)
    (interpretable : Interpretable (Val.listFold step initial values))
    (input : (environment context).Carrier) :
    interpret (.listFold step initial values) interpretable input =
      (interpret values (And.right (And.right interpretable)) input).foldr
        (fun head rest => interpret step (And.left interpretable) input head rest)
        (interpret initial (And.left (And.right interpretable)) input) := by
  exact QuasiBorel.Space.listFold_apply _ _ _ _

@[simp, trust_claim] theorem interpret_listView {context : Ctx} {element : Ty}
    (values : context ⊢ List element) (interpretable : Interpretable (Val.listView values))
    (input : (environment context).Carrier) :
    interpret (.listView values) interpretable input =
      (match interpret values interpretable input with
      | [] => Sum.inl ()
      | head :: tail => Sum.inr (head, tail)) := by
  change Sum.map _ _ (QuasiBorel.Space.listView _ (interpret values interpretable input)) = _
  cases interpret values interpretable input <;> rfl

/-- Value sum elimination reads its pure children. -/
@[trust_claim] theorem meaning_valueSumCases {context : Ctx} {left right result : Ty}
    (scrutinee : Phrase context (.val (.sum left right)))
    (leftBody : Phrase (left :: context) (.val result))
    (rightBody : Phrase (right :: context) (.val result))
    (supported : Supported (Phrase.valueSumCases scrutinee leftBody rightBody)) :
    meaning (.valueSumCases scrutinee leftBody rightBody) supported =
      sumCases (meaning scrutinee (Pure.left supported))
        (meaning leftBody (Pure.left (Pure.right supported)))
        (meaning rightBody (Pure.right (Pure.right supported))) :=
  rfl

/-- Boolean selection reads its pure children. -/
@[trust_claim] theorem meaning_ite {context : Ctx} {result : Ty} (condition : Phrase context (.val .bool))
    (left right : Phrase context (.val result))
    (supported : Supported (Phrase.ite condition left right)) :
    meaning (.ite condition left right) supported =
      choose (meaning condition (Pure.left supported))
        (meaning left (Pure.left (Pure.right supported)))
        (meaning right (Pure.right (Pure.right supported))) :=
  rfl

end RePPL.Ch.HigherOrder
