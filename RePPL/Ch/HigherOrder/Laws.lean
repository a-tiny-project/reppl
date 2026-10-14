import RePPL.Ch.HigherOrder.Substitution
import Problib.QuasiBorel.SFinite.Probability.Monad
import Problib.QuasiBorel.SFinite.Probability.Normalize
import Problib.QuasiBorel.SFinite.Mass.Monad
import Problib.QuasiBorel.SFinite.Closed
import Problib.QuasiBorel.SFinite.Commutative
import Problib.QuasiBorel.SFinite.Scale
import Problib.Real.Extended.Multiplication
import Trust.Claim

set_option autoImplicit false

/-!
# Program equations

The equations of higher-order code, stated as equalities of `interpret` at
both sides. A law of either grade embeds injectively into s-finite laws, so
each equation is proved once, by the s-finite monad laws, and read back at its
grade. Grades that differ only by the `Grade.join` laws are related by
`Laws.transport`. Normalization's equations read normalized laws as
measures and close by Problib's normalization lemmas.
-/

namespace RePPL.Ch.HigherOrder

open Problib Problib.QuasiBorel

namespace Laws

variable {domain codomain : Space SFinite.realSource}

/-- Two morphisms into the laws of a grade agree when their s-finite readings
agree at every point. -/
@[trust_claim] theorem ext_embed (grade : Grade) {first second : Hom domain (laws grade codomain)}
    (equal : ∀ point, embed grade codomain (first point) = embed grade codomain (second point)) :
    first = second :=
  Hom.ext fun point => embed_injective grade codomain (equal point)

@[trust_claim] theorem embed_unit (grade : Grade) (point : domain.Carrier) :
    embed grade domain (unit grade domain point) = SFinite.pure domain point := by
  cases grade
  · exact SFinite.ofProbability_pure point
  · rfl

@[trust_claim] theorem embed_bind (grade : Grade) (law : (laws grade domain).Carrier)
    (kernel : Hom domain (laws grade codomain)) :
    embed grade codomain (bind grade law kernel) =
      SFinite.bind (embed grade domain law) (Hom.comp (embed grade codomain) kernel) := by
  cases grade
  · exact SFinite.ofProbability_bind law kernel
  · exact congrArg (SFinite.bind law) (Hom.ext fun _ => rfl)

@[trust_claim] theorem embed_widenLeft (left right : Grade) (space : Space SFinite.realSource)
    (law : (laws left space).Carrier) :
    embed (Grade.join left right) space (widenLeft left right space law) =
      embed left space law := by
  cases left <;> cases right <;> rfl

@[trust_claim] theorem embed_widenRight (left right : Grade) (space : Space SFinite.realSource)
    (law : (laws right space).Carrier) :
    embed (Grade.join left right) space (widenRight left right space law) =
      embed right space law := by
  cases left <;> cases right <;> rfl

/-- Read a morphism into the laws of one grade at an equal grade. -/
@[trust_claim] noncomputable def transport {grade other : Grade} (equal : grade = other)
    (morphism : Hom domain (laws grade codomain)) : Hom domain (laws other codomain) :=
  equal ▸ morphism

@[trust_claim] theorem embed_transport {grade other : Grade} (equal : grade = other)
    (morphism : Hom domain (laws grade codomain)) (point : domain.Carrier) :
    embed other codomain (transport equal morphism point) =
      embed grade codomain (morphism point) := by
  cases equal
  rfl

/-- Pushforward commutes with reading a law as an s-finite law. -/
@[trust_claim] theorem embed_map (grade : Grade)
    {domain codomain : QuasiBorel.Space QuasiBorel.SFinite.realSource}
    (function : QuasiBorel.Hom domain codomain) (law : (laws grade domain).Carrier) :
    Laws.embed grade codomain (Laws.map grade function law) =
      QuasiBorel.SFinite.map function (Laws.embed grade domain law) := by
  cases grade
  · exact QuasiBorel.SFinite.ofProbability_map function law
  · rfl

/-- A finite product of laws read as an s-finite law is the s-finite product of
its factors' readings. -/
@[trust_claim] theorem embed_finProduct (grade : Grade)
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource} (count : Nat)
    (family : Fin count → QuasiBorel.Hom parameter (laws grade domain))
    (point : parameter.Carrier) :
    Laws.embed grade (QuasiBorel.Space.pi fun _ : Fin count => domain)
        (Laws.finProduct grade count family point) =
      QuasiBorel.SFinite.sequence count
        (fun index => QuasiBorel.Hom.comp (Laws.embed grade domain) (family index)) point := by
  cases grade
  · exact QuasiBorel.Probability.ofProbability_sequence count family point
  · exact QuasiBorel.SFinite.sequence_congr_at count _ _ fun _ => rfl

/-- A shape product of laws read as an s-finite law is the s-finite shape product
of its factors' readings. -/
@[trust_claim] theorem embed_product (grade : Grade)
    {parameter domain : QuasiBorel.Space QuasiBorel.SFinite.realSource} :
    (shape : Shape) →
      (family : Shape.Index shape → QuasiBorel.Hom parameter (laws grade domain)) →
      (point : parameter.Carrier) →
      Laws.embed grade (QuasiBorel.Space.pi fun _ : Shape.Index shape => domain)
          (Laws.product grade shape family point) =
        Laws.product .sfin shape
          (fun index => QuasiBorel.Hom.comp (Laws.embed grade domain) (family index)) point
  | [], _, _ => embed_map grade _ _
  | extent :: rest, family, point =>
      (embed_map grade _ _).trans
        (congrArg (QuasiBorel.SFinite.map (Laws.reindex extent rest domain)).toFun
          ((embed_finProduct grade extent _ point).trans
            (QuasiBorel.SFinite.sequence_congr_at extent _ _ fun coordinate =>
              embed_product grade rest (fun index => family (coordinate, index)) point)))

@[trust_claim] theorem join_prob_right (grade : Grade) : Grade.join grade .prob = grade := by
  cases grade <;> rfl

@[trust_claim] theorem join_exchange (first second third : Grade) :
    Grade.join second (Grade.join first third) = Grade.join first (Grade.join second third) := by
  cases first <;> cases second <;> cases third <;> rfl

/-- Exchange the two newest binders. -/
@[trust_claim] def swap {context : Ctx} {first second : Ty} :
    Renaming (second :: first :: context) (first :: second :: context)
  | _, .head => .tail .head
  | _, .tail .head => .head
  | _, .tail (.tail boundVar) => .tail (.tail boundVar)

@[trust_claim] theorem swap_agreement {context : Ctx} {first second : Ty} (firstValue : (space first).Carrier)
    (secondValue : (space second).Carrier) (input : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (second :: first :: context) ty),
      lookup (swap boundVar) (firstValue, (secondValue, input)) =
        lookup boundVar (secondValue, (firstValue, input)) := by
  intro ty boundVar
  cases boundVar with
  | head => rfl
  | tail boundVar => cases boundVar <;> rfl

/-- Independent draws commute: a kernel that binds a fixed second law at every
point of the first is the kernel that binds the first at every point of the
second. -/
@[trust_claim] theorem bind_exchange {left right target : Space SFinite.realSource} (first : SFinite.Law left)
    (second : SFinite.Law right) (family : Hom (Space.product left right) (SFinite.object target))
    (inner : Hom left (SFinite.object target)) (outer : Hom right (SFinite.object target))
    (innerEqual : ∀ point, inner point = SFinite.bind second (Space.curry family point))
    (outerEqual : ∀ point,
      outer point =
        SFinite.bind first (Space.curry (Hom.comp family (Space.swap right left)) point)) :
    SFinite.bind first inner = SFinite.bind second outer := by
  have innerContext :
      inner = SFinite.bindContext (Hom.constant left (SFinite.object right) second) family :=
    Hom.ext fun point => (innerEqual point).trans
      (SFinite.bindContext_apply (Hom.constant left (SFinite.object right) second) family
        point).symm
  have outerContext : outer = SFinite.bindContext (Hom.constant right (SFinite.object left) first)
      (Hom.comp family (Space.swap right left)) :=
    Hom.ext fun point => (outerEqual point).trans
      (SFinite.bindContext_apply (Hom.constant right (SFinite.object left) first)
        (Hom.comp family (Space.swap right left)) point).symm
  rw [innerContext, outerContext]
  exact SFinite.bind_comm first second family

/-- Two scores in sequence are one score of the product weight. -/
@[trust_claim] theorem score_twice {target : Space SFinite.realSource} (first second : (space .nnreal).Carrier)
    (law : SFinite.Law target) :
    SFinite.bind (scoreValue first) (Hom.constant (space .unit) (SFinite.object target)
        (SFinite.bind (scoreValue second)
          (Hom.constant (space .unit) (SFinite.object target) law))) =
      SFinite.bind (scoreValue (Semantics.base.nnrealMul first second))
        (Hom.constant (space .unit) (SFinite.object target) law) := by
  rw [scoreValue_apply, scoreValue_apply, scoreValue_apply, SFinite.bind_map, SFinite.bind_map,
    SFinite.bind_map]
  have weight : Real.ENNReal.finite (Semantics.base.nnrealMul first second) =
      Real.ENNReal.mul (Real.ENNReal.finite first) (Real.ENNReal.finite second) :=
    (Real.ENNReal.finite_mul_finite first second).symm
  rw [weight, ← SFinite.score_sequence, SFinite.bind_assoc]
  exact congrArg (SFinite.bind _) (Hom.ext fun _ => rfl)

end Laws

/-- A return is the Dirac law of its value. -/
@[trust_claim] theorem interpret_ret_apply {context : Ctx} {result : Ty} (value : Phrase context (.val result))
    (interpretable : Interpretable (Phrase.ret value)) (input : (environment context).Carrier) :
    interpret (Phrase.ret value) interpretable input =
      Laws.unit .prob (space result) (interpret value interpretable input) :=
  rfl

/-- Sequencing at a point binds the widened source law against the widened body. -/
@[trust_claim] theorem interpret_bind_apply {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Phrase context (.code left first))
    (body : Phrase (first :: context) (.code right result))
    (interpretable : Interpretable (Phrase.bind source body))
    (input : (environment context).Carrier) :
    interpret (Phrase.bind source body) interpretable input =
      Laws.bind (Grade.join left right)
        (Laws.widenLeft left right (space first) (interpret source (And.left interpretable) input))
        (Hom.comp (Laws.widenRight left right (space result))
          (Hom.comp (interpret body (And.right interpretable))
            (Space.pair (Hom.identity (space first))
              (Hom.constant (space first) (environment context) input)))) :=
  Laws.sequence_apply left right _ _ input

/-- Sequencing read as s-finite laws binds the readings of both sides. -/
@[trust_claim] theorem interpret_bind_embed {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Phrase context (.code left first))
    (body : Phrase (first :: context) (.code right result))
    (interpretable : Interpretable (Phrase.bind source body))
    (input : (environment context).Carrier) :
    Laws.embed (Grade.join left right) (space result)
        (interpret (Phrase.bind source body) interpretable input) =
      SFinite.bind (Laws.embed left (space first) (interpret source (And.left interpretable) input))
        (Hom.comp (Laws.embed right (space result))
          (Hom.comp (interpret body (And.right interpretable))
            (Space.pair (Hom.identity (space first))
              (Hom.constant (space first) (environment context) input)))) := by
  rw [interpret_bind_apply, Laws.embed_bind, Laws.embed_widenLeft]
  exact congrArg (SFinite.bind _) (Hom.ext fun _ => Laws.embed_widenRight left right _ _)

/-- Extending a kernel after the Dirac unit applies the kernel. -/
@[trust_claim] theorem extend_unit_apply {domain middle codomain : Space SFinite.realSource}
    (kernel : Hom middle (SFinite.object codomain)) (map : Hom domain middle) (point : domain.Carrier) :
    Hom.comp (SFinite.extend kernel) (Hom.comp (SFinite.unit middle) map) point = kernel (map point) :=
  SFinite.pure_bind _ _

/-- Extending a kernel after a return applies the kernel to the returned value. -/
@[trust_claim] theorem extend_ret_apply {context : Ctx} {first result : Ty} {codomain : Space SFinite.realSource}
    (value : Phrase (first :: context) (.val result)) (interpretable : Interpretable (Phrase.ret value))
    (input : (environment context).Carrier) (kernel : Hom (space result) (SFinite.object codomain))
    (point : (space first).Carrier) :
    Hom.comp (SFinite.extend kernel) (Hom.comp (Laws.embed .prob (space result))
        (Hom.comp (interpret (Phrase.ret value) interpretable)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input)))) point =
      kernel (interpret value interpretable (point, input)) := by
  show SFinite.bind (Laws.embed .prob (space result)
    (interpret (Phrase.ret value) interpretable (point, input))) kernel = _
  rw [interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]

/-- Substituting a value for the newest variable agrees with extending the
environment by the value's meaning. -/
@[trust_claim] theorem single_agreement {context : Ctx} {bound : Ty} (value : Phrase context (.val bound))
    (interpretable : Interpretable value) (input : (environment context).Carrier) :
    ∀ {ty : Ty} (boundVar : Var (bound :: context) ty),
      interpret (RePPL.Ch.Substitution.single value boundVar)
          (SubstitutionInterpretable.single interpretable boundVar) input =
        lookup boundVar (interpret value interpretable input, input) := by
  intro ty boundVar
  cases boundVar <;> rfl

/-- Forcing a thunk runs its code. -/
@[trust_claim] theorem interpret_force_thunk {context : Ctx} {grade : Grade} {result : Ty}
    (body : Phrase context (.code grade result))
    (interpretable : Interpretable (Phrase.force (Phrase.thunk body))) :
    interpret (Phrase.force (Phrase.thunk body)) interpretable = interpret body interpretable :=
  rfl

/-- Suspending a forced thunk returns the thunk. -/
@[trust_claim] theorem interpret_thunk_force {context : Ctx} {grade : Grade} {result : Ty}
    (value : Phrase context (.val (.thunk grade result)))
    (interpretable : Interpretable (Phrase.thunk (Phrase.force value))) :
    interpret (Phrase.thunk (Phrase.force value)) interpretable = interpret value interpretable :=
  rfl

/-- Binding a return substitutes its value. -/
@[trust_claim] theorem interpret_bind_ret {context : Ctx} {bound result : Ty} {grade : Grade}
    (value : Phrase context (.val bound)) (body : Phrase (bound :: context) (.code grade result))
    (interpretable : Interpretable (Phrase.bind (Phrase.ret value) body)) :
    interpret (Phrase.bind (Phrase.ret value) body) interpretable =
      interpret (body.instantiate value)
        (Interpretable.subst (phrase := body) (And.right interpretable) _
          (SubstitutionInterpretable.single (And.left interpretable))) := by
  refine Laws.ext_embed (Grade.join .prob grade) fun input => ?_
  rw [interpret_bind_embed, interpret_ret_apply, Laws.embed_unit, SFinite.pure_bind]
  exact congrArg (Laws.embed grade (space result)).toFun
    (interpret_subst_at body (And.right interpretable) _
      (SubstitutionInterpretable.single (And.left interpretable)) _ input _
      (single_agreement value (And.left interpretable) input)).symm

/-- Returning the bound variable leaves the source unchanged. -/
@[trust_claim] theorem interpret_bind_return {context : Ctx} {result : Ty} {grade : Grade}
    (source : Phrase context (.code grade result))
    (interpretable : Interpretable
      (Phrase.bind source (Phrase.ret (Phrase.var (Var.head : Var (result :: context) result))))) :
    interpret (Phrase.bind source (Phrase.ret (Phrase.var Var.head))) interpretable =
      Laws.transport (Laws.join_prob_right grade).symm
        (interpret source (And.left interpretable)) := by
  refine Laws.ext_embed (Grade.join grade .prob) fun input => ?_
  rw [interpret_bind_embed, Laws.embed_transport]
  refine (congrArg (SFinite.bind _) (Hom.ext fun value => ?_)).trans (SFinite.bind_unit _)
  exact Laws.embed_unit .prob value

/-- Sequencing is associative. The outer body reads the inner result beneath
the inner binder, so it is weakened past it. -/
@[trust_claim] theorem interpret_bind_assoc {context : Ctx} {first second result : Ty}
    {left middle right : Grade} (source : Phrase context (.code left first))
    (body : Phrase (first :: context) (.code middle second))
    (rest : Phrase (second :: context) (.code right result))
    (interpretable : Interpretable (Phrase.bind (Phrase.bind source body) rest)) :
    interpret (Phrase.bind (Phrase.bind source body) rest) interpretable =
      Laws.transport (Grade.join_assoc left middle right).symm
        (interpret
          (Phrase.bind source
            (Phrase.bind body (rest.rename (Renaming.lift (Renaming.weaken first)))))
          (And.intro (And.left (And.left interpretable))
            (And.intro (And.right (And.left interpretable))
              (Interpretable.rename (phrase := rest) (And.right interpretable) _)))) := by
  refine Laws.ext_embed _ fun input => ?_
  rw [Laws.embed_transport]
  refine Eq.trans ?_ (interpret_bind_embed source _ _ input).symm
  rw [interpret_bind_embed, interpret_bind_embed, SFinite.bind_assoc]
  refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
  refine Eq.trans ?_ (interpret_bind_embed body
    (rest.rename (Renaming.lift (Renaming.weaken first))) _ (value, input)).symm
  exact congrArg (SFinite.bind _) (Hom.ext fun other =>
    congrArg (Laws.embed right (space result)).toFun
      (interpret_rename_at rest (And.right interpretable) (Renaming.lift (Renaming.weaken first)) _
        (other, (value, input)) (other, input)
        (renamed_agreement (Renaming.weaken first) (value, input) input (fun _ => rfl) other)).symm)

/-- Sum elimination of a left injection substitutes its payload. -/
@[trust_claim] theorem interpret_sumCases_inl {context : Ctx} {left right result : Ty} {grade : Grade}
    (value : Phrase context (.val left)) (leftBody : Phrase (left :: context) (.code grade result))
    (rightBody : Phrase (right :: context) (.code grade result))
    (interpretable : Interpretable (Phrase.sumCases (Phrase.inl value) leftBody rightBody)) :
    interpret (Phrase.sumCases (Phrase.inl value) leftBody rightBody) interpretable =
      interpret (leftBody.instantiate value)
        (Interpretable.subst (phrase := leftBody) (And.left (And.right interpretable)) _
          (SubstitutionInterpretable.single (value := value) (And.left interpretable))) :=
  Hom.ext fun input =>
    (interpret_subst_at leftBody (And.left (And.right interpretable)) _
      (SubstitutionInterpretable.single (value := value) (And.left interpretable)) _ input _
      (single_agreement value (And.left interpretable) input)).symm

/-- Sum elimination of a right injection substitutes its payload. -/
@[trust_claim] theorem interpret_sumCases_inr {context : Ctx} {left right result : Ty} {grade : Grade}
    (value : Phrase context (.val right)) (leftBody : Phrase (left :: context) (.code grade result))
    (rightBody : Phrase (right :: context) (.code grade result))
    (interpretable : Interpretable (Phrase.sumCases (Phrase.inr value) leftBody rightBody)) :
    interpret (Phrase.sumCases (Phrase.inr value) leftBody rightBody) interpretable =
      interpret (rightBody.instantiate value)
        (Interpretable.subst (phrase := rightBody) (And.right (And.right interpretable)) _
          (SubstitutionInterpretable.single (value := value) (And.left interpretable))) :=
  Hom.ext fun input =>
    (interpret_subst_at rightBody (And.right (And.right interpretable)) _
      (SubstitutionInterpretable.single (value := value) (And.left interpretable)) _ input _
      (single_agreement value (And.left interpretable) input)).symm

/-- Lifting a return is the s-finite Dirac law of its value. -/
@[trust_claim] theorem interpret_lift_ret {context : Ctx} {result : Ty} (value : Phrase context (.val result))
    (interpretable : Interpretable (Phrase.lift (Phrase.ret value))) :
    interpret (Phrase.lift (Phrase.ret value)) interpretable =
      Hom.comp (SFinite.unit (space result)) (interpret value interpretable) :=
  Hom.ext fun _ => SFinite.ofProbability_pure _

/-- A lifted return is concentrated on every predicate that holds at its value. -/
@[trust_claim] theorem concentrated_lift_ret {context : Ctx} {result : Ty}
    (value : Phrase context (.val result))
    (interpretable : Interpretable (Phrase.lift (Phrase.ret value)))
    (input : (environment context).Carrier) {holds : (space result).Carrier → Prop}
    (here : holds (interpret value interpretable input)) :
    SFinite.Concentrated (interpret (Phrase.lift (Phrase.ret value)) interpretable input) holds := by
  rw [interpret_lift_ret]
  exact SFinite.concentrated_pure _ here

/-- A sequence is concentrated on a predicate when its body is, at every value
of its source. -/
@[trust_claim] theorem concentrated_bind_embed {context : Ctx} {first result : Ty} {left right : Grade}
    (source : Phrase context (.code left first))
    (body : Phrase (first :: context) (.code right result))
    (interpretable : Interpretable (Phrase.bind source body))
    (input : (environment context).Carrier) {holds : (space result).Carrier → Prop}
    (each : ∀ point, SFinite.Concentrated
      (Laws.embed right (space result) (interpret body (And.right interpretable) (point, input)))
      holds) :
    SFinite.Concentrated (Laws.embed (Grade.join left right) (space result)
      (interpret (Phrase.bind source body) interpretable input)) holds := by
  rw [interpret_bind_embed]
  refine SFinite.concentrated_bind _ _ fun point => ?_
  exact each point

/-- A lifted sequence is concentrated on a predicate when its body is, wherever
its source is concentrated. -/
theorem concentrated_lift_bind {context : Ctx} {first result : Ty}
    (source : Phrase context (.code .prob first))
    (body : Phrase (first :: context) (.code .prob result))
    (interpretable : Interpretable (Phrase.lift (Phrase.bind source body)))
    (input : (environment context).Carrier) {good : (space first).Carrier → Prop}
    {holds : (space result).Carrier → Prop}
    (drawn : SFinite.Concentrated
      (Laws.embed .prob (space first) (interpret source (And.left interpretable) input)) good)
    (each : ∀ point, good point → SFinite.Concentrated (Laws.embed .prob (space result)
      (interpret body (And.right interpretable) (point, input))) holds) :
    SFinite.Concentrated (interpret (Phrase.lift (Phrase.bind source body)) interpretable input)
      holds := by
  have read := interpret_bind_embed (left := .prob) (right := .prob) source body interpretable
    input
  intro _ first second agree
  refine (congrArg (SFinite.bind · first) read).trans
    (.trans ?_ (congrArg (SFinite.bind · second) read).symm)
  refine SFinite.concentrated_bind_on _ _ ?_ first second agree
  intro _ first second agree
  exact drawn first second fun point here => agree point (each point here)

/-- Lifting distributes over sequencing. -/
@[trust_claim] theorem interpret_lift_bind {context : Ctx} {first result : Ty}
    (source : Phrase context (.code .prob first))
    (body : Phrase (first :: context) (.code .prob result))
    (interpretable : Interpretable (Phrase.lift (Phrase.bind source body))) :
    interpret (Phrase.lift (Phrase.bind source body)) interpretable =
      interpret (Phrase.bind (Phrase.lift source) (Phrase.lift body)) interpretable :=
  Laws.ext_embed .sfin fun input =>
    (interpret_bind_embed source body interpretable input).trans
      (interpret_bind_embed (Phrase.lift source) (Phrase.lift body) interpretable input).symm

/-- Independent computations exchange. The second computation reads neither
result, so it is weakened past the first, and the continuation reads its two
results swapped. -/
@[trust_claim] theorem interpret_bind_exchange {context : Ctx} {first second result : Ty}
    {left middle right : Grade} (source : Phrase context (.code left first))
    (other : Phrase context (.code middle second))
    (rest : Phrase (second :: first :: context) (.code right result))
    (sourceInterpretable : Interpretable source) (otherInterpretable : Interpretable other)
    (restInterpretable : Interpretable rest) :
    interpret (Phrase.bind source (Phrase.bind (other.weaken first) rest))
        (And.intro sourceInterpretable
          (And.intro (Interpretable.rename (phrase := other) otherInterpretable _)
            restInterpretable)) =
      Laws.transport (Laws.join_exchange left middle right)
        (interpret (Phrase.bind other (Phrase.bind (source.weaken second) (rest.rename Laws.swap)))
          (And.intro otherInterpretable
            (And.intro (Interpretable.rename (phrase := source) sourceInterpretable _)
              (Interpretable.rename (phrase := rest) restInterpretable _)))) := by
  refine Laws.ext_embed _ fun input => ?_
  refine (interpret_bind_embed source _ _ input).trans (Eq.trans ?_
    ((Laws.embed_transport _ _ input).trans (interpret_bind_embed other _ _ input)).symm)
  refine Laws.bind_exchange _ _
    (Hom.comp (Laws.embed right (space result))
      (Hom.comp (interpret rest restInterpretable)
        (Space.pair (Space.second _ _)
          (Space.pair (Space.first _ _) (Hom.constant _ (environment context) input)))))
    _ _ (fun value => ?_) (fun draw => ?_)
  · refine (interpret_bind_embed (other.weaken first) rest _ (value, input)).trans ?_
    exact congr (congrArg SFinite.bind (congrArg (Laws.embed middle (space second)).toFun
      (interpret_rename_at other otherInterpretable (Renaming.weaken first) _ (value, input) input
        (fun _ => rfl)))) (Hom.ext fun _ => rfl)
  · refine (interpret_bind_embed (source.weaken second) (rest.rename Laws.swap) _
      (draw, input)).trans ?_
    exact congr (congrArg SFinite.bind (congrArg (Laws.embed left (space first)).toFun
      (interpret_rename_at source sourceInterpretable (Renaming.weaken second) _ (draw, input) input
        (fun _ => rfl))))
      (Hom.ext fun value => congrArg (Laws.embed right (space result)).toFun
        (interpret_rename_at rest restInterpretable Laws.swap _ (value, (draw, input))
          (draw, (value, input)) (Laws.swap_agreement value draw input)))

/-- Two scores in sequence are one score of the product weight. -/
@[trust_claim] theorem interpret_score_score {context : Ctx} {result : Ty} {grade : Grade}
    (first second : Phrase context (.val .nnreal)) (rest : Phrase context (.code grade result))
    (firstInterpretable : Interpretable first) (secondInterpretable : Interpretable second)
    (restInterpretable : Interpretable rest) :
    interpret (Phrase.bind (Phrase.score first)
        (Phrase.bind (Phrase.score (second.weaken .unit)) ((rest.weaken .unit).weaken .unit)))
        (And.intro firstInterpretable
          (And.intro (Interpretable.rename (phrase := second) secondInterpretable _)
            (Interpretable.rename (phrase := rest.weaken .unit)
              (Interpretable.rename (phrase := rest) restInterpretable _) _))) =
      interpret (Phrase.bind (Phrase.score (Phrase.nnrealMul first second)) (rest.weaken .unit))
        (And.intro (And.intro firstInterpretable secondInterpretable)
          (Interpretable.rename (phrase := rest) restInterpretable _)) := by
  refine Laws.ext_embed .sfin fun input => ?_
  refine (interpret_bind_embed (Phrase.score first) _ _ input).trans (Eq.trans ?_
    (interpret_bind_embed (Phrase.score (Phrase.nnrealMul first second)) _ _ input).symm)
  refine Eq.trans (congrArg (SFinite.bind _) (Hom.ext fun unitValue => ?_))
    (Eq.trans (Laws.score_twice (interpret first firstInterpretable input)
      (interpret second secondInterpretable input)
      (Laws.embed grade (space result) (interpret rest restInterpretable input)))
      (congrArg (SFinite.bind _) (Hom.ext fun unitValue => ?_)))
  · refine (interpret_bind_embed (Phrase.score (second.weaken .unit))
      ((rest.weaken .unit).weaken .unit)
      (And.intro (Interpretable.rename (phrase := second) secondInterpretable _)
        (Interpretable.rename (phrase := rest.weaken .unit)
          (Interpretable.rename (phrase := rest) restInterpretable _) _))
      (unitValue, input)).trans ?_
    exact congr (congrArg SFinite.bind (congrArg scoreValue.toFun
      (interpret_rename_at second secondInterpretable (Renaming.weaken .unit) _ (unitValue, input)
        input (fun _ => rfl))))
      (Hom.ext fun other => congrArg (Laws.embed grade (space result)).toFun
        ((interpret_rename_at (rest.weaken .unit)
          (Interpretable.rename (phrase := rest) restInterpretable _) (Renaming.weaken .unit) _
          (other, (unitValue, input)) (unitValue, input) (fun _ => rfl)).trans
          (interpret_rename_at rest restInterpretable (Renaming.weaken .unit) _ (unitValue, input)
            input (fun _ => rfl))))
  · exact (congrArg (Laws.embed grade (space result)).toFun
      (interpret_rename_at rest restInterpretable (Renaming.weaken .unit) _ (unitValue, input) input
        (fun _ => rfl))).symm

/-! ### Normalization

`normalize` code means its body's law divided by the body's mass, wherever
that mass is finite and nonzero. Three equations follow: the normalized law of
a ready body, invariance under a nonzero score the rest ignores, and that a
probability law normalizes to itself. -/

/-- Normalizing a ready body divides the body's law by its mass at every
environment. -/
@[trust_claim] theorem interpret_normalize_val {context : Ctx} {result : Ty}
    (body : Phrase context (.code .sfin result))
    (interpretable : Interpretable (Phrase.normalize body))
    (input : (environment context).Carrier) :
    (interpret (Phrase.normalize body) interpretable input).val.val =
      Measure.Measure.normalize (interpret body interpretable.1 input).val
        (interpretable.2 interpretable.1 input) :=
  SFinite.normalize_val _ _ input

/-- Lifted probability code is ready at every environment: its mass is one. -/
@[trust_claim] theorem lift_ready {context : Ctx} {result : Ty} (body : Phrase context (.code .prob result))
    (interpretable : Interpretable (Phrase.lift body)) (input : (environment context).Carrier) :
    Measure.Measure.IsNormalizable (interpret (Phrase.lift body) interpretable input).val :=
  (SFinite.ofProbability_probability (interpret body interpretable input)).to_normalizable

@[trust_claim] theorem Interpretable.normalize_lift {context : Ctx} {result : Ty}
    {body : Phrase context (.code .prob result)} (interpretable : Interpretable body) :
    Interpretable (Phrase.normalize (Phrase.lift body)) :=
  Interpretable.normalize (body := Phrase.lift body) interpretable (lift_ready body interpretable)

/-- A probability law normalizes to itself. -/
@[trust_claim] theorem interpret_normalize_lift {context : Ctx} {result : Ty}
    (body : Phrase context (.code .prob result))
    (interpretable : Interpretable (Phrase.normalize (Phrase.lift body))) :
    interpret (Phrase.normalize (Phrase.lift body)) interpretable =
      interpret body interpretable.1 :=
  SFinite.normalize_ofProbability (interpret body interpretable.1)
    (interpretable.2 interpretable.1)

/-- A score followed by code that ignores it scales that code's law by the
weight. -/
@[trust_claim] theorem interpret_score_weaken_val {context : Ctx} {result : Ty}
    (weight : Phrase context (.val .nnreal)) (body : Phrase context (.code .sfin result))
    (interpretable : Interpretable (Phrase.bind (Phrase.score weight) (body.weaken .unit)))
    (bodyInterpretable : Interpretable body) (input : (environment context).Carrier) :
    (interpret (Phrase.bind (Phrase.score weight) (body.weaken .unit)) interpretable input).val =
      Measure.Measure.smul (Real.ENNReal.finite (interpret weight interpretable.1 input))
        (interpret body bodyInterpretable input).val := by
  have kernel : Hom.comp (Laws.embed .sfin (space result))
      (Hom.comp (interpret (body.weaken .unit) interpretable.2)
        (Space.pair (Hom.identity (space .unit))
          (Hom.constant (space .unit) (environment context) input))) =
      Hom.constant _ _ (interpret body bodyInterpretable input) :=
    Hom.ext fun unitValue => interpret_rename_at body bodyInterpretable (Renaming.weaken .unit)
      interpretable.2 (unitValue, input) input (fun _ => rfl)
  have mass : SFinite.mass (space .unit)
      (Laws.embed .sfin (space .unit) (interpret (Phrase.score weight) interpretable.1 input)) =
      Real.ENNReal.finite (interpret weight interpretable.1 input) := by
    change SFinite.mass _ (scoreValue (interpret weight interpretable.1 input)) = _
    rw [scoreValue_apply, SFinite.mass_map, SFinite.mass_score]
  have law := (interpret_bind_embed (Phrase.score weight) (body.weaken .unit) interpretable
    input).trans ((congrArg (SFinite.bind _) kernel).trans (SFinite.bind_const _ _))
  rw [mass] at law
  exact (congrArg (fun law => law.val) law).trans (SFinite.scale_val _ _)

/-- A nonzero score before a ready body keeps it ready. -/
@[trust_claim] theorem Interpretable.normalize_score {context : Ctx} {result : Ty}
    {weight : Phrase context (.val .nnreal)} {body : Phrase context (.code .sfin result)}
    (weightInterpretable : Interpretable weight)
    (interpretable : Interpretable (Phrase.normalize body))
    (nonzero : ∀ input, interpret weight weightInterpretable input ≠ Real.NNReal.zero) :
    Interpretable (Phrase.normalize (Phrase.bind (Phrase.score weight) (body.weaken .unit))) := by
  have scored : Interpretable (Phrase.bind (Phrase.score weight) (body.weaken .unit)) :=
    ⟨weightInterpretable, Interpretable.rename (phrase := body) interpretable.1 _⟩
  refine Interpretable.normalize scored fun input => ?_
  rw [interpret_score_weaken_val weight body scored interpretable.1 input]
  exact (interpretable.2 interpretable.1 input).smul True.intro
    (fun vanished => nonzero input (Real.ENNReal.finite_injective vanished))

/-- Normalization forgets a score the rest ignores: scaling a law by a weight
leaves its normalized law unchanged. -/
@[trust_claim] theorem interpret_normalize_score {context : Ctx} {result : Ty}
    (weight : Phrase context (.val .nnreal)) (body : Phrase context (.code .sfin result))
    (scaled : Interpretable
      (Phrase.normalize (Phrase.bind (Phrase.score weight) (body.weaken .unit))))
    (interpretable : Interpretable (Phrase.normalize body)) :
    interpret (Phrase.normalize (Phrase.bind (Phrase.score weight) (body.weaken .unit))) scaled =
      interpret (Phrase.normalize body) interpretable := by
  refine Hom.ext fun input => ?_
  apply Probability.Law.ext
  apply Subtype.ext
  have equal := interpret_score_weaken_val weight body scaled.1 interpretable.1 input
  have scaledReady := equal ▸ scaled.2 scaled.1 input
  exact (interpret_normalize_val _ scaled input).trans
    ((Measure.Measure.normalize_congr equal _ scaledReady).trans
      ((Measure.Measure.normalize_smul _ (interpretable.2 interpretable.1 input) _
        scaledReady).trans (interpret_normalize_val _ interpretable input).symm))

/-- Finite lookup supports arbitrary table entries. -/
@[trust_claim] theorem Interpretable.finiteRead : {Γ : Ctx} → {key τ : Ty} →
    (finite : FiniteKey key) → (table : Val Γ (finite.table τ)) → (argument : Val Γ key) →
    Interpretable table → Interpretable argument → Interpretable (finite.read table argument)
  | _, _, _, .unit, _, _, tableReady, _ => tableReady
  | _, _, _, .bool, _, _, tableReady, keyReady => ⟨keyReady, tableReady, tableReady⟩
  | _, _, _, .index _, _, _, tableReady, keyReady => ⟨tableReady, keyReady⟩
  | _, _, _, .product left right, table, argument, tableReady, keyReady =>
      Interpretable.finiteRead right _ _
        (Interpretable.finiteRead left table (.fst argument) tableReady keyReady) keyReady
  | _, _, _, .sum left right, table, _, tableReady, keyReady =>
      ⟨keyReady,
        Interpretable.finiteRead left _ _
          (Interpretable.rename (phrase := Val.fst table) tableReady _) trivial,
        Interpretable.finiteRead right _ _
          (Interpretable.rename (phrase := Val.snd table) tableReady _) trivial⟩

/-- The source lookup reads the entry of the semantic table. -/
@[trust_claim] theorem interpret_finiteRead : {Γ : Ctx} → {key τ : Ty} →
    (finite : FiniteKey key) → (table : Val Γ (finite.table τ)) → (argument : Val Γ key) →
    (tableReady : Interpretable table) → (keyReady : Interpretable argument) →
    (input : (environment Γ).Carrier) →
    interpret (finite.read table argument) (Interpretable.finiteRead finite table argument tableReady keyReady)
        input = finiteLookup (τ := τ) finite (interpret table tableReady input) (interpret argument keyReady input)
  | _, _, _, .unit, _, _, _, _, _ => rfl
  | _, _, _, .bool, table, argument, tableReady, keyReady, input => by
      change (match interpret argument keyReady input with
        | true => (interpret table tableReady input).2
        | false => (interpret table tableReady input).1) = _
      cases interpret argument keyReady input <;> rfl
  | _, _, _, .index _, _, _, _, _, _ => rfl
  | _, _, _, .product left right, table, argument, tableReady, keyReady, input => by
      dsimp only [FiniteKey.read]
      erw [interpret_finiteRead right _ _
        (Interpretable.finiteRead left table (.fst argument) tableReady keyReady) keyReady input,
        interpret_finiteRead left table (.fst argument) tableReady keyReady input]
      rfl
  | Γ, _, τ, @FiniteKey.sum α β left right, table, argument, tableReady, keyReady, input => by
      change sumCases (interpret argument keyReady) _ _ input = _
      rw [sumCases_apply]
      cases found : interpret argument keyReady input with
      | inl point =>
          dsimp only
          erw [interpret_finiteRead (Γ := α :: Γ) left ((Val.fst table).weaken α) (.var .head)
            (Interpretable.rename (phrase := Val.fst table) tableReady (Renaming.weaken α)) trivial (point, input)]
          exact congrArg (fun entry => finiteLookup (τ := τ) left entry point)
            (interpret_rename_at (Val.fst table) tableReady (Renaming.weaken α) _ (point, input) input (fun _ => rfl))
      | inr point =>
          dsimp only
          erw [interpret_finiteRead (Γ := β :: Γ) right ((Val.snd table).weaken β) (.var .head)
            (Interpretable.rename (phrase := Val.snd table) tableReady (Renaming.weaken β)) trivial (point, input)]
          exact congrArg (fun entry => finiteLookup (τ := τ) right entry point)
            (interpret_rename_at (Val.snd table) tableReady (Renaming.weaken β) _ (point, input) input (fun _ => rfl))

/-- Every structural finite draw is interpretable if its body is. -/
@[trust_claim] theorem Interpretable.finiteDraws : {Γ : Ctx} → {key τ : Ty} →
    (finite : FiniteKey key) → {body : Code (key :: Γ) .prob τ} →
    Interpretable body → Interpretable (finite.draws body)
  | Γ, _, _, .unit, _, ready =>
      Interpretable.subst ready _ (SubstitutionInterpretable.single (context := Γ) (value := .unit) trivial)
  | Γ, _, _, .bool, body, ready =>
      ⟨Interpretable.subst ready _ (SubstitutionInterpretable.single (context := Γ) (value := .bool false) trivial),
        Interpretable.rename (phrase := body.instantiate (.bool true))
          (Interpretable.subst ready _ (SubstitutionInterpretable.single (context := Γ) (value := .bool true) trivial)) _, trivial, trivial⟩
  | _, _, _, .index _, _, ready => ⟨trivial, ready⟩
  | _, _, _, .product left right, body, ready =>
      Interpretable.finiteDraws left (Interpretable.finiteDraws right
        (Interpretable.subst ready FiniteKey.uncurry (by intro ty boundVar; cases boundVar <;> trivial)))
  | _, _, _, .sum left right, _, ready =>
      ⟨Interpretable.finiteDraws left (Interpretable.subst ready _
          (by intro ty boundVar; cases boundVar <;> trivial)),
        Interpretable.rename (Interpretable.finiteDraws right (Interpretable.subst ready _
          (by intro ty boundVar; cases boundVar <;> trivial))) _, trivial, trivial⟩

private theorem interpret_pairDraws {Γ : Ctx} {α β : Ty}
    (first : Code Γ .prob α) (second : Code Γ .prob β)
    (firstReady : Interpretable first) (secondReady : Interpretable second) :
    interpret (.bind first (.bind (second.weaken α)
      (.ret (.pair (.var (.tail .head)) (.var .head)))))
      ⟨firstReady, Interpretable.rename secondReady _, trivial, trivial⟩ =
        Probability.pair (interpret first firstReady) (interpret second secondReady) := by
  apply Laws.ext_embed .prob
  intro input
  erw [interpret_bind_embed (left := .prob) (right := .prob)]
  change _ = SFinite.ofProbability (Probability.product (space α) (space β)
    (interpret first firstReady input, interpret second secondReady input))
  rw [Probability.ofProbability_product, SFinite.product_apply]
  apply congrArg (SFinite.bind _)
  apply Hom.ext
  intro value
  refine (interpret_bind_embed (context := α :: Γ) (left := .prob) (right := .prob)
    (second.weaken α) (.ret (.pair (.var (.tail .head)) (.var .head)))
    ⟨Interpretable.rename secondReady _, trivial, trivial⟩ (value, input)).trans ?_
  have same := interpret_rename_at second secondReady (Renaming.weaken α) (Interpretable.rename secondReady _)
    (value, input) input (fun _ => rfl)
  change SFinite.map (Space.pairLeft (space α) (space β) value)
    (SFinite.ofProbability (interpret (second.weaken α) (Interpretable.rename secondReady _) (value, input))) =
      SFinite.map (Space.pairLeft (space α) (space β) value)
        (SFinite.ofProbability (interpret second secondReady input))
  exact congrArg (fun law => SFinite.map (Space.pairLeft (space α) (space β) value)
    (SFinite.ofProbability law)) same

/-- Drawing the source table gives the independently constructed table law. -/
@[trust_claim] theorem interpret_finiteDraws : {Γ : Ctx} → {key τ : Ty} →
    (finite : FiniteKey key) → (body : Code (key :: Γ) .prob τ) →
    (ready : Interpretable body) →
    interpret (finite.draws body) (Interpretable.finiteDraws finite ready) =
      finiteDrawValue finite (interpret body ready)
  | Γ, _, _, .unit, body, ready => Hom.ext fun input =>
      interpret_subst_at body ready _ (SubstitutionInterpretable.single (context := Γ) (value := .unit) trivial) _ input
        ((), input) (fun boundVar => by cases boundVar <;> rfl)
  | Γ, _, _, .bool, body, ready => by
      have firstReady := Interpretable.subst ready _
        (SubstitutionInterpretable.single (context := Γ) (value := .bool false) trivial)
      have secondReady := Interpretable.subst ready _
        (SubstitutionInterpretable.single (context := Γ) (value := .bool true) trivial)
      dsimp only [FiniteKey.draws]
      erw [interpret_pairDraws _ _ firstReady secondReady]
      apply Hom.ext
      intro input
      change Probability.product _ _ (_, _) = Probability.product _ _ (_, _)
      congr 1
      apply Prod.ext
      · exact interpret_subst_at body ready (Substitution.single (.bool false))
          (SubstitutionInterpretable.single (context := Γ) (value := .bool false) trivial) _ input
          (false, input) (fun boundVar => by cases boundVar <;> rfl)
      · exact interpret_subst_at body ready (Substitution.single (.bool true))
          (SubstitutionInterpretable.single (context := Γ) (value := .bool true) trivial) _ input
          (true, input) (fun boundVar => by cases boundVar <;> rfl)
  | _, _, _, .index _, _, _ => rfl
  | Γ, _, _, @FiniteKey.product α β left right, body, ready => by
      have nestedReady := Interpretable.subst ready FiniteKey.uncurry
        (by intro ty boundVar; cases boundVar <;> trivial)
      dsimp only [FiniteKey.draws]
      erw [interpret_finiteDraws left _ (Interpretable.finiteDraws right nestedReady),
        interpret_finiteDraws right _ nestedReady]
      apply Hom.ext
      intro input
      apply finiteDrawValue_congr_at left
      intro first
      apply finiteDrawValue_congr_at right
      intro second
      exact interpret_subst_at (target := β :: α :: Γ) body ready FiniteKey.uncurry
        (by intro ty boundVar; cases boundVar <;> trivial) nestedReady (second, (first, input))
        ((first, second), input) (fun boundVar => by cases boundVar <;> rfl)
  | Γ, _, _, @FiniteKey.sum α β left right, body, ready => by
      have firstReady := Interpretable.subst ready (FiniteKey.inject (.inl (.var .head)))
        (by intro ty boundVar; cases boundVar <;> trivial)
      have secondReady := Interpretable.subst ready (FiniteKey.inject (.inr (.var .head)))
        (by intro ty boundVar; cases boundVar <;> trivial)
      dsimp only [FiniteKey.draws]
      erw [interpret_pairDraws _ _ (Interpretable.finiteDraws left firstReady)
        (Interpretable.finiteDraws right secondReady),
        interpret_finiteDraws left _ firstReady, interpret_finiteDraws right _ secondReady]
      apply Hom.ext
      intro input
      change Probability.product _ _ (_, _) = Probability.product _ _ (_, _)
      congr 1
      apply Prod.ext
      · apply finiteDrawValue_congr_at left
        intro point
        exact interpret_subst_at (target := α :: Γ) body ready _
          (by intro ty boundVar; cases boundVar <;> trivial) firstReady (point, input) (.inl point, input)
          (fun boundVar => by cases boundVar <;> rfl)
      · apply finiteDrawValue_congr_at right
        intro point
        exact interpret_subst_at (target := β :: Γ) body ready _
          (by intro ty boundVar; cases boundVar <;> trivial) secondReady (point, input) (.inr point, input)
          (fun boundVar => by cases boundVar <;> rfl)

@[trust_claim] theorem Interpretable.finiteMemo {Γ : Ctx} {key τ : Ty} (finite : FiniteKey key)
    {body : Code (key :: Γ) .prob τ} (ready : Interpretable body) :
    Interpretable (finite.memo body) :=
  ⟨Interpretable.finiteDraws finite ready,
    Interpretable.finiteRead (τ := τ) finite (.var (.tail .head)) (.var .head) trivial trivial⟩

/-- Primitive finite memo and its source desugaring draw the same law. -/
@[trust_claim] theorem interpret_mem_finite_memo {Γ : Ctx} {key τ : Ty} (finite : FiniteKey key)
    (body : Code (key :: Γ) .prob τ) (ready : Interpretable body) :
    interpret (Code.mem finite.key body) (Interpretable.mem_finite finite ready) =
      interpret (finite.memo body) (Interpretable.finiteMemo finite ready) := by
  rw [interpret_mem_finite finite body ready]
  dsimp only [FiniteKey.memo]
  apply Hom.ext
  intro input
  erw [interpret_bind_apply (left := .prob) (right := .prob), interpret_finiteDraws]
  change Probability.bind (finiteDrawValue finite (interpret body ready) input)
    (Hom.comp (Probability.unit _) (finiteLookup finite)) =
      Probability.bind (finiteDrawValue finite (interpret body ready) input) _
  apply congrArg (Probability.bind (finiteDrawValue finite (interpret body ready) input))
  apply Hom.ext
  intro table
  apply congrArg (Probability.pure _)
  apply Hom.ext
  intro point
  exact (interpret_finiteRead (Γ := key :: finite.table τ :: Γ) (τ := τ) finite
    (.var (.tail .head)) (.var .head) trivial trivial (point, (table, input))).symm

end RePPL.Ch.HigherOrder
