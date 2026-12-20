module

public import RePPL.Ch.Meaning.Safe.Rules
-- seal owner: proves the sealed meaning's laws from its body.
import all RePPL.Ch.Meaning.Safe.Core
import all RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim

/-!
# Equations of the global meaning

The program equations, stated on the global meaning: binding a return
substitutes its value (`bind_ret`), returning the bound variable leaves the
source (`bind_return`), lifted as well after an s-finite source
(`bind_lift_return`), sequencing is associative (`bind_assoc`), independent
computations exchange (`bind_exchange`), two scores are one score of the
product weight (`score_score`), a case on an injection substitutes its payload
(`sumCases_inl`, `sumCases_inr`), and lifting distributes over sequencing
(`lift_bind`). Forcing a thunk and suspending a force are the identity.

On a region, binding a source whose law is a point mass at every point reads
the continuation at that point, on a region the bind chose, at any types
(`bind_dirac_on`); binding a return is its instance (`bind_ret_on`).

Each equation takes its children's safety as its own arguments; the safety of
a rewritten side is built from them, with `Safe.bind` and the substitution
rules, so it never asks a premise its children do not.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Safe.Equations

open Probability Probability.QuasiBorel

variable {context : Syntax.Core.Ctx}

/-- A bind whose source and continuation are safe everywhere is safe
everywhere. -/
@[trust_claim] theorem _root_.RePPL.Ch.Meaning.Safe.bind {left right : Syntax.Type.Grade}
    {first result : Syntax.Type.Ty} {source : Syntax.Core.Phrase context (.code left first)}
    {body : Syntax.Core.Phrase (first :: context) (.code right result)}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ :=
  Meaning.bind_safe source body sourceSafe (safe_restrict body (fun _ _ => trivial) bodySafe)

/-- The images of substituting a value safe everywhere for the newest variable
are safe everywhere. -/
@[trust_claim] theorem single_images {bound : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val bound)) (valueSafe : Safe value Measure.Set.univ) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: context) ty),
      Safe (RePPL.Ch.Syntax.Binding.Substitution.single value boundVar) Measure.Set.univ
  | _, .head => valueSafe
  | _, .tail _ => trivial

/-- Substituting a value for the newest variable reads the environment
extended by the value's meaning. -/
@[trust_claim] theorem single_at {bound : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val bound)) (valueSafe : Safe value Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    ∀ {ty : Syntax.Type.Ty} (boundVar : Syntax.Core.Var (bound :: context) ty),
      Meaning.meaning (RePPL.Ch.Syntax.Binding.Substitution.single value boundVar)
          (single_images value valueSafe boundVar) input =
        Space.Types.lookup boundVar (Meaning.meaning value valueSafe input, input)
  | _, .head => rfl
  | _, .tail _ => rfl

/-- Forcing a thunk runs its code.

A thunk is a value holding a suspended computation. Both the forced thunk
and its body must be semantically safe at every input environment
(`Measure.Set.univ`). The equality is between their global mathematical
meanings, for either probability or s-finite code. -/
@[trust_claim] theorem force_thunk {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (body : Syntax.Core.Phrase context (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.force (Syntax.Core.Phrase.thunk body)) Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.force (Syntax.Core.Phrase.thunk body)) safe =
      Meaning.meaning body bodySafe :=
  (rfl)

/-- Suspending a forced thunk returns the thunk. -/
@[trust_claim] theorem thunk_force {grade : Syntax.Type.Grade} {result : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val (.thunk grade result)))
    (safe : Safe (Syntax.Core.Phrase.thunk (Syntax.Core.Phrase.force value)) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.thunk (Syntax.Core.Phrase.force value)) safe =
      Meaning.meaning value valueSafe :=
  (rfl)

/-- Binding a return substitutes its value.

`ret` assigns probability one to the value, and `bind` runs `body` with that
value as its newest variable. `instantiate` performs the corresponding
capture-avoiding substitution in the syntax. The value, body, and original
sequence must be safe at every environment. The result equates their global
meanings and constructs safety for the substituted body. -/
@[trust_claim] theorem bind_ret {bound result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val bound))
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) safe =
      Meaning.meaning (body.instantiate value)
        (Safe.subst body _ (single_images value valueSafe) bodySafe) := by
  refine Space.Laws.ext_embed (Syntax.Type.Grade.join .prob grade) fun input => ?_
  rw [Meaning.bind_embed_everywhere (Syntax.Core.Phrase.ret value) body safe valueSafe bodySafe
      input]
  change SFinite.bind (Space.Monad.Laws.embed .prob _ (Space.Monad.Laws.unit .prob _ (Meaning.meaning value valueSafe input))) _ = _
  rw [Space.Laws.embed_unit, SFinite.pure_bind]
  exact congrArg (Space.Monad.Laws.embed grade (Space.Types.space result)).toFun
    (Meaning.subst_at body bodySafe _ (single_images value valueSafe) _ input _
      (single_at value valueSafe input)).symm

/-- Returning the bound variable leaves the source unchanged.

The continuation returns exactly the source's sampled value, without changing
its weight. The source and sequence must be safe at every environment.
`Grade.join` combines their effect grades, and `transport` identifies the
resulting grade with the source's grade. After that identification, their
global mathematical meanings are equal. -/
@[trust_claim] theorem bind_return {result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.code grade result))
    (safe : Safe
      (Syntax.Core.Phrase.bind source
        (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var
          (Syntax.Core.Var.head : Syntax.Core.Var (result :: context) result))))
      Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) :
    Meaning.meaning
        (Syntax.Core.Phrase.bind source
          (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var Syntax.Core.Var.head)))
        safe =
      Space.Laws.transport (Space.Laws.join_prob_right grade).symm
        (Meaning.meaning source sourceSafe) := by
  refine Space.Laws.ext_embed (Syntax.Type.Grade.join grade .prob) fun input => ?_
  rw [Meaning.bind_embed_everywhere source _ safe sourceSafe trivial input,
    Space.Laws.embed_transport]
  refine (congrArg (SFinite.bind _) (Hom.ext fun value => ?_)).trans (SFinite.bind_unit _)
  exact Space.Laws.embed_unit .prob value

/-- Returning the bound variable, lifted, leaves an s-finite source
unchanged. -/
@[trust_claim] theorem bind_lift_return {result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code .sfin result))
    (safe : Safe
      (Syntax.Core.Phrase.bind source
        (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var
          (Syntax.Core.Var.head : Syntax.Core.Var (result :: context) result)))))
      Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) :
    Meaning.meaning
        (Syntax.Core.Phrase.bind source
          (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret (Syntax.Core.Phrase.var
            Syntax.Core.Var.head))))
        safe =
      Meaning.meaning source sourceSafe := by
  refine Space.Laws.ext_embed (Syntax.Type.Grade.join .sfin .sfin) fun input => ?_
  rw [Meaning.bind_embed_everywhere source _ safe sourceSafe trivial input]
  refine (congrArg (SFinite.bind _) (Hom.ext fun value => ?_)).trans (SFinite.bind_unit _)
  exact Space.Laws.embed_unit .prob value

/-- Sequencing is associative. The outer body reads the inner result beneath
the inner binder, so it is weakened past it.

The source, each continuation, and the left-associated sequence must be safe
at every environment. The renamed `rest` still reads the second result and
outer variables, ignoring the newly introduced first-result variable.
`Grade.join` combines probability and s-finite effects, and `transport` uses
associativity of that combination to compare the two global meanings. -/
@[trust_claim] theorem bind_assoc {first second result : Syntax.Type.Ty}
    {left middle right : Syntax.Type.Grade} (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code middle second))
    (rest : Syntax.Core.Phrase (second :: context) (.code right result))
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.bind source body) rest)
      Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.bind source body) rest) safe =
      Space.Laws.transport (Syntax.Type.Grade.join_assoc left middle right).symm
        (Meaning.meaning
          (Syntax.Core.Phrase.bind source
            (Syntax.Core.Phrase.bind body
              (rest.rename (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)))))
          (Safe.bind sourceSafe (Safe.bind bodySafe (Safe.rename rest _ restSafe)))) := by
  have renamedSafe :=
    Safe.rename rest (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)) restSafe
  refine Space.Laws.ext_embed _ fun input => ?_
  rw [Space.Laws.embed_transport]
  refine Eq.trans ?_
    (Meaning.bind_embed_everywhere source _ _ sourceSafe (Safe.bind bodySafe renamedSafe)
      input).symm
  rw [Meaning.bind_embed_everywhere (Syntax.Core.Phrase.bind source body) rest safe
      (Safe.bind sourceSafe bodySafe) restSafe input,
    Meaning.bind_embed_everywhere source body _ sourceSafe bodySafe input, SFinite.bind_assoc]
  refine congrArg (SFinite.bind _) (Hom.ext fun value => ?_)
  refine Eq.trans ?_
    (Meaning.bind_embed_everywhere body _ _ bodySafe renamedSafe (value, input)).symm
  exact congrArg (SFinite.bind _)
    (Hom.ext fun other =>
      congrArg (Space.Monad.Laws.embed right (Space.Types.space result)).toFun
        (Meaning.rename_at rest restSafe
          (Syntax.Binding.Renaming.lift (Syntax.Binding.Renaming.weaken first)) renamedSafe
          (other, (value, input)) (other, input)
          (Space.Renaming.renamed_agreement (Syntax.Binding.Renaming.weaken first) (value, input)
            input (fun _ => rfl) other)).symm)

/-- A case on a left injection substitutes its payload. -/
@[trust_claim] theorem sumCases_inl {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val left))
    (leftBody : Syntax.Core.Phrase (left :: context) (.code grade result))
    (rightBody : Syntax.Core.Phrase (right :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inl value) leftBody rightBody)
      Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (leftSafe : Safe leftBody Measure.Set.univ)
    (rightSafe : Safe rightBody Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inl value) leftBody rightBody)
        safe =
      Meaning.meaning (leftBody.instantiate value)
        (Safe.subst leftBody _ (single_images value valueSafe) leftSafe) :=
  Hom.ext fun input =>
    (Meaning.sumCases_everywhere (Syntax.Core.Phrase.inl value) leftBody rightBody safe valueSafe
        leftSafe rightSafe input).trans
      (Meaning.subst_at leftBody leftSafe _ (single_images value valueSafe) _ input _
        (single_at value valueSafe input)).symm

/-- A case on a right injection substitutes its payload. -/
@[trust_claim] theorem sumCases_inr {left right result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val right))
    (leftBody : Syntax.Core.Phrase (left :: context) (.code grade result))
    (rightBody : Syntax.Core.Phrase (right :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inr value) leftBody rightBody)
      Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (leftSafe : Safe leftBody Measure.Set.univ)
    (rightSafe : Safe rightBody Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.sumCases (Syntax.Core.Phrase.inr value) leftBody rightBody)
        safe =
      Meaning.meaning (rightBody.instantiate value)
        (Safe.subst rightBody _ (single_images value valueSafe) rightSafe) :=
  Hom.ext fun input =>
    (Meaning.sumCases_everywhere (Syntax.Core.Phrase.inr value) leftBody rightBody safe valueSafe
        leftSafe rightSafe input).trans
      (Meaning.subst_at rightBody rightSafe _ (single_images value valueSafe) _ input _
        (single_at value valueSafe input)).symm

/-- Lifting distributes over sequencing. -/
@[trust_claim] theorem lift_bind {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Phrase context (.code .prob first))
    (body : Syntax.Core.Phrase (first :: context) (.code .prob result))
    (safe : Safe (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.bind source body)) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Meaning.meaning (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.bind source body)) safe =
      Meaning.meaning
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.lift source) (Syntax.Core.Phrase.lift body))
        (Safe.bind (source := Syntax.Core.Phrase.lift source) (body := Syntax.Core.Phrase.lift body)
          (Safe.lift sourceSafe) (Safe.lift bodySafe)) :=
  Space.Laws.ext_embed .sfin fun input =>
    (Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe input).trans
      (Meaning.bind_embed_everywhere (Syntax.Core.Phrase.lift source) (Syntax.Core.Phrase.lift body)
        _ (Safe.lift sourceSafe) (Safe.lift bodySafe) input).symm

/-- Independent computations exchange. The second computation reads neither
result, so it is weakened past the first, and the continuation reads its two
results swapped.

Independence here is expressed by syntax: `source` and `other` have only the
outer context as free variables. `rest` may use both sampled results.
`weaken` introduces an unused variable, and the renaming `swap` exchanges the
two result positions. All three children and the original sequence must be
safe at every environment. `transport` identifies the equal combined effect
grades so the conclusion compares their global mathematical meanings. -/
@[trust_claim] theorem bind_exchange {first second result : Syntax.Type.Ty}
    {left middle right : Syntax.Type.Grade} (source : Syntax.Core.Phrase context (.code left first))
    (other : Syntax.Core.Phrase context (.code middle second))
    (rest : Syntax.Core.Phrase (second :: first :: context) (.code right result))
    (safe : Safe
      (Syntax.Core.Phrase.bind source (Syntax.Core.Phrase.bind (other.weaken first) rest))
      Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (otherSafe : Safe other Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) :
    Meaning.meaning
        (Syntax.Core.Phrase.bind source (Syntax.Core.Phrase.bind (other.weaken first) rest)) safe =
      Space.Laws.transport (Space.Laws.join_exchange left middle right)
        (Meaning.meaning
          (Syntax.Core.Phrase.bind other
            (Syntax.Core.Phrase.bind (source.weaken second) (rest.rename Space.Laws.swap)))
          (Safe.bind otherSafe
            (Safe.bind (Safe.rename source _ sourceSafe) (Safe.rename rest _ restSafe)))) := by
  have otherWeak := Safe.rename other (Syntax.Binding.Renaming.weaken first) otherSafe
  have sourceWeak := Safe.rename source (Syntax.Binding.Renaming.weaken second) sourceSafe
  have restSwapped := Safe.rename rest Space.Laws.swap restSafe
  refine Space.Laws.ext_embed _ fun input => ?_
  refine (Meaning.bind_embed_everywhere source _ safe sourceSafe (Safe.bind otherWeak restSafe)
      input).trans
    (Eq.trans ?_
      ((Space.Laws.embed_transport _ _ input).trans (Meaning.bind_embed_everywhere other _ _
        otherSafe (Safe.bind sourceWeak restSwapped) input)).symm)
  refine Space.Laws.bind_exchange _ _
    (Hom.comp (Space.Monad.Laws.embed right (Space.Types.space result))
      (Hom.comp (Meaning.meaning rest restSafe)
        (Space.pair (Space.second _ _)
          (Space.pair (Space.first _ _) (Hom.constant _ (Space.Types.environment context) input)))))
    _ _ (fun value => ?_) (fun draw => ?_)
  · refine (Meaning.bind_embed_everywhere (other.weaken first) rest _ otherWeak restSafe
        (value, input)).trans
      ?_
    exact congr
      (congrArg SFinite.bind
        (congrArg (Space.Monad.Laws.embed middle (Space.Types.space second)).toFun
          (Meaning.rename_at other otherSafe (Syntax.Binding.Renaming.weaken first) otherWeak
            (value, input) input (fun _ => rfl))))
      (Hom.ext fun _ => rfl)
  · refine (Meaning.bind_embed_everywhere (source.weaken second) (rest.rename Space.Laws.swap) _
        sourceWeak restSwapped (draw, input)).trans
      ?_
    exact congr
      (congrArg SFinite.bind
        (congrArg (Space.Monad.Laws.embed left (Space.Types.space first)).toFun
          (Meaning.rename_at source sourceSafe (Syntax.Binding.Renaming.weaken second) sourceWeak
            (draw, input) input (fun _ => rfl))))
      (Hom.ext fun value =>
        congrArg (Space.Monad.Laws.embed right (Space.Types.space result)).toFun
          (Meaning.rename_at rest restSafe Space.Laws.swap restSwapped (value, (draw, input))
            (draw, (value, input)) (Space.Laws.swap_agreement value draw input)))

/-- Two scores in sequence are one score of the product weight.

The two weights are finite nonnegative real values, and `rest` reads neither
score's unit result. All three children and the original sequence must be safe
at every environment. `weaken` introduces the unused unit variables. The
equality says both sequences have the same unnormalized law, including when
a weight is zero. -/
@[trust_claim] theorem score_score {result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (first second : Syntax.Core.Phrase context (.val (.real .nonneg)))
    (rest : Syntax.Core.Phrase context (.code grade result))
    (safe : Safe
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score first)
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score (second.weaken .unit))
          ((rest.weaken .unit).weaken .unit)))
      Measure.Set.univ)
    (firstSafe : Safe first Measure.Set.univ) (secondSafe : Safe second Measure.Set.univ)
    (restSafe : Safe rest Measure.Set.univ) :
    Meaning.meaning
        (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score first)
          (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score (second.weaken .unit))
            ((rest.weaken .unit).weaken .unit)))
        safe =
      Meaning.meaning
        (Syntax.Core.Phrase.bind
          (Syntax.Core.Phrase.score (Syntax.Core.Phrase.mul rfl first second)) (rest.weaken .unit))
        (Safe.bind (source := Syntax.Core.Phrase.score (Syntax.Core.Phrase.mul rfl first second))
          (Safe.score (Safe.binary (.mul rfl) firstSafe secondSafe))
          (Safe.rename rest _ restSafe)) := by
  have secondWeak := Safe.rename second (Syntax.Binding.Renaming.weaken .unit) secondSafe
  have restWeak := Safe.rename rest (Syntax.Binding.Renaming.weaken .unit) restSafe
  have restWeakWeak :=
    Safe.rename (rest.weaken .unit) (Syntax.Binding.Renaming.weaken .unit) restWeak
  have inner : Safe
      (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.score (second.weaken .unit))
        ((rest.weaken .unit).weaken .unit))
      Measure.Set.univ :=
    Safe.bind (source := Syntax.Core.Phrase.score (second.weaken .unit)) secondWeak restWeakWeak
  refine Space.Laws.ext_embed .sfin fun input => ?_
  refine (Meaning.bind_embed_everywhere (Syntax.Core.Phrase.score first) _ safe firstSafe inner
      input).trans
    (Eq.trans ?_
      (Meaning.bind_embed_everywhere
        (Syntax.Core.Phrase.score (Syntax.Core.Phrase.mul rfl first second)) _ _
        (Safe.score (Safe.binary (.mul rfl) firstSafe secondSafe)) restWeak input).symm)
  refine Eq.trans (congrArg (SFinite.bind _) (Hom.ext fun unitValue => ?_))
    (Eq.trans
      (Space.Laws.score_twice (Meaning.meaning first firstSafe input)
        (Meaning.meaning second secondSafe input)
        (Space.Monad.Laws.embed grade (Space.Types.space result)
          (Meaning.meaning rest restSafe input)))
      (congrArg (SFinite.bind _) (Hom.ext fun unitValue => ?_)))
  · refine (Meaning.bind_embed_everywhere (Syntax.Core.Phrase.score (second.weaken .unit))
        ((rest.weaken .unit).weaken .unit) inner secondWeak restWeakWeak (unitValue, input)).trans
      ?_
    exact congr
      (congrArg SFinite.bind
        (congrArg Space.Primitive.scoreValue.toFun
          (Meaning.rename_at second secondSafe (Syntax.Binding.Renaming.weaken .unit) secondWeak
            (unitValue, input) input (fun _ => rfl))))
      (Hom.ext fun other =>
        congrArg (Space.Monad.Laws.embed grade (Space.Types.space result)).toFun
          ((Meaning.rename_at (rest.weaken .unit) restWeak (Syntax.Binding.Renaming.weaken .unit)
              restWeakWeak (other, (unitValue, input)) (unitValue, input) (fun _ => rfl)).trans
            (Meaning.rename_at rest restSafe (Syntax.Binding.Renaming.weaken .unit) restWeak
              (unitValue, input) input (fun _ => rfl))))
  · exact (congrArg (Space.Monad.Laws.embed grade (Space.Types.space result)).toFun
      (Meaning.rename_at rest restSafe (Syntax.Binding.Renaming.weaken .unit) restWeak
        (unitValue, input) input (fun _ => rfl))).symm

/-- A lifted return is concentrated on every predicate that holds at its
value. -/
@[trust_claim] theorem concentrated_lift_ret {result : Syntax.Type.Ty}
    (value : Syntax.Core.Phrase context (.val result))
    (safe : Safe (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    {holds : (Space.Types.space result).Carrier → Prop}
    (here : holds (Meaning.meaning value safe.lift_body.ret_value input)) :
    SFinite.Concentrated
      (Meaning.meaning (Syntax.Core.Phrase.lift (Syntax.Core.Phrase.ret value)) safe input)
      holds := by
  rw [Meaning.lift_ret_at]
  exact SFinite.concentrated_pure _ here

/-- A sequence is concentrated on a predicate when its body is, at every value
of its source. -/
@[trust_claim] theorem concentrated_bind_embed {first result : Syntax.Type.Ty}
    {left right : Syntax.Type.Grade} (source : Syntax.Core.Phrase context (.code left first))
    (body : Syntax.Core.Phrase (first :: context) (.code right result))
    (safe : Safe (Syntax.Core.Phrase.bind source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier)
    {holds : (Space.Types.space result).Carrier → Prop}
    (each : ∀ point,
      SFinite.Concentrated
        (Space.Monad.Laws.embed right (Space.Types.space result)
          (Meaning.meaning body bodySafe (point, input)))
        holds) :
    SFinite.Concentrated
      (Space.Monad.Laws.embed (Syntax.Type.Grade.join left right) (Space.Types.space result)
        (Meaning.meaning (Syntax.Core.Phrase.bind source body) safe input))
      holds := by
  rw [Meaning.bind_embed_everywhere source body safe sourceSafe bodySafe input]
  exact SFinite.concentrated_bind _ _ fun point => each point

/-- Binding a return everywhere reads the continuation at the value's meaning
beside the environment. -/
@[trust_claim] theorem bind_ret_apply {bound result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val bound))
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result))
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (Space.Types.environment context).Carrier) :
    Meaning.meaning (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) safe input =
      Meaning.meaning body bodySafe (Meaning.meaning value valueSafe input, input) :=
  (congrArg (fun law => Hom.toFun law input) (bind_ret value body safe valueSafe bodySafe)).trans
    (Meaning.subst_at body bodySafe _ (single_images value valueSafe) _ input _
      (single_at value valueSafe input))

/-- Binding a source whose law is a point mass at every point of a region
reads the continuation at that point beside the environment, on a region of
the continuation the bind itself chose. Neither type need be first order, and
the continuation need not be safe anywhere else. -/
@[trust_claim] theorem bind_dirac_on {bound result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (source : Syntax.Core.Phrase context (.code .prob bound))
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result)) {region : Region context}
    (safe : Safe (Syntax.Core.Phrase.bind source body) region) (sourceSafe : Safe source region)
    (value : Hom region.space (Space.Types.space bound))
    (dirac : meaningOn source region sourceSafe = Hom.comp (Space.Monad.Laws.unit .prob _) value) :
    ∃ (continuation : Region (bound :: context)) (bodySafe : Safe body continuation)
      (enters : ∀ point : region.space.Carrier, continuation (value point, point.val)),
      ∀ point,
        meaningOn (Syntax.Core.Phrase.bind source body) region safe point =
          meaningOn body continuation bodySafe ⟨(value point, point.val), enters point⟩ := by
  classical
  have chosen := Classical.choose_spec safe.2
  have point_mass : ∀ point, meaningOn source region safe.1 point =
      Space.Monad.Laws.unit .prob _ (value point) := fun point =>
    congrArg (fun law => Hom.toFun law point) dirac
  have member : ∀ point : region.space.Carrier,
      region.bindRegion (Classical.choose safe.2) (point, value point) := fun point => by
    have null := chosen.2.2 point
    change (Space.Monad.Laws.embed .prob _ (meaningOn source region safe.1 point)).val
      (Measure.Set.complement
        (SFinite.regionSection (region.bindRegion (Classical.choose safe.2)) point)) =
        Real.ENNReal.zero at null
    rw [point_mass, Space.Laws.embed_unit, SFinite.pure_val] at null
    exact Measure.Measure.AE.dirac_point
      (predicate := SFinite.regionSection (region.bindRegion (Classical.choose safe.2)) point)
      (@SFinite.regionSection_measurable _ _ _ chosen.1 point) null
  refine ⟨Classical.choose safe.2, chosen.2.1, member, fun point => ?_⟩
  apply Space.Monad.Laws.embed_injective (Syntax.Type.Grade.join .prob grade)
  change (Space.Monad.Laws.embed (Syntax.Type.Grade.join .prob grade) _).apply
    ((glueSequence .prob grade _ chosen.1 _ chosen.2.2).apply point) = _
  rw [Compare.glueSequence_embed]
  unfold SFinite.glue
  rw [SFinite.bindContext_apply]
  change SFinite.bind (Space.Monad.Laws.embed .prob _ (meaningOn source region safe.1 point)) _ = _
  rw [point_mass, Space.Laws.embed_unit, SFinite.pure_bind]
  change SFinite.extendZero chosen.1 _ (point, value point) = _
  rw [SFinite.extendZero_inside chosen.1 _ _ (member point)]
  rfl

/-- Binding a return on a region reads the continuation at the value's meaning
beside the point, on any region of the continuation that holds every such
pair. The continuation need not be safe anywhere else. -/
@[trust_claim] theorem bind_ret_on {bound result : Syntax.Type.Ty} {grade : Syntax.Type.Grade}
    (value : Syntax.Core.Phrase context (.val bound))
    (body : Syntax.Core.Phrase (bound :: context) (.code grade result)) {region : Region context}
    {continuation : Region (bound :: context)}
    (safe : Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) region)
    (valueSafe : Safe value region) (bodySafe : Safe body continuation)
    (enters : ∀ point : region.space.Carrier,
      continuation (meaningOn value region valueSafe point, point.val))
    (point : region.space.Carrier) :
    meaningOn (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) body) region safe point =
      meaningOn body continuation bodySafe
        ⟨(meaningOn value region valueSafe point, point.val), enters point⟩ := by
  obtain ⟨chosen, chosenSafe, chosenEnters, equal⟩ :=
    bind_dirac_on (Syntax.Core.Phrase.ret value) body safe (Safe.ret valueSafe)
      (meaningOn value region valueSafe) (Hom.ext fun _ => rfl)
  exact (equal point).trans
    (meaningOn_coherent body chosenSafe bodySafe (chosenEnters point) (enters point))

end RePPL.Ch.Meaning.Safe.Equations
