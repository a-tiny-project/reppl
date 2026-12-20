module
public import RePPL.Ch.Surface.Derived.Fold

public import RePPL.Ch.Syntax.Core
import RePPL.Ch.Surface
public import RePPL.Ch.Meaning.FirstOrder.Fold
public import RePPL.Ch.Meaning.Safe.Region
public import RePPL.Ch.Meaning.Safe.Rules
public import RePPL.Ch.Meaning.Safe.Values
public import RePPL.Ch.Meaning.Safe.Meaning
import RePPL.Ch.Meaning.Safe.TacticAttr
meta import RePPL.Ch.Meaning.Safe.TacticAttr
meta import Trust.Claim

/-!
# Folds of steps safe everywhere

A fold is safe on a region where its initial code and list are and its step is
safe at every element and state over the region (`Fold.foldM_safe_on`). A fold
whose parts are safe everywhere is safe everywhere (`Fold.foldM_safe`), and
read as an s-finite law it is the initial law bound against `Fold.rest`, the
ordered kernel of the step's global meaning over the list's (`foldM_embed`).
The ordered kernel `Fold.kernel` reads no interpretation and is shared.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Fold.Rule

open Probability Probability.QuasiBorel

namespace Fold

open RePPL.Ch.Surface.Derived.Fold (seq unit)
open RePPL.Ch.Meaning.FirstOrder.Fold (kernel)

variable {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade} {element state : Syntax.Type.Ty}

@[trust_claim, safe_rule] theorem seq_safe_on {first result : Syntax.Type.Ty}
    {source : Syntax.Core.Code context grade first}
    {body : Syntax.Core.Code (first :: context) grade result} {region : Safe.Region context}
    (sourceSafe : Safe source region) (bodySafe : Safe body (region.extend first)) :
    Safe (seq source body) region := by
  cases grade
  · exact Safe.Meaning.bind_safe source body sourceSafe bodySafe
  · exact Safe.Meaning.bind_safe source body sourceSafe bodySafe

@[trust_claim] theorem seq_safe {first result : Syntax.Type.Ty}
    {source : Syntax.Core.Code context grade first}
    {body : Syntax.Core.Code (first :: context) grade result}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Safe (seq source body) Measure.Set.univ :=
  seq_safe_on sourceSafe (Safe.safe_restrict body (fun _ _ => trivial) bodySafe)

@[trust_claim, safe_rule] theorem unit_safe_on {result : Syntax.Type.Ty}
    {value : Syntax.Core.Val context result} {region : Safe.Region context}
    (valueSafe : Safe value region) : Safe (unit (grade := grade) value) region := by
  cases grade
  · exact Safe.ret valueSafe
  · exact Safe.lift (Safe.ret valueSafe)

@[trust_claim] theorem unit_safe {result : Syntax.Type.Ty} {value : Syntax.Core.Val context result}
    (valueSafe : Safe value Measure.Set.univ) :
    Safe (unit (grade := grade) value) Measure.Set.univ :=
  unit_safe_on valueSafe

/-- Sequencing at a grade everywhere, read as s-finite laws, binds the global
meanings. -/
@[trust_claim] theorem seq_embed {first result : Syntax.Type.Ty}
    (source : Syntax.Core.Code context grade first)
    (body : Syntax.Core.Code (first :: context) grade result)
    (safe : Safe (seq source body) Measure.Set.univ) (sourceSafe : Safe source Measure.Set.univ)
    (bodySafe : Safe body Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space result)
        (Safe.Meaning.meaning (seq source body) safe input) =
      SFinite.bind
        (Space.Monad.Laws.embed grade (Space.Types.space first)
          (Safe.Meaning.meaning source sourceSafe input))
        (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space result))
          (Hom.comp (Safe.Meaning.meaning body bodySafe)
            (Space.pair (Hom.identity (Space.Types.space first)) (Hom.constant _ _ input)))) := by
  cases grade
  · exact Safe.Meaning.bind_embed_everywhere (left := .prob) (right := .prob) source body safe
      sourceSafe bodySafe input
  · exact Safe.Meaning.bind_embed_everywhere (left := .sfin) (right := .sfin) source body safe
      sourceSafe bodySafe input

/-- A return at a grade everywhere, read as an s-finite law, is the Dirac law
of the value's global meaning. -/
@[trust_claim] theorem unit_embed {result : Syntax.Type.Ty} (value : Syntax.Core.Val context result)
    (safe : Safe (unit (grade := grade) value) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space result)
        (Safe.Meaning.meaning (unit (grade := grade) value) safe input) =
      SFinite.pure (Space.Types.space result) (Safe.Meaning.meaning value valueSafe input) := by
  cases grade
  · exact (congrArg _ (Safe.Rules.ret_everywhere_of value safe valueSafe input)).trans
      (Space.Laws.embed_unit .prob _)
  · exact Safe.Rules.lift_ret_apply value safe valueSafe input

/-- A fold is safe on a region where its initial code and list are and its step
is safe at every element and state over the region. -/
@[trust_claim] theorem foldM_safe_on {initial : Syntax.Core.Code context grade state}
    {step : Syntax.Core.Code (element :: state :: context) grade state}
    {ys : Syntax.Core.Val context (.list element)} {region : Safe.Region context}
    (initialSafe : Safe initial region)
    (stepSafe : Safe step ((region.extend state).extend element)) (ysSafe : Safe ys region) :
    Safe (Syntax.Core.Code.foldM initial step ys) region :=
  Safe.foldM initialSafe stepSafe ysSafe

@[trust_claim] theorem foldM_safe {initial : Syntax.Core.Code context grade state}
    {step : Syntax.Core.Code (element :: state :: context) grade state}
    {ys : Syntax.Core.Val context (.list element)} (initialSafe : Safe initial Measure.Set.univ)
    (stepSafe : Safe step Measure.Set.univ) (ysSafe : Safe ys Measure.Set.univ) :
    Safe (Syntax.Core.Code.foldM initial step ys) Measure.Set.univ :=
  foldM_safe_on initialSafe (Safe.safe_restrict step (fun _ _ => trivial) stepSafe) ysSafe

/-- The step at one host element, read as an s-finite kernel of the state. -/
@[trust_claim] noncomputable def stepKernel
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (stepSafe : Safe step Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (y : (Space.Types.space element).Carrier) :
    Hom (Space.Types.space state) (SFinite.object (Space.Types.space state)) :=
  Hom.comp
    (Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space state))
      (Safe.Meaning.meaning step stepSafe))
    (Space.pair (Hom.constant _ _ y) (Space.pair (Hom.identity _) (Hom.constant _ _ input)))

/-- The rest of the fold over host elements: the ordered kernel of the step. -/
@[trust_claim] noncomputable def rest
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (stepSafe : Safe step Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    List (Space.Types.space element).Carrier →
      Hom (Space.Types.space state) (SFinite.object (Space.Types.space state)) :=
  kernel (stepKernel step stepSafe input)

@[trust_claim] theorem rest_cons (step : Syntax.Core.Code (element :: state :: context) grade state)
    (stepSafe : Safe step Measure.Set.univ) (input : (Space.Types.environment context).Carrier)
    (y : (Space.Types.space element).Carrier) (ys : List (Space.Types.space element).Carrier)
    (point : (Space.Types.space state).Carrier) :
    rest step stepSafe input (y :: ys) point =
      SFinite.bind
        (Space.Monad.Laws.embed grade (Space.Types.space state)
          (Safe.Meaning.meaning step stepSafe (y, point, input)))
        (rest step stepSafe input ys) :=
  rfl

/-- The rest of the fold on the universal region, read as s-finite laws, is the
ordered kernel of the step's global meaning. -/
theorem rest_embed (step : Syntax.Core.Code (element :: state :: context) grade state)
    (stepSafe : Safe step Measure.Set.univ)
    (stepOn : Safe step (Safe.Region.extend
      (Safe.Region.extend (Measure.Set.univ : Safe.Region context) state) element))
    (input : (Space.Types.environment context).Carrier)
    (values : List (Space.Types.space element).Carrier) :
    Hom.comp (Space.Monad.Laws.embed grade (Space.Types.space state))
        (values.foldr
          (fun head tail => Space.Fold.cons grade
            (Hom.comp (Safe.meaningOn step _ stepOn)
              (Safe.Region.foldMap (Measure.Set.univ : Safe.Region context) state element))
            (head, (tail, Safe.Region.everywhere context input)))
          (Space.Fold.done grade (Safe.Region.everywhere context input))) =
      rest step stepSafe input values := by
  induction values with
  | nil =>
      exact Hom.ext fun current =>
        (Space.Laws.embed_unit grade current).trans
          (FirstOrder.Fold.kernel_nil_apply (stepKernel step stepSafe input) current).symm
  | cons head values holds =>
      refine Hom.ext fun current => ?_
      change Space.Monad.Laws.embed grade (Space.Types.space state)
          (Space.Fold.cons (state := Space.Types.space state) grade _
            (head, (_, Safe.Region.everywhere context input)) current) = _
      rw [Space.Fold.cons_apply, Space.Laws.embed_bind, holds, rest_cons]
      exact congrArg
        (fun law => SFinite.bind (Space.Monad.Laws.embed grade (Space.Types.space state) law)
          (rest step stepSafe input values))
        (Safe.Meaning.meaningOn_eq_meaning step stepSafe stepOn
          (Safe.Region.foldMap (Measure.Set.univ : Safe.Region context) state element
            (head, (current, Safe.Region.everywhere context input))))

end Fold

/-- A fold everywhere, read as an s-finite law, is its initial law bound
against the rest, once per element of the list's global meaning. -/
@[trust_claim] theorem foldM_embed {context : Syntax.Core.Ctx} {grade : Syntax.Type.Grade}
    {element state : Syntax.Type.Ty} (initial : Syntax.Core.Code context grade state)
    (step : Syntax.Core.Code (element :: state :: context) grade state)
    (ys : Syntax.Core.Val context (.list element))
    (safe : Safe (Syntax.Core.Code.foldM initial step ys) Measure.Set.univ)
    (initialSafe : Safe initial Measure.Set.univ) (stepSafe : Safe step Measure.Set.univ)
    (ysSafe : Safe ys Measure.Set.univ) (input : (Space.Types.environment context).Carrier) :
    Space.Monad.Laws.embed grade (Space.Types.space state)
        (Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step ys) safe input) =
      SFinite.bind
        (Space.Monad.Laws.embed grade (Space.Types.space state)
          (Safe.Meaning.meaning initial initialSafe input))
        (Fold.rest step stepSafe input
          (FirstOrder.List.decode (Safe.Meaning.meaning ys ysSafe input))) := by
  have atPoint : Safe.Meaning.meaning (Syntax.Core.Code.foldM initial step ys) safe input =
      Space.Monad.Laws.bind grade (Safe.Meaning.meaning initial initialSafe input)
        (Space.Fold.rest grade
          (Hom.comp (Safe.meaningOn step _ safe.foldM_step)
            (Safe.Region.foldMap (Measure.Set.univ : Safe.Region context) state element))
          (Safe.Meaning.meaning ys ysSafe input, Safe.Region.everywhere context input)) := by
    rw [Safe.Meaning.meaning_eq_comp]
    refine (Safe.foldMOn_apply initial step ys safe (Safe.Region.everywhere context input)).trans ?_
    rw [Space.Fold.foldM_apply, Safe.Meaning.meaningOn_eq_meaning initial initialSafe,
      Safe.Meaning.meaningOn_eq_meaning ys ysSafe]
    rfl
  rw [atPoint, Space.Laws.embed_bind, Space.Fold.rest_apply]
  exact congrArg (SFinite.bind _) (Fold.rest_embed step stepSafe safe.foldM_step input _)

end RePPL.Ch.Meaning.Fold.Rule
