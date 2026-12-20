module
import RePPL.Ch.Meaning.Safe.TacticAttr

public import RePPL.Ch.Meaning.Safe.Constructor
public import RePPL.Ch.Meaning.Safe.Equations
public import RePPL.Ch.Meaning.Safe.Region
public import RePPL.Ch.Meaning.Safe.Meaning
meta import Trust.Claim
meta import RePPL.Ch.Meaning.Safe.TacticAttr

/-!
# Declared data's combinators in the higher-order semantics

`Declared.Law` reads the combinators of `Declared.Term` under the pure value
evaluator, which needs the whole phrase pure, so a schema with a `Thunk` field,
and every computation, is outside it. This module reads them under the
higher-order semantics, on any region, for every schema: a field of any type,
a child of any sort, and code of either grade.

An injection means the carrier's injection (`inject_apply`), a constructor the
roll of its injected part (`construct_apply`), and unrolling a constructor its
injected part again (`unroll_construct_apply`). A match reads the arm its
scrutinee selects: the last arm at the whole scrutinee (`Arms.select_last`),
the first arm at a left value (`Arms.select_inl`), and the later arms at a
right value, beneath the remaining sum (`Arms.select_inr`). A computation match
reads its arms the same way (`CodeArms.select_last`, `CodeArms.select_inl`,
`CodeArms.select_inr`), so the arm's effects are the match's. Each arm is read
on any region of its own that holds the point, so no law fixes the region a
derivation chose. The same combinators carry `safe` rules on any region
(`Arms.select_cons_safe`, `cases_safe`, `sequenced_safe_on`, …), so `safe`
closes matches and folds over declared data.
-/

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Meaning.Declared.Combinators

open Probability Probability.QuasiBorel
open RePPL.Ch.Meaning.Safe.Region RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Safe RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Safe.Equations RePPL.Ch.Meaning.Space.Types

variable {context : Syntax.Core.Ctx} {region : Region context}

section Arms

variable {result ty : Syntax.Type.Ty}

/-- The last arm reads the whole scrutinee beside the environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.select_last
    (arm : Syntax.Core.Val (ty :: context) result) (value : Syntax.Core.Val context ty)
    (safe : Safe ((Surface.Derived.Declared.Term.Arms.last arm).select value) region)
    (point : region.space.Carrier) {armRegion : Region (ty :: context)}
    (armSafe : Safe arm armRegion)
    (member : armRegion (meaningOn value region safe.app_argument point, point.val)) :
    meaningOn ((Surface.Derived.Declared.Term.Arms.last arm).select value) region safe point =
      meaningOn arm armRegion armSafe ⟨_, member⟩ := by
  change meaningOn (Syntax.Core.Phrase.app (Syntax.Core.Phrase.lam arm) value) region safe point = _
  rw [appOn_apply _ _ safe safe.app_function safe.app_argument,
    lamOn_apply _ safe.app_function safe.app_function.lam_body]
  exact meaningOn_coherent arm _ armSafe _ member

variable {next : Syntax.Type.Ty} {rest : List Syntax.Type.Ty}

/-- At a left value, the first arm reads it beside the environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.select_inl
    (arm : Syntax.Core.Val (ty :: context) result)
    (later : Surface.Derived.Declared.Term.Arms result
      (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest))
    (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (ty :: next :: rest)))
    (safe : Safe ((Surface.Derived.Declared.Term.Arms.cons arm later).select value) region)
    (point : region.space.Carrier) {payload : (Space.Types.space ty).Carrier}
    (tagged : meaningOn value region safe.valueSumCases_scrutinee point = .inl payload)
    {armRegion : Region (ty :: context)} (armSafe : Safe arm armRegion)
    (member : armRegion (payload, point.val)) :
    meaningOn ((Surface.Derived.Declared.Term.Arms.cons arm later).select value) region safe point =
      meaningOn arm armRegion armSafe ⟨_, member⟩ :=
  (valueSumCasesOn_left _ _ _ safe safe.valueSumCases_scrutinee safe.valueSumCases_first point
      tagged).trans
    (meaningOn_coherent arm _ armSafe _ member)

/-- At a right value, the later arms read it as the remaining sum beside the
environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.select_inr
    (arm : Syntax.Core.Val (ty :: context) result)
    (later : Surface.Derived.Declared.Term.Arms result
      (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest))
    (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (ty :: next :: rest)))
    (safe : Safe ((Surface.Derived.Declared.Term.Arms.cons arm later).select value) region)
    (point : region.space.Carrier)
    {remaining : (Space.Types.space (Syntax.Type.Ty.sumOf (next :: rest))).Carrier}
    (tagged : meaningOn value region safe.valueSumCases_scrutinee point = .inr remaining)
    {laterRegion : Region (Syntax.Type.Ty.sumOf (next :: rest) :: context)}
    (laterSafe : Safe (later.select (.var .head)) laterRegion)
    (member : laterRegion (remaining, point.val)) :
    meaningOn ((Surface.Derived.Declared.Term.Arms.cons arm later).select value) region safe point =
      meaningOn (later.select (.var .head)) laterRegion laterSafe ⟨_, member⟩ :=
  (valueSumCasesOn_right _ _ _ safe safe.valueSumCases_scrutinee safe.valueSumCases_second point
      tagged).trans
    (meaningOn_coherent _ _ laterSafe _ member)

end Arms

section CodeArms

variable {grade : Syntax.Type.Grade} {result ty : Syntax.Type.Ty}

/-- The last computation arm runs at the whole scrutinee beside the
environment, on any region of the arm that holds every such pair. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.CodeArms.select_last
    (arm : Syntax.Core.Code (ty :: context) grade result) (value : Syntax.Core.Val context ty)
    (safe : Safe ((Surface.Derived.Declared.Term.CodeArms.last arm).select value) region)
    (valueSafe : Safe value region) {armRegion : Region (ty :: context)}
    (armSafe : Safe arm armRegion)
    (enters : ∀ point : region.space.Carrier,
      armRegion (meaningOn value region valueSafe point, point.val))
    (point : region.space.Carrier) :
    meaningOn ((Surface.Derived.Declared.Term.CodeArms.last arm).select value) region safe point =
      meaningOn arm armRegion armSafe ⟨_, enters point⟩ :=
  bind_ret_on value arm safe valueSafe armSafe enters point

variable {next : Syntax.Type.Ty} {rest : List Syntax.Type.Ty}

/-- At a left value, the first computation arm runs at it beside the
environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.CodeArms.select_inl
    (arm : Syntax.Core.Code (ty :: context) grade result)
    (later : Surface.Derived.Declared.Term.CodeArms grade result
      (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest))
    (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (ty :: next :: rest)))
    (safe : Safe ((Surface.Derived.Declared.Term.CodeArms.cons arm later).select value) region)
    (point : region.space.Carrier) {payload : (Space.Types.space ty).Carrier}
    (tagged : meaningOn value region safe.sumCases_scrutinee point = .inl payload)
    {armRegion : Region (ty :: context)} (armSafe : Safe arm armRegion)
    (member : armRegion (payload, point.val)) :
    meaningOn ((Surface.Derived.Declared.Term.CodeArms.cons arm later).select value) region safe
        point = meaningOn arm armRegion armSafe ⟨_, member⟩ :=
  (sumCasesOn_left _ _ _ safe safe.sumCases_scrutinee safe.sumCases_first point tagged).trans
    (meaningOn_coherent arm _ armSafe _ member)

/-- At a right value, the later computation arms run at it as the remaining sum
beside the environment. -/
@[trust_claim] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.CodeArms.select_inr
    (arm : Syntax.Core.Code (ty :: context) grade result)
    (later : Surface.Derived.Declared.Term.CodeArms grade result
      (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest))
    (value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (ty :: next :: rest)))
    (safe : Safe ((Surface.Derived.Declared.Term.CodeArms.cons arm later).select value) region)
    (point : region.space.Carrier)
    {remaining : (Space.Types.space (Syntax.Type.Ty.sumOf (next :: rest))).Carrier}
    (tagged : meaningOn value region safe.sumCases_scrutinee point = .inr remaining)
    {laterRegion : Region (Syntax.Type.Ty.sumOf (next :: rest) :: context)}
    (laterSafe : Safe (later.select (.var .head)) laterRegion)
    (member : laterRegion (remaining, point.val)) :
    meaningOn ((Surface.Derived.Declared.Term.CodeArms.cons arm later).select value) region safe
        point = meaningOn (later.select (.var .head)) laterRegion laterSafe ⟨_, member⟩ :=
  (sumCasesOn_right _ _ _ safe safe.sumCases_scrutinee safe.sumCases_second point tagged).trans
    (meaningOn_coherent _ _ laterSafe _ member)

end CodeArms

/-- A value match means its arms' selection at the root layer of its tree. -/
@[trust_claim] theorem cases_eq {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {result : Syntax.Type.Ty}
    (tree : Syntax.Core.Val context (.data children fields sort))
    (arms : Surface.Derived.Declared.Term.Arms result context
      (Surface.Derived.Declared.Term.parts fields (.data children fields) sort)) :
    Surface.Derived.Declared.Term.cases tree arms = arms.select (.unroll tree ⟨rfl⟩) :=
  rfl

/-- A computation match runs its arms' selection at the root layer of its tree. -/
@[trust_claim] theorem casesCode_eq {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {grade : Syntax.Type.Grade}
    {result : Syntax.Type.Ty} (tree : Syntax.Core.Val context (.data children fields sort))
    (arms : Surface.Derived.Declared.Term.CodeArms grade result context
      (Surface.Derived.Declared.Term.parts fields (.data children fields) sort)) :
    Surface.Derived.Declared.Term.casesCode tree arms = arms.select (.unroll tree ⟨rfl⟩) :=
  rfl

/-! ### Sequencing a computation fold's children

A computation fold folds each node into a suspension, and its alternative at a
constructor is `sequenced`: it forces the part's children, left to right, then
runs the alternative's code at the part of their results. These laws read that
order under the global meaning, at either grade, for any field and any
children: `seq` binds, `give` returns, the first child's law is bound before the
rest (`forceAll_cons`), and an alternative runs after its children
(`sequenced_apply`). -/

section Sequence

/-- The global meaning at an environment is the meaning on the universal region
there. -/
theorem meaning_at {context : Syntax.Core.Ctx} {judgment : Syntax.Core.Judgment}
    (phrase : Syntax.Core.Phrase context judgment) (safe : Safe phrase Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning phrase safe input = meaningOn phrase Measure.Set.univ safe ⟨input, trivial⟩ :=
  (meaningOn_eq_meaning phrase safe safe ⟨input, trivial⟩).symm

@[trust_claim] theorem seq_safe {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    (grade : Syntax.Type.Grade) {source : Syntax.Core.Code context grade first}
    {body : Syntax.Core.Code (first :: context) grade result}
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ) :
    Safe (Surface.Derived.Declared.Term.seq grade source body) Measure.Set.univ := by
  cases grade <;> exact Safe.bind sourceSafe bodySafe

/-- Sequencing binds the source's law against the body's at each of its values
beside the environment. -/
@[trust_claim] theorem seq_apply {context : Syntax.Core.Ctx} {first result : Syntax.Type.Ty}
    (grade : Syntax.Type.Grade) (source : Syntax.Core.Code context grade first)
    (body : Syntax.Core.Code (first :: context) grade result)
    (safe : Safe (Surface.Derived.Declared.Term.seq grade source body) Measure.Set.univ)
    (sourceSafe : Safe source Measure.Set.univ) (bodySafe : Safe body Measure.Set.univ)
    (input : (environment context).Carrier) :
    meaning (Surface.Derived.Declared.Term.seq grade source body) safe input =
      Laws.bind grade (meaning source sourceSafe input)
        (Hom.comp (meaning body bodySafe)
          (Space.pair (Hom.identity _) (Hom.constant _ (environment context) input))) := by
  cases grade <;>
    exact (bind_apply_everywhere source body safe sourceSafe bodySafe input).trans
      (by rw [Laws.sequence_apply]; rfl)

@[trust_claim] theorem give_safe {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (grade : Syntax.Type.Grade) {value : Syntax.Core.Val context ty}
    (valueSafe : Safe value Measure.Set.univ) :
    Safe (Surface.Derived.Declared.Term.give grade value) Measure.Set.univ := by
  cases grade
  · exact Safe.ret valueSafe
  · exact Safe.lift (Safe.ret valueSafe)

/-- A returned value is the Dirac law of its meaning, at either grade. -/
@[trust_claim] theorem give_apply {context : Syntax.Core.Ctx} {ty : Syntax.Type.Ty}
    (grade : Syntax.Type.Grade) (value : Syntax.Core.Val context ty)
    (safe : Safe (Surface.Derived.Declared.Term.give grade value) Measure.Set.univ)
    (valueSafe : Safe value Measure.Set.univ) (input : (environment context).Carrier) :
    meaning (Surface.Derived.Declared.Term.give grade value) safe input =
      Laws.unit grade (Space.Types.space ty) (meaning value valueSafe input) := by
  cases grade
  · rw [meaning_at _ safe, meaning_at _ valueSafe]
    exact ret_apply value safe _
  · exact (lift_ret_at value safe input).trans rfl

@[trust_claim] theorem forceAll_safe (grade : Syntax.Type.Grade) :
    {context : Syntax.Core.Ctx} →
      (first : Syntax.Type.Ty) →
      (rest : List Syntax.Type.Ty) →
      Safe (Surface.Derived.Declared.Term.forceAll (context := context) grade first rest)
        Measure.Set.univ
  | _, _, [] => Safe.force (Safe.var _)
  | _, _, next :: rest =>
      seq_safe grade (Safe.force (Safe.projectFirst (Safe.var _)))
        (Safe.bind (Safe.ret (Safe.projectSecond (Safe.var _)))
          (seq_safe grade (forceAll_safe grade next rest)
            (give_safe grade (Safe.pair (Safe.var _) (Safe.var _)))))

/-- One child's suspension forced is its law. -/
@[trust_claim] theorem forceAll_last {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade)
    (first : Syntax.Type.Ty)
    (input : (environment (Surface.Derived.Declared.Term.childrenOf (.thunk grade first)
        ([] : List Syntax.Type.Ty) :: context)).Carrier) :
    meaning (Surface.Derived.Declared.Term.forceAll (context := context) grade first [])
        (forceAll_safe grade first []) input = input.1 := by
  rw [meaning_at]
  exact (forceOn_apply _ _ (Safe.var _) _).trans (varOn_apply _ _ _)

/-- The first child's law is bound first; at each of its results the rest's
law, at the rest's suspensions; and at each of theirs, the pair of results. -/
@[trust_claim] theorem forceAll_cons {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade)
    (first next : Syntax.Type.Ty) (rest : List Syntax.Type.Ty)
    (input : (environment (Surface.Derived.Declared.Term.childrenOf (.thunk grade first)
        ((next :: rest).map (.thunk grade)) :: context)).Carrier) :
    ∃ kernel,
      meaning
            (Surface.Derived.Declared.Term.forceAll (context := context) grade first (next :: rest))
            (forceAll_safe grade first (next :: rest)) input = Laws.bind grade input.1.1 kernel ∧
        ∀ value,
          ∃ after,
            kernel value =
                Laws.bind grade
                  (meaning
                    (Surface.Derived.Declared.Term.forceAll (context := first :: _ :: context) grade
                      next rest)
                    (forceAll_safe grade next rest) (input.1.2, (value, input)))
                  after ∧
              ∀ others,
                after others =
                  Laws.unit grade
                    (Space.Types.space
                      (Surface.Derived.Declared.Term.childrenOf first (next :: rest)))
                    (value, others) := by
  have headSafe : Safe
      (Syntax.Core.Phrase.force (Syntax.Core.Phrase.projectFirst (Syntax.Core.Phrase.var
        (context := Surface.Derived.Declared.Term.childrenOf (.thunk grade first)
            ((next :: rest).map (.thunk grade)) :: context)
        .head)))
      Measure.Set.univ := Safe.force (Safe.projectFirst (Safe.var _))
  have giveSafe := give_safe
    (context := Surface.Derived.Declared.Term.childrenOf next rest ::
      Surface.Derived.Declared.Term.childrenOf (.thunk grade next) (rest.map (.thunk grade)) ::
      first ::
      Surface.Derived.Declared.Term.childrenOf (.thunk grade first)
        ((next :: rest).map (.thunk grade)) ::
      context)
    grade (Safe.pair (Safe.var (.tail (.tail .head))) (Safe.var .head))
  have tailSafe := seq_safe grade
    (forceAll_safe
      (context := first ::
        Surface.Derived.Declared.Term.childrenOf (.thunk grade first)
          ((next :: rest).map (.thunk grade)) ::
        context)
      grade next rest)
    giveSafe
  have bodySafe := Safe.bind (Safe.ret (Safe.projectSecond (Safe.var (.tail .head)))) tailSafe
  refine ⟨Hom.comp (meaning _ bodySafe) (Space.pair (Hom.identity _) (Hom.constant _ _ input)), ?_,
    fun value =>
      ⟨Hom.comp (meaning _ giveSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ (input.1.2, (value, input)))),
        ?_, fun others => ?_⟩⟩
  · refine (seq_apply grade _ _ (forceAll_safe grade first (next :: rest)) headSafe bodySafe
        input).trans
      ?_
    congr 1
    rw [meaning_at]
    exact (forceOn_apply _ _ (Safe.projectFirst (Safe.var _)) _).trans
      ((projectFirstOn_apply _ _ (Safe.var _) _).trans (congrArg Prod.fst (varOn_apply _ _ _)))
  · have projected : meaning
          (Syntax.Core.Phrase.projectSecond (Syntax.Core.Phrase.var
            (context := first ::
              Surface.Derived.Declared.Term.childrenOf (.thunk grade first)
                ((next :: rest).map (.thunk grade)) ::
              context)
            (.tail .head)))
          (Safe.projectSecond (Safe.var _)) (value, input) = input.1.2 := by
      rw [meaning_at]
      exact (projectSecondOn_apply _ _ (Safe.var _) _).trans (congrArg Prod.snd (varOn_apply _ _ _))
    show meaning _ bodySafe (value, input) = _
    rw [bind_ret_apply _ _ bodySafe (Safe.projectSecond (Safe.var _)) tailSafe]
    refine (congrArg (fun projection => meaning _ tailSafe (projection, (value, input)))
        projected).trans
      ?_
    exact seq_apply grade _ _ tailSafe (forceAll_safe grade next rest) giveSafe _
  · show meaning _ giveSafe (others, (input.1.2, (value, input))) = _
    rw [give_apply grade _ giveSafe (Safe.pair (Safe.var _) (Safe.var _)), meaning_at]
    exact congrArg _
      ((pairOn_apply _ _ _ (Safe.var _) (Safe.var _) _).trans
        (Prod.ext (varOn_apply _ _ _) (varOn_apply _ _ _)))

@[trust_claim] theorem forcePart_safe {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade)
    (field : Syntax.Type.Ty) :
    (results : List Syntax.Type.Ty) →
      Safe (Surface.Derived.Declared.Term.forcePart (context := context) grade field results)
        Measure.Set.univ
  | [] => give_safe grade (Safe.var _)
  | first :: rest =>
      Safe.bind (Safe.ret (Safe.projectSecond (Safe.var _)))
        (seq_safe grade (forceAll_safe grade first rest)
          (give_safe grade (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _))))

/-- A part without children is returned as it is. -/
@[trust_claim] theorem forcePart_nil {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade)
    (field : Syntax.Type.Ty)
    (input : (environment
      (Surface.Derived.Declared.Term.partOf field ([] : List Syntax.Type.Ty) :: context)).Carrier) :
    meaning (Surface.Derived.Declared.Term.forcePart (context := context) grade field [])
        (forcePart_safe grade field []) input =
      Laws.unit grade (Space.Types.space field) input.1 := by
  refine (give_apply grade _ _ (Safe.var _) input).trans ?_
  rw [meaning_at]
  exact congrArg _ (varOn_apply _ _ _)

/-- A part with children binds the law of its children forced left to right,
and at each product of their results returns the field beside it. -/
@[trust_claim] theorem forcePart_cons {context : Syntax.Core.Ctx} (grade : Syntax.Type.Grade)
    (field first : Syntax.Type.Ty) (rest : List Syntax.Type.Ty)
    (input : (environment (Surface.Derived.Declared.Term.partOf field
        ((first :: rest).map (.thunk grade)) :: context)).Carrier) :
    ∃ after,
      meaning
            (Surface.Derived.Declared.Term.forcePart (context := context) grade field
              (first :: rest))
            (forcePart_safe grade field (first :: rest)) input =
          Laws.bind grade
            (meaning
              (Surface.Derived.Declared.Term.forceAll (context := _ :: context) grade first rest)
              (forceAll_safe grade first rest) (input.1.2, input))
            after ∧
        ∀ results,
          after results =
            Laws.unit grade
              (Space.Types.space (Surface.Derived.Declared.Term.partOf field (first :: rest)))
              (input.1.1, results) := by
  have giveSafe := give_safe
    (context := Surface.Derived.Declared.Term.childrenOf first rest ::
      Surface.Derived.Declared.Term.childrenOf (.thunk grade first) (rest.map (.thunk grade)) ::
      Surface.Derived.Declared.Term.partOf field ((first :: rest).map (.thunk grade)) ::
      context)
    grade (Safe.pair (Safe.projectFirst (Safe.var (.tail (.tail .head)))) (Safe.var .head))
  have tailSafe := seq_safe grade
    (forceAll_safe
      (context := Surface.Derived.Declared.Term.partOf field ((first :: rest).map (.thunk grade)) ::
        context)
      grade first rest)
    giveSafe
  refine ⟨Hom.comp (meaning _ giveSafe)
      (Space.pair (Hom.identity _) (Hom.constant _ _ (input.1.2, input))),
    ?_, fun results => ?_⟩
  · have projected : meaning
          (Syntax.Core.Phrase.projectSecond (Syntax.Core.Phrase.var
            (context := Surface.Derived.Declared.Term.partOf field
                ((first :: rest).map (.thunk grade)) :: context)
            .head))
          (Safe.projectSecond (Safe.var _)) input = input.1.2 := by
      rw [meaning_at]
      exact (projectSecondOn_apply _ _ (Safe.var _) _).trans (congrArg Prod.snd (varOn_apply _ _ _))
    refine (bind_ret_apply _ _ (forcePart_safe grade field (first :: rest))
        (Safe.projectSecond (Safe.var _)) tailSafe input).trans
      ?_
    refine (congrArg (fun projection => meaning _ tailSafe (projection, input)) projected).trans ?_
    exact seq_apply grade _ _ tailSafe (forceAll_safe grade first rest) giveSafe _
  · show meaning _ giveSafe (results, (input.1.2, input)) = _
    rw [give_apply grade _ giveSafe (Safe.pair (Safe.projectFirst (Safe.var _)) (Safe.var _)),
      meaning_at]
    exact congrArg _
      ((pairOn_apply _ _ _ (Safe.projectFirst (Safe.var _)) (Safe.var _) _).trans (Prod.ext
        ((projectFirstOn_apply _ _ (Safe.var _) _).trans (congrArg Prod.fst (varOn_apply _ _ _)))
        (varOn_apply _ _ _)))

@[trust_claim] theorem sequenced_safe {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (grade : Syntax.Type.Grade) (field : Syntax.Type.Ty) (results : List Syntax.Type.Ty)
    {arm : Syntax.Core.Code
      (Surface.Derived.Declared.Term.partOf field results ::
        Surface.Derived.Declared.Term.partOf field (results.map (.thunk grade)) ::
        context)
      grade result}
    (armSafe : Safe arm Measure.Set.univ) :
    Safe (Surface.Derived.Declared.Term.sequenced grade field results arm) Measure.Set.univ :=
  Safe.thunk (seq_safe grade (forcePart_safe grade field results) armSafe)

/-- A fold's alternative at a part of suspensions is the law of the part's
children forced left to right, bound against the alternative's code at the part
of their results. -/
@[trust_claim] theorem sequenced_apply {context : Syntax.Core.Ctx} {result : Syntax.Type.Ty}
    (grade : Syntax.Type.Grade) (field : Syntax.Type.Ty) (results : List Syntax.Type.Ty)
    (arm : Syntax.Core.Code
      (Surface.Derived.Declared.Term.partOf field results ::
        Surface.Derived.Declared.Term.partOf field (results.map (.thunk grade)) ::
        context)
      grade result)
    (safe : Safe (Surface.Derived.Declared.Term.sequenced grade field results arm) Measure.Set.univ)
    (armSafe : Safe arm Measure.Set.univ)
    (input : (environment (Surface.Derived.Declared.Term.partOf field
        (results.map (.thunk grade)) :: context)).Carrier) :
    meaning (Surface.Derived.Declared.Term.sequenced grade field results arm) safe input =
      Laws.bind grade
        (meaning (Surface.Derived.Declared.Term.forcePart grade field results)
          (forcePart_safe grade field results) input)
        (Hom.comp (meaning arm armSafe)
          (Space.pair (Hom.identity _) (Hom.constant _ _ input))) := by
  have bodySafe := seq_safe grade (forcePart_safe grade field results) armSafe
  rw [meaning_at _ safe]
  exact (thunkOn_apply
      (Surface.Derived.Declared.Term.seq grade
        (Surface.Derived.Declared.Term.forcePart grade field results) arm)
      safe bodySafe _).trans
    ((meaning_at _ bodySafe input).symm.trans
      (seq_apply grade _ _ bodySafe (forcePart_safe grade field results) armSafe input))

end Sequence

/-! ### Safety rules

A match, an alternative's selection and a computation fold's alternative are
definitions, so `safe` reads them by their heads and applies these rules, on
any region. The last arm is safe beside the region's environments, and a sum's
first arm and later arms on the environments its scrutinee's left and right
values select. Sequencing binds, and returning is safe where its value is. -/

section Safety

variable {result ty next : Syntax.Type.Ty} {rest : List Syntax.Type.Ty}

/-- The last arm's selection is safe where its value is and the arm is beside
the region's environments. -/
@[trust_claim, safe_rule] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.select_last_safe
    {arm : Syntax.Core.Val (ty :: context) result} {value : Syntax.Core.Val context ty}
    (valueSafe : Safe value region) (armSafe : Safe arm (region.extend ty)) :
    Safe ((Surface.Derived.Declared.Term.Arms.last arm).select value) region :=
  show Safe (Syntax.Core.Phrase.app (Syntax.Core.Phrase.lam arm) value) region from
    Safe.app (Safe.lamOn armSafe) valueSafe

/-- A selection among several arms is safe where its value is, the first arm
is at the value's left payloads, and the later arms' selection at its right
values. -/
@[trust_claim, safe_rule] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.Arms.select_cons_safe
    {arm : Syntax.Core.Val (ty :: context) result}
    {later : Surface.Derived.Declared.Term.Arms result
      (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest)}
    {value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (ty :: next :: rest))}
    (valueSafe : Safe value region)
    (armSafe : Safe arm (region.leftCases (meaningOn value region valueSafe)))
    (laterSafe : Safe (later.select (.var .head))
      (region.rightCases (meaningOn value region valueSafe))) :
    Safe ((Surface.Derived.Declared.Term.Arms.cons arm later).select value) region :=
  Safe.valueSumCasesOn valueSafe armSafe laterSafe

/-- The last computation arm's selection is safe where its value is and the
arm is beside the region's environments. -/
@[trust_claim, safe_rule] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.CodeArms.select_last_safe
    {grade : Syntax.Type.Grade} {arm : Syntax.Core.Code (ty :: context) grade result}
    {value : Syntax.Core.Val context ty} (valueSafe : Safe value region)
    (armSafe : Safe arm (region.extend ty)) :
    Safe ((Surface.Derived.Declared.Term.CodeArms.last arm).select value) region :=
  show Safe (Syntax.Core.Phrase.bind (Syntax.Core.Phrase.ret value) arm) region from
    bind_safe _ _ (Safe.ret valueSafe) armSafe

/-- A selection among several computation arms is safe where its value is, the
first arm is at the value's left payloads, and the later arms' selection at its
right values. -/
@[trust_claim, safe_rule] theorem _root_.RePPL.Ch.Surface.Derived.Declared.Term.CodeArms.select_cons_safe
    {grade : Syntax.Type.Grade} {arm : Syntax.Core.Code (ty :: context) grade result}
    {later : Surface.Derived.Declared.Term.CodeArms grade result
      (Syntax.Type.Ty.sumOf (next :: rest) :: context) (next :: rest)}
    {value : Syntax.Core.Val context (Syntax.Type.Ty.sumOf (ty :: next :: rest))}
    (valueSafe : Safe value region)
    (armSafe : Safe arm (region.leftCases (meaningOn value region valueSafe)))
    (laterSafe : Safe (later.select (.var .head))
      (region.rightCases (meaningOn value region valueSafe))) :
    Safe ((Surface.Derived.Declared.Term.CodeArms.cons arm later).select value) region :=
  Safe.sumCases valueSafe armSafe laterSafe

/-- A value match is safe where its arms' selection at its tree's root layer
is. -/
@[trust_claim, safe_rule] theorem cases_safe {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat}
    {tree : Syntax.Core.Val context (.data children fields sort)}
    {arms : Surface.Derived.Declared.Term.Arms result context
      (Surface.Derived.Declared.Term.parts fields (.data children fields) sort)}
    (selectSafe : Safe (arms.select (.unroll tree ⟨rfl⟩)) region) :
    Safe (Surface.Derived.Declared.Term.cases tree arms) region :=
  selectSafe

/-- A computation match is safe where its arms' selection at its tree's root
layer is. -/
@[trust_claim, safe_rule] theorem casesCode_safe {children : Syntax.Type.Children}
    {fields : Syntax.Type.Fields children} {sort : Nat} {grade : Syntax.Type.Grade}
    {tree : Syntax.Core.Val context (.data children fields sort)}
    {arms : Surface.Derived.Declared.Term.CodeArms grade result context
      (Surface.Derived.Declared.Term.parts fields (.data children fields) sort)}
    (selectSafe : Safe (arms.select (.unroll tree ⟨rfl⟩)) region) :
    Safe (Surface.Derived.Declared.Term.casesCode tree arms) region :=
  selectSafe

/-- Sequencing is safe where its source is and its body is beside the source's
values. -/
@[trust_claim, safe_rule] theorem seq_safe_on {first : Syntax.Type.Ty} (grade : Syntax.Type.Grade)
    {source : Syntax.Core.Code context grade first}
    {body : Syntax.Core.Code (first :: context) grade result}
    (sourceSafe : Safe source region) (bodySafe : Safe body (region.extend first)) :
    Safe (Surface.Derived.Declared.Term.seq grade source body) region := by
  cases grade <;> exact bind_safe _ _ sourceSafe bodySafe

/-- A value returned at either grade is safe where the value is. -/
@[trust_claim, safe_rule] theorem give_safe_on (grade : Syntax.Type.Grade)
    {value : Syntax.Core.Val context ty} (valueSafe : Safe value region) :
    Safe (Surface.Derived.Declared.Term.give grade value) region := by
  cases grade
  · exact Safe.ret valueSafe
  · exact Safe.lift (Safe.ret valueSafe)

/-- A computation fold's alternative is safe where its code is beside the part
of its children's results: forcing the children is safe everywhere. -/
@[trust_claim, safe_rule] theorem sequenced_safe_on (grade : Syntax.Type.Grade)
    (field : Syntax.Type.Ty) (results : List Syntax.Type.Ty)
    {region : Region
      (Surface.Derived.Declared.Term.partOf field (results.map (.thunk grade)) :: context)}
    {arm : Syntax.Core.Code
      (Surface.Derived.Declared.Term.partOf field results ::
        Surface.Derived.Declared.Term.partOf field (results.map (.thunk grade)) :: context)
      grade result}
    (armSafe : Safe arm (region.extend (Surface.Derived.Declared.Term.partOf field results))) :
    Safe (Surface.Derived.Declared.Term.sequenced grade field results arm) region :=
  Safe.thunk (seq_safe_on grade
    (safe_restrict _ (fun _ _ => trivial) (forcePart_safe grade field results)) armSafe)

end Safety

end RePPL.Ch.Meaning.Declared.Combinators
