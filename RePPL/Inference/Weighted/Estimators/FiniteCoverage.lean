module

public import RePPL.Inference.Weighted.Estimators.Coverage
public import RePPL.Inference.Exact.Plan
public import RePPL.Ch.Exact.Representation.Law
public import Probability.Measure.Integral.Density.Zero
meta import Trust.Claim

@[expose] public section

/-! # Finite discrete coverage producers

A finite discrete outcome type has an explicit finite list of all values in
every base. When every parameter in context also ranges over finite discrete
types, evaluating a pure density value under `Exact.Core.base` with `Check`
and checking positivity at each inhabitant certifies `Covered` for any model
kernel; comparing zero points against a model density certifies subset coverage.
-/

set_option autoImplicit false

namespace RePPL.Inference.Weighted.Estimators.FiniteCoverage

open Probability.Measure Probability.Measure.Real Probability.Real Probability.Real.Construction
open Ch Ch.Syntax.Core Ch.Syntax.Type Ch.Carrier.Base Ch.Syntax Ch.Carrier.Space
open Ch.Exact RePPL.Inference.Weighted.Estimators.Coverage RePPL.Inference.Exact.Plan

/-- Evidence that a type has a finite discrete enumeration shared across bases. -/
inductive FiniteDiscrete : Ty → Type where
  | unit : FiniteDiscrete .unit
  | bool : FiniteDiscrete .bool
  | index (shape : Shape) : FiniteDiscrete (.index shape)
  | product {left right : Ty} :
      FiniteDiscrete left → FiniteDiscrete right → FiniteDiscrete (.product left right)
  | sum {left right : Ty} :
      FiniteDiscrete left → FiniteDiscrete right → FiniteDiscrete (.sum left right)

namespace FiniteDiscrete

/-- Infer finite discrete evidence from a Church type. -/
def infer : (ty : Ty) → Option (FiniteDiscrete ty)
  | .unit => some .unit
  | .bool => some .bool
  | .index shape => some (.index shape)
  | .product left right => do return .product (← infer left) (← infer right)
  | .sum left right => do return .sum (← infer left) (← infer right)
  | _ => none

/-- A finite discrete type is first-order. -/
theorem firstOrder : {ty : Ty} → FiniteDiscrete ty → FirstOrder ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .index shape => .index shape
  | _, .product left right => .product left.firstOrder right.firstOrder
  | _, .sum left right => .sum left.firstOrder right.firstOrder

/-- Every inhabitant of a finite discrete type, computed independently of real carriers. -/
def elements (base : Base) : {ty : Ty} → FiniteDiscrete ty → List (ty.denote base)
  | _, .unit => [()]
  | _, .bool => [false, true]
  | _, .index shape => Shape.enumerate shape
  | _, .product left right =>
      (left.elements base).flatMap fun first =>
        (right.elements base).map fun second => (first, second)
  | _, .sum left right =>
      (left.elements base).map Sum.inl ++ (right.elements base).map Sum.inr

theorem embed_surjective :
    {ty : Ty} → (finite : FiniteDiscrete ty) → (value : ty.denote Carrier.Base.base) →
      ∃ exact ∈ finite.elements Exact.Core.base,
        Representation.embed finite.firstOrder exact = value
  | _, .unit, () => ⟨(), List.mem_singleton_self _, rfl⟩
  | _, .bool, value => by
      cases value
      · exact ⟨false, by simp [elements], rfl⟩
      · exact ⟨true, by simp [elements], rfl⟩
  | _, .index shape, value => ⟨value, Shape.mem_enumerate shape value, rfl⟩
  | _, .product left right, value => by
      obtain ⟨first, firstIn, firstEq⟩ := embed_surjective left value.1
      obtain ⟨second, secondIn, secondEq⟩ := embed_surjective right value.2
      exact ⟨(first, second),
        List.mem_flatMap.mpr ⟨first, firstIn, List.mem_map.mpr ⟨second, secondIn, rfl⟩⟩,
        Prod.ext firstEq secondEq⟩
  | _, .sum left right, .inl value => by
      obtain ⟨first, firstIn, firstEq⟩ := embed_surjective left value
      exact ⟨.inl first, List.mem_append_left _ (List.mem_map_of_mem firstIn),
        congrArg Sum.inl firstEq⟩
  | _, .sum left right, .inr value => by
      obtain ⟨second, secondIn, secondEq⟩ := embed_surjective right value
      exact ⟨.inr second, List.mem_append_right _ (List.mem_map_of_mem secondIn),
        congrArg Sum.inr secondEq⟩

end FiniteDiscrete

/-- Evidence that every binder in a context has a finite discrete type. -/
inductive FiniteContext : Ctx → Type where
  | nil : FiniteContext []
  | cons {ty : Ty} {context : Ctx} :
      FiniteDiscrete ty → FiniteContext context → FiniteContext (ty :: context)

namespace FiniteContext

/-- Infer finite context evidence from a context of types. -/
def infer : (context : Ctx) → Option (FiniteContext context)
  | [] => some .nil
  | ty :: rest => do return .cons (← FiniteDiscrete.infer ty) (← infer rest)

/-- First-order context interpretation induced by finite discrete types. -/
theorem firstOrder : {context : Ctx} → FiniteContext context → FirstOrderContext context
  | _, .nil => True.intro
  | _, .cons head tail => ⟨head.firstOrder, tail.firstOrder⟩

/-- Every environment over a finite context in the exact evaluator base. -/
def elements : {context : Ctx} → FiniteContext context → List (Env Exact.Core.base context)
  | _, .nil => [()]
  | _, .cons head tail =>
      (head.elements Exact.Core.base).flatMap fun first =>
        tail.elements.map fun rest => (first, rest)

theorem embedEnv_surjective :
    {context : Ctx} → (fctx : FiniteContext context) → (input : Env Carrier.Base.base context) →
      ∃ exact ∈ fctx.elements, Representation.embedEnv fctx.firstOrder exact = input
  | _, .nil, () => ⟨(), List.mem_singleton_self _, rfl⟩
  | _, .cons head tail, (first, rest) => by
      obtain ⟨exactHead, headIn, headEq⟩ := head.embed_surjective first
      obtain ⟨exactTail, tailIn, tailEq⟩ := embedEnv_surjective tail rest
      exact ⟨(exactHead, exactTail),
        List.mem_flatMap.mpr ⟨exactHead, headIn, List.mem_map.mpr ⟨exactTail, tailIn, rfl⟩⟩,
        Prod.ext headEq tailEq⟩

end FiniteContext

def entryPositive {context : Ctx} (density : Val context (.real .nonneg))
    (pure : Core.Pure density) (input : Env Exact.Core.base context) : Bool :=
  Exact.Check.accepts density pure input &&
    match Exact.Term.NNTerm.positive? (density.eval Exact.Core.base pure input) with
    | some true => true
    | _ => false

def entryCovered {context : Ctx} (target proposal : Val context (.real .nonneg))
    (targetPure : Core.Pure target) (proposalPure : Core.Pure proposal)
    (input : Env Exact.Core.base context) : Bool :=
  Exact.Check.accepts proposal proposalPure input &&
    match Exact.Term.NNTerm.positive? (proposal.eval Exact.Core.base proposalPure input) with
    | some true => true
    | _ =>
        Exact.Check.accepts target targetPure input &&
          match Exact.Term.NNTerm.positive? (target.eval Exact.Core.base targetPure input) with
          | some false => true
          | _ => false

/-- Decides whether a pure nonnegative value is accepted by `Check` and positive
on every environment over a finite discrete context. -/
def allPositive {context : Ctx} (fctx : FiniteContext context)
    (density : Val context (.real .nonneg)) (pure : Core.Pure density) : Bool :=
  fctx.elements.all (entryPositive density pure)

/-- Decides whether at every finite environment either `proposal` is positive or
`target` is zero, both accepted by `Check`. -/
def allCovered {context : Ctx} (fctx : FiniteContext context)
    (target proposal : Val context (.real .nonneg))
    (targetPure : Core.Pure target) (proposalPure : Core.Pure proposal) : Bool :=
  fctx.elements.all (entryCovered target proposal targetPure proposalPure)

/-- The first finite environment where `allPositive` fails, if any. -/
def firstNonpositive? {context : Ctx} (fctx : FiniteContext context)
    (density : Val context (.real .nonneg)) (pure : Core.Pure density) :
    Option (Env Exact.Core.base context) :=
  fctx.elements.find? fun input => !entryPositive density pure input

/-- The first finite environment where `allCovered` fails, if any. -/
def firstUncovered? {context : Ctx} (fctx : FiniteContext context)
    (target proposal : Val context (.real .nonneg))
    (targetPure : Core.Pure target) (proposalPure : Core.Pure proposal) :
    Option (Env Exact.Core.base context) :=
  fctx.elements.find? fun input => !entryCovered target proposal targetPure proposalPure input

private theorem eval_pos_of_exact {context : Ctx} {density : Val context (.real .nonneg)}
    {pure : Core.Pure density} {exact : Env Exact.Core.base context}
    {raw : Env Carrier.Base.base context}
    (represented : Representation.EnvRepresents context exact (Exact.Check.EnvCert.trusted context) raw)
    (accepted : Exact.Check.accepts density pure exact = true)
    (positive : Exact.Term.NNTerm.positive? (density.eval Exact.Core.base pure exact) = some true) :
    density.eval Carrier.Base.base pure raw ≠ NNReal.zero := by
  have rep := Representation.Law.eval_represents_trusted density pure exact raw represented accepted
  have exactPos := (Exact.Term.NNTerm.positive?_sound positive).mp rfl
  intro isZero
  change density.eval Carrier.Base.base pure raw =
      ⟨(density.eval Exact.Core.base pure exact).val.denote,
        (density.eval Exact.Core.base pure exact).property⟩ at rep
  have eqZero : (density.eval Exact.Core.base pure exact).val.denote = Dedekind.zero := by
    have valEq := congrArg NNReal.toReal (rep.symm.trans isZero)
    exact valEq
  change Dedekind.lt Dedekind.zero (density.eval Exact.Core.base pure exact).val.denote at exactPos
  rw [eqZero] at exactPos
  exact Dedekind.lt_irrefl Dedekind.zero exactPos

private theorem eval_zero_of_exact {context : Ctx} {density : Val context (.real .nonneg)}
    {pure : Core.Pure density} {exact : Env Exact.Core.base context}
    {raw : Env Carrier.Base.base context}
    (represented : Representation.EnvRepresents context exact (Exact.Check.EnvCert.trusted context) raw)
    (accepted : Exact.Check.accepts density pure exact = true)
    (nonpos : Exact.Term.NNTerm.positive? (density.eval Exact.Core.base pure exact) = some false) :
    density.eval Carrier.Base.base pure raw = NNReal.zero := by
  have rep := Representation.Law.eval_represents_trusted density pure exact raw represented accepted
  have notPos : ¬Dedekind.lt Dedekind.zero (density.eval Exact.Core.base pure exact).val.denote := by
    intro ltZero
    have eqTrue := (Exact.Term.NNTerm.positive?_sound nonpos).mpr ltZero
    cases eqTrue
  have nonneg : Dedekind.le Dedekind.zero (density.eval Exact.Core.base pure exact).val.denote :=
    (density.eval Exact.Core.base pure exact).property
  have zeroDenote : (density.eval Exact.Core.base pure exact).val.denote = Dedekind.zero := by
    rcases Dedekind.lt_trichotomy Dedekind.zero (density.eval Exact.Core.base pure exact).val.denote with
      below | eq | above
    · exact absurd below notPos
    · exact eq.symm
    · exact absurd nonneg (Dedekind.not_le_of_lt above)
  change density.eval Carrier.Base.base pure raw =
      ⟨(density.eval Exact.Core.base pure exact).val.denote,
        (density.eval Exact.Core.base pure exact).property⟩ at rep
  apply NNReal.ext
  have valEq := congrArg NNReal.toReal rep
  exact valEq.trans zeroDenote

private theorem covered_at_entry {context : Ctx} {target proposal : Val context (.real .nonneg)}
    {targetPure : Core.Pure target} {proposalPure : Core.Pure proposal}
    {exact : Env Exact.Core.base context} {raw : Env Carrier.Base.base context}
    (represented : Representation.EnvRepresents context exact (Exact.Check.EnvCert.trusted context) raw)
    (covered : entryCovered target proposal targetPure proposalPure exact = true)
    (proposalZero : proposal.eval Carrier.Base.base proposalPure raw = NNReal.zero) :
    target.eval Carrier.Base.base targetPure raw = NNReal.zero := by
  unfold entryCovered at covered
  rw [Bool.and_eq_true] at covered
  obtain ⟨proposalAccepted, branch⟩ := covered
  cases proposalPos : Exact.Term.NNTerm.positive? (proposal.eval Exact.Core.base proposalPure exact) with
  | some flag =>
      cases flag with
      | true => exact False.elim (eval_pos_of_exact represented proposalAccepted proposalPos proposalZero)
      | false =>
          simp only [proposalPos, Bool.and_eq_true] at branch
          obtain ⟨targetAccepted, targetBranch⟩ := branch
          cases targetPos : Exact.Term.NNTerm.positive? (target.eval Exact.Core.base targetPure exact) with
          | some targetFlag =>
              cases targetFlag with
              | false => exact eval_zero_of_exact represented targetAccepted targetPos
              | true => simp [targetPos] at targetBranch
          | none => simp [targetPos] at targetBranch
  | none =>
      simp only [proposalPos, Bool.and_eq_true] at branch
      obtain ⟨targetAccepted, targetBranch⟩ := branch
      cases targetPos : Exact.Term.NNTerm.positive? (target.eval Exact.Core.base targetPure exact) with
      | some targetFlag =>
          cases targetFlag with
          | false => exact eval_zero_of_exact represented targetAccepted targetPos
          | true => simp [targetPos] at targetBranch
      | none => simp [targetPos] at targetBranch

/-- A Church density over a finite discrete result and finite discrete
parameter context whose value is accepted and strictly positive at every
inhabitant covers any model kernel. -/
@[trust_claim] theorem covered_of_finite_positive
    {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {grade : Grade} {proposal : Code context grade ty} {baseReference : Kernel source result.space}
    (kernel : Kernel source result.space)
    (proposalDensity : ChurchDensityAnswer source environment result encode
      measurable grade proposal baseReference)
    (finite : FiniteDiscrete ty)
    (fctx : FiniteContext context)
    (accepted :
      allPositive (FiniteContext.cons finite fctx) proposalDensity.exhibit.value
        proposalDensity.exhibit.evidence.pure = true) :
    Covered kernel proposalDensity.witness := by
  intro input
  apply Measure.ae_of_forall
  intro output zero
  obtain ⟨exactEnv, exactIn, exactEq⟩ :=
    (FiniteContext.cons finite fctx).embedEnv_surjective (output, encode input)
  have represented :=
    Representation.envRepresents_embedEnv (FiniteContext.cons finite fctx).firstOrder exactEnv
  rw [exactEq] at represented
  have entry := (List.all_eq_true.mp accepted) exactEnv exactIn
  unfold entryPositive at entry
  rw [Bool.and_eq_true] at entry
  obtain ⟨proposalAccepted, branch⟩ := entry
  cases proposalPos :
      Exact.Term.NNTerm.positive?
        (proposalDensity.exhibit.value.eval Exact.Core.base proposalDensity.exhibit.evidence.pure
          exactEnv) with
  | some flag =>
      cases flag with
      | true =>
          have neZero := eval_pos_of_exact represented proposalAccepted proposalPos
          exact neZero (ENNReal.finite.inj ((proposalDensity.realization input output).trans zero))
      | false => simp [proposalPos] at branch
  | none => simp [proposalPos] at branch

/-- A target kernel represented by a Church density over a finite discrete
result and finite discrete parameter context is covered by a proposal density
whenever every inhabitant with zero proposal density also has zero target
density. -/
@[trust_claim] theorem covered_of_finite_subset
    {α : Type} {source : Space α} {context : Ctx} {ty : Ty}
    {environment : FirstOrderContext context} {result : FirstOrder ty}
    {encode : α → Env base context} {measurable : MeasurableMap source environment.space encode}
    {targetGrade proposalGrade : Grade} {model : Code context targetGrade ty}
    {proposal : Code context proposalGrade ty}
    {reference : Kernel source result.space}
    (kernel : Kernel source result.space)
    (targetDensity : ChurchDensityAnswer source environment result encode
      measurable targetGrade model reference)
    (proposalDensity : ChurchDensityAnswer source environment result encode
      measurable proposalGrade proposal reference)
    (kernelEq : ∀ input,
      kernel input = familyView source environment result encode measurable targetDensity.target input)
    (finite : FiniteDiscrete ty)
    (fctx : FiniteContext context)
    (accepted :
      allCovered (FiniteContext.cons finite fctx)
        targetDensity.exhibit.value proposalDensity.exhibit.value
        targetDensity.exhibit.evidence.pure proposalDensity.exhibit.evidence.pure = true) :
    Covered kernel proposalDensity.witness := by
  intro input
  have slice := Kernel.jointly_measurable_slice proposalDensity.satisfaction.1 input
  have vanishing := slice.eq_set (ENNRealMeasurable.constant result.space ENNReal.zero)
  have null : (kernel input)
      (fun point => proposalDensity.witness input point = ENNReal.zero) = ENNReal.zero := by
    rw [kernelEq input, targetDensity.satisfaction.2 input,
      Measure.withDensity_apply_eq_zero_iff
        (Kernel.jointly_measurable_slice targetDensity.satisfaction.1 input) vanishing]
    apply (reference input).null_empty.mono
    intro output member
    obtain ⟨exactEnv, exactIn, exactEq⟩ :=
      (FiniteContext.cons finite fctx).embedEnv_surjective (output, encode input)
    have represented :=
      Representation.envRepresents_embedEnv (FiniteContext.cons finite fctx).firstOrder exactEnv
    rw [exactEq] at represented
    have proposalZero :
        proposalDensity.exhibit.value.eval Carrier.Base.base
          proposalDensity.exhibit.evidence.pure (output, encode input) = NNReal.zero :=
      ENNReal.finite.inj ((proposalDensity.realization input output).trans member.1)
    have targetZero :
        targetDensity.exhibit.value.eval Carrier.Base.base
          targetDensity.exhibit.evidence.pure (output, encode input) = NNReal.zero :=
      covered_at_entry represented ((List.all_eq_true.mp accepted) exactEnv exactIn) proposalZero
    have witnessZero : targetDensity.witness input output = ENNReal.zero := by
      rw [← targetDensity.realization input output]
      exact congrArg ENNReal.finite targetZero
    exact member.2 witnessZero
  apply Measure.NullSet.mono null
  intro point failure
  exact Classical.byContradiction fun nonzero => failure nonzero

end RePPL.Inference.Weighted.Estimators.FiniteCoverage