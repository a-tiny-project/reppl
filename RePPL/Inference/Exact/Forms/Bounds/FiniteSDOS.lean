module

import RePPL.Ch.Surface.Notation
import RePPL.Ch.Syntax.EvalSimp
public import RePPL.Ch.Syntax.Binding.Call
public import RePPL.Ch.Syntax.Core
public import RePPL.Ch.Surface.Derived.WeightQuotient
public import RePPL.Ch.Surface.Literal
public import RePPL.Distributions.Prelude.Categorical
public import RePPL.Inference.Core.Bounds
public import RePPL.Inference.Exact.Forms.Bounds
public import Probability.Analysis.Categorical
public import Probability.Real.Grind
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Inference.Exact.Forms.Bounds.SDOS

open RePPL.Ch RePPL.Ch.Syntax.Type.Domain RePPL.Ch.Syntax.Type

/-- Single-draw Symmetric Divergence from Observed Samples (SDOS) program: draws
`(z, x)` from `joint`, draws an alternative `z'` from `proposal x`, and returns
`logRatio x z - logRatio x z'`. Any observation-dependent normalizer `log Z(x)`
cancels pointwise on every draw. -/
ch def sample over context {latent observed : Ty}
    (joint : Thunk (Prob (latent × observed)))
    (proposal : observed → Thunk (Prob latent))
    (logRatio : observed → latent → ℝ) ⊢ Prob ℝ := do
  let pair ← force joint
  let alternative ← force (proposal pair.2)
  return logRatio pair.2 pair.1 - logRatio pair.2 alternative

/-- `count` independent SDOS replicates via `vmap`. -/
ch def replicates over context {count : Nat} {latent observed : Ty}
    (joint : Thunk (Prob (latent × observed)))
    (proposal : observed → Thunk (Prob latent))
    (logRatio : observed → latent → ℝ) ⊢ Prob (ℝ^[count]) :=
  vmap (tabulate fun (i : Fin [count]) => ()) fun (u : Unit) =>
    RePPL.Inference.Exact.Forms.Bounds.SDOS.sample joint proposal logRatio

/-- Mean of a vector of real samples divided by a positive count. -/
ch def average over context {count : Nat}
    (values : ℝ^[count]) (divisor : ℝ>0) ⊢ ℝ :=
  sum values / divisor

/-- Positive rational literal representing a nonzero sample count. -/
def countData (count : Nat) [NeZero count] : RatIn .positive :=
  Surface.Literal.positive count 1 (Nat.pos_of_neZero count) (by decide)

/-- Church positive real constant for a nonzero sample count. -/
ch def countValue over context {count : Nat} [NeZero count] ⊢ ℝ>0 :=
  countData count

/-- `count`-replicate Monte Carlo SDOS mean estimator. -/
ch def estimateMean over context {count : Nat} [NeZero count] {latent observed : Ty}
    (joint : Thunk (Prob (latent × observed)))
    (proposal : observed → Thunk (Prob latent))
    (logRatio : observed → latent → ℝ) ⊢ Prob ℝ := do
  let values ← replicates (count := count) joint proposal logRatio
  return average values (countValue (count := count))

end RePPL.Inference.Exact.Forms.Bounds.SDOS

namespace RePPL.Inference.Exact.Forms.Bounds.FiniteSDOS

open RePPL.Ch
open RePPL.Distributions.Prelude.Categorical

/-- Guarded logarithm on nonnegative weights: returns `0` at zero and `log w`
at positive `w`. -/
ch def guardedLog over context (weight : ℝ≥0) ⊢ ℝ :=
  match toPositive? weight with
  | inl outside => 0
  | inr positive => log positive

/-- Positivity predicate on nonnegative weights. -/
ch def positive over context (weight : ℝ≥0) ⊢ 𝔹 :=
  match toPositive? weight with
  | inl outside => false
  | inr inside => true

/-- Row sums (observation marginals) of a finite joint weight table. -/
ch def marginals over context {observations latents : Nat}
    (joint : (ℝ≥0^[latents])^[observations]) ⊢ ℝ≥0^[observations] :=
  tabulate fun (x : Fin [observations]) => sum joint[x]

/-- Validity guard for finite SDOS tables: requires positive total joint mass
and, on every active observation row (`sum joint[x] > 0`), positive proposal row
mass and exact mutual support (`joint[x][z] > 0 ↔ proposal[x][z] > 0`). Dormant
rows (`sum joint[x] = 0`) are ignored. -/
ch def valid over context {observations latents : Nat}
    (joint : (ℝ≥0^[latents])^[observations])
    (proposal : (ℝ≥0^[latents])^[observations]) ⊢ 𝔹 :=
  positive (sum (marginals joint)) &&
    !(0 < sum (tabulate fun (x : Fin [observations]) =>
      if 0 < sum joint[x] then
        if positive (sum proposal[x]) then
          sum (tabulate fun (z : Fin [latents]) =>
            if 0 < joint[x][z] then
              if 0 < proposal[x][z] then (0 : ℝ≥0) else 1
            else if 0 < proposal[x][z] then (1 : ℝ≥0) else 0)
        else (1 : ℝ≥0)
      else (0 : ℝ≥0)))

/-- Joint `(latent, observed)` draw from a finite joint weight table. -/
ch def jointDraw over context {observations latents : Nat}
    [NeZero observations] [NeZero latents]
    (joint : (ℝ≥0^[latents])^[observations]) ⊢
    Prob (Fin [latents] × Fin [observations]) := do
  let observed ← categorical (marginals joint)
  let latent ← categorical joint[observed]
  return (latent, observed)

/-- Unchecked single trial returning `((z, x), z')` drawn from the finite joint
and conditional proposal tables. -/
ch def trialUnchecked over context {observations latents : Nat}
    [NeZero observations] [NeZero latents]
    (joint : (ℝ≥0^[latents])^[observations])
    (proposal : (ℝ≥0^[latents])^[observations]) ⊢
    Prob ((Fin [latents] × Fin [observations]) × Fin [latents]) := do
  let pair ← jointDraw joint
  let alternative ← categorical proposal[pair.2]
  return (pair, alternative)

/-- Unnormalized log-ratio `log joint[x][z] - log proposal[x][z]` for a cell. -/
ch def logRatio over context {observations latents : Nat}
    (joint : (ℝ≥0^[latents])^[observations])
    (proposal : (ℝ≥0^[latents])^[observations])
    (observed : Fin [observations]) (latent : Fin [latents]) ⊢ ℝ :=
  guardedLog joint[observed][latent] - guardedLog proposal[observed][latent]

/-- Unchecked single-draw finite SDOS program returning a real sample. -/
ch def sampleUnchecked over context {observations latents : Nat}
    [NeZero observations] [NeZero latents]
    (joint : (ℝ≥0^[latents])^[observations])
    (proposal : (ℝ≥0^[latents])^[observations]) ⊢ Prob ℝ := do
  let draw ← trialUnchecked joint proposal
  return logRatio joint proposal draw.1.2 draw.1.1 - logRatio joint proposal draw.1.2 draw.2

/-- Guarded single-draw finite SDOS program returning `inr value` on valid
tables and refusing without consuming randomness (`inl ()`, semantically `+∞`)
on invalid tables. -/
ch def sample over context {observations latents : Nat}
    [NeZero observations] [NeZero latents]
    (tables : (ℝ≥0^[latents])^[observations] × (ℝ≥0^[latents])^[observations]) ⊢
    Prob (Unit ⊕ ℝ) := do
  if valid tables.1 tables.2 then
    let value ← sampleUnchecked tables.1 tables.2
    return inr value
  else return inl ()

/-- Guarded `count`-replicate Monte Carlo finite SDOS estimator returning
`inr mean` on valid tables and `inl ()` on invalid tables. -/
ch def estimate over context {observations latents count : Nat}
    [NeZero observations] [NeZero latents] [NeZero count]
    (tables : (ℝ≥0^[latents])^[observations] × (ℝ≥0^[latents])^[observations]) ⊢
    Prob (Unit ⊕ ℝ) := do
  if valid tables.1 tables.2 then
    let values ← vmap (tabulate fun (i : Fin [count]) => ()) fun (u : Unit) =>
      sampleUnchecked tables.1 tables.2
    return inr (SDOS.average values (SDOS.countValue (count := count)))
  else return inl ()

/-- Safe nonnegative quotient returning `0` at zero denominator. -/
ch def quotient over context (numerator : ℝ≥0) (denominator : ℝ≥0) ⊢ ℝ≥0 :=
  Syntax.Core.Code.weightQuotient numerator Syntax.Binding.Renaming.id denominator

/-- Closed-form exact expected Jeffreys divergence of a valid finite table pair. -/
ch def expectedUnchecked over context {observations latents : Nat}
    (joint : (ℝ≥0^[latents])^[observations])
    (proposal : (ℝ≥0^[latents])^[observations]) ⊢ ℝ :=
  sum (tabulate fun (x : Fin [observations]) =>
    sum (tabulate fun (z : Fin [latents]) =>
      (toReal (quotient joint[x][z] (sum (marginals joint))) -
        toReal (quotient (sum joint[x]) (sum (marginals joint))) *
          toReal (quotient proposal[x][z] (sum proposal[x]))) *
      (guardedLog joint[x][z] - guardedLog proposal[x][z])))

/-- Guarded exact expected Jeffreys divergence returning `inl ()` on invalid
tables and `inr expectedUnchecked` on valid tables. -/
ch def expected over context {observations latents : Nat}
    (tables : (ℝ≥0^[latents])^[observations] × (ℝ≥0^[latents])^[observations]) ⊢
    Unit ⊕ ℝ :=
  if valid tables.1 tables.2 then inr (expectedUnchecked tables.1 tables.2) else inl ()

section Certification

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Forms.Bounds
open RePPL.Inference.Exact.Forms.MonteCarlo
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open Probability.Analysis.Logarithm
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Carrier.Base
open RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Space RePPL.Ch.Meaning.Space
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

variable {observations latents : Nat} [NeZero observations] [NeZero latents]

/-- Row sum of a finite joint or proposal weight table. -/
noncomputable def rowSum
    (table : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (x : Shape.Index [observations]) : NNReal :=
  laneTotal latents (table x)

/-- Total mass of a finite weight table across all observations and latents. -/
noncomputable def totalSum
    (table : Shape.Index [observations] → Shape.Index [latents] → NNReal) : NNReal :=
  laneTotal observations (rowSum table)

/-- Semantic validity contract matching `FiniteSDOS.valid`: positive total joint
mass, and on every active observation row (`rowSum joint x ≠ 0`), positive
proposal row mass and exact mutual support (`joint x z ≠ 0 ↔ proposal x z ≠ 0`). -/
@[trust_claim] def ValidTables
    (joint proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal) : Prop :=
  totalSum joint ≠ NNReal.zero ∧
    ∀ x : Shape.Index [observations], rowSum joint x ≠ NNReal.zero →
      rowSum proposal x ≠ NNReal.zero ∧
        ∀ z : Shape.Index [latents], (joint x z ≠ NNReal.zero ↔ proposal x z ≠ NNReal.zero)

/-- Semantic observation marginal law of a finite joint weight table. -/
noncomputable def marginalLaw
    (joint : Shape.Index [observations] → Shape.Index [latents] → NNReal) :
    Measure (Space.discrete (Shape.Index [observations])) :=
  laneDraw observations (rowSum joint)

/-- Semantic conditional posterior kernel of a finite joint weight table. -/
noncomputable def posteriorKernel
    (joint : Shape.Index [observations] → Shape.Index [latents] → NNReal) :
    Kernel (Space.discrete (Shape.Index [observations]))
      (Space.discrete (Shape.Index [latents])) where
  toFun x := laneDraw latents (joint x)
  measurable := fun {_} _ =>
    ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)

/-- Semantic conditional proposal kernel of a finite proposal weight table. -/
noncomputable def proposalKernel
    (proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal) :
    Kernel (Space.discrete (Shape.Index [observations]))
      (Space.discrete (Shape.Index [latents])) where
  toFun x := laneDraw latents (proposal x)
  measurable := fun {_} _ =>
    ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _)

private theorem listSum_real_add {α : Type} (l : List α) (f g : α → Carrier) :
    Dedekind.add (Dedekind.additiveLaws.listSum (l.map f))
      (Dedekind.additiveLaws.listSum (l.map g)) =
    Dedekind.additiveLaws.listSum (l.map fun a => Dedekind.add (f a) (g a)) :=
  (Dedekind.additiveLaws.listSum_map_add l f g).symm

/-- Every subset of a product of two discrete spaces whose first factor is
enumerated by a finite list is measurable in the product σ-algebra. -/
private theorem discrete_prod_measurable {α β : Type}
    (enumA : List α) (allA : ∀ a, a ∈ enumA) (E : Set (α × β)) :
    (Space.product (Space.discrete α) (Space.discrete β)).Measurable E := by
  have listMeas : ∀ (l : List α),
      (Space.product (Space.discrete α) (Space.discrete β)).Measurable
        (fun p : α × β => p.1 ∈ l ∧ E p) := by
    intro l
    induction l with
    | nil =>
        have hEmp : (fun p : α × β => p.1 ∈ ([] : List α) ∧ E p) = Set.empty :=
          Set.ext fun _ => ⟨fun h => (by cases h.1), False.elim⟩
        rw [hEmp]
        exact (Space.product _ _).empty
    | cons a tl ih =>
        have rect : (Space.product (Space.discrete α) (Space.discrete β)).Measurable
            (Set.inter (Set.preimage Prod.fst (fun x : α => x = a))
              (Set.preimage Prod.snd (fun b : β => E (a, b)))) :=
          (Space.product _ _).inter
            (Space.first_measurable _ _ (Space.discrete_measurable _))
            (Space.second_measurable _ _ (Space.discrete_measurable _))
        have hUn : (fun p : α × β => p.1 ∈ (a :: tl) ∧ E p) =
            Set.union
              (Set.inter (Set.preimage Prod.fst (fun x : α => x = a))
                (Set.preimage Prod.snd (fun b : β => E (a, b))))
              (fun p : α × β => p.1 ∈ tl ∧ E p) := by
          refine Set.ext fun p => ?_
          constructor
          · intro ⟨hMem, hE⟩
            cases hMem with
            | head => exact Or.inl ⟨rfl, hE⟩
            | tail _ hIn => exact Or.inr ⟨hIn, hE⟩
          · intro h
            rcases h with ⟨rfl, hE⟩ | ⟨hIn, hE⟩
            · exact ⟨.head _, hE⟩
            · exact ⟨.tail _ hIn, hE⟩
        rw [hUn]
        exact (Space.product _ _).union rect ih
  have eqAll : E = fun p : α × β => p.1 ∈ enumA ∧ E p :=
    Set.ext fun p => ⟨fun h => ⟨allA p.1, h⟩, And.right⟩
  rw [eqAll]
  exact listMeas enumA

private theorem discrete_prod_from_measurable {α β γ : Type} {sp : Space γ}
    (enumA : List α) (allA : ∀ a, a ∈ enumA) (f : α × β → γ) :
    MeasurableMap (Space.product (Space.discrete α) (Space.discrete β)) sp f :=
  fun _ => discrete_prod_measurable enumA allA _

private theorem discrete_triple_measurable {α β γ : Type}
    (enumA : List α) (allA : ∀ a, a ∈ enumA)
    (enumB : List β) (allB : ∀ b, b ∈ enumB) (E : Set ((α × β) × γ)) :
    (Space.product (Space.product (Space.discrete α) (Space.discrete β))
      (Space.discrete γ)).Measurable E := by
  let allAB : List (α × β) := enumA.flatMap fun a => enumB.map fun b => (a, b)
  have memAB : ∀ p : α × β, p ∈ allAB := fun p =>
    List.mem_flatMap.mpr ⟨p.1, allA p.1, List.mem_map.mpr ⟨p.2, allB p.2, rfl⟩⟩
  have listMeas : ∀ (l : List (α × β)),
      (Space.product (Space.product (Space.discrete α) (Space.discrete β))
        (Space.discrete γ)).Measurable (fun t : (α × β) × γ => t.1 ∈ l ∧ E t) := by
    intro l
    induction l with
    | nil =>
        have hEmp : (fun t : (α × β) × γ => t.1 ∈ ([] : List (α × β)) ∧ E t) = Set.empty :=
          Set.ext fun _ => ⟨fun h => (by cases h.1), False.elim⟩
        rw [hEmp]
        exact (Space.product _ _).empty
    | cons p0 tl ih =>
        have rect : (Space.product (Space.product (Space.discrete α) (Space.discrete β))
              (Space.discrete γ)).Measurable
            (Set.inter (Set.preimage Prod.fst (fun p : α × β => p = p0))
              (Set.preimage Prod.snd (fun c : γ => E (p0, c)))) :=
          (Space.product _ _).inter
            (Space.first_measurable _ _ (discrete_prod_measurable enumA allA _))
            (Space.second_measurable _ _ (Space.discrete_measurable _))
        have hUn : (fun t : (α × β) × γ => t.1 ∈ (p0 :: tl) ∧ E t) =
            Set.union
              (Set.inter (Set.preimage Prod.fst (fun p : α × β => p = p0))
                (Set.preimage Prod.snd (fun c : γ => E (p0, c))))
              (fun t : (α × β) × γ => t.1 ∈ tl ∧ E t) := by
          refine Set.ext fun t => ?_
          constructor
          · intro ⟨hMem, hE⟩
            cases hMem with
            | head => exact Or.inl ⟨rfl, hE⟩
            | tail _ hIn => exact Or.inr ⟨hIn, hE⟩
          · intro h
            rcases h with ⟨rfl, hE⟩ | ⟨hIn, hE⟩
            · exact ⟨.head _, hE⟩
            · exact ⟨.tail _ hIn, hE⟩
        rw [hUn]
        exact (Space.product _ _).union rect ih
  have eqAll : E = fun t : (α × β) × γ => t.1 ∈ allAB ∧ E t :=
    Set.ext fun t => ⟨fun h => ⟨memAB t.1, h⟩, And.right⟩
  rw [eqAll]
  exact listMeas allAB

@[trust_claim] theorem discrete_triple_from_measurable {α β γ δ : Type} {sp : Space δ}
    (enumA : List α) (allA : ∀ a, a ∈ enumA)
    (enumB : List β) (allB : ∀ b, b ∈ enumB) (f : (α × β) × γ → δ) :
    MeasurableMap
      (Space.product (Space.product (Space.discrete α) (Space.discrete β)) (Space.discrete γ))
      sp f :=
  fun _ => discrete_triple_measurable enumA allA enumB allB _

omit [NeZero observations] in
@[trust_claim] theorem posteriorKernel_isProbability
    (joint : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (x : Shape.Index [observations]) :
    Measure.IsProbability (posteriorKernel joint x) :=
  laneDraw_markov latents (joint x)

omit [NeZero observations] in
@[trust_claim] theorem proposalKernel_isProbability
    (proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (x : Shape.Index [observations]) :
    Measure.IsProbability (proposalKernel proposal x) :=
  laneDraw_markov latents (proposal x)

/-- Semantic finite joint law on `Lat × Obs` matching `FiniteSDOS.jointDraw`. -/
noncomputable def jointLaw
    (joint : Shape.Index [observations] → Shape.Index [latents] → NNReal) :
    Measure (Space.product (Space.discrete (Shape.Index [latents]))
      (Space.discrete (Shape.Index [observations]))) :=
  ((marginalLaw joint).semiproduct (posteriorKernel joint)
    (Kernel.IsSFinite.ofMarkov (posteriorKernel_isProbability joint))).map
    Prod.swap (Space.swap_measurable _ _)

/-- Pointwise unnormalized log-ratio `log joint[x][z] - log proposal[x][z]`. -/
noncomputable def cellLogRatio
    (joint proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (x : Shape.Index [observations]) (z : Shape.Index [latents]) : Carrier :=
  Dedekind.sub (logIntegral (joint x z).toReal) (logIntegral (proposal x z).toReal)

/-- Exact closed-form expected Jeffreys value matching `FiniteSDOS.expectedUnchecked`. -/
noncomputable def expectedValue
    (joint proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal) : Carrier :=
  Dedekind.additiveLaws.listSum ((Shape.enumerate [observations]).map fun x =>
    Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
      Dedekind.mul
        (Dedekind.sub (NNReal.div (joint x z) (totalSum joint)).toReal
          (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal
            (NNReal.div (proposal x z) (rowSum proposal x)).toReal))
        (cellLogRatio joint proposal x z)))

/-- Counting measure over `Shape.Index [latents]`. -/
private noncomputable def countingLatents :
    Measure (Space.discrete (Shape.Index [latents])) :=
  Measure.listSum ((Shape.enumerate [latents]).map fun z =>
    Measure.dirac (Space.discrete (Shape.Index [latents])) z)

omit [NeZero observations] [NeZero latents] in
private theorem categorical_isDensity_counting
    (weights : Shape.Index [latents] → NNReal) :
    Measure.IsDensity (categorical (Shape.enumerate [latents]) weights)
      (countingLatents (latents := latents))
      (categoricalShare (Shape.enumerate [latents]) weights) := by
  rw [Measure.IsDensity]
  apply Measure.ext
  intro E _
  rw [categorical_apply, Measure.withDensity_apply _ _ (Space.discrete_measurable E),
    ← lintegral_indicator _ _ (Space.discrete_measurable E),
    countingLatents, lintegral_listSum, List.map_map]
  apply congrArg ENNReal.additiveLaws.listSum
  apply List.map_congr_left
  intro z _
  dsimp only [Function.comp_def]
  rw [lintegral_dirac _ _
      (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))]
  by_cases hz : E z
  · rw [ennrealIndicator_of_mem hz,
      Measure.dirac_apply_of_mem _ _ (Space.discrete_measurable E) hz, ENNReal.mul_one]
  · rw [ennrealIndicator_of_not_mem hz,
      Measure.dirac_apply_of_not_mem _ _ (Space.discrete_measurable E) hz, ENNReal.mul_zero]

private theorem categorical_ac_of_support_iff
    {w₁ w₂ : Shape.Index [latents] → NNReal}
    (pos₂ : laneTotal latents w₂ ≠ NNReal.zero)
    (supp : ∀ z, w₁ z ≠ NNReal.zero → w₂ z ≠ NNReal.zero) :
    Measure.AbsolutelyContinuous
      (categorical (Shape.enumerate [latents]) w₁)
      (categorical (Shape.enumerate [latents]) w₂) := by
  intro E _ hZero
  rw [categorical_apply] at hZero ⊢
  have allZero : ∀ x ∈ (Shape.enumerate [latents]).map (fun z =>
      ENNReal.mul (categoricalShare (Shape.enumerate [latents]) w₂ z)
        (Measure.dirac (Space.discrete _) z E)), x = ENNReal.zero := by
    have listEqZero : ∀ (l : List ENNReal), ENNReal.additiveLaws.listSum l = ENNReal.zero →
        ∀ a ∈ l, a = ENNReal.zero := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
          intro hSum a ha
          change ENNReal.add hd (ENNReal.additiveLaws.listSum tl) = ENNReal.zero at hSum
          have hHd : hd = ENNReal.zero := by
            have hLe := ENNReal.add_le_add_left (ENNReal.zero_le (ENNReal.additiveLaws.listSum tl)) hd
            rw [ENNReal.add_zero, hSum] at hLe
            exact ENNReal.eq_zero_of_le_zero hLe
          have hTl : ENNReal.additiveLaws.listSum tl = ENNReal.zero := by
            have hLe := ENNReal.add_le_add_right (ENNReal.zero_le hd) (ENNReal.additiveLaws.listSum tl)
            rw [ENNReal.zero_add, hSum] at hLe
            exact ENNReal.eq_zero_of_le_zero hLe
          cases ha with
          | head => exact hHd
          | tail _ hMem => exact ih hTl a hMem
    exact listEqZero _ hZero
  have termZero : ∀ z ∈ Shape.enumerate [latents],
      ENNReal.mul (categoricalShare (Shape.enumerate [latents]) w₁ z)
        (Measure.dirac (Space.discrete _) z E) = ENNReal.zero := by
    intro z hz
    by_cases hw1 : w₁ z = NNReal.zero
    · unfold categoricalShare
      rw [hw1, NNReal.zero_div]
      exact ENNReal.zero_mul _
    · have hw2 : w₂ z ≠ NNReal.zero := supp z hw1
      have h2 := allZero _ (List.mem_map_of_mem hz)
      have share2Ne : categoricalShare (Shape.enumerate [latents]) w₂ z ≠ ENNReal.zero := by
        intro h0
        have div0 : NNReal.div (w₂ z) (laneTotal latents w₂) = NNReal.zero :=
          ENNReal.finite_injective h0
        have hMul := congrArg (fun v => NNReal.mul v (laneTotal latents w₂)) div0
        rw [NNReal.div_mul_cancel _ pos₂, NNReal.zero_mul] at hMul
        exact hw2 hMul
      have dirac0 : Measure.dirac (Space.discrete _) z E = ENNReal.zero :=
        (ENNReal.mul_eq_zero_iff.mp h2).resolve_left share2Ne
      rw [dirac0, ENNReal.mul_zero]
  have sumZero : ∀ (l : List (Shape.Index [latents])) (f : Shape.Index [latents] → ENNReal),
      (∀ z ∈ l, f z = ENNReal.zero) → ENNReal.additiveLaws.listSum (l.map f) = ENNReal.zero := by
    intro l f hf
    induction l with
    | nil => rfl
    | cons hd tl ih =>
        show ENNReal.add (f hd) (ENNReal.additiveLaws.listSum (tl.map f)) = ENNReal.zero
        rw [hf hd (.head _), ih (fun z hz => hf z (.tail _ hz)), ENNReal.add_zero]
  exact sumZero _ _ termZero

omit [NeZero observations] in
private theorem row_zero_entries_of_rowSum_zero
    {table : Shape.Index [observations] → Shape.Index [latents] → NNReal}
    {x : Shape.Index [observations]} (h0 : rowSum table x = NNReal.zero)
    (z : Shape.Index [latents]) : table x z = NNReal.zero := by
  have listZero : ∀ (l : List (Shape.Index [latents])),
      NNReal.additiveLaws.listSum (l.map (table x)) = NNReal.zero →
      ∀ z ∈ l, table x z = NNReal.zero := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons hd tl ih =>
        intro hSum z hz
        obtain ⟨hHd, hTl⟩ := NNReal.add_eq_zero_iff.mp hSum
        cases hz with
        | head => exact hHd
        | tail _ hIn => exact ih hTl z hIn
  exact listZero (Shape.enumerate [latents]) h0 z (Shape.mem_enumerate [latents] z)

omit [NeZero observations] in
private theorem row_fiber_jeffreys_eq_sdos
    {joint proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal}
    {x : Shape.Index [observations]}
    (hRowJ : rowSum joint x ≠ NNReal.zero)
    (hRowQ : rowSum proposal x ≠ NNReal.zero)
    (hSupp : ∀ z, joint x z ≠ NNReal.zero ↔ proposal x z ≠ NNReal.zero) :
    let e₁ := Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
      Dedekind.mul (NNReal.div (joint x z) (rowSum joint x)).toReal
        (cellLogRatio joint proposal x z))
    let e₂ := Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
      Dedekind.mul (NNReal.div (proposal x z) (rowSum proposal x)).toReal
        (cellLogRatio joint proposal x z))
    Divergence.jeffreys (posteriorKernel joint x) (proposalKernel proposal x) =
        ENNReal.ofReal (Dedekind.sub e₁ e₂) ∧
      Dedekind.le zero (Dedekind.sub e₁ e₂) := by
  intro e₁ e₂
  have hPostEq : posteriorKernel joint x = categorical (Shape.enumerate [latents]) (joint x) :=
    laneDraw_positive latents (joint x) hRowJ
  have hPropEq : proposalKernel proposal x = categorical (Shape.enumerate [latents]) (proposal x) :=
    laneDraw_positive latents (proposal x) hRowQ
  rw [hPostEq, hPropEq]
  have hProbJ : Measure.IsProbability (categorical (Shape.enumerate [latents]) (joint x)) :=
    categorical_isProbability (Shape.enumerate [latents]) hRowJ
  have hProbQ : Measure.IsProbability (categorical (Shape.enumerate [latents]) (proposal x)) :=
    categorical_isProbability (Shape.enumerate [latents]) hRowQ
  have hAC1 : Measure.AbsolutelyContinuous
      (categorical (Shape.enumerate [latents]) (joint x))
      (categorical (Shape.enumerate [latents]) (proposal x)) :=
    categorical_ac_of_support_iff hRowQ (fun z h => (hSupp z).mp h)
  have hAC2 : Measure.AbsolutelyContinuous
      (categorical (Shape.enumerate [latents]) (proposal x))
      (categorical (Shape.enumerate [latents]) (joint x)) :=
    categorical_ac_of_support_iff hRowJ (fun z h => (hSupp z).mpr h)
  let c : Carrier := Dedekind.sub (logIntegral (rowSum joint x).toReal)
    (logIntegral (rowSum proposal x).toReal)
  have rJPos : Dedekind.lt zero (rowSum joint x).toReal := (NNReal.zero_lt_iff_ne_zero _).mpr hRowJ
  have rQPos : Dedekind.lt zero (rowSum proposal x).toReal := (NNReal.zero_lt_iff_ne_zero _).mpr hRowQ
  have int1Raw : HasRealIntegral (categorical (Shape.enumerate [latents]) (joint x))
      (cellLogRatio joint proposal x) e₁ :=
    hasRealIntegral_categorical (Shape.enumerate [latents]) (joint x) (cellLogRatio joint proposal x)
  have int2Raw : HasRealIntegral (categorical (Shape.enumerate [latents]) (proposal x))
      (cellLogRatio joint proposal x) e₂ :=
    hasRealIntegral_categorical (Shape.enumerate [latents]) (proposal x) (cellLogRatio joint proposal x)
  have aePosJ : (categorical (Shape.enumerate [latents]) (joint x)).AE
      (fun z => joint x z ≠ NNReal.zero) := by
    have zeroNull : categorical (Shape.enumerate [latents]) (joint x)
        (fun z => joint x z = NNReal.zero) = ENNReal.zero := by
      rw [categorical_apply]
      have sumZero : ∀ (l : List (Shape.Index [latents])) (f : Shape.Index [latents] → ENNReal),
          (∀ z ∈ l, f z = ENNReal.zero) → ENNReal.additiveLaws.listSum (l.map f) = ENNReal.zero := by
        intro l f hf
        induction l with
        | nil => rfl
        | cons hd tl ih =>
            show ENNReal.add (f hd) (ENNReal.additiveLaws.listSum (tl.map f)) = ENNReal.zero
            rw [hf hd (.head _), ih (fun z hz => hf z (.tail _ hz)), ENNReal.add_zero]
      refine sumZero _ _ fun z _ => ?_
      by_cases hz : joint x z = NNReal.zero
      · unfold categoricalShare
        rw [hz, NNReal.zero_div]
        exact ENNReal.zero_mul _
      · rw [Measure.dirac_apply_of_not_mem (Space.discrete _) z (Space.discrete_measurable _) hz,
          ENNReal.mul_zero]
    exact Measure.NullSet.mono zeroNull fun _ h => Classical.byContradiction h
  have aePosQ : (categorical (Shape.enumerate [latents]) (proposal x)).AE
      (fun z => joint x z ≠ NNReal.zero) := hAC2.ae aePosJ
  have agreeOnPos : ∀ z, joint x z ≠ NNReal.zero →
      cellLogRatio joint proposal x z =
        Dedekind.sub
          (Dedekind.add (logRatioReal (categoricalShare (Shape.enumerate [latents]) (joint x) z)) c)
          (logRatioReal (categoricalShare (Shape.enumerate [latents]) (proposal x) z)) := by
    intro z hzJ
    have hzQ : proposal x z ≠ NNReal.zero := (hSupp z).mp hzJ
    have jPos : Dedekind.lt zero (joint x z).toReal := (NNReal.zero_lt_iff_ne_zero _).mpr hzJ
    have qPos : Dedekind.lt zero (proposal x z).toReal := (NNReal.zero_lt_iff_ne_zero _).mpr hzQ
    show Dedekind.sub (logIntegral (joint x z).toReal) (logIntegral (proposal x z).toReal) =
      Dedekind.sub
        (Dedekind.add (logIntegral (NNReal.div (joint x z) (rowSum joint x)).toReal) c)
        (logIntegral (NNReal.div (proposal x z) (rowSum proposal x)).toReal)
    rw [NNReal.toReal_div, NNReal.toReal_div, div_eq_mul_inverse, div_eq_mul_inverse,
      log_mul (joint x z).toReal (Dedekind.inverse (rowSum joint x).toReal) jPos
        (inverse_of_positive_positive rJPos),
      log_mul (proposal x z).toReal (Dedekind.inverse (rowSum proposal x).toReal) qPos
        (inverse_of_positive_positive rQPos),
      log_inverse _ rJPos, log_inverse _ rQPos]
    dsimp only [c]
    real_grind
  have int1 : HasRealIntegral (categorical (Shape.enumerate [latents]) (joint x))
      (fun z => Dedekind.sub
        (Dedekind.add (logRatioReal (categoricalShare (Shape.enumerate [latents]) (joint x) z)) c)
        (logRatioReal (categoricalShare (Shape.enumerate [latents]) (proposal x) z))) e₁ :=
    int1Raw.congr_ae (MeasurableMap.from_discrete borel _) (aePosJ.mono agreeOnPos)
  have int2 : HasRealIntegral (categorical (Shape.enumerate [latents]) (proposal x))
      (fun z => Dedekind.sub
        (Dedekind.add (logRatioReal (categoricalShare (Shape.enumerate [latents]) (joint x) z)) c)
        (logRatioReal (categoricalShare (Shape.enumerate [latents]) (proposal x) z))) e₂ :=
    int2Raw.congr_ae (MeasurableMap.from_discrete borel _) (aePosQ.mono agreeOnPos)
  exact jeffreys_eq_sdos_expectation hProbJ hProbQ
    (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))
    (ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _))
    (categorical_isDensity_counting (joint x))
    (categorical_isDensity_counting (proposal x))
    hAC1 hAC2 c e₁ e₂ int1 int2

/-- Core exactness theorem for `FiniteSDOS`: on every valid finite table pair
`(joint, proposal)` (including sparse common support and arbitrary dormant
observation rows), the closed-form `expectedValue` equals the canonical
`jointJeffreysAgainst` divergence identically and is nonnegative. -/
@[trust_claim] theorem expectedValue_eq_jointJeffreys
    {joint proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal}
    (valid : ValidTables joint proposal) :
    jointJeffreysAgainst (jointLaw joint) (proposalKernel proposal)
        (Kernel.IsSFinite.ofMarkov (proposalKernel_isProbability proposal)) =
      ENNReal.ofReal (expectedValue joint proposal) ∧
      Dedekind.le zero (expectedValue joint proposal) := by
  obtain ⟨hTotalPos, hRows⟩ := valid
  have hMargEq : marginalLaw joint = categorical (Shape.enumerate [observations]) (rowSum joint) :=
    laneDraw_positive observations (rowSum joint) hTotalPos
  have hMargProb : Measure.IsProbability (marginalLaw joint) :=
    laneDraw_markov observations (rowSum joint)
  classical
  let effPost : Kernel (Space.discrete (Shape.Index [observations]))
      (Space.discrete (Shape.Index [latents])) :=
    { toFun := fun x => if rowSum joint x = NNReal.zero then proposalKernel proposal x
        else posteriorKernel joint x
      measurable := fun {_} _ =>
        ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _) }
  have hEffProb : ∀ x, Measure.IsProbability (effPost x) := fun x => by
    dsimp only [effPost]
    by_cases hx : rowSum joint x = NNReal.zero
    · rw [ite_eq_left hx]; exact laneDraw_markov latents (proposal x)
    · rw [ite_eq_right hx]; exact laneDraw_markov latents (joint x)
  have hPropProb : ∀ x, Measure.IsProbability (proposalKernel proposal x) :=
    fun x => laneDraw_markov latents (proposal x)
  have disintEff : (jointLaw joint).map Prod.swap (Space.swap_measurable _ _) =
      (marginalLaw joint).semiproduct effPost (Kernel.IsSFinite.ofMarkov hEffProb) := by
    unfold jointLaw
    rw [Measure.map_comp _ Prod.swap Prod.swap
      (Space.swap_measurable _ _) (Space.swap_measurable _ _)]
    have swapSwap : (fun value : Shape.Index [observations] × Shape.Index [latents] =>
        value.swap.swap) = id := funext fun p => rfl
    have idEq : (((marginalLaw joint).semiproduct (posteriorKernel joint)
          (Kernel.IsSFinite.ofMarkov (posteriorKernel_isProbability joint))).map
          (fun value => value.swap.swap)
          (MeasurableMap.comp
            (Space.swap_measurable _ _)
            (Space.swap_measurable _ _))) =
        (marginalLaw joint).semiproduct (posteriorKernel joint)
          (Kernel.IsSFinite.ofMarkov (posteriorKernel_isProbability joint)) :=
      (Measure.map_congr_function _ _ (MeasurableMap.identity _) swapSwap).trans (Measure.map_id _)
    rw [idEq]
    apply Measure.ext
    intro E hE
    rw [Measure.semiproduct_apply _ _ _ hE, Measure.semiproduct_apply _ _ _ hE, hMargEq,
      lintegral_categorical, lintegral_categorical]
    apply congrArg ENNReal.additiveLaws.listSum
    apply List.map_congr_left
    intro x _
    by_cases hx : rowSum joint x = NNReal.zero
    · unfold categoricalShare
      rw [hx, NNReal.zero_div]
      change ENNReal.mul ENNReal.zero _ = ENNReal.mul ENNReal.zero _
      rw [ENNReal.zero_mul, ENNReal.zero_mul]
    · dsimp only [effPost]
      rw [ite_eq_right hx]
  have dPQ : Kernel.RadonNikodymDerivative effPost (proposalKernel proposal) := by
    have acAll : ∀ x, Measure.AbsolutelyContinuous (effPost x) (proposalKernel proposal x) := by
      intro x
      dsimp only [effPost]
      by_cases hx : rowSum joint x = NNReal.zero
      · rw [ite_eq_left hx]; exact Measure.AbsolutelyContinuous.refl _
      · rw [ite_eq_right hx]
        obtain ⟨hRowQ, hSupp⟩ := hRows x hx
        rw [show posteriorKernel joint x = categorical (Shape.enumerate [latents]) (joint x) from
            laneDraw_positive latents (joint x) hx,
          show proposalKernel proposal x = categorical (Shape.enumerate [latents]) (proposal x) from
            laneDraw_positive latents (proposal x) hRowQ]
        exact categorical_ac_of_support_iff hRowQ (fun z h => (hSupp z).mp h)
    refine ⟨fun x z =>
        (Measure.RadonNikodymDerivative.ofFinite (hEffProb x).to_finite (hPropProb x).to_finite
          (acAll x)).density z, ?_, fun x =>
        (Measure.RadonNikodymDerivative.ofFinite (hEffProb x).to_finite (hPropProb x).to_finite
          (acAll x)).reconstruct⟩
    exact ENNRealMeasurable.of_measurableMap
      (discrete_prod_from_measurable (Shape.enumerate [observations])
        (Shape.mem_enumerate [observations]) _)
  have dQP : Kernel.RadonNikodymDerivative (proposalKernel proposal) effPost := by
    have acAll : ∀ x, Measure.AbsolutelyContinuous (proposalKernel proposal x) (effPost x) := by
      intro x
      dsimp only [effPost]
      by_cases hx : rowSum joint x = NNReal.zero
      · rw [ite_eq_left hx]; exact Measure.AbsolutelyContinuous.refl _
      · rw [ite_eq_right hx]
        obtain ⟨hRowQ, hSupp⟩ := hRows x hx
        rw [show posteriorKernel joint x = categorical (Shape.enumerate [latents]) (joint x) from
            laneDraw_positive latents (joint x) hx,
          show proposalKernel proposal x = categorical (Shape.enumerate [latents]) (proposal x) from
            laneDraw_positive latents (proposal x) hRowQ]
        exact categorical_ac_of_support_iff hx (fun z h => (hSupp z).mpr h)
    refine ⟨fun x z =>
        (Measure.RadonNikodymDerivative.ofFinite (hPropProb x).to_finite (hEffProb x).to_finite
          (acAll x)).density z, ?_, fun x =>
        (Measure.RadonNikodymDerivative.ofFinite (hPropProb x).to_finite (hEffProb x).to_finite
          (acAll x)).reconstruct⟩
    exact ENNRealMeasurable.of_measurableMap
      (discrete_prod_from_measurable (Shape.enumerate [observations])
        (Shape.mem_enumerate [observations]) _)
  rw [jointJeffreysAgainst_eq_expectedJeffreys hMargProb hEffProb hPropProb disintEff dPQ dQP]
  unfold Divergence.expectedJeffreys
  rw [hMargEq, lintegral_categorical]
  let rowContrib : Shape.Index [observations] → Carrier := fun x =>
    Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
      Dedekind.mul
        (Dedekind.sub (NNReal.div (joint x z) (totalSum joint)).toReal
          (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal
            (NNReal.div (proposal x z) (rowSum proposal x)).toReal))
        (cellLogRatio joint proposal x z))
  have rowFact : ∀ x : Shape.Index [observations],
      ENNReal.mul (categoricalShare (Shape.enumerate [observations]) (rowSum joint) x)
          (Divergence.jeffreys (effPost x) (proposalKernel proposal x)) =
        ENNReal.ofReal (rowContrib x) ∧ Dedekind.le zero (rowContrib x) := by
    intro x
    by_cases hx : rowSum joint x = NNReal.zero
    · have contribZero : rowContrib x = zero := by
        dsimp only [rowContrib]
        have zeroTerm : ∀ z ∈ Shape.enumerate [latents],
            Dedekind.mul
              (Dedekind.sub (NNReal.div (joint x z) (totalSum joint)).toReal
                (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal
                  (NNReal.div (proposal x z) (rowSum proposal x)).toReal))
              (cellLogRatio joint proposal x z) = zero := by
          intro z _
          rw [row_zero_entries_of_rowSum_zero hx z, hx, NNReal.zero_div, NNReal.toReal_zero]
          real_grind
        have sumZero : ∀ (l : List (Shape.Index [latents])) (f : Shape.Index [latents] → Carrier),
            (∀ z ∈ l, f z = zero) → Dedekind.additiveLaws.listSum (l.map f) = zero := by
          intro l f hf
          induction l with
          | nil => rfl
          | cons hd tl ih =>
              show Dedekind.add (f hd) (Dedekind.additiveLaws.listSum (tl.map f)) = zero
              rw [hf hd (.head _), ih (fun z hz => hf z (.tail _ hz)), Dedekind.add_zero]
        exact sumZero _ _ zeroTerm
      rw [contribZero, ENNReal.ofReal_zero]
      refine ⟨?_, Dedekind.le_refl zero⟩
      unfold categoricalShare
      rw [hx, NNReal.zero_div]
      exact ENNReal.zero_mul _
    · obtain ⟨hRowQ, hSupp⟩ := hRows x hx
      have hEffX : effPost x = posteriorKernel joint x := by
        dsimp only [effPost]; rw [ite_eq_right hx]
      rw [hEffX]
      obtain ⟨jEq, diffNonneg⟩ := row_fiber_jeffreys_eq_sdos hx hRowQ hSupp
      let e₁ := Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
        Dedekind.mul (NNReal.div (joint x z) (rowSum joint x)).toReal
          (cellLogRatio joint proposal x z))
      let e₂ := Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
        Dedekind.mul (NNReal.div (proposal x z) (rowSum proposal x)).toReal
          (cellLogRatio joint proposal x z))
      have contribEq : rowContrib x =
          Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal (Dedekind.sub e₁ e₂) := by
        dsimp only [rowContrib, e₁, e₂]
        rw [Dedekind.mul_sub,
          Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws
            (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal)
            (Dedekind.mul_zero _) (Dedekind.mul_add _),
          Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws
            (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal)
            (Dedekind.mul_zero _) (Dedekind.mul_add _),
          Dedekind.sub_eq_add_neg,
          Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws
            Dedekind.neg Dedekind.neg_zero Dedekind.neg_add,
          listSum_real_add]
        apply congrArg Dedekind.additiveLaws.listSum
        apply List.map_congr_left
        intro z _
        have divFactor : (NNReal.div (joint x z) (totalSum joint)).toReal =
            Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal
              (NNReal.div (joint x z) (rowSum joint x)).toReal := by
          have rJNe : (rowSum joint x).toReal ≠ zero :=
            (positive_iff_nonnegative_and_nonzero.mp ((NNReal.zero_lt_iff_ne_zero _).mpr hx)).2
          rw [NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_div,
            div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
          calc
            Dedekind.mul (joint x z).toReal (Dedekind.inverse (totalSum joint).toReal) =
                Dedekind.mul (Dedekind.mul (rowSum joint x).toReal
                  (Dedekind.inverse (rowSum joint x).toReal))
                  (Dedekind.mul (joint x z).toReal (Dedekind.inverse (totalSum joint).toReal)) := by
              rw [Dedekind.mul_inverse_cancel rJNe, Dedekind.one_mul]
            _ = Dedekind.mul (Dedekind.mul (rowSum joint x).toReal
                  (Dedekind.inverse (totalSum joint).toReal))
                (Dedekind.mul (joint x z).toReal (Dedekind.inverse (rowSum joint x).toReal)) := by
              real_grind
        rw [divFactor]
        real_grind
      have contribNonneg : Dedekind.le zero (rowContrib x) := by
        rw [contribEq]
        exact Dedekind.mul_nonnegative (NNReal.div _ _).property diffNonneg
      refine ⟨?_, contribNonneg⟩
      rw [jEq, contribEq]
      unfold categoricalShare
      change ENNReal.mul (ENNReal.finite _) (ENNReal.finite _) = ENNReal.finite _
      rw [ENNReal.finite_mul_finite]
      apply congrArg ENNReal.finite
      apply NNReal.ext
      rw [NNReal.toReal_mul, NNReal.toReal_ofReal diffNonneg]
      exact (NNReal.toReal_ofReal
        (Dedekind.mul_nonnegative (NNReal.div (rowSum joint x) (totalSum joint)).property diffNonneg)).symm
  have listBridge : ∀ (l : List (Shape.Index [observations])),
      ENNReal.additiveLaws.listSum (l.map fun x =>
        ENNReal.mul (categoricalShare (Shape.enumerate [observations]) (rowSum joint) x)
          (Divergence.jeffreys (effPost x) (proposalKernel proposal x))) =
        ENNReal.ofReal (Dedekind.additiveLaws.listSum (l.map rowContrib)) ∧
      Dedekind.le zero (Dedekind.additiveLaws.listSum (l.map rowContrib)) := by
    intro l
    induction l with
    | nil =>
        exact ⟨ENNReal.ofReal_zero.symm, Dedekind.le_refl zero⟩
    | cons hd tl ih =>
        obtain ⟨hHdEq, hHdNn⟩ := rowFact hd
        obtain ⟨hTlEq, hTlNn⟩ := ih
        refine ⟨?_, Dedekind.add_nonnegative hHdNn hTlNn⟩
        show ENNReal.add _ _ = ENNReal.ofReal (Dedekind.add _ _)
        dsimp only
        rw [hHdEq, hTlEq, ENNReal.ofReal_add hHdNn hTlNn]
  exact listBridge (Shape.enumerate [observations])

/-- Exact single-draw unbiasedness of the finite SDOS trial distribution on
valid tables: drawing `x ~ marginalLaw`, `z ~ posteriorKernel x`, and
`z' ~ proposalKernel x` and evaluating `cellLogRatio x z - cellLogRatio x z'`
has certified signed integral equal to `expectedValue joint proposal` (and hence
equals `jointJeffreysAgainst`). -/
@[trust_claim] theorem finiteSDOS_trial_unbiased_of_valid
    {joint proposal : Shape.Index [observations] → Shape.Index [latents] → NNReal}
    (valid : ValidTables joint proposal) :
    let trialMeasure : Measure (Space.product
        (Space.product (Space.discrete (Shape.Index [latents]))
          (Space.discrete (Shape.Index [observations])))
        (Space.discrete (Shape.Index [latents]))) :=
      (jointLaw joint).semiproduct
        ((proposalKernel proposal).precomp Prod.snd (Space.second_measurable _ _))
        (Kernel.IsSFinite.ofMarkov fun p => laneDraw_markov latents (proposal p.2))
    HasRealIntegral trialMeasure
      (fun draw => Dedekind.sub (cellLogRatio joint proposal draw.1.2 draw.1.1)
        (cellLogRatio joint proposal draw.1.2 draw.2))
      (expectedValue joint proposal) := by
  intro trialMeasure
  obtain ⟨hTotalPos, hRows⟩ := valid
  have hMargEq : marginalLaw joint = categorical (Shape.enumerate [observations]) (rowSum joint) :=
    laneDraw_positive observations (rowSum joint) hTotalPos
  let stepKernel : Kernel (Space.discrete (Shape.Index [observations]))
      (Space.product (Space.discrete (Shape.Index [latents]))
        (Space.discrete (Shape.Index [latents]))) :=
    { toFun := fun x => Measure.prod (posteriorKernel joint x) (proposalKernel proposal x)
        (Measure.SFinite.ofFinite (laneDraw_markov latents (proposal x)).to_finite)
      measurable := fun {_} _ =>
        ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _) }
  let stepProb : ∀ x, Measure.IsProbability (stepKernel x) := fun x => by
    constructor
    rw [Measure.prod_apply _ _ _ (Space.product _ _).univ]
    have oneFn : (fun z : Shape.Index [latents] =>
        proposalKernel proposal x (Set.preimage (fun z' => (z, z')) Set.univ)) =
        fun _ => ENNReal.one := funext fun _ => (proposalKernel_isProbability proposal x).univ_eq_one
    rw [oneFn, lintegral_const, (posteriorKernel_isProbability joint x).univ_eq_one, ENNReal.one_mul]
  let packedMeasure := (marginalLaw joint).semiproduct stepKernel (Kernel.IsSFinite.ofMarkov stepProb)
  let unpack : Shape.Index [observations] × (Shape.Index [latents] × Shape.Index [latents]) →
      (Shape.Index [latents] × Shape.Index [observations]) × Shape.Index [latents] :=
    fun t => ((t.2.1, t.1), t.2.2)
  have unpackMeas : MeasurableMap
      (Space.product (Space.discrete (Shape.Index [observations]))
        (Space.product (Space.discrete (Shape.Index [latents]))
          (Space.discrete (Shape.Index [latents]))))
      (Space.product
        (Space.product (Space.discrete (Shape.Index [latents]))
          (Space.discrete (Shape.Index [observations])))
        (Space.discrete (Shape.Index [latents]))) unpack :=
    Space.pair_measurable
      (Space.pair_measurable
        (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
        (Space.first_measurable _ _))
      (MeasurableMap.comp (Space.second_measurable _ _) (Space.second_measurable _ _))
  have mapEq : packedMeasure.map unpack unpackMeas = trialMeasure := by
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply _ _ _ hE, Measure.semiproduct_apply _ _ _ (unpackMeas hE),
      Measure.semiproduct_apply _ _ _ hE]
    unfold jointLaw
    rw [lintegral_map _ _ (show MeasurableMap _ _ Prod.swap from Space.swap_measurable _ _)
        (ENNRealMeasurable.of_measurableMap
          (discrete_prod_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents]) _)),
      lintegral_semiproduct _ _ _
        (ENNRealMeasurable.of_measurableMap
          (discrete_prod_from_measurable (Shape.enumerate [observations])
            (Shape.mem_enumerate [observations]) _))]
    apply lintegral_congr
    intro x
    change Measure.prod (posteriorKernel joint x) (proposalKernel proposal x) _
        (Set.preimage (fun p => (x, p)) (Set.preimage unpack E)) =
      lintegral (posteriorKernel joint x) (fun z =>
        proposalKernel proposal x (Set.preimage (fun z' => ((z, x), z')) E))
    rw [Measure.prod_apply _ _ _
      (discrete_prod_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents]) _)]
    rfl
  let rowMean : Shape.Index [observations] → Carrier := fun x =>
    Dedekind.sub
      (Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
        Dedekind.mul (NNReal.div (joint x z) (rowSum joint x)).toReal
          (cellLogRatio joint proposal x z)))
      (Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z' =>
        Dedekind.mul (NNReal.div (proposal x z') (rowSum proposal x)).toReal
          (cellLogRatio joint proposal x z')))
  have packedInt : HasRealIntegral packedMeasure
      (fun t => Dedekind.sub (cellLogRatio joint proposal t.1 t.2.1)
        (cellLogRatio joint proposal t.1 t.2.2))
      (expectedValue joint proposal) := by
    let f : Shape.Index [observations] × (Shape.Index [latents] × Shape.Index [latents]) → Carrier :=
      fun t => Dedekind.sub (cellLogRatio joint proposal t.1 t.2.1)
        (cellLogRatio joint proposal t.1 t.2.2)
    have fiberPosNeg : ∀ x : Shape.Index [observations], rowSum joint x ≠ NNReal.zero →
        HasRealIntegral (stepKernel x) (fun p => f (x, p)) (rowMean x) := by
      intro x hx
      obtain ⟨hRowQ, _⟩ := hRows x hx
      have hPostEq : posteriorKernel joint x = categorical (Shape.enumerate [latents]) (joint x) :=
        laneDraw_positive latents (joint x) hx
      have hPropEq : proposalKernel proposal x = categorical (Shape.enumerate [latents]) (proposal x) :=
        laneDraw_positive latents (proposal x) hRowQ
      have intZ : HasRealIntegral (stepKernel x) (fun p => cellLogRatio joint proposal x p.1)
          (Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z =>
            Dedekind.mul (NNReal.div (joint x z) (rowSum joint x)).toReal
              (cellLogRatio joint proposal x z))) := by
        have hFst := prod_map_fst (μ := posteriorKernel joint x)
          (hν := laneDraw_markov latents (proposal x))
        exact hasRealIntegral_comap_of_map_eq (Space.first_measurable _ _) hFst
          (hPostEq ▸ hasRealIntegral_categorical (Shape.enumerate [latents]) (joint x)
            (cellLogRatio joint proposal x))
      have intZ' : HasRealIntegral (stepKernel x) (fun p => cellLogRatio joint proposal x p.2)
          (Dedekind.additiveLaws.listSum ((Shape.enumerate [latents]).map fun z' =>
            Dedekind.mul (NNReal.div (proposal x z') (rowSum proposal x)).toReal
              (cellLogRatio joint proposal x z'))) := by
        have hSnd := prod_map_snd (hμ := laneDraw_markov latents (joint x))
          (hν := laneDraw_markov latents (proposal x))
        exact hasRealIntegral_comap_of_map_eq (Space.second_measurable _ _) hSnd
          (hPropEq ▸ hasRealIntegral_categorical (Shape.enumerate [latents]) (proposal x)
            (cellLogRatio joint proposal x))
      exact intZ.sub intZ'
    have fiberFin : ∀ x : Shape.Index [observations],
        ∃ posM negM : NNReal,
          lintegral (stepKernel x) (fun p => ENNReal.ofReal (f (x, p))) = ENNReal.finite posM ∧
          lintegral (stepKernel x) (fun p => ENNReal.ofReal (Dedekind.neg (f (x, p)))) =
            ENNReal.finite negM ∧
          (rowSum joint x ≠ NNReal.zero → Dedekind.sub posM.toReal negM.toReal = rowMean x) := by
      intro x
      by_cases hx : rowSum joint x = NNReal.zero
      · have hStepFin : Measure.IsProbability (stepKernel x) := stepProb x
        have bounded : ∃ B : Carrier, ∀ p, Dedekind.le (Dedekind.neg B) (f (x, p)) ∧
            Dedekind.le (f (x, p)) B := by
          let allPairs : List (Shape.Index [latents] × Shape.Index [latents]) :=
            (Shape.enumerate [latents]).flatMap fun z =>
              (Shape.enumerate [latents]).map fun z' => (z, z')
          let B : Carrier := allPairs.foldr (fun p acc =>
            Dedekind.add (Dedekind.add (NNReal.ofReal (f (x, p))).toReal
              (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal) acc) zero
          refine ⟨B, fun p => ?_⟩
          have memP : p ∈ allPairs :=
            List.mem_flatMap.mpr ⟨p.1, Shape.mem_enumerate _ p.1,
              List.mem_map.mpr ⟨p.2, Shape.mem_enumerate _ p.2, rfl⟩⟩
          have leFold : ∀ (l : List (Shape.Index [latents] × Shape.Index [latents])),
              p ∈ l →
              Dedekind.le (Dedekind.add (NNReal.ofReal (f (x, p))).toReal
                (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal)
                (l.foldr (fun q acc =>
                  Dedekind.add (Dedekind.add (NNReal.ofReal (f (x, q))).toReal
                    (NNReal.ofReal (Dedekind.neg (f (x, q)))).toReal) acc) zero) := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons hd tl ih =>
                intro hIn
                have tlNn : Dedekind.le zero (tl.foldr (fun q acc =>
                    Dedekind.add (Dedekind.add (NNReal.ofReal (f (x, q))).toReal
                      (NNReal.ofReal (Dedekind.neg (f (x, q)))).toReal) acc) zero) := by
                  clear ih hIn
                  induction tl with
                  | nil => exact Dedekind.le_refl zero
                  | cons a b ihb =>
                      exact Dedekind.add_nonnegative
                        (Dedekind.add_nonnegative (NNReal.ofReal _).property (NNReal.ofReal _).property)
                        ihb
                cases hIn with
                | head =>
                    dsimp only [List.foldr]
                    have h := (Dedekind.add_le_add_left_iff
                      (shift := Dedekind.add (NNReal.ofReal (f (x, p))).toReal
                        (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal)).mpr tlNn
                    rwa [Dedekind.add_zero] at h
                | tail _ hM =>
                    dsimp only [List.foldr]
                    have hih := ih hM
                    have hdn := Dedekind.add_nonnegative
                      (NNReal.ofReal (f (x, hd))).property
                      (NNReal.ofReal (Dedekind.neg (f (x, hd)))).property
                    have h := (Dedekind.add_le_add_right_iff
                      (shift := tl.foldr (fun q acc =>
                        Dedekind.add (Dedekind.add (NNReal.ofReal (f (x, q))).toReal
                          (NNReal.ofReal (Dedekind.neg (f (x, q)))).toReal) acc) zero)).mpr hdn
                    rw [Dedekind.zero_add] at h
                    exact Dedekind.le_trans hih h
          have hB := leFold allPairs memP
          have hDecomp := IntegralParts.scalar_decomposition (f (x, p))
          have pNn : Dedekind.le zero (NNReal.ofReal (f (x, p))).toReal :=
            (NNReal.ofReal (f (x, p))).property
          have nNn : Dedekind.le zero (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal :=
            (NNReal.ofReal (Dedekind.neg (f (x, p)))).property
          have negNLeN : Dedekind.le (Dedekind.neg (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal)
              (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal := by
            have h1 : Dedekind.le (Dedekind.neg (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal) zero := by
              simpa only [Dedekind.neg_zero] using Dedekind.neg_le_neg_iff.mpr nNn
            exact Dedekind.le_trans h1 nNn
          have negPLeP : Dedekind.le (Dedekind.neg (NNReal.ofReal (f (x, p))).toReal)
              (NNReal.ofReal (f (x, p))).toReal := by
            have h1 : Dedekind.le (Dedekind.neg (NNReal.ofReal (f (x, p))).toReal) zero := by
              simpa only [Dedekind.neg_zero] using Dedekind.neg_le_neg_iff.mpr pNn
            exact Dedekind.le_trans h1 pNn
          have hUpper : Dedekind.le (f (x, p)) B := by
            have hEq : f (x, p) = Dedekind.add (NNReal.ofReal (f (x, p))).toReal
                (Dedekind.neg (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal) :=
              hDecomp.trans (Dedekind.sub_eq_add_neg _ _)
            rw [hEq]
            exact Dedekind.le_trans (Dedekind.add_le_add_left_iff.mpr negNLeN) hB
          have hLower : Dedekind.le (Dedekind.neg B) (f (x, p)) := by
            have hNegLe : Dedekind.le (Dedekind.neg (f (x, p))) B := by
              have hNegEq : Dedekind.neg (f (x, p)) =
                  Dedekind.add (Dedekind.neg (NNReal.ofReal (f (x, p))).toReal)
                    (NNReal.ofReal (Dedekind.neg (f (x, p)))).toReal :=
                (congrArg Dedekind.neg hDecomp).trans (by
                  rw [Dedekind.sub_eq_add_neg, Dedekind.neg_add, Dedekind.neg_neg])
              rw [hNegEq]
              exact Dedekind.le_trans (Dedekind.add_le_add_right_iff.mpr negPLeP) hB
            simpa only [Dedekind.neg_neg] using Dedekind.neg_le_neg_iff.mpr hNegLe
          exact ⟨hLower, hUpper⟩
        obtain ⟨B, hB⟩ := bounded
        obtain ⟨v, hInt⟩ := hasRealIntegral_of_bounded hStepFin
          (discrete_prod_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents]) _)
          (fun p => (hB p).1) (fun p => (hB p).2)
        obtain ⟨_, posM, negM, hPos, hNeg, _⟩ := hasRealIntegral_iff_parts.mp hInt
        exact ⟨posM, negM, hPos, hNeg, fun hne => False.elim (hne hx)⟩
      · obtain ⟨_, posM, negM, hPos, hNeg, hVal⟩ := hasRealIntegral_iff_parts.mp (fiberPosNeg x hx)
        exact ⟨posM, negM, hPos, hNeg, fun _ => hVal.symm⟩
    classical
    let posF : Shape.Index [observations] → NNReal := fun x => Classical.choose (fiberFin x)
    let negF : Shape.Index [observations] → NNReal := fun x =>
      Classical.choose (Classical.choose_spec (fiberFin x))
    have hPosF : ∀ x, lintegral (stepKernel x) (fun p => ENNReal.ofReal (f (x, p))) =
        ENNReal.finite (posF x) :=
      fun x => (Classical.choose_spec (Classical.choose_spec (fiberFin x))).1
    have hNegF : ∀ x, lintegral (stepKernel x) (fun p => ENNReal.ofReal (Dedekind.neg (f (x, p)))) =
        ENNReal.finite (negF x) :=
      fun x => (Classical.choose_spec (Classical.choose_spec (fiberFin x))).2.1
    have hDiffF : ∀ x, rowSum joint x ≠ NNReal.zero →
        Dedekind.sub (posF x).toReal (negF x).toReal = rowMean x :=
      fun x => (Classical.choose_spec (Classical.choose_spec (fiberFin x))).2.2
    let totalPos : NNReal := NNReal.additiveLaws.listSum ((Shape.enumerate [observations]).map fun x =>
      NNReal.mul (NNReal.div (rowSum joint x) (totalSum joint)) (posF x))
    let totalNeg : NNReal := NNReal.additiveLaws.listSum ((Shape.enumerate [observations]).map fun x =>
      NNReal.mul (NNReal.div (rowSum joint x) (totalSum joint)) (negF x))
    have intPart : ∀ (g : Shape.Index [observations] ×
          (Shape.Index [latents] × Shape.Index [latents]) → ENNReal)
        (h : Shape.Index [observations] → NNReal),
        (∀ x, lintegral (stepKernel x) (fun p => g (x, p)) = ENNReal.finite (h x)) →
        lintegral packedMeasure g =
          ENNReal.finite (NNReal.additiveLaws.listSum ((Shape.enumerate [observations]).map fun x =>
            NNReal.mul (NNReal.div (rowSum joint x) (totalSum joint)) (h x))) := by
      intro g h hg
      rw [lintegral_semiproduct _ _ _
        (ENNRealMeasurable.of_measurableMap
          (fun _ => by
            let packSpace := Space.product (Space.discrete (Shape.Index [observations]))
              (Space.product (Space.discrete (Shape.Index [latents]))
                (Space.discrete (Shape.Index [latents])))
            have stepMeas : ∀ (E : Set (Shape.Index [observations] ×
                (Shape.Index [latents] × Shape.Index [latents]))), packSpace.Measurable E := by
              intro E
              have listM : ∀ (l : List (Shape.Index [observations])),
                  packSpace.Measurable (fun t => t.1 ∈ l ∧ E t) := by
                intro l
                induction l with
                | nil =>
                    have hE0 : (fun t => t.1 ∈ ([] : List (Shape.Index [observations])) ∧ E t) = Set.empty :=
                      Set.ext fun _ => ⟨fun h => (by cases h.1), False.elim⟩
                    rw [hE0]
                    exact packSpace.empty
                | cons a tl ih =>
                    have rect : packSpace.Measurable
                        (Set.inter (Set.preimage Prod.fst (fun x => x = a))
                          (Set.preimage Prod.snd (fun p => E (a, p)))) :=
                      packSpace.inter
                        (Space.first_measurable _ _ (Space.discrete_measurable _))
                        (Space.second_measurable _ _
                          (discrete_prod_measurable (Shape.enumerate [latents])
                            (Shape.mem_enumerate [latents]) _))
                    have hU : (fun t => t.1 ∈ (a :: tl) ∧ E t) =
                        Set.union
                          (Set.inter (Set.preimage Prod.fst (fun x => x = a))
                            (Set.preimage Prod.snd (fun p => E (a, p))))
                          (fun t => t.1 ∈ tl ∧ E t) := by
                      refine Set.ext fun t => ?_
                      constructor
                      · intro ⟨hm, he⟩
                        cases hm with
                        | head => exact Or.inl ⟨rfl, he⟩
                        | tail _ hi => exact Or.inr ⟨hi, he⟩
                      · intro h
                        rcases h with ⟨rfl, he⟩ | ⟨hi, he⟩
                        · exact ⟨.head _, he⟩
                        · exact ⟨.tail _ hi, he⟩
                    rw [hU]
                    exact packSpace.union rect ih
              have eqA : E = fun t => t.1 ∈ Shape.enumerate [observations] ∧ E t :=
                Set.ext fun t => ⟨fun h => ⟨Shape.mem_enumerate [observations] t.1, h⟩, And.right⟩
              rw [eqA]
              exact listM (Shape.enumerate [observations])
            exact stepMeas _)),
        hMargEq, lintegral_categorical,
        NNReal.additiveLaws.listSum_map_hom ENNReal.additiveLaws ENNReal.finite rfl (fun _ _ => rfl)]
      apply congrArg ENNReal.additiveLaws.listSum
      apply List.map_congr_left
      intro x _
      rw [hg x]
      exact (ENNReal.finite_mul_finite _ _).symm
    refine hasRealIntegral_iff_parts.mpr
      ⟨(fun _ => by
          let packSpace := Space.product (Space.discrete (Shape.Index [observations]))
            (Space.product (Space.discrete (Shape.Index [latents]))
              (Space.discrete (Shape.Index [latents])))
          have stepMeas : ∀ (E : Set (Shape.Index [observations] ×
              (Shape.Index [latents] × Shape.Index [latents]))), packSpace.Measurable E := by
            intro E
            have listM : ∀ (l : List (Shape.Index [observations])),
                packSpace.Measurable (fun t => t.1 ∈ l ∧ E t) := by
              intro l
              induction l with
              | nil =>
                  have hE0 : (fun t => t.1 ∈ ([] : List (Shape.Index [observations])) ∧ E t) = Set.empty :=
                    Set.ext fun _ => ⟨fun h => (by cases h.1), False.elim⟩
                  rw [hE0]
                  exact packSpace.empty
              | cons a tl ih =>
                  have rect : packSpace.Measurable
                      (Set.inter (Set.preimage Prod.fst (fun x => x = a))
                        (Set.preimage Prod.snd (fun p => E (a, p)))) :=
                    packSpace.inter
                      (Space.first_measurable _ _ (Space.discrete_measurable _))
                      (Space.second_measurable _ _
                        (discrete_prod_measurable (Shape.enumerate [latents])
                          (Shape.mem_enumerate [latents]) _))
                  have hU : (fun t => t.1 ∈ (a :: tl) ∧ E t) =
                      Set.union
                        (Set.inter (Set.preimage Prod.fst (fun x => x = a))
                          (Set.preimage Prod.snd (fun p => E (a, p))))
                        (fun t => t.1 ∈ tl ∧ E t) := by
                    refine Set.ext fun t => ?_
                    constructor
                    · intro ⟨hm, he⟩
                      cases hm with
                      | head => exact Or.inl ⟨rfl, he⟩
                      | tail _ hi => exact Or.inr ⟨hi, he⟩
                    · intro h
                      rcases h with ⟨rfl, he⟩ | ⟨hi, he⟩
                      · exact ⟨.head _, he⟩
                      · exact ⟨.tail _ hi, he⟩
                  rw [hU]
                  exact packSpace.union rect ih
            have eqA : E = fun t => t.1 ∈ Shape.enumerate [observations] ∧ E t :=
              Set.ext fun t => ⟨fun h => ⟨Shape.mem_enumerate [observations] t.1, h⟩, And.right⟩
            rw [eqA]
            exact listM (Shape.enumerate [observations])
          exact stepMeas _), totalPos, totalNeg,
        intPart _ posF hPosF, intPart _ negF hNegF, ?_⟩
    dsimp only [totalPos, totalNeg]
    rw [NNReal.additiveLaws.listSum_map_hom Dedekind.additiveLaws NNReal.toReal rfl (fun _ _ => rfl),
      NNReal.additiveLaws.listSum_map_hom Dedekind.additiveLaws NNReal.toReal rfl (fun _ _ => rfl),
      Dedekind.sub_eq_add_neg,
      Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws Dedekind.neg
        Dedekind.neg_zero Dedekind.neg_add,
      listSum_real_add]
    unfold expectedValue
    apply congrArg Dedekind.additiveLaws.listSum
    apply List.map_congr_left
    intro x _
    by_cases hx : rowSum joint x = NNReal.zero
    · have zeroTerm : ∀ z ∈ Shape.enumerate [latents],
          Dedekind.mul
            (Dedekind.sub (NNReal.div (joint x z) (totalSum joint)).toReal
              (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal
                (NNReal.div (proposal x z) (rowSum proposal x)).toReal))
            (cellLogRatio joint proposal x z) = zero := by
        intro z _
        rw [row_zero_entries_of_rowSum_zero hx z, hx, NNReal.zero_div, NNReal.toReal_zero]
        real_grind
      have sumZero : ∀ (l : List (Shape.Index [latents])) (k : Shape.Index [latents] → Carrier),
          (∀ z ∈ l, k z = zero) → Dedekind.additiveLaws.listSum (l.map k) = zero := by
        intro l k hk
        induction l with
        | nil => rfl
        | cons hd tl ih =>
            show Dedekind.add (k hd) (Dedekind.additiveLaws.listSum (tl.map k)) = zero
            rw [hk hd (.head _), ih (fun z hz => hk z (.tail _ hz)), Dedekind.add_zero]
      rw [sumZero _ _ zeroTerm, hx, NNReal.zero_div, NNReal.zero_mul, NNReal.zero_mul,
        NNReal.toReal_zero, Dedekind.neg_zero, Dedekind.add_zero]
    · rw [NNReal.toReal_mul, NNReal.toReal_mul, ← Dedekind.sub_eq_add_neg, ← Dedekind.mul_sub,
        hDiffF x hx]
      dsimp only [rowMean]
      rw [Dedekind.mul_sub,
        Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws
          (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal)
          (Dedekind.mul_zero _) (Dedekind.mul_add _),
        Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws
          (Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal)
          (Dedekind.mul_zero _) (Dedekind.mul_add _),
        Dedekind.sub_eq_add_neg,
        Dedekind.additiveLaws.listSum_map_hom Dedekind.additiveLaws
          Dedekind.neg Dedekind.neg_zero Dedekind.neg_add,
        listSum_real_add]
      apply congrArg Dedekind.additiveLaws.listSum
      apply List.map_congr_left
      intro z _
      have divFactor : (NNReal.div (joint x z) (totalSum joint)).toReal =
          Dedekind.mul (NNReal.div (rowSum joint x) (totalSum joint)).toReal
            (NNReal.div (joint x z) (rowSum joint x)).toReal := by
        have rJNe : (rowSum joint x).toReal ≠ zero :=
          (positive_iff_nonnegative_and_nonzero.mp ((NNReal.zero_lt_iff_ne_zero _).mpr hx)).2
        rw [NNReal.toReal_div, NNReal.toReal_div, NNReal.toReal_div,
          div_eq_mul_inverse, div_eq_mul_inverse, div_eq_mul_inverse]
        calc
          Dedekind.mul (joint x z).toReal (Dedekind.inverse (totalSum joint).toReal) =
              Dedekind.mul (Dedekind.mul (rowSum joint x).toReal
                (Dedekind.inverse (rowSum joint x).toReal))
                (Dedekind.mul (joint x z).toReal (Dedekind.inverse (totalSum joint).toReal)) := by
            rw [Dedekind.mul_inverse_cancel rJNe, Dedekind.one_mul]
          _ = Dedekind.mul (Dedekind.mul (rowSum joint x).toReal
                (Dedekind.inverse (totalSum joint).toReal))
              (Dedekind.mul (joint x z).toReal (Dedekind.inverse (rowSum joint x).toReal)) := by
            real_grind
      rw [divFactor]
      real_grind
  rw [← mapEq]
  exact HasRealIntegral.map unpackMeas
    (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
      (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _)
    packedInt

/-- Certified global `upperBoundExt` law for finite SDOS across ALL table pairs
`(joint, proposal)`: on every valid pair (`ValidTables`), the single-draw trial
has exact finite expectation equal to `jointJeffreysAgainst`; on every invalid
pair (`¬ ValidTables`), refusal returns `dirac (.inl ())` with extended integral
`+∞`, upper-bounding `jointJeffreysAgainst` unconditionally without clipping. -/
@[trust_claim] theorem finiteSDOS_guarded_upperBoundExt
    {TableSp : Space ((Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal))}
    (guardedKernel : Kernel TableSp (Space.sum (Space.discrete Unit) borel))
    (onValid : ∀ tables, ValidTables tables.1 tables.2 →
      guardedKernel tables =
        (((jointLaw tables.1).semiproduct
          ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
          (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2)).map
          (fun draw => Sum.inr (Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
            (cellLogRatio tables.1 tables.2 draw.1.2 draw.2)))
          (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
            (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _)))
    (onInvalid : ∀ tables, ¬ ValidTables tables.1 tables.2 →
      guardedKernel tables = Measure.dirac (Space.sum (Space.discrete Unit) borel) (.inl ())) :
    upperBoundExt
      (fun tables => EReal.ofENNReal
        (jointJeffreysAgainst (jointLaw tables.1) (proposalKernel tables.2)
          (Kernel.IsSFinite.ofMarkov (proposalKernel_isProbability tables.2))))
      ⟨guardedKernel, fun _ v => v⟩ := by
  intro tables
  classical
  by_cases hValid : ValidTables tables.1 tables.2
  · obtain ⟨jEq, jNonneg⟩ := expectedValue_eq_jointJeffreys hValid
    have trialInt := finiteSDOS_trial_unbiased_of_valid hValid
    refine ⟨EReal.ofReal (expectedValue tables.1 tables.2), ?_, ?_⟩
    · rw [onValid tables hValid]
      have inlMeas : (Space.sum (Space.discrete Unit) borel).Measurable (fun v => v = .inl ()) := by
        refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
        have emptyR : Set.preimage (Sum.inr : Carrier → Unit ⊕ Carrier)
            (fun v : Unit ⊕ Carrier => v = .inl ()) = Set.empty :=
          Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
        exact emptyR ▸ borel.empty
      refine Or.inr ⟨?_, expectedValue tables.1 tables.2, ?_, rfl⟩
      · refine (Measure.ae_map_iff _
          (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
            (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _)
          ((Space.sum (Space.discrete Unit) borel).complement inlMeas)).mpr ?_
        exact Measure.ae_of_forall fun _ h => by cases h
      · have payloadMeas : MeasurableMap (Space.sum (Space.discrete Unit) borel) borel sumPayload :=
          MeasurableMap.sum_elim (MeasurableMap.constant (Space.discrete Unit) borel zero)
            (MeasurableMap.identity borel)
        exact HasRealIntegral.map
          (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
            (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _)
          payloadMeas trialInt
    · dsimp only
      rw [jEq, ereal_ofENNReal_ofReal jNonneg]
      exact EReal.le_refl _
  · refine ⟨EReal.top, Or.inl ⟨?_, rfl⟩, ?_⟩
    · rw [onInvalid tables hValid]
      have inlMeas : (Space.sum (Space.discrete Unit) borel).Measurable (fun v => v = .inl ()) := by
        refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
        have emptyR : Set.preimage (Sum.inr : Carrier → Unit ⊕ Carrier)
            (fun v : Unit ⊕ Carrier => v = .inl ()) = Set.empty :=
          Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
        exact emptyR ▸ borel.empty
      rw [Measure.dirac_apply_of_mem _ _ inlMeas rfl]
      exact fun h => NNReal.one_ne_zero (ENNReal.finite_injective h)
    · dsimp only
      cases EReal.ofENNReal _ <;> exact True.intro

/-- Exact unbiasedness of `finiteSDOS_guarded` on every valid table pair:
both `UpperExtendedIntegral` and `LowerExtendedIntegral` equal the exact
`ExpectedJeffreys` value `expectedValue`. -/
@[trust_claim] theorem finiteSDOS_guarded_exact_of_valid
    {TableSp : Space ((Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal))}
    (guardedKernel : Kernel TableSp (Space.sum (Space.discrete Unit) borel))
    (onValid : ∀ tables, ValidTables tables.1 tables.2 →
      guardedKernel tables =
        (((jointLaw tables.1).semiproduct
          ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
          (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2)).map
          (fun draw => Sum.inr (Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
            (cellLogRatio tables.1 tables.2 draw.1.2 draw.2)))
          (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
            (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _)))
    {tables : (Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal)}
    (hValid : ValidTables tables.1 tables.2) :
    UpperExtendedIntegral (guardedKernel tables) id
        (EReal.ofENNReal (jointJeffreysAgainst (jointLaw tables.1) (proposalKernel tables.2)
          (Kernel.IsSFinite.ofMarkov (proposalKernel_isProbability tables.2)))) ∧
      LowerExtendedIntegral (guardedKernel tables) id
        (EReal.ofENNReal (jointJeffreysAgainst (jointLaw tables.1) (proposalKernel tables.2)
          (Kernel.IsSFinite.ofMarkov (proposalKernel_isProbability tables.2)))) := by
  obtain ⟨jEq, jNonneg⟩ := expectedValue_eq_jointJeffreys hValid
  have trialInt := finiteSDOS_trial_unbiased_of_valid hValid
  rw [jEq, ereal_ofENNReal_ofReal jNonneg, onValid tables hValid]
  have inlMeas : (Space.sum (Space.discrete Unit) borel).Measurable (fun v => v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage (Sum.inr : Carrier → Unit ⊕ Carrier)
        (fun v : Unit ⊕ Carrier => v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ borel.empty
  let trialScore : (Shape.Index [latents] × Shape.Index [observations]) × Shape.Index [latents] →
      Unit ⊕ Carrier :=
    fun draw => Sum.inr (Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
      (cellLogRatio tables.1 tables.2 draw.1.2 draw.2))
  have trialScoreMeas : MeasurableMap
      (Space.product
        (Space.product (Space.discrete (Shape.Index [latents]))
          (Space.discrete (Shape.Index [observations])))
        (Space.discrete (Shape.Index [latents])))
      (Space.sum (Space.discrete Unit) borel) trialScore :=
    discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
      (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) trialScore
  let trialM := (jointLaw tables.1).semiproduct
    ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
    (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2)
  have aeNotInl : (trialM.map trialScore trialScoreMeas).AE (fun v => v ≠ .inl ()) :=
    (Measure.ae_map_iff trialScore trialScoreMeas
      ((Space.sum (Space.discrete Unit) borel).complement inlMeas)).mpr
      (Measure.ae_of_forall fun _ h => by cases h)
  have payloadMeas : MeasurableMap (Space.sum (Space.discrete Unit) borel) borel sumPayload :=
    MeasurableMap.sum_elim (MeasurableMap.constant (Space.discrete Unit) borel zero)
      (MeasurableMap.identity borel)
  have intMap := HasRealIntegral.map trialScoreMeas payloadMeas trialInt
  exact ⟨Or.inr ⟨aeNotInl, expectedValue tables.1 tables.2, intMap, rfl⟩,
    Or.inr ⟨aeNotInl, expectedValue tables.1 tables.2, intMap, rfl⟩⟩

end Certification

section SyntaxCertification

open RePPL.Inference.Core
open RePPL.Inference.Core.Bounds
open RePPL.Inference.Exact.Forms.Bounds
open RePPL.Inference.Exact.Forms.MonteCarlo
open RePPL.Inference.Exact.Plan
open Probability.Measure
open Probability.Measure.Real
open Probability.Measure.Divergence
open Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis
open Probability.Analysis.Logarithm
open RePPL.Ch RePPL.Ch.Syntax RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Lanes RePPL.Ch.Carrier.Space RePPL.Ch.Carrier.Kernel
open RePPL.Ch.Carrier.Reduce RePPL.Ch.Meaning.Space RePPL.Ch.Meaning.Measurable
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)

/-- Church type of one finite `(observations × latents)` nonnegative weight table. -/
abbrev TableMatrixTy (observations latents : Nat) : Ty :=
  .tensor [observations] (.tensor [latents] (.real .nonneg))

/-- Church type of a pair of finite `(observations × latents)` nonnegative
weight tables `(joint, proposal)`. -/
abbrev TableTy (observations latents : Nat) : Ty :=
  .product (TableMatrixTy observations latents) (TableMatrixTy observations latents)

/-- First-order witness for a single weight matrix. -/
abbrev tableMatrixFirstOrder (observations latents : Nat) :
    FirstOrder (TableMatrixTy observations latents) :=
  .tensor [observations] (.tensor [latents] (.real .nonneg))

/-- First-order witness for a `(joint, proposal)` weight table pair. -/
abbrev tableFirstOrder (observations latents : Nat) :
    FirstOrder (TableTy observations latents) :=
  .product (tableMatrixFirstOrder observations latents) (tableMatrixFirstOrder observations latents)

/-- First-order witness for `Unit ⊕ ℝ`. -/
abbrev extResultFirstOrder : FirstOrder (.sum .unit (.real .all)) :=
  .sum .unit (.real .all)

/-- Measurability of `extSumToCarrier` from the Church `Unit ⊕ ℝ` space to
`Space.sum (Space.discrete Unit) borel`. -/
@[trust_claim] theorem extSumToCarrier_measurable :
    MeasurableMap extResultFirstOrder.space (Space.sum (Space.discrete Unit) borel)
      extSumToCarrier := by
  have eqF : extSumToCarrier = Sum.map id (Subtype.val : base.Refined .all → Carrier) := by
    funext v
    cases v with
    | inl u => cases u; rfl
    | inr r => rfl
  rw [eqF]
  intro set hSet
  exact MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit))
    (Space.comap_map Subtype.val borel) hSet

variable {context : Ctx} {observations latents : Nat} [NeZero observations] [NeZero latents]

private theorem boolIndicator_lt_zero_iff (w : NNReal) :
    base.lt (base.rat 0) w.val = true ↔ w ≠ NNReal.zero := by
  change boolIndicator (fun value => Dedekind.lt value w.toReal) (Dedekind.selection.ofRat 0) = true ↔ _
  rw [Dedekind.ofRat_zero]
  simp only [boolIndicator, decide_eq_true_eq]
  exact NNReal.zero_lt_iff_ne_zero w

private theorem eval_call_cons_id {target : Ctx} {ty res : Ty}
    {callee : Val (ty :: target) res} {v : Val target ty}
    (hc : Pure callee) (hv : Pure v)
    (hcall : Pure (callee.call (.cons v (.base Substitution.id))))
    (env : Env base target) :
    (callee.call (.cons v (.base Substitution.id))).eval base hcall env =
      callee.eval base hc (v.eval base hv env, env) := by
  refine Phrase.eval_subst base callee _ (v.eval base hv env, env) env ?_ hc hcall
  intro _ boundVar _
  cases boundVar with
  | head => rfl
  | tail b =>
      change Phrase.eval base (Val.var b) _ env = b.get base env
      simp only [phrase_eval]

private theorem eval_call_cons2_id {target : Ctx} {ty1 ty2 res : Ty}
    {callee : Val (ty1 :: ty2 :: target) res} {v1 : Val target ty1} {v2 : Val target ty2}
    (hc : Pure callee) (hv1 : Pure v1) (hv2 : Pure v2)
    (hcall : Pure (callee.call (.cons v1 (.cons v2 (.base Substitution.id)))))
    (env : Env base target) :
    (callee.call (.cons v1 (.cons v2 (.base Substitution.id)))).eval base hcall env =
      callee.eval base hc (v1.eval base hv1 env, v2.eval base hv2 env, env) := by
  refine Phrase.eval_subst base callee _ (v1.eval base hv1 env, v2.eval base hv2 env, env) env ?_ hc hcall
  intro _ boundVar _
  cases boundVar with
  | head => rfl
  | tail b =>
      cases b with
      | head => rfl
      | tail b' =>
          change Phrase.eval base (Val.var b') _ env = b'.get base env
          simp only [phrase_eval]

private theorem eval_call_cons4_id {target : Ctx} {ty1 ty2 ty3 ty4 res : Ty}
    {callee : Val (ty1 :: ty2 :: ty3 :: ty4 :: target) res}
    {v1 : Val target ty1} {v2 : Val target ty2} {v3 : Val target ty3} {v4 : Val target ty4}
    (hc : Pure callee) (hv1 : Pure v1) (hv2 : Pure v2) (hv3 : Pure v3) (hv4 : Pure v4)
    (hcall : Pure (callee.call (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.base Substitution.id)))))))
    (env : Env base target) :
    (callee.call (.cons v1 (.cons v2 (.cons v3 (.cons v4 (.base Substitution.id)))))).eval base hcall env =
      callee.eval base hc
        (v1.eval base hv1 env, v2.eval base hv2 env, v3.eval base hv3 env, v4.eval base hv4 env, env) := by
  refine Phrase.eval_subst base callee _
    (v1.eval base hv1 env, v2.eval base hv2 env, v3.eval base hv3 env, v4.eval base hv4 env, env)
    env ?_ hc hcall
  intro _ boundVar _
  cases boundVar with
  | head => rfl
  | tail b1 =>
      cases b1 with
      | head => rfl
      | tail b2 =>
          cases b2 with
          | head => rfl
          | tail b3 =>
              cases b3 with
              | head => rfl
              | tail b4 =>
                  change Phrase.eval base (Val.var b4) _ env = b4.get base env
                  simp only [phrase_eval]

private theorem assignmentPure_cons_id {target : Ctx} {ty : Ty}
    (ctx : FirstOrderContext target) {v : Val target ty} (hv : Pure v) :
    ∀ {t : Ty} (b : Var (ty :: target) t),
      Pure ((Assignment.cons v (.base Substitution.id)).get b) := fun {t} b => by
  cases b with
  | head => exact hv
  | tail b' => exact show Pure (Val.var b') from (ctx.lookup b').total

private theorem assignmentPure_cons2_id {target : Ctx} {ty1 ty2 : Ty}
    (ctx : FirstOrderContext target) {v1 : Val target ty1} {v2 : Val target ty2}
    (hv1 : Pure v1) (hv2 : Pure v2) :
    ∀ {t : Ty} (b : Var (ty1 :: ty2 :: target) t),
      Pure ((Assignment.cons v1 (.cons v2 (.base Substitution.id))).get b) := fun {t} b => by
  cases b with
  | head => exact hv1
  | tail b1 =>
      cases b1 with
      | head => exact hv2
      | tail b2 => exact show Pure (Val.var b2) from (ctx.lookup b2).total

private theorem subst_eval_cons_id {target : Ctx} {ty : Ty}
    (v : Val target ty) (hv : Pure v)
    (images : ∀ {t : Ty} (b : Var (ty :: target) t),
      Pure ((Assignment.cons v (.base Substitution.id)).substitution b))
    (env : Env base target) :
    Substitution.eval base (Assignment.cons v (.base Substitution.id)).substitution images env =
      (v.eval base hv env, env) := by
  apply Env.ext
  intro t b
  simp only [Substitution.eval, Var.get_tabulate]
  cases b with
  | head => rfl
  | tail b' =>
      change Phrase.eval base (Val.var b') _ env = b'.get base env
      simp only [phrase_eval]

private theorem subst_eval_cons2_id {target : Ctx} {ty1 ty2 : Ty}
    (v1 : Val target ty1) (v2 : Val target ty2) (hv1 : Pure v1) (hv2 : Pure v2)
    (images : ∀ {t : Ty} (b : Var (ty1 :: ty2 :: target) t),
      Pure ((Assignment.cons v1 (.cons v2 (.base Substitution.id))).substitution b))
    (env : Env base target) :
    Substitution.eval base (Assignment.cons v1 (.cons v2 (.base Substitution.id))).substitution images env =
      (v1.eval base hv1 env, v2.eval base hv2 env, env) := by
  apply Env.ext
  intro t b
  simp only [Substitution.eval, Var.get_tabulate]
  cases b with
  | head => rfl
  | tail b1 =>
      cases b1 with
      | head => rfl
      | tail b2 =>
          change Phrase.eval base (Val.var b2) _ env = b2.get base env
          simp only [phrase_eval]

/-- `guardedLog` is pure. -/
@[trust_claim] theorem guardedLog_pure : Pure (guardedLog (context := context)) := rfl

/-- `guardedLog` evaluates to `logIntegral w.toReal` (returning `0` at zero). -/
@[trust_claim] theorem guardedLog_eval (w : NNReal) (env : Env base context) :
    ((guardedLog (context := context)).eval base guardedLog_pure (w, env)).val =
      logIntegral w.toReal := by
  have hp := guardedLog_pure (context := context)
  revert hp
  unfold guardedLog
  intro hp
  simp only [phrase_eval, UnaryOp.eval, Var.get]
  by_cases pos : Dedekind.lt zero w.toReal
  · have classified : base.classify .positive w.val = .inr ⟨w.val, pos⟩ :=
      Ch.Carrier.Uniform.toPositive_of_positive pos
    simp only [classified]
    rfl
  · have classified : base.classify .positive w.val = .inl () :=
      Ch.Carrier.Uniform.toPositive_of_not_positive pos
    have zeroW : w = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt w with h0 | hpos
      · exact h0
      · exact absurd hpos pos
    simp only [classified]
    change Dedekind.selection.ofRat 0 = logIntegral w.toReal
    rw [Dedekind.ofRat_zero, zeroW, NNReal.toReal_zero, log_of_nonpositive zero (Dedekind.le_refl zero)]

/-- `positive` is pure. -/
@[trust_claim] theorem positive_pure : Pure (positive (context := context)) := rfl

/-- `positive` evaluates to `true` iff the weight is nonzero. -/
@[trust_claim] theorem positive_eval (w : NNReal) (env : Env base context) :
    (positive (context := context)).eval base positive_pure (w, env) = true ↔
      w ≠ NNReal.zero := by
  have hp := positive_pure (context := context)
  revert hp
  unfold positive
  intro hp
  simp only [phrase_eval, UnaryOp.eval, Var.get]
  by_cases pos : Dedekind.lt zero w.toReal
  · have classified : base.classify .positive w.val = .inr ⟨w.val, pos⟩ :=
      Ch.Carrier.Uniform.toPositive_of_positive pos
    simp only [classified]
    exact ⟨fun _ => (NNReal.zero_lt_iff_ne_zero w).mp pos, fun _ => rfl⟩
  · have classified : base.classify .positive w.val = .inl () :=
      Ch.Carrier.Uniform.toPositive_of_not_positive pos
    have zeroW : w = NNReal.zero := by
      rcases NNReal.eq_zero_or_zero_lt w with h0 | hpos
      · exact h0
      · exact absurd hpos pos
    simp only [classified]
    exact ⟨fun h => (by cases h), fun hne => False.elim (hne zeroW)⟩

omit [NeZero observations] [NeZero latents] in
/-- `marginals` is pure. -/
@[trust_claim] theorem marginals_pure :
    Pure (marginals (context := context) (observations := observations) (latents := latents)) := rfl

omit [NeZero observations] in
/-- `marginals` evaluates entrywise to `rowSum`. -/
@[trust_claim] theorem marginals_eval
    (j : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (env : Env base context) (x : Shape.Index [observations]) :
    (marginals (context := context) (observations := observations) (latents := latents)).eval
        base marginals_pure (j, env) x =
      rowSum j x := by
  have hp := marginals_pure (context := context) (observations := observations) (latents := latents)
  revert hp
  unfold marginals
  intro hp
  simp only [phrase_eval, Var.get]
  show base.reduce (shape := [latents]) .sum (.real .nonneg (by decide)) (j x) = rowSum j x
  rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal]
  rfl

omit [NeZero observations] [NeZero latents] in
/-- `valid` is pure. -/
@[trust_claim] theorem valid_pure :
    Pure (valid (context := context) (observations := observations) (latents := latents)) := by
  change Phrase.admitted _ = true
  have hPos : Pure (positive (context := TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: context)) := positive_pure
  have hMarg : Pure (marginals (context := TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: context) (observations := observations) (latents := latents)) :=
    marginals_pure
  have hPos2 : Pure (positive (context := .index [observations] ::
      TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)) :=
    positive_pure
  have h1 : Pure (Phrase.call (marginals (observations := observations) (latents := latents))
      (Assignment.cons (.var (.tail .head)) (.base Substitution.id)) :
      Val (TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.tensor [observations] (.real .nonneg))) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) hMarg
  have h1Red : Pure (.reduce .sum (.real .nonneg rfl)
      (Phrase.call (marginals (observations := observations) (latents := latents))
        (Assignment.cons (.var (.tail .head)) (.base Substitution.id))) :
      Val (TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, h1]
  have h2 : Pure (Phrase.call positive
      (Assignment.cons (.reduce .sum (.real .nonneg rfl)
        (Phrase.call (marginals (observations := observations) (latents := latents))
          (Assignment.cons (.var (.tail .head)) (.base Substitution.id))))
        (.base Substitution.id)) :
      Val (TableMatrixTy observations latents :: TableMatrixTy observations latents :: context) .bool) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => h1Red) Assignment.admits_id) hPos
  have h3 : Pure (Phrase.call positive
      (Assignment.cons (.reduce .sum (.real .nonneg rfl)
        (.tensorIndex (.var (.tail .head)) (.var .head)))
        (.base Substitution.id)) :
      Val (.index [observations] :: TableMatrixTy observations latents ::
        TableMatrixTy observations latents :: context) .bool) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) hPos2
  unfold valid
  simp [Phrase.admitted, Ty.total, h2, h3]

private theorem laneTotal_eq_zero_iff {n : Nat} [NeZero n] (w : Shape.Index [n] → NNReal) :
    laneTotal n w = NNReal.zero ↔ ∀ i, w i = NNReal.zero := by
  constructor
  · intro h0 i
    have listZero : ∀ (l : List (Shape.Index [n])),
        NNReal.additiveLaws.listSum (l.map w) = NNReal.zero →
        ∀ j ∈ l, w j = NNReal.zero := by
      intro l
      induction l with
      | nil => intro _ _ hm; cases hm
      | cons hd tl ih =>
          intro hs j hm
          obtain ⟨h1, h2⟩ := NNReal.add_eq_zero_iff.mp hs
          cases hm with
          | head => exact h1
          | tail _ htl => exact ih h2 j htl
    exact listZero (Shape.enumerate [n]) h0 i (Shape.mem_enumerate [n] i)
  · intro hAll
    have listZero : ∀ (l : List (Shape.Index [n])),
        (∀ j ∈ l, w j = NNReal.zero) → NNReal.additiveLaws.listSum (l.map w) = NNReal.zero := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons hd tl ih =>
          intro h
          show NNReal.add (w hd) (NNReal.additiveLaws.listSum (tl.map w)) = NNReal.zero
          rw [h hd (.head _), ih (fun j hj => h j (.tail _ hj)), NNReal.add_zero]
    exact listZero (Shape.enumerate [n]) (fun j _ => hAll j)

/-- Exact correspondence between the λCh validity predicate `FiniteSDOS.valid`
and the semantic predicate `ValidTables`. -/
@[trust_claim] theorem valid_eval_iff
    (q j : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (env : Env base context) :
    (valid (context := context) (observations := observations) (latents := latents)).eval
        base valid_pure (q, j, env) = true ↔
      ValidTables j q := by
  have hp := valid_pure (context := context) (observations := observations) (latents := latents)
  revert hp
  unfold valid
  intro hp
  simp only [phrase_eval]
  have hMargPure : Pure (Phrase.call (marginals (observations := observations) (latents := latents))
      (Assignment.cons (.var (.tail .head)) (.base Substitution.id)) :
      Val (TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.tensor [observations] (.real .nonneg))) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) marginals_pure
  have hMargRedPure : Pure (.reduce .sum (.real .nonneg rfl)
      (Phrase.call (marginals (observations := observations) (latents := latents))
        (Assignment.cons (.var (.tail .head)) (.base Substitution.id))) :
      Val (TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.real .nonneg)) := by
    change Phrase.admitted _ = true
    simp [Phrase.admitted, hMargPure]
  have hTotalCall :
      (Phrase.call positive
        (Assignment.cons (.reduce .sum (.real .nonneg rfl)
          (Phrase.call (marginals (observations := observations) (latents := latents))
            (Assignment.cons (.var (.tail .head)) (.base Substitution.id))))
          (.base Substitution.id))).eval base
        (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hMargRedPure) Assignment.admits_id) positive_pure)
        (q, j, env) = true ↔ totalSum j ≠ NNReal.zero := by
    rw [eval_call_cons_id positive_pure hMargRedPure _ (q, j, env), positive_eval]
    simp only [phrase_eval]
    have mEq : (Phrase.call (marginals (observations := observations) (latents := latents))
          (Assignment.cons (.var (.tail .head)) (.base Substitution.id))).eval base hMargPure (q, j, env) =
        rowSum j := by
      rw [eval_call_cons_id marginals_pure rfl hMargPure (q, j, env)]
      funext x
      simp only [phrase_eval, Var.get]
      exact marginals_eval
        (context := TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        j (q, j, env) x
    rw [mEq, RePPL.Distributions.Categorical.Law.reduce_laneTotal]
    rfl
  by_cases hTot : totalSum j = NNReal.zero
  · have hPosF : (Phrase.call positive
        (Assignment.cons (.reduce .sum (.real .nonneg rfl)
          (Phrase.call (marginals (observations := observations) (latents := latents))
            (Assignment.cons (.var (.tail .head)) (.base Substitution.id))))
          (.base Substitution.id))).eval base
        (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hMargRedPure) Assignment.admits_id) positive_pure)
        (q, j, env) = false := by
      rw [Bool.eq_false_iff, ne_eq, hTotalCall, Classical.not_not]; exact hTot
    rw [hPosF]
    dsimp only
    exact ⟨fun h => (by cases h), fun ⟨hT, _⟩ => False.elim (hT hTot)⟩
  · have hPosT : (Phrase.call positive
        (Assignment.cons (.reduce .sum (.real .nonneg rfl)
          (Phrase.call (marginals (observations := observations) (latents := latents))
            (Assignment.cons (.var (.tail .head)) (.base Substitution.id))))
          (.base Substitution.id))).eval base
        (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hMargRedPure) Assignment.admits_id) positive_pure)
        (q, j, env) = true := hTotalCall.mpr hTot
    rw [hPosT]
    simp only [BinaryOp.eval, LiteralForm.denote]
    refine Iff.trans (show _ ↔ base.lt (base.rat 0)
        (base.reduce (shape := [observations]) .sum (.real .nonneg (by decide)) fun index => _).val = false from by
        cases base.lt (base.rat 0)
          (base.reduce (shape := [observations]) .sum (.real .nonneg (by decide)) fun index => _).val <;>
          simp) ?_
    have outerSumEq : ∀ (f : Shape.Index [observations] → NNReal),
        base.lt (base.rat 0) (base.reduce (shape := [observations]) .sum (.real .nonneg (by decide)) f).val = false ↔
          ∀ x, f x = NNReal.zero := fun f => by
      rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal]
      rw [Bool.eq_false_iff, ne_eq, boolIndicator_lt_zero_iff, Classical.not_not, laneTotal_eq_zero_iff]
    rw [outerSumEq]
    refine ⟨fun hAll => ⟨hTot, ?_⟩, fun ⟨_, hRows⟩ => ?_⟩
    · intro x hx
      have hX := hAll x
      simp only [Var.get] at hX
      have rowJEq : base.reduce (shape := [latents]) .sum (.real .nonneg (by decide)) (j x) = rowSum j x := by
        rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal]; rfl
      rw [rowJEq, (boolIndicator_lt_zero_iff _).mpr hx] at hX
      dsimp only at hX
      have hRowQPure : Pure (.reduce .sum (.real .nonneg rfl)
          (.tensorIndex (.var (.tail .head)) (.var .head)) :
          Val (.index [observations] :: TableMatrixTy observations latents ::
            TableMatrixTy observations latents :: context) (.real .nonneg)) := rfl
      have hPosQCall : (Phrase.call positive
          (Assignment.cons (.reduce .sum (.real .nonneg rfl)
            (.tensorIndex (.var (.tail .head)) (.var .head)))
            (.base Substitution.id))).eval base
          (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hRowQPure) Assignment.admits_id) positive_pure)
          (x, q, j, env) = true ↔ rowSum q x ≠ NNReal.zero := by
        rw [eval_call_cons_id
          (callee := positive (context := .index [observations] ::
            TableMatrixTy observations latents :: TableMatrixTy observations latents :: context))
          (v := .reduce .sum (.real .nonneg rfl) (.tensorIndex (.var (.tail .head)) (.var .head)))
          positive_pure hRowQPure, positive_eval]
        simp only [phrase_eval, Var.get]
        rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal]
        rfl
      have oneNe : (⟨Dedekind.selection.ofRat 1, by
            change Dedekind.le zero (Dedekind.selection.ofRat 1)
            rw [Dedekind.ofRat_one]; exact one_positive.1⟩ : NNReal) ≠ NNReal.zero := by
        intro hEq
        have hv : Dedekind.selection.ofRat 1 = zero := congrArg NNReal.toReal hEq
        rw [Dedekind.ofRat_one] at hv
        exact one_ne_zero hv
      by_cases hqRow : rowSum q x = NNReal.zero
      · have hPosQF : (Phrase.call positive
            (Assignment.cons (.reduce .sum (.real .nonneg rfl)
              (.tensorIndex (.var (.tail .head)) (.var .head)))
              (.base Substitution.id))).eval base
            (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hRowQPure) Assignment.admits_id) positive_pure)
            (x, q, j, env) = false := by
          rw [Bool.eq_false_iff, ne_eq, hPosQCall, Classical.not_not]; exact hqRow
        rw [hPosQF] at hX
        dsimp only at hX
        exact False.elim (oneNe hX)
      · have hPosQT : (Phrase.call positive
            (Assignment.cons (.reduce .sum (.real .nonneg rfl)
              (.tensorIndex (.var (.tail .head)) (.var .head)))
              (.base Substitution.id))).eval base
            (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hRowQPure) Assignment.admits_id) positive_pure)
            (x, q, j, env) = true := hPosQCall.mpr hqRow
        rw [hPosQT] at hX
        dsimp only at hX
        rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal, laneTotal_eq_zero_iff] at hX
        refine ⟨hqRow, fun z => ?_⟩
        have hz := hX z
        by_cases hjz : j x z = NNReal.zero
        · have hjLt : base.lt (base.rat 0) (j x z).val = false := by
            rw [Bool.eq_false_iff, ne_eq, boolIndicator_lt_zero_iff, Classical.not_not]; exact hjz
          rw [hjLt] at hz
          dsimp only at hz
          by_cases hqz : q x z = NNReal.zero
          · exact ⟨fun h => False.elim (h hjz), fun h => False.elim (h hqz)⟩
          · rw [(boolIndicator_lt_zero_iff _).mpr hqz] at hz
            dsimp only at hz
            exact False.elim (oneNe hz)
        · rw [(boolIndicator_lt_zero_iff _).mpr hjz] at hz
          dsimp only at hz
          by_cases hqz : q x z = NNReal.zero
          · have hqLt : base.lt (base.rat 0) (q x z).val = false := by
              rw [Bool.eq_false_iff, ne_eq, boolIndicator_lt_zero_iff, Classical.not_not]; exact hqz
            rw [hqLt] at hz
            dsimp only at hz
            exact False.elim (oneNe hz)
          · exact ⟨fun _ => hqz, fun _ => hjz⟩
    · intro x
      simp only [Var.get]
      have rowJEq : base.reduce (shape := [latents]) .sum (.real .nonneg (by decide)) (j x) = rowSum j x := by
        rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal]; rfl
      rw [rowJEq]
      by_cases hx : rowSum j x = NNReal.zero
      · have hLt : base.lt (base.rat 0) (rowSum j x).val = false := by
          rw [Bool.eq_false_iff, ne_eq, boolIndicator_lt_zero_iff, Classical.not_not]; exact hx
        rw [hLt]
        dsimp only
        exact NNReal.ofRat_zero
      · obtain ⟨hqRow, hSupp⟩ := hRows x hx
        rw [(boolIndicator_lt_zero_iff _).mpr hx]
        dsimp only
        have hRowQPure : Pure (.reduce .sum (.real .nonneg rfl)
            (.tensorIndex (.var (.tail .head)) (.var .head)) :
            Val (.index [observations] :: TableMatrixTy observations latents ::
              TableMatrixTy observations latents :: context) (.real .nonneg)) := rfl
        have hPosQCall : (Phrase.call positive
            (Assignment.cons (.reduce .sum (.real .nonneg rfl)
              (.tensorIndex (.var (.tail .head)) (.var .head)))
              (.base Substitution.id))).eval base
            (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => hRowQPure) Assignment.admits_id) positive_pure)
            (x, q, j, env) = true := by
          rw [eval_call_cons_id
            (callee := positive (context := .index [observations] ::
              TableMatrixTy observations latents :: TableMatrixTy observations latents :: context))
            (v := .reduce .sum (.real .nonneg rfl) (.tensorIndex (.var (.tail .head)) (.var .head)))
            positive_pure hRowQPure, positive_eval]
          simp only [phrase_eval, Var.get]
          rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal]
          exact hqRow
        rw [hPosQCall]
        dsimp only
        rw [RePPL.Distributions.Categorical.Law.reduce_laneTotal, laneTotal_eq_zero_iff]
        intro z
        by_cases hjz : j x z = NNReal.zero
        · have hqz : q x z = NNReal.zero := Classical.byContradiction fun hne => (hSupp z).mpr hne hjz
          have hjLt : base.lt (base.rat 0) (j x z).val = false := by
            rw [Bool.eq_false_iff, ne_eq, boolIndicator_lt_zero_iff, Classical.not_not]; exact hjz
          have hqLt : base.lt (base.rat 0) (q x z).val = false := by
            rw [Bool.eq_false_iff, ne_eq, boolIndicator_lt_zero_iff, Classical.not_not]; exact hqz
          rw [hjLt, hqLt]
          exact NNReal.ofRat_zero
        · have hqz : q x z ≠ NNReal.zero := (hSupp z).mp hjz
          rw [(boolIndicator_lt_zero_iff _).mpr hjz, (boolIndicator_lt_zero_iff _).mpr hqz]
          exact NNReal.ofRat_zero

omit [NeZero observations] [NeZero latents] in
/-- `logRatio` is pure. -/
@[trust_claim] theorem logRatio_pure :
    Pure (logRatio (context := context) (observations := observations) (latents := latents)) := by
  change Phrase.admitted _ = true
  have h1 : Pure (Phrase.call guardedLog
      (Assignment.cons (.tensorIndex (.tensorIndex (.var (.tail (.tail (.tail .head)))) (.var (.tail .head))) (.var .head))
        (.base Substitution.id)) :
      Val (.index [latents] :: .index [observations] ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context) (.real .all)) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) guardedLog_pure
  have h2 : Pure (Phrase.call guardedLog
      (Assignment.cons (.tensorIndex (.tensorIndex (.var (.tail (.tail .head))) (.var (.tail .head))) (.var .head))
        (.base Substitution.id)) :
      Val (.index [latents] :: .index [observations] ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context) (.real .all)) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) guardedLog_pure
  unfold logRatio
  simp [Phrase.admitted, h1, h2]

omit [NeZero observations] [NeZero latents] in
/-- `logRatio` evaluates to `cellLogRatio`. -/
@[trust_claim] theorem logRatio_eval
    (z : Shape.Index [latents]) (x : Shape.Index [observations])
    (q j : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (env : Env base context) :
    ((logRatio (context := context) (observations := observations) (latents := latents)).eval
        base logRatio_pure (z, x, q, j, env)).val =
      cellLogRatio j q x z := by
  have hp := logRatio_pure (context := context) (observations := observations) (latents := latents)
  revert hp
  unfold logRatio
  intro hp
  simp only [phrase_eval, BinaryOp.eval]
  rw [eval_call_cons_id (callee := guardedLog) guardedLog_pure rfl,
    eval_call_cons_id (callee := guardedLog) guardedLog_pure rfl]
  simp only [phrase_eval, Var.get]
  show Dedekind.sub
      (((guardedLog (context := .index [latents] :: .index [observations] ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)).eval
        base guardedLog_pure (j x z, z, x, q, j, env)).val)
      (((guardedLog (context := .index [latents] :: .index [observations] ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)).eval
        base guardedLog_pure (q x z, z, x, q, j, env)).val) = _
  rw [guardedLog_eval, guardedLog_eval]
  rfl

/-- First-order interpretation of `FiniteSDOS.jointDraw`. -/
@[trust_claim] theorem jointDraw_firstOrder {environment : FirstOrderContext context} :
    FirstOrderInterpretation
      (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
      (.product (.index [latents]) (.index [observations]))
      (jointDraw (context := context) (observations := observations) (latents := latents)) := by
  unfold jointDraw
  have hMarg : Pure (Phrase.call (marginals (observations := observations) (latents := latents))
      (Assignment.cons (.var .head) (.base Substitution.id)) :
      Val (TableMatrixTy observations latents :: context) (.tensor [observations] (.real .nonneg))) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) marginals_pure
  have hCat1 : FirstOrderInterpretation
      (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
      (.index [observations])
      (RePPL.Distributions.Categorical.Code.code observations
        (Phrase.call (marginals (observations := observations) (latents := latents))
          (Assignment.cons (.var .head) (.base Substitution.id)))) :=
    ⟨RePPL.Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure hMarg Set.univ)⟩
  have hCat2 : FirstOrderInterpretation
      (FirstOrderContext.cons (.index [observations])
        (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment))
      (.index [latents])
      (RePPL.Distributions.Categorical.Code.code latents
        (.tensorIndex (.var (.tail .head)) (.var .head))) :=
    ⟨RePPL.Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure rfl Set.univ)⟩
  exact hCat1.bind (hCat2.bind (FirstOrderInterpretation.ret rfl))

/-- Kernel delivery of `FiniteSDOS.jointDraw`: matches `jointLaw` at every environment. -/
@[trust_claim] theorem jointDraw_delivers {environment : FirstOrderContext context}
    (j : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (env : Env base context) :
    (jointDraw_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (j, env) =
      jointLaw j := by
  have hMarg : Pure (Phrase.call (marginals (observations := observations) (latents := latents))
      (Assignment.cons (.var .head) (.base Substitution.id)) :
      Val (TableMatrixTy observations latents :: context) (.tensor [observations] (.real .nonneg))) :=
    Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id) marginals_pure
  let hCat1 : FirstOrderInterpretation
      (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
      (.index [observations])
      (RePPL.Distributions.Categorical.Code.code observations
        (Phrase.call (marginals (observations := observations) (latents := latents))
          (Assignment.cons (.var .head) (.base Substitution.id)))) :=
    ⟨RePPL.Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure hMarg Set.univ)⟩
  let hCat2 : FirstOrderInterpretation
      (FirstOrderContext.cons (.index [observations])
        (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment))
      (.index [latents])
      (RePPL.Distributions.Categorical.Code.code latents
        (.tensorIndex (.var (.tail .head)) (.var .head))) :=
    ⟨RePPL.Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure rfl Set.univ)⟩
  let hRet : FirstOrderInterpretation
      (FirstOrderContext.cons (.index [latents])
        (FirstOrderContext.cons (.index [observations])
          (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)))
      (.product (.index [latents]) (.index [observations]))
      (.ret (.pair (.var .head) (.var (.tail .head)))) :=
    FirstOrderInterpretation.ret rfl
  have eqCon : (jointDraw_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (j, env) =
      (hCat1.bind (hCat2.bind hRet)).kernel (j, env) :=
    congrArg (fun k => k (j, env))
      (FirstOrderInterpretation.kernel_congr
        (jointDraw_firstOrder (environment := environment) (observations := observations) (latents := latents))
        (hCat1.bind (hCat2.bind hRet)) rfl)
  rw [eqCon, FirstOrderInterpretation.kernel_bind hCat1 (hCat2.bind hRet) (j, env)]
  have cat1Law : hCat1.kernel (j, env) = marginalLaw j := by
    rw [RePPL.Distributions.Categorical.Law.code_reading hMarg hCat1 (j, env)]
    refine congrArg (laneDraw observations) ?_
    rw [eval_call_cons_id marginals_pure rfl hMarg (j, env)]
    funext x
    simp only [phrase_eval, Var.get]
    exact marginals_eval (context := TableMatrixTy observations latents :: context) j (j, env) x
  rw [cat1Law]
  apply Measure.ext
  intro E hE
  rw [Measure.bind_apply _ _ hE]
  unfold jointLaw
  have hSwapMap : (((marginalLaw j).semiproduct (posteriorKernel j)
        (Kernel.IsSFinite.ofMarkov (posteriorKernel_isProbability j))).map
        Prod.swap (Space.swap_measurable _ _)) E =
      ((marginalLaw j).semiproduct (posteriorKernel j)
        (Kernel.IsSFinite.ofMarkov (posteriorKernel_isProbability j))) (Set.preimage Prod.swap E) :=
    Measure.map_apply _ Prod.swap (Space.swap_measurable _ _) hE
  have hSemi : ((marginalLaw j).semiproduct (posteriorKernel j)
        (Kernel.IsSFinite.ofMarkov (posteriorKernel_isProbability j))) (Set.preimage Prod.swap E) =
      lintegral (marginalLaw j) (fun x =>
        posteriorKernel j x (Set.preimage (fun z => (x, z)) (Set.preimage Prod.swap E))) :=
    Measure.semiproduct_apply _ _ _ (Space.swap_measurable _ _ hE)
  rw [hSwapMap, hSemi]
  apply lintegral_congr
  intro x
  rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_bind hCat2 hRet (x, j, env)]
  have cat2Law : hCat2.kernel (x, j, env) = posteriorKernel j x := by
    rw [RePPL.Distributions.Categorical.Law.code_reading rfl hCat2 (x, j, env)]
    simp only [phrase_eval, Var.get]
    rfl
  rw [cat2Law, Measure.bind_apply _ _ hE]
  have hStep : lintegral (posteriorKernel j x) (fun z =>
        (hRet.kernel.precomp (fun v => (v, x, j, env))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ _ (x, j, env))) z) E) =
      lintegral (posteriorKernel j x)
        (ennrealIndicator (Set.preimage (fun z => (x, z)) (Set.preimage Prod.swap E))
          (fun _ => ENNReal.one)) := by
    apply lintegral_congr
    intro z
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval rfl hRet (z, x, j, env)]
    simp only [phrase_eval, Var.get]
    classical
    by_cases hm : E (z, x)
    · rw [Measure.dirac_apply_of_mem _ _ hE hm]
      unfold ennrealIndicator
      exact (ite_eq_left (show Set.preimage (fun z => (x, z)) (Set.preimage Prod.swap E) z from hm)).symm
    · rw [Measure.dirac_apply_of_not_mem _ _ hE hm]
      unfold ennrealIndicator
      exact (ite_eq_right (show ¬ Set.preimage (fun z => (x, z)) (Set.preimage Prod.swap E) z from hm)).symm
  refine hStep.trans ?_
  have hInd := lintegral_indicator (posteriorKernel j x)
    (Set.preimage (fun z => (x, z)) (Set.preimage Prod.swap E))
    ((Space.pair_measurable (MeasurableMap.constant _ _ x) (MeasurableMap.identity _))
      (Space.swap_measurable _ _ hE))
    (fun _ => ENNReal.one)
  rw [hInd, lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]

/-- First-order interpretation of `FiniteSDOS.trialUnchecked`. -/
@[trust_claim] theorem trialUnchecked_firstOrder {environment : FirstOrderContext context} :
    FirstOrderInterpretation
      (FirstOrderContext.cons (tableMatrixFirstOrder observations latents)
        (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment))
      (.product (.product (.index [latents]) (.index [observations])) (.index [latents]))
      (trialUnchecked (context := context) (observations := observations) (latents := latents)) := by
  unfold trialUnchecked
  let ctx2 := FirstOrderContext.cons (tableMatrixFirstOrder observations latents)
    (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
  have hCallJoint : FirstOrderInterpretation ctx2
      (.product (.index [latents]) (.index [observations]))
      (Phrase.call (jointDraw (observations := observations) (latents := latents))
        (Assignment.cons (.var (.tail .head)) (.base Substitution.id))) :=
    (jointDraw_firstOrder (environment := ctx2)).call ctx2
      (Assignment.cons (.var (.tail .head)) (.base Substitution.id))
      (fun b => Meaning.Safe.of_pure (assignmentPure_cons_id ctx2 rfl b) Set.univ)
  have hCatQ : FirstOrderInterpretation
      (FirstOrderContext.cons (.product (.index [latents]) (.index [observations])) ctx2)
      (.index [latents])
      (RePPL.Distributions.Categorical.Code.code latents
        (.tensorIndex (.var (.tail .head)) (.projectSecond (.var .head)))) :=
    ⟨RePPL.Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure rfl Set.univ)⟩
  exact hCallJoint.bind (hCatQ.bind (FirstOrderInterpretation.ret rfl))

/-- Kernel delivery of `FiniteSDOS.trialUnchecked`. -/
@[trust_claim] theorem trialUnchecked_delivers {environment : FirstOrderContext context}
    (q j : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (env : Env base context) :
    (trialUnchecked_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (q, j, env) =
      (jointLaw j).semiproduct
        ((proposalKernel q).precomp Prod.snd (Space.second_measurable _ _))
        (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability q p.2) := by
  let ctx2 := FirstOrderContext.cons (tableMatrixFirstOrder observations latents)
    (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
  have argsPure : ∀ {t : Ty} (b : Var (TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: TableMatrixTy observations latents :: context) t),
      Pure ((Assignment.cons (.var (.tail .head)) (.base Substitution.id)).get b) :=
    fun {t} b => assignmentPure_cons_id ctx2 rfl b
  let hCallJoint : FirstOrderInterpretation ctx2
      (.product (.index [latents]) (.index [observations]))
      (Phrase.call (jointDraw (observations := observations) (latents := latents))
        (Assignment.cons (.var (.tail .head)) (.base Substitution.id))) :=
    (jointDraw_firstOrder (environment := ctx2)).call ctx2
      (Assignment.cons (.var (.tail .head)) (.base Substitution.id))
      (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ)
  let hCatQ : FirstOrderInterpretation
      (FirstOrderContext.cons (.product (.index [latents]) (.index [observations])) ctx2)
      (.index [latents])
      (RePPL.Distributions.Categorical.Code.code latents
        (.tensorIndex (.var (.tail .head)) (.projectSecond (.var .head)))) :=
    ⟨RePPL.Distributions.Categorical.Law.code_safe (Meaning.Safe.of_pure rfl Set.univ)⟩
  let hRet : FirstOrderInterpretation
      (FirstOrderContext.cons (.index [latents])
        (FirstOrderContext.cons (.product (.index [latents]) (.index [observations])) ctx2))
      (.product (.product (.index [latents]) (.index [observations])) (.index [latents]))
      (.ret (.pair (.var (.tail .head)) (.var .head))) :=
    FirstOrderInterpretation.ret rfl
  have eqCon : (trialUnchecked_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (q, j, env) =
      (hCallJoint.bind (hCatQ.bind hRet)).kernel (q, j, env) :=
    congrArg (fun k => k (q, j, env))
      (FirstOrderInterpretation.kernel_congr
        (trialUnchecked_firstOrder (environment := environment) (observations := observations) (latents := latents))
        (hCallJoint.bind (hCatQ.bind hRet)) rfl)
  rw [eqCon, FirstOrderInterpretation.kernel_bind hCallJoint (hCatQ.bind hRet) (q, j, env)]
  have jointCallEq : hCallJoint.kernel (q, j, env) = jointLaw j := by
    rw [FirstOrderInterpretation.kernel_call_apply hCallJoint
        (jointDraw_firstOrder (environment := ctx2)) argsPure
        (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ) (q, j, env),
      subst_eval_cons_id (.var (.tail .head)) rfl argsPure (q, j, env),
      jointDraw_delivers (environment := ctx2)]
    simp only [phrase_eval, Var.get]
  rw [jointCallEq]
  apply Measure.ext
  intro E hE
  rw [Measure.bind_apply _ _ hE, Measure.semiproduct_apply _ _ _ hE]
  apply lintegral_congr
  intro pair
  rw [Kernel.precomp_apply, Kernel.precomp_apply,
    FirstOrderInterpretation.kernel_bind hCatQ hRet (pair, q, j, env)]
  have catQLaw : hCatQ.kernel (pair, q, j, env) = proposalKernel q pair.2 := by
    rw [RePPL.Distributions.Categorical.Law.code_reading rfl hCatQ (pair, q, j, env)]
    simp only [phrase_eval, Var.get]
    rfl
  rw [catQLaw, Measure.bind_apply _ _ hE]
  have hStep : lintegral (proposalKernel q pair.2) (fun z' =>
        (hRet.kernel.precomp (fun v => (v, pair, q, j, env))
          (Space.pair_measurable (MeasurableMap.identity _)
            (MeasurableMap.constant _ _ (pair, q, j, env))) z') E) =
      lintegral (proposalKernel q pair.2)
        (ennrealIndicator (Set.preimage (fun z' => (pair, z')) E) (fun _ => ENNReal.one)) := by
    apply lintegral_congr
    intro z'
    rw [Kernel.precomp_apply, FirstOrderInterpretation.kernel_ret_eval rfl hRet (z', pair, q, j, env)]
    simp only [phrase_eval, Var.get]
    classical
    by_cases hm : E (pair, z')
    · rw [Measure.dirac_apply_of_mem _ _ hE hm]
      unfold ennrealIndicator
      exact (ite_eq_left (show Set.preimage (fun z' => (pair, z')) E z' from hm)).symm
    · rw [Measure.dirac_apply_of_not_mem _ _ hE hm]
      unfold ennrealIndicator
      exact (ite_eq_right (show ¬ Set.preimage (fun z' => (pair, z')) E z' from hm)).symm
  refine hStep.trans ?_
  have hInd := lintegral_indicator (proposalKernel q pair.2)
    (Set.preimage (fun z' => (pair, z')) E)
    ((Space.pair_measurable (MeasurableMap.constant _ _ pair) (MeasurableMap.identity _)) hE)
    (fun _ => ENNReal.one)
  rw [hInd, lintegral_const, Measure.restrict_apply_univ, ENNReal.one_mul]
  rfl

omit [NeZero observations] [NeZero latents] in
private theorem sampleUnchecked_ret_pure :
    Pure (.binary .sub
      (Phrase.call (logRatio (observations := observations) (latents := latents))
        (Assignment.cons (.projectFirst (.projectFirst (.var .head)))
          (Assignment.cons (.projectSecond (.projectFirst (.var .head)))
            (Assignment.cons (.var (.tail .head))
              (Assignment.cons (.var (.tail (.tail .head))) (.base Substitution.id))))))
      (Phrase.call (logRatio (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var .head))
          (Assignment.cons (.projectSecond (.projectFirst (.var .head)))
            (Assignment.cons (.var (.tail .head))
              (Assignment.cons (.var (.tail (.tail .head))) (.base Substitution.id)))))) :
      Val (.product (.product (.index [latents]) (.index [observations])) (.index [latents]) ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.real .all)) := by
  have h1 : Pure (Phrase.call (logRatio (observations := observations) (latents := latents))
      (Assignment.cons (.projectFirst (.projectFirst (.var .head)))
        (Assignment.cons (.projectSecond (.projectFirst (.var .head)))
          (Assignment.cons (.var (.tail .head))
            (Assignment.cons (.var (.tail (.tail .head))) (.base Substitution.id))))) :
      Val (.product (.product (.index [latents]) (.index [observations])) (.index [latents]) ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.real .all)) :=
    Phrase.admitted_call _
      (Assignment.admits_cons (fun _ => rfl) (Assignment.admits_cons (fun _ => rfl)
        (Assignment.admits_cons (fun _ => rfl) (Assignment.admits_cons (fun _ => rfl)
          Assignment.admits_id)))) logRatio_pure
  have h2 : Pure (Phrase.call (logRatio (observations := observations) (latents := latents))
      (Assignment.cons (.projectSecond (.var .head))
        (Assignment.cons (.projectSecond (.projectFirst (.var .head)))
          (Assignment.cons (.var (.tail .head))
            (Assignment.cons (.var (.tail (.tail .head))) (.base Substitution.id))))) :
      Val (.product (.product (.index [latents]) (.index [observations])) (.index [latents]) ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (.real .all)) :=
    Phrase.admitted_call _
      (Assignment.admits_cons (fun _ => rfl) (Assignment.admits_cons (fun _ => rfl)
        (Assignment.admits_cons (fun _ => rfl) (Assignment.admits_cons (fun _ => rfl)
          Assignment.admits_id)))) logRatio_pure
  change Phrase.admitted _ = true
  simp [Phrase.admitted, h1, h2]

/-- First-order interpretation of `FiniteSDOS.sampleUnchecked`. -/
@[trust_claim] theorem sampleUnchecked_firstOrder {environment : FirstOrderContext context} :
    FirstOrderInterpretation
      (FirstOrderContext.cons (tableMatrixFirstOrder observations latents)
        (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment))
      (.real .all)
      (sampleUnchecked (context := context) (observations := observations) (latents := latents)) := by
  unfold sampleUnchecked
  let ctx2 := FirstOrderContext.cons (tableMatrixFirstOrder observations latents)
    (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
  have hCallTrial : FirstOrderInterpretation ctx2
      (.product (.product (.index [latents]) (.index [observations])) (.index [latents]))
      (Phrase.call (trialUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.var .head) (Assignment.cons (.var (.tail .head)) (.base Substitution.id)))) :=
    (trialUnchecked_firstOrder (environment := ctx2)).call ctx2
      (Assignment.cons (.var .head) (Assignment.cons (.var (.tail .head)) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (assignmentPure_cons2_id ctx2 rfl rfl b) Set.univ)
  exact hCallTrial.bind (FirstOrderInterpretation.ret sampleUnchecked_ret_pure)

/-- Kernel delivery of `FiniteSDOS.sampleUnchecked`. -/
@[trust_claim] theorem sampleUnchecked_delivers {environment : FirstOrderContext context}
    (q j : Shape.Index [observations] → Shape.Index [latents] → NNReal)
    (env : Env base context) :
    (sampleUnchecked_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (q, j, env) =
      ((jointLaw j).semiproduct
        ((proposalKernel q).precomp Prod.snd (Space.second_measurable _ _))
        (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability q p.2)).map
        (fun draw => (⟨Dedekind.sub (cellLogRatio j q draw.1.2 draw.1.1)
          (cellLogRatio j q draw.1.2 draw.2), trivial⟩ : base.Refined .all))
        (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
          (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _) := by
  let ctx2 := FirstOrderContext.cons (tableMatrixFirstOrder observations latents)
    (FirstOrderContext.cons (tableMatrixFirstOrder observations latents) environment)
  have argsPure : ∀ {t : Ty} (b : Var (TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: context) t),
      Pure ((Assignment.cons (.var .head)
        (Assignment.cons (.var (.tail .head)) (.base Substitution.id))).get b) :=
    fun {t} b => assignmentPure_cons2_id ctx2 rfl rfl b
  let hCallTrial : FirstOrderInterpretation ctx2
      (.product (.product (.index [latents]) (.index [observations])) (.index [latents]))
      (Phrase.call (trialUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.var .head) (Assignment.cons (.var (.tail .head)) (.base Substitution.id)))) :=
    (trialUnchecked_firstOrder (environment := ctx2)).call ctx2
      (Assignment.cons (.var .head) (Assignment.cons (.var (.tail .head)) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ)
  let retI : FirstOrderInterpretation
      (FirstOrderContext.cons (.product (.product (.index [latents]) (.index [observations])) (.index [latents])) ctx2)
      (.real .all)
      (.ret (.binary .sub
        (Phrase.call (logRatio (observations := observations) (latents := latents))
          (Assignment.cons (.projectFirst (.projectFirst (.var .head)))
            (Assignment.cons (.projectSecond (.projectFirst (.var .head)))
              (Assignment.cons (.var (.tail .head))
                (Assignment.cons (.var (.tail (.tail .head))) (.base Substitution.id))))))
        (Phrase.call (logRatio (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var .head))
            (Assignment.cons (.projectSecond (.projectFirst (.var .head)))
              (Assignment.cons (.var (.tail .head))
                (Assignment.cons (.var (.tail (.tail .head))) (.base Substitution.id)))))))) :=
    FirstOrderInterpretation.ret sampleUnchecked_ret_pure
  have eqCon : (sampleUnchecked_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (q, j, env) =
      (hCallTrial.bind retI).kernel (q, j, env) :=
    congrArg (fun k => k (q, j, env))
      (FirstOrderInterpretation.kernel_congr
        (sampleUnchecked_firstOrder (environment := environment) (observations := observations) (latents := latents))
        (hCallTrial.bind retI) rfl)
  rw [eqCon, FirstOrderInterpretation.kernel_bind hCallTrial retI (q, j, env)]
  have trialCallEq : hCallTrial.kernel (q, j, env) =
      (jointLaw j).semiproduct
        ((proposalKernel q).precomp Prod.snd (Space.second_measurable _ _))
        (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability q p.2) := by
    have hqE : (Val.var .head : Val (TableMatrixTy observations latents ::
        TableMatrixTy observations latents :: context) (TableMatrixTy observations latents)).eval
        base rfl (q, j, env) = q := by simp only [phrase_eval, Var.get]
    have hjE : (Val.var (.tail .head) : Val (TableMatrixTy observations latents ::
        TableMatrixTy observations latents :: context) (TableMatrixTy observations latents)).eval
        base rfl (q, j, env) = j := by simp only [phrase_eval, Var.get]
    rw [FirstOrderInterpretation.kernel_call_apply hCallTrial
        (trialUnchecked_firstOrder (environment := ctx2)) argsPure
        (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ) (q, j, env),
      subst_eval_cons2_id (.var .head) (.var (.tail .head)) rfl rfl argsPure (q, j, env),
      hqE, hjE, trialUnchecked_delivers (environment := ctx2)]
  rw [trialCallEq]
  refine (congrArg (Measure.bind _) (Kernel.ext fun draw => ?_)).trans (Measure.bind_deterministic _ _ _)
  rw [Kernel.precomp_apply, Kernel.deterministic_apply]
  refine (FirstOrderInterpretation.kernel_ret_eval sampleUnchecked_ret_pure retI (draw, q, j, env)).trans ?_
  apply congrArg (Measure.dirac (realSpace .all))
  apply Subtype.ext
  simp only [phrase_eval, BinaryOp.eval]
  rw [eval_call_cons4_id (callee := logRatio) logRatio_pure rfl rfl rfl rfl,
    eval_call_cons4_id (callee := logRatio) logRatio_pure rfl rfl rfl rfl]
  simp only [phrase_eval, Var.get]
  show Dedekind.sub
      (((logRatio (context := .product (.product (.index [latents]) (.index [observations])) (.index [latents]) ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (observations := observations) (latents := latents)).eval
        base logRatio_pure (draw.1.1, draw.1.2, q, j, draw, q, j, env)).val)
      (((logRatio (context := .product (.product (.index [latents]) (.index [observations])) (.index [latents]) ::
        TableMatrixTy observations latents :: TableMatrixTy observations latents :: context)
        (observations := observations) (latents := latents)).eval
        base logRatio_pure (draw.2, draw.1.2, q, j, draw, q, j, env)).val) = _
  rw [logRatio_eval, logRatio_eval]

omit [NeZero observations] [NeZero latents] in
private theorem sample_scrutinee_pure :
    Pure (.ite
      (Phrase.call (valid (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var .head))
          (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
      (.inl .unit) (.inr .unit) :
      Val (TableTy observations latents :: context) (.sum .unit .unit)) := by
  have hCall : Pure (Phrase.call (valid (observations := observations) (latents := latents))
      (Assignment.cons (.projectSecond (.var .head))
        (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))) :
      Val (TableTy observations latents :: context) .bool) :=
    Phrase.admitted_call _
      (Assignment.admits_cons (fun _ => rfl) (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id))
      valid_pure
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total, hCall]

/-- First-order interpretation of the guarded `FiniteSDOS.sample` program. -/
@[trust_claim] theorem sample_firstOrder {environment : FirstOrderContext context} :
    FirstOrderInterpretation
      (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
      extResultFirstOrder
      (sample (context := context) (observations := observations) (latents := latents)) := by
  unfold sample
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  let ctxU := FirstOrderContext.cons .unit ctx1
  have hCallSample : FirstOrderInterpretation ctxU (.real .all)
      (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var (.tail .head)))
          (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))) :=
    (sampleUnchecked_firstOrder (environment := ctxU)).call ctxU
      (Assignment.cons (.projectSecond (.var (.tail .head)))
        (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (assignmentPure_cons2_id ctxU rfl rfl b) Set.univ)
  exact FirstOrderInterpretation.sumCases .unit .unit sample_scrutinee_pure
    (hCallSample.bind (FirstOrderInterpretation.ret rfl))
    (FirstOrderInterpretation.ret rfl)

/-- Kernel delivery of `FiniteSDOS.sample` on valid table pairs. -/
@[trust_claim] theorem sample_delivers_valid {environment : FirstOrderContext context}
    (tables : (Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal))
    (env : Env base context)
    (hValid : ValidTables tables.1 tables.2) :
    ((sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (tables, env)).map extSumToCarrier extSumToCarrier_measurable =
      (((jointLaw tables.1).semiproduct
        ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
        (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2)).map
        (fun draw => Sum.inr (Dedekind.sub
          (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
          (cellLogRatio tables.1 tables.2 draw.1.2 draw.2)))
        (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
          (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _)) := by
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  let ctxU := FirstOrderContext.cons .unit ctx1
  have argsPure : ∀ {t : Ty} (b : Var (TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: .unit :: TableTy observations latents :: context) t),
      Pure ((Assignment.cons (.projectSecond (.var (.tail .head)))
        (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id))).get b) :=
    fun {t} b => assignmentPure_cons2_id ctxU rfl rfl b
  let hCallSample : FirstOrderInterpretation ctxU (.real .all)
      (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var (.tail .head)))
          (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))) :=
    (sampleUnchecked_firstOrder (environment := ctxU)).call ctxU
      (Assignment.cons (.projectSecond (.var (.tail .head)))
        (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ)
  let hRetInr : FirstOrderInterpretation (FirstOrderContext.cons (.real .all) ctxU)
      extResultFirstOrder (.ret (.inr (.var .head))) := FirstOrderInterpretation.ret rfl
  let hLeft := hCallSample.bind hRetInr
  let hRight : FirstOrderInterpretation ctxU extResultFirstOrder (.ret (.inl .unit)) :=
    FirstOrderInterpretation.ret rfl
  have hSum : (sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (tables, env) =
      Sum.elim (fun value => hLeft.kernel (value, tables, env))
        (fun value => hRight.kernel (value, tables, env))
        ((Phrase.ite
          (Phrase.call (valid (observations := observations) (latents := latents))
            (Assignment.cons (.projectSecond (.var .head))
              (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
          (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env)) :=
    FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
      (sample_firstOrder (environment := environment) (observations := observations) (latents := latents))
      hLeft hRight sample_scrutinee_pure (tables, env)
  have hScrutEval : (Phrase.ite
      (Phrase.call (valid (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var .head))
          (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
      (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env) = Sum.inl () := by
    simp only [phrase_eval]
    have hValT : (Phrase.call (valid (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var .head))
          (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id)))).eval base
        (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl)
          (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id)) valid_pure) (tables, env) = true := by
      rw [eval_call_cons2_id (callee := valid) valid_pure rfl rfl]
      simp only [phrase_eval, Var.get]
      exact (valid_eval_iff (context := TableTy observations latents :: context)
        tables.2 tables.1 (tables, env)).mpr hValid
    rw [hValT]
  rw [hSum, hScrutEval]
  have hCallEq : hCallSample.kernel ((), tables, env) =
      ((jointLaw tables.1).semiproduct
        ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
        (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2)).map
        (fun draw => (⟨Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
          (cellLogRatio tables.1 tables.2 draw.1.2 draw.2), trivial⟩ : base.Refined .all))
        (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
          (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _) := by
    have hqE : (Phrase.projectSecond (.var (.tail .head)) :
        Val (.unit :: TableTy observations latents :: context) (TableMatrixTy observations latents)).eval
        base rfl ((), tables, env) = tables.2 := by simp only [phrase_eval, Var.get]
    have hjE : (Phrase.projectFirst (.var (.tail .head)) :
        Val (.unit :: TableTy observations latents :: context) (TableMatrixTy observations latents)).eval
        base rfl ((), tables, env) = tables.1 := by simp only [phrase_eval, Var.get]
    rw [FirstOrderInterpretation.kernel_call_apply hCallSample
        (sampleUnchecked_firstOrder (environment := ctxU)) argsPure
        (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ) ((), tables, env),
      subst_eval_cons2_id (.projectSecond (.var (.tail .head))) (.projectFirst (.var (.tail .head)))
        rfl rfl argsPure ((), tables, env),
      hqE, hjE, sampleUnchecked_delivers (environment := ctxU)]
  have hBranchEq : hLeft.kernel ((), tables, env) =
      (hCallSample.kernel ((), tables, env)).map Sum.inr
        (fun {_} hE => ((Space.sum_measurable_iff (Space.discrete Unit) (realSpace .all) _).mp hE).2) := by
    refine (FirstOrderInterpretation.kernel_bind hCallSample hRetInr ((), tables, env)).trans ?_
    refine (congrArg (Measure.bind _) (Kernel.ext fun v => ?_)).trans (Measure.bind_deterministic _ _ _)
    rw [Kernel.precomp_apply, Kernel.deterministic_apply]
    refine (FirstOrderInterpretation.kernel_ret_eval rfl hRetInr (v, (), tables, env)).trans ?_
    simp only [phrase_eval, Var.get]
  change (hLeft.kernel ((), tables, env)).map extSumToCarrier extSumToCarrier_measurable = _
  apply Measure.ext
  intro E hE
  have hE1 : extResultFirstOrder.space.Measurable (Set.preimage extSumToCarrier E) :=
    extSumToCarrier_measurable hE
  have hE2 : (realSpace .all).Measurable (Set.preimage Sum.inr (Set.preimage extSumToCarrier E)) :=
    ((Space.sum_measurable_iff (Space.discrete Unit) (realSpace .all) _).mp hE1).2
  calc
    ((hLeft.kernel ((), tables, env)).map extSumToCarrier extSumToCarrier_measurable) E
        = (hLeft.kernel ((), tables, env)) (Set.preimage extSumToCarrier E) :=
          Measure.map_apply _ _ extSumToCarrier_measurable hE
    _ = ((hCallSample.kernel ((), tables, env)).map Sum.inr
          (fun {_} hS => ((Space.sum_measurable_iff (Space.discrete Unit) (realSpace .all) _).mp hS).2))
          (Set.preimage extSumToCarrier E) :=
          congrArg (fun m => m (Set.preimage extSumToCarrier E)) hBranchEq
    _ = (hCallSample.kernel ((), tables, env)) (Set.preimage Sum.inr (Set.preimage extSumToCarrier E)) :=
          Measure.map_apply _ _ _ hE1
    _ = (((jointLaw tables.1).semiproduct
            ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
            (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2)).map
          (fun draw => (⟨Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
            (cellLogRatio tables.1 tables.2 draw.1.2 draw.2), trivial⟩ : base.Refined .all))
          (discrete_triple_from_measurable _ (Shape.mem_enumerate [latents])
            _ (Shape.mem_enumerate [observations]) _))
          (Set.preimage Sum.inr (Set.preimage extSumToCarrier E)) :=
          congrArg (fun m => m (Set.preimage Sum.inr (Set.preimage extSumToCarrier E))) hCallEq
    _ = ((jointLaw tables.1).semiproduct
          ((proposalKernel tables.2).precomp Prod.snd (Space.second_measurable _ _))
          (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tables.2 p.2))
          (Set.preimage (fun draw => (⟨Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
            (cellLogRatio tables.1 tables.2 draw.1.2 draw.2), trivial⟩ : base.Refined .all))
            (Set.preimage Sum.inr (Set.preimage extSumToCarrier E))) :=
          Measure.map_apply _ _ _ hE2
    _ = _ := (Measure.map_apply _ _ _ hE).symm

/-- Kernel delivery of `FiniteSDOS.sample` on invalid table pairs: returns
`dirac (inl ())` without consuming randomness. -/
@[trust_claim] theorem sample_delivers_invalid {environment : FirstOrderContext context}
    (tables : (Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal))
    (env : Env base context)
    (hInvalid : ¬ ValidTables tables.1 tables.2) :
    ((sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (tables, env)).map extSumToCarrier extSumToCarrier_measurable =
      Measure.dirac (Space.sum (Space.discrete Unit) borel) (.inl ()) := by
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  let ctxU := FirstOrderContext.cons .unit ctx1
  let hCallSample : FirstOrderInterpretation ctxU (.real .all)
      (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var (.tail .head)))
          (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))) :=
    (sampleUnchecked_firstOrder (environment := ctxU)).call ctxU
      (Assignment.cons (.projectSecond (.var (.tail .head)))
        (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (assignmentPure_cons2_id ctxU rfl rfl b) Set.univ)
  let hRetInr : FirstOrderInterpretation (FirstOrderContext.cons (.real .all) ctxU)
      extResultFirstOrder (.ret (.inr (.var .head))) := FirstOrderInterpretation.ret rfl
  let hLeft := hCallSample.bind hRetInr
  let hRight : FirstOrderInterpretation ctxU extResultFirstOrder (.ret (.inl .unit)) :=
    FirstOrderInterpretation.ret rfl
  have hSum : (sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (tables, env) =
      Sum.elim (fun value => hLeft.kernel (value, tables, env))
        (fun value => hRight.kernel (value, tables, env))
        ((Phrase.ite
          (Phrase.call (valid (observations := observations) (latents := latents))
            (Assignment.cons (.projectSecond (.var .head))
              (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
          (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env)) :=
    FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
      (sample_firstOrder (environment := environment) (observations := observations) (latents := latents))
      hLeft hRight sample_scrutinee_pure (tables, env)
  have hScrutEval : (Phrase.ite
      (Phrase.call (valid (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var .head))
          (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
      (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env) = Sum.inr () := by
    simp only [phrase_eval]
    have hValF : (Phrase.call (valid (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var .head))
          (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id)))).eval base
        (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl)
          (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id)) valid_pure) (tables, env) = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_call_cons2_id (callee := valid) valid_pure rfl rfl]
      simp only [phrase_eval, Var.get]
      rw [valid_eval_iff (context := TableTy observations latents :: context)
        tables.2 tables.1 (tables, env)]
      exact hInvalid
    rw [hValF]
  rw [hSum, hScrutEval]
  change (hRight.kernel ((), tables, env)).map extSumToCarrier extSumToCarrier_measurable = _
  rw [FirstOrderInterpretation.kernel_ret_eval rfl hRight ((), tables, env)]
  simp only [phrase_eval]
  exact Measure.map_dirac extSumToCarrier extSumToCarrier_measurable (.inl ())

/-- End-to-end certification of the λCh `FiniteSDOS.sample` program:
unconditionally delivers an `upperBoundExt` on `jointJeffreysAgainst` across all
table pairs, returning `inl ()` (`+∞`) on invalid/missing-support tables and
exact `ExpectedJeffreys` on every valid table pair. -/
@[trust_claim] theorem sample_upperBoundExt {environment : FirstOrderContext context} :
    upperBoundExt
      (fun input : Env base (TableTy observations latents :: context) =>
        EReal.ofENNReal (jointJeffreysAgainst
          (jointLaw input.1.1)
          (proposalKernel input.1.2)
          (Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x)))
      ⟨(sample_firstOrder (environment := environment) (observations := observations)
          (latents := latents)).kernel,
        fun _ v => extSumToCarrier v⟩ := by
  rintro ⟨tables, env⟩
  classical
  have extMeas : MeasurableMap extResultFirstOrder.space (Space.sum (Space.discrete Unit) borel)
      extSumToCarrier :=
    MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit))
      (Space.comap_map Subtype.val borel)
  let mappedK : Kernel (Space.discrete ((Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal)))
      (Space.sum (Space.discrete Unit) borel) :=
    { toFun := fun tbl =>
        if _ : ValidTables tbl.1 tbl.2 then
          (((jointLaw tbl.1).semiproduct
            ((proposalKernel tbl.2).precomp Prod.snd (Space.second_measurable _ _))
            (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tbl.2 p.2)).map
            (fun draw => Sum.inr (Dedekind.sub (cellLogRatio tbl.1 tbl.2 draw.1.2 draw.1.1)
              (cellLogRatio tbl.1 tbl.2 draw.1.2 draw.2)))
            (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
              (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _))
        else Measure.dirac (Space.sum (Space.discrete Unit) borel) (.inl ())
      measurable := fun {_} _ =>
        ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _) }
  have ⟨m, hUp, hLe⟩ := finiteSDOS_guarded_upperBoundExt mappedK
    (fun tbl hv => by dsimp only [mappedK]; rw [dite_eq_left hv])
    (fun tbl hi => by dsimp only [mappedK]; rw [dite_eq_right hi])
    tables
  have hMapEq : ((sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel (tables, env)).map extSumToCarrier extSumToCarrier_measurable =
      mappedK tables := by
    by_cases hv : ValidTables tables.1 tables.2
    · dsimp only [mappedK]; rw [dite_eq_left hv]
      exact sample_delivers_valid (environment := environment) tables env hv
    · dsimp only [mappedK]; rw [dite_eq_right hv]
      exact sample_delivers_invalid (environment := environment) tables env hv
  refine ⟨m, ?_, hLe⟩
  rw [← hMapEq] at hUp
  have inlMeas : (Space.sum (Space.discrete Unit) borel).Measurable (fun v => v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage (Sum.inr : Carrier → Unit ⊕ Carrier)
        (fun v : Unit ⊕ Carrier => v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ borel.empty
  rcases hUp with ⟨hPos, rfl⟩ | ⟨hAE, v, hInt, rfl⟩
  · refine Or.inl ⟨?_, rfl⟩
    rw [Measure.map_apply _ _ extSumToCarrier_measurable inlMeas] at hPos
    exact hPos
  · refine Or.inr ⟨?_, v, ?_, rfl⟩
    · exact (Measure.ae_map_iff extSumToCarrier extSumToCarrier_measurable
        ((Space.sum (Space.discrete Unit) borel).complement inlMeas)).mp hAE
    · exact hasRealIntegral_comap_of_map_eq extSumToCarrier_measurable rfl hInt

/-- On every valid table pair, the λCh `FiniteSDOS.sample` program is exact
(both `UpperExtendedIntegral` and `LowerExtendedIntegral` equal
`ExpectedJeffreys`). -/
@[trust_claim] theorem sample_exact_of_valid {environment : FirstOrderContext context}
    (tables : (Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal))
    (env : Env base context)
    (hValid : ValidTables tables.1 tables.2) :
    UpperExtendedIntegral
        ((sample_firstOrder (environment := environment) (observations := observations)
          (latents := latents)).kernel (tables, env))
        extSumToCarrier
        (EReal.ofENNReal (jointJeffreysAgainst
          (jointLaw tables.1) (proposalKernel tables.2)
          (Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x))) ∧
      LowerExtendedIntegral
        ((sample_firstOrder (environment := environment) (observations := observations)
          (latents := latents)).kernel (tables, env))
        extSumToCarrier
        (EReal.ofENNReal (jointJeffreysAgainst
          (jointLaw tables.1) (proposalKernel tables.2)
          (Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x))) := by
  have extMeas : MeasurableMap extResultFirstOrder.space (Space.sum (Space.discrete Unit) borel)
      extSumToCarrier :=
    MeasurableMap.sum_map (MeasurableMap.identity (Space.discrete Unit))
      (Space.comap_map Subtype.val borel)
  let mappedK : Kernel (Space.discrete ((Shape.Index [observations] → Shape.Index [latents] → NNReal) ×
      (Shape.Index [observations] → Shape.Index [latents] → NNReal)))
      (Space.sum (Space.discrete Unit) borel) :=
    { toFun := fun tbl =>
        (((jointLaw tbl.1).semiproduct
          ((proposalKernel tbl.2).precomp Prod.snd (Space.second_measurable _ _))
          (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability tbl.2 p.2)).map
          (fun draw => Sum.inr (Dedekind.sub (cellLogRatio tbl.1 tbl.2 draw.1.2 draw.1.1)
            (cellLogRatio tbl.1 tbl.2 draw.1.2 draw.2)))
          (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
            (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _))
      measurable := fun {_} _ =>
        ENNRealMeasurable.of_measurableMap (MeasurableMap.from_discrete ennrealBorel _) }
  have ⟨hUp, hLo⟩ := finiteSDOS_guarded_exact_of_valid mappedK (fun _ _ => rfl) hValid
  have hMapEq := sample_delivers_valid (environment := environment) tables env hValid
  change ((sample_firstOrder (environment := environment) (observations := observations)
      (latents := latents)).kernel (tables, env)).map extSumToCarrier extSumToCarrier_measurable =
    mappedK tables at hMapEq
  rw [← hMapEq] at hUp hLo
  have inlMeas : (Space.sum (Space.discrete Unit) borel).Measurable (fun v => v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage (Sum.inr : Carrier → Unit ⊕ Carrier)
        (fun v : Unit ⊕ Carrier => v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ borel.empty
  constructor
  · rcases hUp with ⟨hPos, hTop⟩ | ⟨hAE, v, hInt, hEq⟩
    · change (((sample_firstOrder (environment := environment) (observations := observations)
          (latents := latents)).kernel (tables, env)).map extSumToCarrier extSumToCarrier_measurable)
          (fun v => v = .inl ()) ≠ ENNReal.zero at hPos
      rw [Measure.map_apply _ _ extSumToCarrier_measurable inlMeas] at hPos
      exact Or.inl ⟨hPos, hTop⟩
    · exact Or.inr ⟨(Measure.ae_map_iff extSumToCarrier extSumToCarrier_measurable
        ((Space.sum (Space.discrete Unit) borel).complement inlMeas)).mp hAE,
        v, hasRealIntegral_comap_of_map_eq extSumToCarrier_measurable rfl hInt, hEq⟩
  · rcases hLo with ⟨hPos, hBot⟩ | ⟨hAE, v, hInt, hEq⟩
    · change (((sample_firstOrder (environment := environment) (observations := observations)
          (latents := latents)).kernel (tables, env)).map extSumToCarrier extSumToCarrier_measurable)
          (fun v => v = .inl ()) ≠ ENNReal.zero at hPos
      rw [Measure.map_apply _ _ extSumToCarrier_measurable inlMeas] at hPos
      exact Or.inl ⟨hPos, hBot⟩
    · exact Or.inr ⟨(Measure.ae_map_iff extSumToCarrier extSumToCarrier_measurable
        ((Space.sum (Space.discrete Unit) borel).complement inlMeas)).mp hAE,
        v, hasRealIntegral_comap_of_map_eq extSumToCarrier_measurable rfl hInt, hEq⟩

omit [NeZero observations] [NeZero latents] in
private theorem sdos_average_call_pure {count : Nat} [NeZero count] :
    Pure (.inr (Phrase.call (SDOS.average (count := count))
      (Assignment.cons (SDOS.countValue (count := count))
        (Assignment.cons (.var .head) (.base Substitution.id)))) :
      Val (.tensor [count] (.real .all) :: .unit :: TableTy observations latents :: context)
        (.sum .unit (.real .all))) := by
  have hAvg : Pure (SDOS.average (count := count) (context := .tensor [count] (.real .all) ::
      .unit :: TableTy observations latents :: context)) := rfl
  have hCnt : Pure (SDOS.countValue (count := count) (context := .tensor [count] (.real .all) ::
      .unit :: TableTy observations latents :: context)) := rfl
  have hCall : Pure (Phrase.call (SDOS.average (count := count))
      (Assignment.cons (SDOS.countValue (count := count))
        (Assignment.cons (.var .head) (.base Substitution.id))) :
      Val (.tensor [count] (.real .all) :: .unit :: TableTy observations latents :: context)
        (.real .all)) :=
    Phrase.admitted_call _
      (Assignment.admits_cons (fun _ => hCnt) (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id))
      hAvg
  change Phrase.admitted _ = true
  simp [Phrase.admitted, Ty.total, hCall]

/-- First-order interpretation of the `count`-replicate `FiniteSDOS.estimate` program. -/
@[trust_claim] theorem estimate_firstOrder {count : Nat} [NeZero count]
    {environment : FirstOrderContext context} :
    FirstOrderInterpretation
      (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
      extResultFirstOrder
      (estimate (context := context) (observations := observations) (latents := latents)
        (count := count)) := by
  unfold estimate
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  let ctxU := FirstOrderContext.cons .unit ctx1
  let ctxUU := FirstOrderContext.cons .unit ctxU
  have hBody : FirstOrderInterpretation ctxUU (.real .all)
      (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
          (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id)))) :=
    (sampleUnchecked_firstOrder (environment := ctxUU)).call ctxUU
      (Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
        (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (assignmentPure_cons2_id ctxUU rfl rfl b) Set.univ)
  have hVmap : FirstOrderInterpretation ctxU (.tensor [count] (.real .all))
      (.vmap (.tabulate .unit)
        (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
            (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id))))) :=
    FirstOrderInterpretation.vmap .unit rfl hBody
  exact FirstOrderInterpretation.sumCases .unit .unit sample_scrutinee_pure
    (hVmap.bind (FirstOrderInterpretation.ret (sdos_average_call_pure (count := count))))
    (FirstOrderInterpretation.ret rfl)

/-- End-to-end certification of the `count`-replicate `vmap` estimator
`FiniteSDOS.estimate`: delivers `upperBoundExt` on `jointJeffreysAgainst`
unconditionally (returning `inl ()` → `+∞` on invalid tables without consuming
randomness, and averaging `count` independent draws with exact expectation
`ExpectedJeffreys` on every valid table pair). -/
@[trust_claim] theorem estimate_upperBoundExt {count : Nat} [NeZero count]
    {environment : FirstOrderContext context} :
    upperBoundExt
      (fun input : Env base (TableTy observations latents :: context) =>
        EReal.ofENNReal (jointJeffreysAgainst
          (jointLaw input.1.1)
          (proposalKernel input.1.2)
          (Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x)))
      ⟨(estimate_firstOrder (count := count) (environment := environment)
          (observations := observations) (latents := latents)).kernel,
        fun _ v => extSumToCarrier v⟩ := by
  rintro ⟨tables, env⟩
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  let ctxU := FirstOrderContext.cons .unit ctx1
  let ctxUU := FirstOrderContext.cons .unit ctxU
  have argsPure : ∀ {t : Ty} (b : Var (TableMatrixTy observations latents ::
      TableMatrixTy observations latents :: .unit :: .unit :: TableTy observations latents :: context) t),
      Pure ((Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
        (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id))).get b) :=
    fun {t} b => assignmentPure_cons2_id ctxUU rfl rfl b
  let hBody : FirstOrderInterpretation ctxUU (.real .all)
      (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
        (Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
          (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id)))) :=
    (sampleUnchecked_firstOrder (environment := ctxUU)).call ctxUU
      (Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
        (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id)))
      (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ)
  let hVmap : FirstOrderInterpretation ctxU (.tensor [count] (.real .all))
      (.vmap (.tabulate .unit)
        (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var (.tail (.tail .head))))
            (Assignment.cons (.projectFirst (.var (.tail (.tail .head)))) (.base Substitution.id))))) :=
    FirstOrderInterpretation.vmap .unit rfl hBody
  let hRetAvg : FirstOrderInterpretation (FirstOrderContext.cons (.tensor [count] (.real .all)) ctxU)
      extResultFirstOrder
      (.ret (.inr (Phrase.call (SDOS.average (count := count))
        (Assignment.cons (SDOS.countValue (count := count))
          (Assignment.cons (.var .head) (.base Substitution.id)))))) :=
    FirstOrderInterpretation.ret (sdos_average_call_pure (count := count))
  let hLeft := hVmap.bind hRetAvg
  let hRight : FirstOrderInterpretation ctxU extResultFirstOrder (.ret (.inl .unit)) :=
    FirstOrderInterpretation.ret rfl
  have hSum : (estimate_firstOrder (count := count) (environment := environment)
        (observations := observations) (latents := latents)).kernel (tables, env) =
      Sum.elim (fun value => hLeft.kernel (value, tables, env))
        (fun value => hRight.kernel (value, tables, env))
        ((Phrase.ite
          (Phrase.call (valid (observations := observations) (latents := latents))
            (Assignment.cons (.projectSecond (.var .head))
              (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
          (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env)) :=
    FirstOrderInterpretation.kernel_sumCases_apply .unit .unit
      (estimate_firstOrder (count := count) (environment := environment)
        (observations := observations) (latents := latents))
      hLeft hRight sample_scrutinee_pure (tables, env)
  have inlMeas : extResultFirstOrder.space.Measurable (fun v => extSumToCarrier v = .inl ()) := by
    refine (Space.sum_measurable_iff _ _ _).mpr ⟨Space.discrete_measurable _, ?_⟩
    have emptyR : Set.preimage (Sum.inr : base.Refined .all → (Ty.sum .unit (.real .all)).denote base)
        (fun v => extSumToCarrier v = .inl ()) = Set.empty :=
      Set.ext fun _ => ⟨fun h => (by cases h), False.elim⟩
    exact emptyR ▸ (realSpace .all).empty
  classical
  by_cases hValid : ValidTables tables.1 tables.2
  · have hScrutEval : (Phrase.ite
        (Phrase.call (valid (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var .head))
            (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
        (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env) = Sum.inl () := by
      simp only [phrase_eval]
      have hValT : (Phrase.call (valid (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var .head))
            (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id)))).eval base
          (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl)
            (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id)) valid_pure) (tables, env) = true := by
        rw [eval_call_cons2_id (callee := valid) valid_pure rfl rfl]
        simp only [phrase_eval, Var.get]
        exact (valid_eval_iff (context := TableTy observations latents :: context)
          tables.2 tables.1 (tables, env)).mpr hValid
      rw [hValT]
    have hPosCount : 0 < count := Nat.pos_of_neZero count
    have hBaseSample : FirstOrderInterpretation ctxU (.real .all)
        (Phrase.call (sampleUnchecked (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var (.tail .head)))
            (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))) :=
      (sampleUnchecked_firstOrder (environment := ctxU)).call ctxU
        (Assignment.cons (.projectSecond (.var (.tail .head)))
          (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id)))
        (fun b => Meaning.Safe.of_pure (assignmentPure_cons2_id ctxU rfl rfl b) Set.univ)
    have hBaseDelivers : ∀ (ρ : Env base (.unit :: TableTy observations latents :: context)),
        hBaseSample.kernel ρ =
          ((jointLaw ρ.2.1.1).semiproduct
            ((proposalKernel ρ.2.1.2).precomp Prod.snd (Space.second_measurable _ _))
            (Kernel.IsSFinite.ofMarkov fun p => proposalKernel_isProbability ρ.2.1.2 p.2)).map
            (fun draw => (⟨Dedekind.sub (cellLogRatio ρ.2.1.1 ρ.2.1.2 draw.1.2 draw.1.1)
              (cellLogRatio ρ.2.1.1 ρ.2.1.2 draw.1.2 draw.2), trivial⟩ : base.Refined .all))
            (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
              (Shape.enumerate [observations]) (Shape.mem_enumerate [observations]) _) := by
      intro ρ
      have baseArgsPure : ∀ {t : Ty} (b : Var (TableMatrixTy observations latents ::
          TableMatrixTy observations latents :: .unit :: TableTy observations latents :: context) t),
          Pure ((Assignment.cons (.projectSecond (.var (.tail .head)))
            (Assignment.cons (.projectFirst (.var (.tail .head))) (.base Substitution.id))).get b) :=
        fun {t} b => assignmentPure_cons2_id ctxU rfl rfl b
      have hqE : (Phrase.projectSecond (.var (.tail .head)) :
          Val (.unit :: TableTy observations latents :: context) (TableMatrixTy observations latents)).eval
          base rfl ρ = ρ.2.1.2 := by simp only [phrase_eval, Var.get]
      have hjE : (Phrase.projectFirst (.var (.tail .head)) :
          Val (.unit :: TableTy observations latents :: context) (TableMatrixTy observations latents)).eval
          base rfl ρ = ρ.2.1.1 := by simp only [phrase_eval, Var.get]
      rw [FirstOrderInterpretation.kernel_call_apply hBaseSample
          (sampleUnchecked_firstOrder (environment := ctxU)) baseArgsPure
          (fun b => Meaning.Safe.of_pure (baseArgsPure b) Set.univ) ρ,
        subst_eval_cons2_id (.projectSecond (.var (.tail .head))) (.projectFirst (.var (.tail .head)))
          rfl rfl baseArgsPure ρ,
        hqE, hjE, sampleUnchecked_delivers (environment := ctxU)]
    have hVmapEq : hVmap.kernel ((), tables, env) =
        (drawsFirstOrder count hBaseSample).kernel ((), tables, env) := by
      have hTabPure : Pure (.tabulate (.var .head) :
          Val (.unit :: TableTy observations latents :: context) (.tensor [count] (.index [count]))) :=
        (FirstOrder.index [count]).total
      have hLhs := FirstOrderInterpretation.kernel_vmap_apply .unit hVmap hBody rfl ((), tables, env)
      have hRhs : (drawsFirstOrder count hBaseSample).kernel ((), tables, env) =
          (GradedKernel.product [count] fun index =>
            (hBaseSample.rename (Renaming.weaken (.index [count]))
              (FirstOrderContext.cons (.index [count]) ctxU)).graded.precomp
              (fun ρ => ((Phrase.tabulate (.var .head) :
                Val (.unit :: TableTy observations latents :: context) (.tensor [count] (.index [count]))).eval
                base hTabPure ρ index, ρ))
              (FirstOrderInterpretation.entry_measurable (.index [count]) hTabPure
                (FirstOrderInterpretation.vmap_values_safe (drawsFirstOrder count hBaseSample).safe)
                index)).kernel ((), tables, env) :=
        FirstOrderInterpretation.kernel_vmap_apply (.index [count])
          (drawsFirstOrder count hBaseSample)
          (hBaseSample.rename (Renaming.weaken (.index [count]))
            (FirstOrderContext.cons (.index [count]) ctxU))
          hTabPure ((), tables, env)
      rw [hLhs, hRhs]
      congr 1
      apply GradedKernel.product_congr [count]
      intro idx
      apply Kernel.ext
      intro ρ
      dsimp only [GradedKernel.precomp, Kernel.precomp]
      simp only [phrase_eval, Var.get]
      change hBody.kernel ((), ρ) =
        (hBaseSample.rename (Renaming.weaken (.index [count]))
          (FirstOrderContext.cons (.index [count]) ctxU)).kernel (idx, ρ)
      have hqE : (Phrase.projectSecond (.var (.tail (.tail .head))) :
          Val (.unit :: .unit :: TableTy observations latents :: context) (TableMatrixTy observations latents)).eval
          base rfl ((), ρ) = ρ.2.1.2 := by simp only [phrase_eval, Var.get]
      have hjE : (Phrase.projectFirst (.var (.tail (.tail .head))) :
          Val (.unit :: .unit :: TableTy observations latents :: context) (TableMatrixTy observations latents)).eval
          base rfl ((), ρ) = ρ.2.1.1 := by simp only [phrase_eval, Var.get]
      rw [FirstOrderInterpretation.kernel_rename_apply
          (hBaseSample.rename (Renaming.weaken (.index [count]))
            (FirstOrderContext.cons (.index [count]) ctxU))
          hBaseSample (idx, ρ),
        Renaming.eval_weaken, hBaseDelivers ρ,
        FirstOrderInterpretation.kernel_call_apply hBody
          (sampleUnchecked_firstOrder (environment := ctxUU)) argsPure
          (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ) ((), ρ),
        subst_eval_cons2_id (.projectSecond (.var (.tail (.tail .head))))
          (.projectFirst (.var (.tail (.tail .head)))) rfl rfl argsPure ((), ρ),
        hqE, hjE, sampleUnchecked_delivers (environment := ctxUU)]
    have hSingleInt : HasRealIntegral (hBaseSample.kernel ((), tables, env))
        (fun sample : base.Refined .all =>
          ((Val.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
            (.real .all)).eval base rfl (sample, (), tables, env)).val)
        (expectedValue tables.1 tables.2) := by
      rw [hBaseDelivers ((), tables, env)]
      have trialInt := finiteSDOS_trial_unbiased_of_valid hValid
      have hMapInt := HasRealIntegral.map
        (discrete_triple_from_measurable (Shape.enumerate [latents]) (Shape.mem_enumerate [latents])
          (Shape.enumerate [observations]) (Shape.mem_enumerate [observations])
          (fun draw => (⟨Dedekind.sub (cellLogRatio tables.1 tables.2 draw.1.2 draw.1.1)
            (cellLogRatio tables.1 tables.2 draw.1.2 draw.2), trivial⟩ : base.Refined .all)))
        (Space.comap_map Subtype.val borel) trialInt
      refine hMapInt.congr fun sample => ?_
      simp only [phrase_eval, Var.get]
    have hMcInt := monte_carlo_delivers count hPosCount hBaseSample rfl ((), tables, env) hSingleInt
    rw [← hVmapEq] at hMcInt
    have hAvgPure : Pure (Phrase.call (SDOS.average (count := count))
        (Assignment.cons (SDOS.countValue (count := count))
          (Assignment.cons (.var .head) (.base Substitution.id))) :
        Val (.tensor [count] (.real .all) :: .unit :: TableTy observations latents :: context)
          (.real .all)) :=
      Phrase.admitted_call (SDOS.average (count := count)
          (context := .tensor [count] (.real .all) :: .unit :: TableTy observations latents :: context))
        (Assignment.admits_cons (fun _ => (rfl : Pure (SDOS.countValue (count := count))))
          (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id)) rfl
    have avgValEq : ∀ (tbl : Shape.Index [count] → base.Refined .all),
        ((Phrase.call (SDOS.average (count := count))
          (Assignment.cons (SDOS.countValue (count := count))
            (Assignment.cons (.var .head) (.base Substitution.id)))).eval base hAvgPure
          (tbl, (), tables, env)).val =
        ((monteCarloEstimate count (.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
          (.real .all))).eval base
          (monteCarloEstimate_pure count ctxU (.real .all) rfl) (tbl, (), tables, env)).val := by
      intro tbl
      rw [monteCarloEstimate_eval count
        (integrand := (.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context) (.real .all)))
        rfl _ tbl ((), tables, env)]
      have evalLHS : ((Phrase.call (SDOS.average (count := count))
            (Assignment.cons (SDOS.countValue (count := count))
              (Assignment.cons (.var .head) (.base Substitution.id)))).eval base hAvgPure
            (tbl, (), tables, env)).val =
          Dedekind.div (base.reduceAt .sum .all rfl tbl).val (Dedekind.selection.ofRat (count : Rat)) := by
        rw [eval_call_cons2_id
          (callee := SDOS.average (count := count)
            (context := .tensor [count] (.real .all) :: .unit :: TableTy observations latents :: context))
          (hc := rfl) (hv1 := (rfl : Pure (SDOS.countValue (count := count)))) (hv2 := rfl) hAvgPure
          (tbl, (), tables, env)]
        unfold SDOS.average SDOS.countValue SDOS.countData
        simp only [phrase_eval, BinaryOp.eval, Var.get]
        change Dedekind.div (base.reduceAt .sum .all rfl tbl).val
          (Dedekind.selection.ofRat ((Surface.Literal.positive count 1 hPosCount (by decide)).val)) = _
        have rEq : (Surface.Literal.positive count 1 hPosCount (by decide)).val = (count : Rat) := by
          unfold Surface.Literal.positive
          change (count : Rat) / (1 : Rat) = (count : Rat)
          rw [Rat.div_def]
          have h1 : (1 : Rat)⁻¹ = (1 : Rat) :=
            (Rat.one_mul (1 : Rat)⁻¹).symm.trans (Rat.mul_inv_cancel (1 : Rat) (by decide))
          rw [h1]
          exact Rat.mul_one (count : Rat)
        rw [rEq]
      rw [evalLHS]
      have tblId : (fun index => (Val.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
          (.real .all)).eval base rfl (tbl index, (), tables, env)) = tbl :=
        funext fun index => by simp only [phrase_eval, Var.get]
      rw [tblId]
      have invEq : Dedekind.inverse (Dedekind.selection.ofRat (count : Rat)) =
          Dedekind.selection.ofRat (Shape.reciprocalCount [count]) := by
        have cNe : Dedekind.selection.ofRat (count : Rat) ≠ zero := by
          intro h0
          have hc := reciprocalCount_mul count hPosCount
          rw [h0, Dedekind.mul_zero] at hc
          exact one_ne_zero hc.symm
        have prod1 := reciprocalCount_mul count hPosCount
        calc
          Dedekind.inverse (Dedekind.selection.ofRat (count : Rat)) =
              Dedekind.mul Dedekind.one (Dedekind.inverse (Dedekind.selection.ofRat (count : Rat))) :=
            (Dedekind.one_mul _).symm
          _ = Dedekind.mul
                (Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
                  (Dedekind.selection.ofRat (count : Rat)))
                (Dedekind.inverse (Dedekind.selection.ofRat (count : Rat))) := by
            rw [prod1]
          _ = Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
                (Dedekind.mul (Dedekind.selection.ofRat (count : Rat))
                  (Dedekind.inverse (Dedekind.selection.ofRat (count : Rat)))) :=
            Dedekind.mul_assoc _ _ _
          _ = Dedekind.selection.ofRat (Shape.reciprocalCount [count]) := by
            rw [Dedekind.mul_inverse_cancel cNe, Dedekind.mul_one]
      change Dedekind.mul (base.reduceAt .sum .all rfl tbl).val
          (Dedekind.inverse (Dedekind.selection.ofRat (count : Rat))) =
        Dedekind.mul (Dedekind.selection.ofRat (Shape.reciprocalCount [count]))
          (base.reduceAt .sum .all rfl tbl).val
      rw [invEq, Dedekind.mul_comm]
    have avgMeas : MeasurableMap (FirstOrder.tensor [count] (.real .all)).space extResultFirstOrder.space
        (fun tbl => (Phrase.inr (Phrase.call (SDOS.average (count := count))
          (Assignment.cons (SDOS.countValue (count := count))
            (Assignment.cons (.var .head) (.base Substitution.id))))).eval
          base (sdos_average_call_pure (count := count)) (tbl, (), tables, env)) := by
      have eqFn : (fun tbl : Shape.Index [count] → base.Refined .all =>
          (Phrase.inr (Phrase.call (SDOS.average (count := count))
            (Assignment.cons (SDOS.countValue (count := count))
              (Assignment.cons (.var .head) (.base Substitution.id))))).eval
            base (sdos_average_call_pure (count := count)) (tbl, (), tables, env)) =
          (fun tbl => Sum.inr ((monteCarloEstimate count
            (.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
              (.real .all))).eval base
            (monteCarloEstimate_pure count ctxU (.real .all) rfl) (tbl, (), tables, env))) := by
        funext tbl
        simp only [phrase_eval]
        exact congrArg Sum.inr (Subtype.ext (avgValEq tbl))
      have mcMeas : ValueMeasurable (FirstOrderContext.cons (.tensor [count] (.real .all)) ctxU)
          (.real .all)
          (monteCarloEstimate count (.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
            (.real .all)))
          (monteCarloEstimate_pure count ctxU (.real .all) rfl) :=
        monteCarloEstimate_measurable (environment := ctxU) (result := FirstOrder.real .all) count
          (ValueMeasurable.var (FirstOrderContext.cons (.real .all) ctxU) .head)
      have rhsMeas : MeasurableMap (FirstOrder.tensor [count] (.real .all)).space extResultFirstOrder.space
          (fun tbl => Sum.inr ((monteCarloEstimate count
            (.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
              (.real .all))).eval base
            (monteCarloEstimate_pure count ctxU (.real .all) rfl) (tbl, (), tables, env))) :=
        MeasurableMap.comp
          (fun {_} hE => ((Space.sum_measurable_iff (Space.discrete Unit) (realSpace .all) _).mp hE).2)
          (MeasurableMap.comp mcMeas
            (Space.pair_measurable (MeasurableMap.identity _) (MeasurableMap.constant _ _ ((), tables, env))))
      intro E hE
      have preEq : Set.preimage
          (fun tbl => (Phrase.inr (Phrase.call (SDOS.average (count := count))
            (Assignment.cons (SDOS.countValue (count := count))
              (Assignment.cons (.var .head) (.base Substitution.id))))).eval
            base (sdos_average_call_pure (count := count)) (tbl, (), tables, env)) E =
          Set.preimage
          (fun tbl => Sum.inr ((monteCarloEstimate count
            (.var .head : Val (.real .all :: .unit :: TableTy observations latents :: context)
              (.real .all))).eval base
            (monteCarloEstimate_pure count ctxU (.real .all) rfl) (tbl, (), tables, env))) E :=
        congrArg (fun f => Set.preimage f E) eqFn
      rw [preEq]
      exact rhsMeas hE
    have hMap : hLeft.kernel ((), tables, env) =
        (hVmap.kernel ((), tables, env)).map
          (fun tbl => (Phrase.inr (Phrase.call (SDOS.average (count := count))
            (Assignment.cons (SDOS.countValue (count := count))
              (Assignment.cons (.var .head) (.base Substitution.id))))).eval
            base (sdos_average_call_pure (count := count)) (tbl, (), tables, env))
          avgMeas := by
      refine (FirstOrderInterpretation.kernel_bind hVmap hRetAvg ((), tables, env)).trans ?_
      refine (congrArg (Measure.bind (hVmap.kernel ((), tables, env))) (Kernel.ext fun tbl => ?_)).trans
        (Measure.bind_deterministic _ _ _)
      rw [Kernel.precomp_apply, Kernel.deterministic_apply]
      exact FirstOrderInterpretation.kernel_ret_eval (sdos_average_call_pure (count := count))
        hRetAvg (tbl, (), tables, env)
    obtain ⟨jEq, jNonneg⟩ := expectedValue_eq_jointJeffreys hValid
    refine ⟨EReal.ofReal (expectedValue tables.1 tables.2), ?_, ?_⟩
    · change UpperExtendedIntegral
        ((estimate_firstOrder (count := count) (environment := environment)
          (observations := observations) (latents := latents)).kernel (tables, env))
        extSumToCarrier _
      rw [hSum, hScrutEval]
      change UpperExtendedIntegral (hLeft.kernel ((), tables, env)) extSumToCarrier _
      rw [hMap]
      refine Or.inr ⟨?_, expectedValue tables.1 tables.2, ?_, rfl⟩
      · refine (Measure.ae_map_iff _ avgMeas (extResultFirstOrder.space.complement inlMeas)).mpr ?_
        exact Measure.ae_of_forall fun tbl h => by
          simp only [phrase_eval, extSumToCarrier] at h
          cases h
      · have payloadMeas : MeasurableMap extResultFirstOrder.space borel
            (fun v => sumPayload (extSumToCarrier v)) := by
          have eqS : (fun v => sumPayload (extSumToCarrier v)) =
              Sum.elim (fun _ => zero) (fun r : base.Refined .all => r.val) := by
            funext v
            cases v with
            | inl u => cases u; rfl
            | inr r => rfl
          rw [eqS]
          intro set hSet
          exact MeasurableMap.sum_elim (MeasurableMap.constant (Space.discrete Unit) borel zero)
            (Space.comap_map Subtype.val borel) hSet
        refine HasRealIntegral.map avgMeas payloadMeas ?_
        refine hMcInt.congr fun tbl => ?_
        simp only [phrase_eval, extSumToCarrier, sumPayload]
        exact (avgValEq tbl).symm
    · dsimp only
      rw [jEq, ereal_ofENNReal_ofReal jNonneg]
      exact EReal.le_refl _
  · have hScrutEval : (Phrase.ite
        (Phrase.call (valid (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var .head))
            (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))))
        (.inl .unit) (.inr .unit)).eval base sample_scrutinee_pure (tables, env) = Sum.inr () := by
      simp only [phrase_eval]
      have hValF : (Phrase.call (valid (observations := observations) (latents := latents))
          (Assignment.cons (.projectSecond (.var .head))
            (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id)))).eval base
          (Phrase.admitted_call _ (Assignment.admits_cons (fun _ => rfl)
            (Assignment.admits_cons (fun _ => rfl) Assignment.admits_id)) valid_pure) (tables, env) = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_call_cons2_id (callee := valid) valid_pure rfl rfl]
        simp only [phrase_eval, Var.get]
        rw [valid_eval_iff (context := TableTy observations latents :: context)
          tables.2 tables.1 (tables, env)]
        exact hValid
      rw [hValF]
    refine ⟨EReal.top, Or.inl ⟨?_, rfl⟩, ?_⟩
    · change ((estimate_firstOrder (count := count) (environment := environment)
        (observations := observations) (latents := latents)).kernel (tables, env))
        (fun v => extSumToCarrier v = .inl ()) ≠ ENNReal.zero
      rw [hSum, hScrutEval]
      change (hRight.kernel ((), tables, env)) (fun v => extSumToCarrier v = .inl ()) ≠ ENNReal.zero
      rw [FirstOrderInterpretation.kernel_ret_eval rfl hRight ((), tables, env)]
      simp only [phrase_eval]
      rw [Measure.dirac_apply_of_mem _ _ inlMeas rfl]
      exact fun h => NNReal.one_ne_zero (ENNReal.finite_injective h)
    · dsimp only
      cases EReal.ofENNReal _ <;> exact True.intro

/-- Joint `(latent, observed)` Church program in the `(tables :: context)`
environment projecting the joint table and calling `jointDraw`. -/
def tableJointProgram :
    Code (TableTy observations latents :: context) .prob
      (.product (.index [latents]) (.index [observations])) := ch% table ⊢ jointDraw table.1

/-- First-order interpretation of `tableJointProgram`. -/
@[trust_claim] theorem tableJointProgram_firstOrder {environment : FirstOrderContext context} :
    FirstOrderInterpretation
      (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
      (.product (.index [latents]) (.index [observations]))
      (tableJointProgram (context := context) (observations := observations) (latents := latents)) := by
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  exact (jointDraw_firstOrder (environment := ctx1)).call ctx1
    (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id))
    (fun b => Meaning.Safe.of_pure (assignmentPure_cons_id ctx1 rfl b) Set.univ)

/-- Kernel delivery of `tableJointProgram`: equals `jointLaw input.1.1`. -/
@[trust_claim] theorem tableJointProgram_delivers {environment : FirstOrderContext context}
    (input : Env base (TableTy observations latents :: context)) :
    (tableJointProgram_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel input =
      jointLaw input.1.1 := by
  let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
  have argsPure : ∀ {t : Ty} (b : Var (TableMatrixTy observations latents ::
      TableTy observations latents :: context) t),
      Pure ((Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id)).get b) :=
    fun {t} b => assignmentPure_cons_id ctx1 rfl b
  have hCall : (tableJointProgram_firstOrder (environment := environment) (observations := observations)
      (latents := latents)).kernel input =
      (jointDraw_firstOrder (environment := ctx1)).kernel
        (Substitution.eval base
          (Assignment.cons (.projectFirst (.var .head)) (.base Substitution.id)).substitution
          argsPure input) :=
    FirstOrderInterpretation.kernel_call_apply
      (tableJointProgram_firstOrder (environment := environment) (observations := observations) (latents := latents))
      (jointDraw_firstOrder (environment := ctx1)) argsPure
      (fun b => Meaning.Safe.of_pure (argsPure b) Set.univ) input
  rw [hCall, subst_eval_cons_id (.projectFirst (.var .head)) rfl argsPure input,
    jointDraw_delivers (environment := ctx1)]
  simp only [phrase_eval, Var.get]

/-- Certified `Core.Law.LawAnswer` delivering the single-draw guarded
`FiniteSDOS.sample` as an `UpperBoundExt` on `expectedJeffreysRequest` for
`tableJointProgram`. -/
@[trust_claim] noncomputable def finiteSDOS_sample_answer
    {environment : FirstOrderContext context} :
    Core.Law.LawAnswer
      ((UpperBoundExt[churchExtBoundFamily
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment).space
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
          extResultFirstOrder id (MeasurableMap.identity _)]
        (expectedJeffreysRequest
          ({ Exhibit := Env base (TableTy observations latents :: context) → EReal
             realizes := Eq })
          (fun input => proposalKernel input.1.2)
          (fun _ => Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x))).pullback
        (familyView
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment).space
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
          (.product (.index [latents]) (.index [observations]))
          id (MeasurableMap.identity _)))
      (tableJointProgram (context := context) (observations := observations) (latents := latents)) where
  exhibit :=
    { draws := sample (context := context) (observations := observations) (latents := latents)
      estimate :=
        { value := .var .head
          evidence := ⟨rfl, ValueMeasurable.var
            (FirstOrderContext.cons extResultFirstOrder
              (FirstOrderContext.cons (tableFirstOrder observations latents) environment)) .head⟩ } }
  holds := by
    let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
    let jointI := tableJointProgram_firstOrder (environment := environment)
      (observations := observations) (latents := latents)
    refine ⟨_, ⟨(sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents)).kernel, fun _ v => extSumToCarrier v⟩,
      ⟨jointI.safe, rfl⟩, ?_,
      ⟨⟨sample_firstOrder (environment := environment) (observations := observations)
        (latents := latents), Kernel.ext fun _ => rfl⟩,
        fun _ _ => by simp only [ChurchValue.eval, phrase_eval, Var.get]⟩⟩
    rw [Core.Request.pullback_sat, familyView_meaning _ _ _ _ _ jointI]
    refine ⟨fun input => EReal.ofENNReal (jointJeffreysAgainst (jointLaw input.1.1)
        (proposalKernel input.1.2)
        (Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x)),
      fun _ => by
        change EReal.ofENNReal (jointJeffreysAgainst (jointLaw _) _ _) =
          EReal.ofENNReal (jointJeffreysAgainst (jointI.kernel _) _ _)
        rw [tableJointProgram_delivers (environment := environment)],
      sample_upperBoundExt (environment := environment)⟩

/-- Certified `Core.Law.LawAnswer` delivering the `count`-replicate `vmap` guarded
`FiniteSDOS.estimate` as an `UpperBoundExt` on `expectedJeffreysRequest` for
`tableJointProgram`. -/
@[trust_claim] noncomputable def finiteSDOS_estimate_answer {count : Nat} [NeZero count]
    {environment : FirstOrderContext context} :
    Core.Law.LawAnswer
      ((UpperBoundExt[churchExtBoundFamily
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment).space
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
          extResultFirstOrder id (MeasurableMap.identity _)]
        (expectedJeffreysRequest
          ({ Exhibit := Env base (TableTy observations latents :: context) → EReal
             realizes := Eq })
          (fun input => proposalKernel input.1.2)
          (fun _ => Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x))).pullback
        (familyView
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment).space
          (FirstOrderContext.cons (tableFirstOrder observations latents) environment)
          (.product (.index [latents]) (.index [observations]))
          id (MeasurableMap.identity _)))
      (tableJointProgram (context := context) (observations := observations) (latents := latents)) where
  exhibit :=
    { draws := estimate (context := context) (observations := observations) (latents := latents)
        (count := count)
      estimate :=
        { value := .var .head
          evidence := ⟨rfl, ValueMeasurable.var
            (FirstOrderContext.cons extResultFirstOrder
              (FirstOrderContext.cons (tableFirstOrder observations latents) environment)) .head⟩ } }
  holds := by
    let ctx1 := FirstOrderContext.cons (tableFirstOrder observations latents) environment
    let jointI := tableJointProgram_firstOrder (environment := environment)
      (observations := observations) (latents := latents)
    refine ⟨_, ⟨(estimate_firstOrder (count := count) (environment := environment)
        (observations := observations) (latents := latents)).kernel,
        fun _ v => extSumToCarrier v⟩,
      ⟨jointI.safe, rfl⟩, ?_,
      ⟨⟨estimate_firstOrder (count := count) (environment := environment)
        (observations := observations) (latents := latents), Kernel.ext fun _ => rfl⟩,
        fun _ _ => by simp only [ChurchValue.eval, phrase_eval, Var.get]⟩⟩
    rw [Core.Request.pullback_sat, familyView_meaning _ _ _ _ _ jointI]
    refine ⟨fun input => EReal.ofENNReal (jointJeffreysAgainst (jointLaw input.1.1)
        (proposalKernel input.1.2)
        (Kernel.IsSFinite.ofMarkov fun x => proposalKernel_isProbability _ x)),
      fun _ => by
        change EReal.ofENNReal (jointJeffreysAgainst (jointLaw _) _ _) =
          EReal.ofENNReal (jointJeffreysAgainst (jointI.kernel _) _ _)
        rw [tableJointProgram_delivers (environment := environment)],
      estimate_upperBoundExt (count := count) (environment := environment)⟩

end SyntaxCertification

end RePPL.Inference.Exact.Forms.Bounds.FiniteSDOS
