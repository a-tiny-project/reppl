module

public import RePPL.Inference.Circuits.Preserve
public import RePPL.Inference.Circuits.SharedRandomness
public import RePPL.Inference.Weighted.Cells.Superpose
public import RePPL.Ch.Meaning.Safe.Promote
public import RePPL.Ch.Meaning.Fix.Generator
public import Probability.Measure.Additive.Restrict
public import Probability.QuasiBorel.SFinite.Counting
public import Probability.QuasiBorel.SFinite.Scale
public import Probability.QuasiBorel.SFinite.Mass.Monad
import RePPL.Ch.Surface
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # Accounting for pruned paths in a circuit

Suppose we keep only the `R` most likely latent states. An observation may
have positive likelihood only in the states we discarded. Assigning zero mass
to these paths would then assign zero mass to the observation.

`LawSplit` expresses the original measure as a sum of two measures, one for
the paths we keep and one for the remaining paths. For `Code.bind prior body`,
`latentSplit` makes this decomposition from a predicate on the latent choice.
We can use the same decomposition in three ways.

- Compute the residual measure exactly. `prunedBackoffMass`,
  `prunedBackoffIntegral` and `prunedBackoffWeighted` combine the two parts to
  answer requests for the original measure.
- Bound the residual contribution. `prunedMassEnvelope` and
  `prunedIntegralEnvelope` give lower and upper bounds. In particular,
  `IntegralEnvelopeAnswer.no_silent_zeroing` rules out an upper bound of zero
  for a positive integral.
- Estimate the residual contribution by sampling. `prunedHybridWeighted`
  constructs a properly weighted sampler. `prunedHybridMassEstimate` and
  `hybridObservableEstimateCode` combine the exact contribution from the
  retained paths with an unbiased estimate for the remaining paths. -/

set_option autoImplicit false

namespace RePPL.Inference.Circuits.Pruning

open Probability Probability.Measure Probability.Real Probability.QuasiBorel
open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Syntax.Binding RePPL.Ch.Carrier.Space
open RePPL.Ch.Meaning RePPL.Ch.Meaning.Safe.Meaning RePPL.Ch.Meaning.Space.Types RePPL.Ch.Meaning.Space.Monad
open RePPL.Inference.Core.Law RePPL.Inference.Exact.Law RePPL.Inference.Exact.Law.Continuous.Law
open RePPL.Inference.Circuits.Preserve RePPL.Inference.Circuits.SharedRandomness
open scoped Rat

section LawAddition

/-- Two-term sequence embedding binary s-finite addition into countable sums. -/
noncomputable def pairTerm {Y : QSpace} (left right : SFinite.Law Y) : Nat → SFinite.Law Y
  | 0 => left
  | 1 => right
  | _ + 2 => SFinite.zero Y

/-- Binary sum of two s-finite quasi-Borel laws. -/
@[trust_claim] noncomputable def lawAdd {Y : QSpace} (left right : SFinite.Law Y) : SFinite.Law Y :=
  SFinite.Law.sum (pairTerm left right)

/-- Pointwise binary sum of two law-valued quasi-Borel morphisms. -/
noncomputable def lawAddHom {X Y : QSpace} (left right : LawFamily X Y) : LawFamily X Y :=
  SFinite.sum fun
    | 0 => left
    | 1 => right
    | _ + 2 => Hom.constant X (SFinite.object Y) (SFinite.zero Y)

@[simp] theorem lawAddHom_apply {X Y : QSpace} (left right : LawFamily X Y) (x : X.Carrier) :
    lawAddHom left right x = lawAdd (left x) (right x) := by
  apply SFinite.Law.ext
  apply congrArg Measure.sum
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ _ => rfl

private theorem tsum_pair (a b : ENNReal) :
    ENNReal.tsum (fun | 0 => a | 1 => b | _ + 2 => ENNReal.zero) = ENNReal.add a b := by
  rw [← ENNReal.partialSum_add_tail _ 2]
  have hHead : ENNReal.partialSum (fun | 0 => a | 1 => b | _ + 2 => ENNReal.zero) 2 =
      ENNReal.add a b := by
    change ENNReal.add (ENNReal.add ENNReal.zero a) b = ENNReal.add a b
    rw [ENNReal.zero_add]
  have hTail : ENNReal.tsum (fun n => match 2 + n with | 0 => a | 1 => b | _ + 2 => ENNReal.zero) =
      ENNReal.zero := by
    refine (ENNReal.tsum_congr (right := fun _ => ENNReal.zero) fun n => ?_).trans ENNReal.tsum_zero
    have h2 : 2 + n = n + 2 := Nat.add_comm 2 n
    rw [h2]
  rw [hHead, hTail, ENNReal.add_zero]

/-- The measure of `lawAdd left right` is `Measure.add left.val right.val`. -/
@[trust_claim] theorem lawAdd_val {Y : QSpace} (left right : SFinite.Law Y) :
    (lawAdd left right).val = Measure.add left.val right.val := by
  apply Measure.ext
  intro set measurable
  have hMeas : Y.toMeasurable.Measurable set := measurable
  rw [Measure.add_apply_measurable left.val right.val hMeas]
  change Measure.sum (fun n => (pairTerm left right n).val) set =
    ENNReal.add (left.val set) (right.val set)
  rw [Measure.sum_apply (source := Y.toMeasurable) _ hMeas]
  refine (ENNReal.tsum_congr (right := fun | 0 => left.val set | 1 => right.val set | _ + 2 => ENNReal.zero)
      fun n => ?_).trans (tsum_pair (left.val set) (right.val set))
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ _ => exact Measure.zero_apply set

/-- Lebesgue integration is additive over `lawAdd`. -/
@[trust_claim] theorem lintegral_lawAdd {Y : QSpace} (left right : SFinite.Law Y)
    (integrand : Y.Carrier → ENNReal) :
    lintegral (lawAdd left right).val integrand =
      ENNReal.add (lintegral left.val integrand) (lintegral right.val integrand) := by
  change lintegral (Measure.sum (fun n => (pairTerm left right n).val)) integrand = _
  rw [Measure.lintegral_sum]
  refine (ENNReal.tsum_congr
      (right := fun | 0 => lintegral left.val integrand | 1 => lintegral right.val integrand | _ + 2 => ENNReal.zero)
      fun n => ?_).trans (tsum_pair _ _)
  cases n with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ _ => exact Measure.lintegral_zero_measure integrand

/-- Total mass is additive over `lawAdd`. -/
@[trust_claim] theorem mass_lawAdd {Y : QSpace} (left right : SFinite.Law Y) :
    SFinite.mass Y (lawAdd left right) =
      ENNReal.add (SFinite.mass Y left) (SFinite.mass Y right) := by
  rw [SFinite.mass_apply, lawAdd_val]
  exact Measure.add_apply_measurable left.val right.val Y.toMeasurable.univ

@[simp] theorem lawAdd_zero_right {Y : QSpace} (law : SFinite.Law Y) :
    lawAdd law (SFinite.zero Y) = law := by
  apply SFinite.Law.ext
  rw [lawAdd_val, SFinite.zero_val, Measure.add_zero]

@[simp] theorem lawAdd_zero_left {Y : QSpace} (law : SFinite.Law Y) :
    lawAdd (SFinite.zero Y) law = law := by
  apply SFinite.Law.ext
  rw [lawAdd_val, SFinite.zero_val, Measure.zero_add]

/-- `SFinite.bind` distributes on the left over `lawAdd`. -/
@[trust_claim] theorem bind_lawAdd_left {X Y : QSpace} (left right : SFinite.Law X)
    (kernel : Hom X (SFinite.object Y)) :
    SFinite.bind (lawAdd left right) kernel =
      lawAdd (SFinite.bind left kernel) (SFinite.bind right kernel) := by
  apply SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro f hf
  rw [SFinite.bind_val, Measure.lintegral_bind _ _ hf, lintegral_lawAdd, lintegral_lawAdd,
    SFinite.bind_val, SFinite.bind_val, Measure.lintegral_bind _ _ hf,
    Measure.lintegral_bind _ _ hf]

/-- `SFinite.bind` distributes on the right over `lawAddHom`. -/
@[trust_claim] theorem bind_lawAdd_right {X Y : QSpace} (law : SFinite.Law X)
    (left right : LawFamily X Y) :
    SFinite.bind law (lawAddHom left right) =
      lawAdd (SFinite.bind law left) (SFinite.bind law right) := by
  apply SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro f hf
  rw [SFinite.bind_val, Measure.lintegral_bind _ _ hf, lintegral_lawAdd,
    SFinite.bind_val, SFinite.bind_val, Measure.lintegral_bind _ _ hf,
    Measure.lintegral_bind _ _ hf]
  have hMeasL := Kernel.lintegral_measurable (SFinite.toKernel left) hf
  have hMeasR := Kernel.lintegral_measurable (SFinite.toKernel right) hf
  rw [← Measure.lintegral_add law.val hMeasL hMeasR]
  apply Measure.lintegral_congr
  intro x
  change lintegral (lawAddHom left right x).val f = _
  rw [lawAddHom_apply, lintegral_lawAdd]
  rfl

/-- `SFinite.scale` distributes over `lawAdd`. -/
@[trust_claim] theorem scale_lawAdd {Y : QSpace} (weight : ENNReal) (left right : SFinite.Law Y) :
    SFinite.scale Y (weight, lawAdd left right) =
      lawAdd (SFinite.scale Y (weight, left)) (SFinite.scale Y (weight, right)) := by
  apply SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro f _
  rw [SFinite.scale_val, Measure.lintegral_smul_measure, lintegral_lawAdd, lintegral_lawAdd,
    SFinite.scale_val, SFinite.scale_val, Measure.lintegral_smul_measure,
    Measure.lintegral_smul_measure, ENNReal.mul_add]

end LawAddition

section RetainedResidualSplit

/-- Witness that `source`'s unnormalized law decomposes exactly as the sum of
`retained` and `residual` at every environment reached by `encode`. -/
@[trust_claim] structure LawSplit {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context))
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    (source : Code context sourceGrade result)
    (retained : Code context retainedGrade result)
    (residual : Code context residualGrade result) : Prop where
  sourceSafe : Safe source Set.univ
  retainedSafe : Safe retained Set.univ
  residualSafe : Safe residual Set.univ
  decompose : ∀ x,
    Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x)) =
      lawAdd
        (Laws.embed retainedGrade (space result) (meaning retained retainedSafe (encode x)))
        (Laws.embed residualGrade (space result) (meaning residual residualSafe (encode x)))

/-- Exact additivity of unnormalized integrals under a `LawSplit`. -/
@[trust_claim] theorem LawSplit.lintegral_eq {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual)
    (x : X.Carrier) (integrand : (space result).Carrier → ENNReal) :
    lintegral
        (Laws.embed sourceGrade (space result) (meaning source split.sourceSafe (encode x))).val
        integrand =
      ENNReal.add
        (lintegral
          (Laws.embed retainedGrade (space result)
            (meaning retained split.retainedSafe (encode x))).val integrand)
        (lintegral
          (Laws.embed residualGrade (space result)
            (meaning residual split.residualSafe (encode x))).val integrand) := by
  rw [split.decompose x, lintegral_lawAdd]

/-- Exact additivity of total unnormalized mass under a `LawSplit`. -/
@[trust_claim] theorem LawSplit.mass_eq {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual) (x : X.Carrier) :
    SFinite.mass (space result)
        (Laws.embed sourceGrade (space result) (meaning source split.sourceSafe (encode x))) =
      ENNReal.add
        (SFinite.mass (space result)
          (Laws.embed retainedGrade (space result)
            (meaning retained split.retainedSafe (encode x))))
        (SFinite.mass (space result)
          (Laws.embed residualGrade (space result)
            (meaning residual split.residualSafe (encode x)))) := by
  rw [split.decompose x, mass_lawAdd]

/-- A `LawSplit` is preserved under any downstream safe continuation `bind`. -/
@[trust_claim] theorem LawSplit.bind {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade bodyGrade : Grade} {current result : Ty}
    {source : Code context sourceGrade current}
    {retained : Code context retainedGrade current}
    {residual : Code context residualGrade current}
    (split : LawSplit encode source retained residual)
    (body : Code (current :: context) bodyGrade result)
    (bodySafe : Safe body Set.univ) :
    LawSplit encode (.bind source body) (.bind retained body) (.bind residual body) where
  sourceSafe := Safe.bind split.sourceSafe bodySafe
  retainedSafe := Safe.bind split.retainedSafe bodySafe
  residualSafe := Safe.bind split.residualSafe bodySafe
  decompose x := by
    rw [bind_embed_everywhere source body _ split.sourceSafe bodySafe (encode x),
      bind_embed_everywhere retained body _ split.retainedSafe bodySafe (encode x),
      bind_embed_everywhere residual body _ split.residualSafe bodySafe (encode x),
      split.decompose x, bind_lawAdd_left]

/-- A `LawSplit` is preserved under prefixing with `Code.score weight`. -/
@[trust_claim] theorem LawSplit.score {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {weight : Val context (.real .nonneg)} (weightSafe : Safe weight Set.univ)
    {source : Code (.unit :: context) sourceGrade result}
    {retained : Code (.unit :: context) retainedGrade result}
    {residual : Code (.unit :: context) residualGrade result}
    (split : LawSplit (Weighted.Law.extendEncoding .unit encode) source retained residual) :
    LawSplit encode (.bind (.score weight) source)
      (.bind (.score weight) retained) (.bind (.score weight) residual) where
  sourceSafe := Safe.bind (Safe.score weightSafe) split.sourceSafe
  retainedSafe := Safe.bind (Safe.score weightSafe) split.retainedSafe
  residualSafe := Safe.bind (Safe.score weightSafe) split.residualSafe
  decompose x := by
    rw [bind_embed_everywhere (.score weight) source _ (Safe.score weightSafe) split.sourceSafe (encode x),
      bind_embed_everywhere (.score weight) retained _ (Safe.score weightSafe) split.retainedSafe (encode x),
      bind_embed_everywhere (.score weight) residual _ (Safe.score weightSafe) split.residualSafe (encode x)]
    have hEq :
        Hom.comp (Laws.embed sourceGrade (space result))
          (Hom.comp (meaning source split.sourceSafe)
            (QuasiBorel.Space.pair (Hom.identity (space .unit))
              (Hom.constant (space .unit) (environment context) (encode x)))) =
        lawAddHom
          (Hom.comp (Laws.embed retainedGrade (space result))
            (Hom.comp (meaning retained split.retainedSafe)
              (QuasiBorel.Space.pair (Hom.identity (space .unit))
                (Hom.constant (space .unit) (environment context) (encode x)))))
          (Hom.comp (Laws.embed residualGrade (space result))
            (Hom.comp (meaning residual split.residualSafe)
              (QuasiBorel.Space.pair (Hom.identity (space .unit))
                (Hom.constant (space .unit) (environment context) (encode x))))) :=
      Hom.ext fun u => by
        rw [lawAddHom_apply]
        exact split.decompose (u, x)
    rw [hEq, bind_lawAdd_right]

/-- Lift any code term to `.sfin` grade without changing its s-finite law. -/
def liftToSfin {context : Ctx} {ty : Ty} : {grade : Grade} → Code context grade ty → Code context .sfin ty
  | .prob, code => .lift code
  | .sfin, code => code

theorem liftToSfin_safe {context : Ctx} {ty : Ty} :
    {grade : Grade} → {code : Code context grade ty} →
      Safe code Set.univ → Safe (liftToSfin code) Set.univ
  | .prob, _, safe => Safe.lift safe
  | .sfin, _, safe => safe

theorem liftToSfin_embed {context : Ctx} {ty : Ty} :
    {grade : Grade} → (code : Code context grade ty) →
      (safe : Safe code Set.univ) → (input : (environment context).Carrier) →
      meaning (liftToSfin code) (liftToSfin_safe safe) input =
        Laws.embed grade (space ty) (meaning code safe input)
  | .prob, code, safe, input => by
      have h := Safe.lift_apply code (Safe.lift safe) (Safe.Region.everywhere context input)
      rw [Safe.Meaning.meaningOn_eq_meaning (.lift code) (Safe.lift safe) (Safe.lift safe),
        Safe.Meaning.meaningOn_eq_meaning code (Safe.lift safe).lift_body safe] at h
      exact h
  | .sfin, _, _, _ => rfl

/-- Retained branch of a latent-path split: runs `body` when `keep` holds and
fails (zero measure) on pruned paths. -/
def retainedBranch {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    (keep : Val (latent :: context) .bool) (body : Code (latent :: context) bodyGrade result) :
    Code (latent :: context) .sfin result :=
  let program := liftToSfin body
  ch% if keep then program else fail

/-- Residual branch of a latent-path split: fails on retained paths and runs
`body` on pruned paths (`keep = false`). -/
def residualBranch {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    (keep : Val (latent :: context) .bool) (body : Code (latent :: context) bodyGrade result) :
    Code (latent :: context) .sfin result :=
  let program := liftToSfin body
  ch% if keep then fail else program

theorem retainedBranch_safe {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    {keep : Val (latent :: context) .bool} {body : Code (latent :: context) bodyGrade result}
    (keepSafe : Safe keep Set.univ) (bodySafe : Safe body Set.univ) :
    Safe (retainedBranch keep body) Set.univ :=
  codeIte_safe keepSafe (liftToSfin_safe bodySafe) Safe.fail

theorem residualBranch_safe {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    {keep : Val (latent :: context) .bool} {body : Code (latent :: context) bodyGrade result}
    (keepSafe : Safe keep Set.univ) (bodySafe : Safe body Set.univ) :
    Safe (residualBranch keep body) Set.univ :=
  codeIte_safe keepSafe Safe.fail (liftToSfin_safe bodySafe)

theorem retainedBranch_true {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    {keep : Val (latent :: context) .bool} {body : Code (latent :: context) bodyGrade result}
    (keepSafe : Safe keep Set.univ) (bodySafe : Safe body Set.univ)
    (brSafe : Safe (retainedBranch keep body) Set.univ)
    (input : (environment (latent :: context)).Carrier)
    (hTrue : meaning keep keepSafe input = true) :
    meaning (retainedBranch keep body) brSafe input =
      Laws.embed bodyGrade (space result) (meaning body bodySafe input) :=
  (codeIte_true keepSafe (liftToSfin_safe bodySafe) Safe.fail brSafe input hTrue).trans
    (liftToSfin_embed body bodySafe input)

theorem retainedBranch_false {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    {keep : Val (latent :: context) .bool} {body : Code (latent :: context) bodyGrade result}
    (keepSafe : Safe keep Set.univ) (bodySafe : Safe body Set.univ)
    (brSafe : Safe (retainedBranch keep body) Set.univ)
    (input : (environment (latent :: context)).Carrier)
    (hFalse : meaning keep keepSafe input = false) :
    meaning (retainedBranch keep body) brSafe input = SFinite.zero (space result) :=
  (codeIte_false keepSafe (liftToSfin_safe bodySafe) Safe.fail brSafe input hFalse).trans
    (Safe.Promote.fail_apply Safe.fail input)

theorem residualBranch_true {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    {keep : Val (latent :: context) .bool} {body : Code (latent :: context) bodyGrade result}
    (keepSafe : Safe keep Set.univ) (bodySafe : Safe body Set.univ)
    (brSafe : Safe (residualBranch keep body) Set.univ)
    (input : (environment (latent :: context)).Carrier)
    (hTrue : meaning keep keepSafe input = true) :
    meaning (residualBranch keep body) brSafe input = SFinite.zero (space result) :=
  (codeIte_true keepSafe Safe.fail (liftToSfin_safe bodySafe) brSafe input hTrue).trans
    (Safe.Promote.fail_apply Safe.fail input)

theorem residualBranch_false {context : Ctx} {latent result : Ty} {bodyGrade : Grade}
    {keep : Val (latent :: context) .bool} {body : Code (latent :: context) bodyGrade result}
    (keepSafe : Safe keep Set.univ) (bodySafe : Safe body Set.univ)
    (brSafe : Safe (residualBranch keep body) Set.univ)
    (input : (environment (latent :: context)).Carrier)
    (hFalse : meaning keep keepSafe input = false) :
    meaning (residualBranch keep body) brSafe input =
      Laws.embed bodyGrade (space result) (meaning body bodySafe input) :=
  (codeIte_false keepSafe Safe.fail (liftToSfin_safe bodySafe) brSafe input hFalse).trans
    (liftToSfin_embed body bodySafe input)

/-- Retained sub-program restricting latent states drawn from `prior` to those
accepted by `keep` (e.g., top-`R` latent support `S`). -/
def retainedProgram {context : Ctx} {priorGrade bodyGrade : Grade} {latent result : Ty}
    (prior : Code context priorGrade latent) (keep : Val (latent :: context) .bool)
    (body : Code (latent :: context) bodyGrade result) :
    Code context (Grade.join priorGrade .sfin) result :=
  ch% do
    let draw ← prior
    retainedBranch keep body draw

/-- Residual sub-program restricting latent states drawn from `prior` to the
pruned complement `Sᶜ` (`keep = false`). -/
def residualProgram {context : Ctx} {priorGrade bodyGrade : Grade} {latent result : Ty}
    (prior : Code context priorGrade latent) (keep : Val (latent :: context) .bool)
    (body : Code (latent :: context) bodyGrade result) :
    Code context (Grade.join priorGrade .sfin) result :=
  ch% do
    let draw ← prior
    residualBranch keep body draw

/-- Canonical latent-path pruning decomposition: for any sequential model
`Code.bind prior body` and any safe Boolean retention predicate `keep` (such as
top-`R` support membership), the source law splits exactly into
`retainedProgram prior keep body + residualProgram prior keep body`. -/
@[trust_claim] theorem latentSplit {context : Ctx} {X : QSpace}
    (encode : Hom X (environment context))
    {priorGrade bodyGrade : Grade} {latent result : Ty}
    (prior : Code context priorGrade latent) (keep : Val (latent :: context) .bool)
    (body : Code (latent :: context) bodyGrade result)
    (priorSafe : Safe prior Set.univ) (keepSafe : Safe keep Set.univ)
    (bodySafe : Safe body Set.univ) :
    LawSplit encode (.bind prior body)
      (retainedProgram prior keep body) (residualProgram prior keep body) where
  sourceSafe := Safe.bind priorSafe bodySafe
  retainedSafe := Safe.bind priorSafe (retainedBranch_safe keepSafe bodySafe)
  residualSafe := Safe.bind priorSafe (residualBranch_safe keepSafe bodySafe)
  decompose x := by
    let retBrSafe := retainedBranch_safe keepSafe bodySafe
    let resBrSafe := residualBranch_safe keepSafe bodySafe
    have hSrc := bind_embed_everywhere prior body (Safe.bind priorSafe bodySafe)
      priorSafe bodySafe (encode x)
    have hRet := bind_embed_everywhere prior (retainedBranch keep body)
      (Safe.bind priorSafe retBrSafe) priorSafe retBrSafe (encode x)
    have hRes := bind_embed_everywhere prior (residualBranch keep body)
      (Safe.bind priorSafe resBrSafe) priorSafe resBrSafe (encode x)
    change Laws.embed (Grade.join priorGrade bodyGrade) (space result)
        (meaning (.bind prior body) (Safe.bind priorSafe bodySafe) (encode x)) =
      lawAdd
        (Laws.embed (Grade.join priorGrade .sfin) (space result)
          (meaning (.bind prior (retainedBranch keep body)) (Safe.bind priorSafe retBrSafe) (encode x)))
        (Laws.embed (Grade.join priorGrade .sfin) (space result)
          (meaning (.bind prior (residualBranch keep body)) (Safe.bind priorSafe resBrSafe) (encode x)))
    rw [hSrc, hRet, hRes]
    have branchAdd :
        Hom.comp (Laws.embed bodyGrade (space result))
          (Hom.comp (meaning body bodySafe)
            (QuasiBorel.Space.pair (Hom.identity (space latent))
              (Hom.constant (space latent) (environment context) (encode x)))) =
        lawAddHom
          (Hom.comp (Laws.embed .sfin (space result))
            (Hom.comp (meaning (retainedBranch keep body) retBrSafe)
              (QuasiBorel.Space.pair (Hom.identity (space latent))
                (Hom.constant (space latent) (environment context) (encode x)))))
          (Hom.comp (Laws.embed .sfin (space result))
            (Hom.comp (meaning (residualBranch keep body) resBrSafe)
              (QuasiBorel.Space.pair (Hom.identity (space latent))
                (Hom.constant (space latent) (environment context) (encode x))))) := by
      apply Hom.ext
      intro z
      rw [lawAddHom_apply]
      change Laws.embed bodyGrade (space result) (meaning body bodySafe (z, encode x)) =
        lawAdd (meaning (retainedBranch keep body) retBrSafe (z, encode x))
          (meaning (residualBranch keep body) resBrSafe (z, encode x))
      cases hKeep : meaning keep keepSafe (z, encode x)
      · rw [retainedBranch_false keepSafe bodySafe retBrSafe _ hKeep,
          residualBranch_false keepSafe bodySafe resBrSafe _ hKeep, lawAdd_zero_left]
      · rw [retainedBranch_true keepSafe bodySafe retBrSafe _ hKeep,
          residualBranch_true keepSafe bodySafe resBrSafe _ hKeep, lawAdd_zero_right]
    rw [branchAdd, bind_lawAdd_right]

/-- Measure-restriction witness connecting `LawSplit` to
`Measure.restrict_add_complement`: splitting a measure by any measurable region
`S` and its complement `Sᶜ` yields a valid `LawSplit` decomposition. -/
@[trust_claim] theorem lawSplit_of_restrict {context : Ctx} {X : QSpace}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (sourceSafe : Safe source Set.univ) (retainedSafe : Safe retained Set.univ)
    (residualSafe : Safe residual Set.univ)
    (region : X.Carrier → Set (space result).Carrier)
    (regionMeas : ∀ x, (space result).toMeasurable.Measurable (region x))
    (retainedRestrict : ∀ x,
      (Laws.embed retainedGrade (space result) (meaning retained retainedSafe (encode x))).val =
        (Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x))).val.restrict
          (region x))
    (residualRestrict : ∀ x,
      (Laws.embed residualGrade (space result) (meaning residual residualSafe (encode x))).val =
        (Laws.embed sourceGrade (space result) (meaning source sourceSafe (encode x))).val.restrict
          (Set.complement (region x))) :
    LawSplit encode source retained residual where
  sourceSafe := sourceSafe
  retainedSafe := retainedSafe
  residualSafe := residualSafe
  decompose x := by
    apply SFinite.Law.ext
    rw [lawAdd_val, retainedRestrict x, residualRestrict x,
      Measure.restrict_add_complement (space := (space result).toMeasurable) _ (regionMeas x)]

end RetainedResidualSplit

section Scalars

/-- Pure scalar multiplication on `Scalar context`. -/
def scalarMul {context : Ctx} (left right : Scalar context) : Scalar context where
  value := ch% left.value * right.value
  executable := by
    have hl : Phrase.admitted left.value = true := left.executable
    have hr : Phrase.admitted right.value = true := right.executable
    simp [Ch.Syntax.Core.Pure, Phrase.admitted, hl, hr]

theorem scalarMul_eval {context : Ctx} (left right : Scalar context)
    (input : (environment context).Carrier) :
    (scalarMul left right).eval input = NNReal.mul (left.eval input) (right.eval input) :=
  Safe.Values.binary_apply (.mul (d := .nonneg) (e := .nonneg) rfl)
    left.value right.value (scalarMul left right).safe left.safe right.safe input

theorem scalarAdd_eval' {context : Ctx} (left right : Scalar context)
    (input : (environment context).Carrier) :
    (Weighted.Cells.Superpose.scalarAdd left right).eval input =
      NNReal.add (left.eval input) (right.eval input) :=
  Safe.Values.binary_apply (.add (d := .nonneg) (e := .nonneg) rfl)
    left.value right.value (Weighted.Cells.Superpose.scalarAdd left right).safe left.safe right.safe
    input

end Scalars

section ModeA_ExactBackoff

variable {context : Ctx} {X : QSpace} {encode : Hom X (environment context)}
  {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}

/-- If we can integrate exactly over both the retained paths and the remaining
paths, adding the two integrals gives the integral over the original program.
-/
@[macro_inline, trust_claim] def prunedExactSumIntegral
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (split : LawSplit encode source retained residual)
    (retainedAnswer : IntegralAnswer encode retained integrand)
    (residualAnswer : IntegralAnswer encode residual integrand) :
    IntegralAnswer encode source integrand :=
  let retS : Scalar context := retainedAnswer.exhibit
  let resS : Scalar context := residualAnswer.exhibit
  let exhibit : Scalar context := Weighted.Cells.Superpose.scalarAdd retS resS
  integralAnswer source split.sourceSafe
    (value := fun x => ENNReal.finite (exhibit.eval (encode x)))
    (fun x => by
      rw [split.lintegral_eq x integrand,
        ← retainedAnswer.integral split.retainedSafe x,
        ← residualAnswer.integral split.residualSafe x]
      change ENNReal.add (ENNReal.finite (retS.eval (encode x)))
          (ENNReal.finite (resS.eval (encode x))) =
        ENNReal.finite ((Weighted.Cells.Superpose.scalarAdd retS resS).eval (encode x))
      rw [scalarAdd_eval']
      rfl)
    ⟨exhibit, fun _ => rfl⟩

/-- Suppose the residual measure equals the measure of `backoff` times a known
nonnegative scalar `backoffMass`. For example, we may know the mass of a
uniform tail. The integral over the full program is `I_retained + backoffMass
* I_backoff`. -/
@[macro_inline, trust_claim] def prunedBackoffIntegral
    {backoffGrade : Grade}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {backoff : Code context backoffGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (split : LawSplit encode source retained residual)
    (retainedAnswer : IntegralAnswer encode retained integrand)
    (backoffMass : Scalar context)
    (backoffAnswer : IntegralAnswer encode backoff integrand)
    (backoffSafe : Safe backoff Set.univ)
    (residualEqBackoff : ∀ x,
      Laws.embed residualGrade (space result) (meaning residual split.residualSafe (encode x)) =
        SFinite.scale (space result)
          (ENNReal.finite (backoffMass.eval (encode x)),
            Laws.embed backoffGrade (space result) (meaning backoff backoffSafe (encode x)))) :
    IntegralAnswer encode source integrand :=
  let retS : Scalar context := retainedAnswer.exhibit
  let backS : Scalar context := backoffAnswer.exhibit
  let exhibit : Scalar context :=
    Weighted.Cells.Superpose.scalarAdd retS (scalarMul backoffMass backS)
  integralAnswer source split.sourceSafe
    (value := fun x => ENNReal.finite (exhibit.eval (encode x)))
    (fun x => by
      rw [split.lintegral_eq x integrand, residualEqBackoff x, SFinite.scale_val,
        Measure.lintegral_smul_measure,
        ← retainedAnswer.integral split.retainedSafe x,
        ← backoffAnswer.integral backoffSafe x]
      change ENNReal.add (ENNReal.finite (retS.eval (encode x)))
          (ENNReal.mul (ENNReal.finite (backoffMass.eval (encode x)))
            (ENNReal.finite (backS.eval (encode x)))) =
        ENNReal.finite ((Weighted.Cells.Superpose.scalarAdd retS
          (scalarMul backoffMass backS)).eval (encode x))
      rw [scalarAdd_eval', scalarMul_eval]
      rfl)
    ⟨exhibit, fun _ => rfl⟩

/-- Compute the total mass of an encoded program from the retained mass and
the mass of the scaled backoff measure. -/
@[macro_inline, trust_claim] def prunedBackoffMass {α : Type} {sourceSpace : Measure.Space α}
    {env : FirstOrderContext context} {encoding : Exact.Encoded.Encoding sourceSpace env}
    {backoffGrade : Grade}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {backoff : Code context backoffGrade result}
    (split : LawSplit (Exact.Encoded.lawEncoding encoding.measurable) source retained residual)
    (retainedMass : Exact.Encoded.MassAnswer sourceSpace env retained encoding)
    (backoffMass : Scalar context)
    (backoffAnswer : Exact.Encoded.MassAnswer sourceSpace env backoff encoding)
    (backoffSafe : Safe backoff Set.univ)
    (residualEqBackoff : ∀ x,
      Laws.embed residualGrade (space result)
          (meaning residual split.residualSafe (Exact.Encoded.lawEncoding encoding.measurable x)) =
        SFinite.scale (space result)
          (ENNReal.finite (backoffMass.eval (Exact.Encoded.lawEncoding encoding.measurable x)),
            Laws.embed backoffGrade (space result)
              (meaning backoff backoffSafe (Exact.Encoded.lawEncoding encoding.measurable x)))) :
    Exact.Encoded.MassAnswer sourceSpace env source encoding :=
  prunedBackoffIntegral split retainedMass backoffMass backoffAnswer backoffSafe residualEqBackoff

/-- When the backoff distribution has mass one, the total mass is `Z_retained
+ backoffMass`. -/
@[macro_inline, trust_claim] def prunedBackoffProbMass {α : Type} {sourceSpace : Measure.Space α}
    {env : FirstOrderContext context} {encoding : Exact.Encoded.Encoding sourceSpace env}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {backoff : Code context .prob result}
    (split : LawSplit (Exact.Encoded.lawEncoding encoding.measurable) source retained residual)
    (retainedMass : Exact.Encoded.MassAnswer sourceSpace env retained encoding)
    (backoffMass : Scalar context)
    (backoffSafe : Safe backoff Set.univ)
    (residualEqBackoff : ∀ x,
      Laws.embed residualGrade (space result)
          (meaning residual split.residualSafe (Exact.Encoded.lawEncoding encoding.measurable x)) =
        SFinite.scale (space result)
          (ENNReal.finite (backoffMass.eval (Exact.Encoded.lawEncoding encoding.measurable x)),
            Laws.embed .prob (space result)
              (meaning backoff backoffSafe (Exact.Encoded.lawEncoding encoding.measurable x)))) :
    Exact.Encoded.MassAnswer sourceSpace env source encoding :=
  let retS : Scalar context := retainedMass.exhibit
  let exhibit : Scalar context := Weighted.Cells.Superpose.scalarAdd retS backoffMass
  integralAnswer source split.sourceSafe
    (value := fun x => ENNReal.finite (exhibit.eval (Exact.Encoded.lawEncoding encoding.measurable x)))
    (fun x => by
      rw [split.lintegral_eq x (fun _ => ENNReal.one), residualEqBackoff x, SFinite.scale_val,
        Measure.lintegral_smul_measure,
        ← retainedMass.integral split.retainedSafe x,
        Measure.lintegral_const, ENNReal.one_mul]
      have hProb : (Laws.embed .prob (space result)
          (meaning backoff backoffSafe (Exact.Encoded.lawEncoding encoding.measurable x))).val Set.univ =
          ENNReal.one :=
        (SFinite.ofProbability_probability _).univ_eq_one
      rw [hProb, ENNReal.mul_one]
      change ENNReal.add
          (ENNReal.finite (retS.eval (Exact.Encoded.lawEncoding encoding.measurable x)))
          (ENNReal.finite (backoffMass.eval (Exact.Encoded.lawEncoding encoding.measurable x))) =
        ENNReal.finite ((Weighted.Cells.Superpose.scalarAdd retS backoffMass).eval
          (Exact.Encoded.lawEncoding encoding.measurable x))
      rw [scalarAdd_eval']
      rfl)
    ⟨exhibit, fun _ => rfl⟩

/-- Compute the integral of an observable by adding its integral over the
retained paths to its integral against the scaled backoff measure. -/
@[macro_inline, trust_claim] def prunedBackoffObservableIntegral {α : Type}
    {sourceSpace : Measure.Space α} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env} {backoffGrade : Grade}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {backoff : Code context backoffGrade result}
    {observable : Val [result] (.real .nonneg)} {obsPure : Pure observable}
    (split : LawSplit (Exact.Encoded.lawEncoding encoding.measurable) source retained residual)
    (retainedInt : Exact.Encoded.ObservableIntegralAnswer sourceSpace env retained observable obsPure
      encoding)
    (backoffMass : Scalar context)
    (backoffInt : Exact.Encoded.ObservableIntegralAnswer sourceSpace env backoff observable obsPure
      encoding)
    (backoffSafe : Safe backoff Set.univ)
    (residualEqBackoff : ∀ x,
      Laws.embed residualGrade (space result)
          (meaning residual split.residualSafe (Exact.Encoded.lawEncoding encoding.measurable x)) =
        SFinite.scale (space result)
          (ENNReal.finite (backoffMass.eval (Exact.Encoded.lawEncoding encoding.measurable x)),
            Laws.embed backoffGrade (space result)
              (meaning backoff backoffSafe (Exact.Encoded.lawEncoding encoding.measurable x)))) :
    Exact.Encoded.ObservableIntegralAnswer sourceSpace env source observable obsPure encoding :=
  prunedBackoffIntegral split retainedInt backoffMass backoffInt backoffSafe residualEqBackoff

end ModeA_ExactBackoff

section ModeB_DeterministicBounds

/-- A pair of pure finite nonnegative λCh scalars representing a certified
lower and upper envelope `(lower, upper)`. -/
structure EnvelopeScalar (context : Ctx) where
  lower : Scalar context
  upper : Scalar context

/-- Package both envelope bounds into one executable pair value. -/
def EnvelopeScalar.toPairVal {context : Ctx} (env : EnvelopeScalar context) :
    Val context (.product (.real .nonneg) (.real .nonneg)) := ch% (env.lower.value, env.upper.value)

theorem EnvelopeScalar.toPairVal_pure {context : Ctx} (env : EnvelopeScalar context) :
    Pure env.toPairVal := by
  change (env.lower.value.admitted && env.upper.value.admitted) = true
  rw [env.lower.executable, env.upper.executable]
  rfl

/-- Delivery interface realizing a parameter-dependent pair of extended
nonnegative bounds by a pure `EnvelopeScalar`. -/
noncomputable def envelopeFamily {X : QSpace} {context : Ctx}
    (encode : Hom X (environment context)) :
    Core.Request.Interface (X.Carrier → ENNReal × ENNReal) where
  Exhibit := EnvelopeScalar context
  realizes exhibit witness :=
    ∀ x,
      ENNReal.finite (exhibit.lower.eval (encode x)) = (witness x).1 ∧
        ENNReal.finite (exhibit.upper.eval (encode x)) = (witness x).2

/-- Request a sound deterministic lower and upper envelope for the unnormalized
integral `∫ f d⟦source⟧(encode x)` at every encoded parameter `x`. -/
@[trust_claim] noncomputable def integralEnvelopeRequest {X : QSpace} {context : Ctx}
    (encode : Hom X (environment context)) {result : Ty}
    (integrand : (space result).Carrier → ENNReal) :
    Core.Request (LawFamily (environment context) (space result)) :=
  Core.Request.request (envelopeFamily encode)
    fun target bounds =>
      ∀ x,
        ENNReal.le (bounds x).1 (lintegral (target (encode x)).val integrand) ∧
          ENNReal.le (lintegral (target (encode x)).val integrand) (bounds x).2

/-- An answer giving lower and upper bounds on an integral against the measure
of `source`. -/
noncomputable abbrev IntegralEnvelopeAnswer {X : QSpace} {context : Ctx}
    (encode : Hom X (environment context)) {grade : Grade} {result : Ty}
    (source : Code context grade result) (integrand : (space result).Carrier → ENNReal) :=
  LawAnswer (integralEnvelopeRequest encode integrand) source

/-- An answer bounding the total mass of `source`. -/
noncomputable abbrev MassEnvelopeAnswer {X : QSpace} {context : Ctx}
    (encode : Hom X (environment context)) {grade : Grade} {result : Ty}
    (source : Code context grade result) :=
  IntegralEnvelopeAnswer encode source (fun _ => ENNReal.one)

/-- Bounds on the total mass of a program with encoded parameters. -/
noncomputable abbrev EncodedMassEnvelopeAnswer {α : Type} {sourceSpace : Measure.Space α}
    {context : Ctx} {env : FirstOrderContext context} {grade : Grade} {result : Ty}
    (source : Code context grade result)
    (encoding : Exact.Encoded.Encoding sourceSpace env := by infer_encoding) :=
  MassEnvelopeAnswer (Exact.Encoded.lawEncoding encoding.measurable) source

/-- Bounds on the integral of an observable for a program with encoded
parameters. -/
noncomputable abbrev EncodedObservableEnvelopeAnswer {α : Type} {sourceSpace : Measure.Space α}
    {context : Ctx} {env : FirstOrderContext context} {grade : Grade} {result : Ty}
    (source : Code context grade result)
    (observable : Val [result] (.real .nonneg))
    (obsPure : Pure observable := by rfl)
    (encoding : Exact.Encoded.Encoding sourceSpace env := by infer_encoding) :=
  IntegralEnvelopeAnswer (Exact.Encoded.lawEncoding encoding.measurable) source
    (Exact.Encoded.Observable.lawIntegrand observable obsPure)

/-- At each parameter `x`, the lower and upper bounds returned by the program
enclose the integral of the observable against the measure at `encode x`. -/
@[trust_claim] theorem IntegralEnvelopeAnswer.sound {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    {source : Code context grade result} {integrand : (space result).Carrier → ENNReal}
    (answer : IntegralEnvelopeAnswer encode source integrand)
    (safe : Safe source Set.univ) (x : X.Carrier) :
    ENNReal.le (ENNReal.finite (answer.exhibit.lower.eval (encode x)))
        (lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val
          integrand) ∧
      ENNReal.le
        (lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val
          integrand)
        (ENNReal.finite (answer.exhibit.upper.eval (encode x))) := by
  have sat := answer.satisfaction x
  have real := answer.realization x
  rw [answer.target_of (lawDenotation source safe)] at sat
  rw [real.1, real.2]
  exact sat

/-- Lower bound never exceeds upper bound. -/
@[trust_claim] theorem IntegralEnvelopeAnswer.lower_le_upper {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    {source : Code context grade result} {integrand : (space result).Carrier → ENNReal}
    (answer : IntegralEnvelopeAnswer encode source integrand)
    (safe : Safe source Set.univ) (x : X.Carrier) :
    ENNReal.le (ENNReal.finite (answer.exhibit.lower.eval (encode x)))
      (ENNReal.finite (answer.exhibit.upper.eval (encode x))) :=
  let ⟨lo, hi⟩ := answer.sound safe x
  ENNReal.le_trans lo hi

/-- If the integral is positive, the upper bound must also be positive. -/
@[trust_claim] theorem IntegralEnvelopeAnswer.no_silent_zeroing {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    {source : Code context grade result} {integrand : (space result).Carrier → ENNReal}
    (answer : IntegralEnvelopeAnswer encode source integrand)
    (safe : Safe source Set.univ) (x : X.Carrier)
    (pos : lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val
      integrand ≠ ENNReal.zero) :
    ENNReal.finite (answer.exhibit.upper.eval (encode x)) ≠ ENNReal.zero := by
  intro isZero
  have ⟨_, hi⟩ := answer.sound safe x
  rw [isZero] at hi
  exact pos (ENNReal.le_antisymm hi (ENNReal.zero_le _))

/-- Exact recovery when the envelope gap vanishes (`lower = upper`). -/
@[trust_claim] theorem IntegralEnvelopeAnswer.exact_of_zero_gap {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    {source : Code context grade result} {integrand : (space result).Carrier → ENNReal}
    (answer : IntegralEnvelopeAnswer encode source integrand)
    (safe : Safe source Set.univ) (x : X.Carrier)
    (tight : answer.exhibit.lower.eval (encode x) = answer.exhibit.upper.eval (encode x)) :
    ENNReal.finite (answer.exhibit.lower.eval (encode x)) =
      lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val integrand := by
  have ⟨lo, hi⟩ := answer.sound safe x
  rw [← tight] at hi
  exact ENNReal.le_antisymm lo hi

/-- Construct an envelope answer from explicit lower and upper scalars. -/
@[macro_inline, trust_claim] def integralEnvelopeAnswer {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    (source : Code context grade result) (integrand : (space result).Carrier → ENNReal)
    (safe : Safe source Set.univ) (bounds : EnvelopeScalar context)
    (lowerSound : ∀ x,
      ENNReal.le (ENNReal.finite (bounds.lower.eval (encode x)))
        (lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val
          integrand))
    (upperSound : ∀ x,
      ENNReal.le
        (lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val
          integrand)
        (ENNReal.finite (bounds.upper.eval (encode x)))) :
    IntegralEnvelopeAnswer encode source integrand where
  exhibit := bounds
  holds :=
    ⟨_, fun x => (ENNReal.finite (bounds.lower.eval (encode x)),
        ENNReal.finite (bounds.upper.eval (encode x))),
      lawDenotation source safe, fun x => ⟨lowerSound x, upperSound x⟩, fun _ => ⟨rfl, rfl⟩⟩

private theorem ennreal_le_add_right (a b : ENNReal) : ENNReal.le a (ENNReal.add a b) := by
  have h := ENNReal.add_le_add_left (ENNReal.zero_le b) a
  rwa [ENNReal.add_zero] at h

/-- An exact integral `I` supplies both bounds of the interval `[I, I]`. -/
@[macro_inline, trust_claim] def envelopeOfExact {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    {source : Code context grade result} {integrand : (space result).Carrier → ENNReal}
    (answer : IntegralAnswer encode source integrand) :
    IntegralEnvelopeAnswer encode source integrand :=
  let s : Scalar context := answer.exhibit
  { exhibit := ⟨s, s⟩
    holds := by
      obtain ⟨_, _, ⟨safe, rfl⟩, sat, real⟩ := answer.holds
      refine ⟨_, fun x => (ENNReal.finite (s.eval (encode x)),
          ENNReal.finite (s.eval (encode x))),
        lawDenotation source safe, fun x => ?_, fun _ => ⟨rfl, rfl⟩⟩
      have hEq : lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val
          integrand = ENNReal.finite (s.eval (encode x)) :=
        (sat x).trans (real x).symm
      change ENNReal.le (ENNReal.finite (s.eval (encode x)))
          (lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val integrand) ∧
        ENNReal.le
          (lintegral (Laws.embed grade (space result) (meaning source safe (encode x))).val integrand)
          (ENNReal.finite (s.eval (encode x)))
      rw [hEq]
      exact ⟨ENNReal.le_refl _, ENNReal.le_refl _⟩ }

/-- Transfer the bounds on an integral across a transformation certified by
`CircuitPreservesAnswer`. -/
@[macro_inline, trust_claim] def envelopeOfPreserves {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {sourceGrade compiledGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result} {integrand : (space result).Carrier → ENNReal}
    (preserves : CircuitPreservesAnswer encode compiledGrade source)
    (compiled : IntegralEnvelopeAnswer encode preserves.exhibit integrand) :
    IntegralEnvelopeAnswer encode source integrand where
  exhibit := compiled.exhibit
  holds := by
    obtain ⟨_, _, ⟨sSafe, rfl⟩, same, ⟨cSafe, rfl⟩⟩ := preserves.holds
    obtain ⟨_, bounds, ⟨cSafe', rfl⟩, sat, real⟩ := compiled.holds
    refine ⟨_, bounds, lawDenotation source sSafe, fun x => ?_, real⟩
    have hSame : Laws.embed compiledGrade (space result) (meaning preserves.exhibit cSafe (encode x)) =
        Laws.embed sourceGrade (space result) (meaning source sSafe (encode x)) :=
      same x
    have hSat : ENNReal.le (bounds x).1
        (lintegral (Laws.embed compiledGrade (space result) (meaning preserves.exhibit cSafe' (encode x))).val
          integrand) ∧
      ENNReal.le
        (lintegral (Laws.embed compiledGrade (space result) (meaning preserves.exhibit cSafe' (encode x))).val
          integrand)
        (bounds x).2 := sat x
    change ENNReal.le (bounds x).1
        (lintegral (Laws.embed sourceGrade (space result) (meaning source sSafe (encode x))).val
          integrand) ∧
      ENNReal.le
        (lintegral (Laws.embed sourceGrade (space result) (meaning source sSafe (encode x))).val
          integrand)
        (bounds x).2
    rw [← hSame]
    exact hSat

/-- Add the two lower bounds and the two upper bounds for the measures in a
`LawSplit`. -/
@[macro_inline, trust_claim] def envelopeAdd {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (split : LawSplit encode source retained residual)
    (retainedEnv : IntegralEnvelopeAnswer encode retained integrand)
    (residualEnv : IntegralEnvelopeAnswer encode residual integrand) :
    IntegralEnvelopeAnswer encode source integrand :=
  integralEnvelopeAnswer source integrand split.sourceSafe
    ⟨Weighted.Cells.Superpose.scalarAdd retainedEnv.exhibit.lower residualEnv.exhibit.lower,
      Weighted.Cells.Superpose.scalarAdd retainedEnv.exhibit.upper residualEnv.exhibit.upper⟩
    (fun x => by
      have ⟨loRet, _⟩ := retainedEnv.sound split.retainedSafe x
      have ⟨loRes, _⟩ := residualEnv.sound split.residualSafe x
      rw [split.lintegral_eq x integrand, scalarAdd_eval']
      exact ENNReal.add_le_add loRet loRes)
    (fun x => by
      have ⟨_, hiRet⟩ := retainedEnv.sound split.retainedSafe x
      have ⟨_, hiRes⟩ := residualEnv.sound split.residualSafe x
      rw [split.lintegral_eq x integrand, scalarAdd_eval']
      exact ENNReal.add_le_add hiRet hiRes)

/-- The retained mass `Z_S` is a lower bound on the total. Adding
`residualUpper`, an upper bound on the remaining mass, gives an upper bound on
the total. -/
@[macro_inline, trust_claim] def prunedMassEnvelope {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual)
    (retainedMass : IntegralAnswer encode retained (fun _ => ENNReal.one))
    (residualUpper : Scalar context)
    (residualBound : ∀ x,
      ENNReal.le
        (SFinite.mass (space result)
          (Laws.embed residualGrade (space result) (meaning residual split.residualSafe (encode x))))
        (ENNReal.finite (residualUpper.eval (encode x)))) :
    MassEnvelopeAnswer encode source :=
  let retS : Scalar context := retainedMass.exhibit
  integralEnvelopeAnswer source (fun _ => ENNReal.one) split.sourceSafe
    ⟨retS, Weighted.Cells.Superpose.scalarAdd retS residualUpper⟩
    (fun x => by
      rw [split.lintegral_eq x (fun _ => ENNReal.one),
        ← retainedMass.integral split.retainedSafe x]
      exact ennreal_le_add_right _ _)
    (fun x => by
      rw [split.lintegral_eq x (fun _ => ENNReal.one),
        ← retainedMass.integral split.retainedSafe x,
        Measure.lintegral_const, ENNReal.one_mul]
      change ENNReal.le
          (ENNReal.add (ENNReal.finite (retS.eval (encode x)))
            (SFinite.mass (space result)
              (Laws.embed residualGrade (space result) (meaning residual split.residualSafe (encode x)))))
          (ENNReal.finite ((Weighted.Cells.Superpose.scalarAdd retS residualUpper).eval (encode x)))
      rw [scalarAdd_eval']
      exact ENNReal.add_le_add_left (residualBound x) _)

/-- Given an upper bound on the residual integral, bound the full integral by
`[I_S, I_S + residualIntegralUpper]`. -/
@[macro_inline, trust_claim] def prunedIntegralEnvelopeOfUpper {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (split : LawSplit encode source retained residual)
    (retainedInt : IntegralAnswer encode retained integrand)
    (residualIntegralUpper : Scalar context)
    (residualBound : ∀ x,
      ENNReal.le
        (lintegral
          (Laws.embed residualGrade (space result)
            (meaning residual split.residualSafe (encode x))).val integrand)
        (ENNReal.finite (residualIntegralUpper.eval (encode x)))) :
    IntegralEnvelopeAnswer encode source integrand :=
  let retS : Scalar context := retainedInt.exhibit
  integralEnvelopeAnswer source integrand split.sourceSafe
    ⟨retS, Weighted.Cells.Superpose.scalarAdd retS residualIntegralUpper⟩
    (fun x => by
      rw [split.lintegral_eq x integrand, ← retainedInt.integral split.retainedSafe x]
      exact ennreal_le_add_right _ _)
    (fun x => by
      rw [split.lintegral_eq x integrand, ← retainedInt.integral split.retainedSafe x]
      change ENNReal.le
          (ENNReal.add (ENNReal.finite (retS.eval (encode x)))
            (lintegral
              (Laws.embed residualGrade (space result)
                (meaning residual split.residualSafe (encode x))).val integrand))
          (ENNReal.finite ((Weighted.Cells.Superpose.scalarAdd retS residualIntegralUpper).eval (encode x)))
      rw [scalarAdd_eval']
      exact ENNReal.add_le_add_left (residualBound x) _)

/-- We can bound the residual integral by multiplying an upper bound on the
remaining mass by a uniform upper bound on the observable. Adding this product
to the retained integral gives the upper endpoint of the interval. -/
@[macro_inline, trust_claim] def prunedIntegralEnvelope {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (split : LawSplit encode source retained residual)
    (retainedInt : IntegralAnswer encode retained integrand)
    (residualMassUpper integrandUpper : Scalar context)
    (residualMassBound : ∀ x,
      ENNReal.le
        (SFinite.mass (space result)
          (Laws.embed residualGrade (space result) (meaning residual split.residualSafe (encode x))))
        (ENNReal.finite (residualMassUpper.eval (encode x))))
    (integrandBound : ∀ x y, ENNReal.le (integrand y) (ENNReal.finite (integrandUpper.eval (encode x)))) :
    IntegralEnvelopeAnswer encode source integrand :=
  prunedIntegralEnvelopeOfUpper split retainedInt (scalarMul residualMassUpper integrandUpper)
    fun x => by
      have hMono := Measure.lintegral_mono
        (Laws.embed residualGrade (space result)
          (meaning residual split.residualSafe (encode x))).val
        (integrandBound x)
      rw [Measure.lintegral_const, ENNReal.mul_comm] at hMono
      refine ENNReal.le_trans hMono ?_
      rw [scalarMul_eval]
      exact ENNReal.mul_le_mul_right (residualMassBound x) _

/-- Scoring by `weight` multiplies both endpoints of the interval by `weight`.
-/
@[macro_inline, trust_claim] def envelopeScore {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    (weight : Scalar context) {body : Code (.unit :: context) grade result}
    {integrand : (space result).Carrier → ENNReal}
    (bodyEnv : IntegralEnvelopeAnswer encode
      (body.subst (Substitution.single Phrase.unit)) integrand)
    (bodySafe : Safe body Set.univ) :
    IntegralEnvelopeAnswer encode (.bind (.score weight.value) body) integrand :=
  integralEnvelopeAnswer (.bind (.score weight.value) body) integrand
    (Safe.bind (Safe.score weight.safe) bodySafe)
    ⟨scalarMul weight bodyEnv.exhibit.lower, scalarMul weight bodyEnv.exhibit.upper⟩
    (fun x => by
      have subSafe : Safe (body.subst (Substitution.single Phrase.unit)) Set.univ :=
        Safe.subst body (Substitution.single Phrase.unit)
          (fun v => by cases v with | head => exact Safe.unit | tail w => exact Safe.var w)
          bodySafe
      have ⟨lo, _⟩ := bodyEnv.sound subSafe x
      have hLaw : Laws.embed (Grade.join .sfin grade) (space result)
          (meaning (.bind (.score weight.value) body) (Safe.bind (Safe.score weight.safe) bodySafe)
            (encode x)) =
          SFinite.scale (space result)
            (ENNReal.finite (weight.eval (encode x)),
              Laws.embed grade (space result)
                (meaning (body.subst (Substitution.single Phrase.unit)) subSafe (encode x))) := by
        rw [bind_embed_everywhere (.score weight.value) body _ (Safe.score weight.safe) bodySafe
            (encode x),
          Safe.Rules.score_apply _ _ weight.safe, Ch.Meaning.Space.Primitive.scoreValue_apply]
        change SFinite.bind (SFinite.map _ _) _ = _
        rw [SFinite.bind_map]
        have hSub : meaning (body.subst (Substitution.single Phrase.unit)) subSafe (encode x) =
            meaning body bodySafe ((), encode x) :=
          subst_at body bodySafe (Substitution.single Phrase.unit)
            (fun v => by cases v with | head => exact Safe.unit | tail w => exact Safe.var w)
            subSafe (encode x) ((), encode x)
            (fun v => by cases v with | head => exact Safe.Rules.unit_apply _ _ | tail w => exact Safe.Values.var_apply w _ _)
        rw [SFinite.score_bind, hSub]
        rfl
      rw [hLaw, SFinite.scale_val, Measure.lintegral_smul_measure]
      change ENNReal.le
          (ENNReal.finite ((scalarMul weight bodyEnv.exhibit.lower).eval (encode x))) _
      rw [scalarMul_eval]
      exact ENNReal.mul_le_mul_left lo (ENNReal.finite (weight.eval (encode x))))
    (fun x => by
      have subSafe : Safe (body.subst (Substitution.single Phrase.unit)) Set.univ :=
        Safe.subst body (Substitution.single Phrase.unit)
          (fun v => by cases v with | head => exact Safe.unit | tail w => exact Safe.var w)
          bodySafe
      have ⟨_, hi⟩ := bodyEnv.sound subSafe x
      have hLaw : Laws.embed (Grade.join .sfin grade) (space result)
          (meaning (.bind (.score weight.value) body) (Safe.bind (Safe.score weight.safe) bodySafe)
            (encode x)) =
          SFinite.scale (space result)
            (ENNReal.finite (weight.eval (encode x)),
              Laws.embed grade (space result)
                (meaning (body.subst (Substitution.single Phrase.unit)) subSafe (encode x))) := by
        rw [bind_embed_everywhere (.score weight.value) body _ (Safe.score weight.safe) bodySafe
            (encode x),
          Safe.Rules.score_apply _ _ weight.safe, Ch.Meaning.Space.Primitive.scoreValue_apply]
        change SFinite.bind (SFinite.map _ _) _ = _
        rw [SFinite.bind_map]
        have hSub : meaning (body.subst (Substitution.single Phrase.unit)) subSafe (encode x) =
            meaning body bodySafe ((), encode x) :=
          subst_at body bodySafe (Substitution.single Phrase.unit)
            (fun v => by cases v with | head => exact Safe.unit | tail w => exact Safe.var w)
            subSafe (encode x) ((), encode x)
            (fun v => by cases v with | head => exact Safe.Rules.unit_apply _ _ | tail w => exact Safe.Values.var_apply w _ _)
        rw [SFinite.score_bind, hSub]
        rfl
      rw [hLaw, SFinite.scale_val, Measure.lintegral_smul_measure]
      change ENNReal.le _
          (ENNReal.finite ((scalarMul weight bodyEnv.exhibit.upper).eval (encode x)))
      rw [scalarMul_eval]
      exact ENNReal.mul_le_mul_left hi (ENNReal.finite (weight.eval (encode x))))

/-- Suppose we know the integral `I_S` over the retained latent states of a
`bind`. On the other states we need two bounds. `priorResidualUpper` bounds
their total prior mass and `bodyResidualUpper` bounds the integral of the
continuation at each such state, including subsequent scores. The full
integral lies between `I_S` and `I_S + priorResidualUpper *
bodyResidualUpper`. -/
@[macro_inline, trust_claim] def envelopeBindResidualBound {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {priorGrade bodyGrade : Grade} {latent result : Ty}
    {prior : Code context priorGrade latent} {keep : Val (latent :: context) .bool}
    {body : Code (latent :: context) bodyGrade result}
    {integrand : (space result).Carrier → ENNReal}
    (integrandMeas : ENNRealMeasurable (space result).toMeasurable integrand)
    (priorSafe : Safe prior Set.univ) (keepSafe : Safe keep Set.univ)
    (bodySafe : Safe body Set.univ)
    (retainedInt : IntegralAnswer encode (retainedProgram prior keep body) integrand)
    (priorResidualUpper bodyResidualUpper : Scalar context)
    (priorResBound : ∀ x,
      ENNReal.le
        (lintegral (Laws.embed priorGrade (space latent) (meaning prior priorSafe (encode x))).val
          (fun z => match (meaning keep keepSafe (z, encode x) : Bool) with
            | true => ENNReal.zero | false => ENNReal.one))
        (ENNReal.finite (priorResidualUpper.eval (encode x))))
    (bodyResBound : ∀ x z,
      meaning keep keepSafe (z, encode x) = false →
      ENNReal.le
        (lintegral (Laws.embed bodyGrade (space result) (meaning body bodySafe (z, encode x))).val
          integrand)
        (ENNReal.finite (bodyResidualUpper.eval (encode x)))) :
    IntegralEnvelopeAnswer encode (.bind prior body) integrand :=
  let split := latentSplit encode prior keep body priorSafe keepSafe bodySafe
  prunedIntegralEnvelopeOfUpper split retainedInt (scalarMul priorResidualUpper bodyResidualUpper)
    fun x => by
      let resBrSafe := residualBranch_safe keepSafe bodySafe
      have hB := bind_embed_everywhere prior (residualBranch keep body)
        split.residualSafe priorSafe resBrSafe (encode x)
      change ENNReal.le
          (lintegral
            (Laws.embed (Grade.join priorGrade .sfin) (space result)
              (meaning (.bind prior (residualBranch keep body)) split.residualSafe (encode x))).val
            integrand)
          (ENNReal.finite ((scalarMul priorResidualUpper bodyResidualUpper).eval (encode x)))
      rw [hB, SFinite.bind_val, Measure.lintegral_bind _ _ integrandMeas]
      have hPoint : ∀ z,
          ENNReal.le
            (lintegral (meaning (residualBranch keep body) resBrSafe (z, encode x)).val integrand)
            (ENNReal.mul (ENNReal.finite (bodyResidualUpper.eval (encode x)))
              (match (meaning keep keepSafe (z, encode x) : Bool) with
                | true => ENNReal.zero | false => ENNReal.one)) := by
        intro z
        cases hKeep : (meaning keep keepSafe (z, encode x) : Bool)
        · rw [residualBranch_false keepSafe bodySafe resBrSafe _ hKeep]
          change ENNReal.le _ (ENNReal.mul _ ENNReal.one)
          rw [ENNReal.mul_one]
          exact bodyResBound x z hKeep
        · rw [residualBranch_true keepSafe bodySafe resBrSafe _ hKeep,
            SFinite.zero_val, Measure.lintegral_zero_measure]
          change ENNReal.le ENNReal.zero (ENNReal.mul _ ENNReal.zero)
          rw [ENNReal.mul_zero]
          exact ENNReal.le_refl _
      have hMono := Measure.lintegral_mono
        (Laws.embed priorGrade (space latent) (meaning prior priorSafe (encode x))).val hPoint
      have hIndMeas : ENNRealMeasurable (space latent).toMeasurable
          (fun z => match (meaning keep keepSafe (z, encode x) : Bool) with
            | true => ENNReal.zero | false => ENNReal.one) := by
        let hKeepHom : Hom (space latent) (space .bool) :=
          Hom.comp (meaning keep keepSafe)
            (QuasiBorel.Space.pair (Hom.identity (space latent))
              (Hom.constant (space latent) (environment context) (encode x)))
        have hBoolMeas : ENNRealMeasurable (space .bool).toMeasurable
            (fun b : Bool => match b with | true => ENNReal.zero | false => ENNReal.one) :=
          ENNRealMeasurable.of_measurableMap fun {s} _ => by
            rw [Ch.Meaning.Fix.Generator.bool_discrete]
            exact Measure.Space.discrete_measurable _
        exact hBoolMeas.comp hKeepHom.toMeasurable
      rw [Measure.lintegral_smul _ _ hIndMeas] at hMono
      refine ENNReal.le_trans hMono ?_
      rw [scalarMul_eval]
      change ENNReal.le _
        (ENNReal.mul (ENNReal.finite (priorResidualUpper.eval (encode x)))
          (ENNReal.finite (bodyResidualUpper.eval (encode x))))
      rw [ENNReal.mul_comm (ENNReal.finite (priorResidualUpper.eval (encode x)))]
      exact ENNReal.mul_le_mul_left (priorResBound x) _

/-- Compute bounds on the mass of an encoded program from its retained mass
and an upper bound on the residual mass. -/
@[macro_inline, trust_claim] def prunedEncodedMassEnvelope {α : Type}
    {sourceSpace : Measure.Space α} {context : Ctx} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit (Exact.Encoded.lawEncoding encoding.measurable) source retained residual)
    (retainedMass : Exact.Encoded.MassAnswer sourceSpace env retained encoding)
    (residualUpper : Scalar context)
    (residualBound : ∀ x,
      ENNReal.le
        (SFinite.mass (space result)
          (Laws.embed residualGrade (space result)
            (meaning residual split.residualSafe (Exact.Encoded.lawEncoding encoding.measurable x))))
        (ENNReal.finite (residualUpper.eval (Exact.Encoded.lawEncoding encoding.measurable x)))) :
    EncodedMassEnvelopeAnswer source encoding :=
  prunedMassEnvelope split retainedMass residualUpper residualBound

section T05Witness

/-- Prior weight `51/100` in the unit interval. -/
def p51 : Syntax.Type.Domain.RatIn .unitInterval := ⟨51 /. 100, by decide +kernel⟩

/-- Two-path latent model illustrating the `T05` pruning trap: latent `true`
has prior mass `51/100` and observation likelihood `0`, while latent `false`
has prior mass `49/100` and observation likelihood `1`. -/
def t05Prior : Code [] .prob .bool := Code.flip p51

/-- Observation likelihood supported solely on the pruned latent `false`. -/
def t05Likelihood : Code [.bool] .sfin .unit :=
  ch% selected ⊢ score (if selected then (0 : ℝ≥0) else 1)

/-- Full `T05` unnormalized model. -/
def t05Model : Code [] .sfin .unit :=
  ch% do
    let selected ← t05Prior
    t05Likelihood selected

/-- Top-1 retention predicate keeping only the highest-prior path (`true`). -/
def t05KeepTop1 : Val [.bool] .bool := ch% selected ⊢ selected

private theorem t05Prior_true_mass (safe : Safe t05Prior Set.univ) :
    (SFinite.ofProbability (meaning t05Prior safe ())).val (Set.singleton true) =
      ENNReal.finite (NNReal.ofRat (51 /. 100) (by decide +kernel)) := by
  have h := Ch.Meaning.Fix.Generator.flip_true p51 safe (Safe.Region.everywhere [] ())
  rw [Safe.Meaning.meaningOn_eq_meaning (Code.flip p51) safe safe] at h
  exact h

private theorem t05Prior_false_mass (safe : Safe t05Prior Set.univ) :
    (SFinite.ofProbability (meaning t05Prior safe ())).val (Set.singleton false) =
      ENNReal.finite (NNReal.ofRat (49 /. 100) (by decide +kernel)) := by
  let μ := (SFinite.ofProbability (meaning t05Prior safe ())).val
  have hprob : μ.IsProbability := SFinite.ofProbability_probability _
  have hsum : ENNReal.add (μ (Set.singleton false)) (μ (Set.singleton true)) = ENNReal.one := by
    have hconst : Measure.lintegral μ (fun _ => ENNReal.one) = ENNReal.one := by
      rw [Measure.lintegral_const, ENNReal.one_mul]
      exact hprob.univ_eq_one
    have hl := lintegral_spaceBool μ (fun _ => ENNReal.one)
    rw [ENNReal.mul_one, ENNReal.mul_one] at hl
    exact hl.symm.trans hconst
  rw [t05Prior_true_mass safe] at hsum
  have h1 : ENNReal.add (ENNReal.finite (NNReal.ofRat (49 /. 100) (by decide +kernel)))
      (ENNReal.finite (NNReal.ofRat (51 /. 100) (by decide +kernel))) = ENNReal.one := by
    change ENNReal.finite (NNReal.add (NNReal.ofRat (49 /. 100) (by decide +kernel))
      (NNReal.ofRat (51 /. 100) (by decide +kernel))) = ENNReal.finite NNReal.one
    rw [← NNReal.ofRat_add, ← NNReal.ofRat_one]
    congr 1
    apply NNReal.ofRat_congr
    decide +kernel
  obtain ⟨r, hr⟩ := ENNReal.exists_finite_of_finite (hprob.to_finite.apply (Set.singleton false))
  rw [hr] at hsum
  have hcancel : r = NNReal.ofRat (49 /. 100) (by decide +kernel) :=
    NNReal.add_right_cancel (ENNReal.finite_injective (hsum.trans h1.symm))
  exact hr.trans (congrArg ENNReal.finite hcancel)

/-- Keeping only the most probable state gives the observation mass zero, even
though its true mass is `49/100`. Accounting for the possible contribution of
the discarded state gives the interval `[0, 49/100]`. -/
@[trust_claim] theorem t05_silent_pruning_unsound_envelope_sound :
    let priorSafe : Safe t05Prior Set.univ := codeFlip_safe p51
    let likeSafe : Safe t05Likelihood Set.univ :=
      Safe.score (Safe.ite (Safe.var .head)
        (Safe.literal (.real .nonneg) _) (Safe.literal (.real .nonneg) _))
    let split := latentSplit (Hom.identity (environment [])) t05Prior t05KeepTop1 t05Likelihood
      priorSafe (Safe.var .head) likeSafe
    SFinite.mass (space .unit) (meaning (retainedProgram t05Prior t05KeepTop1 t05Likelihood)
        split.retainedSafe ()) = ENNReal.zero ∧
      SFinite.mass (space .unit) (meaning t05Model split.sourceSafe ()) =
        ENNReal.finite (NNReal.ofRat (49 /. 100) (by decide +kernel)) ∧
      ∃ env : MassEnvelopeAnswer (Hom.identity (environment [])) t05Model,
        env.exhibit.lower.eval () = NNReal.zero ∧
          env.exhibit.upper.eval () = NNReal.ofRat (49 /. 100) (by decide +kernel) ∧
          ENNReal.finite (env.exhibit.upper.eval ()) ≠ ENNReal.zero := by
  intro priorSafe likeSafe split
  have likeMass : ∀ b : Bool,
      SFinite.mass (space .unit) (meaning t05Likelihood likeSafe (b, ())) =
        if b then ENNReal.zero else ENNReal.one := by
    intro b
    let lit0 : Val [.bool] (.real .nonneg) := .literal (.real .nonneg) ⟨0, by decide +kernel⟩
    let lit1 : Val [.bool] (.real .nonneg) := .literal (.real .nonneg) ⟨1, by decide +kernel⟩
    have wSafe : Safe (Phrase.ite (Phrase.var .head : Val [.bool] .bool) lit0 lit1)
        Set.univ := Safe.ite (Safe.var .head) (Safe.literal _ _) (Safe.literal _ _)
    rw [show meaning t05Likelihood likeSafe (b, ()) =
        Ch.Meaning.Space.Primitive.scoreValue (meaning _ wSafe (b, ())) from
          Safe.Rules.score_apply _ _ wSafe (b, ()),
      Ch.Meaning.Space.Primitive.scoreValue_apply, SFinite.mass_map, SFinite.mass_score,
      Safe.Values.ite_apply _ _ _ wSafe (Safe.var .head) (Safe.literal _ _) (Safe.literal _ _),
      Safe.Values.var_apply, Safe.Rules.literal_apply, Safe.Rules.literal_apply]
    cases b
    · change ENNReal.finite (NNReal.ofRat 1 (by decide +kernel)) = ENNReal.one
      rw [NNReal.ofRat_one]
      rfl
    · change ENNReal.finite (NNReal.ofRat 0 (by decide +kernel)) = ENNReal.zero
      rw [NNReal.ofRat_zero]
      rfl
  have keepSafe : Safe t05KeepTop1 Set.univ := Safe.var .head
  have hRetZero : SFinite.mass (space .unit)
      (meaning (retainedProgram t05Prior t05KeepTop1 t05Likelihood) split.retainedSafe ()) =
      ENNReal.zero := by
    let retBrSafe := retainedBranch_safe keepSafe likeSafe
    have hB := bind_embed_everywhere t05Prior (retainedBranch t05KeepTop1 t05Likelihood)
      split.retainedSafe priorSafe retBrSafe ()
    rw [show SFinite.mass (space .unit)
        (meaning (retainedProgram t05Prior t05KeepTop1 t05Likelihood) split.retainedSafe ()) = _
        from congrArg (SFinite.mass (space .unit)) hB,
      SFinite.mass_bind]
    have hZero : ∀ b : Bool,
        SFinite.mass (space .unit)
          (meaning (retainedBranch t05KeepTop1 t05Likelihood) retBrSafe (b, ())) = ENNReal.zero := by
      intro b
      cases b
      · rw [retainedBranch_false keepSafe likeSafe retBrSafe (false, ())
            (Safe.Values.var_apply .head _ _),
          SFinite.mass_zero]
      · rw [retainedBranch_true keepSafe likeSafe retBrSafe (true, ())
            (Safe.Values.var_apply .head _ _)]
        exact likeMass true
    exact (Measure.lintegral_congr _ hZero).trans (Measure.lintegral_zero _)
  have hResMass : SFinite.mass (space .unit)
      (meaning (residualProgram t05Prior t05KeepTop1 t05Likelihood) split.residualSafe ()) =
      ENNReal.finite (NNReal.ofRat (49 /. 100) (by decide +kernel)) := by
    let resBrSafe := residualBranch_safe keepSafe likeSafe
    have hB := bind_embed_everywhere t05Prior (residualBranch t05KeepTop1 t05Likelihood)
      split.residualSafe priorSafe resBrSafe ()
    rw [show SFinite.mass (space .unit)
        (meaning (residualProgram t05Prior t05KeepTop1 t05Likelihood) split.residualSafe ()) = _
        from congrArg (SFinite.mass (space .unit)) hB,
      SFinite.mass_bind]
    have hVal : ∀ b : Bool,
        SFinite.mass (space .unit)
          (meaning (residualBranch t05KeepTop1 t05Likelihood) resBrSafe (b, ())) =
          if b then ENNReal.zero else ENNReal.one := by
      intro b
      cases b
      · rw [residualBranch_false keepSafe likeSafe resBrSafe (false, ())
            (Safe.Values.var_apply .head _ _)]
        exact likeMass false
      · rw [residualBranch_true keepSafe likeSafe resBrSafe (true, ())
            (Safe.Values.var_apply .head _ _),
          SFinite.mass_zero]
        rfl
    refine (Measure.lintegral_congr _ hVal).trans ?_
    have hbool := lintegral_spaceBool
      (SFinite.ofProbability (meaning t05Prior priorSafe ())).val
      (fun b => if b then ENNReal.zero else ENNReal.one)
    refine hbool.trans ?_
    rw [t05Prior_false_mass priorSafe, t05Prior_true_mass priorSafe]
    change ENNReal.add (ENNReal.mul _ ENNReal.one) (ENNReal.mul _ ENNReal.zero) = _
    rw [ENNReal.mul_one, ENNReal.mul_zero, ENNReal.add_zero]
  have hSrcMass : SFinite.mass (space .unit) (meaning t05Model split.sourceSafe ()) =
      ENNReal.finite (NNReal.ofRat (49 /. 100) (by decide +kernel)) := by
    have hEq := split.mass_eq ()
    change SFinite.mass (space .unit) (meaning t05Model split.sourceSafe ()) =
        ENNReal.add
          (SFinite.mass (space .unit)
            (meaning (retainedProgram t05Prior t05KeepTop1 t05Likelihood) split.retainedSafe ()))
          (SFinite.mass (space .unit)
            (meaning (residualProgram t05Prior t05KeepTop1 t05Likelihood) split.residualSafe ()))
      at hEq
    rw [hEq, hRetZero, hResMass, ENNReal.zero_add]
  let zeroScalar : Scalar [] := Weighted.Cells.Superpose.scalarZero
  have hZeroEval : zeroScalar.eval () = NNReal.zero := by
    change meaning (Phrase.literal (context := []) (.real .nonneg) Weighted.Cells.Superpose.zeroNonnegLit)
      (Safe.literal (.real .nonneg) Weighted.Cells.Superpose.zeroNonnegLit) () = NNReal.zero
    rw [Safe.Rules.literal_apply]
    exact NNReal.ofRat_zero
  let retAnswer : IntegralAnswer (Hom.identity (environment []))
      (retainedProgram t05Prior t05KeepTop1 t05Likelihood) (fun _ => ENNReal.one) :=
    integralAnswer _ split.retainedSafe (value := fun _ => ENNReal.zero)
      (fun _ => by
        rw [Measure.lintegral_const, ENNReal.one_mul]
        exact hRetZero)
      ⟨zeroScalar, fun x => by
        cases x
        change ENNReal.finite (zeroScalar.eval ()) = ENNReal.zero
        rw [hZeroEval]
        rfl⟩
  let upperScalar : Scalar [] := ⟨Phrase.literal (.real .nonneg) ⟨49 /. 100, by decide +kernel⟩, rfl⟩
  have hUpperEval : upperScalar.eval () = NNReal.ofRat (49 /. 100) (by decide +kernel) := by
    change meaning (Phrase.literal (context := []) (.real .nonneg) ⟨49 /. 100, by decide +kernel⟩)
      (Safe.literal (.real .nonneg) ⟨49 /. 100, by decide +kernel⟩) () = _
    rw [Safe.Rules.literal_apply]
    rfl
  let env := prunedMassEnvelope split retAnswer upperScalar fun x => by
    cases x
    change ENNReal.le
        (SFinite.mass (space .unit)
          (meaning (residualProgram t05Prior t05KeepTop1 t05Likelihood) split.residualSafe ()))
        (ENNReal.finite (upperScalar.eval ()))
    rw [hResMass, hUpperEval]
    exact ENNReal.le_refl _
  refine ⟨hRetZero, hSrcMass, env, ?_, ?_, ?_⟩
  · exact hZeroEval
  · change (Weighted.Cells.Superpose.scalarAdd zeroScalar upperScalar).eval () = _
    rw [scalarAdd_eval', hZeroEval, hUpperEval, NNReal.zero_add]
  · change ENNReal.finite ((Weighted.Cells.Superpose.scalarAdd zeroScalar upperScalar).eval ()) ≠ ENNReal.zero
    rw [scalarAdd_eval', hZeroEval, hUpperEval, NNReal.zero_add]
    intro eq
    have h0 : (49 /. 100 : Rat) = 0 := by
      have := ENNReal.finite_injective eq
      rw [← NNReal.ofRat_zero] at this
      exact NNReal.ofRat_injective this
    exact absurd h0 (by decide +kernel)

end T05Witness

end ModeB_DeterministicBounds

section ModeC_ProperlyWeightedHybrid

/-- Multiply the weight component of a weighted sampler by a constant
nonnegative rational factor `factor`. -/
def scaleWeightCode {context : Ctx} {result : Ty}
    (factor : Syntax.Type.Domain.RatIn .nonneg)
    (sampler : Code context .prob (.product result (.real .nonneg))) :
    Code context .prob (.product result (.real .nonneg)) :=
  ch% do
    let sample ← sampler
    return (sample.1, (factor : ℝ≥0) * sample.2)

/-- Safety of `scaleWeightCode`. -/
@[trust_claim] theorem scaleWeightCode_safe {context : Ctx} {result : Ty}
    (factor : Syntax.Type.Domain.RatIn .nonneg)
    {sampler : Code context .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Set.univ) :
    Safe (scaleWeightCode factor sampler) Set.univ :=
  Safe.bind samplerSafe
    (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var .head))
      (Safe.binary _ (Safe.literal _ _) (Safe.projectSecond (Safe.var .head)))))

/-- Scaling a weighted sampler's weight by `factor` scales its induced weighted
s-finite law by `factor`. -/
@[trust_claim] theorem scaleWeightCode_weighted {context : Ctx} {result : Ty}
    (factor : Syntax.Type.Domain.RatIn .nonneg)
    {sampler : Code context .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Set.univ) (input : (environment context).Carrier) :
    SFinite.bind
        (Laws.embed .prob (space (.product result (.real .nonneg)))
          (meaning (scaleWeightCode factor sampler) (scaleWeightCode_safe factor samplerSafe) input))
        (SFinite.weightedLane (space result)) =
      SFinite.scale (space result)
        (ENNReal.finite (NNReal.ofRat factor.1 (Syntax.Type.Domain.holdsRat_nonneg factor.2)),
          SFinite.bind
            (Laws.embed .prob (space (.product result (.real .nonneg)))
              (meaning sampler samplerSafe input))
            (SFinite.weightedLane (space result))) := by
  let retVal : Val (.product result (.real .nonneg) :: context) (.product result (.real .nonneg)) :=
    .pair (.projectFirst (.var .head))
      (.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
        (.literal (.real .nonneg) factor)
        (.projectSecond (.var .head)))
  let retValSafe : Safe retVal Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var .head))
      (Safe.binary _ (Safe.literal _ _) (Safe.projectSecond (Safe.var .head)))
  have hB := bind_embed_everywhere sampler (.ret retVal) (scaleWeightCode_safe factor samplerSafe)
    samplerSafe (Safe.ret retValSafe) input
  change SFinite.bind
      (Laws.embed (Grade.prob.join .prob) (space (.product result (.real .nonneg)))
        (meaning (.bind sampler (.ret retVal)) (scaleWeightCode_safe factor samplerSafe) input))
      (SFinite.weightedLane (space result)) = _
  rw [hB, SFinite.bind_assoc]
  apply SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro f hf
  have hLaneMeas : ENNRealMeasurable (space (.product result (.real .nonneg))).toMeasurable
      (fun lane => lintegral ((SFinite.toKernel (SFinite.weightedLane (space result))).toFun lane) f) :=
    Kernel.lintegral_measurable (SFinite.toKernel (SFinite.weightedLane (space result))) hf
  rw [SFinite.bind_val, Measure.lintegral_bind _ _ hf, SFinite.scale_val,
    Measure.lintegral_smul_measure, SFinite.bind_val, Measure.lintegral_bind _ _ hf,
    ← Measure.lintegral_smul _ _ hLaneMeas]
  apply Measure.lintegral_congr
  intro lane
  have hStep : SFinite.bind (Laws.embed .prob _ (meaning (.ret retVal) (Safe.ret retValSafe) (lane, input)))
      (SFinite.weightedLane (space result)) =
    SFinite.scale (space result)
      (ENNReal.finite (NNReal.ofRat factor.1 (Syntax.Type.Domain.holdsRat_nonneg factor.2)),
        SFinite.weightedLane (space result) lane) := by
    rw [Safe.Rules.ret_everywhere_of _ _ retValSafe, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    have hVal : meaning retVal retValSafe (lane, input) =
        (lane.1, NNReal.mul (NNReal.ofRat factor.1 (Syntax.Type.Domain.holdsRat_nonneg factor.2)) lane.2) := by
      rw [Safe.Rules.pair_apply _ _ _ (Safe.projectFirst (Safe.var .head))
          (Safe.binary _ (Safe.literal _ _) (Safe.projectSecond (Safe.var .head))),
        Safe.Rules.projectFirst_apply _ _ (Safe.var .head),
        Safe.Values.binary_apply _ _ _ _ (Safe.literal _ _) (Safe.projectSecond (Safe.var .head)),
        Safe.Rules.literal_apply, Safe.Rules.projectSecond_apply _ _ (Safe.var .head),
        Safe.Values.var_apply]
      rfl
    rw [hVal, Ch.Meaning.Square.weightedLane_point, Ch.Meaning.Square.weightedLane_point,
      Ch.Meaning.Square.weightedPoint_scale, Ch.Meaning.Square.weightedPoint_scale,
      SFinite.scale_scale]
    rfl
  change lintegral (SFinite.bind (Laws.embed .prob _ (meaning (.ret retVal) (Safe.ret retValSafe) (lane, input)))
      (SFinite.weightedLane (space result))).val f = _
  rw [hStep, SFinite.scale_val, Measure.lintegral_smul_measure]
  rfl

/-- Choose either component with probability `1/2` and double the weight of
its sample to compensate for that choice. -/
def halfProb : Syntax.Type.Domain.RatIn .unitInterval := ⟨1 /. 2, by decide +kernel⟩

def twoFactor : Syntax.Type.Domain.RatIn .nonneg := ⟨2, by decide +kernel⟩

/-- Draw from the retained sampler with probability `p = threshold` and the
residual sampler with probability `1 - p`. Multiply the returned weight by the
reciprocal of the branch probability. We require `0 < p < 1`. -/
def hybridWeightedCode {context : Ctx} {result : Ty}
    (threshold : Syntax.Type.Domain.RatIn .unitInterval)
    (invTrue invFalse : Syntax.Type.Domain.RatIn .nonneg)
    (retainedSampler residualSampler : Code context .prob (.product result (.real .nonneg))) :
    Code context .prob (.product result (.real .nonneg)) :=
  ch% do
    let retained ← Code.flip threshold
    Code.ite retained (scaleWeightCode invTrue retainedSampler)
      (scaleWeightCode invFalse residualSampler)

/-- Safety of `hybridWeightedCode`. -/
@[trust_claim] theorem hybridWeightedCode_safe {context : Ctx} {result : Ty}
    (threshold : Syntax.Type.Domain.RatIn .unitInterval)
    (invTrue invFalse : Syntax.Type.Domain.RatIn .nonneg)
    {retainedSampler residualSampler : Code context .prob (.product result (.real .nonneg))}
    (retSafe : Safe retainedSampler Set.univ) (resSafe : Safe residualSampler Set.univ) :
    Safe (hybridWeightedCode threshold invTrue invFalse retainedSampler residualSampler) Set.univ :=
  Safe.bind (codeFlip_safe threshold)
    (codeIte_safe (Safe.var .head)
      (scaleWeightCode_safe invTrue (Safe.rename _ _ retSafe))
      (scaleWeightCode_safe invFalse (Safe.rename _ _ resSafe)))

private theorem flip_true_mass {context : Ctx}
    (threshold : Syntax.Type.Domain.RatIn .unitInterval)
    (safe : Safe (Code.flip (context := context) threshold) Set.univ)
    (input : (environment context).Carrier) :
    (SFinite.ofProbability (meaning (Code.flip threshold) safe input)).val (Set.singleton true) =
      (Ch.Carrier.Threshold.thresholdValue threshold).toENNReal := by
  have h := Ch.Meaning.Fix.Generator.flip_true threshold safe
    (Safe.Region.everywhere context input)
  rw [Safe.Meaning.meaningOn_eq_meaning _ safe safe] at h
  exact h

private theorem flip_false_mass {context : Ctx}
    (threshold : Syntax.Type.Domain.RatIn .unitInterval)
    (safe : Safe (Code.flip (context := context) threshold) Set.univ)
    (input : (environment context).Carrier) :
    (SFinite.ofProbability (meaning (Code.flip threshold) safe input)).val (Set.singleton false) =
      ENNReal.finite (NNReal.ofRat (1 - threshold.1)
        ((Rat.le_iff_sub_nonneg threshold.1 1).mp
          (Syntax.Type.Domain.holdsRat_unitInterval threshold.2).2)) := by
  let μ := (SFinite.ofProbability (meaning (Code.flip threshold) safe input)).val
  have hprob : μ.IsProbability := SFinite.ofProbability_probability _
  have hsum : ENNReal.add (μ (Set.singleton false)) (μ (Set.singleton true)) = ENNReal.one := by
    have hconst : Measure.lintegral μ (fun _ => ENNReal.one) = ENNReal.one := by
      rw [Measure.lintegral_const, ENNReal.one_mul]
      exact hprob.univ_eq_one
    have hl := lintegral_spaceBool μ (fun _ => ENNReal.one)
    rw [ENNReal.mul_one, ENNReal.mul_one] at hl
    exact hl.symm.trans hconst
  rw [flip_true_mass threshold safe input] at hsum
  have h0 : 0 ≤ threshold.1 := (Syntax.Type.Domain.holdsRat_unitInterval threshold.2).1
  have h1sub : 0 ≤ 1 - threshold.1 :=
    (Rat.le_iff_sub_nonneg threshold.1 1).mp (Syntax.Type.Domain.holdsRat_unitInterval threshold.2).2
  have htv : (Ch.Carrier.Threshold.thresholdValue threshold).toENNReal =
      ENNReal.finite (NNReal.ofRat threshold.1 h0) := rfl
  rw [htv] at hsum
  have hcomp : ENNReal.add
      (ENNReal.finite (NNReal.ofRat (1 - threshold.1) h1sub))
      (ENNReal.finite (NNReal.ofRat threshold.1 h0)) = ENNReal.one := by
    change ENNReal.finite (NNReal.add
      (NNReal.ofRat (1 - threshold.1) h1sub)
      (NNReal.ofRat threshold.1 h0)) = ENNReal.finite NNReal.one
    rw [← NNReal.ofRat_add, ← NNReal.ofRat_one]
    congr 1
    apply NNReal.ofRat_congr
    exact Rat.sub_add_cancel
  obtain ⟨r, hr⟩ := ENNReal.exists_finite_of_finite (hprob.to_finite.apply (Set.singleton false))
  rw [hr] at hsum
  have hcancel : r = NNReal.ofRat (1 - threshold.1) h1sub :=
    NNReal.add_right_cancel (ENNReal.finite_injective (hsum.trans hcomp.symm))
  exact hr.trans (congrArg ENNReal.finite hcancel)

/-- Suppose each sampler is properly weighted for its part of a `LawSplit`.
Selecting between them with probabilities `p` and `1 - p` and correcting the
weight for that selection gives a properly weighted sampler for the original
measure. For `0 < p < 1` this works even if one of the two measures has mass
zero. -/
@[macro_inline, trust_claim] def prunedHybridWeightedWith {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual)
    (threshold : Syntax.Type.Domain.RatIn .unitInterval)
    (invTrue invFalse : Syntax.Type.Domain.RatIn .nonneg)
    (hInvTrue : threshold.1 * invTrue.1 = 1)
    (hInvFalse : (1 - threshold.1) * invFalse.1 = 1)
    (retainedSampler : LawAnswer (weightedSamplerAt encode result) retained)
    (residualSampler : LawAnswer (weightedSamplerAt encode result) residual) :
    LawAnswer (weightedSamplerAt encode result) source :=
  let retCode : Code context .prob (.product result (.real .nonneg)) := retainedSampler.exhibit
  let resCode : Code context .prob (.product result (.real .nonneg)) := residualSampler.exhibit
  { exhibit := hybridWeightedCode threshold invTrue invFalse retCode resCode
    holds := by
      obtain ⟨_, _, ⟨retSrcSafe, rfl⟩, retSat, ⟨retSampSafe, rfl⟩⟩ := retainedSampler.holds
      obtain ⟨_, _, ⟨resSrcSafe, rfl⟩, resSat, ⟨resSampSafe, rfl⟩⟩ := residualSampler.holds
      let hSafe := hybridWeightedCode_safe threshold invTrue invFalse retSampSafe resSampSafe
      refine ⟨_, _, lawDenotation source split.sourceSafe, fun x => ?_, ⟨hSafe, rfl⟩⟩
      let input := encode x
      have flipSafe : Safe (Code.flip (context := context) threshold) Set.univ :=
        codeFlip_safe threshold
      let retWeakSafe := Safe.rename retCode (Renaming.weaken .bool) retSampSafe
      let resWeakSafe := Safe.rename resCode (Renaming.weaken .bool) resSampSafe
      let branchSafe := codeIte_safe (Safe.var .head)
        (scaleWeightCode_safe invTrue retWeakSafe)
        (scaleWeightCode_safe invFalse resWeakSafe)
      have hB := bind_embed_everywhere (Code.flip threshold)
        (Code.ite (.var .head)
          (scaleWeightCode invTrue (retCode.weaken .bool))
          (scaleWeightCode invFalse (resCode.weaken .bool)))
        hSafe flipSafe branchSafe input
      change SFinite.bind
          (Laws.embed (Grade.prob.join .prob) (space (.product result (.real .nonneg)))
            (meaning
              (.bind (Code.flip threshold)
                (Code.ite (.var .head)
                  (scaleWeightCode invTrue (retCode.weaken .bool))
                  (scaleWeightCode invFalse (resCode.weaken .bool))))
              hSafe input))
          (SFinite.weightedLane (space result)) =
        Laws.embed sourceGrade (space result) (meaning source split.sourceSafe input)
      rw [hB, SFinite.bind_assoc, split.decompose x]
      apply SFinite.Law.ext
      apply (Measure.eq_iff_lintegral _ _).mpr
      intro f hf
      rw [SFinite.bind_val, Measure.lintegral_bind _ _ hf, lintegral_lawAdd]
      have hBool := lintegral_spaceBool
        (SFinite.ofProbability (meaning (Code.flip threshold) flipSafe input)).val
        (fun b => lintegral
          (SFinite.bind
            (Laws.embed .prob _ (meaning (Code.ite (.var .head)
              (scaleWeightCode invTrue (retCode.weaken .bool))
              (scaleWeightCode invFalse (resCode.weaken .bool)))
              branchSafe (b, input)))
            (SFinite.weightedLane (space result))).val f)
      refine hBool.trans ?_
      rw [flip_false_mass threshold flipSafe input, flip_true_mass threshold flipSafe input]
      have hTrue : SFinite.bind
          (Laws.embed .prob _ (meaning (Code.ite (.var .head)
            (scaleWeightCode invTrue (retCode.weaken .bool))
            (scaleWeightCode invFalse (resCode.weaken .bool)))
            branchSafe (true, input)))
          (SFinite.weightedLane (space result)) =
          SFinite.scale (space result)
            (ENNReal.finite (NNReal.ofRat invTrue.1 (Syntax.Type.Domain.holdsRat_nonneg invTrue.2)),
              Laws.embed retainedGrade (space result) (meaning retained split.retainedSafe input)) := by
        dsimp only [Phrase.weaken]
        rw [codeIte_true (Safe.var .head)
            (scaleWeightCode_safe invTrue retWeakSafe)
            (scaleWeightCode_safe invFalse resWeakSafe) branchSafe (true, input)
            (Safe.Values.var_apply .head _ _),
          scaleWeightCode_weighted invTrue retWeakSafe (true, input),
          rename_at retCode retSampSafe (Renaming.weaken .bool)
            retWeakSafe (true, input) input (fun _ => rfl)]
        exact congrArg (fun law => SFinite.scale (space result) (_, law)) (retSat x)
      have hFalse : SFinite.bind
          (Laws.embed .prob _ (meaning (Code.ite (.var .head)
            (scaleWeightCode invTrue (retCode.weaken .bool))
            (scaleWeightCode invFalse (resCode.weaken .bool)))
            branchSafe (false, input)))
          (SFinite.weightedLane (space result)) =
          SFinite.scale (space result)
            (ENNReal.finite (NNReal.ofRat invFalse.1 (Syntax.Type.Domain.holdsRat_nonneg invFalse.2)),
              Laws.embed residualGrade (space result) (meaning residual split.residualSafe input)) := by
        dsimp only [Phrase.weaken]
        rw [codeIte_false (Safe.var .head)
            (scaleWeightCode_safe invTrue retWeakSafe)
            (scaleWeightCode_safe invFalse resWeakSafe) branchSafe (false, input)
            (Safe.Values.var_apply .head _ _),
          scaleWeightCode_weighted invFalse resWeakSafe (false, input),
          rename_at resCode resSampSafe (Renaming.weaken .bool)
            resWeakSafe (false, input) input (fun _ => rfl)]
        exact congrArg (fun law => SFinite.scale (space result) (_, law)) (resSat x)
      rw [hTrue, hFalse, SFinite.scale_val, SFinite.scale_val,
        Measure.lintegral_smul_measure, Measure.lintegral_smul_measure,
        ← ENNReal.mul_assoc, ← ENNReal.mul_assoc]
      have h0 : 0 ≤ threshold.1 := (Syntax.Type.Domain.holdsRat_unitInterval threshold.2).1
      have h1sub : 0 ≤ 1 - threshold.1 :=
        (Rat.le_iff_sub_nonneg threshold.1 1).mp (Syntax.Type.Domain.holdsRat_unitInterval threshold.2).2
      have hCancelTrue : ENNReal.mul (Ch.Carrier.Threshold.thresholdValue threshold).toENNReal
          (ENNReal.finite (NNReal.ofRat invTrue.1 (Syntax.Type.Domain.holdsRat_nonneg invTrue.2))) =
          ENNReal.one := by
        change ENNReal.finite (NNReal.mul (NNReal.ofRat threshold.1 h0)
          (NNReal.ofRat invTrue.1 (Syntax.Type.Domain.holdsRat_nonneg invTrue.2))) =
          ENNReal.finite NNReal.one
        rw [← NNReal.ofRat_mul, ← NNReal.ofRat_one]
        congr 1
        exact NNReal.ofRat_congr hInvTrue
      have hCancelFalse : ENNReal.mul
          (ENNReal.finite (NNReal.ofRat (1 - threshold.1) h1sub))
          (ENNReal.finite (NNReal.ofRat invFalse.1 (Syntax.Type.Domain.holdsRat_nonneg invFalse.2))) =
          ENNReal.one := by
        change ENNReal.finite (NNReal.mul
          (NNReal.ofRat (1 - threshold.1) h1sub)
          (NNReal.ofRat invFalse.1 (Syntax.Type.Domain.holdsRat_nonneg invFalse.2))) =
          ENNReal.finite NNReal.one
        rw [← NNReal.ofRat_mul, ← NNReal.ofRat_one]
        congr 1
        exact NNReal.ofRat_congr hInvFalse
      rw [hCancelTrue, hCancelFalse, ENNReal.one_mul, ENNReal.one_mul, ENNReal.add_comm] }

/-- Mix the retained and residual samplers with equal probability, doubling
the weight on either branch. -/
@[macro_inline, trust_claim] def prunedHybridWeighted {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual)
    (retainedSampler : LawAnswer (weightedSamplerAt encode result) retained)
    (residualSampler : LawAnswer (weightedSamplerAt encode result) residual) :
    LawAnswer (weightedSamplerAt encode result) source :=
  prunedHybridWeightedWith split halfProb twoFactor twoFactor (by decide +kernel) (by decide +kernel)
    retainedSampler residualSampler

/-- Apply the mixture rule to a `WeightedSampler` request with encoded
parameters. -/
@[macro_inline, trust_claim] def prunedEncodedHybridWeighted {α : Type}
    {sourceSpace : Measure.Space α} {context : Ctx} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit (Exact.Encoded.lawEncoding encoding.measurable) source retained residual)
    (retainedSampler : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env retained
      encoding)
    (residualSampler : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env residual
      encoding) :
    Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env source encoding :=
  prunedHybridWeighted split retainedSampler residualSampler

/-- The mixture of the two samplers satisfies `WeightedSampleLaw` at each
input. -/
@[trust_claim] theorem prunedHybridWeighted_sampleLaw {α : Type}
    {sourceSpace : Measure.Space α} {context : Ctx} {env : FirstOrderContext context}
    {encoding : Exact.Encoded.Encoding sourceSpace env}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    (resultType : Syntax.FirstOrder result)
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit (Exact.Encoded.lawEncoding encoding.measurable) source retained residual)
    (retainedSampler : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env retained
      encoding)
    (residualSampler : Weighted.Answer.Encoded.WeightedSamplerAnswer sourceSpace env residual
      encoding) :
    Exact.Plan.WeightedSampleLaw
      (Exact.Plan.familyView sourceSpace env resultType encoding.encode encoding.measurable
        (Weighted.Law.ofLaw (o := resultType)
          (prunedEncodedHybridWeighted split retainedSampler residualSampler)).target)
      (Weighted.Law.ofLaw (o := resultType)
        (prunedEncodedHybridWeighted split retainedSampler residualSampler)).witness :=
  (Weighted.Law.ofLaw (o := resultType)
    (prunedEncodedHybridWeighted split retainedSampler residualSampler)).satisfaction

/-- Mix the retained sampler with a backoff sampler whose weights we scale by
the mass assigned to the backoff measure. -/
def scaleWeightByScalarCode {context : Ctx} {result : Ty}
    (factor : Scalar context)
    (sampler : Code context .prob (.product result (.real .nonneg))) :
    Code context .prob (.product result (.real .nonneg)) :=
  ch% do
    let sample ← sampler
    return (sample.1, factor.value * sample.2)

theorem scaleWeightByScalarCode_safe {context : Ctx} {result : Ty}
    (factor : Scalar context)
    {sampler : Code context .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Set.univ) :
    Safe (scaleWeightByScalarCode factor sampler) Set.univ :=
  Safe.bind samplerSafe
    (Safe.ret (Safe.pair (Safe.projectFirst (Safe.var .head))
      (Safe.binary _ (Safe.rename _ _ factor.safe) (Safe.projectSecond (Safe.var .head)))))

theorem scaleWeightByScalarCode_weighted {context : Ctx} {result : Ty}
    (factor : Scalar context)
    {sampler : Code context .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Set.univ) (input : (environment context).Carrier) :
    SFinite.bind
        (Laws.embed .prob (space (.product result (.real .nonneg)))
          (meaning (scaleWeightByScalarCode factor sampler)
            (scaleWeightByScalarCode_safe factor samplerSafe) input))
        (SFinite.weightedLane (space result)) =
      SFinite.scale (space result)
        (ENNReal.finite (factor.eval input),
          SFinite.bind
            (Laws.embed .prob (space (.product result (.real .nonneg)))
              (meaning sampler samplerSafe input))
            (SFinite.weightedLane (space result))) := by
  let retVal : Val (.product result (.real .nonneg) :: context) (.product result (.real .nonneg)) :=
    .pair (.projectFirst (.var .head))
      (.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
        (factor.value.weaken (.product result (.real .nonneg)))
        (.projectSecond (.var .head)))
  let retValSafe : Safe retVal Set.univ :=
    Safe.pair (Safe.projectFirst (Safe.var .head))
      (Safe.binary _ (Safe.rename _ _ factor.safe) (Safe.projectSecond (Safe.var .head)))
  have hB := bind_embed_everywhere sampler (.ret retVal)
    (scaleWeightByScalarCode_safe factor samplerSafe) samplerSafe (Safe.ret retValSafe) input
  change SFinite.bind
      (Laws.embed (Grade.prob.join .prob) (space (.product result (.real .nonneg)))
        (meaning (.bind sampler (.ret retVal))
          (scaleWeightByScalarCode_safe factor samplerSafe) input))
      (SFinite.weightedLane (space result)) = _
  rw [hB, SFinite.bind_assoc]
  apply SFinite.Law.ext
  apply (Measure.eq_iff_lintegral _ _).mpr
  intro f hf
  have hLaneMeas : ENNRealMeasurable (space (.product result (.real .nonneg))).toMeasurable
      (fun lane => lintegral ((SFinite.toKernel (SFinite.weightedLane (space result))).toFun lane) f) :=
    Kernel.lintegral_measurable (SFinite.toKernel (SFinite.weightedLane (space result))) hf
  rw [SFinite.bind_val, Measure.lintegral_bind _ _ hf, SFinite.scale_val,
    Measure.lintegral_smul_measure, SFinite.bind_val, Measure.lintegral_bind _ _ hf,
    ← Measure.lintegral_smul _ _ hLaneMeas]
  apply Measure.lintegral_congr
  intro lane
  have hStep : SFinite.bind (Laws.embed .prob _ (meaning (.ret retVal) (Safe.ret retValSafe) (lane, input)))
      (SFinite.weightedLane (space result)) =
    SFinite.scale (space result)
      (ENNReal.finite (factor.eval input), SFinite.weightedLane (space result) lane) := by
    rw [Safe.Rules.ret_everywhere_of _ _ retValSafe, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_bind]
    have hVal : meaning retVal retValSafe (lane, input) =
        (lane.1, NNReal.mul (factor.eval input) lane.2) := by
      dsimp only [retVal, Phrase.weaken]
      rw [Safe.Rules.pair_apply _ _ _ (Safe.projectFirst (Safe.var .head))
          (Safe.binary _ (Safe.rename _ _ factor.safe) (Safe.projectSecond (Safe.var .head))),
        Safe.Rules.projectFirst_apply _ _ (Safe.var .head),
        Safe.Values.binary_apply _ _ _ _ (Safe.rename _ _ factor.safe)
          (Safe.projectSecond (Safe.var .head)),
        rename_at factor.value factor.safe (Renaming.weaken _) (Safe.rename _ _ factor.safe)
          (lane, input) input (fun _ => rfl),
        Safe.Rules.projectSecond_apply _ _ (Safe.var .head),
        Safe.Values.var_apply]
      rfl
    rw [hVal, Ch.Meaning.Square.weightedLane_point, Ch.Meaning.Square.weightedLane_point,
      Ch.Meaning.Square.weightedPoint_scale, Ch.Meaning.Square.weightedPoint_scale,
      SFinite.scale_scale]
    rfl
  change lintegral (SFinite.bind (Laws.embed .prob _ (meaning (.ret retVal) (Safe.ret retValSafe) (lane, input)))
      (SFinite.weightedLane (space result))).val f = _
  rw [hStep, SFinite.scale_val, Measure.lintegral_smul_measure]
  rfl

/-- Multiply the backoff sampler's weights by `backoffMass` and apply
`prunedHybridWeighted` to this sampler and the retained sampler. -/
@[macro_inline, trust_claim] def prunedBackoffWeighted {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade backoffGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    {backoff : Code context backoffGrade result}
    (split : LawSplit encode source retained residual)
    (retainedSampler : LawAnswer (weightedSamplerAt encode result) retained)
    (backoffMass : Scalar context)
    (backoffSampler : LawAnswer (weightedSamplerAt encode result) backoff)
    (backoffSafe : Safe backoff Set.univ)
    (residualEqBackoff : ∀ x,
      Laws.embed residualGrade (space result) (meaning residual split.residualSafe (encode x)) =
        SFinite.scale (space result)
          (ENNReal.finite (backoffMass.eval (encode x)),
            Laws.embed backoffGrade (space result) (meaning backoff backoffSafe (encode x)))) :
    LawAnswer (weightedSamplerAt encode result) source :=
  let backCode : Code context .prob (.product result (.real .nonneg)) := backoffSampler.exhibit
  let residualSampler : LawAnswer (weightedSamplerAt encode result) residual :=
    ⟨scaleWeightByScalarCode backoffMass backCode, by
      obtain ⟨_, _, ⟨bSafe, rfl⟩, bSat, ⟨bSampSafe, rfl⟩⟩ := backoffSampler.holds
      refine ⟨_, _, lawDenotation residual split.residualSafe, fun x => ?_,
        ⟨scaleWeightByScalarCode_safe backoffMass bSampSafe, rfl⟩⟩
      change SFinite.bind
          (Laws.embed .prob (space (.product result (.real .nonneg)))
            (meaning (scaleWeightByScalarCode backoffMass backCode)
              (scaleWeightByScalarCode_safe backoffMass bSampSafe) (encode x)))
          (SFinite.weightedLane (space result)) =
        Laws.embed residualGrade (space result) (meaning residual split.residualSafe (encode x))
      have hSat : SFinite.bind
          (Laws.embed .prob (space (.product result (.real .nonneg)))
            (meaning backCode bSampSafe (encode x)))
          (SFinite.weightedLane (space result)) =
        Laws.embed backoffGrade (space result) (meaning backoff bSafe (encode x)) := bSat x
      rw [scaleWeightByScalarCode_weighted backoffMass bSampSafe (encode x), hSat,
        residualEqBackoff x]⟩
  prunedHybridWeighted split retainedSampler residualSampler

/-- Add the exact retained mass to a random estimate of the remaining mass. -/
def hybridMassEstimateCode {context : Ctx} (retainedMass : Scalar context)
    (residualEst : Code context .prob (.real .nonneg)) :
    Code context .prob (.real .nonneg) :=
  ch% do
    let residual ← residualEst
    return retainedMass.value + residual

theorem hybridMassEstimateCode_safe {context : Ctx} (retainedMass : Scalar context)
    {residualEst : Code context .prob (.real .nonneg)} (resSafe : Safe residualEst Set.univ) :
    Safe (hybridMassEstimateCode retainedMass residualEst) Set.univ :=
  Safe.bind resSafe
    (Safe.ret (Safe.binary _ (Safe.rename _ _ retainedMass.safe) (Safe.var .head)))

private theorem ennreal_finite_measurable :
    ENNRealMeasurable (space (.real .nonneg)).toMeasurable ENNReal.finite :=
  SFinite.weight_measurable SFinite.finiteWeight

/-- An unbiased estimate of the residual mass plus the exact retained mass
gives an unbiased estimate of the total. Only the residual estimate
contributes to the variance. -/
@[macro_inline, trust_claim] def prunedHybridMassEstimate {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual)
    (retainedMass : IntegralAnswer encode retained (fun _ => ENNReal.one))
    (residualEst : Weighted.LawEstimate.MassEstimateAnswer encode residual) :
    Weighted.LawEstimate.MassEstimateAnswer encode source :=
  let retS : Scalar context := retainedMass.exhibit
  let resEstCode : Code context .prob (.real .nonneg) := residualEst.exhibit
  let estCode := hybridMassEstimateCode retS resEstCode
  { exhibit := estCode
    holds := by
      obtain ⟨_, _, ⟨resSrcSafe, rfl⟩, sat, ⟨resEstSafe, rfl⟩⟩ := residualEst.holds
      have hSafe := hybridMassEstimateCode_safe retS resEstSafe
      have hResEst : Weighted.Estimation.Mass.EstimatesMass
          (Hom.comp (Hom.comp (Laws.embed residualGrade (space result))
            (meaning residual resSrcSafe)) encode)
          (Hom.comp (meaning resEstCode resEstSafe) encode) :=
        (Weighted.LawEstimate.massEstimate_sat (Weighted.LawEstimate.probabilityFamily encode) _ _).mp sat
      refine ⟨_, _, lawDenotation source split.sourceSafe,
        (Weighted.LawEstimate.massEstimate_sat (Weighted.LawEstimate.probabilityFamily encode) _ _).mpr ?_,
        ⟨hSafe, rfl⟩⟩
      intro x
      let input := encode x
      let addVal : Val (.real .nonneg :: context) (.real .nonneg) :=
        .binary (.add (d := .nonneg) (e := .nonneg) rfl)
          (retS.value.weaken (.real .nonneg)) (.var .head)
      let addValSafe : Safe addVal Set.univ :=
        Safe.binary _ (Safe.rename retS.value (Renaming.weaken (.real .nonneg)) retS.safe) (Safe.var .head)
      change Measure.lintegral (meaning estCode hSafe input).val.val ENNReal.finite =
        SFinite.mass (space result)
          (Laws.embed sourceGrade (space result) (meaning source split.sourceSafe input))
      have hBind := bind_embed_everywhere resEstCode (.ret addVal) hSafe resEstSafe
        (Safe.ret addValSafe) input
      have hLhs : Measure.lintegral (meaning estCode hSafe input).val.val ENNReal.finite =
          Measure.lintegral
            (SFinite.bind (SFinite.ofProbability (meaning resEstCode resEstSafe input))
              (Hom.comp (Laws.embed .prob (space (.real .nonneg)))
                (Hom.comp (meaning (.ret addVal) (Safe.ret addValSafe))
                  (QuasiBorel.Space.pair (Hom.identity (space (.real .nonneg)))
                    (Hom.constant _ _ input))))).val
            ENNReal.finite :=
        congrArg (fun law => Measure.lintegral law.val ENNReal.finite) hBind
      rw [hLhs, SFinite.bind_val,
        Measure.lintegral_bind _ _ ennreal_finite_measurable]
      have hPoint : ∀ w : NNReal,
          Measure.lintegral
            (Laws.embed .prob (space (.real .nonneg))
              (meaning (.ret addVal) (Safe.ret addValSafe) (w, input))).val
            ENNReal.finite =
            ENNReal.add (ENNReal.finite (retS.eval input)) (ENNReal.finite w) := by
        intro w
        rw [Safe.Rules.ret_everywhere_of _ _ addValSafe, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_val,
          Measure.lintegral_dirac _ _ ennreal_finite_measurable]
        have hAdd : meaning addVal addValSafe (w, input) =
            NNReal.add (retS.eval input) w := by
          rw [Safe.Values.binary_apply _ _ _ addValSafe
              (Safe.rename retS.value (Renaming.weaken (.real .nonneg)) retS.safe)
              (Safe.var .head)]
          dsimp only [Phrase.weaken]
          rw [rename_at retS.value retS.safe (Renaming.weaken (.real .nonneg))
              (Safe.rename retS.value (Renaming.weaken (.real .nonneg)) retS.safe)
              (w, input) input (fun _ => rfl),
            Safe.Values.var_apply]
          rfl
        rw [hAdd]
        rfl
      refine (Measure.lintegral_congr _ hPoint).trans ?_
      refine (Measure.lintegral_add _ (ENNRealMeasurable.constant _ _)
        ennreal_finite_measurable).trans ?_
      rw [Measure.lintegral_const,
        (SFinite.ofProbability_probability (meaning resEstCode resEstSafe input)).univ_eq_one,
        ENNReal.mul_one,
        retainedMass.mass split.retainedSafe x,
        split.mass_eq x]
      exact congrArg (ENNReal.add _) (hResEst x) }

/-- Convert any properly-weighted sampler `WeightedSamplerAnswer` into an
unbiased mass estimator `MassEstimateAnswer` by projecting its returned weight. -/
def weightProjectionCode {context : Ctx} {result : Ty}
    (sampler : Code context .prob (.product result (.real .nonneg))) :
    Code context .prob (.real .nonneg) :=
  ch% do
    let sample ← sampler
    return sample.2

theorem weightProjectionCode_safe {context : Ctx} {result : Ty}
    {sampler : Code context .prob (.product result (.real .nonneg))}
    (samplerSafe : Safe sampler Set.univ) :
    Safe (weightProjectionCode sampler) Set.univ :=
  Safe.bind samplerSafe (Safe.ret (Safe.projectSecond (Safe.var .head)))

/-- Projecting the weight from a properly-weighted sampler yields an unbiased
`MassEstimateAnswer`. -/
@[macro_inline, trust_claim] def massEstimateOfWeighted {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)} {grade : Grade} {result : Ty}
    {source : Code context grade result}
    (weighted : LawAnswer (weightedSamplerAt encode result) source) :
    Weighted.LawEstimate.MassEstimateAnswer encode source :=
  let wCode : Code context .prob (.product result (.real .nonneg)) := weighted.exhibit
  let projCode := weightProjectionCode wCode
  { exhibit := projCode
    holds := by
      obtain ⟨_, _, ⟨srcSafe, rfl⟩, sat, ⟨sampSafe, rfl⟩⟩ := weighted.holds
      have projSafe := weightProjectionCode_safe sampSafe
      refine ⟨_, _, lawDenotation source srcSafe,
        (Weighted.LawEstimate.massEstimate_sat (Weighted.LawEstimate.probabilityFamily encode) _ _).mpr ?_,
        ⟨projSafe, rfl⟩⟩
      intro x
      let input := encode x
      have hBind := bind_embed_everywhere wCode (.ret (.projectSecond (.var .head)))
        projSafe sampSafe (Safe.ret (Safe.projectSecond (Safe.var .head))) input
      change Measure.lintegral (meaning projCode projSafe input).val.val ENNReal.finite =
        SFinite.mass (space result) (Laws.embed grade (space result) (meaning source srcSafe input))
      have hLhs : Measure.lintegral (meaning projCode projSafe input).val.val ENNReal.finite =
          Measure.lintegral
            (SFinite.bind (SFinite.ofProbability (meaning wCode sampSafe input))
              (Hom.comp (Laws.embed .prob (space (.real .nonneg)))
                (Hom.comp (meaning (.ret (.projectSecond (.var .head)))
                    (Safe.ret (Safe.projectSecond (Safe.var .head))))
                  (QuasiBorel.Space.pair (Hom.identity (space (.product result (.real .nonneg))))
                    (Hom.constant _ _ input))))).val
            ENNReal.finite :=
        congrArg (fun law => Measure.lintegral law.val ENNReal.finite) hBind
      rw [hLhs, SFinite.bind_val,
        Measure.lintegral_bind _ _ ennreal_finite_measurable]
      have hPoint : ∀ lane : (SFinite.Lane (space result)).Carrier,
          Measure.lintegral
            (Laws.embed .prob (space (.real .nonneg))
              (meaning (.ret (.projectSecond (.var .head)))
                (Safe.ret (Safe.projectSecond (Safe.var .head))) (lane, input))).val
            ENNReal.finite = ENNReal.finite lane.2 := by
        intro lane
        rw [Safe.Rules.ret_everywhere_of _ _ (Safe.projectSecond (Safe.var .head)),
          Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_val,
          Measure.lintegral_dirac _ _ ennreal_finite_measurable,
          Safe.Rules.projectSecond_apply _ _ (Safe.var .head), Safe.Values.var_apply]
        rfl
      refine (Measure.lintegral_congr _ hPoint).trans ?_
      have hSat : SFinite.bind
          (Laws.embed .prob (space (.product result (.real .nonneg)))
            (meaning wCode sampSafe input))
          (SFinite.weightedLane (space result)) =
        Laws.embed grade (space result) (meaning source srcSafe input) := sat x
      rw [← hSat, SFinite.mass_bind]
      apply Measure.lintegral_congr
      intro lane
      rw [Ch.Meaning.Square.weightedLane_point, Ch.Meaning.Square.weightedPoint_scale,
        SFinite.mass_scale, SFinite.mass_pure, ENNReal.mul_one] }

/-- A properly weighted residual sampler supplies an unbiased estimate of the
residual mass. Given a draw `(x, w)`, return the retained mass plus `w`. -/
@[macro_inline, trust_claim] def prunedHybridMassEstimateOfWeighted {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (split : LawSplit encode source retained residual)
    (retainedMass : IntegralAnswer encode retained (fun _ => ENNReal.one))
    (residualSampler : LawAnswer (weightedSamplerAt encode result) residual) :
    Weighted.LawEstimate.MassEstimateAnswer encode source :=
  prunedHybridMassEstimate split retainedMass (massEstimateOfWeighted residualSampler)

/-- Substitute a value for the sole variable of a singleton context `[a]`. -/
def singleCtxSubst {context : Ctx} {a : Ty} (val : Val context a) : Substitution [a] context :=
  (Assignment.cons val .nil).substitution

/-- Estimate the full integral by adding `w * obs x` to the exact retained
integral, using a draw `(x, w)` from the residual sampler. -/
def hybridObservableEstimateCode {context : Ctx} {result : Ty}
    (retainedIntegral : Scalar context)
    (observable : Val [result] (.real .nonneg))
    (residualSampler : Code context .prob (.product result (.real .nonneg))) :
    Code context .prob (.real .nonneg) :=
  ch% do
    let sample ← residualSampler
    return retainedIntegral.value + sample.2 * observable sample.1

theorem hybridObservableEstimateCode_safe {context : Ctx} {result : Ty}
    (retainedIntegral : Scalar context)
    (observable : Val [result] (.real .nonneg)) (obsPure : Pure observable)
    {residualSampler : Code context .prob (.product result (.real .nonneg))}
    (resSafe : Safe residualSampler Set.univ) :
    Safe (hybridObservableEstimateCode retainedIntegral observable residualSampler) Set.univ :=
  Safe.bind resSafe
    (Safe.ret (Safe.binary _
      (Safe.rename retainedIntegral.value (Renaming.weaken (.product result (.real .nonneg)))
        retainedIntegral.safe)
      (Safe.binary _ (Safe.projectSecond (Safe.var .head))
        (Safe.subst observable (singleCtxSubst (.projectFirst (.var .head)))
          (fun v => by
            cases v with
            | head => exact Safe.projectFirst (Safe.var .head)
            | tail w => nomatch w)
          (Safe.of_pure obsPure Set.univ)))))

/-- When the residual sampler is properly weighted, adding `w * obs x` to the
exact retained integral gives an unbiased estimate of the observable's
integral against the full measure. -/
@[trust_claim] theorem prunedHybridObservableEstimate_unbiased {X : QSpace} {context : Ctx}
    {encode : Hom X (environment context)}
    {sourceGrade retainedGrade residualGrade : Grade} {result : Ty}
    {source : Code context sourceGrade result}
    {retained : Code context retainedGrade result}
    {residual : Code context residualGrade result}
    (observable : Val [result] (.real .nonneg)) (obsPure : Pure observable)
    (split : LawSplit encode source retained residual)
    (retainedInt : IntegralAnswer encode retained (Exact.Encoded.Observable.lawIntegrand observable obsPure))
    (residualSampler : LawAnswer (weightedSamplerAt encode result) residual)
    (resSampSafe : Safe residualSampler.exhibit Set.univ) :
    Probability.Inference.UnbiasedEstimate
      (fun x =>
        Measure.lintegral
          (Laws.embed sourceGrade (space result) (meaning source split.sourceSafe (encode x))).val
          (Exact.Encoded.Observable.lawIntegrand observable obsPure))
      (Weighted.LawEstimate.estimateKernel
        (Hom.comp
          (meaning (hybridObservableEstimateCode retainedInt.exhibit observable residualSampler.exhibit)
            (hybridObservableEstimateCode_safe retainedInt.exhibit observable obsPure resSampSafe))
          encode)) := by
  let retS : Scalar context := retainedInt.exhibit
  let resCode : Code context .prob (.product result (.real .nonneg)) := residualSampler.exhibit
  let estCode := hybridObservableEstimateCode retS observable resCode
  let estSafe := hybridObservableEstimateCode_safe retS observable obsPure resSampSafe
  refine ⟨Weighted.LawEstimate.estimateKernel_probability _, fun x => ?_⟩
  let input := encode x
  have hKernelMean :
      Measure.lintegral (Weighted.LawEstimate.estimateKernel (Hom.comp (meaning estCode estSafe) encode) x)
          ENNReal.finite =
        Measure.lintegral (meaning estCode estSafe input).val.val ENNReal.finite := by
    change Measure.lintegral
        ((meaning estCode estSafe input).val.val.map
          (fun v => Ch.Meaning.Space.Comparison.toAtomic (.real .nonneg) v)
          (Ch.Meaning.FirstOrder.Values.toAtomic_measurable (.real .nonneg)))
        ENNReal.finite = _
    exact Measure.lintegral_map _ _ _
      (Probability.Inference.finite_weight_measurable
        (MeasurableMap.identity Measure.Real.nonnegativeBorel))
  rw [hKernelMean]
  let obsSub : Val (.product result (.real .nonneg) :: context) (.real .nonneg) :=
    observable.subst (singleCtxSubst (.projectFirst (.var .head)))
  let obsSubSafe : Safe obsSub Set.univ :=
    Safe.subst observable (singleCtxSubst (.projectFirst (.var .head)))
      (fun v => by
        cases v with
        | head => exact Safe.projectFirst (Safe.var .head)
        | tail w => nomatch w)
      (Safe.of_pure obsPure Set.univ)
  let expr : Val (.product result (.real .nonneg) :: context) (.real .nonneg) :=
    .binary (.add (d := .nonneg) (e := .nonneg) rfl)
      (retS.value.weaken (.product result (.real .nonneg)))
      (.binary (.mul (d := .nonneg) (e := .nonneg) rfl)
        (.projectSecond (.var .head)) obsSub)
  let exprSafe : Safe expr Set.univ :=
    Safe.binary _ (Safe.rename retS.value (Renaming.weaken (.product result (.real .nonneg))) retS.safe)
      (Safe.binary _ (Safe.projectSecond (Safe.var .head)) obsSubSafe)
  have hBind := bind_embed_everywhere resCode (.ret expr) estSafe resSampSafe
    (Safe.ret exprSafe) input
  have hLhs : Measure.lintegral (meaning estCode estSafe input).val.val ENNReal.finite =
      Measure.lintegral
        (SFinite.bind (SFinite.ofProbability (meaning resCode resSampSafe input))
          (Hom.comp (Laws.embed .prob (space (.real .nonneg)))
            (Hom.comp (meaning (.ret expr) (Safe.ret exprSafe))
              (QuasiBorel.Space.pair (Hom.identity (space (.product result (.real .nonneg))))
                (Hom.constant _ _ input))))).val
        ENNReal.finite :=
    congrArg (fun law => Measure.lintegral law.val ENNReal.finite) hBind
  rw [hLhs, SFinite.bind_val,
    Measure.lintegral_bind _ _ ennreal_finite_measurable]
  have hObsEq : ∀ lane : (SFinite.Lane (space result)).Carrier,
      meaning obsSub obsSubSafe (lane, input) =
        (⟨observable, obsPure⟩ : Scalar [result]).eval (lane.1, ()) := by
    intro lane
    exact subst_at observable (Safe.of_pure obsPure Set.univ)
      (singleCtxSubst (.projectFirst (.var .head)))
      (fun v => by
        cases v with
        | head => exact Safe.projectFirst (Safe.var .head)
        | tail w => nomatch w)
      obsSubSafe (lane, input) (lane.1, ())
      (fun v => by
        cases v with
        | head =>
            change meaning
                (Phrase.projectFirst
                  (Phrase.var (context := .product result (.real .nonneg) :: context) .head))
                (Safe.projectFirst (Safe.var .head)) (lane, input) = _
            rw [Safe.Rules.projectFirst_apply _ _ (Safe.var .head), Safe.Values.var_apply]
            rfl
        | tail w => nomatch w)
  have hPoint : ∀ lane : (SFinite.Lane (space result)).Carrier,
      Measure.lintegral
        (Laws.embed .prob (space (.real .nonneg))
          (meaning (.ret expr) (Safe.ret exprSafe) (lane, input))).val
        ENNReal.finite =
        ENNReal.add (ENNReal.finite (retS.eval input))
          (ENNReal.mul (ENNReal.finite lane.2)
            (Exact.Encoded.Observable.lawIntegrand observable obsPure lane.1)) := by
    intro lane
    rw [Safe.Rules.ret_everywhere_of _ _ exprSafe, Ch.Meaning.Space.Laws.embed_unit, SFinite.pure_val,
      Measure.lintegral_dirac _ _ ennreal_finite_measurable]
    have hExpr : meaning expr exprSafe (lane, input) =
        NNReal.add (retS.eval input)
          (NNReal.mul lane.2 ((⟨observable, obsPure⟩ : Scalar [result]).eval (lane.1, ()))) := by
      rw [Safe.Values.binary_apply _ _ _ exprSafe
          (Safe.rename retS.value (Renaming.weaken (.product result (.real .nonneg))) retS.safe)
          (Safe.binary _ (Safe.projectSecond (Safe.var .head)) obsSubSafe)]
      dsimp only [Phrase.weaken]
      rw [rename_at retS.value retS.safe (Renaming.weaken (.product result (.real .nonneg)))
          (Safe.rename retS.value (Renaming.weaken (.product result (.real .nonneg))) retS.safe)
          (lane, input) input (fun _ => rfl),
        Safe.Values.binary_apply _ _ _ _ (Safe.projectSecond (Safe.var .head)) obsSubSafe,
        Safe.Rules.projectSecond_apply _ _ (Safe.var .head), Safe.Values.var_apply, hObsEq lane]
      rfl
    rw [hExpr]
    rfl
  let hObsHom : Hom (space result) SFinite.weightSpace :=
    Hom.comp SFinite.finiteWeight
      (Hom.comp (⟨observable, obsPure⟩ : Scalar [result]).eval
        (QuasiBorel.Space.pair (Hom.identity (space result)) (Hom.constant _ _ ())))
  have hObsMeas : ENNRealMeasurable (space result).toMeasurable
      (Exact.Encoded.Observable.lawIntegrand observable obsPure) :=
    SFinite.weight_measurable hObsHom
  have hProdMeas : ENNRealMeasurable (space (.product result (.real .nonneg))).toMeasurable
      (fun lane => ENNReal.mul (ENNReal.finite lane.2)
        (Exact.Encoded.Observable.lawIntegrand observable obsPure lane.1)) :=
    SFinite.weight_measurable (SFinite.laneTest hObsHom)
  refine (Measure.lintegral_congr _ hPoint).trans ?_
  refine (Measure.lintegral_add _ (ENNRealMeasurable.constant _ _) hProdMeas).trans ?_
  rw [Measure.lintegral_const,
    (SFinite.ofProbability_probability (meaning resCode resSampSafe input)).univ_eq_one,
    ENNReal.mul_one,
    retainedInt.integral split.retainedSafe x,
    split.lintegral_eq x (Exact.Encoded.Observable.lawIntegrand observable obsPure)]
  apply congrArg (ENNReal.add _)
  obtain ⟨_, _, ⟨_, rfl⟩, resSat, ⟨resSampSafe', rfl⟩⟩ := residualSampler.holds
  have hSat := congrArg (fun law => Measure.lintegral law.val
      (Exact.Encoded.Observable.lawIntegrand observable obsPure)) (resSat x)
  rw [SFinite.bind_val, Measure.lintegral_bind _ _ hObsMeas] at hSat
  refine Eq.trans ?_ hSat
  apply Measure.lintegral_congr
  intro lane
  exact (SFinite.lintegral_weightedLane hObsHom lane).symm

end ModeC_ProperlyWeightedHybrid

end RePPL.Inference.Circuits.Pruning

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
