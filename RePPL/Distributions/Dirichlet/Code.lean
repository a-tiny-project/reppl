module

public import RePPL.Api
public import RePPL.Distributions.Gamma.Code
public import RePPL.Ch.Surface.Notation
public import Probability.Analysis.Dirichlet.Beta
meta import Trust.Claim
-- import-all: generated imports, see RePPL/Meta/CoreSpecialization.lean
import all Init.Data.Dyadic.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Init.Data.Dyadic.Basic
import all Lean.Meta.Basic
public meta import RePPL.Meta.CoreSpecialization.Runtime.Lean.Meta.Basic
meta import RePPL.Meta.CoreSpecialization
-- import-all: end

@[expose] public section

/-! # The Dirichlet sampler and its law

`code dimension concentration` draws from the Dirichlet law at a positive
concentration on `dimension + 1` lanes. A `vmap` draws one Gamma variate per
lane, at the lane's concentration and rate one (`draw`), and the code returns
each draw over the draws' total (`normalized`).

λCh reduces tensors only over the reals and the nonnegative reals, so the total
is unrolled as a chain of positive additions, one per lane (`total`). It is
bound once, by an applied abstraction, so each lane divides by the same total.

The sampler reads only Gamma's uniform draws, retries without a budget inside
each Gamma draw, and never reports exhaustion.

The law is Probability's Dirichlet law on the lanes' concentrations, carried to the
positive tensors by reading each coordinate as a positive real (`kernel`). The
Dirichlet law gives every coordinate a positive value, so the reading never
takes its fallback.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Dirichlet.Code

open RePPL.Ch RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type RePPL.Ch.Meaning.Space.Comparison RePPL.Ch.Meaning.Space.Monad RePPL.Ch.Meaning.Space.Types
open Probability Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction.Dedekind

variable {dimension : Nat}

/-- Positive tensors on `dimension + 1` lanes. -/
abbrev Weights (dimension : Nat) : Ty := .tensor [dimension + 1] (.real .positive)

/-- A lane of `[dimension + 1]` as a value. -/
abbrev lane {context : Ctx} (index : Fin (dimension + 1)) : Val context (.index [dimension + 1]) :=
  ch% index

/-- One lane's draw: Gamma at the lane's concentration and rate one. -/
ch def draw over context (shape : ℝ>0) ⊢ Prob ℝ>0 := Gamma.Code.gamma shape 1

/-- The draws' total over the trailing `count + 1` lanes ending at `dimension`. -/
def total {context : Ctx} (draws : Val context (Weights dimension)) :
    (count : Nat) → count ≤ dimension → Val context (.real .positive)
  | 0, _ => ch% draws[lane ⟨dimension, Nat.lt_succ_self dimension⟩]
  | count + 1, bound =>
      ch% draws[lane ⟨dimension - (count + 1), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩] +
        total draws count (Nat.le_of_succ_le bound)

/-- Each draw over the draws' total, which is bound once. -/
def normalized {context : Ctx} : Val (Weights dimension :: context) (Weights dimension) :=
  ch% draws ⊢ (fun (sum : ℝ>0) => tabulate fun (index : Fin [dimension + 1]) => draws[index] / sum)
    (total draws dimension (Nat.le_refl dimension))

/-- Draws a random vector of positive category probabilities summing to `1` over
`dimension + 1` categories, using positive `concentration` pseudo-counts to set
both the expected proportions and how tightly samples cluster around them.

Implemented as one rate-1 Gamma draw per lane (`Gamma.Code.gamma`), each divided
by their total. The lane count `dimension` is a static Lean parameter, while
`concentration` is a `λCh` tensor value of positive reals (`Weights dimension`).

**Obligations.** Every concentration entry must have positive real type `ℝ>0`,
guaranteeing strictly positive total mass and probability grade with no extra
side conditions.

**Surface spelling.** `RePPL.Distributions.Dirichlet.Code.code dimension concentration`. -/
@[api distributions]
def code {context : Ctx} (dimension : Nat) (concentration : Val context (Weights dimension)) :
    Code context .prob (Weights dimension) :=
  ch% do
    let draws ← vmap concentration fun shape => draw
    return normalized

/-! ### The law -/

/-- A positive tensor's lanes as reals. -/
def lanes (point : Shape.Index [dimension + 1] → Carrier.Base.base.Refined .positive) :
    Fin (dimension + 1) → Carrier :=
  fun index => (point (index, ())).val

theorem lanes_measurable :
    MeasurableMap (Syntax.FirstOrder.tensor [dimension + 1] (.real .positive)).space
      (Space.pi (fun _ : Fin (dimension + 1) => borel)) (lanes (dimension := dimension)) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp (Carrier.Scalar.real_inclusion_measurable .positive)
      (Space.coordinate_measurable
        (fun _ : Shape.Index [dimension + 1] => (Syntax.FirstOrder.real .positive).space)
        (index, ()))

/-- A real read as a positive real, with fallback one where it is not
positive. -/
noncomputable def clamp (value : Carrier) : Carrier.Base.base.Refined .positive := by
  classical
  exact ⟨if lt zero value then value else one, by
    change lt zero (if lt zero value then value else one)
    by_cases positive : lt zero value
    · simp [positive]
    · simp [positive, one_positive]⟩

theorem clamp_measurable : MeasurableMap borel (Syntax.FirstOrder.real .positive).space clamp := by
  classical
  exact Carrier.Space.subtype_measurable
    (measurable_piecewise (measurable_ioi zero) (MeasurableMap.identity borel)
      (MeasurableMap.constant borel borel one))

/-- A positive real reads back as itself. -/
theorem clamp_of_positive {value : Carrier} (positive : lt zero value) :
    clamp value = ⟨value, positive⟩ := by
  classical
  apply Subtype.ext
  show (if lt zero value then value else one) = value
  simp [positive]

/-- A point of the lanes as a positive tensor, coordinate by coordinate. -/
noncomputable def tensorOf (point : Fin (dimension + 1) → Carrier) :
    Shape.Index [dimension + 1] → Carrier.Base.base.Refined .positive :=
  fun index => clamp (point index.1)

theorem tensorOf_measurable :
    MeasurableMap (Space.pi (fun _ : Fin (dimension + 1) => borel))
      (Syntax.FirstOrder.tensor [dimension + 1] (.real .positive)).space
      (tensorOf (dimension := dimension)) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp clamp_measurable
      (Space.coordinate_measurable (fun _ : Fin (dimension + 1) => borel) index.1)

/-- The concentration's own context. -/
theorem weightsEnvironment (dimension : Nat) :
    Carrier.Space.FirstOrderContext [Weights dimension] :=
  ⟨.tensor [dimension + 1] (.real .positive), True.intro⟩

/-- Reading the concentration's lanes from its context is measurable. -/
theorem concentration_measurable (dimension : Nat) :
    MeasurableMap (weightsEnvironment dimension).space
      (Space.pi (fun _ : Fin (dimension + 1) => borel))
      (fun input : Env Carrier.Base.base [Weights dimension] => lanes input.1) :=
  MeasurableMap.comp lanes_measurable (Space.first_measurable _ _)

/-- The Dirichlet law at each concentration, on the positive tensors. -/
@[trust_claim] noncomputable def kernel (dimension : Nat) :
    Kernel (weightsEnvironment dimension).space
      (Syntax.FirstOrder.tensor [dimension + 1] (.real .positive)).space :=
  ((Analysis.Dirichlet.kernel dimension).precomp _ (concentration_measurable dimension)).map
    tensorOf tensorOf_measurable

@[trust_claim] theorem kernel_apply
    (concentration : Shape.Index [dimension + 1] → Carrier.Base.base.Refined .positive) :
    kernel dimension (concentration, ()) =
      (Analysis.Dirichlet.law (lanes concentration)).map tensorOf tensorOf_measurable :=
  rfl

/-- Every Dirichlet law on the positive tensors is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (dimension : Nat)
    (input : Env Carrier.Base.base [Weights dimension]) :
    Measure.IsProbability (kernel dimension input) := by
  obtain ⟨concentration, ⟨⟩⟩ := input
  rw [kernel_apply]
  exact (Analysis.Dirichlet.law_isProbability _).map _ _

/-- The Dirichlet law at a concentration, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value (dimension : Nat) :
    QuasiBorel.Hom (environment [Weights dimension]) (laws .prob (space (Weights dimension))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map
      (ofAtomic (Syntax.FirstOrder.tensor [dimension + 1] (.real .positive))))
    (QuasiBorel.Hom.comp
      (QuasiBorel.Probability.StandardBorel.ofGiryHom (Syntax.FirstOrder.standardBorel
        (Syntax.FirstOrder.tensor [dimension + 1] (.real .positive))))
      (QuasiBorel.Hom.comp
        (Carrier.Law.Giry.giryKernelValue (kernel dimension) (kernel_isProbability dimension))
        (Meaning.FirstOrder.Values.toAtomicEnvironmentHom (weightsEnvironment dimension))))

end RePPL.Distributions.Dirichlet.Code

-- import-all: generated check, see RePPL/Meta/CoreSpecialization.lean
#core_private_check
