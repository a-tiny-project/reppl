import RePPL.Distributions.Gamma.Realizer
import Problib.Analysis.Dirichlet.Beta
import Trust.Claim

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

The law is Problib's Dirichlet law on the lanes' concentrations, carried to the
positive tensors by reading each coordinate as a positive real (`kernel`). The
Dirichlet law gives every coordinate a positive value, so the reading never
takes its fallback.
-/

set_option autoImplicit false

namespace RePPL.Distributions.Dirichlet

open RePPL.Ch RePPL.Ch.HigherOrder
open Problib Problib.Measure Problib.Measure.Real Problib.Real
open Problib.Real.Construction.Dedekind

variable {dimension : Nat}

/-- Positive tensors on `dimension + 1` lanes. -/
abbrev Weights (dimension : Nat) : Ty := .tensor [dimension + 1] .positive

/-- A lane of `[dimension + 1]` as a value. -/
abbrev lane {context : Ctx} (index : Fin (dimension + 1)) : Val context (.index [dimension + 1]) :=
  .literal (.index [dimension + 1]) (index, ())

/-- One lane's draw: Gamma at the lane's concentration and rate one. -/
def draw {context : Ctx} : Code (.positive :: context) .prob .positive :=
  Gamma.gamma.subst (Gamma.callSubstitution (.var .head) (.positive (Surface.positiveRat 1 (by decide))))

/-- The draws' total over the lanes `pick 0, …, pick count`, summed right to left. -/
def total {context : Ctx} (draws : Val context (Weights dimension)) :
    (count : Nat) → (Fin (count + 1) → Fin (dimension + 1)) → Val context .positive
  | 0, pick => .tensorIndex draws (lane (pick 0))
  | count + 1, pick => .binary .positiveAdd (.tensorIndex draws (lane (pick 0)))
      (total draws count fun index => pick index.succ)

/-- Each draw over the draws' total, which is bound once. -/
def normalized {context : Ctx} : Val (Weights dimension :: context) (Weights dimension) :=
  .app (argument := .positive)
    (.lam (.tabulate (.binary .positiveDiv
      (.tensorIndex (.var (.tail (.tail .head))) (.var .head)) (.var (.tail .head)))))
    (total (.var .head) dimension id)

/-- The Dirichlet sampler at a concentration: one Gamma draw per lane, each over
their total. -/
def code {context : Ctx} (dimension : Nat) (concentration : Val context (Weights dimension)) :
    Code context .prob (Weights dimension) :=
  .bind (.vmap concentration draw) (.ret normalized)

/-! ### The law -/

/-- A positive tensor's lanes as reals. -/
def lanes (point : Shape.Index [dimension + 1] → Semantics.base.positive) :
    Fin (dimension + 1) → Carrier :=
  fun index => (point (index, ())).val

theorem lanes_measurable :
    MeasurableMap (Semantics.FirstOrder.tensor [dimension + 1] .positive).space
      (Space.pi (fun _ : Fin (dimension + 1) => borel)) (lanes (dimension := dimension)) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp Semantics.positiveToReal_measurable
      (Space.coordinate_measurable
        (fun _ : Shape.Index [dimension + 1] => Semantics.FirstOrder.positive.space) (index, ()))

/-- A real read as a positive real, with fallback one where it is not
positive. -/
noncomputable def clamp (value : Carrier) : Semantics.base.positive := by
  classical
  exact ⟨if lt zero value then value else one, by
    by_cases positive : lt zero value
    · simp [positive]
    · simp [positive, one_positive]⟩

theorem clamp_measurable : MeasurableMap borel Semantics.FirstOrder.positive.space clamp := by
  classical
  exact Semantics.positive_measurable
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
    Shape.Index [dimension + 1] → Semantics.base.positive :=
  fun index => clamp (point index.1)

theorem tensorOf_measurable :
    MeasurableMap (Space.pi (fun _ : Fin (dimension + 1) => borel))
      (Semantics.FirstOrder.tensor [dimension + 1] .positive).space (tensorOf (dimension := dimension)) :=
  Space.pi_measurable fun index =>
    MeasurableMap.comp clamp_measurable
      (Space.coordinate_measurable (fun _ : Fin (dimension + 1) => borel) index.1)

/-- The concentration's own context. -/
theorem weightsEnvironment (dimension : Nat) : Semantics.FirstOrderContext [Weights dimension] :=
  ⟨.tensor [dimension + 1] .positive, True.intro⟩

/-- Reading the concentration's lanes from its context is measurable. -/
theorem concentration_measurable (dimension : Nat) :
    MeasurableMap (weightsEnvironment dimension).space
      (Space.pi (fun _ : Fin (dimension + 1) => borel))
      (fun input : Env Semantics.base [Weights dimension] => lanes input.1) :=
  MeasurableMap.comp lanes_measurable (Space.first_measurable _ _)

/-- The Dirichlet law at each concentration, on the positive tensors. -/
@[trust_claim] noncomputable def kernel (dimension : Nat) :
    Kernel (weightsEnvironment dimension).space
      (Semantics.FirstOrder.tensor [dimension + 1] .positive).space :=
  ((Analysis.Dirichlet.kernel dimension).precomp _ (concentration_measurable dimension)).map
    tensorOf tensorOf_measurable

@[trust_claim] theorem kernel_apply
    (concentration : Shape.Index [dimension + 1] → Semantics.base.positive) :
    kernel dimension (concentration, ()) =
      (Analysis.Dirichlet.law (lanes concentration)).map tensorOf tensorOf_measurable :=
  rfl

/-- Every Dirichlet law on the positive tensors is a probability measure. -/
@[trust_claim] theorem kernel_isProbability (dimension : Nat)
    (input : Env Semantics.base [Weights dimension]) :
    Measure.IsProbability (kernel dimension input) := by
  obtain ⟨concentration, ⟨⟩⟩ := input
  rw [kernel_apply]
  exact (Analysis.Dirichlet.law_isProbability _).map _ _

/-- The Dirichlet law at a concentration, as a quasi-Borel probability law. -/
@[trust_claim] noncomputable def value (dimension : Nat) :
    QuasiBorel.Hom (environment [Weights dimension]) (laws .prob (space (Weights dimension))) :=
  QuasiBorel.Hom.comp
    (QuasiBorel.Probability.map (ofAtomic (Semantics.FirstOrder.tensor [dimension + 1] .positive)))
    (QuasiBorel.Hom.comp
      (QuasiBorel.Probability.StandardBorel.ofGiryHom
        (Semantics.FirstOrder.standardBorel (Semantics.FirstOrder.tensor [dimension + 1] .positive)))
      (QuasiBorel.Hom.comp
        (Semantics.giryKernelValue (kernel dimension) (kernel_isProbability dimension))
        (HigherOrder.toAtomicEnvironmentHom (weightsEnvironment dimension))))

end RePPL.Distributions.Dirichlet
