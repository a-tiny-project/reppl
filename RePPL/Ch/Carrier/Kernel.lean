module

public import RePPL.Ch.Syntax
public import RePPL.Ch.Syntax.Type.Position
public import Probability.Measure.Kernel.Pi.Basic
public import Probability.Measure.Kernel.Comap
public import Probability.Measure.Kernel.Precomp
public import Probability.Measure.Kernel.Composition.Bind.Transport
public import Probability.Measure.Kernel.Composition
public import Probability.Measure.Kernel.Product.Basic
public import Probability.Measure.Space.SumProduct
meta import Trust.Claim

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Carrier.Kernel

open Probability.Measure Probability.Measure.Real Probability.Real

/-! ### Finite products of kernels

`vmap` runs its body once per index of a finite shape, independently, so its
kernel is the product of the body's kernels over that shape. The product is
built here from the binary kernel API alone: attach, pushforward,
precomposition, and composition. No new measure construction is needed, and
nothing here is specific to `vmap`.
-/

/-- A kernel with its s-finiteness and, at the probability grade, its
normalization, over any two measurable spaces. The intermediate stages of a
finite product need both spaces free: they live at product spaces over `Fin` that no
Church type names. -/
structure GradedKernel {carrier result : Type} (source : Space carrier)
    (target : Space result) (grade : Syntax.Type.Grade) where
  kernel : Kernel source target
  sfinite : Kernel.IsSFinite kernel
  probability : grade = .prob → ∀ input, Measure.IsProbability (kernel input)

namespace GradedKernel

variable {carrier first second : Type} {source : Space carrier} {head : Space first}
  {tail : Space second} {grade : Syntax.Type.Grade}

/-- A measurable function read as a kernel that samples nothing. -/
noncomputable def deterministic (function : carrier → first)
    (measurable : MeasurableMap source head function) : GradedKernel source head grade where
  kernel := Kernel.deterministic function measurable
  sfinite := Kernel.IsSFinite.deterministic function measurable
  probability := fun _ input => Measure.IsProbability.dirac head (function input)

/-- Push a graded kernel forward along a measurable map. -/
noncomputable def map (graded : GradedKernel source head grade) (function : first → second)
    (measurable : MeasurableMap head tail function) : GradedKernel source tail grade where
  kernel := graded.kernel.map function measurable
  sfinite := graded.sfinite.map function measurable
  probability := fun normalized input => by
    rw [Kernel.map_apply]
    exact (graded.probability normalized input).map function measurable

/-- Read a graded kernel at a measurable function of a new source. -/
noncomputable def precomp {other : Type} {origin : Space other}
    (graded : GradedKernel source head grade) (function : other → carrier)
    (measurable : MeasurableMap origin source function) : GradedKernel origin head grade where
  kernel := graded.kernel.precomp function measurable
  sfinite := graded.sfinite.precomp function measurable
  probability := fun normalized input => graded.probability normalized (function input)

/-- Compose two graded kernels through their shared middle space. -/
noncomputable def comp {middle : Type} {between : Space middle}
    (source? : GradedKernel source between grade) (next : GradedKernel between tail grade) :
    GradedKernel source tail grade where
  kernel := source?.kernel.comp next.kernel
  sfinite := source?.sfinite.comp next.sfinite
  probability := fun normalized input => by
    rw [Kernel.comp_apply]
    exact (source?.probability normalized input).bind next.kernel fun value =>
      next.probability normalized value

/-- Attach the input that produced each output, output first. -/
noncomputable def attached (graded : GradedKernel source head grade) :
    GradedKernel source (Space.product head source) grade where
  kernel := (graded.kernel.attach graded.sfinite).map (fun pair => (pair.2, pair.1))
    (Space.swap_measurable _ _)
  sfinite := graded.sfinite.attach.map (fun pair => (pair.2, pair.1)) (Space.swap_measurable _ _)
  probability := fun normalized input => by
    rw [Kernel.map_apply, Kernel.attach_apply]
    exact ((graded.probability normalized input).map _
        (Kernel.pair_left_measurable (source := source) (target := head) input)).map
      _ (Space.swap_measurable _ _)

/-- Run a kernel of the original source under an attached first result, and
keep both results. -/
noncomputable def joined (graded : GradedKernel source tail grade) :
    GradedKernel (Space.product head source) (Space.product head tail) grade :=
  ((graded.precomp (fun pair => pair.2) (Space.second_measurable _ _)).attached).map
    (fun pair => (pair.2.1, pair.1))
    (Space.pair_measurable
      (MeasurableMap.comp (Space.first_measurable _ _) (Space.second_measurable _ _))
      (Space.first_measurable _ _))

/-- Sample two kernels of the same source independently and keep both. -/
noncomputable def pair (left : GradedKernel source head grade)
    (right : GradedKernel source tail grade) :
    GradedKernel source (Space.product head tail) grade :=
  left.attached.comp (joined right)

/-- A coordinate tuple is measurable when it is measurable at every coordinate,
and the first coordinate of a successor tuple is the pair's first component. -/
theorem cons_measurable {result : Type} (target : Space result) (extent : Nat) :
    MeasurableMap (Space.product target (Space.pi fun _ : Fin extent => target))
      (Space.pi fun _ : Fin (extent + 1) => target) (fun pair => Fin.cases pair.1 pair.2) := by
  refine Space.pi_measurable fun coordinate => ?_
  induction coordinate using Fin.cases with
  | zero => exact Space.first_measurable _ _
  | succ position =>
      have reads : (fun pair : result × (Fin extent → result) =>
            Fin.cases pair.1 pair.2 position.succ) = fun pair => pair.2 position := by
        funext pair
        simp
      rw [reads]
      intro region regionMeasurable
      exact MeasurableMap.comp (Space.coordinate_measurable (fun _ : Fin extent => target) position)
        (Space.second_measurable target (Space.pi fun _ : Fin extent => target)) regionMeasurable

/-- The product of one kernel per coordinate of a finite extent. -/
noncomputable def finProduct {result : Type} {target : Space result} :
    (extent : Nat) →
      (family : Fin extent → GradedKernel source target grade) →
      GradedKernel source (Space.pi fun _ : Fin extent => target) grade
  | 0, _ =>
      deterministic (fun _ coordinate => coordinate.elim0)
        (Space.pi_measurable fun coordinate => coordinate.elim0)
  | extent + 1, family =>
      ((family 0).pair (finProduct extent fun coordinate => family coordinate.succ)).map
        (fun pair => Fin.cases pair.1 pair.2) (cons_measurable target extent)

/-- Read a tuple over a shape's positions as a table over its indices. -/
def readPositions {result : Type} (shape : Syntax.Type.Shape)
    (flat : Fin (Syntax.Type.Shape.size shape) → result) : Syntax.Type.Shape.Index shape → result :=
  fun index => flat (Syntax.Type.Shape.position shape index)

theorem readPositions_measurable {result : Type} {target : Space result}
    (shape : Syntax.Type.Shape) :
    MeasurableMap (Space.pi fun _ : Fin (Syntax.Type.Shape.size shape) => target)
      (Space.pi fun _ : Syntax.Type.Shape.Index shape => target) (readPositions shape) :=
  Space.pi_measurable fun index =>
    Space.coordinate_measurable (fun _ : Fin (Syntax.Type.Shape.size shape) => target)
      (Syntax.Type.Shape.position shape index)

/-- The product of one kernel per index of a shape: the finite product over the
shape's row-major positions, read back as a table over its indices. -/
@[trust_claim] noncomputable def product {result : Type} {target : Space result}
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → GradedKernel source target grade) :
    GradedKernel source (Space.pi fun _ : Syntax.Type.Shape.Index shape => target) grade :=
  (finProduct (Syntax.Type.Shape.size shape) fun place =>
      family (Syntax.Type.Shape.unposition shape place)).map
    (readPositions shape) (readPositions_measurable shape)

/-! The product reads its factors only through their kernels. The binary
constructions carry s-finiteness witnesses, which are data, so two factors with
the same kernel and different witnesses must still be shown to have the same
product. Each stage is pointwise independent of its witness, by the attach
equation, and `Kernel.ext` lifts that to the kernels. -/

theorem attached_congr {left right : GradedKernel source head grade}
    (equal : left.kernel = right.kernel) : left.attached.kernel = right.attached.kernel := by
  apply Kernel.ext
  intro input
  show ((left.kernel.attach left.sfinite).map _ _) input =
    ((right.kernel.attach right.sfinite).map _ _) input
  rw [Kernel.map_apply, Kernel.map_apply, Kernel.attach_apply, Kernel.attach_apply, equal]

theorem joined_congr {left right : GradedKernel source tail grade}
    (equal : left.kernel = right.kernel) :
    (joined (head := head) left).kernel = (joined (head := head) right).kernel := by
  show Kernel.map (attached (left.precomp _ _)).kernel _ _ =
    Kernel.map (attached (right.precomp _ _)).kernel _ _
  have inner : (left.precomp (fun pair : first × carrier => pair.2)
        (Space.second_measurable head source)).kernel =
      (right.precomp (fun pair : first × carrier => pair.2)
        (Space.second_measurable head source)).kernel :=
    congrArg
      (fun kernel =>
        Kernel.precomp kernel (fun pair : first × carrier => pair.2)
          (Space.second_measurable head source))
      equal
  rw [attached_congr inner]

theorem pair_congr {leftHead rightHead : GradedKernel source head grade}
    {leftTail rightTail : GradedKernel source tail grade}
    (headEqual : leftHead.kernel = rightHead.kernel)
    (tailEqual : leftTail.kernel = rightTail.kernel) :
    (leftHead.pair leftTail).kernel = (rightHead.pair rightTail).kernel := by
  show (leftHead.attached.kernel.comp (joined leftTail).kernel) =
    (rightHead.attached.kernel.comp (joined rightTail).kernel)
  rw [attached_congr headEqual, joined_congr tailEqual]

theorem finProduct_congr {result : Type} {target : Space result} :
    (extent : Nat) →
      (left right : Fin extent → GradedKernel source target grade) →
      (equal : ∀ coordinate, (left coordinate).kernel = (right coordinate).kernel) →
      (finProduct extent left).kernel = (finProduct extent right).kernel
  | 0, _, _, _ => rfl
  | extent + 1, left, right, equal => by
      show Kernel.map ((left 0).pair _).kernel _ _ = Kernel.map ((right 0).pair _).kernel _ _
      rw [pair_congr (equal 0)
          (finProduct_congr extent (fun coordinate => left coordinate.succ)
            (fun coordinate => right coordinate.succ) fun coordinate => equal coordinate.succ)]

@[trust_claim] theorem product_congr {result : Type} {target : Space result}
    (shape : Syntax.Type.Shape)
    (left right : Syntax.Type.Shape.Index shape → GradedKernel source target grade)
    (equal : ∀ index, (left index).kernel = (right index).kernel) :
    (product shape left).kernel = (product shape right).kernel := by
  show Kernel.map (finProduct _ _).kernel _ _ = Kernel.map (finProduct _ _).kernel _ _
  rw [finProduct_congr _ _ _ fun place => equal (Syntax.Type.Shape.unposition shape place)]

/-- The joined continuation pairs its captured first result with the second draw. -/
private theorem joined_apply (graded : GradedKernel source tail grade) (input : first × carrier) :
    (joined (head := head) graded).kernel input =
      (graded.kernel input.2).map (fun value => (input.1, value))
        (Kernel.pair_left_measurable (source := head) (target := tail) input.1) := by
  change ((((graded.kernel input.2).map _ _).map _ _).map _ _) = _
  rw [Measure.map_comp, Measure.map_comp]

/-- The independent pair at one input is the product of its two marginal measures. -/
@[trust_claim] theorem pair_apply (left : GradedKernel source head grade)
    (right : GradedKernel source tail grade) (input : carrier) :
    (left.pair right).kernel input =
      Measure.prod (left.kernel input) (right.kernel input) (right.sfinite.measure input) := by
  change (((left.attached).kernel input).bind (joined right).kernel) = _
  change ((((left.kernel input).map _ _).map _ _).bind (joined right).kernel) = _
  rw [Measure.map_comp, Measure.bind_map, Measure.prod, Measure.semiproduct]
  apply congrArg (Measure.bind (left.kernel input))
  apply Kernel.ext
  intro value
  rw [Kernel.precomp_apply, joined_apply, Kernel.attach_apply, Kernel.const_apply]

/-- Pair equality depends only on the measures at the selected inputs, even
when the two families have different parameter spaces. -/
@[trust_claim] theorem pair_congr_at {other : Type} {origin : Space other}
    (leftHead : GradedKernel source head grade) (leftTail : GradedKernel source tail grade)
    (rightHead : GradedKernel origin head grade) (rightTail : GradedKernel origin tail grade)
    (input : carrier) (otherInput : other)
    (headEqual : leftHead.kernel input = rightHead.kernel otherInput)
    (tailEqual : leftTail.kernel input = rightTail.kernel otherInput) :
    (leftHead.pair leftTail).kernel input = (rightHead.pair rightTail).kernel otherInput := by
  rw [pair_apply, pair_apply]
  apply Measure.ext
  intro region measurable
  rw [Measure.prod_apply _ _ _ measurable, Measure.prod_apply _ _ _ measurable, headEqual]
  apply lintegral_congr
  intro value
  rw [tailEqual]

/-- Finite products transport pointwise across arbitrary parameter spaces. -/
@[trust_claim] theorem finProduct_congr_at {other result : Type} {origin : Space other}
    {target : Space result} :
    (extent : Nat) →
      (left : Fin extent → GradedKernel source target grade) →
      (right : Fin extent → GradedKernel origin target grade) →
      (input : carrier) →
      (otherInput : other) →
      (equal : ∀ coordinate,
        (left coordinate).kernel input = (right coordinate).kernel otherInput) →
      (finProduct extent left).kernel input = (finProduct extent right).kernel otherInput
  | 0, _, _, _, _, _ => rfl
  | extent + 1, left, right, input, otherInput, equal => by
      change (Kernel.map ((left 0).pair _).kernel _ _) input =
        (Kernel.map ((right 0).pair _).kernel _ _) otherInput
      rw [Kernel.map_apply, Kernel.map_apply,
        pair_congr_at _ _ _ _ input otherInput (equal 0)
          (finProduct_congr_at extent (fun coordinate => left coordinate.succ)
            (fun coordinate => right coordinate.succ) input otherInput
            (fun coordinate => equal coordinate.succ))]

/-- A shaped product reads only the factor measures at the current parameter. -/
@[trust_claim] theorem product_congr_at {other result : Type} {origin : Space other}
    {target : Space result} (shape : Syntax.Type.Shape)
    (left : Syntax.Type.Shape.Index shape → GradedKernel source target grade)
    (right : Syntax.Type.Shape.Index shape → GradedKernel origin target grade)
    (input : carrier) (otherInput : other)
    (equal : ∀ index, (left index).kernel input = (right index).kernel otherInput) :
    (product shape left).kernel input = (product shape right).kernel otherInput := by
  change (Kernel.map (finProduct _ _).kernel _ _) input =
    (Kernel.map (finProduct _ _).kernel _ _) otherInput
  rw [Kernel.map_apply, Kernel.map_apply,
    finProduct_congr_at _ _ _ input otherInput fun place =>
      equal (Syntax.Type.Shape.unposition shape place)]

/-- A product over a shape's indices is, at each input, the finite product over
its row-major positions read back as a table over its indices. -/
@[trust_claim] theorem product_flat {result : Type} {target : Space result}
    (shape : Syntax.Type.Shape)
    (family : Syntax.Type.Shape.Index shape → GradedKernel source target grade) (input : carrier) :
    (product shape family).kernel input =
      ((finProduct (Syntax.Type.Shape.size shape) fun place =>
          family (Syntax.Type.Shape.unposition shape place)).kernel input).map
        (readPositions shape) (readPositions_measurable shape) :=
  Kernel.map_apply _ _ _ _

attribute [irreducible] product

end GradedKernel

end RePPL.Ch.Carrier.Kernel
