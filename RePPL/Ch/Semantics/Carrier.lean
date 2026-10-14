import RePPL.Ch.Countable
import RePPL.Ch.Shape
import RePPL.Ch.Semantics.Uniform
import Problib.Measure.Space.Sum
import Problib.Measure.Space.List
import Problib.Measure.Space.SumProduct
import Problib.Measure.Pi
import Problib.Measure.Product
import Problib.Measure.Extended.Conversion
import Problib.Measure.Real.Order
import Problib.Measure.Real.Arithmetic
import Problib.Analysis.Trigonometric.Measurable
import RePPL.Ch.TypeNotation
import Trust.Claim

set_option autoImplicit false

/-!
# First-order carriers

The Church types whose values have concrete measurable carriers, their
contexts, and the measurability of the scalar operations on those carriers.
Both the quasi-Borel interpretation and the kernel semantics read these
carriers; neither owns them.
-/

namespace RePPL.Ch.Semantics

open Problib.Measure Problib.Measure.Real Problib.Real

/-- Embedding a natural into the reals is measurable on the discrete carrier. -/
@[trust_claim] theorem natToReal_measurable :
    MeasurableMap (Space.discrete Nat) borel base.natToReal :=
  MeasurableMap.from_discrete borel base.natToReal

/-- The natural floor is measurable into the discrete naturals. Its fiber at
`n` is where the real lies below `n + 1` and below no earlier successor, a
countable intersection of half-lines and their complements. -/
@[trust_claim] theorem natFloor_measurable :
    MeasurableMap borel (Space.discrete Nat) base.natFloor := by
  apply MeasurableMap.to_discrete
  intro event
  have below : ∀ n : Nat, borel.Measurable fun value => BelowSucc value n := fun _ =>
    measurable_lt (MeasurableMap.identity borel) (MeasurableMap.constant borel borel _)
  have fiber : ∀ n : Nat, borel.Measurable fun value => natFloor value = n := by
    intro n
    have equal : (fun value => natFloor value = n) = Set.inter (fun value => BelowSucc value n)
        (Set.iInter fun m value => m < n → ¬BelowSucc value m) :=
      Set.ext fun value => natFloor_eq_iff value n
    rw [equal]
    refine borel.inter (below n) (borel.iInter fun m => ?_)
    by_cases earlier : m < n
    · have same : (fun value => m < n → ¬BelowSucc value m) =
          Set.complement fun value => BelowSucc value m :=
        Set.ext fun _ => ⟨fun outside => outside earlier, fun outside _ => outside⟩
      rw [same]
      exact borel.complement (below m)
    · have same : (fun value => m < n → ¬BelowSucc value m) = Set.univ :=
        Set.ext fun _ => ⟨fun _ => True.intro, fun _ less => absurd less earlier⟩
      rw [same]
      exact borel.univ
  have equal : Set.preimage base.natFloor event =
      Set.iUnion fun n => Set.inter (fun value => natFloor value = n)
        (Set.preimage (fun _ => n) event) :=
    Set.ext fun value => ⟨fun member => ⟨natFloor value, rfl, member⟩,
      fun ⟨_, selected, member⟩ => by
        change event (natFloor value)
        rw [selected]
        exact member⟩
  rw [equal]
  exact borel.iUnion fun n => borel.inter (fiber n)
    (MeasurableMap.constant borel (Space.discrete Nat) n True.intro)

/-- Church values with concrete measurable carriers, including countable-key
tables of first-order values. -/
inductive FirstOrder : Ty → Prop where
  | unit : FirstOrder (ty% Unit)
  | bool : FirstOrder (ty% 𝔹)
  | atom : FirstOrder (ty% String)
  | nat : FirstOrder (ty% ℕ)
  | real : FirstOrder (ty% ℝ)
  | nnreal : FirstOrder (ty% ℝ≥0)
  | positive : FirstOrder (ty% ℝ>0)
  | unitInterval : FirstOrder (ty% 𝕀)
  | index (shape : Shape) : FirstOrder (ty% Fin shape)
  | product {left right : Ty} : FirstOrder left → FirstOrder right →
      FirstOrder (ty% left × right)
  | sum {left right : Ty} : FirstOrder left → FirstOrder right →
      FirstOrder (ty% left ⊕ right)
  | tensor (shape : Shape) {element : Ty} : FirstOrder element →
      FirstOrder (ty% element^shape)
  | list {element : Ty} : FirstOrder element → FirstOrder (ty% List element)
  /-- Countable-key tables carry the coordinate-generated sigma algebra over
  their result's space. -/
  | memo {key result : Ty} : Key key → FirstOrder result → FirstOrder (ty% key → result)

namespace FirstOrder

theorem list_element {element : Ty} (evidence : FirstOrder (ty% List element)) :
    FirstOrder element := by cases evidence; assumption

theorem product_left {left right : Ty} (evidence : FirstOrder (ty% left × right)) :
    FirstOrder left := by cases evidence; assumption

theorem product_right {left right : Ty} (evidence : FirstOrder (ty% left × right)) :
    FirstOrder right := by cases evidence; assumption

theorem sum_left {left right : Ty} (evidence : FirstOrder (ty% left ⊕ right)) :
    FirstOrder left := by cases evidence; assumption

theorem sum_right {left right : Ty} (evidence : FirstOrder (ty% left ⊕ right)) :
    FirstOrder right := by cases evidence; assumption

/-- The element carrier of a first-order tensor. It is public because the
continuous graph reads it off the result evidence a `vmap` is given. -/
@[trust_claim] theorem tensor_element {shape : Shape} {element : Ty}
    (evidence : FirstOrder (ty% element^shape)) :
    FirstOrder element := by cases evidence; assumption

/-- The result carrier of a first-order table. -/
theorem memo_result {key result : Ty} (evidence : FirstOrder (ty% key → result)) :
    FirstOrder result := by cases evidence; assumption

/-- Concrete Borel, discrete, product, sum, and power spaces for first-order
syntax. A tensor is the product space over its shape's index, which is a finite
discrete type, so nothing here needs a measure on the index. A table is the
product space over its countable key, so it carries the sigma algebra its
coordinates generate. -/
@[implicit_reducible] noncomputable def space : {ty : Ty} → FirstOrder ty → Space (ty.denote base)
  | .unit, _ => Space.discrete Unit
  | .bool, _ => Space.discrete Bool
  | .atom, _ => Space.discrete String
  | .nat, _ => Space.discrete Nat
  | .real, _ => borel
  | .nnreal, _ => Space.comap ENNReal.finite ennrealBorel
  | .positive, _ => Space.comap Subtype.val borel
  | .unitInterval, _ => unitBorel
  | .index shape, _ => Space.discrete (Shape.Index shape)
  | .product _ _, evidence =>
      Space.product (space evidence.product_left) (space evidence.product_right)
  | .sum _ _, evidence =>
      Space.sum (space evidence.sum_left) (space evidence.sum_right)
  | .tensor shape _, evidence =>
      Space.pi fun _ : Shape.Index shape => space evidence.tensor_element
  | .list _, evidence => Space.list (space evidence.list_element)
  | .arrow key _, evidence => Space.pi fun _ : key.denote base => space evidence.memo_result
  | .thunk _ _, evidence => False.elim (by cases evidence)

end FirstOrder

/-- Every literal type is first order: its carriers are scalars, indices, and
their products and tensors. -/
@[trust_claim] theorem _root_.RePPL.Ch.LiteralType.firstOrder : {ty : Ty} → LiteralType ty → FirstOrder ty
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .real => .real
  | _, .nnreal => .nnreal
  | _, .positive => .positive
  | _, .unitInterval => .unitInterval
  | _, .index shape => .index shape
  | _, .product left right =>
      .product (LiteralType.firstOrder left) (LiteralType.firstOrder right)
  | _, .tensor shape element => .tensor shape (LiteralType.firstOrder element)

/-- Every first-order carrier is a total type, so a first-order variable is pure. -/
theorem FirstOrder.total : {ty : Ty} → FirstOrder ty → ty.total = true
  | _, .unit => rfl
  | _, .bool => rfl
  | _, .atom => rfl
  | _, .nat => rfl
  | _, .real => rfl
  | _, .nnreal => rfl
  | _, .positive => rfl
  | _, .unitInterval => rfl
  | _, .index _ => rfl
  | _, .product left right => Bool.and_eq_true_iff.mpr ⟨left.total, right.total⟩
  | _, .sum left right => Bool.and_eq_true_iff.mpr ⟨left.total, right.total⟩
  | _, .tensor _ element => element.total
  | _, .list element => element.total
  | _, .memo key result => Bool.and_eq_true_iff.mpr ⟨key.countable.total, result.total⟩

/-- Every countable carrier is first order. `Countable` names `unit`, `bool`,
`nat`, a shape index, and their products, sums, and tensors, which is a subset
of the first-order carriers, so a superposition's binder always has a
measurable space. The name sits beside `Countable` rather than beside
`FirstOrder` so that a superposition rule reads `countable.firstOrder`, and the
fact itself belongs here because `FirstOrder` is this module's. -/
@[trust_claim] theorem _root_.RePPL.Ch.Countable.firstOrder : {ty : Ty} → Countable ty → FirstOrder ty
  | _, .unit => .unit
  | _, .bool => .bool
  | _, .nat => .nat
  | _, .index shape => .index shape
  | _, .product left right =>
      .product (Countable.firstOrder left) (Countable.firstOrder right)
  | _, .sum left right => .sum (Countable.firstOrder left) (Countable.firstOrder right)
  | _, .tensor shape element => .tensor shape (Countable.firstOrder element)

/-- Every coordinate of the captured environment has a first-order carrier. -/
def FirstOrderContext : Ctx → Prop
  | [] => True
  | ty :: context => FirstOrder ty ∧ FirstOrderContext context

namespace FirstOrderContext

/-- Extend an environment with a supported value carrier. -/
theorem cons {context : Ctx} {ty : Ty} (head : FirstOrder ty)
    (tail : FirstOrderContext context) : FirstOrderContext (ty :: context) := ⟨head, tail⟩

/-- Product measurable space of the exact de Bruijn environment. -/
@[implicit_reducible] noncomputable def space : {context : Ctx} → FirstOrderContext context →
    Space (Env base context)
  | [], _ => Space.discrete Unit
  | _ :: _, evidence => Space.product evidence.1.space (space evidence.2)

/-- A bound variable selects its carrier evidence from its source context. -/
theorem lookup : {context : Ctx} → {ty : Ty} →
    FirstOrderContext context → Var context ty → FirstOrder ty
  | _ :: _, _, evidence, .head => evidence.1
  | _ :: _, _, evidence, .tail boundVar => lookup evidence.2 boundVar

end FirstOrderContext

/-! ### The nonnegative carrier

`.nnreal` is the one first-order carrier whose space is a pullback:
`Space.comap ENNReal.finite ennrealBorel`. Reading a weight out of it is what
`weight` below does. Building one needs the other direction, and Problib
states the pullback by its measurable sets rather than by a universal property,
so the measurability pullback is written once here and used by both
nonnegative operations. -/

/-- A map into the nonnegative carrier is measurable when its embedding into
the extended reals is. Every measurable set of the pullback is the preimage of
one upstairs, so the two preimages are the same set. -/
@[trust_claim] theorem nnreal_measurable {α : Type} {source : Space α} {function : α → NNReal}
    (embedded : ENNRealMeasurable source (fun input => ENNReal.finite (function input))) :
    MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) function := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, same⟩ :=
    (Space.comap_measurable_iff ENNReal.finite ennrealBorel region).mp regionMeasurable
  rw [same]
  exact embedded.measurableMap targetMeasurable

/-- The embedding of a measurable nonnegative map into the extended reals. It
is `weight` stated without a Church value in front of it, so that the two
nonnegative operations can compose their operands before rebuilding. -/
@[trust_claim] theorem ennreal_of_nnreal_measurable {α : Type} {source : Space α} {function : α → NNReal}
    (measurable : MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) function) :
    ENNRealMeasurable source (fun input => ENNReal.finite (function input)) :=
  ENNRealMeasurable.of_measurableMap
    (MeasurableMap.comp (Space.comap_map ENNReal.finite ennrealBorel) measurable)

/-- The clamp at zero is measurable into the nonnegative carrier. Its embedding
into the extended reals is `ENNReal.ofReal`, which Problib proves Borel
measurable, so the measurability pullback applies with nothing left to show. -/
@[trust_claim] theorem toNNReal_measurable :
    MeasurableMap borel (Space.comap ENNReal.finite ennrealBorel) base.toNNReal :=
  nnreal_measurable ofReal_measurable

/-- The inclusion of the nonnegative carrier is measurable into the reals. It
reads a weight through the embedding the carrier's space is pulled back along,
then back out of the extended reals, which returns the same value. -/
@[trust_claim] theorem nnrealToReal_measurable :
    MeasurableMap (Space.comap ENNReal.finite ennrealBorel) borel base.nnrealToReal :=
  MeasurableMap.comp toReal_measurable (Space.comap_map ENNReal.finite ennrealBorel)

/-- The inclusion of the positive carrier is measurable into the reals: the
carrier's space is pulled back along exactly this inclusion. -/
@[trust_claim] theorem positiveToReal_measurable :
    MeasurableMap (Space.comap Subtype.val borel) borel base.positiveToReal :=
  Space.comap_map Subtype.val borel

/-- A map into the positive carrier is measurable when its real inclusion is.
The carrier's space is pulled back along that inclusion, so every measurable
set is the preimage of a Borel set, as for the nonnegative carrier. -/
@[trust_claim] theorem positive_measurable {α : Type} {source : Space α} {function : α → base.positive}
    (embedded : MeasurableMap source borel fun input => (function input).val) :
    MeasurableMap source (Space.comap Subtype.val borel) function := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, same⟩ :=
    (Space.comap_measurable_iff Subtype.val borel region).mp regionMeasurable
  rw [same]
  exact embedded targetMeasurable

/-- Positive addition of measurable positive maps is measurable. -/
@[trust_claim] theorem positiveAdd_measurable {α : Type} {source : Space α} {left right : α → base.positive}
    (leftMeasurable : MeasurableMap source (Space.comap Subtype.val borel) left)
    (rightMeasurable : MeasurableMap source (Space.comap Subtype.val borel) right) :
    MeasurableMap source (Space.comap Subtype.val borel)
      fun input => base.positiveAdd (left input) (right input) :=
  positive_measurable (measurable_add (MeasurableMap.comp positiveToReal_measurable leftMeasurable)
    (MeasurableMap.comp positiveToReal_measurable rightMeasurable))

/-- A positive map plus a nonnegative one is measurable, through the real
inclusions. -/
@[trust_claim] theorem positiveAddNNReal_measurable {α : Type} {source : Space α}
    {left : α → base.positive} {right : α → base.nnreal}
    (leftMeasurable : MeasurableMap source (Space.comap Subtype.val borel) left)
    (rightMeasurable : MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) right) :
    MeasurableMap source (Space.comap Subtype.val borel)
      fun input => base.positiveAddNNReal (left input) (right input) :=
  positive_measurable (measurable_add (MeasurableMap.comp positiveToReal_measurable leftMeasurable)
    (MeasurableMap.comp nnrealToReal_measurable rightMeasurable))

/-- Positive multiplication of measurable positive maps is measurable. -/
@[trust_claim] theorem positiveMul_measurable {α : Type} {source : Space α} {left right : α → base.positive}
    (leftMeasurable : MeasurableMap source (Space.comap Subtype.val borel) left)
    (rightMeasurable : MeasurableMap source (Space.comap Subtype.val borel) right) :
    MeasurableMap source (Space.comap Subtype.val borel)
      fun input => base.positiveMul (left input) (right input) :=
  positive_measurable (measurable_mul (MeasurableMap.comp positiveToReal_measurable leftMeasurable)
    (MeasurableMap.comp positiveToReal_measurable rightMeasurable))

/-- Positive division of measurable positive maps is measurable. -/
@[trust_claim] theorem positiveDiv_measurable {α : Type} {source : Space α} {left right : α → base.positive}
    (leftMeasurable : MeasurableMap source (Space.comap Subtype.val borel) left)
    (rightMeasurable : MeasurableMap source (Space.comap Subtype.val borel) right) :
    MeasurableMap source (Space.comap Subtype.val borel)
      fun input => base.positiveDiv (left input) (right input) :=
  positive_measurable (measurable_div (MeasurableMap.comp positiveToReal_measurable leftMeasurable)
    (MeasurableMap.comp positiveToReal_measurable rightMeasurable))

/-- A measurable real divided by a measurable positive is measurable. -/
@[trust_claim] theorem realDivPositive_measurable {α : Type} {source : Space α} {left : α → base.real}
    {right : α → base.positive} (leftMeasurable : MeasurableMap source borel left)
    (rightMeasurable : MeasurableMap source (Space.comap Subtype.val borel) right) :
    MeasurableMap source borel fun input => base.realDivPositive (left input) (right input) :=
  measurable_div leftMeasurable (MeasurableMap.comp positiveToReal_measurable rightMeasurable)

/-- The positive square root is measurable: its real inclusion is the monotone
square root of the real inclusion. -/
@[trust_claim] theorem positiveSqrt_measurable :
    MeasurableMap (Space.comap Subtype.val borel) (Space.comap Subtype.val borel)
      base.positiveSqrt :=
  positive_measurable
    (MeasurableMap.comp
      (monotone_measurable fun _ _ bound =>
        Problib.Analysis.sqrt_monotone (NNReal.ofReal_monotone bound))
      positiveToReal_measurable)

/-- The positive exponential is measurable: its real inclusion is the exponential. -/
@[trust_claim] theorem expPositive_measurable :
    MeasurableMap borel (Space.comap Subtype.val borel) base.expPositive :=
  positive_measurable Problib.Analysis.exp_measurable

/-- The guard is measurable into the sum of the unit and the positive carrier.
An event's preimage is the positive reals inside the Borel set its right side
pulls back from, together with the rest of the line when the event holds the
unit. -/
@[trust_claim] theorem toPositive_measurable :
    MeasurableMap borel (Space.sum (Space.discrete Unit) (Space.comap Subtype.val borel))
      base.toPositive := by
  intro region regionMeasurable
  obtain ⟨target, targetMeasurable, same⟩ :=
    (Space.comap_measurable_iff Subtype.val borel _).mp regionMeasurable.2
  let positive : Set Carrier := fun value =>
    Construction.Dedekind.lt Construction.Dedekind.zero value
  have positiveMeasurable : borel.Measurable positive :=
    measurable_lt (MeasurableMap.constant borel borel Construction.Dedekind.zero)
      (MeasurableMap.identity borel)
  have equal : Set.preimage base.toPositive region =
      Set.union (Set.inter positive target)
        (Set.inter (Set.complement positive)
          (Set.preimage (fun _ => ()) (Set.preimage Sum.inl region))) := by
    apply Set.ext
    intro value
    by_cases above : Construction.Dedekind.lt Construction.Dedekind.zero value
    · have read : base.toPositive value = .inr ⟨value, above⟩ := toPositive_of_positive above
      change region (base.toPositive value) ↔ _
      rw [read]
      have inTarget : region (.inr ⟨value, above⟩) ↔ target value := by
        have member := congrArg (fun set : Set base.positive => set ⟨value, above⟩) same
        exact Iff.of_eq member
      rw [inTarget]
      exact ⟨fun member => Or.inl ⟨above, member⟩, fun member => member.elim
        (fun inside => inside.2) (fun outside => absurd above outside.1)⟩
    · have read : base.toPositive value = .inl () := toPositive_of_not_positive above
      change region (base.toPositive value) ↔ _
      rw [read]
      exact ⟨fun member => Or.inr ⟨above, member⟩, fun member => member.elim
        (fun inside => absurd inside.1 above) (fun outside => outside.2)⟩
  rw [equal]
  exact borel.union (borel.inter positiveMeasurable targetMeasurable)
    (borel.inter (borel.complement positiveMeasurable)
      (MeasurableMap.constant borel (Space.discrete Unit) () regionMeasurable.1))

/-- The logarithm of a positive is measurable: it is the logarithm after the
real inclusion. -/
theorem logPositive_measurable :
    MeasurableMap (Space.comap Subtype.val borel) borel base.logPositive :=
  MeasurableMap.comp Problib.Analysis.Logarithm.log_measurable positiveToReal_measurable

/-- `log Γ` of a positive is measurable, through the real inclusion. -/
theorem lgamma_measurable :
    MeasurableMap (Space.comap Subtype.val borel) borel base.lgamma :=
  MeasurableMap.comp Problib.Analysis.lgamma_measurable positiveToReal_measurable

/-- `log (1 + x)` is measurable: the logarithm after a translation. -/
theorem log1p_measurable : MeasurableMap borel borel base.log1p :=
  MeasurableMap.comp Problib.Analysis.Logarithm.log_measurable
    (measurable_add (MeasurableMap.constant borel borel _) (MeasurableMap.identity borel))

theorem sin_measurable : MeasurableMap borel borel base.sin :=
  Problib.Analysis.sin_measurable

theorem cos_measurable : MeasurableMap borel borel base.cos :=
  Problib.Analysis.cos_measurable

theorem atan_measurable : MeasurableMap borel borel base.atan :=
  Problib.Analysis.atan_measurable

/-- Φ is measurable into the unit interval, whose space is pulled back along
the inclusion, because Φ is measurable into the reals. -/
theorem normalCdf_measurable :
    MeasurableMap borel Problib.Measure.Real.unitBorel base.normalCdf := by
  intro region measurable
  obtain ⟨target, targetMeasurable, rfl⟩ := (Space.comap_measurable_iff _ _ _).mp measurable
  exact Problib.Analysis.Gaussian.cdf_measurable targetMeasurable

theorem logNormalCdf_measurable : MeasurableMap borel borel base.logNormalCdf :=
  Problib.Analysis.Gaussian.logCdf_measurable

/-- Reading a positive value as a nonnegative one is the clamp after the real
inclusion, which keeps every positive value. -/
@[trust_claim] theorem positiveToNNReal_eq :
    base.positiveToNNReal = fun value => base.toNNReal (base.positiveToReal value) :=
  funext fun value => NNReal.ext (NNReal.toReal_ofReal value.property.left).symm

/-- The positive carrier's reading as a nonnegative real is measurable. -/
@[trust_claim] theorem positiveToNNReal_measurable :
    MeasurableMap (Space.comap Subtype.val borel) (Space.comap ENNReal.finite ennrealBorel)
      base.positiveToNNReal := by
  rw [positiveToNNReal_eq]
  exact MeasurableMap.comp toNNReal_measurable positiveToReal_measurable

/-- Reading a unit-interval value as a nonnegative one is the clamp after the
real inclusion, which keeps every value in the interval. -/
@[trust_claim] theorem intervalToNNReal_eq :
    base.intervalToNNReal = fun value => base.toNNReal (base.intervalToReal value) :=
  funext fun value => NNReal.ext (NNReal.toReal_ofReal value.property.left).symm

/-- The unit interval's reading as a nonnegative real is measurable. -/
@[trust_claim] theorem intervalToNNReal_measurable :
    MeasurableMap unitBorel (Space.comap ENNReal.finite ennrealBorel) base.intervalToNNReal := by
  rw [intervalToNNReal_eq]
  exact MeasurableMap.comp toNNReal_measurable Problib.Measure.Real.unitInclusion_measurable

/-- A fold of a measurable operation over listed coordinates is measurable when
each coordinate and the starting value are. The reduction laws fold over a
suffix of the enumeration, so this list form is public. -/
@[trust_claim] theorem fold_list_measurable {α β : Type} {source : Space α} {target : Space β}
    {shape : Shape} {step : β → β → β} {tensor : α → Shape.Index shape → β}
    (stepMeasurable : ∀ {left right : α → β}, MeasurableMap source target left →
      MeasurableMap source target right →
        MeasurableMap source target fun input => step (left input) (right input))
    (coordinates : ∀ index, MeasurableMap source target fun input => tensor input index)
    {start : α → β} (startMeasurable : MeasurableMap source target start) :
    (indices : List (Shape.Index shape)) →
      MeasurableMap source target fun input =>
        indices.foldr (fun index total => step (tensor input index) total) (start input)
  | [] => startMeasurable
  | index :: rest =>
      stepMeasurable (coordinates index)
        (fold_list_measurable stepMeasurable coordinates startMeasurable rest)

/-- A reduction from a unit is measurable when its operation is. -/
private theorem fold_measurable {α β : Type} {source : Space α} {target : Space β}
    {shape : Shape} {step : β → β → β} {tensor : α → Shape.Index shape → β}
    (stepMeasurable : ∀ {left right : α → β}, MeasurableMap source target left →
      MeasurableMap source target right →
        MeasurableMap source target fun input => step (left input) (right input))
    (coordinates : ∀ index, MeasurableMap source target fun input => tensor input index)
    (unit : β) :
    MeasurableMap source target fun input => Shape.fold step unit (tensor input) :=
  fold_list_measurable stepMeasurable coordinates (MeasurableMap.constant _ _ unit) _

/-- A reduction from the first entry is measurable when its operation is. The
list of indices does not depend on the input, so the empty case is a constant
and the other case is a fold seeded by one coordinate. -/
private theorem foldFirst_measurable {α β : Type} {source : Space α} {target : Space β}
    {shape : Shape} {step : β → β → β} {tensor : α → Shape.Index shape → β}
    (stepMeasurable : ∀ {left right : α → β}, MeasurableMap source target left →
      MeasurableMap source target right →
        MeasurableMap source target fun input => step (left input) (right input))
    (coordinates : ∀ index, MeasurableMap source target fun input => tensor input index)
    (empty : β) :
    MeasurableMap source target fun input => Shape.foldFirst step empty (tensor input) := by
  unfold Shape.foldFirst
  generalize Shape.enumerate shape = indices
  cases indices with
  | nil => exact MeasurableMap.constant _ _ empty
  | cons first rest =>
      exact fold_list_measurable stepMeasurable coordinates (coordinates first) rest

/-- A Boolean choice between two measurable maps is measurable when the choice
is. The preimage splits on the two values of the condition. -/
@[trust_claim] theorem cond_measurable {α β : Type} {source : Space α} {target : Space β}
    {condition : α → Bool} {left right : α → β}
    (conditionMeasurable : MeasurableMap source (Space.discrete Bool) condition)
    (leftMeasurable : MeasurableMap source target left)
    (rightMeasurable : MeasurableMap source target right) :
    MeasurableMap source target fun input =>
      bif condition input then left input else right input := by
  intro region regionMeasurable
  have same : Set.preimage (fun input => bif condition input then left input else right input)
        region =
      Set.union (Set.inter (fun input => condition input = true) (Set.preimage left region))
        (Set.inter (fun input => condition input = false) (Set.preimage right region)) := by
    apply Set.ext
    intro input
    cases equal : condition input <;> simp [equal, Set.preimage, Set.union, Set.inter]
  rw [same]
  exact source.union
    (source.inter (conditionMeasurable (Space.discrete_measurable (Set.singleton true)))
      (leftMeasurable regionMeasurable))
    (source.inter (conditionMeasurable (Space.discrete_measurable (Set.singleton false)))
      (rightMeasurable regionMeasurable))

/-- A real reduction is measurable when each coordinate is. It is stated
coordinatewise so that the first-order builder and the quasi-Borel morphism,
whose tensors are measurable in different senses, share it. -/
@[trust_claim] theorem realReduce_measurable {α : Type} {source : Space α} {shape : Shape}
    (op : Reduction) {tensor : α → Shape.Index shape → base.real}
    (coordinates : ∀ index, MeasurableMap source borel fun input => tensor input index) :
    MeasurableMap source borel fun input => base.realReduce op (tensor input) := by
  cases op with
  | sum => exact fold_measurable (fun left right => measurable_add left right) coordinates _
  | prod => exact fold_measurable (fun left right => measurable_mul left right) coordinates _
  | max =>
      exact foldFirst_measurable
        (step := fun left right => bif base.realLt left right then right else left)
        (fun left right => cond_measurable
          (boolIndicator_measurable (measurable_lt left right)) right left)
        coordinates _
  | min =>
      exact foldFirst_measurable
        (step := fun left right => bif base.realLt left right then left else right)
        (fun left right => cond_measurable
          (boolIndicator_measurable (measurable_lt left right)) left right)
        coordinates _

/-- The nonnegative comparison is measurable, through the embedding into the
extended reals that defines it. -/
@[trust_claim] theorem nnrealLt_measurable {α : Type} {source : Space α} {left right : α → NNReal}
    (leftMeasurable : MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) left)
    (rightMeasurable : MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) right) :
    MeasurableMap source (Space.discrete Bool) fun input =>
      base.nnrealLt (left input) (right input) :=
  boolIndicator_measurable
    (ENNRealMeasurable.lt_set (ennreal_of_nnreal_measurable leftMeasurable)
      (ennreal_of_nnreal_measurable rightMeasurable))

/-- A nonnegative reduction is measurable when each coordinate is. -/
@[trust_claim] theorem nnrealReduce_measurable {α : Type} {source : Space α} {shape : Shape}
    (op : Reduction) {tensor : α → Shape.Index shape → base.nnreal}
    (coordinates : ∀ index,
      MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) fun input =>
        tensor input index) :
    MeasurableMap source (Space.comap ENNReal.finite ennrealBorel) fun input =>
      base.nnrealReduce op (tensor input) := by
  cases op with
  | sum =>
      exact fold_measurable
        (fun left right => nnreal_measurable
          (ENNRealMeasurable.add (ennreal_of_nnreal_measurable left)
            (ennreal_of_nnreal_measurable right)))
        coordinates _
  | prod =>
      exact fold_measurable
        (fun left right => nnreal_measurable
          (ENNRealMeasurable.mul (ennreal_of_nnreal_measurable left)
            (ennreal_of_nnreal_measurable right)))
        coordinates _
  | max =>
      exact foldFirst_measurable
        (step := fun left right => bif base.nnrealLt left right then right else left)
        (fun left right => cond_measurable (nnrealLt_measurable left right) right left)
        coordinates _
  | min =>
      exact foldFirst_measurable
        (step := fun left right => bif base.nnrealLt left right then left else right)
        (fun left right => cond_measurable (nnrealLt_measurable left right) left right)
        coordinates _

end RePPL.Ch.Semantics
