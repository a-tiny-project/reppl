module
import RePPL.Ch.Syntax.EvalSimp
import Probability.Real.Grind

public import RePPL.Inference.ADEV.Reverse.Request
public import RePPL.Inference.ADEV.Reverse.Linear
public import RePPL.Inference.ADEV.Dual
public import RePPL.Inference.ADEV.Rules.Score
public import RePPL.Ch.Surface.Derived.Recompute
public import Probability.Analysis.Sqrt
public import Probability.Analysis.Real.FiniteVector.Derivative
meta import Trust.Claim

@[expose] public section

/-! Compositional open-ball validity, positivity, admissibility, and Fréchet
differentiability (`Request.Regular`) automation for reverse-mode ADEV across
neural layers and tensor contractions. -/

set_option autoImplicit false

namespace RePPL.Inference.ADEV.Reverse.Regular

open Probability.Measure Probability.Measure.Real Probability.Real
open Probability.Real.Construction
open Probability.Real.Construction.Dedekind
open Probability.Analysis.Real
open Probability.Analysis.Real.FiniteVector
open RePPL.Ch RePPL.Ch.Syntax.Binding RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type
open RePPL.Ch.Carrier.Base RePPL.Ch.Carrier.Reduce RePPL.Ch.Carrier.Scalar RePPL.Ch.Syntax RePPL.Ch.Carrier.Space
open RePPL.Ch.Surface.Derived.Recompute
open RePPL.Ch.Meaning.Safe.FirstOrder (FirstOrderInterpretation)
open RePPL.Inference.ADEV.Requests.Directional
open RePPL.Inference.ADEV.Dual.Admissibility
open RePPL.Inference.ADEV.Reverse.Request

/-! ### Open-ball validity (`ValidBall`) -/

/-- The valid set contains a sup-norm coordinate ball around `point`. -/
def ValidBall {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop)
    (point : ty.denote base) : Prop :=
  ∃ radius, lt zero radius ∧
    ∀ coordinates, FiniteVector.ball (euclidean.flatten point) radius coordinates →
      valid (euclidean.unflatten coordinates)

/-- Every valid point has an open coordinate ball of valid points around it. -/
def ValidBalls {ty : Ty} (euclidean : Euclidean ty) (valid : ty.denote base → Prop) : Prop :=
  ∀ point : { point // valid point }, ValidBall euclidean valid point.val

/-- Projecting the left block of a concatenated ball keeps the same radius. -/
theorem ball_leftVector {left right : Nat} {center nearby : carrier (left + right)}
    {radius : selection.Carrier} (inside : FiniteVector.ball center radius nearby) :
    FiniteVector.ball (leftVector center) radius (leftVector nearby) :=
  fun coordinate => inside (Fin.castAdd right coordinate)

/-- Projecting the right block of a concatenated ball keeps the same radius. -/
theorem ball_rightVector {left right : Nat} {center nearby : carrier (left + right)}
    {radius : selection.Carrier} (inside : FiniteVector.ball center radius nearby) :
    FiniteVector.ball (rightVector center) radius (rightVector nearby) :=
  fun coordinate => inside (Fin.natAdd left coordinate)

/-- Projecting a single entry's block of a concatenated ball keeps the same radius. -/
theorem ball_blockAt {α : Type} [DecidableEq α] {width : Nat} :
    (entries : List α) → {center nearby : carrier (blocksWidth width entries)} →
      {radius : selection.Carrier} → lt zero radius →
      FiniteVector.ball center radius nearby → (wanted : α) →
      FiniteVector.ball (blockAt entries center wanted) radius (blockAt entries nearby wanted)
  | [], _, _, radius, positive, _, _ => fun _ => by
      show lt (abs (sub zero zero)) radius
      rw [sub_self, abs_zero]
      exact positive
  | entry :: rest, center, nearby, radius, positive, inside, wanted => by
      by_cases same : entry = wanted
      · subst same
        simp only [blockAt, ↓reduceIte]
        exact ball_leftVector inside
      · simp only [blockAt, same, ↓reduceIte]
        exact ball_blockAt rest positive (ball_rightVector inside) wanted

/-- Taking a smaller positive radius preserves coordinate ball membership. -/
theorem ball_shrink {dimension : Nat} {center nearby : carrier dimension}
    {small large : selection.Carrier} (ordered : le small large)
    (inside : FiniteVector.ball center small nearby) :
    FiniteVector.ball center large nearby :=
  fun coordinate => lt_of_lt_of_le (inside coordinate) ordered

namespace ValidBall

/-- Any everywhere-true validity predicate has an open ball at every point. -/
@[trust_claim] theorem of_forall {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} (everywhere : ∀ point, valid point)
    (point : ty.denote base) : ValidBall euclidean valid point :=
  ⟨one, one_positive, fun coordinates _ => everywhere (euclidean.unflatten coordinates)⟩

/-- Monotonicity of `ValidBall` in the validity predicate. -/
@[trust_claim] theorem mono {ty : Ty} {euclidean : Euclidean ty}
    {first second : ty.denote base → Prop} (imp : ∀ point, first point → second point)
    {point : ty.denote base} (ball : ValidBall euclidean first point) :
    ValidBall euclidean second point := by
  obtain ⟨radius, positive, inside⟩ := ball
  exact ⟨radius, positive, fun coordinates near => imp _ (inside coordinates near)⟩

/-- Finite intersection of two open valid sets. -/
@[trust_claim] theorem and {ty : Ty} {euclidean : Euclidean ty}
    {first second : ty.denote base → Prop} {point : ty.denote base}
    (left : ValidBall euclidean first point) (right : ValidBall euclidean second point) :
    ValidBall euclidean (fun x => first x ∧ second x) point := by
  obtain ⟨r1, p1, in1⟩ := left
  obtain ⟨r2, p2, in2⟩ := right
  obtain ⟨r, pr, le1, le2⟩ := small_positive p1 p2
  exact ⟨r, pr, fun coords near =>
    ⟨in1 coords (ball_shrink le1 near), in2 coords (ball_shrink le2 near)⟩⟩

/-- Strict lower bound `c < x` on a scalar parameter is open. -/
@[trust_claim] theorem gtConst (bound : selection.Carrier) {point : (ty% ℝ).denote base}
    (above : lt bound point.val) :
    ValidBall .real (fun x => lt bound x.val) point := by
  refine ⟨sub point.val bound, by real_grind, fun coords near => ?_⟩
  have close := near ⟨0, Nat.zero_lt_one⟩
  change lt (abs (sub (coords ⟨0, Nat.zero_lt_one⟩) point.val)) (sub point.val bound) at close
  have lower := (abs_lt.mp close).1
  change lt bound (coords ⟨0, Nat.zero_lt_one⟩)
  real_grind

/-- Strict upper bound `x < c` on a scalar parameter is open. -/
@[trust_claim] theorem ltConst (bound : selection.Carrier) {point : (ty% ℝ).denote base}
    (below : lt point.val bound) :
    ValidBall .real (fun x => lt x.val bound) point := by
  refine ⟨sub bound point.val, by real_grind, fun coords near => ?_⟩
  have close := near ⟨0, Nat.zero_lt_one⟩
  change lt (abs (sub (coords ⟨0, Nat.zero_lt_one⟩) point.val)) (sub bound point.val) at close
  have upper := (abs_lt.mp close).2
  change lt (coords ⟨0, Nat.zero_lt_one⟩) bound
  real_grind

/-- Strict positivity `0 < x` on a scalar parameter is open. -/
@[trust_claim] theorem positive {point : (ty% ℝ).denote base} (pos : lt zero point.val) :
    ValidBall .real (fun x => lt zero x.val) point :=
  gtConst zero pos

/-- An open interval `lo < x ∧ x < hi` on a scalar parameter is open. -/
@[trust_claim] theorem openInterval (lo hi : selection.Carrier) {point : (ty% ℝ).denote base}
    (inside : lt lo point.val ∧ lt point.val hi) :
    ValidBall .real (fun x => lt lo x.val ∧ lt x.val hi) point :=
  and (gtConst lo inside.1) (ltConst hi inside.2)

/-- Lift an open valid set on the first factor of a product parameter. -/
@[trust_claim] theorem left {l r : Ty} {eL : Euclidean l} {eR : Euclidean r}
    {valid : l.denote base → Prop} {point : (ty% l × r).denote base}
    (ball : ValidBall eL valid point.1) :
    ValidBall (.product eL eR) (fun pair => valid pair.1) point := by
  obtain ⟨radius, positive, inside⟩ := ball
  refine ⟨radius, positive, fun coords near => ?_⟩
  have projected := ball_leftVector near
  rw [show leftVector (Euclidean.flatten (.product eL eR) point) = eL.flatten point.1 from
    leftVector_pairVector _ _] at projected
  exact inside (leftVector coords) projected

/-- Lift an open valid set on the second factor of a product parameter. -/
@[trust_claim] theorem right {l r : Ty} {eL : Euclidean l} {eR : Euclidean r}
    {valid : r.denote base → Prop} {point : (ty% l × r).denote base}
    (ball : ValidBall eR valid point.2) :
    ValidBall (.product eL eR) (fun pair => valid pair.2) point := by
  obtain ⟨radius, positive, inside⟩ := ball
  refine ⟨radius, positive, fun coords near => ?_⟩
  have projected := ball_rightVector near
  rw [show rightVector (Euclidean.flatten (.product eL eR) point) = eR.flatten point.2 from
    rightVector_pairVector _ _] at projected
  exact inside (rightVector coords) projected

/-- Lift an open valid set at one lane of a tensor parameter. -/
@[trust_claim] theorem tensorAt {shape : Shape} {elem : Ty} {eE : Euclidean elem}
    (index : Shape.Index shape) {valid : elem.denote base → Prop}
    {point : (Ty.tensor shape elem).denote base}
    (ball : ValidBall eE valid (point index)) :
    ValidBall (.tensor shape eE) (fun tensor => valid (tensor index)) point := by
  obtain ⟨radius, positive, inside⟩ := ball
  refine ⟨radius, positive, fun coords near => ?_⟩
  have projected := ball_blockAt (Shape.enumerate shape) positive near index
  rw [show blockAt (Shape.enumerate shape) (Euclidean.flatten (.tensor shape eE) point) index =
      eE.flatten (point index) from
    blockAt_blocksVector _ _ index (Shape.mem_enumerate shape index)] at projected
  exact inside _ projected

/-- Lift an open valid set uniformly across every lane of a tensor parameter. -/
@[trust_claim] theorem tensorAll {shape : Shape} {elem : Ty} {eE : Euclidean elem}
    {valid : elem.denote base → Prop} {point : (Ty.tensor shape elem).denote base}
    (each : ∀ index, ValidBall eE valid (point index)) :
    ValidBall (.tensor shape eE) (fun tensor => ∀ index, valid (tensor index)) point := by
  have listIntersect : ∀ (indices : List (Shape.Index shape)),
      ∃ radius, lt zero radius ∧
        ∀ coordinates, FiniteVector.ball (Euclidean.flatten (.tensor shape eE) point) radius coordinates →
          ∀ index, index ∈ indices →
            valid (Euclidean.unflatten (.tensor shape eE) coordinates index) := by
    intro indices
    induction indices with
    | nil => exact ⟨one, one_positive, fun _ _ _ mem => nomatch mem⟩
    | cons head rest ih =>
        obtain ⟨r1, p1, in1⟩ := tensorAt head (each head)
        obtain ⟨r2, p2, in2⟩ := ih
        obtain ⟨r, pr, le1, le2⟩ := small_positive p1 p2
        refine ⟨r, pr, fun coords near index mem => ?_⟩
        rcases List.mem_cons.mp mem with same | inRest
        · subst same
          exact in1 coords (ball_shrink le1 near)
        · exact in2 coords (ball_shrink le2 near) index inRest
  obtain ⟨radius, positive, inside⟩ := listIntersect (Shape.enumerate shape)
  exact ⟨radius, positive, fun coords near index =>
    inside coords near index (Shape.mem_enumerate shape index)⟩

/-- Every open coordinate ball supplies a directional neighborhood. -/
@[trust_claim] theorem toDirectionalNeighborhood {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} {point : ty.denote base}
    (ball : ValidBall euclidean valid point) :
    DirectionalNeighborhood euclidean valid point := by
  obtain ⟨radius, positive, inside⟩ := ball
  exact DirectionalNeighborhood.of_ball positive inside

end ValidBall

namespace ValidBalls

/-- Every open valid domain supplies directional neighborhoods at every valid point. -/
@[trust_claim] theorem toNeighborhoods {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} (balls : ValidBalls euclidean valid) :
    ∀ point : { point // valid point }, DirectionalNeighborhood euclidean valid point.val :=
  fun point => (balls point).toDirectionalNeighborhood

/-- Everywhere-true validity predicates have open balls everywhere. -/
@[trust_claim] theorem of_forall {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop} (everywhere : ∀ point, valid point) :
    ValidBalls euclidean valid :=
  fun point => ValidBall.of_forall everywhere point.val

/-- Intersection of two open valid domains. -/
@[trust_claim] theorem and {ty : Ty} {euclidean : Euclidean ty}
    {first second : ty.denote base → Prop}
    (left : ValidBalls euclidean first) (right : ValidBalls euclidean second) :
    ValidBalls euclidean (fun x => first x ∧ second x) :=
  fun point => ValidBall.and (left ⟨point.val, point.property.1⟩) (right ⟨point.val, point.property.2⟩)

/-- Strict lower bound `c < x` on a scalar parameter is an open valid domain. -/
@[trust_claim] theorem gtConst (bound : selection.Carrier) :
    ValidBalls .real (fun x => lt bound x.val) :=
  fun point => ValidBall.gtConst bound point.property

/-- Strict upper bound `x < c` on a scalar parameter is an open valid domain. -/
@[trust_claim] theorem ltConst (bound : selection.Carrier) :
    ValidBalls .real (fun x => lt x.val bound) :=
  fun point => ValidBall.ltConst bound point.property

/-- Strict positivity `0 < x` on a scalar parameter is an open valid domain. -/
@[trust_claim] theorem positive : ValidBalls .real (fun x => lt zero x.val) :=
  fun point => ValidBall.positive point.property

/-- An open interval `lo < x ∧ x < hi` on a scalar parameter is an open valid domain. -/
@[trust_claim] theorem openInterval (lo hi : selection.Carrier) :
    ValidBalls .real (fun x => lt lo x.val ∧ lt x.val hi) :=
  fun point => ValidBall.openInterval lo hi point.property

/-- Lift an open valid domain onto the first factor of a product parameter. -/
@[trust_claim] theorem left {l r : Ty} {eL : Euclidean l} {eR : Euclidean r}
    {valid : l.denote base → Prop} (balls : ValidBalls eL valid) :
    ValidBalls (.product eL eR) (fun pair => valid pair.1) :=
  fun point => ValidBall.left (balls ⟨point.val.1, point.property⟩)

/-- Lift an open valid domain onto the second factor of a product parameter. -/
@[trust_claim] theorem right {l r : Ty} {eL : Euclidean l} {eR : Euclidean r}
    {valid : r.denote base → Prop} (balls : ValidBalls eR valid) :
    ValidBalls (.product eL eR) (fun pair => valid pair.2) :=
  fun point => ValidBall.right (balls ⟨point.val.2, point.property⟩)

/-- Lift an open valid domain uniformly across every lane of a tensor parameter. -/
@[trust_claim] theorem tensorAll {shape : Shape} {elem : Ty} {eE : Euclidean elem}
    {valid : elem.denote base → Prop} (balls : ValidBalls eE valid) :
    ValidBalls (.tensor shape eE) (fun tensor => ∀ index, valid (tensor index)) :=
  fun point => ValidBall.tensorAll fun index => balls ⟨point.val index, point.property index⟩

end ValidBalls

/-- Directional neighborhood for a strict lower bound `c < x`. -/
@[trust_claim] theorem directionalNeighborhood_gtConst (bound : selection.Carrier)
    {point : (ty% ℝ).denote base} (above : lt bound point.val) :
    DirectionalNeighborhood .real (fun x => lt bound x.val) point :=
  (ValidBall.gtConst bound above).toDirectionalNeighborhood

/-- Directional neighborhood for a strict upper bound `x < c`. -/
@[trust_claim] theorem directionalNeighborhood_ltConst (bound : selection.Carrier)
    {point : (ty% ℝ).denote base} (below : lt point.val bound) :
    DirectionalNeighborhood .real (fun x => lt x.val bound) point :=
  (ValidBall.ltConst bound below).toDirectionalNeighborhood

/-- Directional neighborhood for an open interval `lo < x ∧ x < hi`. -/
@[trust_claim] theorem directionalNeighborhood_openInterval (lo hi : selection.Carrier)
    {point : (ty% ℝ).denote base} (inside : lt lo point.val ∧ lt point.val hi) :
    DirectionalNeighborhood .real (fun x => lt lo x.val ∧ lt x.val hi) point :=
  (ValidBall.openInterval lo hi inside).toDirectionalNeighborhood

/-- Directional neighborhood lifted uniformly across every lane of a tensor. -/
@[trust_claim] theorem directionalNeighborhood_tensorAll {shape : Shape} {elem : Ty}
    {eE : Euclidean elem} {valid : elem.denote base → Prop}
    {point : (Ty.tensor shape elem).denote base}
    (each : ∀ index, ValidBall eE valid (point index)) :
    DirectionalNeighborhood (.tensor shape eE) (fun tensor => ∀ index, valid (tensor index)) point :=
  (ValidBall.tensorAll each).toDirectionalNeighborhood

/-! ### Compositional positivity, nonnegativity, and admissibility -/

/-- A pure real-valued expression is strictly positive at every environment. -/
def PosVal {context : Ctx} {domain : Domain} (value : Val context (.real domain))
    (pure : Pure value) : Prop :=
  ∀ env : Env base context, lt zero (value.eval base pure env).val

/-- A pure real-valued expression is nonnegative at every environment. -/
def NonnegVal {context : Ctx} {domain : Domain} (value : Val context (.real domain))
    (pure : Pure value) : Prop :=
  ∀ env : Env base context, le zero (value.eval base pure env).val

/-- Every strictly positive expression is nonnegative. -/
theorem NonnegVal.of_pos {context : Ctx} {domain : Domain} {value : Val context (.real domain)}
    {pure : Pure value} (pos : PosVal value pure) : NonnegVal value pure :=
  fun env => le_of_lt (pos env)

/-- Every strictly positive expression is nonzero everywhere. -/
theorem PosVal.ne_zero {context : Ctx} {domain : Domain} {value : Val context (.real domain)}
    {pure : Pure value} (pos : PosVal value pure) (env : Env base context) :
    (value.eval base pure env).val ≠ zero :=
  nonzero_of_positive (pos env)

/-- Every positive-domain expression is strictly positive. -/
theorem PosVal.of_positive {context : Ctx} (value : Val context (.real .positive))
    (pure : Pure value) : PosVal value pure :=
  fun env => (value.eval base pure env).property

/-- Every nonnegative-domain expression is nonnegative. -/
theorem NonnegVal.of_nonneg {context : Ctx} (value : Val context (.real .nonneg))
    (pure : Pure value) : NonnegVal value pure :=
  fun env => (value.eval base pure env).property

/-- Every unit-interval expression is nonnegative. -/
theorem NonnegVal.of_unitInterval {context : Ctx} (value : Val context (.real .unitInterval))
    (pure : Pure value) : NonnegVal value pure :=
  fun env => (value.eval base pure env).property.1

/-- A positive rational literal is `PosVal`. -/
theorem PosVal.rat {context : Ctx} {domain : Domain}
    (q : Domain.RatIn domain) (hq : (0 : Rat) < q.val) :
    PosVal (Phrase.rat (context := context) domain q) rfl := fun _ => by
  simp only [phrase_eval, LiteralForm.denote]
  change lt zero (selection.ofRat q.val)
  rw [← ofRat_zero]
  exact (ofRat_lt_iff 0 q.val).mpr hq

/-- A nonnegative rational literal is `NonnegVal`. -/
theorem NonnegVal.rat {context : Ctx} {domain : Domain}
    (q : Domain.RatIn domain) (hq : (0 : Rat) ≤ q.val) :
    NonnegVal (Phrase.rat (context := context) domain q) rfl := fun _ => by
  simp only [phrase_eval, LiteralForm.denote]
  change le zero (selection.ofRat q.val)
  rw [← ofRat_zero]
  exact (ofRat_le_iff 0 q.val).mpr hq

/-- `π` is strictly positive. -/
theorem PosVal.pi {context : Ctx} : PosVal (Phrase.nullary (context := context) .pi) rfl :=
  fun _ => by
    simp only [phrase_eval, NullaryOp.eval]
    exact Probability.Analysis.pi_positive

/-- `exp x` is strictly positive. -/
theorem PosVal.exp {context : Ctx} {x : Val context (.real .all)} {pure : Pure x} :
    PosVal (Phrase.unary .exp x) pure :=
  fun env => (Phrase.eval base (Phrase.unary .exp x) pure env).property

/-- `widen` preserves `PosVal`. -/
theorem PosVal.widen {context : Ctx} {d e : Domain} (leD : d ≤ e)
    {x : Val context (.real d)} {pure : Pure x} (pos : PosVal x pure) :
    PosVal (Phrase.unary (.widen leD) x) pure := fun env => by
  simp only [phrase_eval, UnaryOp.eval]
  exact pos env

/-- `widen` preserves `NonnegVal`. -/
theorem NonnegVal.widen {context : Ctx} {d e : Domain} (leD : d ≤ e)
    {x : Val context (.real d)} {pure : Pure x} (nonneg : NonnegVal x pure) :
    NonnegVal (Phrase.unary (.widen leD) x) pure := fun env => by
  simp only [phrase_eval, UnaryOp.eval]
  exact nonneg env

/-- `clamp` (`toNNReal`) preserves `PosVal` when its input is strictly positive. -/
theorem PosVal.clamp_of_pos {context : Ctx} {x : Val context (.real .all)} {pure : Pure x}
    (pos : PosVal x pure) : PosVal (Phrase.unary .clamp x) pure := fun env => by
  simp only [phrase_eval, UnaryOp.eval]
  change lt zero (NNReal.toReal (NNReal.ofReal (x.eval base pure env).val))
  rw [NNReal.toReal_ofReal (le_of_lt (pos env))]
  exact pos env

/-- `sqrt` on a strictly positive nonnegative expression is strictly positive. -/
theorem PosVal.sqrt_nonneg {context : Ctx} {x : Val context (.real .nonneg)} {pure : Pure x}
    (pos : PosVal x pure) : PosVal (Phrase.unary (.sqrt (d := .nonneg) (r := .nonneg) rfl) x) pure :=
  fun env => by
    simp only [phrase_eval, UnaryOp.eval]
    change lt zero (Domain.realSqrt (x.eval base pure env).val)
    unfold Domain.realSqrt
    refine Probability.Analysis.sqrt_positive _ ?_
    change lt zero (NNReal.toReal (NNReal.ofReal (x.eval base pure env).val))
    rw [NNReal.toReal_ofReal (le_of_lt (pos env))]
    exact pos env

/-- The square `x * x` of any real expression is nonnegative. -/
theorem NonnegVal.mul_self {context : Ctx} {d r : Domain} {row : Domain.mulRow d d = some r}
    {x : Val context (.real d)} {pure : Pure x} :
    NonnegVal (Phrase.binary (.mul row) x x) (Bool.and_eq_true_iff.mpr ⟨pure, pure⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  exact mul_self_nonnegative _

/-- Sum of two nonnegative expressions is nonnegative. -/
theorem NonnegVal.add {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : NonnegVal x px) (hy : NonnegVal y py) :
    NonnegVal (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  exact add_nonnegative (hx env) (hy env)

/-- Sum of a nonnegative and a strictly positive expression is strictly positive. -/
theorem PosVal.add_nonneg_pos {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : NonnegVal x px) (hy : PosVal y py) :
    PosVal (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  have h1 := hx env
  have h2 := hy env
  change lt zero (Dedekind.add (x.eval base px env).val (y.eval base py env).val)
  real_grind

/-- Sum of a strictly positive and a nonnegative expression is strictly positive. -/
theorem PosVal.add_pos_nonneg {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : PosVal x px) (hy : NonnegVal y py) :
    PosVal (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  have h1 := hx env
  have h2 := hy env
  change lt zero (Dedekind.add (x.eval base px env).val (y.eval base py env).val)
  real_grind

/-- Product of two nonnegative expressions is nonnegative. -/
theorem NonnegVal.mul {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : NonnegVal x px) (hy : NonnegVal y py) :
    NonnegVal (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  exact mul_nonnegative (hx env) (hy env)

/-- Product of two strictly positive expressions is strictly positive. -/
theorem PosVal.mul {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : PosVal x px) (hy : PosVal y py) :
    PosVal (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  exact mul_positive (hx env) (hy env)

/-- Division of a nonnegative expression by a strictly positive one is nonnegative. -/
theorem NonnegVal.div {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : NonnegVal x px) (hy : PosVal y py) :
    NonnegVal (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  exact mul_nonnegative (hx env) (le_of_lt (inverse_of_positive_positive (hy env)))

/-- Division of a strictly positive expression by a strictly positive one is strictly positive. -/
theorem PosVal.div {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : PosVal x px) (hy : PosVal y py) :
    PosVal (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun env => by
  simp only [phrase_eval, BinaryOp.eval]
  exact div_positive (hx env) (hy env)

private theorem foldr_add_nonneg {ι : Type} {f : ι → selection.Carrier}
    (each : ∀ i, le zero (f i)) : (xs : List ι) →
    le zero (xs.foldr (fun i acc => Dedekind.add (f i) acc) (base.rat 0))
  | [] => by
      change le zero (selection.ofRat 0)
      rw [ofRat_zero]
      exact le_refl zero
  | x :: xs => add_nonnegative (each x) (foldr_add_nonneg each xs)

private theorem foldr_add_pos {ι : Type} {f : ι → selection.Carrier}
    (each : ∀ i, lt zero (f i)) : (xs : List ι) → xs ≠ [] →
    lt zero (xs.foldr (fun i acc => Dedekind.add (f i) acc) (base.rat 0))
  | [], h => absurd rfl h
  | x :: xs, _ => by
      have h1 := each x
      have h2 := foldr_add_nonneg (fun i => le_of_lt (each i)) xs
      show lt zero (Dedekind.add (f x) (xs.foldr (fun i acc => Dedekind.add (f i) acc) (base.rat 0)))
      real_grind

/-- Sum reduction of a tensor of nonnegative reals is nonnegative. -/
theorem NonnegVal.reduce_sum {context : Ctx} {shape : Shape} {d : Domain}
    {row : Domain.numericRow d = true}
    {tensor : Val context (.tensor shape (.real d))} {pure : Pure tensor}
    (each : ∀ env index, le zero ((tensor.eval base pure env) index).val) :
    NonnegVal (Phrase.reduce .sum (.real d row) tensor) pure := fun env => by
  simp only [phrase_eval, Base.reduce]
  change le zero (base.reduceAt .sum d row (tensor.eval base pure env)).val
  rw [reduceAt_val]
  exact foldr_add_nonneg (each env) (Shape.enumerate shape)

/-- Sum reduction of a non-empty tensor of strictly positive reals is strictly positive. -/
theorem PosVal.reduce_sum {context : Ctx} {shape : Shape} {d : Domain}
    {row : Domain.numericRow d = true}
    {tensor : Val context (.tensor shape (.real d))} {pure : Pure tensor}
    (nonempty : Shape.enumerate shape ≠ [])
    (each : ∀ env index, lt zero ((tensor.eval base pure env) index).val) :
    PosVal (Phrase.reduce .sum (.real d row) tensor) pure := fun env => by
  simp only [phrase_eval, Base.reduce]
  change lt zero (base.reduceAt .sum d row (tensor.eval base pure env)).val
  rw [reduceAt_val]
  exact foldr_add_pos (each env) (Shape.enumerate shape) nonempty

/-- `recompute` preserves `PosVal`. -/
theorem PosVal.recompute {context : Ctx} {d : Domain} {x : Val context (.real d)}
    {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (pos : PosVal x (pure_of_recompute fullPure)) :
    PosVal (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure :=
  fun env => by rw [recompute_eval]; exact pos env

/-- `recompute` preserves `NonnegVal`. -/
theorem NonnegVal.recompute {context : Ctx} {d : Domain} {x : Val context (.real d)}
    {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (nonneg : NonnegVal x (pure_of_recompute fullPure)) :
    NonnegVal (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure :=
  fun env => by rw [recompute_eval]; exact nonneg env

/-- `app (lam body) rhs` (`letIn`) preserves `NonnegVal` when the body is `NonnegVal`. -/
theorem NonnegVal.letIn {context : Ctx} {bound : Ty} {d : Domain}
    {rhs : Val context bound} {body : Val (bound :: context) (.real d)}
    {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)} {bodyPure : Pure body}
    (hBody : NonnegVal body bodyPure) :
    NonnegVal (Phrase.app (Phrase.lam body) rhs) fullPure := fun env => by
  have rhsPure : Pure rhs := (Bool.and_eq_true_iff.mp fullPure).2
  simp only [phrase_eval]
  exact hBody (Ty.share base bound (rhs.eval base rhsPure env), env)

/-- `app (lam body) rhs` (`letIn`) preserves `PosVal` when the body is `PosVal`. -/
theorem PosVal.letIn {context : Ctx} {bound : Ty} {d : Domain}
    {rhs : Val context bound} {body : Val (bound :: context) (.real d)}
    {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)} {bodyPure : Pure body}
    (hBody : PosVal body bodyPure) :
    PosVal (Phrase.app (Phrase.lam body) rhs) fullPure := fun env => by
  have rhsPure : Pure rhs := (Bool.and_eq_true_iff.mp fullPure).2
  simp only [phrase_eval]
  exact hBody (Ty.share base bound (rhs.eval base rhsPure env), env)

/-- Conditional `ite` preserves `PosVal` when both branches are `PosVal`. -/
theorem PosVal.ite {context : Ctx} {d : Domain}
    {c : Val context .bool} {t f : Val context (.real d)}
    {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (ht : PosVal t pt) (hf : PosVal f pf) :
    PosVal (Phrase.ite c t f) (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) := by
  intro env
  simp only [phrase_eval]
  cases c.eval base pc env
  · exact hf env
  · exact ht env

/-- Conditional `ite` preserves `NonnegVal` when both branches are `NonnegVal`. -/
theorem NonnegVal.ite {context : Ctx} {d : Domain}
    {c : Val context .bool} {t f : Val context (.real d)}
    {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (ht : NonnegVal t pt) (hf : NonnegVal f pf) :
    NonnegVal (Phrase.ite c t f) (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) := by
  intro env
  simp only [phrase_eval]
  cases c.eval base pc env
  · exact hf env
  · exact ht env

/-- Renaming preserves `PosVal`. -/
theorem PosVal.rename {src tgt : Ctx} {d : Domain} (ρ : Renaming src tgt)
    {x : Val src (.real d)} {px : Pure x} (hx : PosVal x px) :
    PosVal (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) := fun env => by
  rw [Phrase.eval_rename]
  exact hx (ρ.eval base env)

/-- Renaming preserves `NonnegVal`. -/
theorem NonnegVal.rename {src tgt : Ctx} {d : Domain} (ρ : Renaming src tgt)
    {x : Val src (.real d)} {px : Pure x} (hx : NonnegVal x px) :
    NonnegVal (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) := fun env => by
  rw [Phrase.eval_rename]
  exact hx (ρ.eval base env)

/-- A tabulated tensor whose body is `PosVal` is strictly positive at every lane. -/
theorem PosVal.tabulate_all {context : Ctx} {shape : Shape} {d : Domain}
    {body : Val (.index shape :: context) (.real d)} {pbody : Pure body}
    (hBody : PosVal body pbody) :
    ∀ (env : Env base context) (index : Shape.Index shape),
      lt zero ((Phrase.tabulate body).eval base pbody env index).val :=
  fun env idx => by simp only [phrase_eval]; exact hBody (idx, env)

/-- A tabulated tensor whose body is `NonnegVal` is nonnegative at every lane. -/
theorem NonnegVal.tabulate_all {context : Ctx} {shape : Shape} {d : Domain}
    {body : Val (.index shape :: context) (.real d)} {pbody : Pure body}
    (hBody : NonnegVal body pbody) :
    ∀ (env : Env base context) (index : Shape.Index shape),
      le zero ((Phrase.tabulate body).eval base pbody env index).val :=
  fun env idx => by simp only [phrase_eval]; exact hBody (idx, env)

/-- Indexing a lane-wise positive tensor yields a `PosVal`. -/
theorem PosVal.tensorIndex_of_all {context : Ctx} {shape : Shape} {d : Domain}
    {tensor : Val context (.tensor shape (.real d))} {index : Val context (.index shape)}
    {pt : Pure tensor} {pi : Pure index}
    (hAll : ∀ env idx, lt zero ((tensor.eval base pt env) idx).val) :
    PosVal (Phrase.tensorIndex tensor index) (Bool.and_eq_true_iff.mpr ⟨pt, pi⟩) := fun env => by
  simp only [phrase_eval]
  exact hAll env (index.eval base pi env)

/-- Indexing a lane-wise nonnegative tensor yields a `NonnegVal`. -/
theorem NonnegVal.tensorIndex_of_all {context : Ctx} {shape : Shape} {d : Domain}
    {tensor : Val context (.tensor shape (.real d))} {index : Val context (.index shape)}
    {pt : Pure tensor} {pi : Pure index}
    (hAll : ∀ env idx, le zero ((tensor.eval base pt env) idx).val) :
    NonnegVal (Phrase.tensorIndex tensor index) (Bool.and_eq_true_iff.mpr ⟨pt, pi⟩) := fun env => by
  simp only [phrase_eval]
  exact hAll env (index.eval base pi env)

/-- Contraction of two lane-wise nonnegative tensors is lane-wise nonnegative. -/
theorem NonnegVal.dotGeneral_all {context : Ctx} {lhsShape rhsShape outShape : Shape} {d : Domain}
    {spec : DotGeneralSpec} {row : Domain.numericRow d = true}
    {valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)}
    {lhs : Val context (.tensor lhsShape (.real d))}
    {rhs : Val context (.tensor rhsShape (.real d))}
    {pl : Pure lhs} {pr : Pure rhs}
    (hl : ∀ env idx, le zero ((lhs.eval base pl env) idx).val)
    (hr : ∀ env idx, le zero ((rhs.eval base pr env) idx).val) :
    ∀ env outIdx,
      le zero (((Phrase.dotGeneral spec (.real d row) valid lhs rhs).eval base
        (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) env) outIdx).val := fun env outIdx => by
  simp only [phrase_eval, Base.dotGeneral]
  unfold Base.dotGeneralAt
  rw [reduceAt_val]
  exact foldr_add_nonneg (fun kIdx => mul_nonnegative (hl env _) (hr env _)) _

/-- Positive admissible weights satisfy `CategoricalSupport` on any domain. -/
@[trust_claim] theorem categoricalSupport_of_pos {context : Ctx} {count : Nat} [NeZero count]
    {domain : Env base context → Prop}
    {weights : context ⊢ ℝ≥0^[count]} {pure : Pure weights}
    (admissible : ∀ env, Admissible .two weights pure env)
    (each : ∀ env index, lt zero ((weights.eval base pure env) index).val) :
    RePPL.Inference.ADEV.Rules.AlongRelated (side := .two) context domain fun curve _ =>
      RePPL.Inference.ADEV.Rules.Score.CategoricalSupport .two weights pure curve := by
  intro curve _ _ _
  refine ⟨admissible (curve zero), ?_, fun index => Or.inl (each (curve zero) index)⟩
  have hNonempty : Shape.enumerate [count] ≠ [] := (Carrier.Lanes.indexLanes count).nonempty
  have go : ∀ (xs : List (Shape.Index [count])), xs ≠ [] →
      lt zero (NNReal.additiveLaws.listSum (xs.map (weights.eval base pure (curve zero)))).toReal := by
    intro xs hne
    induction xs with
    | nil => exact absurd rfl hne
    | cons lane rest _ =>
        have h1 := each (curve zero) lane
        have h2 : le zero (NNReal.additiveLaws.listSum (rest.map (weights.eval base pure (curve zero)))).toReal :=
          (NNReal.additiveLaws.listSum (rest.map (weights.eval base pure (curve zero)))).property
        show lt zero (NNReal.add (weights.eval base pure (curve zero) lane)
          (NNReal.additiveLaws.listSum (rest.map (weights.eval base pure (curve zero))))).toReal
        rw [NNReal.toReal_add]
        have h1' : lt zero (NNReal.toReal (weights.eval base pure (curve zero) lane)) := h1
        real_grind
  exact go (Shape.enumerate [count]) hNonempty

/-! ### Compositional Fréchet differentiability (`ScalarDiffAt` & `DenoteDiffAt`) -/

/-- A scalar function on `FiniteVector.carrier d` is Fréchet differentiable at `point`. -/
def ScalarDiffAt {d : Nat} (f : carrier d → selection.Carrier) (point : carrier d) : Prop :=
  ∃ derivative : BoundedLinear d 1,
    HasFrechetDerivative (fun coords _ => f coords) point derivative

/-- The zero bounded linear map. -/
noncomputable def zeroLinear (source target : Nat) : BoundedLinear source target where
  map := fun _ => zeroVector target
  additive := fun _ _ => funext fun _ => (add_zero zero).symm
  homogeneous := fun s _ => funext fun _ => (mul_zero s).symm
  bound := zero
  boundNonnegative := le_refl zero
  bounded := fun value => by
    rw [zero_mul]
    exact supNorm_le (le_refl zero) fun _ => by
      show le (abs zero) zero
      rw [abs_zero]
      exact le_refl zero

/-- The negation of a bounded linear map. -/
noncomputable def negLinear {source target : Nat} (L : BoundedLinear source target) :
    BoundedLinear source target where
  map := fun v i => neg (L.map v i)
  additive := fun a b => funext fun i => by
    show neg (L.map (addVector a b) i) = add (neg (L.map a i)) (neg (L.map b i))
    rw [L.additive]
    simp only [addVector]
    real_grind
  homogeneous := fun s v => funext fun i => by
    show neg (L.map (scaleVector s v) i) = mul s (neg (L.map v i))
    rw [L.homogeneous]
    simp only [scaleVector]
    real_grind
  bound := L.bound
  boundNonnegative := L.boundNonnegative
  bounded := fun v => supNorm_le (mul_nonnegative L.boundNonnegative (supNorm_nonnegative v))
    fun i => by
      show le (abs (neg (L.map v i))) (mul L.bound (supNorm v))
      rw [abs_neg]
      exact le_trans (coordinate_le_supNorm (L.map v) i) (L.bounded v)

/-- The pointwise sum of two bounded linear maps. -/
noncomputable def addLinear {source target : Nat}
    (L1 L2 : BoundedLinear source target) : BoundedLinear source target where
  map := fun v => addVector (L1.map v) (L2.map v)
  additive := fun a b => funext fun i => by
    rw [L1.additive, L2.additive]
    simp only [addVector]
    real_grind
  homogeneous := fun s v => funext fun i => by
    rw [L1.homogeneous, L2.homogeneous]
    simp only [addVector, scaleVector]
    real_grind
  bound := add L1.bound L2.bound
  boundNonnegative := add_nonnegative L1.boundNonnegative L2.boundNonnegative
  bounded := fun v => by
    refine le_trans (supNorm_triangle (L1.map v) (L2.map v)) ?_
    have h := add_le_add (L1.bounded v) (L2.bounded v)
    have dist : add (mul L1.bound (supNorm v)) (mul L2.bound (supNorm v)) =
        mul (add L1.bound L2.bound) (supNorm v) := by real_grind
    rwa [dist] at h

/-- Scaling a bounded linear map by a constant scalar. -/
noncomputable def smulLinear {source target : Nat}
    (c : selection.Carrier) (L : BoundedLinear source target) : BoundedLinear source target where
  map := fun v => scaleVector c (L.map v)
  additive := fun a b => funext fun i => by
    rw [L.additive]
    simp only [addVector, scaleVector]
    real_grind
  homogeneous := fun s v => funext fun i => by
    rw [L.homogeneous]
    simp only [scaleVector]
    real_grind
  bound := mul (abs c) L.bound
  boundNonnegative := mul_nonnegative (abs_nonnegative c) L.boundNonnegative
  bounded := fun v => by
    rw [supNorm_scaleVector, mul_assoc]
    exact mul_le_mul_nonnegative_left (L.bounded v) (abs_nonnegative c)

/-- Extracting a single coordinate as a bounded linear map into `ℝ¹`. -/
noncomputable def coordLinear {d : Nat} (i : Fin d) : BoundedLinear d 1 where
  map := fun v _ => v i
  additive := fun _ _ => rfl
  homogeneous := fun _ _ => rfl
  bound := one
  boundNonnegative := le_of_lt one_positive
  bounded := fun v => by
    rw [one_mul]
    exact supNorm_le (supNorm_nonnegative v) fun _ => coordinate_le_supNorm v i

/-- Multiplying a 1D vector by a scalar slope `s`. -/
noncomputable def scale1Linear (slope : selection.Carrier) : BoundedLinear 1 1 where
  map := fun v _ => mul slope (v ⟨0, Nat.zero_lt_one⟩)
  additive := fun a b => funext fun _ => by simp only [addVector]; real_grind
  homogeneous := fun s v => funext fun _ => by simp only [scaleVector]; real_grind
  bound := abs slope
  boundNonnegative := abs_nonnegative slope
  bounded := fun v => supNorm_le (mul_nonnegative (abs_nonnegative slope) (supNorm_nonnegative v))
    fun _ => by
      show le (abs (mul slope (v ⟨0, Nat.zero_lt_one⟩))) (mul (abs slope) (supNorm v))
      rw [abs_mul]
      exact mul_le_mul_nonnegative_left (coordinate_le_supNorm v ⟨0, Nat.zero_lt_one⟩)
        (abs_nonnegative slope)

/-- Left block projection as a bounded linear map. -/
noncomputable def leftProjLinear (left right : Nat) :
    BoundedLinear (left + right) left where
  map := leftVector
  additive := fun _ _ => rfl
  homogeneous := fun _ _ => rfl
  bound := one
  boundNonnegative := le_of_lt one_positive
  bounded := fun v => by
    rw [one_mul]
    exact supNorm_le (supNorm_nonnegative v) fun i => coordinate_le_supNorm v (Fin.castAdd right i)

/-- Right block projection as a bounded linear map. -/
noncomputable def rightProjLinear (left right : Nat) :
    BoundedLinear (left + right) right where
  map := rightVector
  additive := fun _ _ => rfl
  homogeneous := fun _ _ => rfl
  bound := one
  boundNonnegative := le_of_lt one_positive
  bounded := fun v => by
    rw [one_mul]
    exact supNorm_le (supNorm_nonnegative v) fun i => coordinate_le_supNorm v (Fin.natAdd left i)

/-- Entry block projection as a bounded linear map. -/
noncomputable def blockProjLinear {α : Type} [DecidableEq α] {width : Nat} :
    (entries : List α) → (wanted : α) → BoundedLinear (blocksWidth width entries) width
  | [], _ => zeroLinear 0 width
  | entry :: rest, wanted =>
      if entry = wanted then
        leftProjLinear width (blocksWidth width rest)
      else
        (blockProjLinear rest wanted).compose
          (rightProjLinear width (blocksWidth width rest))

theorem blockProjLinear_apply {α : Type} [DecidableEq α] {width : Nat} :
    (entries : List α) → (wanted : α) → (v : carrier (blocksWidth width entries)) →
    (blockProjLinear entries wanted).map v = blockAt entries v wanted
  | [], _, _ => rfl
  | entry :: rest, wanted, v => by
      by_cases same : entry = wanted
      · subst same
        simp only [blockProjLinear, blockAt, ↓reduceIte, leftProjLinear]
      · simp only [blockProjLinear, blockAt, same, ↓reduceIte, BoundedLinear.compose,
          rightProjLinear]
        exact blockProjLinear_apply rest wanted (rightVector v)

/-- Any bounded linear map is its own Fréchet derivative at every point. -/
@[trust_claim] theorem hasFrechetDerivative_boundedLinear {source target : Nat}
    (L : BoundedLinear source target) (point : carrier source) :
    HasFrechetDerivative L.map point L := by
  intro epsilon positive
  refine ⟨one, one_positive, fun displacement _ => ?_⟩
  have cancel : subVector (subVector (L.map (addVector point displacement)) (L.map point))
      (L.map displacement) = zeroVector target := by
    rw [L.additive]
    funext i
    simp only [subVector, addVector, zeroVector]
    real_grind
  rw [cancel]
  have znorm : supNorm (zeroVector target) = zero :=
    le_antisymm (supNorm_le (le_refl zero) fun _ => by
      show le (abs zero) zero; rw [abs_zero]; exact le_refl zero) (supNorm_nonnegative _)
  rw [znorm]
  exact mul_nonnegative (le_of_lt positive) (supNorm_nonnegative displacement)

/-- `supNorm` of a 1-vector equals the absolute value of its sole coordinate. -/
theorem supNorm_one (v : carrier 1) : supNorm v = abs (v ⟨0, Nat.zero_lt_one⟩) := by
  refine le_antisymm (supNorm_le (abs_nonnegative _) fun i => ?_)
    (coordinate_le_supNorm v ⟨0, Nat.zero_lt_one⟩)
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  rw [hi]
  exact le_refl _

/-- Scalar Fréchet differentiability is preserved by local agreement on a ball. -/
@[trust_claim] theorem ScalarDiffAt.congr_near {d : Nat} {f g : carrier d → selection.Carrier}
    {point : carrier d} (agree : ∃ radius, lt zero radius ∧
      ∀ nearby, FiniteVector.ball point radius nearby → g nearby = f nearby)
    (diff : ScalarDiffAt f point) : ScalarDiffAt g point := by
  obtain ⟨L, hL⟩ := diff
  obtain ⟨r0, p0, hEq⟩ := agree
  have atPoint : g point = f point := hEq point fun i => by
    show lt (abs (sub (point i) (point i))) r0
    rw [sub_self, abs_zero]
    exact p0
  refine ⟨L, fun eps peps => ?_⟩
  obtain ⟨r1, p1, hClose⟩ := hL eps peps
  obtain ⟨r, pr, le0, le1⟩ := small_positive p0 p1
  refine ⟨r, pr, fun h hSmall => ?_⟩
  have near0 : FiniteVector.ball point r0 (addVector point h) := fun i => by
    show lt (abs (sub (add (point i) (h i)) (point i))) r0
    rw [add_sub_self]
    exact lt_of_le_of_lt (coordinate_le_supNorm h i) (lt_of_lt_of_le hSmall le0)
  have h1 := hClose h (lt_of_lt_of_le hSmall le1)
  have eqAt : g (addVector point h) = f (addVector point h) := hEq _ near0
  simpa only [eqAt, atPoint] using h1

/-- Scalar Fréchet differentiability respects pointwise equality. -/
theorem ScalarDiffAt.congr {d : Nat} {f g : carrier d → selection.Carrier} {point : carrier d}
    (eq : ∀ x, g x = f x) (diff : ScalarDiffAt f point) : ScalarDiffAt g point :=
  diff.congr_near ⟨one, one_positive, fun x _ => eq x⟩

/-- Constant scalar functions are Fréchet differentiable. -/
@[trust_claim] theorem ScalarDiffAt.const {d : Nat} (c : selection.Carrier) (point : carrier d) :
    ScalarDiffAt (fun _ => c) point := by
  refine ⟨zeroLinear d 1, fun eps peps => ⟨one, one_positive, fun h _ => ?_⟩⟩
  rw [supNorm_one]
  show le (abs (sub (sub c c) zero)) (mul eps (supNorm h))
  rw [sub_self, sub_zero, abs_zero]
  exact mul_nonnegative (le_of_lt peps) (supNorm_nonnegative h)

/-- Coordinate projection is Fréchet differentiable. -/
@[trust_claim] theorem ScalarDiffAt.coord {d : Nat} (i : Fin d) (point : carrier d) :
    ScalarDiffAt (fun x => x i) point :=
  ⟨coordLinear i, hasFrechetDerivative_boundedLinear (coordLinear i) point⟩

/-- Precomposing a Fréchet differentiable scalar function with a bounded linear map. -/
@[trust_claim] theorem ScalarDiffAt.compLinear {d1 d2 : Nat} (A : BoundedLinear d1 d2)
    {f : carrier d2 → selection.Carrier} {point : carrier d1}
    (diff : ScalarDiffAt f (A.map point)) :
    ScalarDiffAt (fun x => f (A.map x)) point := by
  obtain ⟨L, hL⟩ := diff
  exact ⟨L.compose A, HasFrechetDerivative.comp hL (hasFrechetDerivative_boundedLinear A point)⟩

/-- Negation preserves Fréchet differentiability. -/
@[trust_claim] theorem ScalarDiffAt.neg {d : Nat} {f : carrier d → selection.Carrier}
    {point : carrier d} (diff : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Dedekind.neg (f x)) point := by
  obtain ⟨L, hL⟩ := diff
  refine ⟨negLinear L, fun eps peps => ?_⟩
  obtain ⟨r, pr, hClose⟩ := hL eps peps
  refine ⟨r, pr, fun h hSmall => ?_⟩
  have h1 := hClose h hSmall
  rw [supNorm_one] at h1 ⊢
  have eqNeg : sub (sub (Dedekind.neg (f (addVector point h))) (Dedekind.neg (f point)))
      (Dedekind.neg (L.map h ⟨0, Nat.zero_lt_one⟩)) =
      Dedekind.neg (sub (sub (f (addVector point h)) (f point)) (L.map h ⟨0, Nat.zero_lt_one⟩)) := by
    real_grind
  show le (abs (sub (sub (Dedekind.neg (f (addVector point h))) (Dedekind.neg (f point)))
      (Dedekind.neg (L.map h ⟨0, Nat.zero_lt_one⟩)))) (mul eps (supNorm h))
  rw [eqNeg, abs_neg]
  exact h1

/-- Addition preserves Fréchet differentiability. -/
@[trust_claim] theorem ScalarDiffAt.add {d : Nat} {f g : carrier d → selection.Carrier}
    {point : carrier d} (df : ScalarDiffAt f point) (dg : ScalarDiffAt g point) :
    ScalarDiffAt (fun x => Dedekind.add (f x) (g x)) point := by
  obtain ⟨Lf, hLf⟩ := df
  obtain ⟨Lg, hLg⟩ := dg
  refine ⟨addLinear Lf Lg, fun eps peps => ?_⟩
  have halfPos := half_positive peps
  obtain ⟨r1, p1, h1⟩ := hLf (half eps) halfPos
  obtain ⟨r2, p2, h2⟩ := hLg (half eps) halfPos
  obtain ⟨r, pr, le1, le2⟩ := small_positive p1 p2
  refine ⟨r, pr, fun h hSmall => ?_⟩
  have b1 := h1 h (lt_of_lt_of_le hSmall le1)
  have b2 := h2 h (lt_of_lt_of_le hSmall le2)
  rw [supNorm_one] at b1 b2 ⊢
  have split : sub (sub (Dedekind.add (f (addVector point h)) (g (addVector point h)))
      (Dedekind.add (f point) (g point)))
      (Dedekind.add (Lf.map h ⟨0, Nat.zero_lt_one⟩) (Lg.map h ⟨0, Nat.zero_lt_one⟩)) =
      Dedekind.add (sub (sub (f (addVector point h)) (f point)) (Lf.map h ⟨0, Nat.zero_lt_one⟩))
        (sub (sub (g (addVector point h)) (g point)) (Lg.map h ⟨0, Nat.zero_lt_one⟩)) := by
    real_grind
  show le (abs (sub (sub (Dedekind.add (f (addVector point h)) (g (addVector point h)))
      (Dedekind.add (f point) (g point)))
      (Dedekind.add (Lf.map h ⟨0, Nat.zero_lt_one⟩) (Lg.map h ⟨0, Nat.zero_lt_one⟩))))
      (mul eps (supNorm h))
  rw [split]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add b1 b2) (le_of_equal ?_))
  rw [← add_mul, add_half]

/-- Subtraction preserves Fréchet differentiability. -/
theorem ScalarDiffAt.sub {d : Nat} {f g : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) (dg : ScalarDiffAt g point) :
    ScalarDiffAt (fun x => Dedekind.sub (f x) (g x)) point :=
  (df.add dg.neg).congr fun x => Dedekind.sub_eq_add_neg (f x) (g x)

/-- Product of two Fréchet differentiable scalar functions is Fréchet differentiable. -/
@[trust_claim] theorem ScalarDiffAt.mul {d : Nat} {f g : carrier d → selection.Carrier}
    {point : carrier d} (df : ScalarDiffAt f point) (dg : ScalarDiffAt g point) :
    ScalarDiffAt (fun x => Dedekind.mul (f x) (g x)) point := by
  obtain ⟨Lf, hLf⟩ := df
  obtain ⟨Lg, hLg⟩ := dg
  let L : BoundedLinear d 1 :=
    addLinear (smulLinear (g point) Lf) (smulLinear (f point) Lg)
  refine ⟨L, fun eps peps => ?_⟩
  let three := Dedekind.add one (Dedekind.add one one)
  let third := div eps three
  have h3pos : lt zero three := by
    have := one_positive
    show lt zero (Dedekind.add one (Dedekind.add one one))
    real_grind
  have thirdPos : lt zero third := div_positive peps h3pos
  let fScale := Dedekind.add (abs (f point)) one
  let gScale := Dedekind.add (abs (g point)) one
  let lfScale := Dedekind.add Lf.bound one
  let lgScale := Dedekind.add Lg.bound one
  have fScalePos : lt zero fScale := by
    have := abs_nonnegative (f point); have := one_positive; show lt zero (Dedekind.add _ _); real_grind
  have gScalePos : lt zero gScale := by
    have := abs_nonnegative (g point); have := one_positive; show lt zero (Dedekind.add _ _); real_grind
  have lfScalePos : lt zero lfScale := by
    have := Lf.boundNonnegative; have := one_positive; show lt zero (Dedekind.add _ _); real_grind
  have lgScalePos : lt zero lgScale := by
    have := Lg.boundNonnegative; have := one_positive; show lt zero (Dedekind.add _ _); real_grind
  obtain ⟨tolF, tolFPos, tolFLe1, tolFShare⟩ :=
    small_positive one_positive (div_positive thirdPos gScalePos)
  obtain ⟨tolG, tolGPos, tolGLe1, tolGShare⟩ :=
    small_positive one_positive (div_positive thirdPos fScalePos)
  obtain ⟨rF, pF, hF⟩ := hLf tolF tolFPos
  obtain ⟨rG, pG, hG⟩ := hLg tolG tolGPos
  have rProdPos : lt zero (div third (Dedekind.mul lfScale lgScale)) :=
    div_positive thirdPos (mul_positive lfScalePos lgScalePos)
  obtain ⟨r12, p12, leF, leG⟩ := small_positive pF pG
  obtain ⟨r, pr, le12, leProd⟩ := small_positive p12 rProdPos
  refine ⟨r, pr, fun h hSmall => ?_⟩
  have bf := hF h (lt_of_lt_of_le hSmall (le_trans le12 leF))
  have bg := hG h (lt_of_lt_of_le hSmall (le_trans le12 leG))
  rw [supNorm_one] at bf bg ⊢
  let dfH := Dedekind.sub (f (addVector point h)) (f point)
  let dgH := Dedekind.sub (g (addVector point h)) (g point)
  let rfH := Dedekind.sub dfH (Lf.map h ⟨0, Nat.zero_lt_one⟩)
  let rgH := Dedekind.sub dgH (Lg.map h ⟨0, Nat.zero_lt_one⟩)
  have hNorm := supNorm_nonnegative h
  have hDfBound : le (abs dfH) (Dedekind.mul lfScale (supNorm h)) := by
    have tri := abs_add_le rfH (Lf.map h ⟨0, Nat.zero_lt_one⟩)
    rw [show Dedekind.add rfH (Lf.map h ⟨0, Nat.zero_lt_one⟩) = dfH by
      simp only [rfH]; real_grind] at tri
    have lfB := le_trans (coordinate_le_supNorm (Lf.map h) ⟨0, Nat.zero_lt_one⟩) (Lf.bounded h)
    have rf1 := le_trans bf (mul_le_mul_nonnegative_right tolFLe1 hNorm)
    refine le_trans tri (le_trans (add_le_add rf1 lfB) (le_of_equal ?_))
    simp only [lfScale]; real_grind
  have hDgBound : le (abs dgH) (Dedekind.mul lgScale (supNorm h)) := by
    have tri := abs_add_le rgH (Lg.map h ⟨0, Nat.zero_lt_one⟩)
    rw [show Dedekind.add rgH (Lg.map h ⟨0, Nat.zero_lt_one⟩) = dgH by
      simp only [rgH]; real_grind] at tri
    have lgB := le_trans (coordinate_le_supNorm (Lg.map h) ⟨0, Nat.zero_lt_one⟩) (Lg.bounded h)
    have rg1 := le_trans bg (mul_le_mul_nonnegative_right tolGLe1 hNorm)
    refine le_trans tri (le_trans (add_le_add rg1 lgB) (le_of_equal ?_))
    simp only [lgScale]; real_grind
  have decomp :
      Dedekind.sub
        (Dedekind.sub (Dedekind.mul (f (addVector point h)) (g (addVector point h)))
          (Dedekind.mul (f point) (g point)))
        (Dedekind.add (Dedekind.mul (g point) (Lf.map h ⟨0, Nat.zero_lt_one⟩))
          (Dedekind.mul (f point) (Lg.map h ⟨0, Nat.zero_lt_one⟩))) =
      Dedekind.add (Dedekind.mul (g point) rfH)
        (Dedekind.add (Dedekind.mul (f point) rgH) (Dedekind.mul dfH dgH)) := by
    simp only [dfH, dgH, rfH, rgH]; real_grind
  show le (abs (Dedekind.sub
      (Dedekind.sub (Dedekind.mul (f (addVector point h)) (g (addVector point h)))
        (Dedekind.mul (f point) (g point)))
      (Dedekind.add (Dedekind.mul (g point) (Lf.map h ⟨0, Nat.zero_lt_one⟩))
        (Dedekind.mul (f point) (Lg.map h ⟨0, Nat.zero_lt_one⟩)))))
      (Dedekind.mul eps (supNorm h))
  rw [decomp]
  have p1Bound : le (abs (Dedekind.mul (g point) rfH)) (Dedekind.mul third (supNorm h)) := by
    rw [abs_mul]
    have step1 := mul_le_mul_nonnegative_left bf (abs_nonnegative (g point))
    have gLe : le (abs (g point)) gScale := by
      have := one_positive; simp only [gScale]; real_grind
    have step2 := mul_le_mul_nonnegative_right gLe (mul_nonnegative (le_of_lt tolFPos) hNorm)
    have step3 : le (Dedekind.mul gScale (Dedekind.mul tolF (supNorm h))) (Dedekind.mul third (supNorm h)) := by
      rw [← mul_assoc]
      refine mul_le_mul_nonnegative_right ?_ hNorm
      have s := mul_le_mul_nonnegative_left tolFShare (le_of_lt gScalePos)
      rwa [mul_div_cancel _ (nonzero_of_positive gScalePos)] at s
    exact le_trans step1 (le_trans step2 step3)
  have p2Bound : le (abs (Dedekind.mul (f point) rgH)) (Dedekind.mul third (supNorm h)) := by
    rw [abs_mul]
    have step1 := mul_le_mul_nonnegative_left bg (abs_nonnegative (f point))
    have fLe : le (abs (f point)) fScale := by
      have := one_positive; simp only [fScale]; real_grind
    have step2 := mul_le_mul_nonnegative_right fLe (mul_nonnegative (le_of_lt tolGPos) hNorm)
    have step3 : le (Dedekind.mul fScale (Dedekind.mul tolG (supNorm h))) (Dedekind.mul third (supNorm h)) := by
      rw [← mul_assoc]
      refine mul_le_mul_nonnegative_right ?_ hNorm
      have s := mul_le_mul_nonnegative_left tolGShare (le_of_lt fScalePos)
      rwa [mul_div_cancel _ (nonzero_of_positive fScalePos)] at s
    exact le_trans step1 (le_trans step2 step3)
  have p3Bound : le (abs (Dedekind.mul dfH dgH)) (Dedekind.mul third (supNorm h)) := by
    rw [abs_mul]
    have m1 : le (Dedekind.mul (abs dfH) (abs dgH))
        (Dedekind.mul (Dedekind.mul lfScale (supNorm h)) (Dedekind.mul lgScale (supNorm h))) :=
      le_trans (mul_le_mul_nonnegative_right hDfBound (abs_nonnegative dgH))
        (mul_le_mul_nonnegative_left hDgBound (mul_nonnegative (le_of_lt lfScalePos) hNorm))
    have hSmallProd : le (supNorm h) (div third (Dedekind.mul lfScale lgScale)) :=
      le_of_lt (lt_of_lt_of_le hSmall leProd)
    have m2 : le (Dedekind.mul (Dedekind.mul lfScale (supNorm h)) (Dedekind.mul lgScale (supNorm h)))
        (Dedekind.mul third (supNorm h)) := by
      have rearr : Dedekind.mul (Dedekind.mul lfScale (supNorm h)) (Dedekind.mul lgScale (supNorm h)) =
          Dedekind.mul (Dedekind.mul (Dedekind.mul lfScale lgScale) (supNorm h)) (supNorm h) := by
        real_grind
      rw [rearr]
      refine mul_le_mul_nonnegative_right ?_ hNorm
      have prodPos := mul_positive lfScalePos lgScalePos
      have s := mul_le_mul_nonnegative_left hSmallProd (le_of_lt prodPos)
      rwa [mul_div_cancel _ (nonzero_of_positive prodPos)] at s
    exact le_trans m1 m2
  have tri1 := abs_add_le (Dedekind.mul (g point) rfH)
    (Dedekind.add (Dedekind.mul (f point) rgH) (Dedekind.mul dfH dgH))
  have tri2 := abs_add_le (Dedekind.mul (f point) rgH) (Dedekind.mul dfH dgH)
  have total := le_trans tri1 (add_le_add p1Bound (le_trans tri2 (add_le_add p2Bound p3Bound)))
  have sum3 : Dedekind.add (Dedekind.mul third (supNorm h))
      (Dedekind.add (Dedekind.mul third (supNorm h)) (Dedekind.mul third (supNorm h))) =
      Dedekind.mul eps (supNorm h) := by
    have h3ne : three ≠ zero := nonzero_of_positive h3pos
    simp only [third, three] at h3ne ⊢
    real_grind
  rwa [sum3] at total

/-- A 1D differentiable function lifts to a Fréchet differentiable map `ℝ¹ → ℝ¹`. -/
@[trust_claim] theorem hasFrechetDerivative_of_hasDerivative {g : selection.Carrier → selection.Carrier}
    {y slope : selection.Carrier} (deriv : HasDerivative g y slope) :
    HasFrechetDerivative (fun v _ => g (v ⟨0, Nat.zero_lt_one⟩)) (fun _ => y)
      (scale1Linear slope) := by
  intro eps peps
  obtain ⟨r, pr, hClose⟩ := deriv eps peps
  refine ⟨r, pr, fun h hSmall => ?_⟩
  simp only [supNorm_one, subVector, addVector, scale1Linear] at hSmall ⊢
  let d := h ⟨0, Nat.zero_lt_one⟩
  change le (abs (Dedekind.sub (Dedekind.sub (g (Dedekind.add y d)) (g y)) (Dedekind.mul slope d)))
    (Dedekind.mul eps (abs d))
  by_cases hd : d = zero
  · rw [hd, add_zero, sub_self, mul_zero, sub_zero, abs_zero, mul_zero]
    exact le_refl zero
  · have near := hClose d hd hSmall
    have hEq : Dedekind.sub (Dedekind.sub (g (Dedekind.add y d)) (g y)) (Dedekind.mul slope d) =
        Dedekind.mul (Dedekind.sub (secant g y d) slope) d := by
      unfold secant
      real_grind
    rw [hEq, abs_mul]
    exact mul_le_mul_nonnegative_right (le_of_lt near) (abs_nonnegative d)

/-- Chain rule composing a 1D differentiable scalar primitive with a Fréchet
differentiable scalar map. -/
@[trust_claim] theorem ScalarDiffAt.comp1D {d : Nat} {g : selection.Carrier → selection.Carrier}
    {f : carrier d → selection.Carrier} {point : carrier d} {slope : selection.Carrier}
    (dg : HasDerivative g (f point) slope) (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => g (f x)) point := by
  obtain ⟨Lf, hLf⟩ := df
  exact ⟨(scale1Linear slope).compose Lf,
    HasFrechetDerivative.comp (hasFrechetDerivative_of_hasDerivative dg) hLf⟩

/-- A Fréchet differentiable scalar function is continuous at `point`. -/
theorem ScalarDiffAt.continuous {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ∀ eps, lt zero eps → ∃ radius, lt zero radius ∧
      ∀ nearby, FiniteVector.ball point radius nearby →
        lt (abs (Dedekind.sub (f nearby) (f point))) eps := by
  obtain ⟨L, hL⟩ := df
  obtain ⟨r1, pr1, hClose⟩ := hL one one_positive
  let M := Dedekind.add L.bound one
  have hMPos : lt zero M := by
    have := L.boundNonnegative; have := one_positive; show lt zero (Dedekind.add _ _); real_grind
  intro eps peps
  obtain ⟨r, pr, le1, leEps⟩ := small_positive pr1 (div_positive peps hMPos)
  refine ⟨r, pr, fun nearby near => ?_⟩
  let h := subVector nearby point
  have hNorm : lt (supNorm h) r := supNorm_lt pr fun i => near i
  have hAdd : addVector point h = nearby := funext fun i => by
    simp only [h, addVector, subVector]; real_grind
  have b1 := hClose h (lt_of_lt_of_le hNorm le1)
  rw [supNorm_one, hAdd] at b1
  have tri := abs_add_le (Dedekind.sub (Dedekind.sub (f nearby) (f point)) (L.map h ⟨0, Nat.zero_lt_one⟩))
    (L.map h ⟨0, Nat.zero_lt_one⟩)
  rw [show Dedekind.add (Dedekind.sub (Dedekind.sub (f nearby) (f point)) (L.map h ⟨0, Nat.zero_lt_one⟩))
      (L.map h ⟨0, Nat.zero_lt_one⟩) = Dedekind.sub (f nearby) (f point) by real_grind] at tri
  have lb := le_trans (coordinate_le_supNorm (L.map h) ⟨0, Nat.zero_lt_one⟩) (L.bounded h)
  have bound : le (abs (Dedekind.sub (f nearby) (f point))) (Dedekind.mul M (supNorm h)) := by
    refine le_trans tri (le_trans (add_le_add b1 lb) (le_of_equal ?_))
    simp only [M]; real_grind
  have ltEps : lt (Dedekind.mul M (supNorm h)) eps := by
    have s := mul_lt_mul_positive_left (lt_of_lt_of_le hNorm leEps) hMPos
    rwa [mul_div_cancel _ (nonzero_of_positive hMPos)] at s
  exact lt_of_le_of_lt bound ltEps

/-- Reciprocal of a nonzero Fréchet differentiable scalar function is Fréchet differentiable. -/
@[trust_claim] theorem ScalarDiffAt.inv {d : Nat} {f : carrier d → selection.Carrier}
    {point : carrier d} (df : ScalarDiffAt f point) (hne : f point ≠ zero) :
    ScalarDiffAt (fun x => inverse (f x)) point :=
  df.comp1D (hasDerivative_inverse (hasDerivative_identity (f point)) hne)

/-- Division by a nonzero Fréchet differentiable scalar function is Fréchet differentiable. -/
@[trust_claim] theorem ScalarDiffAt.div {d : Nat} {f g : carrier d → selection.Carrier}
    {point : carrier d} (df : ScalarDiffAt f point) (dg : ScalarDiffAt g point)
    (hne : g point ≠ zero) :
    ScalarDiffAt (fun x => Dedekind.div (f x) (g x)) point :=
  (df.mul (dg.inv hne)).congr fun x => by
    show Dedekind.div (f x) (g x) = Dedekind.mul (f x) (inverse (g x))
    rfl

/-- `exp` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.exp {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Probability.Analysis.exp (f x)) point :=
  df.comp1D (Probability.Analysis.hasDerivative_exp (f point))

/-- `log` preserves Fréchet differentiability at positive values. -/
theorem ScalarDiffAt.log {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) (pos : lt zero (f point)) :
    ScalarDiffAt (fun x => Probability.Analysis.Logarithm.logIntegral (f x)) point :=
  df.comp1D (Probability.Analysis.Logarithm.hasDerivative_log pos)

/-- `log1p` preserves Fréchet differentiability above `-1`. -/
theorem ScalarDiffAt.log1p {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) (above : lt (selection.ofRat (-1)) (f point)) :
    ScalarDiffAt (fun x =>
      Probability.Analysis.Logarithm.logIntegral (Dedekind.add (selection.ofRat 1) (f x)))
      point := by
  have hShift : ScalarDiffAt (fun x => Dedekind.add (selection.ofRat 1) (f x)) point :=
    (ScalarDiffAt.const (selection.ofRat 1) point).add df
  have hPos : lt zero (Dedekind.add (selection.ofRat 1) (f point)) := by
    have h1 : selection.ofRat 1 = one := ofRat_one
    have hm1 : selection.ofRat (-1) = Dedekind.neg one := by
      rw [ofRat_neg, ofRat_one]
    rw [hm1] at above
    rw [h1]
    real_grind
  exact hShift.log hPos

/-- `sqrt` preserves Fréchet differentiability at strictly positive values. -/
theorem ScalarDiffAt.sqrt {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) (pos : lt zero (f point)) :
    ScalarDiffAt (fun x => Domain.realSqrt (f x)) point :=
  df.comp1D (Probability.Analysis.sqrt_hasDerivative (f point) pos)

/-- `sin` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.sin {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Probability.Analysis.sin (f x)) point :=
  df.comp1D (Probability.Analysis.hasDerivative_sin (f point))

/-- `cos` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.cos {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Probability.Analysis.cos (f x)) point :=
  df.comp1D (Probability.Analysis.hasDerivative_cos (f point))

/-- `atan` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.atan {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Probability.Analysis.atan (f x)) point :=
  df.comp1D (Probability.Analysis.hasDerivative_atan (f point))

/-- `tanh` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.tanh {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Carrier.Smooth.tanh (f x)) point :=
  df.comp1D (RePPL.Inference.ADEV.Dual.Relation.Related.hasDerivative_tanh (f point))

/-- `logistic` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.logistic {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Carrier.Smooth.logistic (f x)) point :=
  df.comp1D (RePPL.Inference.ADEV.Reverse.Linear.hasDerivative_logistic (f point))

/-- `logNormalCdf` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.logNormalCdf {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Probability.Analysis.Gaussian.logCdf (f x)) point :=
  df.comp1D (Probability.Analysis.Gaussian.hasDerivative_logCdf (f point))

/-- `normalCdf` preserves Fréchet differentiability. -/
theorem ScalarDiffAt.normalCdf {d : Nat} {f : carrier d → selection.Carrier} {point : carrier d}
    (df : ScalarDiffAt f point) :
    ScalarDiffAt (fun x => Probability.Analysis.Gaussian.cdf (f x)) point :=
  df.comp1D (Probability.Analysis.Gaussian.hasDerivative_cdf (f point))

/-- `clamp` (`toNNReal`) preserves Fréchet differentiability wherever its input is strictly positive. -/
@[trust_claim] theorem ScalarDiffAt.clamp_pos {d : Nat} {f : carrier d → selection.Carrier}
    {point : carrier d} (df : ScalarDiffAt f point) (pos : lt zero (f point)) :
    ScalarDiffAt (fun x => base.clamp (f x)) point := by
  obtain ⟨r, pr, hClose⟩ := df.continuous (f point) pos
  refine df.congr_near ⟨r, pr, fun nearby near => ?_⟩
  have hLt := (abs_lt.mp (hClose nearby near)).1
  have hPosNearby : lt zero (f nearby) := by real_grind
  exact NNReal.toReal_ofReal (le_of_lt hPosNearby)

/-- Finite list fold sum preserves Fréchet differentiability. -/
theorem ScalarDiffAt.foldr_add {d : Nat} {ι : Type} {f : ι → carrier d → selection.Carrier}
    {point : carrier d} (each : ∀ i, ScalarDiffAt (f i) point) :
    (xs : List ι) →
      ScalarDiffAt (fun x => xs.foldr (fun i acc => Dedekind.add (f i x) acc) (base.rat 0)) point
  | [] => ScalarDiffAt.const (base.rat 0) point
  | i :: xs => (each i).add (ScalarDiffAt.foldr_add each xs)

/-! ### Value-level Fréchet differentiability across Church types -/

/-- Locally constant function on a coordinate ball around `point`. -/
def LocallyConstAt {d : Nat} {α : Type} (f : carrier d → α) (point : carrier d) : Prop :=
  ∃ radius, lt zero radius ∧ ∀ nearby, FiniteVector.ball point radius nearby → f nearby = f point

/-- Fréchet differentiability at `point` for a curve valued in a first-order Church type. -/
def DenoteDiffAt {d : Nat} : (ty : Ty) → (carrier d → ty.denote base) → carrier d → Prop
  | .real domain, f, point =>
      if domain.dualPrimal.isSome then ScalarDiffAt (fun x => (f x).val) point
      else LocallyConstAt f point
  | .unit, _, _ => True
  | .bool, f, point => LocallyConstAt f point
  | .atom, f, point => LocallyConstAt f point
  | .nat, f, point => LocallyConstAt f point
  | .index _, f, point => LocallyConstAt f point
  | .product l r, f, point =>
      DenoteDiffAt l (fun x => (f x).1) point ∧ DenoteDiffAt r (fun x => (f x).2) point
  | .tensor shape elem, f, point =>
      ∀ index : Shape.Index shape, DenoteDiffAt elem (fun x => f x index) point
  | .sum l r, f, point =>
      match f point with
      | .inl _ => ∃ g : carrier d → l.denote base,
          (∃ radius, lt zero radius ∧ ∀ nearby, FiniteVector.ball point radius nearby → f nearby = .inl (g nearby)) ∧
          DenoteDiffAt l g point
      | .inr _ => ∃ g : carrier d → r.denote base,
          (∃ radius, lt zero radius ∧ ∀ nearby, FiniteVector.ball point radius nearby → f nearby = .inr (g nearby)) ∧
          DenoteDiffAt r g point
  | .arrow _ _, _, _ => True
  | .thunk _ _, _, _ => True
  | .data _ _ _, _, _ => True

/-- Fréchet differentiability of an environment curve. -/
def EnvDiffAt {d : Nat} : (ctx : Ctx) → (carrier d → Env base ctx) → carrier d → Prop
  | [], _, _ => True
  | ty :: rest, env, point =>
      DenoteDiffAt ty (fun x => (env x).1) point ∧ EnvDiffAt rest (fun x => (env x).2) point

/-- Looking up a variable from a differentiable environment yields a differentiable value. -/
theorem EnvDiffAt.get {d : Nat} :
    {ctx : Ctx} → {ty : Ty} → (v : Var ctx ty) → {env : carrier d → Env base ctx} →
    {point : carrier d} → EnvDiffAt ctx env point →
    DenoteDiffAt ty (fun x => v.get base (env x)) point
  | _ :: _, _, .head, _, _, h => h.1
  | _ :: _, _, .tail v, _, _, h => EnvDiffAt.get v h.2

/-- A constant function is `DenoteDiffAt` for any Church type. -/
theorem DenoteDiffAt.const {d : Nat} :
    (ty : Ty) → (v : ty.denote base) → (point : carrier d) →
    DenoteDiffAt ty (fun _ => v) point
  | .real domain, v, point => by
      unfold DenoteDiffAt
      split
      · exact ScalarDiffAt.const v.val point
      · exact ⟨one, one_positive, fun _ _ => rfl⟩
  | .unit, _, _ => True.intro
  | .bool, _, _ | .atom, _, _ | .nat, _, _ | .index _, _, _ =>
      ⟨one, one_positive, fun _ _ => rfl⟩
  | .product l r, v, point => ⟨DenoteDiffAt.const l v.1 point, DenoteDiffAt.const r v.2 point⟩
  | .tensor _ elem, v, point => fun idx => DenoteDiffAt.const elem (v idx) point
  | .sum l r, v, point => by
      unfold DenoteDiffAt
      cases v with
      | inl a => exact ⟨fun _ => a, ⟨one, one_positive, fun _ _ => rfl⟩, DenoteDiffAt.const l a point⟩
      | inr b => exact ⟨fun _ => b, ⟨one, one_positive, fun _ _ => rfl⟩, DenoteDiffAt.const r b point⟩
  | .arrow _ _, _, _ | .thunk _ _, _, _ | .data _ _ _, _, _ => True.intro

private theorem boundedLinear_shrinkBall {d1 d2 : Nat} (A : BoundedLinear d1 d2)
    (point : carrier d1) {r : selection.Carrier} (pr : lt zero r) :
    ∃ r', lt zero r' ∧ ∀ nearby, FiniteVector.ball point r' nearby →
      FiniteVector.ball (A.map point) r (A.map nearby) := by
  let M := Dedekind.add A.bound one
  have hMPos : lt zero M := by
    have := A.boundNonnegative; have := one_positive; show lt zero (Dedekind.add _ _); real_grind
  refine ⟨div r M, div_positive pr hMPos, fun nearby near => ?_⟩
  have hNorm : lt (supNorm (subVector nearby point)) (div r M) :=
    supNorm_lt (div_positive pr hMPos) near
  have b := A.bounded_sub nearby point
  have ltR : lt (supNorm (subVector (A.map nearby) (A.map point))) r := by
    have mLe : le A.bound M := by have := one_positive; simp only [M]; real_grind
    have s1 := le_trans b (mul_le_mul_nonnegative_right mLe (supNorm_nonnegative _))
    have s2 := mul_lt_mul_positive_left hNorm hMPos
    rw [mul_div_cancel _ (nonzero_of_positive hMPos)] at s2
    exact lt_of_le_of_lt s1 s2
  exact fun i => lt_of_le_of_lt (coordinate_le_supNorm (subVector (A.map nearby) (A.map point)) i) ltR

/-- Precomposing `DenoteDiffAt` with a bounded linear map preserves it. -/
theorem DenoteDiffAt.compLinear {d1 d2 : Nat} (A : BoundedLinear d1 d2) :
    (ty : Ty) → {f : carrier d2 → ty.denote base} → {point : carrier d1} →
    DenoteDiffAt ty f (A.map point) → DenoteDiffAt ty (fun x => f (A.map x)) point
  | .real domain, f, point, hf => by
      unfold DenoteDiffAt at hf ⊢
      by_cases hM : domain.dualPrimal.isSome = true
      · rw [ite_eq_left hM] at hf ⊢
        exact hf.compLinear A
      · rw [ite_eq_right hM] at hf ⊢
        obtain ⟨r, pr, hEq⟩ := hf
        obtain ⟨r', pr', hIn⟩ := boundedLinear_shrinkBall A point pr
        exact ⟨r', pr', fun y ny => hEq (A.map y) (hIn y ny)⟩
  | .unit, _, _, _ => True.intro
  | .bool, f, point, ⟨r, pr, hEq⟩
  | .atom, f, point, ⟨r, pr, hEq⟩
  | .nat, f, point, ⟨r, pr, hEq⟩
  | .index _, f, point, ⟨r, pr, hEq⟩ => by
      obtain ⟨r', pr', hIn⟩ := boundedLinear_shrinkBall A point pr
      exact ⟨r', pr', fun y ny => hEq (A.map y) (hIn y ny)⟩
  | .product l r, _, _, ⟨hl, hr⟩ =>
      ⟨DenoteDiffAt.compLinear A l hl, DenoteDiffAt.compLinear A r hr⟩
  | .tensor _ elem, _, _, hf => fun idx => DenoteDiffAt.compLinear A elem (hf idx)
  | .sum leftTy rightTy, f, point, hf => by
      unfold DenoteDiffAt at hf ⊢
      dsimp only
      cases hfp : f (A.map point) with
      | inl a =>
          rw [hfp] at hf
          obtain ⟨g, ⟨r, pr, hEq⟩, hg⟩ := hf
          obtain ⟨r', pr', hIn⟩ := boundedLinear_shrinkBall A point pr
          exact ⟨fun x => g (A.map x), ⟨r', pr', fun y ny => hEq (A.map y) (hIn y ny)⟩,
            DenoteDiffAt.compLinear A leftTy hg⟩
      | inr b =>
          rw [hfp] at hf
          obtain ⟨g, ⟨r, pr, hEq⟩, hg⟩ := hf
          obtain ⟨r', pr', hIn⟩ := boundedLinear_shrinkBall A point pr
          exact ⟨fun x => g (A.map x), ⟨r', pr', fun y ny => hEq (A.map y) (hIn y ny)⟩,
            DenoteDiffAt.compLinear A rightTy hg⟩
  | .arrow _ _, _, _, _ | .thunk _ _, _, _, _ | .data _ _ _, _, _, _ => True.intro

/-- Local agreement on a ball preserves `DenoteDiffAt`. -/
theorem DenoteDiffAt.congr_near {d : Nat} :
    (ty : Ty) → {f g : carrier d → ty.denote base} → {point : carrier d} →
    (∃ r0, lt zero r0 ∧ ∀ y, FiniteVector.ball point r0 y → g y = f y) →
    DenoteDiffAt ty f point → DenoteDiffAt ty g point
  | .real domain, f, g, point, ⟨r0, pr0, hEq⟩, hf => by
      unfold DenoteDiffAt at hf ⊢
      by_cases hM : domain.dualPrimal.isSome = true
      · rw [ite_eq_left hM] at hf ⊢
        exact hf.congr_near ⟨r0, pr0, fun y ny => congrArg Subtype.val (hEq y ny)⟩
      · rw [ite_eq_right hM] at hf ⊢
        obtain ⟨r1, pr1, hc⟩ := hf
        obtain ⟨r2, pr2, le0, le1⟩ := small_positive pr0 pr1
        have at0 : g point = f point := hEq point (fun i => by rw [sub_self, abs_zero]; exact pr0)
        exact ⟨r2, pr2, fun y ny => (hEq y (ball_shrink le0 ny)).trans ((hc y (ball_shrink le1 ny)).trans at0.symm)⟩
  | .unit, _, _, _, _, _ => True.intro
  | .bool, f, g, point, ⟨r0, pr0, hEq⟩, ⟨r1, pr1, hc⟩
  | .atom, f, g, point, ⟨r0, pr0, hEq⟩, ⟨r1, pr1, hc⟩
  | .nat, f, g, point, ⟨r0, pr0, hEq⟩, ⟨r1, pr1, hc⟩
  | .index _, f, g, point, ⟨r0, pr0, hEq⟩, ⟨r1, pr1, hc⟩ => by
      obtain ⟨r2, pr2, le0, le1⟩ := small_positive pr0 pr1
      have at0 : g point = f point := hEq point (fun i => by rw [sub_self, abs_zero]; exact pr0)
      exact ⟨r2, pr2, fun y ny => (hEq y (ball_shrink le0 ny)).trans ((hc y (ball_shrink le1 ny)).trans at0.symm)⟩
  | .product l r, _, _, _, ⟨r0, pr0, hEq⟩, ⟨hl, hr⟩ =>
      ⟨DenoteDiffAt.congr_near l ⟨r0, pr0, fun y ny => congrArg Prod.fst (hEq y ny)⟩ hl,
       DenoteDiffAt.congr_near r ⟨r0, pr0, fun y ny => congrArg Prod.snd (hEq y ny)⟩ hr⟩
  | .tensor _ elem, _, _, _, ⟨r0, pr0, hEq⟩, hf => fun idx =>
      DenoteDiffAt.congr_near elem ⟨r0, pr0, fun y ny => congrFun (hEq y ny) idx⟩ (hf idx)
  | .sum l r, f, g, point, ⟨r0, pr0, hEq⟩, hf => by
      have at0 : g point = f point := hEq point (fun i => by rw [sub_self, abs_zero]; exact pr0)
      unfold DenoteDiffAt at hf ⊢
      rw [at0]
      cases hfp : f point with
      | inl _ =>
          rw [hfp] at hf
          obtain ⟨k, ⟨r1, pr1, hke⟩, hk⟩ := hf
          obtain ⟨r2, pr2, le0, le1⟩ := small_positive pr0 pr1
          exact ⟨k, ⟨r2, pr2, fun y ny => (hEq y (ball_shrink le0 ny)).trans (hke y (ball_shrink le1 ny))⟩, hk⟩
      | inr _ =>
          rw [hfp] at hf
          obtain ⟨k, ⟨r1, pr1, hke⟩, hk⟩ := hf
          obtain ⟨r2, pr2, le0, le1⟩ := small_positive pr0 pr1
          exact ⟨k, ⟨r2, pr2, fun y ny => (hEq y (ball_shrink le0 ny)).trans (hke y (ball_shrink le1 ny))⟩, hk⟩
  | .arrow _ _, _, _, _, _, _ | .thunk _ _, _, _, _, _, _ | .data _ _ _, _, _, _, _, _ => True.intro

/-- Pointwise equality preserves `DenoteDiffAt`. -/
theorem DenoteDiffAt.congr {d : Nat} {ty : Ty} {f g : carrier d → ty.denote base}
    {point : carrier d} (eq : ∀ x, g x = f x) (hf : DenoteDiffAt ty f point) :
    DenoteDiffAt ty g point :=
  DenoteDiffAt.congr_near ty ⟨one, one_positive, fun x _ => eq x⟩ hf

/-- Unflattening coordinates of any Euclidean type is Fréchet differentiable everywhere. -/
@[trust_claim] theorem euclidean_unflatten_diffAt :
    {ty : Ty} → (euclidean : Euclidean ty) → (point : carrier euclidean.dimension) →
    DenoteDiffAt ty euclidean.unflatten point
  | _, .real, point => ScalarDiffAt.coord ⟨0, Nat.zero_lt_one⟩ point
  | _, .product left right, point =>
      ⟨DenoteDiffAt.compLinear (leftProjLinear left.dimension right.dimension) _
          (euclidean_unflatten_diffAt left (leftVector point)),
       DenoteDiffAt.compLinear (rightProjLinear left.dimension right.dimension) _
          (euclidean_unflatten_diffAt right (rightVector point))⟩
  | _, .tensor shape element, point => fun index => by
      let proj := blockProjLinear (width := element.dimension) (Shape.enumerate shape) index
      have hAt : proj.map point = blockAt (Shape.enumerate shape) point index :=
        blockProjLinear_apply (Shape.enumerate shape) index point
      have hInner : DenoteDiffAt _ element.unflatten (proj.map point) := by
        rw [hAt]
        exact euclidean_unflatten_diffAt element (blockAt (Shape.enumerate shape) point index)
      exact (DenoteDiffAt.compLinear proj _ hInner).congr fun x =>
        congrArg element.unflatten (blockProjLinear_apply (Shape.enumerate shape) index x).symm

/-- Parameter environment `(euclidean.unflatten coords, ())` is Fréchet differentiable everywhere. -/
@[trust_claim] theorem euclidean_env_diffAt {ty : Ty} (euclidean : Euclidean ty)
    (point : carrier euclidean.dimension) :
    EnvDiffAt [ty] (fun coords => (euclidean.unflatten coords, ())) point :=
  ⟨euclidean_unflatten_diffAt euclidean point, True.intro⟩

/-- A pure Church value is Fréchet differentiable when it preserves `EnvDiffAt`. -/
def ValDiff {context : Ctx} {ty : Ty} (value : Val context ty) (pure : Pure value) : Prop :=
  ∀ {d : Nat} {env : carrier d → Env base context} {point : carrier d},
    EnvDiffAt context env point →
    DenoteDiffAt ty (fun x => value.eval base pure (env x)) point

namespace ValDiff

theorem var {context : Ctx} {ty : Ty} (v : Var context ty) (total : ty.total = true) :
    ValDiff (Phrase.var v) total := fun hEnv =>
  (EnvDiffAt.get v hEnv).congr fun _ => by simp only [phrase_eval]

theorem unit {context : Ctx} : ValDiff (Phrase.unit (context := context)) rfl :=
  fun _ => True.intro

theorem literal {context : Ctx} {ty : Ty} (form : LiteralForm .top ty) (c : form.Carrier) :
    ValDiff (Phrase.literal (context := context) form c) rfl := fun _ =>
  (DenoteDiffAt.const ty (form.denote base c) _).congr fun _ => by simp only [phrase_eval]

theorem nullary {context : Ctx} {ty : Ty} (op : NullaryOp ty) :
    ValDiff (Phrase.nullary (context := context) op) rfl := fun _ =>
  (DenoteDiffAt.const ty (op.eval base) _).congr fun _ => by simp only [phrase_eval]

theorem pair {context : Ctx} {l r : Ty} {first : Val context l} {second : Val context r}
    {pf : Pure first} {ps : Pure second} (hf : ValDiff first pf) (hs : ValDiff second ps) :
    ValDiff (Phrase.pair first second) (Bool.and_eq_true_iff.mpr ⟨pf, ps⟩) := fun hEnv =>
  ⟨(hf hEnv).congr fun _ => by simp only [phrase_eval],
   (hs hEnv).congr fun _ => by simp only [phrase_eval]⟩

theorem projectFirst {context : Ctx} {l r : Ty} {p : Val context (.product l r)}
    {pp : Pure p} {fullPure : Pure (Phrase.projectFirst p)} (hp : ValDiff p pp) :
    ValDiff (Phrase.projectFirst p) fullPure := fun hEnv =>
  (hp hEnv).1.congr fun _ => by simp only [phrase_eval]

theorem projectSecond {context : Ctx} {l r : Ty} {p : Val context (.product l r)}
    {pp : Pure p} {fullPure : Pure (Phrase.projectSecond p)} (hp : ValDiff p pp) :
    ValDiff (Phrase.projectSecond p) fullPure := fun hEnv =>
  (hp hEnv).2.congr fun _ => by simp only [phrase_eval]

theorem recompute {context : Ctx} {ty : Ty} {x : Val context ty}
    {fullPure : Pure (RePPL.Ch.Surface.Derived.Recompute.recompute x)}
    (hx : ValDiff x (pure_of_recompute fullPure)) :
    ValDiff (RePPL.Ch.Surface.Derived.Recompute.recompute x) fullPure := by
  intro dim env point hEnv
  exact (hx hEnv).congr fun c => recompute_eval base x fullPure (env c)

theorem letIn {context : Ctx} {bound res : Ty}
    {rhs : Val context bound} {body : Val (bound :: context) res}
    {prhs : Pure rhs} {pbody : Pure body} {fullPure : Pure (Phrase.app (Phrase.lam body) rhs)}
    (hrhs : ValDiff rhs prhs) (hbody : ValDiff body pbody) :
    ValDiff (Phrase.app (Phrase.lam body) rhs) fullPure := by
  intro dim env point hEnv
  refine (hbody (env := fun c => (rhs.eval base prhs (env c), env c)) ⟨hrhs hEnv, hEnv⟩).congr fun c => ?_
  simp only [phrase_eval, Ty.share]

theorem tabulate {context : Ctx} {shape : Shape} {elem : Ty}
    {body : Val (.index shape :: context) elem} {pbody : Pure body}
    (hbody : ValDiff body pbody) :
    ValDiff (Phrase.tabulate body) pbody := fun {dim env point} hEnv idx =>
  (hbody (env := fun c => (idx, env c)) ⟨DenoteDiffAt.const (.index shape) idx point, hEnv⟩).congr
    fun _ => by simp only [phrase_eval]

theorem tensorIndex {context : Ctx} {shape : Shape} {elem : Ty}
    {tensor : Val context (.tensor shape elem)} {index : Val context (.index shape)}
    {pt : Pure tensor} {pi : Pure index}
    (ht : ValDiff tensor pt) (hi : ValDiff index pi) :
    ValDiff (Phrase.tensorIndex tensor index) (Bool.and_eq_true_iff.mpr ⟨pt, pi⟩) := by
  intro dim env point hEnv
  obtain ⟨r, pr, hIdxConst⟩ := hi hEnv
  dsimp only at hIdxConst
  let idx0 := index.eval base pi (env point)
  have hLane := ht hEnv idx0
  refine DenoteDiffAt.congr_near elem ⟨r, pr, fun nearby near => ?_⟩ hLane
  simp only [phrase_eval]
  rw [hIdxConst nearby near]

theorem reduce_sum {context : Ctx} {shape : Shape} {d : Domain}
    {row : Domain.numericRow d = true}
    {tensor : Val context (.tensor shape (.real d))} {pt : Pure tensor}
    (ht : ValDiff tensor pt) :
    ValDiff (Phrase.reduce .sum (.real d row) tensor) pt := by
  intro dim env point hEnv
  have hMoving : d.dualPrimal.isSome = true := by
    cases d <;> simp_all [Domain.numericRow, Domain.dualPrimal]
  unfold DenoteDiffAt
  rw [ite_eq_left hMoving]
  have hEach : ∀ idx : Shape.Index shape,
      ScalarDiffAt (fun x => (tensor.eval base pt (env x) idx).val) point := fun idx => by
    have h := ht hEnv idx
    unfold DenoteDiffAt at h
    rwa [ite_eq_left hMoving] at h
  exact (ScalarDiffAt.foldr_add hEach (Shape.enumerate shape)).congr fun x => by
    simp only [phrase_eval, Base.reduce]
    change (base.reduceAt .sum d row (tensor.eval base pt (env x))).val = _
    rw [reduceAt_val]
    rfl

theorem dotGeneral {context : Ctx} {lhsShape rhsShape outShape : Shape} {d : Domain}
    {spec : DotGeneralSpec} {row : Domain.numericRow d = true}
    {valid : PLift (spec.outputShape? lhsShape rhsShape = some outShape)}
    {lhs : Val context (.tensor lhsShape (.real d))}
    {rhs : Val context (.tensor rhsShape (.real d))}
    {pl : Pure lhs} {pr : Pure rhs}
    (hl : ValDiff lhs pl) (hr : ValDiff rhs pr) :
    ValDiff (Phrase.dotGeneral spec (.real d row) valid lhs rhs)
      (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := by
  intro dim env point hEnv outIdx
  have hMoving : d.dualPrimal.isSome = true := by
    cases d <;> simp_all [Domain.numericRow, Domain.dualPrimal]
  unfold DenoteDiffAt
  rw [ite_eq_left hMoving]
  have hEach : ∀ kIdx : Shape.Index (spec.contractShape lhsShape),
      ScalarDiffAt (fun x =>
        Dedekind.mul
          ((lhs.eval base pl (env x)) (spec.lhsIndex valid.down outIdx kIdx)).val
          ((rhs.eval base pr (env x)) (spec.rhsIndex valid.down outIdx kIdx)).val) point := fun kIdx => by
    have hL := hl hEnv (spec.lhsIndex valid.down outIdx kIdx)
    have hR := hr hEnv (spec.rhsIndex valid.down outIdx kIdx)
    unfold DenoteDiffAt at hL hR
    rw [ite_eq_left hMoving] at hL hR
    exact hL.mul hR
  exact (ScalarDiffAt.foldr_add hEach (Shape.enumerate (spec.contractShape lhsShape))).congr fun x => by
    simp only [phrase_eval, Base.dotGeneral]
    unfold Base.dotGeneralAt
    rw [reduceAt_val]
    rfl

theorem scatterAdd {context : Ctx} {targetShape updateShape : Shape} {d : Domain}
    {row : Domain.numericRow d = true}
    {baseTensor : Val context (.tensor targetShape (.real d))}
    {indices : Val context (.tensor updateShape (.index targetShape))}
    {updates : Val context (.tensor updateShape (.real d))}
    {pb : Pure baseTensor} {pi : Pure indices} {pu : Pure updates}
    (hb : ValDiff baseTensor pb) (hi : ValDiff indices pi) (hu : ValDiff updates pu) :
    ValDiff (Phrase.scatterAdd (.real d row) baseTensor indices updates)
      (Bool.and_eq_true_iff.mpr ⟨pb, Bool.and_eq_true_iff.mpr ⟨pi, pu⟩⟩) := by
  intro dim env point hEnv pos
  have hMoving : d.dualPrimal.isSome = true := by
    cases d <;> simp_all [Domain.numericRow, Domain.dualPrimal]
  unfold DenoteDiffAt
  rw [ite_eq_left hMoving]
  have hBase := hb hEnv pos
  unfold DenoteDiffAt at hBase
  rw [ite_eq_left hMoving] at hBase
  have hEach : ∀ uIdx : Shape.Index updateShape,
      ScalarDiffAt (fun x =>
        (if Shape.indexEqual targetShape (indices.eval base pi (env x) uIdx) pos then
          updates.eval base pu (env x) uIdx
        else
          ⟨base.rat 0, base.rat_mem (Domain.numeric_zero row)⟩).val) point := fun uIdx => by
    obtain ⟨r, pr, hConst⟩ := hi hEnv uIdx
    dsimp only at hConst
    have hU := hu hEnv uIdx
    unfold DenoteDiffAt at hU
    rw [ite_eq_left hMoving] at hU
    by_cases hEqIdx : Shape.indexEqual targetShape (indices.eval base pi (env point) uIdx) pos = true
    · refine hU.congr_near ⟨r, pr, fun y ny => ?_⟩
      rw [hConst y ny, hEqIdx]
      rfl
    · refine (ScalarDiffAt.const (base.rat 0) point).congr_near ⟨r, pr, fun y ny => ?_⟩
      rw [hConst y ny]
      have hFalse : Shape.indexEqual targetShape (indices.eval base pi (env point) uIdx) pos = false :=
        Bool.eq_false_iff.mpr hEqIdx
      rw [hFalse]
      rfl
  refine (hBase.add (ScalarDiffAt.foldr_add hEach (Shape.enumerate updateShape))).congr fun x => by
    simp only [phrase_eval, Base.scatterAdd]
    unfold Base.scatterAddAt
    dsimp only
    rw [reduceAt_val]
    rfl

theorem widen {context : Ctx} {d e : Domain} (leD : d ≤ e)
    (hd : d.dualPrimal.isSome = true) (he : e.dualPrimal.isSome = true)
    {x : Val context (.real d)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary (.widen leD) x) px := by
  intro dim env point hEnv
  have h := hx hEnv
  unfold DenoteDiffAt at h ⊢
  rw [ite_eq_left hd] at h
  rw [ite_eq_left he]
  exact h.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]

theorem neg {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .neg x) px := fun hEnv =>
  (hx hEnv).neg.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem exp {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .exp x) px := fun hEnv =>
  (hx hEnv).exp.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem log {context : Ctx} {x : Val context (.real .positive)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .log x) px := fun hEnv =>
  ((hx hEnv).log (x.eval base px _).property).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem log1p {context : Ctx} {x : Val context (.real .aboveMinusOne)} {px : Pure x}
    (hx : ValDiff x px) :
    ValDiff (Phrase.unary .log1p x) px := fun hEnv =>
  ((hx hEnv).log1p (x.eval base px _).property).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem sqrt_pos {context : Ctx} {x : Val context (.real .positive)} {px : Pure x}
    (hx : ValDiff x px) :
    ValDiff (Phrase.unary (.sqrt (d := .positive) (r := .positive) rfl) x) px := fun hEnv =>
  ((hx hEnv).sqrt (x.eval base px _).property).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem sqrt_nonneg {context : Ctx} {x : Val context (.real .nonneg)} {px : Pure x}
    (hx : ValDiff x px) (pos : PosVal x px) :
    ValDiff (Phrase.unary (.sqrt (d := .nonneg) (r := .nonneg) rfl) x) px := fun hEnv =>
  ((hx hEnv).sqrt (pos _)).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem sin {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .sin x) px := fun hEnv =>
  (hx hEnv).sin.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem cos {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .cos x) px := fun hEnv =>
  (hx hEnv).cos.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem atan {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .atan x) px := fun hEnv =>
  (hx hEnv).atan.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem tanh {context : Ctx} {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary .tanh x) px := fun hEnv =>
  (hx hEnv).tanh.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem logNormalCdf {context : Ctx} {x : Val context (.real .all)} {px : Pure x}
    (hx : ValDiff x px) :
    ValDiff (Phrase.unary .logNormalCdf x) px := fun hEnv =>
  (hx hEnv).logNormalCdf.congr fun _ => by simp only [phrase_eval, UnaryOp.eval]; rfl

theorem clamp_pos {context : Ctx} {x : Val context (.real .all)} {px : Pure x}
    (hx : ValDiff x px) (pos : PosVal x px) :
    ValDiff (Phrase.unary .clamp x) px := fun hEnv =>
  ((hx hEnv).clamp_pos (pos _)).congr fun _ => by simp only [phrase_eval, UnaryOp.eval]

theorem classifyPositive {context : Ctx} {res : Ty}
    {x : Val context (.real .all)} {px : Pure x} (hx : ValDiff x px) (pos : PosVal x px)
    {leftArm : Val (.unit :: context) res} {pl : Pure leftArm}
    {rightArm : Val (.real .positive :: context) res} {pr : Pure rightArm}
    (hr : ValDiff rightArm pr) :
    ValDiff (Phrase.valueSumCases (Phrase.unary (.classify .positive) x) leftArm rightArm)
      (Bool.and_eq_true_iff.mpr ⟨px, Bool.and_eq_true_iff.mpr ⟨pl, pr⟩⟩) := by
  intro dim env point hEnv
  let posOf : carrier dim → (Ty.real .positive).denote base :=
    fun c => ⟨(x.eval base px (env c)).val, pos (env c)⟩
  refine (hr (env := fun c => (posOf c, env c)) ⟨hx hEnv, hEnv⟩).congr fun c => ?_
  let hClassify : base.classify .positive (x.eval base px (env c)).val = Sum.inr (posOf c) :=
    RePPL.Ch.Carrier.Base.classify_of_holds (holds := Domain.positive.Holds) (pos (env c))
  simp only [phrase_eval, UnaryOp.eval]
  rw [hClassify]

theorem add {context : Ctx} {d e r : Domain} {row : Domain.addRow d e = some r}
    (hd : d.dualPrimal.isSome = true) (he : e.dualPrimal.isSome = true)
    (hr : r.dualPrimal.isSome = true)
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : ValDiff x px) (hy : ValDiff y py) :
    ValDiff (Phrase.binary (.add row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := by
  intro dim env point hEnv
  have h1 := hx hEnv
  have h2 := hy hEnv
  unfold DenoteDiffAt at h1 h2 ⊢
  rw [ite_eq_left hd] at h1
  rw [ite_eq_left he] at h2
  rw [ite_eq_left hr]
  exact (h1.add h2).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem sub {context : Ctx} {x y : Val context (.real .all)}
    {px : Pure x} {py : Pure y} (hx : ValDiff x px) (hy : ValDiff y py) :
    ValDiff (Phrase.binary .sub x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := fun hEnv =>
  ((hx hEnv).sub (hy hEnv)).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem mul {context : Ctx} {d e r : Domain} {row : Domain.mulRow d e = some r}
    (hd : d.dualPrimal.isSome = true) (he : e.dualPrimal.isSome = true)
    (hr : r.dualPrimal.isSome = true)
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : ValDiff x px) (hy : ValDiff y py) :
    ValDiff (Phrase.binary (.mul row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := by
  intro dim env point hEnv
  have h1 := hx hEnv
  have h2 := hy hEnv
  unfold DenoteDiffAt at h1 h2 ⊢
  rw [ite_eq_left hd] at h1
  rw [ite_eq_left he] at h2
  rw [ite_eq_left hr]
  exact (h1.mul h2).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem div {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    (hd : d.dualPrimal.isSome = true) (he : e.dualPrimal.isSome = true)
    (hr : r.dualPrimal.isSome = true)
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y}
    (hne : ∀ env : Env base context, (y.eval base py env).val ≠ zero)
    (hx : ValDiff x px) (hy : ValDiff y py) :
    ValDiff (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := by
  intro dim env point hEnv
  have h1 := hx hEnv
  have h2 := hy hEnv
  unfold DenoteDiffAt at h1 h2 ⊢
  rw [ite_eq_left hd] at h1
  rw [ite_eq_left he] at h2
  rw [ite_eq_left hr]
  exact (h1.div h2 (hne (env point))).congr fun _ => by simp only [phrase_eval, BinaryOp.eval]; rfl

theorem div_nonzero {context : Ctx} {d e r : Domain} {row : Domain.divRow d e = some r}
    (hd : d.dualPrimal.isSome = true) (he : e.dualPrimal.isSome = true)
    (hr : r.dualPrimal.isSome = true)
    {x : Val context (.real d)} {y : Val context (.real e)}
    {px : Pure x} {py : Pure y} (hx : ValDiff x px) (hy : ValDiff y py) :
    ValDiff (Phrase.binary (.div row) x y) (Bool.and_eq_true_iff.mpr ⟨px, py⟩) := by
  have hne : ∀ env : Env base context, (y.eval base py env).val ≠ zero := by
    intro env
    have hp := (y.eval base py env).property
    cases e <;> simp_all [Domain.divRow]
    · exact nonzero_of_positive hp
    · exact hp
  exact fun {_ _ _} hEnv => ValDiff.div (row := row) hd he hr hne hx hy hEnv

theorem atomEq {context : Ctx} {l r : Val context .atom} {pl : Pure l} {pr : Pure r}
    (hl : ValDiff l pl) (hr : ValDiff r pr) :
    ValDiff (Phrase.atomEq l r) (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := by
  intro dim env point hEnv
  obtain ⟨r1, p1, h1⟩ := hl hEnv
  obtain ⟨r2, p2, h2⟩ := hr hEnv
  dsimp only at h1 h2
  obtain ⟨rad, prad, le1, le2⟩ := small_positive p1 p2
  refine ⟨rad, prad, fun nearby near => ?_⟩
  simp only [phrase_eval]
  rw [h1 nearby (ball_shrink le1 near), h2 nearby (ball_shrink le2 near)]

theorem indexEq {context : Ctx} {shape : Shape}
    {l r : Val context (.index shape)} {pl : Pure l} {pr : Pure r}
    (hl : ValDiff l pl) (hr : ValDiff r pr) :
    ValDiff (Phrase.indexEq l r) (Bool.and_eq_true_iff.mpr ⟨pl, pr⟩) := by
  intro dim env point hEnv
  obtain ⟨r1, p1, h1⟩ := hl hEnv
  obtain ⟨r2, p2, h2⟩ := hr hEnv
  dsimp only at h1 h2
  obtain ⟨rad, prad, le1, le2⟩ := small_positive p1 p2
  refine ⟨rad, prad, fun nearby near => ?_⟩
  simp only [phrase_eval]
  rw [h1 nearby (ball_shrink le1 near), h2 nearby (ball_shrink le2 near)]

theorem ite {context : Ctx} {res : Ty}
    {c : Val context .bool} {t f : Val context res}
    {pc : Pure c} {pt : Pure t} {pf : Pure f}
    (hc : ValDiff c pc) (ht : ValDiff t pt) (hf : ValDiff f pf) :
    ValDiff (Phrase.ite c t f) (Bool.and_eq_true_iff.mpr ⟨pc, Bool.and_eq_true_iff.mpr ⟨pt, pf⟩⟩) := by
  intro dim env point hEnv
  obtain ⟨r, pr, hConst⟩ := hc hEnv
  dsimp only at hConst
  cases hAt : c.eval base pc (env point)
  · refine DenoteDiffAt.congr_near res ⟨r, pr, fun y ny => ?_⟩ (hf hEnv)
    simp only [phrase_eval]
    rw [hConst y ny, hAt]
  · refine DenoteDiffAt.congr_near res ⟨r, pr, fun y ny => ?_⟩ (ht hEnv)
    simp only [phrase_eval]
    rw [hConst y ny, hAt]

theorem envDiffAt_rename {d : Nat} :
    {src tgt : Ctx} → (ρ : Renaming src tgt) → {env : carrier d → Env base tgt} →
    {point : carrier d} → EnvDiffAt tgt env point →
    EnvDiffAt src (fun x => ρ.eval base (env x)) point
  | [], _, _, _, _, _ => True.intro
  | _ :: _, _, ρ, _, _, hEnv =>
      ⟨EnvDiffAt.get (ρ .head) hEnv, envDiffAt_rename (fun v => ρ (.tail v)) hEnv⟩

theorem rename {src tgt : Ctx} {ty : Ty} (ρ : Renaming src tgt)
    {x : Val src ty} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (x.rename ρ) ((Phrase.admitted_rename x ρ).trans px) := by
  intro dim env point hEnv
  refine (hx (envDiffAt_rename ρ hEnv)).congr fun c => ?_
  rw [Phrase.eval_rename]
  rfl

theorem widen_nonmoving {context : Ctx} {d e : Domain} (leD : d ≤ e)
    (hd : d.dualPrimal.isSome = false) (he : e.dualPrimal.isSome = true)
    {x : Val context (.real d)} {px : Pure x} (hx : ValDiff x px) :
    ValDiff (Phrase.unary (.widen leD) x) px := by
  intro dim env point hEnv
  have h := hx hEnv
  unfold DenoteDiffAt at h ⊢
  rw [hd] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [ite_eq_left he]
  obtain ⟨r, pr, hConst⟩ := h
  refine (ScalarDiffAt.const (x.eval base px (env point)).val point).congr_near
    ⟨r, pr, fun y ny => ?_⟩
  simp only [phrase_eval, UnaryOp.eval]
  exact congrArg Subtype.val (hConst y ny)

end ValDiff

/-! ### `Request.Regular` constructors -/

/-- Package `Request.Regular` from a coordinate-space expectation, open coordinate
balls around every valid point, and Fréchet differentiability at every valid point. -/
@[trust_claim] theorem regular_of_expectation {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop}
    {kernel : Kernel (euclidean.validSpace valid) (realSpace .all)}
    (expectation : carrier euclidean.dimension → selection.Carrier)
    (agrees : ∀ point : { point // valid point },
      HasRealIntegral (kernel point) (fun sample => sample.val)
        (expectation (euclidean.flatten point.val)))
    (balls : ValidBalls euclidean valid)
    (diff : ∀ point : { point // valid point },
      ScalarDiffAt expectation (euclidean.flatten point.val)) :
    Request.Regular euclidean valid kernel :=
  ⟨expectation, agrees, fun point => ⟨balls point, diff point⟩⟩

/-- Any pure draw-free `Phrase.ret value` whose value is `ValDiff` is `Regular`
on any open valid domain. -/
@[trust_claim] theorem regular_of_ret {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop}
    {value : Val [ty] (.real .all)} (pure : Pure value)
    (balls : ValidBalls euclidean valid) (diff : ValDiff value pure) :
    Request.Regular euclidean valid
      ((FirstOrderInterpretation.ret (e := euclidean.parameter_context) (o := .real .all)
          (value := value) pure).kernel.precomp
        (encodeParameter valid) (encodeParameter_measurable euclidean valid)) := by
  let expectation : carrier euclidean.dimension → selection.Carrier :=
    fun coords => (value.eval base pure (euclidean.unflatten coords, ())).val
  refine regular_of_expectation expectation (fun point => ?_) balls (fun point => ?_)
  · show HasRealIntegral
      ((FirstOrderInterpretation.ret (e := euclidean.parameter_context) (o := .real .all)
          (value := value) pure).kernel (point.val, ()))
      (fun sample => sample.val)
      (value.eval base pure (euclidean.unflatten (euclidean.flatten point.val), ())).val
    rw [euclidean.unflatten_flatten, FirstOrderInterpretation.kernel_ret_eval pure]
    exact Probability.Inference.Derivative.Continuous.hasRealIntegral_dirac _ _
      (real_inclusion_measurable .all)
  · exact diff (euclidean_env_diffAt euclidean (euclidean.flatten point.val))

/-- Transport `Request.Regular` across two interpretations with identical kernels. -/
@[trust_claim] theorem regular_of_kernel_eq {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop}
    {k1 k2 : Kernel (euclidean.validSpace valid) (realSpace .all)}
    (eq : ∀ point, k1 point = k2 point)
    (reg : Request.Regular euclidean valid k1) :
    Request.Regular euclidean valid k2 := by
  obtain ⟨expectation, agrees, pointwise⟩ := reg
  exact ⟨expectation, fun point => eq point ▸ agrees point, pointwise⟩

/-- `Regular` for a `lift`ed draw-free return. -/
@[trust_claim] theorem regular_of_lift_ret {ty : Ty} {euclidean : Euclidean ty}
    {valid : ty.denote base → Prop}
    {value : Val [ty] (.real .all)} (pure : Pure value)
    (interp : FirstOrderInterpretation euclidean.parameter_context (.real .all) (.lift (.ret value)))
    (balls : ValidBalls euclidean valid) (diff : ValDiff value pure) :
    Request.Regular euclidean valid
      (interp.kernel.precomp (encodeParameter valid) (encodeParameter_measurable euclidean valid)) := by
  refine regular_of_kernel_eq (fun point => ?_) (regular_of_ret pure balls diff)
  show (FirstOrderInterpretation.ret (e := euclidean.parameter_context) (o := .real .all)
      (value := value) pure).kernel (point.val, ()) = interp.kernel (point.val, ())
  rw [FirstOrderInterpretation.kernel_ret_eval pure, FirstOrderInterpretation.kernel_lift_apply,
    FirstOrderInterpretation.kernel_ret_eval pure]

end RePPL.Inference.ADEV.Reverse.Regular
